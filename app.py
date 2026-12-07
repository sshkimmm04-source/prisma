from flask import (
    Flask, render_template, request,
    redirect, url_for, session, jsonify, flash, send_file,
    send_from_directory
)
from datetime import date, datetime, timedelta
from math import atan2, cos, isfinite, radians, sin, sqrt
from io import BytesIO
import pymysql
import base64
import binascii
import json
import cv2
import os
import tempfile
import time
import traceback
import uuid

from werkzeug.utils import secure_filename
from deepface import DeepFace
from werkzeug.security import generate_password_hash, check_password_hash

app = Flask(__name__)
app.secret_key = 'kunci_rahasia_anda'

# Batas ukuran permintaan gambar kamera: 5 MB
app.config['MAX_CONTENT_LENGTH'] = 5 * 1024 * 1024

# Masa berlaku verifikasi wajah
BATAS_VERIFIKASI_WAJAH = 30


def kenali_wajah(foto_kamera, foto_terdaftar):
    if not os.path.isfile(foto_kamera) or not os.path.isfile(foto_terdaftar):
        return False

    hasil = DeepFace.verify(
        img1_path=foto_kamera,
        img2_path=foto_terdaftar,
        model_name="Facenet",
        detector_backend="opencv",
        enforce_detection=True
    )

    return bool(hasil.get("verified", False))


# ==========================================
# 1. KONEKSI DATABASE
# ==========================================

def get_db_connection():
    return pymysql.connect(
        host='localhost',
        user='root',
        password='',
        database='database_siswanurulwathan',
        cursorclass=pymysql.cursors.DictCursor
    )


@app.context_processor
def inject_admin_notification_counts():
    if session.get('role') != 'admin':
        return {'jumlah_konfirmasi_guru_belum_ditangani': 0}

    conn = get_db_connection()
    try:
        with conn.cursor() as cursor:
            cursor.execute("""
                SELECT COUNT(*) AS total
                FROM konfirmasi_kehadiran_guru k
                WHERE k.status_kehadiran = 'Tidak Hadir'
                  AND NOT EXISTS (
                      SELECT 1
                      FROM arsip_konfirmasi_guru ak
                      WHERE ak.id_konfirmasi_asal = k.id_konfirmasi
                  )
                  AND EXISTS (
                      SELECT 1
                      FROM jadwal_pelajaran jp
                      WHERE jp.id_guru = k.id_guru
                        AND jp.hari = CASE DAYOFWEEK(k.tanggal)
                            WHEN 2 THEN 'Senin'
                            WHEN 3 THEN 'Selasa'
                            WHEN 4 THEN 'Rabu'
                            WHEN 5 THEN 'Kamis'
                            WHEN 6 THEN 'Jumat'
                            WHEN 7 THEN 'Sabtu'
                            WHEN 1 THEN 'Minggu'
                        END
                        AND (
                            jp.tanggal_mulai IS NULL
                            OR jp.tanggal_mulai <= k.tanggal
                        )
                        AND (
                            jp.tanggal_selesai IS NULL
                            OR jp.tanggal_selesai >= k.tanggal
                        )
                        AND NOT EXISTS (
                            SELECT 1
                            FROM pengganti_jadwal_guru pg
                            WHERE pg.id_konfirmasi = k.id_konfirmasi
                              AND pg.id_jadwal = jp.id_jadwal
                        )
                  )
            """)
            jumlah = cursor.fetchone()['total']
    finally:
        conn.close()

    return {'jumlah_konfirmasi_guru_belum_ditangani': jumlah}


def ambil_hari_libur_pada_tanggal(cursor, tanggal):
    cursor.execute("""
        SELECT id_libur, nama_libur, jenis_libur,
               tanggal_mulai, tanggal_selesai, keterangan
        FROM hari_libur
        WHERE tanggal_mulai <= %s
          AND tanggal_selesai >= %s
        ORDER BY tanggal_mulai, id_libur
    """, (tanggal, tanggal))
    return cursor.fetchall()


def _guru_memiliki_kelas_wali(cursor, guru_id):
    if not guru_id:
        return False

    cursor.execute("""
        SELECT EXISTS (
            SELECT 1
            FROM kelas
            WHERE wali_kelas_id = %s
        ) AS memiliki_kelas_wali
    """, (guru_id,))
    return bool(cursor.fetchone()['memiliki_kelas_wali'])


def _status_jadwal_absensi(cursor):
    cursor.execute("""
        SELECT
            aktif_masuk,
            aktif_pulang,
            (CURTIME() BETWEEN jam_mulai_masuk
            AND jam_selesai_masuk) AS jadwal_masuk,
            (CURTIME() BETWEEN jam_mulai_pulang
            AND jam_selesai_pulang) AS jadwal_pulang
        FROM pengaturan_absensi
        ORDER BY id DESC
        LIMIT 1
    """)
    jadwal = cursor.fetchone()
    return {
        'masuk_aktif': bool(jadwal and jadwal.get('aktif_masuk')),
        'pulang_aktif': bool(jadwal and jadwal.get('aktif_pulang')),
        'masuk_tersedia': bool(
            jadwal
            and jadwal.get('aktif_masuk')
            and jadwal.get('jadwal_masuk')
        ),
        'pulang_tersedia': bool(
            jadwal
            and jadwal.get('aktif_pulang')
            and jadwal.get('jadwal_pulang')
        )
    }


def _hitung_jarak_meter(latitude_1, longitude_1, latitude_2, longitude_2):
    delta_latitude = radians(latitude_2 - latitude_1)
    delta_longitude = radians(longitude_2 - longitude_1)

    a = (
        sin(delta_latitude / 2) ** 2
        + cos(radians(latitude_1))
        * cos(radians(latitude_2))
        * sin(delta_longitude / 2) ** 2
    )
    a = max(0.0, min(1.0, a))

    return 2 * 6371000 * atan2(sqrt(a), sqrt(1 - a))


def _ambil_lokasi_guru_pelajaran_aktif(
    cursor, id_jadwal, nisn, tanggal, hari, jam
):
    cursor.execute("""
        SELECT
            sp.id_sesi,
            lg.latitude_kunci AS latitude,
            lg.longitude_kunci AS longitude,
            lg.akurasi_kunci AS akurasi
        FROM sesi_pelajaran sp
        JOIN lokasi_guru lg
            ON lg.id_sesi = sp.id_sesi
        JOIN jadwal_pelajaran jp
            ON jp.id_jadwal = sp.id_jadwal
        JOIN siswa s
            ON s.kelas_id = jp.id_kelas
        WHERE sp.id_jadwal = %s
          AND s.NISN = %s
          AND sp.tanggal = %s
          AND sp.status_sesi = 'Aktif'
          AND jp.hari = %s
          AND jp.jam_mulai <= %s
          AND jp.jam_selesai > %s
          AND (
              jp.tanggal_mulai IS NULL
              OR jp.tanggal_mulai <= %s
          )
          AND (
              jp.tanggal_selesai IS NULL
              OR jp.tanggal_selesai >= %s
          )
        ORDER BY sp.id_sesi DESC
        LIMIT 1
    """, (
        id_jadwal,
        nisn,
        tanggal,
        hari,
        jam,
        jam,
        tanggal,
        tanggal
    ))
    return cursor.fetchone()


def _pesan_hari_libur(daftar_hari_libur):
    if not daftar_hari_libur:
        return ''
    return '; '.join(
        f"{libur['nama_libur']}"
        + (f": {libur['keterangan']}" if libur.get('keterangan') else '')
        for libur in daftar_hari_libur
    )


def _konteks_login_hari_libur(cursor):
    daftar_hari_libur = ambil_hari_libur_pada_tanggal(cursor, date.today())
    return {
        'hari_libur': daftar_hari_libur,
        'pesan_hari_libur': _pesan_hari_libur(daftar_hari_libur)
    }


def simpan_foto_profil(file_foto, prefix_nama):
    nama_file_asli = secure_filename(file_foto.filename or '')
    ekstensi = os.path.splitext(nama_file_asli)[1].lower()
    if ekstensi not in ('.jpg', '.jpeg', '.png'):
        raise ValueError('Foto harus berformat JPG atau PNG.')

    data_foto = file_foto.read(5 * 1024 * 1024 + 1)
    if not data_foto or len(data_foto) > 5 * 1024 * 1024:
        raise ValueError('Ukuran foto maksimal 5 MB.')

    is_png = data_foto.startswith(b'\x89PNG\r\n\x1a\n')
    is_jpeg = data_foto.startswith(b'\xff\xd8\xff')
    if not ((ekstensi == '.png' and is_png) or
            (ekstensi in ('.jpg', '.jpeg') and is_jpeg)):
        raise ValueError('Isi foto tidak sesuai dengan format file.')

    folder_upload = os.path.join(app.root_path, 'static', 'uploads')
    os.makedirs(folder_upload, exist_ok=True)
    nama_aman = secure_filename(str(prefix_nama)) or 'profil'
    nama_file = f"{nama_aman}_{uuid.uuid4().hex}{ekstensi}"
    path_absolut = os.path.join(folder_upload, nama_file)

    with open(path_absolut, 'wb') as foto_tersimpan:
        foto_tersimpan.write(data_foto)

    if cv2.imread(path_absolut) is None:
        os.remove(path_absolut)
        raise ValueError('File tersebut bukan gambar yang dapat dibaca.')

    return f"static/uploads/{nama_file}", path_absolut


def hapus_file_foto_profil(path_foto):
    if not path_foto:
        return True

    path_foto = str(path_foto).replace('\\', '/')
    folder_upload = os.path.abspath(
        os.path.join(app.root_path, 'static', 'uploads')
    )
    if os.path.isabs(path_foto):
        path_absolut = os.path.abspath(path_foto)
    else:
        if path_foto.startswith('uploads/'):
            path_foto = f"static/{path_foto}"
        if not path_foto.startswith('static/uploads/'):
            return True
        path_absolut = os.path.abspath(
            os.path.join(app.root_path, path_foto.replace('/', os.sep))
        )
    try:
        if os.path.commonpath((folder_upload, path_absolut)) != folder_upload:
            return True
    except ValueError:
        return True
    if not os.path.isfile(path_absolut):
        return True

    try:
        os.remove(path_absolut)
        return True
    except OSError as error:
        print('GAGAL MENGHAPUS FILE FOTO:', repr(error))
        traceback.print_exc()
        return False


# ==========================================
# 2. HALAMAN LOGIN
# ==========================================

@app.route('/')
def index():
    conn = get_db_connection()
    try:
        with conn.cursor() as cursor:
            konteks_libur = _konteks_login_hari_libur(cursor)
        return render_template('siswa/login_siswa.html', **konteks_libur)
    finally:
        conn.close()

@app.route('/login', methods=['POST'])
def login():

    # Bisa login menggunakan NISN atau Email
    identitas = request.form.get('nisn', '').strip()
    password = request.form.get('password', '')

    conn = None

    try:
        conn = get_db_connection()

        # Cari siswa berdasarkan NISN atau Email
        with conn.cursor() as cursor:
            konteks_libur = _konteks_login_hari_libur(cursor)
            if konteks_libur['hari_libur']:
                return render_template(
                    'siswa/login_siswa.html', **konteks_libur
                )

            cursor.execute("""
                SELECT *
                FROM siswa
                WHERE NISN = %s OR Email = %s
                LIMIT 1
            """, (identitas, identitas))

            siswa = cursor.fetchone()

        # Pemeriksaan data untuk debugging
        print("IDENTITAS YANG DIINPUT:", repr(identitas))
        print("DATA SISWA DITEMUKAN:", siswa is not None)

        if siswa:
            print("NISN DI DATABASE:", repr(siswa['NISN']))
            print("PANJANG PASSWORD:", len(siswa['password'] or ''))
            print("AWALAN PASSWORD:", (siswa['password'] or '')[:10])

        password_cocok = False

        if siswa:
            password_db = siswa['password'] or ''

            # Jika password sudah berbentuk hash
            if password_db.startswith(('scrypt:', 'pbkdf2:')):
                password_cocok = check_password_hash(
                    password_db, password
                )

            # Jika password masih berbentuk teks biasa
            else:
                password_cocok = (password_db == password)

                # Jika benar, ubah menjadi hash
                if password_cocok:
                    password_baru = generate_password_hash(password)

                    with conn.cursor() as cursor:
                        cursor.execute("""
                            UPDATE siswa
                            SET password = %s
                            WHERE NISN = %s
                        """, (password_baru, siswa['NISN']))

                    conn.commit()

        # Jika login berhasil
        if siswa and password_cocok:
            session.clear()
            session['nisn'] = siswa['NISN']
            session['nama_lengkap'] = siswa['Nama_Lengkap']

            print("LOGIN SISWA BERHASIL")
            print("SESSION SISWA:", dict(session))

            return redirect(url_for('dashboard_siswa'))

        # Jika login gagal, tampilkan pesan pada halaman login.
        return render_template(
            'siswa/login_siswa.html',
            **konteks_libur,
            pesan_error='NISN/email atau password belum sesuai. Silakan coba kembali.',
            identitas_login=identitas
        )

    except Exception:
        if conn:
            conn.rollback()

        print("--- ERROR LOGIN SISWA ---")
        traceback.print_exc()

        return 'Terjadi kesalahan saat login siswa.', 500

    finally:
        if conn:
            conn.close()


@app.route('/dashboard-siswa')
@app.route('/pilihan-siswa')
def dashboard_siswa():
    if 'nisn' not in session:
        return redirect(url_for('index'))

    conn = None

    try:
        conn = get_db_connection()

        with conn.cursor() as cursor:
            hari_libur = ambil_hari_libur_pada_tanggal(
                cursor, datetime.now().date()
            )
            status_jadwal = _status_jadwal_absensi(cursor)

        return render_template(
            'siswa/dashboard_siswa.html',
            hari_libur=hari_libur,
            absensi_masuk_aktif=status_jadwal['masuk_aktif'],
            absensi_pulang_aktif=status_jadwal['pulang_aktif'],
            absensi_masuk_tersedia=(
                not hari_libur and status_jadwal['masuk_tersedia']
            ),
            absensi_pulang_tersedia=(
                not hari_libur and status_jadwal['pulang_tersedia']
            )
        )

    except Exception:
        traceback.print_exc()
        return 'Gagal membuka dashboard siswa.', 500

    finally:
        if conn:
            conn.close()


@app.route('/siswa/absen-pelajaran')
def halaman_absen_pelajaran():
    if 'nisn' not in session:
        return redirect(url_for('index'))

    conn = None

    try:
        conn = get_db_connection()
        waktu_sekarang = datetime.now()
        daftar_hari = [
            'Senin', 'Selasa', 'Rabu', 'Kamis',
            'Jumat', 'Sabtu', 'Minggu'
        ]
        hari_ini = daftar_hari[waktu_sekarang.weekday()]
        tanggal_hari_ini = waktu_sekarang.date()
        jam_sekarang = waktu_sekarang.strftime('%H:%M:%S')

        with conn.cursor() as cursor:
            hari_libur = ambil_hari_libur_pada_tanggal(
                cursor, tanggal_hari_ini
            )
            cursor.execute("""
                SELECT kelas_id
                FROM siswa
                WHERE NISN = %s
                LIMIT 1
            """, (session['nisn'],))
            data_siswa = cursor.fetchone()

            if not data_siswa or not data_siswa.get('kelas_id'):
                return 'Data kelas siswa belum tersedia.', 404

            jadwal_hari_ini = []
            if not hari_libur:
                cursor.execute("""
                    SELECT
                        j.id_jadwal,
                        j.hari,
                        j.jam_mulai,
                        j.jam_selesai,
                        mp.nama_mapel,
                        k.nama_kelas,
                        g.nama_lengkap AS nama_guru_asli,
                        kg.status_kehadiran,
                        pg.status_pengganti,
                        gp.nama_lengkap AS nama_guru_pengganti,
                        ap.status AS status_absensi,
                        CASE
                            WHEN CAST(%s AS TIME) < j.jam_mulai
                                THEN 'Belum dimulai'
                            WHEN CAST(%s AS TIME) >= j.jam_selesai
                                THEN 'Waktu berakhir'
                            ELSE 'Dapat diakses'
                        END AS status_waktu_absen
                    FROM jadwal_pelajaran j
                    JOIN mata_pelajaran mp
                        ON j.id_mapel = mp.id_mapel
                    JOIN kelas k
                        ON j.id_kelas = k.id_kelas
                    JOIN guru g
                        ON j.id_guru = g.id_guru
                    LEFT JOIN konfirmasi_kehadiran_guru kg
                        ON kg.id_guru = j.id_guru
                        AND kg.tanggal = %s
                    LEFT JOIN pengganti_jadwal_guru pg
                        ON pg.id_konfirmasi = kg.id_konfirmasi
                        AND pg.id_jadwal = j.id_jadwal
                    LEFT JOIN guru gp
                        ON pg.id_guru_pengganti = gp.id_guru
                    LEFT JOIN absensi_pelajaran ap
                        ON ap.id_mapel = j.id_mapel
                        AND ap.nisn = %s
                        AND ap.tanggal = %s
                    WHERE j.id_kelas = %s
                      AND j.hari = %s
                      AND (
                          j.tanggal_mulai IS NULL
                          OR j.tanggal_mulai <= %s
                      )
                      AND (
                          j.tanggal_selesai IS NULL
                          OR j.tanggal_selesai >= %s
                      )
                    ORDER BY j.jam_mulai ASC
                """, (
                    jam_sekarang,
                    jam_sekarang,
                    tanggal_hari_ini,
                    session['nisn'],
                    tanggal_hari_ini,
                    data_siswa['kelas_id'],
                    hari_ini,
                    tanggal_hari_ini,
                    tanggal_hari_ini
                ))
                jadwal_hari_ini = cursor.fetchall()

                cursor.execute("""
                    SELECT DISTINCT sp.id_jadwal
                    FROM sesi_pelajaran sp
                    JOIN lokasi_guru lg
                        ON lg.id_sesi = sp.id_sesi
                    WHERE sp.tanggal = %s
                      AND sp.status_sesi = 'Aktif'
                """, (tanggal_hari_ini,))
                sesi_guru_aktif = {
                    row['id_jadwal'] for row in cursor.fetchall()
                }

                for jadwal in jadwal_hari_ini:
                    jadwal['sesi_guru_aktif'] = (
                        jadwal['id_jadwal'] in sesi_guru_aktif
                    )
                    jadwal['jenis_guru'] = 'Reguler'
                    jadwal['nama_guru_tampil'] = jadwal['nama_guru_asli']

                    if jadwal['status_kehadiran'] == 'Tidak Hadir':
                        if jadwal['status_pengganti'] == 'Diganti':
                            jadwal['jenis_guru'] = 'Pengganti'
                            jadwal['nama_guru_tampil'] = (
                                jadwal['nama_guru_pengganti']
                            )
                        elif jadwal['status_pengganti'] == 'Jam Kosong':
                            jadwal['jenis_guru'] = 'Jam Kosong'
                        else:
                            jadwal['jenis_guru'] = 'Menunggu Admin'

                    jadwal['status_absensi_tampil'] = (
                        'Sudah Absen'
                        if jadwal['status_absensi']
                        else 'Belum Absen'
                    )

        return render_template(
            'siswa/absen_pelajaran_siswa.html',
            jadwal_hari_ini=jadwal_hari_ini,
            hari_ini=hari_ini,
            hari_libur=hari_libur
        )

    except Exception:
        traceback.print_exc()
        return 'Gagal mengambil jadwal absensi pelajaran.', 500

    finally:
        if conn:
            conn.close()


@app.route('/siswa/jadwal')
def jadwal_siswa():
    if 'nisn' not in session:
        return redirect(url_for('index'))

    conn = None

    try:
        minggu = request.args.get('minggu', 0, type=int) or 0
        minggu = max(minggu, 0)
        try:
            tanggal_mulai = datetime.now().date() + timedelta(
                days=1 + minggu * 7
            )
            tanggal_selesai = tanggal_mulai + timedelta(days=6)
        except OverflowError:
            return 'Nomor minggu jadwal tidak valid.', 400
        nama_hari = [
            ('Senin', 'Monday'),
            ('Selasa', 'Tuesday'),
            ('Rabu', 'Wednesday'),
            ('Kamis', 'Thursday'),
            ('Jumat', 'Friday'),
            ('Sabtu', 'Saturday'),
            ('Minggu', 'Sunday')
        ]
        indeks_hari = {
            hari.lower(): indeks
            for indeks, pasangan in enumerate(nama_hari)
            for hari in pasangan
        }

        conn = get_db_connection()

        with conn.cursor() as cursor:
            cursor.execute("""
                SELECT kelas_id
                FROM siswa
                WHERE NISN = %s
                LIMIT 1
            """, (session['nisn'],))
            data_siswa = cursor.fetchone()

            if not data_siswa or not data_siswa['kelas_id']:
                return 'Data kelas siswa belum tersedia.', 404

            nama_hari_db = [
                hari
                for pasangan in nama_hari
                for hari in pasangan
            ]
            placeholders_hari = ', '.join(
                ['%s'] * len(nama_hari_db)
            )
            cursor.execute(f"""
                SELECT
                    j.hari,
                    j.jam_mulai,
                    j.jam_selesai,
                    j.tanggal_mulai,
                    j.tanggal_selesai,
                    mp.nama_mapel,
                    k.nama_kelas,
                    g.nama_lengkap AS nama_guru
                FROM jadwal_pelajaran j
                JOIN mata_pelajaran mp
                    ON j.id_mapel = mp.id_mapel
                JOIN kelas k
                    ON j.id_kelas = k.id_kelas
                JOIN guru g
                    ON j.id_guru = g.id_guru
                WHERE j.id_kelas = %s
                  AND j.hari IN ({placeholders_hari})
                  AND (
                      j.tanggal_mulai IS NULL
                      OR j.tanggal_mulai <= %s
                  )
                  AND (
                      j.tanggal_selesai IS NULL
                      OR j.tanggal_selesai >= %s
                  )
                ORDER BY j.jam_mulai ASC
            """, (
                data_siswa['kelas_id'],
                *nama_hari_db,
                tanggal_selesai,
                tanggal_mulai
            ))
            semua_jadwal = cursor.fetchall()

            cursor.execute("""
                SELECT
                    id_libur,
                    nama_libur,
                    jenis_libur,
                    tanggal_mulai,
                    tanggal_selesai,
                    keterangan
                FROM hari_libur
                WHERE tanggal_mulai <= %s
                  AND tanggal_selesai >= %s
                ORDER BY tanggal_mulai, id_libur
            """, (tanggal_selesai, tanggal_mulai))
            semua_hari_libur = cursor.fetchall()

            jadwal_mingguan = []
            for nomor_hari in range(7):
                tanggal = tanggal_mulai + timedelta(days=nomor_hari)
                hari_libur_hari_ini = [
                    libur for libur in semua_hari_libur
                    if libur['tanggal_mulai'] <= tanggal
                    and libur['tanggal_selesai'] >= tanggal
                ]
                jadwal_hari_ini = [
                    jadwal for jadwal in semua_jadwal
                    if (
                        indeks_hari.get(
                            (jadwal.get('hari') or '').strip().lower()
                        ) == tanggal.weekday()
                        and (
                            jadwal['tanggal_mulai'] is None
                            or jadwal['tanggal_mulai'] <= tanggal
                        )
                        and (
                            jadwal['tanggal_selesai'] is None
                            or jadwal['tanggal_selesai'] >= tanggal
                        )
                    )
                ]

                jadwal_mingguan.append({
                    'tanggal': tanggal,
                    'hari': nama_hari[tanggal.weekday()][0],
                    'hari_libur': hari_libur_hari_ini,
                    'jadwal': [] if hari_libur_hari_ini else jadwal_hari_ini
                })

        return render_template(
            'siswa/jadwal_siswa.html',
            jadwal_mingguan=jadwal_mingguan,
            minggu=minggu,
            tanggal_mulai=tanggal_mulai,
            tanggal_selesai=tanggal_selesai
        )

    except Exception:
        traceback.print_exc()
        return 'Gagal mengambil jadwal pelajaran siswa.', 500

    finally:
        if conn:
            conn.close()


@app.route('/form-keterangan')
def form_keterangan():
    if 'nisn' not in session:
        return redirect(url_for('index'))

    conn = None

    try:
        conn = get_db_connection()
        with conn.cursor() as cursor:
            cursor.execute("""
                SELECT
                    keterangan,
                    tanggal,
                    alasan,
                    status_pengajuan
                FROM keterangan_absensi
                WHERE nisn = %s
                ORDER BY tanggal DESC, dibuat_pada DESC
            """, (session['nisn'],))
            riwayat_pengajuan = cursor.fetchall()

        return render_template(
            'siswa/form_keterangan.html',
            riwayat_pengajuan=riwayat_pengajuan
        )

    except Exception:
        traceback.print_exc()
        return 'Gagal membuka halaman pengajuan sakit/izin.', 500

    finally:
        if conn:
            conn.close()
# ==========================================
# 4. DASHBOARD SISWA
# ==========================================



@app.route('/verifikasi-absen-siswa')
@app.route('/dashboard')
def verifikasi_absen_siswa():

    if 'nisn' not in session:
        return redirect(url_for('index'))

    conn = None

    try:
        conn = get_db_connection()

        daftar_hari = [
            'Senin', 'Selasa', 'Rabu', 'Kamis',
            'Jumat', 'Sabtu', 'Minggu'
        ]

        waktu_sekarang = datetime.now()
        hari_ini = daftar_hari[waktu_sekarang.weekday()]
        tanggal_hari_ini = waktu_sekarang.date()
        jam_sekarang = waktu_sekarang.time()
        id_jadwal = request.args.get('id_jadwal', type=int)
        jenis_absensi = request.args.get('jenis_absensi')
        if jenis_absensi not in ('Masuk', 'Pulang'):
            jenis_absensi = None

        with conn.cursor() as cursor:

            # Mengambil kelas siswa yang sedang login
            cursor.execute("""
                SELECT kelas_id
                FROM siswa
                WHERE NISN = %s
            """, (session['nisn'],))

            data_siswa = cursor.fetchone()

            if not data_siswa or not data_siswa['kelas_id']:
                return 'Data kelas siswa belum tersedia.', 404

            hari_libur = ambil_hari_libur_pada_tanggal(
                cursor, tanggal_hari_ini
            )
            status_jadwal = _status_jadwal_absensi(cursor)
            absensi_masuk_tersedia = (
                not hari_libur and status_jadwal['masuk_tersedia']
            )
            absensi_pulang_tersedia = (
                not hari_libur and status_jadwal['pulang_tersedia']
            )
            if jenis_absensi == 'Masuk' and not absensi_masuk_tersedia:
                return redirect(url_for('dashboard_siswa'))
            if jenis_absensi == 'Pulang' and not absensi_pulang_tersedia:
                return redirect(url_for('dashboard_siswa'))

            if jenis_absensi == 'Pulang':
                absensi_tersedia = absensi_pulang_tersedia
            elif jenis_absensi == 'Masuk':
                absensi_tersedia = absensi_masuk_tersedia
            else:
                absensi_tersedia = not hari_libur

            if hari_libur and id_jadwal is not None:
                absensi_tersedia = False

            id_kelas = data_siswa['kelas_id']

            # Mengambil pengaturan GPS
            cursor.execute("""
                SELECT *
                FROM pengaturan_gps
                ORDER BY id DESC
                LIMIT 1
            """)

            pengaturan_gps = cursor.fetchone()

            # Mengambil jadwal yang sedang berlangsung
            cursor.execute("""
                SELECT
                    jp.id_jadwal,
                    jp.hari,
                    jp.jam_mulai,
                    jp.jam_selesai,
                    mp.nama_mapel,
                    g.nama_lengkap AS nama_guru,
                    k.nama_kelas,
                    ap.status AS status_absensi,
                    ap.waktu_absen
                FROM jadwal_pelajaran jp
                JOIN mata_pelajaran mp
                    ON jp.id_mapel = mp.id_mapel
                JOIN guru g
                    ON jp.id_guru = g.id_guru
                JOIN kelas k
                    ON jp.id_kelas = k.id_kelas
                LEFT JOIN absensi_pelajaran ap
                    ON ap.id_mapel = jp.id_mapel
                    AND ap.nisn = %s
                    AND ap.tanggal = %s
                WHERE jp.id_kelas = %s
                  AND jp.hari = %s
                  AND jp.jam_mulai <= %s
                  AND jp.jam_selesai > %s
                  AND (
                      jp.tanggal_mulai IS NULL
                      OR jp.tanggal_mulai <= %s
                  )
                  AND (
                      jp.tanggal_selesai IS NULL
                      OR jp.tanggal_selesai >= %s
                  )
                ORDER BY jp.jam_mulai ASC
            """, (
                session['nisn'],
                tanggal_hari_ini,
                id_kelas,
                hari_ini,
                jam_sekarang,
                jam_sekarang,
                tanggal_hari_ini,
                tanggal_hari_ini
            ))

            jadwal_pelajaran = cursor.fetchall()
            if hari_libur:
                jadwal_pelajaran = []
            if id_jadwal is not None:
                jadwal_dipilih = next(
                    (
                        jadwal for jadwal in jadwal_pelajaran
                        if jadwal['id_jadwal'] == id_jadwal
                    ),
                    None
                )
                absensi_tersedia = (
                    not hari_libur
                    and jadwal_dipilih is not None
                )
                if not absensi_tersedia:
                    return redirect(url_for('halaman_absen_pelajaran'))
                if jadwal_dipilih['status_absensi']:
                    return redirect(url_for('halaman_absen_pelajaran'))

                lokasi_guru = _ambil_lokasi_guru_pelajaran_aktif(
                    cursor,
                    id_jadwal,
                    session['nisn'],
                    tanggal_hari_ini,
                    hari_ini,
                    jam_sekarang
                )
                if not lokasi_guru:
                    return redirect(url_for('halaman_absen_pelajaran'))

            # DEBUG DASHBOARD
            print("\n========== DEBUG DASHBOARD SISWA ==========")
            print("NISN LOGIN:", session['nisn'])
            print("ID KELAS SISWA:", id_kelas)
            print("HARI SEKARANG:", hari_ini)
            print("JAM SEKARANG:", jam_sekarang)
            print("JADWAL AKTIF:", jadwal_pelajaran)
            print("===========================================\n")

        return render_template(
            'siswa/verifikasi_absen_siswa.html',
            pengaturan_gps=pengaturan_gps,
            jadwal_pelajaran=jadwal_pelajaran,
            hari_ini=hari_ini,
            id_jadwal=id_jadwal,
            absensi_tersedia=absensi_tersedia,
            jenis_absensi=jenis_absensi,
            hari_libur=hari_libur,
            absensi_masuk_aktif=status_jadwal['masuk_aktif'],
            absensi_pulang_aktif=status_jadwal['pulang_aktif'],
            absensi_masuk_tersedia=absensi_masuk_tersedia,
            absensi_pulang_tersedia=absensi_pulang_tersedia
        )

    except Exception:
        print("ERROR DASHBOARD SISWA")
        traceback.print_exc()
        return 'Terjadi kesalahan saat membuka dashboard siswa.', 500

    finally:
        if conn:
            conn.close()


@app.route(
    '/siswa/absen-pelajaran/<int:id_jadwal>/lokasi-guru',
    methods=['GET']
)
def lokasi_guru_pelajaran(id_jadwal):
    if 'nisn' not in session:
        return jsonify({
            'success': False,
            'message': 'Silakan login kembali.'
        }), 401

    conn = None

    try:
        waktu_sekarang = datetime.now()
        daftar_hari = [
            'Senin', 'Selasa', 'Rabu', 'Kamis',
            'Jumat', 'Sabtu', 'Minggu'
        ]
        hari_ini = daftar_hari[waktu_sekarang.weekday()]

        conn = get_db_connection()
        with conn.cursor() as cursor:
            hari_libur = ambil_hari_libur_pada_tanggal(
                cursor, waktu_sekarang.date()
            )
            lokasi_guru = None
            if not hari_libur:
                lokasi_guru = _ambil_lokasi_guru_pelajaran_aktif(
                    cursor,
                    id_jadwal,
                    session['nisn'],
                    waktu_sekarang.date(),
                    hari_ini,
                    waktu_sekarang.time()
                )

        if (
            not lokasi_guru
            or lokasi_guru.get('latitude') is None
            or lokasi_guru.get('longitude') is None
        ):
            return jsonify({
                'success': False,
                'message': 'Guru belum memulai pelajaran atau lokasinya tidak tersedia.'
            }), 409

        response = jsonify({
            'success': True,
            'latitude': float(lokasi_guru['latitude']),
            'longitude': float(lokasi_guru['longitude'])
        })
        response.headers['Cache-Control'] = 'no-store'
        return response

    except Exception:
        print('ERROR MENGAMBIL LOKASI GURU UNTUK ABSENSI PELAJARAN')
        traceback.print_exc()
        return jsonify({
            'success': False,
            'message': 'Gagal mengambil lokasi guru.'
        }), 500

    finally:
        if conn:
            conn.close()



@app.route('/verifikasi_wajah', methods=['POST'])
def verifikasi_wajah():

    if 'nisn' not in session:
        return jsonify({
            'berhasil': False,
            'pesan': 'Silakan login terlebih dahulu.'
        }), 401

    foto_sementara = None
    conn = None

    try:
        data = request.get_json(silent=True)
        gambar = data.get('gambar') if data else None

        if not gambar or ',' not in gambar:
            return jsonify({
                'berhasil': False,
                'pesan': 'Gambar kamera tidak ditemukan.'
            }), 400

        # Mengambil data siswa yang sedang login
        conn = get_db_connection()

        with conn.cursor() as cursor:
            hari_libur = ambil_hari_libur_pada_tanggal(
                cursor, datetime.now().date()
            )
            if hari_libur:
                session.pop('face_verified_at', None)
                return jsonify({
                    'berhasil': False,
                    'pesan': (
                        'Sekolah sedang libur. '
                        + _pesan_hari_libur(hari_libur)
                    )
                }), 403

            cursor.execute(
                """
                SELECT NISN, Nama_Lengkap, foto_wajah
                FROM siswa
                WHERE NISN = %s
                """,
                (session['nisn'],)
            )

            siswa = cursor.fetchone()

        if not siswa or not siswa.get('foto_wajah'):
            session.pop('face_verified_at', None)

            return jsonify({
                'berhasil': False,
                'pesan': 'Wajah belum terdaftar. Silakan registrasi terlebih dahulu.'
            })

        # Mengambil lokasi foto registrasi
        foto_terdaftar = siswa['foto_wajah'].replace('\\', '/')

        if not os.path.isabs(foto_terdaftar):
            foto_terdaftar = os.path.join(
                app.root_path,
                foto_terdaftar
            )

        foto_terdaftar = os.path.abspath(foto_terdaftar)

        folder_upload = os.path.abspath(
            os.path.join(
                app.root_path,
                'static',
                'uploads'
            )
        )

        # Memastikan foto berada dalam folder uploads
        if os.path.commonpath(
            [folder_upload, foto_terdaftar]
        ) != folder_upload:
            session.pop('face_verified_at', None)

            return jsonify({
                'berhasil': False,
                'pesan': 'Lokasi foto registrasi tidak valid.'
            })

        if not os.path.isfile(foto_terdaftar):
            session.pop('face_verified_at', None)

            return jsonify({
                'berhasil': False,
                'pesan': 'Foto registrasi tidak ditemukan.'
            })

        # Mengubah gambar kamera menjadi file sementara
        gambar_base64 = gambar.split(',', 1)[1]

        isi_gambar = base64.b64decode(
            gambar_base64,
            validate=True
        )

        if not isi_gambar or len(isi_gambar) > 5 * 1024 * 1024:
            return jsonify({
                'berhasil': False,
                'pesan': 'Ukuran gambar kamera tidak valid.'
            }), 400

        with tempfile.NamedTemporaryFile(
            suffix='.jpg',
            delete=False
        ) as file:
            file.write(isi_gambar)
            foto_sementara = file.name

        # Membandingkan kamera hanya dengan foto siswa yang sedang login.
        cocok = kenali_wajah(
            foto_sementara,
            foto_terdaftar
        )

        if cocok:

            # Menyimpan waktu verifikasi di session server
            session['face_verified_at'] = time.time()

            return jsonify({
                'berhasil': True,
                'nama': siswa['Nama_Lengkap'],
                'pesan': 'Wajah berhasil dikenali!'
            })

        # Jika wajah tidak cocok, hapus status verifikasi
        session.pop('face_verified_at', None)

        return jsonify({
            'berhasil': False,
            'pesan': 'Wajah tidak dikenali! Silakan gunakan wajah yang terdaftar.'
        })

    except (ValueError, binascii.Error):
        session.pop('face_verified_at', None)

        return jsonify({
            'berhasil': False,
            'pesan': 'Format gambar tidak valid.'
        }), 400

    except Exception:
        session.pop('face_verified_at', None)

        print("--- ERROR VERIFIKASI WAJAH ---")
        traceback.print_exc()

        return jsonify({
            'berhasil': False,
            'pesan': 'Terjadi kesalahan saat memeriksa wajah.'
        }), 500

    finally:

        if foto_sementara and os.path.exists(foto_sementara):
            os.remove(foto_sementara)

        if conn:
            conn.close()
# ==========================================
# 5. REGISTRASI SISWA DAN FOTO WAJAH
# ==========================================


@app.route('/register', methods=['GET', 'POST'])
def register():

    conn = None
    foto_path = None

    try:
        conn = get_db_connection()

        # Mengambil daftar kelas dari database
        with conn.cursor() as cursor:
            cursor.execute("""
                SELECT id_kelas, nama_kelas
                FROM kelas
                ORDER BY tingkat ASC, nama_kelas ASC
            """)
            daftar_kelas = cursor.fetchall()

        if request.method == 'POST':

            # Mengambil data dari formulir
            nisn = request.form.get('nisn', '').strip()
            nama = request.form.get('nama', '').strip()
            password = request.form.get('password', '')
            email = request.form.get('email', '').strip()
            kelas_id = request.form.get('kelas_id', '').strip()
            foto_base64 = request.form.get('foto_wajah', '')

            # Memastikan seluruh data diisi
            if not all([
                nisn, nama, password, email,
                kelas_id, foto_base64
            ]):
                raise ValueError(
                    "Semua data termasuk pilihan kelas dan foto wajah wajib diisi."
                )

            # Membuat password hash
            password_hash = generate_password_hash(password)

            # Memastikan kelas benar-benar tersedia
            with conn.cursor() as cursor:
                cursor.execute("""
                    SELECT id_kelas
                    FROM kelas
                    WHERE id_kelas = %s
                """, (kelas_id,))

                kelas_valid = cursor.fetchone()

            if not kelas_valid:
                raise ValueError("Kelas yang dipilih tidak ditemukan.")

            # Memeriksa format foto
            if ',' not in foto_base64:
                raise ValueError("Format foto wajah tidak valid.")

            header, encoded = foto_base64.split(',', 1)

            if not header.startswith('data:image/png;base64'):
                raise ValueError("Foto harus menggunakan format PNG.")

            data_gambar = base64.b64decode(
                encoded,
                validate=True
            )

            if not data_gambar or len(data_gambar) > 5 * 1024 * 1024:
                raise ValueError("Ukuran foto tidak valid.")

            # Membuat folder upload
            folder_upload = os.path.join(
                app.root_path,
                'static',
                'uploads'
            )

            os.makedirs(folder_upload, exist_ok=True)

            # Nama foto berdasarkan NISN
            nama_file_foto = f"{nisn}.png"

            lokasi_foto = os.path.join(
                folder_upload,
                nama_file_foto
            )

            with open(lokasi_foto, 'wb') as file:
                file.write(data_gambar)

            foto_path = f"static/uploads/{nama_file_foto}"

            # Menyimpan data siswa beserta password hash dan kelasnya
            with conn.cursor() as cursor:
                sql = """
                    INSERT INTO siswa
                    (
                        NISN,
                        password,
                        Nama_Lengkap,
                        Email,
                        foto_wajah,
                        kelas_id
                    )
                    VALUES (%s, %s, %s, %s, %s, %s)
                """

                cursor.execute(
                    sql,
                    (
                        nisn,
                        password_hash,
                        nama,
                        email,
                        foto_path,
                        kelas_id
                    )
                )

            conn.commit()

            return """
                <script>
                    alert('Pendaftaran berhasil! Silakan login.');
                    window.location.href = '/';
                </script>
            """

        # Menampilkan halaman registrasi beserta daftar kelas
        return render_template(
            'siswa/register.html',
            daftar_kelas=daftar_kelas
        )

    except Exception as error:

        if conn:
            conn.rollback()

        print("--- ERROR REGISTRASI ---")
        traceback.print_exc()

        pesan_error = str(error).replace("'", "")

        if request.method == 'POST':
            return f"""
                <script>
                    alert('Pendaftaran gagal: {pesan_error}');
                    window.location.href = '/register';
                </script>
            """

        return "Gagal membuka halaman registrasi. Periksa koneksi database.", 500

    finally:
        if conn:
            conn.close()



@app.route('/absen', methods=['POST'])
def absen():

    if 'nisn' not in session:
        return redirect(url_for('index'))

    # Memastikan wajah sudah diverifikasi oleh server
    waktu_verifikasi = session.get('face_verified_at')

    if not waktu_verifikasi:
        return render_template(
            'siswa/notifikasi_absensi.html',
            tipe='error',
            judul='Verifikasi Wajah Diperlukan',
            deskripsi='Absensi belum dapat dilakukan.',
            label='VERIFIKASI GAGAL',
            pesan='Silakan lakukan pemindaian wajah terlebih dahulu.'
        )

    # Memastikan verifikasi belum kedaluwarsa
    if time.time() - waktu_verifikasi > BATAS_VERIFIKASI_WAJAH:
        session.pop('face_verified_at', None)

        return render_template(
            'siswa/notifikasi_absensi.html',
            tipe='warning',
            judul='Verifikasi Wajah Kedaluwarsa',
            deskripsi='Waktu verifikasi wajah telah habis.',
            label='VERIFIKASI KEDALUWARSA',
            pesan='Silakan pindai wajah kembali sebelum melakukan absensi.'
        )

    nisn = session['nisn']

    # Mengambil jenis absensi Masuk atau Pulang
    jenis_absensi = request.form.get('jenis_absensi')

    if jenis_absensi not in ['Masuk', 'Pulang']:
        return render_template(
            'siswa/notifikasi_absensi.html',
            tipe='error',
            judul='Jenis Absensi Tidak Valid',
            deskripsi='Permintaan absensi tidak dapat diproses.',
            label='PERINGATAN',
            pesan='Silakan pilih jenis absensi masuk atau pulang.'
        )

    # Mengambil koordinat GPS dari browser siswa
    latitude = request.form.get('latitude')
    longitude = request.form.get('longitude')
    akurasi_gps = request.form.get('akurasi_gps')

    # Memastikan lokasi GPS tersedia
    if not latitude or not longitude:
        return render_template(
            'siswa/notifikasi_absensi.html',
            tipe='warning',
            judul='Lokasi GPS Belum Tersedia',
            deskripsi='Absensi belum dapat diproses.',
            label='LOKASI TIDAK TERSEDIA',
            pesan='Silakan aktifkan GPS dan izinkan akses lokasi pada browser.'
        )

    # Memvalidasi koordinat GPS
    try:
        latitude = float(latitude)
        longitude = float(longitude)
        akurasi_gps = float(akurasi_gps) if akurasi_gps else None

        if (
            not isfinite(latitude)
            or not isfinite(longitude)
            or not (-90 <= latitude <= 90 and -180 <= longitude <= 180)
        ):
            raise ValueError("Koordinat GPS tidak valid")

        if (
            akurasi_gps is not None
            and (not isfinite(akurasi_gps) or akurasi_gps < 0)
        ):
            raise ValueError("Akurasi GPS tidak valid")

    except (ValueError, TypeError):
        return render_template(
            'siswa/notifikasi_absensi.html',
            tipe='error',
            judul='Koordinat GPS Tidak Valid',
            deskripsi='Lokasi yang diterima tidak dapat digunakan.',
            label='GPS TIDAK VALID',
            pesan='Silakan periksa GPS dan coba lakukan absensi kembali.'
        )

    # Mengambil waktu absensi
    waktu_obj = datetime.now()
    waktu_sekarang = waktu_obj.strftime('%Y-%m-%d %H:%M:%S')

    # Format tanggal dalam bahasa Indonesia
    nama_bulan = [
        'Januari', 'Februari', 'Maret', 'April',
        'Mei', 'Juni', 'Juli', 'Agustus',
        'September', 'Oktober', 'November', 'Desember'
    ]

    tanggal_absen = (
        f"{waktu_obj.day} {nama_bulan[waktu_obj.month - 1]} "
        f"{waktu_obj.year}"
    )

    jam_absen = waktu_obj.strftime('%H:%M:%S') + ' WIB'

    status_kehadiran = request.form.get('status', 'Hadir')

    conn = None

    try:
        conn = get_db_connection()

        with conn.cursor() as cursor:
            hari_libur = ambil_hari_libur_pada_tanggal(
                cursor, waktu_obj.date()
            )
            if hari_libur:
                return render_template(
                    'siswa/notifikasi_absensi.html',
                    tipe='warning',
                    judul='Sekolah Sedang Libur',
                    deskripsi='Absensi tidak dapat dilakukan pada hari libur.',
                    label='HARI LIBUR',
                    pesan=_pesan_hari_libur(hari_libur)
                )

            status_jadwal = _status_jadwal_absensi(cursor)
            jadwal_absensi_tersedia = (
                status_jadwal['masuk_tersedia']
                if jenis_absensi == 'Masuk'
                else status_jadwal['pulang_tersedia']
            )
            if not jadwal_absensi_tersedia:
                return redirect(url_for('dashboard_siswa'))

            cursor.execute("""
                SELECT
                    latitude_sekolah,
                    longitude_sekolah,
                    radius_absensi,
                    status_gps
                FROM pengaturan_gps
                ORDER BY id DESC
                LIMIT 1
            """)

            pengaturan_gps = cursor.fetchone()
            if not pengaturan_gps:
                return render_template(
                    'siswa/notifikasi_absensi.html',
                    tipe='warning',
                    judul='Pengaturan GPS Belum Tersedia',
                    deskripsi='Absensi masuk dan pulang belum dapat dilakukan.',
                    label='GPS BELUM DIATUR',
                    pesan='Admin perlu mengatur titik dan radius GPS sekolah.'
                )

            try:
                status_gps = int(pengaturan_gps.get('status_gps') or 0)
                latitude_sekolah = float(
                    pengaturan_gps['latitude_sekolah']
                )
                longitude_sekolah = float(
                    pengaturan_gps['longitude_sekolah']
                )
                radius_absensi = float(pengaturan_gps['radius_absensi'])
            except (KeyError, TypeError, ValueError):
                return render_template(
                    'siswa/notifikasi_absensi.html',
                    tipe='error',
                    judul='Pengaturan GPS Tidak Valid',
                    deskripsi='Absensi masuk dan pulang belum dapat dilakukan.',
                    label='GPS TIDAK VALID',
                    pesan='Admin perlu memeriksa kembali pengaturan GPS sekolah.'
                )

            if status_gps != 1:
                return render_template(
                    'siswa/notifikasi_absensi.html',
                    tipe='warning',
                    judul='Validasi GPS Dinonaktifkan',
                    deskripsi='Absensi masuk dan pulang belum dapat dilakukan.',
                    label='GPS NONAKTIF',
                    pesan='Admin perlu mengaktifkan validasi GPS sekolah.'
                )

            if (
                not isfinite(latitude_sekolah)
                or not isfinite(longitude_sekolah)
                or not isfinite(radius_absensi)
                or not (-90 <= latitude_sekolah <= 90)
                or not (-180 <= longitude_sekolah <= 180)
                or radius_absensi <= 0
            ):
                return render_template(
                    'siswa/notifikasi_absensi.html',
                    tipe='error',
                    judul='Pengaturan GPS Tidak Valid',
                    deskripsi='Absensi masuk dan pulang belum dapat dilakukan.',
                    label='GPS TIDAK VALID',
                    pesan='Admin perlu memeriksa kembali titik dan radius GPS sekolah.'
                )

            jarak_sekolah = _hitung_jarak_meter(
                latitude,
                longitude,
                latitude_sekolah,
                longitude_sekolah
            )
            if jarak_sekolah > radius_absensi:
                return render_template(
                    'siswa/notifikasi_absensi.html',
                    tipe='warning',
                    judul='Di Luar Area Sekolah',
                    deskripsi='Absensi masuk atau pulang ditolak.',
                    label='LOKASI DITOLAK',
                    pesan=(
                        f'Jarak kamu sekitar {round(jarak_sekolah)} meter '
                        f'dari titik sekolah. Batas absensi adalah '
                        f'{round(radius_absensi)} meter.'
                    )
                )

            # Mengambil nama siswa
            cursor.execute(
                "SELECT Nama_Lengkap FROM siswa WHERE NISN = %s",
                (nisn,)
            )

            data_siswa = cursor.fetchone()
            nama_siswa = (
                data_siswa['Nama_Lengkap']
                if data_siswa else 'Siswa'
            )

            # Memeriksa apakah siswa sudah absen
            # dengan jenis yang sama pada hari ini
            cursor.execute("""
                SELECT id FROM absensi
                WHERE nisn = %s
                  AND jenis_absensi = %s
                  AND DATE(waktu) = CURDATE()
                LIMIT 1
            """, (nisn, jenis_absensi))

            absensi_sudah_ada = cursor.fetchone()

            if absensi_sudah_ada:
                return render_template(
                    'siswa/notifikasi_absensi.html',
                    tipe='warning',
                    judul='Absensi Sudah Tercatat',
                    deskripsi='Kamu sudah melakukan absensi hari ini.',
                    label='ABSENSI DUPLIKAT',
                    pesan=f'Absensi {jenis_absensi} hari ini sudah tercatat.'
                )

            # Menyimpan absensi beserta jenis dan koordinat GPS
            sql = """
                INSERT INTO absensi
                (nisn, waktu, status, jenis_absensi,
                 latitude, longitude, akurasi_gps)
                VALUES (%s, %s, %s, %s, %s, %s, %s)
            """

            cursor.execute(
                sql,
                (
                    nisn,
                    waktu_sekarang,
                    status_kehadiran,
                    jenis_absensi,
                    latitude,
                    longitude,
                    akurasi_gps
                )
            )

            conn.commit()

        # Verifikasi hanya berlaku untuk satu kali absensi
        session.pop('face_verified_at', None)

        # Menampilkan halaman absensi berhasil
        return render_template(
            'siswa/absensi_berhasil.html',
            nama_siswa=nama_siswa,
            tanggal_absen=tanggal_absen,
            jam_absen=jam_absen,
            status_kehadiran=status_kehadiran
        )

    
    except Exception as e:
        if conn:
            conn.rollback()

        print("--- ERROR ABSENSI ---")
        traceback.print_exc()

        # Menangani absensi ganda dari database
        if getattr(e, 'args', [None])[0] == 1062:
            return render_template(
                'siswa/notifikasi_absensi.html',
                tipe='warning',
                judul='Absensi Sudah Tercatat',
                deskripsi='Kamu sudah melakukan absensi hari ini.',
                label='ABSENSI DUPLIKAT',
                pesan=f'Absensi {jenis_absensi} hari ini sudah tercatat.'
            )

        return render_template(
            'siswa/notifikasi_absensi.html',
            tipe='error',
            judul='Absensi Gagal Disimpan',
            deskripsi='Terjadi kesalahan saat menyimpan data absensi.',
            label='GAGAL',
            pesan='Silakan coba kembali. Jika masalah berlanjut, hubungi admin.'
        )


    finally:
        if conn:
            conn.close()


@app.route('/absen_pelajaran/<int:id_jadwal>', methods=['POST'])
def absen_pelajaran(id_jadwal):

    if 'nisn' not in session:
        return redirect(url_for('index'))

    # Memastikan wajah sudah diverifikasi
    waktu_verifikasi = session.get('face_verified_at')

    if not waktu_verifikasi:
        return render_template(
            'siswa/notifikasi_absensi.html',
            tipe='error',
            judul='Verifikasi Wajah Diperlukan',
            deskripsi='Absensi belum dapat dilakukan.',
            label='VERIFIKASI GAGAL',
            pesan='Silakan lakukan pemindaian wajah terlebih dahulu.'
        )

    # Memeriksa masa berlaku verifikasi wajah
    if time.time() - waktu_verifikasi > BATAS_VERIFIKASI_WAJAH:
        session.pop('face_verified_at', None)

        return render_template(
            'siswa/notifikasi_absensi.html',
            tipe='warning',
            judul='Verifikasi Wajah Kedaluwarsa',
            deskripsi='Waktu verifikasi wajah telah habis.',
            label='VERIFIKASI KEDALUWARSA',
            pesan='Silakan pindai wajah kembali sebelum melakukan absensi.'
        )

    nisn = session['nisn']

    # Mengambil koordinat GPS
    latitude = request.form.get('latitude')
    longitude = request.form.get('longitude')
    akurasi_gps = request.form.get('akurasi_gps')

    if not latitude or not longitude:
        return render_template(
            'siswa/notifikasi_absensi.html',
            tipe='warning',
            judul='Lokasi GPS Belum Tersedia',
            deskripsi='Absensi belum dapat diproses.',
            label='LOKASI TIDAK TERSEDIA',
            pesan='Aktifkan GPS dan izinkan akses lokasi pada browser.'
        )

    # Validasi koordinat
    try:
        latitude = float(latitude)
        longitude = float(longitude)
        akurasi_gps = float(akurasi_gps) if akurasi_gps else None

        if not (-90 <= latitude <= 90 and -180 <= longitude <= 180):
            raise ValueError("Koordinat tidak valid")

        if akurasi_gps is not None and akurasi_gps < 0:
            raise ValueError("Akurasi GPS tidak valid")

    except (ValueError, TypeError):
        return render_template(
            'siswa/notifikasi_absensi.html',
            tipe='error',
            judul='Koordinat GPS Tidak Valid',
            deskripsi='Lokasi yang diterima tidak dapat digunakan.',
            label='GPS TIDAK VALID',
            pesan='Silakan periksa GPS dan coba kembali.'
        )

    conn = None

    try:
        conn = get_db_connection()

        waktu_obj = datetime.now()
        tanggal_hari_ini = waktu_obj.date()
        jam_sekarang = waktu_obj.time()

        with conn.cursor() as cursor:
            hari_libur = ambil_hari_libur_pada_tanggal(
                cursor, tanggal_hari_ini
            )
            if hari_libur:
                return render_template(
                    'siswa/notifikasi_absensi.html',
                    tipe='warning',
                    judul='Sekolah Sedang Libur',
                    deskripsi='Absensi pelajaran tidak dapat dilakukan pada hari libur.',
                    label='HARI LIBUR',
                    pesan=_pesan_hari_libur(hari_libur)
                )

            # Mengambil kelas siswa
            cursor.execute("""
                SELECT kelas_id, Nama_Lengkap
                FROM siswa
                WHERE NISN = %s
            """, (nisn,))

            data_siswa = cursor.fetchone()

            if not data_siswa or not data_siswa['kelas_id']:
                return render_template(
                    'siswa/notifikasi_absensi.html',
                    tipe='error',
                    judul='Data Siswa Tidak Ditemukan',
                    deskripsi='Absensi tidak dapat diproses.',
                    label='DATA TIDAK VALID',
                    pesan='Data kelas siswa belum tersedia.'
                )

            id_kelas = data_siswa['kelas_id']
            nama_siswa = data_siswa['Nama_Lengkap']

            # Mengambil jadwal yang akan diabsen
            daftar_hari = [
                'Senin', 'Selasa', 'Rabu', 'Kamis',
                'Jumat', 'Sabtu', 'Minggu'
            ]

            hari_ini = daftar_hari[waktu_obj.weekday()]

            cursor.execute("""
                SELECT
                    jp.id_jadwal,
                    jp.id_kelas,
                    jp.id_mapel,
                    jp.hari,
                    jp.jam_mulai,
                    jp.jam_selesai,
                    jp.tanggal_mulai,
                    jp.tanggal_selesai,
                    mp.nama_mapel
                FROM jadwal_pelajaran jp
                JOIN mata_pelajaran mp
                    ON jp.id_mapel = mp.id_mapel
                WHERE jp.id_jadwal = %s
                  AND jp.id_kelas = %s
                  AND jp.hari = %s
                  AND jp.jam_mulai <= %s
                  AND jp.jam_selesai > %s
                  AND (
                      jp.tanggal_mulai IS NULL
                      OR jp.tanggal_mulai <= %s
                  )
                  AND (
                      jp.tanggal_selesai IS NULL
                      OR jp.tanggal_selesai >= %s
                  )
                LIMIT 1
            """, (
                id_jadwal,
                id_kelas,
                hari_ini,
                jam_sekarang,
                jam_sekarang,
                tanggal_hari_ini,
                tanggal_hari_ini
            ))

            jadwal = cursor.fetchone()

            if not jadwal:
                return render_template(
                    'siswa/notifikasi_absensi.html',
                    tipe='warning',
                    judul='Jadwal Tidak Aktif',
                    deskripsi='Absensi untuk pelajaran ini belum dapat dilakukan.',
                    label='JADWAL TIDAK AKTIF',
                    pesan='Absen hanya dapat dilakukan selama jam pelajaran berlangsung.'
                )

            # Sesi aktif guru menjadi izin absensi dan sumber titik GPS.
            lokasi_guru = _ambil_lokasi_guru_pelajaran_aktif(
                cursor,
                id_jadwal,
                nisn,
                tanggal_hari_ini,
                hari_ini,
                jam_sekarang
            )
            if not lokasi_guru:
                return render_template(
                    'siswa/notifikasi_absensi.html',
                    tipe='warning',
                    judul='Guru Belum Memulai Pelajaran',
                    deskripsi='Absensi belum mendapat izin dari guru.',
                    label='MENUNGGU GURU',
                    pesan='Guru harus memulai pelajaran dan mengaktifkan GPS terlebih dahulu.'
                )

            # Radius admin tetap digunakan, tetapi titik tengahnya adalah GPS guru.
            cursor.execute("""
                SELECT radius_absensi_guru
                FROM pengaturan_gps
                ORDER BY id DESC
                LIMIT 1
            """)

            pengaturan_radius = cursor.fetchone()

            if (
                not pengaturan_radius
                or pengaturan_radius.get('radius_absensi_guru') is None
                or float(pengaturan_radius['radius_absensi_guru']) <= 0
            ):
                return render_template(
                    'siswa/notifikasi_absensi.html',
                    tipe='warning',
                    judul='Radius Absensi Pelajaran Belum Diatur',
                    deskripsi='Absensi belum dapat dilakukan.',
                    label='RADIUS TIDAK VALID',
                    pesan='Admin perlu mengatur radius absensi pelajaran untuk guru.'
                )

            lat_guru = float(lokasi_guru['latitude'])
            lon_guru = float(lokasi_guru['longitude'])
            radius = float(pengaturan_radius['radius_absensi_guru'])

            # Menghitung jarak siswa ke titik GPS guru yang terkunci.
            jarak = _hitung_jarak_meter(
                latitude,
                longitude,
                lat_guru,
                lon_guru
            )

            if jarak > radius:
                return render_template(
                    'siswa/notifikasi_absensi.html',
                    tipe='warning',
                    judul='Di Luar Area Guru',
                    deskripsi='Lokasi kamu tidak memenuhi ketentuan absensi.',
                    label='LOKASI DITOLAK',
                    pesan='Kamu berada di luar radius lokasi guru.'
                )

            # Satu siswa hanya dapat absen sekali untuk mapel yang sama per hari.
            cursor.execute("""
                SELECT id_absensi_pelajaran
                FROM absensi_pelajaran
                WHERE id_mapel = %s
                  AND nisn = %s
                  AND tanggal = %s
                LIMIT 1
            """, (
                jadwal['id_mapel'],
                nisn,
                tanggal_hari_ini
            ))

            absensi_sudah_ada = cursor.fetchone()

            if absensi_sudah_ada:
                return render_template(
                    'siswa/notifikasi_absensi.html',
                    tipe='warning',
                    judul='Absensi Mata Pelajaran Sudah Tercatat',
                    deskripsi=(
                        'Kamu sudah absen pada mata pelajaran ini hari ini.'
                    ),
                    label='ABSENSI DUPLIKAT',
                    pesan=(
                        f'Absensi {jadwal["nama_mapel"]} hari ini sudah '
                        'tercatat. Satu mata pelajaran hanya dapat diabsen '
                        'satu kali dalam sehari.'
                    )
                )

            # Menyimpan absensi mata pelajaran
            cursor.execute("""
                INSERT INTO absensi_pelajaran
                (
                    id_jadwal, id_mapel, nisn, tanggal, waktu_absen, status,
                    latitude, longitude, akurasi_gps
                )
                VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s)
            """, (
                id_jadwal,
                jadwal['id_mapel'],
                nisn,
                tanggal_hari_ini,
                waktu_obj.strftime('%H:%M:%S'),
                'Hadir',
                latitude,
                longitude,
                akurasi_gps
            ))

            conn.commit()

        # Verifikasi wajah digunakan satu kali
        session.pop('face_verified_at', None)

        nama_bulan = [
            'Januari', 'Februari', 'Maret', 'April',
            'Mei', 'Juni', 'Juli', 'Agustus',
            'September', 'Oktober', 'November', 'Desember'
        ]

        tanggal_absen = (
            f"{waktu_obj.day} {nama_bulan[waktu_obj.month - 1]} "
            f"{waktu_obj.year}"
        )

        jam_absen = waktu_obj.strftime('%H:%M:%S') + ' WIB'

        return render_template(
            'siswa/absensi_berhasil.html',
            nama_siswa=nama_siswa,
            tanggal_absen=tanggal_absen,
            jam_absen=jam_absen,
            status_kehadiran='Hadir'
        )

    except Exception as e:
        if conn:
            conn.rollback()

        print("--- ERROR ABSENSI PELAJARAN ---")
        traceback.print_exc()

        if getattr(e, 'args', [None])[0] == 1062:
            return render_template(
                'siswa/notifikasi_absensi.html',
                tipe='warning',
                judul='Absensi Mata Pelajaran Sudah Tercatat',
                deskripsi=(
                    'Kamu sudah absen pada mata pelajaran ini hari ini.'
                ),
                label='ABSENSI DUPLIKAT',
                pesan=(
                    'Satu mata pelajaran hanya dapat diabsen satu kali '
                    'dalam sehari.'
                )
            )

        return render_template(
            'siswa/notifikasi_absensi.html',
            tipe='error',
            judul='Absensi Gagal Disimpan',
            deskripsi='Terjadi kesalahan saat menyimpan absensi pelajaran.',
            label='GAGAL',
            pesan='Silakan coba kembali atau hubungi admin.'
        )

    finally:
        if conn:
            conn.close()


@app.route('/ajukan-keterangan', methods=['POST'])
def ajukan_keterangan():

    if 'nisn' not in session:
        return redirect(url_for('index'))

    nisn = session['nisn']

    jenis = request.form.get('keterangan')
    tanggal = request.form.get('tanggal')
    alasan = request.form.get('alasan', '').strip()
    foto = request.files.get('foto_bukti')

    # Memeriksa jenis keterangan
    if jenis not in ['Sakit', 'Izin']:
        return "Jenis keterangan tidak valid.", 400

    # Memeriksa tanggal
    try:
        datetime.strptime(tanggal, '%Y-%m-%d')
    except (ValueError, TypeError):
        return "Tanggal tidak valid.", 400

    # Memeriksa alasan
    if not alasan:
        return "Alasan tidak boleh kosong.", 400

    # Memeriksa foto
    if not foto or foto.filename == '':
        return "Foto bukti wajib diunggah.", 400

    ekstensi = os.path.splitext(foto.filename)[1].lower()

    if ekstensi not in ['.jpg', '.jpeg', '.png', '.webp']:
        return "Format foto harus JPG, JPEG, PNG, atau WEBP.", 400

    # Membuat nama file unik
    nama_file = secure_filename(
        f"{nisn}_{uuid.uuid4().hex}{ekstensi}"
    )

    folder_foto = os.path.join(
        app.root_path,
        'static',
        'uploads',
        'keterangan_absensi'
    )

    os.makedirs(folder_foto, exist_ok=True)

    lokasi_foto = os.path.join(folder_foto, nama_file)

    conn = None

    try:
        # Menyimpan foto
        foto.save(lokasi_foto)

        conn = get_db_connection()

        with conn.cursor() as cursor:

            # Memastikan siswa terdaftar
            cursor.execute("""
                SELECT NISN
                FROM siswa
                WHERE NISN = %s
            """, (nisn,))

            siswa = cursor.fetchone()

            if not siswa:
                os.remove(lokasi_foto)
                return "Data siswa tidak ditemukan.", 404

            # Menyimpan pengajuan ke database
            cursor.execute("""
                INSERT INTO keterangan_absensi
    (nisn, tanggal, keterangan, alasan, foto_bukti, status_pengajuan)
    VALUES (%s, %s, %s, %s, %s, 'Menunggu Persetujuan')

    ON DUPLICATE KEY UPDATE
        keterangan = VALUES(keterangan),
        alasan = VALUES(alasan),
        foto_bukti = VALUES(foto_bukti),
        status_pengajuan = 'Menunggu Persetujuan'
            """, (
                 nisn,
    tanggal,
    jenis,
    alasan,
    nama_file
            ))

            conn.commit()

        return render_template(
            'siswa/notifikasi_absensi.html',
            tipe='success',
            judul='Pengajuan Berhasil',
            deskripsi='Keterangan tidak hadir berhasil dikirim.',
            label='PENGAJUAN TERKIRIM',
            pesan='Guru dapat melihat keterangan dan foto bukti yang kamu kirim.'
        )

    except Exception:
        if conn:
            conn.rollback()

        if os.path.exists(lokasi_foto):
            os.remove(lokasi_foto)

        print("--- ERROR PENGAJUAN KETERANGAN ---")
        traceback.print_exc()

        return "Terjadi kesalahan saat mengirim pengajuan.", 500

    finally:
        if conn:
            conn.close()


# ==========================================
# 8. LOGOUT SISWA
# ==========================================

@app.route('/logout')
def logout():

    session.clear()

    return redirect(url_for('index'))

# ==========================================
# LOGIN GURU DAN ADMIN
# ==========================================


@app.route('/login_guru', methods=['GET', 'POST'])
def login_guru():

    if request.method == 'GET':
        conn = get_db_connection()
        try:
            with conn.cursor() as cursor:
                konteks_libur = _konteks_login_hari_libur(cursor)
            return render_template('guru/login_guru.html', **konteks_libur)
        finally:
            conn.close()

    identitas = request.form.get('identitas', '').strip()
    password = request.form.get('password', '')

    conn = None

    try:
        conn = get_db_connection()

        with conn.cursor() as cursor:
            konteks_libur = _konteks_login_hari_libur(cursor)
            if konteks_libur['hari_libur']:
                return render_template(
                    'guru/login_guru.html', **konteks_libur
                )

            cursor.execute("""
                SELECT id_guru, nip, nama_lengkap,
                       email, password_hash, role
                FROM guru
                WHERE email = %s OR nip = %s
                LIMIT 1
            """, (identitas, identitas))

            guru = cursor.fetchone()

        password_cocok = False

        if guru:
            password_db = guru['password_hash'] or ''

            if password_db.startswith(('scrypt:', 'pbkdf2:')):
                password_cocok = check_password_hash(
                    password_db, password
                )
            else:
                password_cocok = (password_db == password)

                if password_cocok:
                    password_baru = generate_password_hash(password)

                    with conn.cursor() as cursor:
                        cursor.execute("""
                            UPDATE guru
                            SET password_hash = %s
                            WHERE id_guru = %s
                        """, (password_baru, guru['id_guru']))

                    conn.commit()

        if not password_cocok:
            return """
            <script>
                alert('Email/NIP atau password salah!');
                window.location.href = '/login_guru';
            </script>
            """

        session.clear()
        session['guru_id'] = guru['id_guru']
        session['nama_guru'] = guru['nama_lengkap']
        session['role'] = guru['role']

        if guru['role'] == 'guru':
            return redirect(url_for('dashboard_guru'))

        return redirect(url_for('dashboard_guru'))

    except Exception:
        if conn:
            conn.rollback()

        print('ERROR LOGIN GURU')
        traceback.print_exc()
        return 'Terjadi kesalahan saat login.', 500

    finally:
        if conn:
            conn.close()



# ==========================================
# LOGOUT GURU DAN ADMIN
# ==========================================

@app.route('/logout_guru')
def logout_guru():
    session.clear()
    return redirect(url_for('login_guru'))


@app.route('/guru/profil', methods=['GET', 'POST'])
def guru_pengaturan_profil():
    if session.get('role') != 'guru' or not session.get('guru_id'):
        return redirect(url_for('login_guru'))

    conn = None
    foto_baru = None
    try:
        conn = get_db_connection()
        with conn.cursor() as cursor:
            cursor.execute("""
                SELECT
                    g.id_guru,
                    g.nip,
                    g.nama_lengkap,
                    g.email,
                    g.password_hash,
                    g.foto_profil,
                    (
                        SELECT GROUP_CONCAT(
                            k.nama_kelas
                            ORDER BY k.tingkat, k.nama_kelas
                            SEPARATOR ', '
                        )
                        FROM kelas k
                        WHERE k.wali_kelas_id = g.id_guru
                    ) AS kelas_wali
                FROM guru g
                WHERE g.id_guru = %s AND g.role = 'guru'
                LIMIT 1
            """, (session['guru_id'],))
            guru = cursor.fetchone()
            if not guru:
                session.clear()
                return redirect(url_for('login_guru'))
            password_db = guru.pop('password_hash', None) or ''

            if request.method == 'POST':
                aksi = request.form.get('aksi', '')
                if aksi == 'profil':
                    nama = request.form.get('nama_lengkap', '').strip()
                    nip = request.form.get('nip', '').strip() or None
                    email = request.form.get('email', '').strip()
                    file_foto = request.files.get('foto_profil')
                    if not nama or not email:
                        flash('Nama lengkap dan email wajib diisi.', 'error')
                        return render_template(
                            'guru/pengaturan_guru.html',
                            guru=guru,
                            kelas_wali=guru['kelas_wali']
                        ), 400

                    foto_path = guru['foto_profil']
                    if file_foto and file_foto.filename:
                        foto_path, foto_baru = simpan_foto_profil(
                            file_foto, f'guru_{guru["id_guru"]}'
                        )

                    cursor.execute("""
                        UPDATE guru
                        SET nama_lengkap = %s, nip = %s, email = %s,
                            foto_profil = %s
                        WHERE id_guru = %s AND role = 'guru'
                    """, (nama, nip, email, foto_path, guru['id_guru']))
                    conn.commit()
                    session['nama_guru'] = nama

                    foto_lama_terhapus = True
                    if foto_baru and guru['foto_profil']:
                        foto_lama_terhapus = hapus_file_foto_profil(
                            guru['foto_profil']
                        )
                    if foto_lama_terhapus:
                        flash('Profil guru berhasil diperbarui.', 'success')
                    else:
                        flash(
                            'Profil diperbarui, tetapi foto profil lama gagal dihapus.',
                            'warning'
                        )
                    return redirect(url_for('guru_pengaturan_profil'))

                if aksi == 'password':
                    password_lama = request.form.get('password_lama', '')
                    password_baru = request.form.get('password_baru', '')
                    konfirmasi = request.form.get('konfirmasi_password', '')
                    if password_db.startswith(('scrypt:', 'pbkdf2:')):
                        password_lama_cocok = check_password_hash(
                            password_db, password_lama
                        )
                    else:
                        password_lama_cocok = password_db == password_lama

                    if not password_lama or not password_baru or not konfirmasi:
                        flash('Semua kolom password wajib diisi.', 'error')
                    elif not password_lama_cocok:
                        flash('Password lama tidak sesuai.', 'error')
                    elif len(password_baru) < 8:
                        flash('Password baru minimal 8 karakter.', 'error')
                    elif password_baru != konfirmasi:
                        flash('Konfirmasi password baru tidak cocok.', 'error')
                    else:
                        cursor.execute("""
                            UPDATE guru
                            SET password_hash = %s
                            WHERE id_guru = %s AND role = 'guru'
                        """, (
                            generate_password_hash(password_baru),
                            guru['id_guru']
                        ))
                        conn.commit()
                        flash('Password berhasil diubah.', 'success')
                    return redirect(url_for('guru_pengaturan_profil'))

                flash('Permintaan pengaturan tidak dikenali.', 'error')
                return redirect(url_for('guru_pengaturan_profil'))

        return render_template(
            'guru/pengaturan_guru.html',
            guru=guru,
            kelas_wali=guru['kelas_wali']
        )
    except ValueError as error:
        if conn:
            conn.rollback()
        if foto_baru:
            hapus_file_foto_profil(foto_baru)
        flash(str(error), 'error')
        return redirect(url_for('guru_pengaturan_profil'))
    except pymysql.err.IntegrityError:
        if conn:
            conn.rollback()
        if foto_baru:
            hapus_file_foto_profil(foto_baru)
        flash('NIP atau email tersebut sudah digunakan akun lain.', 'error')
        return redirect(url_for('guru_pengaturan_profil'))
    except Exception:
        if conn:
            conn.rollback()
        if foto_baru:
            hapus_file_foto_profil(foto_baru)
        print('GAGAL MEMBUKA ATAU MENYIMPAN PENGATURAN GURU.')
        traceback.print_exc()
        return 'Terjadi kesalahan saat menyimpan pengaturan guru.', 500
    finally:
        if conn:
            conn.close()


# ==========================================
# HALAMAN DASHBOARD SEMENTARA
# ==========================================


@app.route('/guru/dashboard')
def dashboard_guru():

    if session.get('role') != 'guru':
        return redirect(url_for('login_guru'))

    conn = None

    try:
        conn = get_db_connection()
        guru_id = session.get('guru_id')

        with conn.cursor() as cursor:
            waktu_dashboard = datetime.now()
            tanggal_dashboard = waktu_dashboard.date()
            daftar_hari = [
                'Senin', 'Selasa', 'Rabu', 'Kamis',
                'Jumat', 'Sabtu', 'Minggu'
            ]
            hari_dashboard = daftar_hari[waktu_dashboard.weekday()]
            hari_libur = ambil_hari_libur_pada_tanggal(
                cursor, tanggal_dashboard
            )
            cursor.execute("""
                SELECT
                    g.foto_profil,
                    (
                        SELECT GROUP_CONCAT(
                            k.nama_kelas
                            ORDER BY k.tingkat, k.nama_kelas
                            SEPARATOR ', '
                        )
                        FROM kelas k
                        WHERE k.wali_kelas_id = g.id_guru
                    ) AS kelas_wali
                FROM guru g
                WHERE g.id_guru = %s AND g.role = 'guru'
                LIMIT 1
            """, (guru_id,))
            profil_guru = cursor.fetchone()
            foto_profil = profil_guru['foto_profil'] if profil_guru else None
            kelas_wali = profil_guru['kelas_wali'] if profil_guru else None

            # 1. Menghitung total siswa aktif di kelas wali guru
            cursor.execute("""
                SELECT COUNT(*) AS total_siswa
                FROM siswa s
                INNER JOIN kelas k
                    ON s.kelas_id = k.id_kelas
                WHERE k.wali_kelas_id = %s
                  AND s.status_siswa = 'Aktif'
            """, (guru_id,))

            hasil_total = cursor.fetchone()
            total_siswa = hasil_total['total_siswa'] or 0

            # 2. Menghitung kehadiran siswa hari ini
            cursor.execute("""
                SELECT
                    COUNT(DISTINCT CASE
                        WHEN LOWER(a.status) = 'hadir'
                        THEN a.nisn
                    END) AS total_hadir,

                    COUNT(DISTINCT CASE
                        WHEN LOWER(a.status) = 'terlambat'
                        THEN a.nisn
                    END) AS total_terlambat

                FROM absensi a
                INNER JOIN siswa s
                    ON a.nisn = s.NISN
                INNER JOIN kelas k
                    ON s.kelas_id = k.id_kelas

                WHERE k.wali_kelas_id = %s
                  AND s.status_siswa = 'Aktif'
                  AND DATE(a.waktu) = CURDATE()
            """, (guru_id,))

            hasil_absensi = cursor.fetchone()

            total_hadir = hasil_absensi['total_hadir'] or 0
            total_terlambat = hasil_absensi['total_terlambat'] or 0

            belum_absen = max(
                total_siswa - total_hadir - total_terlambat,
                0
            )
            if hari_libur:
                belum_absen = 0

            # 3. Mengambil aktivitas absensi terbaru
            cursor.execute("""
                SELECT
                    s.Nama_Lengkap,
                    s.NISN,
                    k.nama_kelas,
                    a.waktu,
                    a.status,
                    a.latitude,
                    a.longitude,
                    a.akurasi_gps

                FROM absensi a
                INNER JOIN siswa s
                    ON a.nisn = s.NISN
                INNER JOIN kelas k
                    ON s.kelas_id = k.id_kelas

                WHERE k.wali_kelas_id = %s
                  AND DATE(a.waktu) = CURDATE()

                ORDER BY a.waktu DESC
                LIMIT 10
            """, (guru_id,))

            aktivitas_absensi = cursor.fetchall()

            # 4. Mengambil lokasi GPS siswa untuk peta
            cursor.execute("""
                SELECT
                    s.Nama_Lengkap,
                    s.NISN,
                    k.nama_kelas,
                    a.latitude,
                    a.longitude,
                    a.akurasi_gps,
                    a.waktu,
                    a.status

                FROM absensi a
                INNER JOIN siswa s
                    ON a.nisn = s.NISN
                INNER JOIN kelas k
                    ON s.kelas_id = k.id_kelas

                WHERE k.wali_kelas_id = %s
                  AND DATE(a.waktu) = CURDATE()
                  AND a.latitude IS NOT NULL
                  AND a.longitude IS NOT NULL

                ORDER BY a.waktu DESC
            """, (guru_id,))

            lokasi_siswa = cursor.fetchall()

            lokasi_mapel_siswa = []
            siswa_sesi_aktif = []

            if not hari_libur:
                cursor.execute("""
                    SELECT DISTINCT
                        jp.id_jadwal,
                        s.NISN,
                        s.Nama_Lengkap,
                        s.foto_wajah,
                        k.nama_kelas,
                        mp.nama_mapel,
                        ap.status AS status_absensi,
                        ap.waktu_absen
                    FROM sesi_pelajaran sp
                    INNER JOIN jadwal_pelajaran jp
                        ON jp.id_jadwal = sp.id_jadwal
                    INNER JOIN siswa s
                        ON s.kelas_id = jp.id_kelas
                       AND s.status_siswa = 'Aktif'
                    INNER JOIN kelas k
                        ON k.id_kelas = jp.id_kelas
                    INNER JOIN mata_pelajaran mp
                        ON mp.id_mapel = jp.id_mapel
                    LEFT JOIN absensi_pelajaran ap
                        ON ap.id_mapel = jp.id_mapel
                       AND ap.nisn = s.NISN
                       AND ap.tanggal = sp.tanggal
                    WHERE (
                        sp.id_guru = %s
                        OR k.wali_kelas_id = %s
                    )
                      AND sp.tanggal = %s
                      AND sp.status_sesi = 'Aktif'
                      AND jp.hari = %s
                      AND jp.jam_mulai <= %s
                      AND jp.jam_selesai > %s
                      AND (
                          jp.tanggal_mulai IS NULL
                          OR jp.tanggal_mulai <= %s
                      )
                      AND (
                          jp.tanggal_selesai IS NULL
                          OR jp.tanggal_selesai >= %s
                      )
                """, (
                    guru_id,
                    guru_id,
                    tanggal_dashboard,
                    hari_dashboard,
                    waktu_dashboard.time(),
                    waktu_dashboard.time(),
                    tanggal_dashboard,
                    tanggal_dashboard,
                ))
                siswa_sesi_aktif = cursor.fetchall()

                cursor.execute("""
                    SELECT
                        s.Nama_Lengkap,
                        s.NISN,
                        k.nama_kelas,
                        mp.nama_mapel,
                        ap.latitude,
                        ap.longitude,
                        ap.akurasi_gps,
                        CONCAT(ap.tanggal, ' ', ap.waktu_absen) AS waktu,
                        ap.status
                    FROM absensi_pelajaran ap
                    INNER JOIN jadwal_pelajaran jp
                        ON jp.id_jadwal = ap.id_jadwal
                    INNER JOIN siswa s
                        ON s.NISN = ap.nisn
                    INNER JOIN kelas k
                        ON k.id_kelas = jp.id_kelas
                    INNER JOIN mata_pelajaran mp
                        ON mp.id_mapel = jp.id_mapel
                    WHERE ap.tanggal = %s
                      AND ap.latitude IS NOT NULL
                      AND ap.longitude IS NOT NULL
                      AND (
                          jp.tanggal_mulai IS NULL
                          OR jp.tanggal_mulai <= %s
                      )
                      AND (
                          jp.tanggal_selesai IS NULL
                          OR jp.tanggal_selesai >= %s
                      )
                      AND EXISTS (
                          SELECT 1
                          FROM sesi_pelajaran sp
                          WHERE sp.id_jadwal = jp.id_jadwal
                            AND sp.tanggal = ap.tanggal
                            AND sp.id_guru = %s
                      )
                    ORDER BY ap.waktu_absen DESC
                """, (
                    tanggal_dashboard,
                    tanggal_dashboard,
                    tanggal_dashboard,
                    guru_id
                ))
                lokasi_mapel_siswa = cursor.fetchall()

        # Mengubah tipe data agar bisa dikirim ke JavaScript
        for siswa in lokasi_siswa:
            try:
                siswa['latitude'] = float(siswa['latitude'])
                siswa['longitude'] = float(siswa['longitude'])
            except (TypeError, ValueError):
                siswa['latitude'] = None
                siswa['longitude'] = None

            if siswa['akurasi_gps'] is not None:
                try:
                    siswa['akurasi_gps'] = float(siswa['akurasi_gps'])
                except (TypeError, ValueError):
                    siswa['akurasi_gps'] = None

            siswa['waktu'] = str(siswa['waktu'])

        for siswa in lokasi_mapel_siswa:
            for koordinat in ('latitude', 'longitude', 'akurasi_gps'):
                if siswa[koordinat] is not None:
                    try:
                        siswa[koordinat] = float(siswa[koordinat])
                    except (TypeError, ValueError):
                        siswa[koordinat] = None

            siswa['waktu'] = str(siswa['waktu'])

        for data in aktivitas_absensi:
            data['waktu'] = str(data['waktu'])

            if data['latitude'] is not None:
                data['latitude'] = float(data['latitude'])

            if data['longitude'] is not None:
                data['longitude'] = float(data['longitude'])

        return render_template(
            'guru/dashboard_guru.html',
            nama_guru=session.get('nama_guru'),
            foto_profil=foto_profil,
            kelas_wali=kelas_wali,
            total_siswa=total_siswa,
            total_hadir=total_hadir,
            total_terlambat=total_terlambat,
            belum_absen=belum_absen,
            aktivitas_absensi=aktivitas_absensi,
            lokasi_siswa=lokasi_siswa,
            lokasi_mapel_siswa=lokasi_mapel_siswa,
            siswa_sesi_aktif=siswa_sesi_aktif,
            hari_libur=hari_libur,
        )

    except Exception:
        print('ERROR DASHBOARD GURU')
        traceback.print_exc()
        return 'Terjadi kesalahan saat membuka dashboard guru.', 500

    finally:
        if conn:
            conn.close()



@app.route('/guru/jadwal-mengajar')
def guru_jadwal_mengajar():
    if session.get('role') != 'guru':
        return redirect(url_for('login_guru'))

    conn = None

    try:
        conn = get_db_connection()

        # Mengambil ID guru yang sedang login
        guru_id = session.get('guru_id')

        if not guru_id:
            return redirect(url_for('login_guru'))

        with conn.cursor() as cursor:
            hari_libur = ambil_hari_libur_pada_tanggal(
                cursor, datetime.now().date()
            )
            cursor.execute("""
                SELECT GROUP_CONCAT(
                    nama_kelas
                    ORDER BY tingkat, nama_kelas
                    SEPARATOR ', '
                ) AS kelas_wali
                FROM kelas
                WHERE wali_kelas_id = %s
            """, (guru_id,))
            kelas_wali = cursor.fetchone()['kelas_wali']

            cursor.execute("""
                SELECT *
                FROM (
                    /* JADWAL REGULER */
                    SELECT
                        j.id_jadwal,
                        j.hari,
                        j.jam_mulai,
                        j.jam_selesai,
                        j.tahun_ajaran,
                        j.tanggal_mulai,
                        j.tanggal_selesai,
                        m.nama_mapel,
                        k.nama_kelas,
                        k.tingkat,
                        'Reguler' AS jenis_jadwal,
                        NULL AS nama_guru_asli,
                        NULL AS tanggal_pengganti
                    FROM jadwal_pelajaran j
                    INNER JOIN mata_pelajaran m
                        ON j.id_mapel = m.id_mapel
                    INNER JOIN kelas k
                        ON j.id_kelas = k.id_kelas
                    WHERE j.id_guru = %s

                    UNION ALL

                    /* JADWAL PENGGANTI */
                    SELECT
                        j.id_jadwal,
                        j.hari,
                        j.jam_mulai,
                        j.jam_selesai,
                        j.tahun_ajaran,
                        j.tanggal_mulai,
                        j.tanggal_selesai,
                        m.nama_mapel,
                        k.nama_kelas,
                        k.tingkat,
                        'Pengganti' AS jenis_jadwal,
                        ga.nama_lengkap AS nama_guru_asli,
                        kg.tanggal AS tanggal_pengganti
                    FROM pengganti_jadwal_guru pg
                    INNER JOIN jadwal_pelajaran j
                        ON pg.id_jadwal = j.id_jadwal
                    INNER JOIN konfirmasi_kehadiran_guru kg
                        ON pg.id_konfirmasi = kg.id_konfirmasi
                    INNER JOIN guru ga
                        ON kg.id_guru = ga.id_guru
                    INNER JOIN mata_pelajaran m
                        ON j.id_mapel = m.id_mapel
                    INNER JOIN kelas k
                        ON j.id_kelas = k.id_kelas
                    WHERE pg.id_guru_pengganti = %s
                      AND pg.status_pengganti = 'Diganti'
                      AND kg.tanggal >= CURDATE()
                ) AS semua_jadwal
                ORDER BY
                    FIELD(
                        hari,
                        'Senin', 'Selasa', 'Rabu',
                        'Kamis', 'Jumat', 'Sabtu', 'Minggu'
                    ),
                    jam_mulai ASC
            """, (guru_id, guru_id))

            daftar_jadwal = cursor.fetchall()

        return render_template(
            'guru/jadwal_mengajar.html',
            nama_guru=session.get('nama_guru'),
            kelas_wali=kelas_wali,
            daftar_jadwal=daftar_jadwal,
            hari_libur=hari_libur
        )

    except Exception:
        print("ERROR JADWAL MENGAJAR GURU")
        traceback.print_exc()
        return "Terjadi kesalahan saat mengambil jadwal mengajar.", 500

    finally:
        if conn:
            conn.close()


# =====================================================
# MULAI PELAJARAN DAN SIMPAN LOKASI GPS GURU
# =====================================================

@app.route('/guru/mulai-pelajaran', methods=['POST'])
def mulai_pelajaran():

    if session.get('role') != 'guru':
        return jsonify({
            'success': False,
            'message': 'Silakan login sebagai guru.'
        }), 401

    guru_id = session.get('guru_id')
    data = request.get_json(silent=True) or {}

    id_jadwal = data.get('id_jadwal')
    latitude = data.get('latitude')
    longitude = data.get('longitude')
    akurasi = data.get('akurasi')

    conn = None

    try:
        # Validasi data GPS
        id_jadwal = int(id_jadwal)
        latitude = float(latitude)
        longitude = float(longitude)
        akurasi = float(akurasi) if akurasi is not None else None

        if not (-90 <= latitude <= 90):
            raise ValueError()

        if not (-180 <= longitude <= 180):
            raise ValueError()

        if akurasi is not None and akurasi < 0:
            raise ValueError()

    except (ValueError, TypeError):
        return jsonify({
            'success': False,
            'message': 'Data jadwal atau koordinat GPS tidak valid.'
        }), 400

    try:
        conn = get_db_connection()

        # Nama hari sesuai format database
        nama_hari = {
            0: 'Senin',
            1: 'Selasa',
            2: 'Rabu',
            3: 'Kamis',
            4: 'Jumat',
            5: 'Sabtu',
            6: 'Minggu'
        }

        hari_ini = nama_hari[datetime.now().weekday()]
        tanggal_hari_ini = datetime.now().date()

        with conn.cursor() as cursor:
            hari_libur = ambil_hari_libur_pada_tanggal(
                cursor, tanggal_hari_ini
            )
            if hari_libur:
                return jsonify({
                    'success': False,
                    'message': (
                        'Sekolah sedang libur. '
                        + _pesan_hari_libur(hari_libur)
                    )
                }), 409

            # Pastikan jadwal memang milik guru
            # atau merupakan jadwal pengganti guru tersebut.
            cursor.execute("""
                SELECT j.id_jadwal
                FROM jadwal_pelajaran j
                WHERE j.id_jadwal = %s
                  AND j.hari = %s
                  AND (j.tanggal_mulai IS NULL
                       OR j.tanggal_mulai <= %s)
                  AND (j.tanggal_selesai IS NULL
                       OR j.tanggal_selesai >= %s)
                  AND (
                      j.id_guru = %s
                      OR EXISTS (
                          SELECT 1
                          FROM pengganti_jadwal_guru pg
                          INNER JOIN konfirmasi_kehadiran_guru kg
                              ON pg.id_konfirmasi = kg.id_konfirmasi
                          WHERE pg.id_jadwal = j.id_jadwal
                            AND pg.id_guru_pengganti = %s
                            AND pg.status_pengganti = 'Diganti'
                            AND kg.tanggal = %s
                      )
                  )
                LIMIT 1
            """, (
                id_jadwal,
                hari_ini,
                tanggal_hari_ini,
                tanggal_hari_ini,
                guru_id,
                guru_id,
                tanggal_hari_ini
            ))

            jadwal = cursor.fetchone()

            if not jadwal:
                return jsonify({
                    'success': False,
                    'message': 'Jadwal tidak ditemukan atau bukan jadwal mengajar kamu hari ini.'
                }), 403

            # Cek sesi aktif yang sudah ada
            cursor.execute("""
                SELECT id_sesi
                FROM sesi_pelajaran
                WHERE id_jadwal = %s
                  AND tanggal = %s
                  AND status_sesi = 'Aktif'
                LIMIT 1
            """, (id_jadwal, tanggal_hari_ini))

            sesi_lama = cursor.fetchone()

            if sesi_lama:
                return jsonify({
                    'success': False,
                    'message': 'Sesi pelajaran ini sudah aktif.'
                }), 409

            # Buat sesi pelajaran
            cursor.execute("""
                INSERT INTO sesi_pelajaran
                (id_jadwal, id_guru, tanggal, status_sesi)
                VALUES (%s, %s, %s, 'Aktif')
            """, (
                id_jadwal,
                guru_id,
                tanggal_hari_ini
            ))

            id_sesi = cursor.lastrowid

            # Simpan lokasi GPS pertama
            cursor.execute("""
                INSERT INTO lokasi_guru
                (
                    id_sesi, latitude, longitude, akurasi,
                    latitude_kunci, longitude_kunci, akurasi_kunci
                )
                VALUES (%s, %s, %s, %s, %s, %s, %s)
            """, (
                id_sesi,
                latitude,
                longitude,
                akurasi,
                latitude,
                longitude,
                akurasi
            ))

        conn.commit()

        return jsonify({
            'success': True,
            'message': 'Pelajaran dimulai. Titik absensi GPS berhasil dikunci.',
            'id_sesi': id_sesi
        })

    except Exception:
        if conn:
            conn.rollback()

        print('ERROR MULAI PELAJARAN')
        traceback.print_exc()

        return jsonify({
            'success': False,
            'message': 'Terjadi kesalahan saat memulai pelajaran.'
        }), 500

    finally:
        if conn:
            conn.close()


# =====================================================
# PERBARUI LOKASI GPS GURU
# =====================================================

@app.route('/guru/update-lokasi', methods=['POST'])
def update_lokasi_guru():

    if session.get('role') != 'guru':
        return jsonify({
            'success': False,
            'message': 'Silakan login sebagai guru.'
        }), 401

    guru_id = session.get('guru_id')
    data = request.get_json(silent=True) or {}

    try:
        id_sesi = int(data.get('id_sesi'))
        latitude = float(data.get('latitude'))
        longitude = float(data.get('longitude'))

        akurasi = data.get('akurasi')
        akurasi = float(akurasi) if akurasi is not None else None

        if not (-90 <= latitude <= 90):
            raise ValueError()

        if not (-180 <= longitude <= 180):
            raise ValueError()

        if akurasi is not None and akurasi < 0:
            raise ValueError()

    except (ValueError, TypeError):
        return jsonify({
            'success': False,
            'message': 'Data lokasi GPS tidak valid.'
        }), 400

    conn = None

    try:
        conn = get_db_connection()

        with conn.cursor() as cursor:

            # Pastikan sesi masih aktif dan milik guru
            cursor.execute("""
                SELECT id_sesi
                FROM sesi_pelajaran
                WHERE id_sesi = %s
                  AND id_guru = %s
                  AND status_sesi = 'Aktif'
                LIMIT 1
            """, (id_sesi, guru_id))

            sesi = cursor.fetchone()

            if not sesi:
                return jsonify({
                    'success': False,
                    'message': 'Sesi tidak ditemukan atau sudah berakhir.'
                }), 404

            cursor.execute("""
                SELECT id_sesi
                FROM lokasi_guru
                WHERE id_sesi = %s
                LIMIT 1
            """, (id_sesi,))

            if not cursor.fetchone():
                return jsonify({
                    'success': False,
                    'message': (
                        'Titik GPS absensi sesi ini tidak tersedia. '
                        'Akhiri lalu mulai kembali pelajaran.'
                    )
                }), 409

            # Perbarui lokasi terbaru
            cursor.execute("""
                UPDATE lokasi_guru
                SET latitude = %s,
                    longitude = %s,
                    akurasi = %s,
                    waktu_update = CURRENT_TIMESTAMP
                WHERE id_sesi = %s
            """, (
                latitude,
                longitude,
                akurasi,
                id_sesi
            ))

        conn.commit()

        return jsonify({
            'success': True,
            'message': 'Lokasi GPS berhasil diperbarui.'
        })

    except Exception:
        if conn:
            conn.rollback()

        print('ERROR UPDATE LOKASI GURU')
        traceback.print_exc()

        return jsonify({
            'success': False,
            'message': 'Gagal memperbarui lokasi GPS.'
        }), 500

    finally:
        if conn:
            conn.close()


# =====================================================
# AKHIRI SESI PELAJARAN
# =====================================================

@app.route('/guru/akhiri-pelajaran', methods=['POST'])
def akhiri_pelajaran():

    if session.get('role') != 'guru':
        return jsonify({
            'success': False,
            'message': 'Silakan login sebagai guru.'
        }), 401

    guru_id = session.get('guru_id')
    data = request.get_json(silent=True) or {}

    try:
        id_sesi = int(data.get('id_sesi'))
    except (ValueError, TypeError):
        return jsonify({
            'success': False,
            'message': 'ID sesi tidak valid.'
        }), 400

    conn = None

    try:
        conn = get_db_connection()

        with conn.cursor() as cursor:
            cursor.execute("""
                UPDATE sesi_pelajaran
                SET status_sesi = 'Selesai',
                    waktu_selesai = NOW()
                WHERE id_sesi = %s
                  AND id_guru = %s
                  AND status_sesi = 'Aktif'
            """, (id_sesi, guru_id))

            if cursor.rowcount == 0:
                return jsonify({
                    'success': False,
                    'message': 'Sesi tidak ditemukan atau sudah berakhir.'
                }), 404

        conn.commit()

        return jsonify({
            'success': True,
            'message': 'Pelajaran berhasil diakhiri.'
        })

    except Exception:
        if conn:
            conn.rollback()

        print('ERROR AKHIRI PELAJARAN')
        traceback.print_exc()

        return jsonify({
            'success': False,
            'message': 'Terjadi kesalahan saat mengakhiri pelajaran.'
        }), 500

    finally:
        if conn:
            conn.close()

@app.route('/guru/keterangan')
def rekap_keterangan_guru():

    if session.get('role') != 'guru':
        return redirect(url_for('login_guru'))

    conn = None
    guru_id = session.get('guru_id')

    try:
        conn = get_db_connection()

        with conn.cursor() as cursor:
            if not _guru_memiliki_kelas_wali(cursor, guru_id):
                return redirect(url_for('dashboard_guru'))

            cursor.execute("""
                SELECT
                    ka.id,
                    ka.nisn,
                    s.Nama_Lengkap,
                    k.nama_kelas,
                    ka.tanggal,
                    ka.keterangan,
                    ka.alasan,
                    ka.foto_bukti,
                    ka.status_pengajuan

                FROM keterangan_absensi ka

                INNER JOIN siswa s
                    ON ka.nisn = s.NISN

                INNER JOIN kelas k
                    ON s.kelas_id = k.id_kelas

                WHERE k.wali_kelas_id = %s

                ORDER BY ka.tanggal DESC, ka.dibuat_pada DESC
            """, (guru_id,))

            daftar_keterangan = cursor.fetchall()

        return render_template(
            'guru/rekap_keterangan_guru.html',
            daftar_keterangan=daftar_keterangan,
            nama_guru=session.get('nama_guru')
        )

    except Exception:
        print('ERROR REKAP KETERANGAN GURU')
        traceback.print_exc()
        return 'Terjadi kesalahan saat mengambil data pengajuan.', 500

    finally:
        if conn:
            conn.close()

@app.route('/guru/keterangan/<int:id>/<status>', methods=['POST'])
def ubah_status_keterangan(id, status):

    if session.get('role') != 'guru':
        return redirect(url_for('login_guru'))

    if status not in ['Disetujui', 'Ditolak']:
        return "Status tidak valid.", 400

    conn = None
    guru_id = session.get('guru_id')

    try:
        conn = get_db_connection()

        with conn.cursor() as cursor:
            cursor.execute("""
                UPDATE keterangan_absensi ka
                INNER JOIN siswa s ON ka.nisn = s.NISN
                INNER JOIN kelas k ON s.kelas_id = k.id_kelas
                SET ka.status_pengajuan = %s
                WHERE ka.id = %s
                AND k.wali_kelas_id = %s
            """, (status, id, guru_id))

            if cursor.rowcount == 0:
                conn.rollback()
                return "Pengajuan tidak ditemukan atau bukan wewenang wali kelas ini.", 404

        conn.commit()

        return redirect(url_for('rekap_keterangan_guru'))

    except Exception:
        if conn:
            conn.rollback()

        traceback.print_exc()
        return "Gagal memperbarui status pengajuan.", 500

    finally:
        if conn:
            conn.close()

@app.route('/guru/siswa')
def data_siswa_guru():

    if session.get('role') != 'guru':
        return redirect(url_for('login_guru'))

    conn = None

    try:
        conn = get_db_connection()

        with conn.cursor() as cursor:
            if not _guru_memiliki_kelas_wali(
                cursor, session.get('guru_id')
            ):
                return redirect(url_for('dashboard_guru'))

            cursor.execute("""
                SELECT
                    s.NISN,
                    s.Nama_Lengkap,
                    s.Email,
                    k.nama_kelas
                FROM siswa s
                INNER JOIN kelas k
                    ON s.kelas_id = k.id_kelas
                WHERE k.wali_kelas_id = %s
                  AND s.status_siswa = 'Aktif'
                ORDER BY s.Nama_Lengkap ASC
            """, (session.get('guru_id'),))

            daftar_siswa = cursor.fetchall()

        return render_template(
            'guru/data_siswa_guru.html',
            daftar_siswa=daftar_siswa,
            nama_guru=session.get('nama_guru')
        )

    except Exception:
        print('ERROR DATA SISWA GURU')
        traceback.print_exc()
        return 'Terjadi kesalahan saat mengambil data siswa.', 500

    finally:
        if conn:
            conn.close()


# ==========================================
# EDIT DATA SISWA GURU
# ==========================================

@app.route('/guru/siswa/edit/<nisn>', methods=['GET', 'POST'])
def edit_siswa_guru(nisn):

    if session.get('role') != 'guru':
        return redirect(url_for('login_guru'))

    conn = None
    guru_id = session.get('guru_id')

    try:
        conn = get_db_connection()

        with conn.cursor() as cursor:

            # Memastikan siswa merupakan tanggung jawab guru
            cursor.execute("""
                SELECT
                    s.NISN,
                    s.Nama_Lengkap,
                    s.Email,
                    s.kelas_id
                FROM siswa s
                INNER JOIN kelas k
                    ON s.kelas_id = k.id_kelas
                WHERE s.NISN = %s
                  AND k.wali_kelas_id = %s
                  AND s.status_siswa = 'Aktif'
                LIMIT 1
            """, (nisn, guru_id))

            siswa = cursor.fetchone()

            if not siswa:
                return 'Data siswa tidak ditemukan atau bukan tanggung jawab Anda.', 404

            # Mengambil kelas yang menjadi tanggung jawab guru
            cursor.execute("""
                SELECT id_kelas, nama_kelas
                FROM kelas
                WHERE wali_kelas_id = %s
                ORDER BY nama_kelas ASC
            """, (guru_id,))

            daftar_kelas = cursor.fetchall()

            if request.method == 'POST':

                nama = request.form.get('nama_lengkap', '').strip()
                email = request.form.get('email', '').strip()
                kelas_id = request.form.get('kelas_id', '').strip()

                if not nama or not kelas_id:
                    return 'Nama dan kelas wajib diisi.', 400

                # Memastikan kelas tujuan milik guru
                cursor.execute("""
                    SELECT id_kelas
                    FROM kelas
                    WHERE id_kelas = %s
                      AND wali_kelas_id = %s
                """, (kelas_id, guru_id))

                kelas_valid = cursor.fetchone()

                if not kelas_valid:
                    return 'Kelas yang dipilih bukan tanggung jawab Anda.', 403

                # Menyimpan perubahan data siswa
                cursor.execute("""
                    UPDATE siswa
                    SET Nama_Lengkap = %s,
                        Email = %s,
                        kelas_id = %s
                    WHERE NISN = %s
                """, (nama, email or None, kelas_id, nisn))

                conn.commit()

                return redirect(url_for('data_siswa_guru'))

        return render_template(
            'guru/edit_siswa_guru.html',
            siswa=siswa,
            daftar_kelas=daftar_kelas,
            nama_guru=session.get('nama_guru')
        )

    except Exception:
        if conn:
            conn.rollback()

        print('ERROR EDIT SISWA GURU')
        traceback.print_exc()

        return 'Terjadi kesalahan saat mengedit data siswa.', 500

    finally:
        if conn:
            conn.close()


# ==========================================
# DATA ABSENSI GURU
# ==========================================


@app.route('/guru/absensi')
def data_absensi_guru():

    if session.get('role') != 'guru':
        return redirect(url_for('login_guru'))

    conn = None
    guru_id = session.get('guru_id')

    # Mengambil tanggal yang dipilih guru
    tanggal = request.args.get(
        'tanggal',
        datetime.now().strftime('%Y-%m-%d')
    )

    try:
        # Validasi format tanggal
        tanggal_obj = date.fromisoformat(tanggal)

        conn = get_db_connection()

        with conn.cursor() as cursor:
            if not _guru_memiliki_kelas_wali(cursor, guru_id):
                return redirect(url_for('dashboard_guru'))

            hari_libur = ambil_hari_libur_pada_tanggal(
                cursor, tanggal_obj
            )

            # Mengambil seluruh siswa aktif di kelas binaan guru
            cursor.execute("""
                SELECT
                    s.NISN,
                    s.Nama_Lengkap,
                    k.nama_kelas
                FROM siswa s
                INNER JOIN kelas k
                    ON s.kelas_id = k.id_kelas
                WHERE k.wali_kelas_id = %s
                  AND s.status_siswa = 'Aktif'
                ORDER BY s.Nama_Lengkap ASC
            """, (guru_id,))

            daftar_siswa = cursor.fetchall()

            # Mengambil data absensi masuk dan pulang
            cursor.execute("""
                SELECT
                    a.nisn,

                    MAX(
                        CASE
                            WHEN a.jenis_absensi = 'Masuk'
                            THEN a.waktu
                        END
                    ) AS jam_masuk,

                    MAX(
                        CASE
                            WHEN a.jenis_absensi = 'Pulang'
                            THEN a.waktu
                        END
                    ) AS jam_pulang,

                    MAX(
                        CASE
                            WHEN a.jenis_absensi = 'Masuk'
                            THEN a.latitude
                        END
                    ) AS latitude,

                    MAX(
                        CASE
                            WHEN a.jenis_absensi = 'Masuk'
                            THEN a.longitude
                        END
                    ) AS longitude,

                    MAX(
                        CASE
                            WHEN a.jenis_absensi = 'Masuk'
                            THEN a.akurasi_gps
                        END
                    ) AS akurasi_gps

                FROM absensi a
                WHERE a.tanggal_absen = %s
                GROUP BY a.nisn
            """, (tanggal,))

            data_absensi = cursor.fetchall()

            cursor.execute("""
    SELECT
        nisn,
        keterangan,
        alasan,
        foto_bukti
    FROM keterangan_absensi
    WHERE tanggal = %s
      AND status_pengajuan = 'Disetujui'
""", (tanggal,))

            data_keterangan = cursor.fetchall()

        # Mengelompokkan data absensi berdasarkan NISN
        absensi_per_siswa = {
            row['nisn']: row for row in data_absensi
        }

        keterangan_per_siswa = {
            row['nisn']: row for row in data_keterangan
        }

        # Menggabungkan data absensi dengan seluruh data siswa
        for siswa in daftar_siswa:

            nisn = siswa['NISN']

            absensi = absensi_per_siswa.get(nisn)
            keterangan = keterangan_per_siswa.get(nisn)

            siswa['jam_masuk'] = (
                absensi['jam_masuk'] if absensi else None
            )

            siswa['jam_pulang'] = (
                absensi['jam_pulang'] if absensi else None
            )

            siswa['latitude'] = (
                absensi['latitude'] if absensi else None
            )

            siswa['longitude'] = (
                absensi['longitude'] if absensi else None
            )

            siswa['akurasi_gps'] = (
                absensi['akurasi_gps'] if absensi else None
            )

            siswa['alasan'] = (
                keterangan['alasan'] if keterangan else None
            )

            siswa['foto_bukti'] = (
                keterangan['foto_bukti'] if keterangan else None
            )

            # Menentukan status kehadiran siswa
            if hari_libur:
                siswa['status_harian'] = 'Libur'
            elif keterangan:

                siswa['status_harian'] = keterangan['keterangan']

            elif absensi and absensi['jam_masuk']:

                if absensi['jam_pulang']:
                    siswa['status_harian'] = 'Hadir'
                else:
                    siswa['status_harian'] = 'Belum Pulang'

            else:

                siswa['status_harian'] = 'Tidak Hadir'

        # Jika guru memilih Cetak Laporan
        if request.args.get('cetak') == '1':

            return render_template(
                'guru/cetak_absensi_guru.html',
                daftar_absensi=daftar_siswa,
                nama_guru=session.get('nama_guru'),
                tanggal=tanggal,
                hari_libur=hari_libur
            )

        # Jika guru hanya membuka halaman Data Absensi
        return render_template(
            'guru/data_absensi_guru.html',
            daftar_absensi=daftar_siswa,
            nama_guru=session.get('nama_guru'),
            tanggal=tanggal,
            hari_libur=hari_libur
        )

    except ValueError:

        return 'Format tanggal tidak valid.', 400

    except Exception:

        print('ERROR DATA ABSENSI GURU')
        traceback.print_exc()

        return 'Terjadi kesalahan saat mengambil data absensi.', 500

    finally:

        if conn:
            conn.close()



@app.route('/guru/keterangan-absensi', methods=['POST'])
def simpan_keterangan_absensi():

    if session.get('role') != 'guru':
        return redirect(url_for('login_guru'))

    nisn = request.form.get('nisn')
    tanggal = request.form.get('tanggal')
    keterangan = request.form.get('keterangan')
    alasan = request.form.get('alasan', '').strip()

    if keterangan not in ['Sakit', 'Izin']:
        return 'Keterangan tidak valid.', 400
    try:
        tanggal_obj = date.fromisoformat(tanggal or '')
    except ValueError:
        return 'Tanggal absensi tidak valid.', 400

    conn = None

    try:
        conn = get_db_connection()

        with conn.cursor() as cursor:
            hari_libur = ambil_hari_libur_pada_tanggal(
                cursor, tanggal_obj
            )
            if hari_libur:
                return (
                    'Tidak dapat mengubah keterangan absensi pada hari libur: '
                    + _pesan_hari_libur(hari_libur),
                    409
                )

            # Memastikan siswa merupakan siswa kelas binaan guru
            cursor.execute("""
                SELECT s.NISN
                FROM siswa s
                INNER JOIN kelas k
                    ON s.kelas_id = k.id_kelas
                WHERE s.NISN = %s
                  AND k.wali_kelas_id = %s
                  AND s.status_siswa = 'Aktif'
            """, (nisn, session.get('guru_id')))

            siswa = cursor.fetchone()

            if not siswa:
                return 'Siswa tidak ditemukan di kelas binaan Anda.', 403

            # Menyimpan atau memperbarui keterangan
            cursor.execute("""
                INSERT INTO keterangan_absensi
                    (nisn, tanggal, keterangan, alasan)
                VALUES (%s, %s, %s, %s)
                ON DUPLICATE KEY UPDATE
                    keterangan = VALUES(keterangan),
                    alasan = VALUES(alasan)
            """, (nisn, tanggal, keterangan, alasan))

            conn.commit()

        return redirect(url_for('data_absensi_guru'))

    except Exception:
        if conn:
            conn.rollback()

        traceback.print_exc()
        return 'Gagal menyimpan keterangan absensi.', 500

    finally:
        if conn:
            conn.close()


# ==========================================
# NONAKTIFKAN / HAPUS DATA SISWA GURU
# ==========================================

@app.route('/guru/siswa/nonaktif/<nisn>', methods=['POST'])
def nonaktif_siswa_guru(nisn):

    if session.get('role') != 'guru':
        return redirect(url_for('login_guru'))

    conn = None
    guru_id = session.get('guru_id')

    try:
        conn = get_db_connection()

        with conn.cursor() as cursor:
            cursor.execute("""
                UPDATE siswa s
                INNER JOIN kelas k
                    ON s.kelas_id = k.id_kelas
                SET s.status_siswa = 'Nonaktif'
                WHERE s.NISN = %s
                  AND k.wali_kelas_id = %s
                  AND s.status_siswa = 'Aktif'
            """, (nisn, guru_id))

            jumlah_diubah = cursor.rowcount

            conn.commit()

            if jumlah_diubah == 0:
                return 'Data siswa tidak ditemukan atau bukan tanggung jawab Anda.', 404

        return redirect(url_for('data_siswa_guru'))

    except Exception:
        if conn:
            conn.rollback()

        print('ERROR NONAKTIF SISWA GURU')
        traceback.print_exc()

        return 'Terjadi kesalahan saat menonaktifkan siswa.', 500

    finally:
        if conn:
            conn.close()

# ==========================================
# 9. MENJALANKAN APLIKASI
# ==========================================


# ==========================================
# 9. FUNGSI ADMIN
# ==========================================

# ------------------------------------------
# SETUP AKUN ADMIN PERTAMA
# ------------------------------------------

@app.route('/admin/setup', methods=['GET', 'POST'])
def setup_admin():

    conn = None

    try:
        conn = get_db_connection()

        with conn.cursor() as cursor:
            cursor.execute("SELECT COUNT(*) AS total FROM admin")
            hasil = cursor.fetchone()

        # Jika akun admin sudah ada, setup ditutup
        if hasil['total'] > 0:
            return redirect(url_for('login_admin'))

        if request.method == 'POST':

            nama = request.form.get('nama_lengkap', '').strip()
            username = request.form.get('username', '').strip()
            password = request.form.get('password', '')

            if not nama or not username or not password:
                return 'Semua kolom wajib diisi.', 400

            if len(password) < 8:
                return 'Password minimal 8 karakter.', 400

            password_hash = generate_password_hash(password)

            with conn.cursor() as cursor:
                cursor.execute("""
                    INSERT INTO admin
                    (username, password, nama_lengkap)
                    VALUES (%s, %s, %s)
                """, (username, password_hash, nama))

            conn.commit()

            return redirect(url_for('login_admin'))

        return render_template('setup_admin.html')

    except Exception:
        if conn:
            conn.rollback()

        print('ERROR SETUP ADMIN')
        traceback.print_exc()
        return 'Terjadi kesalahan saat membuat akun admin.', 500

    finally:
        if conn:
            conn.close()


# ------------------------------------------
# LOGIN ADMIN
# ------------------------------------------

@app.route('/login_admin', methods=['GET', 'POST'])
@app.route('/admin/login', methods=['GET', 'POST'])
def login_admin():

    if request.method == 'GET':
        return render_template('admin/login_admin.html')

    username = request.form.get('username', '').strip()
    password = request.form.get('password', '')

    conn = None

    try:
        conn = get_db_connection()

        with conn.cursor() as cursor:
            cursor.execute("""
                SELECT id_admin, username, password, nama_lengkap
                FROM admin
                WHERE username = %s
                LIMIT 1
            """, (username,))

            admin = cursor.fetchone()

        if not admin or not check_password_hash(admin['password'], password):
            return """
            <script>
                alert('Username atau password admin salah!');
                window.location.href = '/admin/login';
            </script>
            """

        session.clear()
        session['admin_id'] = admin['id_admin']
        session['nama_admin'] = admin['nama_lengkap']
        session['role'] = 'admin'

        return redirect(url_for('dashboard_admin'))

    except Exception:
        if conn:
            conn.rollback()

        print('ERROR LOGIN ADMIN')
        traceback.print_exc()
        return 'Terjadi kesalahan saat login admin.', 500

    finally:
        if conn:
            conn.close()


# ------------------------------------------
# DASHBOARD ADMIN
# ------------------------------------------

@app.route('/admin/dashboard')
def dashboard_admin():

    if session.get('role') != 'admin':
        return redirect(url_for('login_admin'))

    conn = None

    try:
        conn = get_db_connection()

        with conn.cursor() as cursor:
            hari_libur_hari_ini = ambil_hari_libur_pada_tanggal(
                cursor, datetime.now().date()
            )

            # Total siswa aktif
            cursor.execute("""
                SELECT COUNT(*) AS total
                FROM siswa
                WHERE status_siswa = 'Aktif'
            """)
            total_siswa = cursor.fetchone()['total']

            # Total guru
            cursor.execute("""
                SELECT COUNT(*) AS total
                FROM guru
                WHERE role = 'guru'
            """)
            total_guru = cursor.fetchone()['total']

            # Total catatan absensi hari ini
            cursor.execute("""
                SELECT COUNT(*) AS total
                FROM absensi
                WHERE DATE(waktu) = CURDATE()
            """)
            total_absensi = cursor.fetchone()['total']

            # Ringkasan status absensi hari ini
            cursor.execute("""
                SELECT
                    COUNT(DISTINCT CASE
                        WHEN LOWER(status) = 'hadir'
                        THEN nisn
                    END) AS total_hadir,

                    COUNT(DISTINCT CASE
                        WHEN LOWER(status) = 'terlambat'
                        THEN nisn
                    END) AS total_terlambat

                FROM absensi
                WHERE DATE(waktu) = CURDATE()
            """)
            ringkasan = cursor.fetchone()

            # Jadwal absensi terbaru
            cursor.execute("""
                SELECT *
                FROM pengaturan_absensi
                ORDER BY id DESC
                LIMIT 1
            """)
            jadwal = cursor.fetchone()

            # Pengaturan GPS terbaru
            cursor.execute("""
                SELECT *
                FROM pengaturan_gps
                ORDER BY id DESC
                LIMIT 1
            """)
            pengaturan_gps = cursor.fetchone()

            # Aktivitas absensi terbaru
            cursor.execute("""
                SELECT
                    a.id,
                    a.nisn,
                    s.Nama_Lengkap,
                    k.nama_kelas,
                    a.waktu,
                    a.status,
                    a.jenis_absensi,
                    a.latitude,
                    a.longitude
                FROM absensi a
                INNER JOIN siswa s ON a.nisn = s.NISN
                LEFT JOIN kelas k ON s.kelas_id = k.id_kelas
                ORDER BY a.waktu DESC
                LIMIT 10
            """)
            aktivitas_absensi = cursor.fetchall()

        return render_template(
            'admin/dashboard_admin.html',
            total_siswa=total_siswa,
            total_guru=total_guru,
            total_absensi=total_absensi,
            total_hadir=ringkasan['total_hadir'] or 0,
            total_terlambat=ringkasan['total_terlambat'] or 0,
            jadwal=jadwal,
            pengaturan_gps=pengaturan_gps,
            aktivitas_absensi=aktivitas_absensi,
            hari_libur=hari_libur_hari_ini
        )

    except Exception:
        print('ERROR DASHBOARD ADMIN')
        traceback.print_exc()
        return 'Terjadi kesalahan saat membuka dashboard admin.', 500

    finally:
        if conn:
            conn.close()


JENIS_HARI_LIBUR = (
    'Nasional',
    'Libur Sekolah',
    'Libur Semester',
    'Lainnya'
)


def _parse_form_hari_libur(form):
    nama_libur = form.get('nama_libur', '').strip()
    jenis_libur = form.get('jenis_libur', '').strip()
    tanggal_mulai_teks = form.get('tanggal_mulai', '').strip()
    tanggal_selesai_teks = form.get('tanggal_selesai', '').strip()
    keterangan = form.get('keterangan', '').strip()

    if not nama_libur or len(nama_libur) > 150:
        raise ValueError('Nama hari libur wajib diisi (maksimal 150 karakter).')
    if jenis_libur not in JENIS_HARI_LIBUR:
        raise ValueError('Pilih jenis hari libur yang tersedia.')
    try:
        tanggal_mulai = date.fromisoformat(tanggal_mulai_teks)
        tanggal_selesai = date.fromisoformat(tanggal_selesai_teks)
    except ValueError:
        raise ValueError('Tanggal mulai dan selesai harus diisi dengan benar.') from None
    if tanggal_selesai < tanggal_mulai:
        raise ValueError('Tanggal selesai tidak boleh sebelum tanggal mulai.')
    if len(keterangan) > 2000:
        raise ValueError('Keterangan maksimal 2000 karakter.')

    return {
        'nama_libur': nama_libur,
        'jenis_libur': jenis_libur,
        'tanggal_mulai': tanggal_mulai,
        'tanggal_selesai': tanggal_selesai,
        'keterangan': keterangan or None
    }


def _render_halaman_hari_libur(cursor, form_values=None, hari_libur_edit=None,
                                status_code=200):
    cursor.execute("""
        SELECT id_libur, nama_libur, jenis_libur,
               tanggal_mulai, tanggal_selesai, keterangan, created_at
        FROM hari_libur
        ORDER BY tanggal_mulai DESC, id_libur DESC
    """)
    daftar_hari_libur = cursor.fetchall()
    return render_template(
        'admin/hari_libur.html',
        daftar_hari_libur=daftar_hari_libur,
        jenis_hari_libur=JENIS_HARI_LIBUR,
        hari_libur_edit=hari_libur_edit,
        form_values=form_values or {}
    ), status_code


@app.route('/admin/hari-libur', methods=['GET', 'POST'])
def admin_hari_libur():
    if 'admin_id' not in session or session.get('role') != 'admin':
        return redirect(url_for('login_admin'))

    conn = None
    form_values = request.form.to_dict() if request.method == 'POST' else {}
    try:
        conn = get_db_connection()
        with conn.cursor() as cursor:
            if request.method == 'POST':
                try:
                    data = _parse_form_hari_libur(request.form)
                except ValueError as error:
                    flash(str(error), 'error')
                    return _render_halaman_hari_libur(
                        cursor, form_values=form_values, status_code=400
                    )

                cursor.execute("""
                    INSERT INTO hari_libur (
                        nama_libur, jenis_libur, tanggal_mulai,
                        tanggal_selesai, keterangan
                    )
                    VALUES (%s, %s, %s, %s, %s)
                """, (
                    data['nama_libur'],
                    data['jenis_libur'],
                    data['tanggal_mulai'],
                    data['tanggal_selesai'],
                    data['keterangan']
                ))
                conn.commit()
                flash('Hari libur berhasil ditambahkan.', 'success')
                return redirect(url_for('admin_hari_libur'))

            return _render_halaman_hari_libur(cursor)
    except Exception:
        if conn:
            conn.rollback()
        print('ERROR MENGELOLA HARI LIBUR ADMIN.')
        traceback.print_exc()
        return 'Terjadi kesalahan saat mengelola hari libur.', 500
    finally:
        if conn:
            conn.close()


@app.route('/admin/hari-libur/<int:id_libur>/edit', methods=['GET', 'POST'])
def admin_edit_hari_libur(id_libur):
    if 'admin_id' not in session or session.get('role') != 'admin':
        return redirect(url_for('login_admin'))

    conn = None
    form_values = request.form.to_dict() if request.method == 'POST' else {}
    try:
        conn = get_db_connection()
        with conn.cursor() as cursor:
            cursor.execute("""
                SELECT id_libur, nama_libur, jenis_libur,
                       tanggal_mulai, tanggal_selesai, keterangan
                FROM hari_libur
                WHERE id_libur = %s
                LIMIT 1
            """, (id_libur,))
            hari_libur_edit = cursor.fetchone()
            if not hari_libur_edit:
                flash('Data hari libur tidak ditemukan.', 'error')
                return redirect(url_for('admin_hari_libur'))

            if request.method == 'POST':
                try:
                    data = _parse_form_hari_libur(request.form)
                except ValueError as error:
                    flash(str(error), 'error')
                    return _render_halaman_hari_libur(
                        cursor,
                        form_values=form_values,
                        hari_libur_edit=hari_libur_edit,
                        status_code=400
                    )

                cursor.execute("""
                    UPDATE hari_libur
                    SET nama_libur = %s,
                        jenis_libur = %s,
                        tanggal_mulai = %s,
                        tanggal_selesai = %s,
                        keterangan = %s
                    WHERE id_libur = %s
                """, (
                    data['nama_libur'],
                    data['jenis_libur'],
                    data['tanggal_mulai'],
                    data['tanggal_selesai'],
                    data['keterangan'],
                    id_libur
                ))
                conn.commit()
                flash('Hari libur berhasil diperbarui.', 'success')
                return redirect(url_for('admin_hari_libur'))

            return _render_halaman_hari_libur(
                cursor, hari_libur_edit=hari_libur_edit
            )
    except Exception:
        if conn:
            conn.rollback()
        print('ERROR MENGUBAH HARI LIBUR ADMIN.')
        traceback.print_exc()
        return 'Terjadi kesalahan saat mengubah hari libur.', 500
    finally:
        if conn:
            conn.close()


@app.route('/admin/hari-libur/<int:id_libur>/hapus', methods=['POST'])
def admin_hapus_hari_libur(id_libur):
    if 'admin_id' not in session or session.get('role') != 'admin':
        return redirect(url_for('login_admin'))

    conn = None
    try:
        conn = get_db_connection()
        with conn.cursor() as cursor:
            cursor.execute(
                "DELETE FROM hari_libur WHERE id_libur = %s",
                (id_libur,)
            )
            if cursor.rowcount:
                conn.commit()
                flash('Hari libur berhasil dihapus.', 'success')
            else:
                conn.rollback()
                flash('Data hari libur tidak ditemukan.', 'error')
        return redirect(url_for('admin_hari_libur'))
    except Exception:
        if conn:
            conn.rollback()
        print('ERROR MENGHAPUS HARI LIBUR ADMIN.')
        traceback.print_exc()
        return 'Terjadi kesalahan saat menghapus hari libur.', 500
    finally:
        if conn:
            conn.close()


@app.route('/admin/pengaturan-jadwal', methods=['GET', 'POST'])
def pengaturan_jadwal_admin():

    if session.get('role') != 'admin':
        return redirect(url_for('login_admin'))

    conn = None

    try:
        conn = get_db_connection()

        if request.method == 'POST':

            jam_mulai_masuk = request.form.get('jam_mulai_masuk')
            jam_selesai_masuk = request.form.get('jam_selesai_masuk')
            jam_mulai_pulang = request.form.get('jam_mulai_pulang')
            jam_selesai_pulang = request.form.get('jam_selesai_pulang')
            aktif_masuk = request.form.get('aktif_masuk') == '1'
            aktif_pulang = request.form.get('aktif_pulang') == '1'

            if not all([
                jam_mulai_masuk,
                jam_selesai_masuk,
                jam_mulai_pulang,
                jam_selesai_pulang
            ]):
                return 'Semua jadwal wajib diisi.', 400

            if jam_mulai_masuk >= jam_selesai_masuk:
                return 'Batas akhir absensi masuk harus setelah waktu mulai.', 400

            if jam_mulai_pulang >= jam_selesai_pulang:
                return 'Batas akhir absensi pulang harus setelah waktu mulai.', 400

            with conn.cursor() as cursor:

                cursor.execute("""
                    SELECT id
                    FROM pengaturan_absensi
                    ORDER BY id DESC
                    LIMIT 1
                """)

                data_lama = cursor.fetchone()

                if data_lama:
                    cursor.execute("""
                        UPDATE pengaturan_absensi
                        SET
                            jam_mulai_masuk = %s,
                            jam_selesai_masuk = %s,
                            jam_mulai_pulang = %s,
                            jam_selesai_pulang = %s,
                            aktif_masuk = %s,
                            aktif_pulang = %s
                        WHERE id = %s
                    """, (
                        jam_mulai_masuk,
                        jam_selesai_masuk,
                        jam_mulai_pulang,
                        jam_selesai_pulang,
                        aktif_masuk,
                        aktif_pulang,
                        data_lama['id']
                    ))

                else:
                    cursor.execute("""
                        INSERT INTO pengaturan_absensi (
                            jam_mulai_masuk,
                            jam_selesai_masuk,
                            jam_mulai_pulang,
                            jam_selesai_pulang,
                            aktif_masuk,
                            aktif_pulang
                        )
                        VALUES (%s, %s, %s, %s, %s, %s)
                    """, (
                        jam_mulai_masuk,
                        jam_selesai_masuk,
                        jam_mulai_pulang,
                        jam_selesai_pulang,
                        aktif_masuk,
                        aktif_pulang
                    ))

            conn.commit()

            return redirect(url_for('pengaturan_jadwal_admin'))

        with conn.cursor() as cursor:
            cursor.execute("""
                SELECT *
                FROM pengaturan_absensi
                ORDER BY id DESC
                LIMIT 1
            """)
            jadwal = cursor.fetchone()

        return render_template(
            'admin/pengaturan_jadwal_admin.html',
            jadwal=jadwal
        )

    except Exception:
        if conn:
            conn.rollback()

        print('ERROR PENGATURAN JADWAL')
        traceback.print_exc()
        return 'Terjadi kesalahan saat menyimpan jadwal.', 500

    finally:
        if conn:
            conn.close()



# ------------------------------------------
# PENGATURAN GPS
# ------------------------------------------


@app.route('/admin/siswa')
def admin_data_siswa():
    if 'admin_id' not in session or session.get('role') != 'admin':
        return redirect(url_for('login_admin'))

    cari = request.args.get('cari', '').strip()
    kelas_filter = request.args.get('kelas', '').strip()
    status_filter = request.args.get('status', '').strip()
    id_kelas_terpilih = None
    if kelas_filter:
        try:
            id_kelas_terpilih = int(kelas_filter)
        except ValueError:
            return 'ID kelas tidak valid.', 400

    conn = get_db_connection()

    try:
        with conn.cursor() as cursor:
            cursor.execute("""
                SELECT
                    k.id_kelas,
                    k.nama_kelas,
                    k.tingkat,
                    COUNT(s.NISN) AS jumlah_siswa
                FROM kelas k
                LEFT JOIN siswa s
                    ON s.kelas_id = k.id_kelas
                GROUP BY k.id_kelas, k.nama_kelas, k.tingkat
                ORDER BY k.tingkat, k.nama_kelas
            """)
            daftar_kelas = cursor.fetchall()

            kelas_terpilih = None
            if id_kelas_terpilih is not None:
                kelas_terpilih = next(
                    (
                        kelas for kelas in daftar_kelas
                        if kelas['id_kelas'] == id_kelas_terpilih
                    ),
                    None
                )
                if not kelas_terpilih:
                    return 'Data kelas tidak ditemukan.', 404

            query = """
                SELECT
                    s.NISN,
                    s.Nama_Lengkap,
                    s.Email,
                    s.foto_wajah,
                    s.status_siswa,
                    k.id_kelas,
                    k.nama_kelas
                FROM siswa s
                LEFT JOIN kelas k ON s.kelas_id = k.id_kelas
                WHERE 1=1
            """
            params = []

            if id_kelas_terpilih is not None:
                query += " AND s.kelas_id = %s"
                params.append(id_kelas_terpilih)

            if cari:
                query += """
                    AND (
                        s.NISN LIKE %s
                        OR s.Nama_Lengkap LIKE %s
                        OR s.Email LIKE %s
                    )
                """
                kata = f"%{cari}%"
                params.extend((kata, kata, kata))

            if status_filter == 'Aktif':
                query += " AND (s.status_siswa = %s OR s.status_siswa IS NULL)"
                params.append(status_filter)
            elif status_filter in ('Pindah', 'Lulus', 'Nonaktif'):
                query += " AND s.status_siswa = %s"
                params.append(status_filter)

            query += " ORDER BY s.Nama_Lengkap ASC"
            if kelas_terpilih:
                cursor.execute(query, params)
                daftar_siswa = cursor.fetchall()
            else:
                daftar_siswa = []

            # Menghitung jumlah seluruh siswa
            cursor.execute("""
                SELECT COUNT(*) AS total
                FROM siswa
            """)
            total_siswa = cursor.fetchone()['total']

            # Menghitung siswa berdasarkan status
            cursor.execute("""
                SELECT
                    SUM(CASE WHEN status_siswa = 'Aktif' OR status_siswa IS NULL
                        THEN 1 ELSE 0 END) AS aktif,
                    SUM(CASE WHEN status_siswa = 'Pindah' THEN 1 ELSE 0 END) AS pindah,
                    SUM(CASE WHEN status_siswa = 'Lulus' THEN 1 ELSE 0 END) AS lulus
                FROM siswa
            """)

            statistik = cursor.fetchone()

        return render_template(
            'admin/admin_data_siswa.html',
            daftar_siswa=daftar_siswa,
            daftar_kelas=daftar_kelas,
            kelas_terpilih=kelas_terpilih,
            total_siswa=total_siswa,
            total_aktif=statistik['aktif'] or 0,
            total_pindah=statistik['pindah'] or 0,
            total_lulus=statistik['lulus'] or 0
        )

    finally:
        conn.close()


@app.route('/admin/siswa/tambah', methods=['GET', 'POST'])
def admin_tambah_siswa():
    if 'admin_id' not in session:
        return redirect(url_for('login_admin'))

    conn = None
    foto_baru = None
    try:
        conn = get_db_connection()
        with conn.cursor() as cursor:
            cursor.execute("""
                SELECT id_kelas, nama_kelas
                FROM kelas
                ORDER BY nama_kelas ASC
            """)
            daftar_kelas = cursor.fetchall()

            if request.method == 'POST':
                nisn = request.form.get('nisn', '').strip()
                nama = request.form.get('nama', '').strip()
                email = request.form.get('email', '').strip()
                password = request.form.get('password', '')
                kelas_id = request.form.get('kelas_id', '').strip()
                file_foto = request.files.get('foto_wajah')

                if not all((nisn, nama, email, password, kelas_id)):
                    return render_template(
                        'admin/form_tambah_siswa.html',
                        daftar_kelas=daftar_kelas,
                        error='Semua kolom wajib diisi.'
                    ), 400
                if len(password) < 8:
                    return render_template(
                        'admin/form_tambah_siswa.html',
                        daftar_kelas=daftar_kelas,
                        error='Password harus terdiri dari minimal 8 karakter.'
                    ), 400
                if not file_foto or not file_foto.filename:
                    return render_template(
                        'admin/form_tambah_siswa.html',
                        daftar_kelas=daftar_kelas,
                        error='Foto wajah siswa wajib diunggah.'
                    ), 400

                try:
                    kelas_id = int(kelas_id)
                except ValueError:
                    return render_template(
                        'admin/form_tambah_siswa.html',
                        daftar_kelas=daftar_kelas,
                        error='Kelas yang dipilih tidak valid.'
                    ), 400

                cursor.execute(
                    "SELECT id_kelas FROM kelas WHERE id_kelas = %s",
                    (kelas_id,)
                )
                if not cursor.fetchone():
                    return render_template(
                        'admin/form_tambah_siswa.html',
                        daftar_kelas=daftar_kelas,
                        error='Kelas yang dipilih tidak ditemukan.'
                    ), 400

                foto_path, foto_baru = simpan_foto_profil(file_foto, nisn)
                cursor.execute("""
                    INSERT INTO siswa
                        (NISN, password, Nama_Lengkap, Email, foto_wajah, kelas_id)
                    VALUES (%s, %s, %s, %s, %s, %s)
                """, (
                    nisn,
                    generate_password_hash(password),
                    nama,
                    email,
                    foto_path,
                    kelas_id
                ))
                conn.commit()
                return redirect(url_for('admin_data_siswa'))

        return render_template(
            'admin/form_tambah_siswa.html',
            daftar_kelas=daftar_kelas
        )
    except ValueError as error:
        if conn:
            conn.rollback()
        return render_template(
            'admin/form_tambah_siswa.html',
            daftar_kelas=daftar_kelas if 'daftar_kelas' in locals() else [],
            error=str(error)
        ), 400
    except pymysql.err.IntegrityError:
        if conn:
            conn.rollback()
        if foto_baru and os.path.isfile(foto_baru):
            os.remove(foto_baru)
        return render_template(
            'admin/form_tambah_siswa.html',
            daftar_kelas=daftar_kelas if 'daftar_kelas' in locals() else [],
            error='NISN atau email tersebut sudah terdaftar.'
        ), 400
    except Exception:
        if conn:
            conn.rollback()
        if foto_baru and os.path.isfile(foto_baru):
            os.remove(foto_baru)
        print('Gagal menambahkan data siswa.')
        traceback.print_exc()
        return 'Terjadi kesalahan saat menyimpan data siswa.', 500
    finally:
        if conn:
            conn.close()


@app.route('/admin/siswa/<nisn>')
def admin_detail_siswa(nisn):
    if 'admin_id' not in session:
        return redirect(url_for('login_admin'))

    conn = get_db_connection()
    try:
        with conn.cursor() as cursor:
            cursor.execute("""
                SELECT s.NISN, s.Nama_Lengkap, s.Email, s.foto_wajah,
                       s.status_siswa, k.nama_kelas
                FROM siswa s
                LEFT JOIN kelas k ON s.kelas_id = k.id_kelas
                WHERE s.NISN = %s
                LIMIT 1
            """, (nisn,))
            siswa = cursor.fetchone()
        if not siswa:
            return 'Data siswa tidak ditemukan.', 404
        return render_template('admin/detail_siswa.html', siswa=siswa)
    finally:
        conn.close()


@app.route('/admin/siswa/edit/<nisn>', methods=['GET', 'POST'])
def admin_edit_siswa(nisn):
    if 'admin_id' not in session:
        return redirect(url_for('login_admin'))

    conn = None
    foto_baru = None
    try:
        conn = get_db_connection()
        with conn.cursor() as cursor:
            cursor.execute("""
                SELECT NISN, Nama_Lengkap, Email, foto_wajah, kelas_id, status_siswa
                FROM siswa
                WHERE NISN = %s
                LIMIT 1
            """, (nisn,))
            siswa = cursor.fetchone()
            if not siswa:
                return 'Data siswa tidak ditemukan.', 404

            cursor.execute("""
                SELECT id_kelas, nama_kelas
                FROM kelas
                ORDER BY nama_kelas ASC
            """)
            daftar_kelas = cursor.fetchall()

            if request.method == 'POST':
                nama = request.form.get('nama', '').strip()
                email = request.form.get('email', '').strip()
                kelas_id = request.form.get('kelas_id', '').strip()
                status = request.form.get('status_siswa', '').strip()
                file_foto = request.files.get('foto_wajah')

                if not all((nama, email, kelas_id)):
                    return render_template(
                        'admin/edit_siswa.html',
                        siswa=siswa,
                        daftar_kelas=daftar_kelas,
                        error='Nama, email, dan kelas wajib diisi.'
                    ), 400
                if status not in ('Aktif', 'Pindah', 'Lulus', 'Nonaktif'):
                    return render_template(
                        'admin/edit_siswa.html',
                        siswa=siswa,
                        daftar_kelas=daftar_kelas,
                        error='Status siswa tidak valid.'
                    ), 400
                try:
                    kelas_id = int(kelas_id)
                except ValueError:
                    return render_template(
                        'admin/edit_siswa.html',
                        siswa=siswa,
                        daftar_kelas=daftar_kelas,
                        error='Kelas yang dipilih tidak valid.'
                    ), 400

                cursor.execute(
                    "SELECT id_kelas FROM kelas WHERE id_kelas = %s",
                    (kelas_id,)
                )
                if not cursor.fetchone():
                    return render_template(
                        'admin/edit_siswa.html',
                        siswa=siswa,
                        daftar_kelas=daftar_kelas,
                        error='Kelas yang dipilih tidak ditemukan.'
                    ), 400

                foto_path = siswa['foto_wajah']
                if file_foto and file_foto.filename:
                    foto_path, foto_baru = simpan_foto_profil(file_foto, nisn)

                cursor.execute("""
                    UPDATE siswa
                    SET Nama_Lengkap = %s, Email = %s, kelas_id = %s,
                        status_siswa = %s, foto_wajah = %s
                    WHERE NISN = %s
                """, (nama, email, kelas_id, status, foto_path, nisn))
                conn.commit()
                return redirect(url_for('admin_data_siswa'))

        return render_template(
            'admin/edit_siswa.html',
            siswa=siswa,
            daftar_kelas=daftar_kelas
        )
    except ValueError as error:
        if conn:
            conn.rollback()
        return render_template(
            'admin/edit_siswa.html',
            siswa=siswa if 'siswa' in locals() else {'NISN': nisn},
            daftar_kelas=daftar_kelas if 'daftar_kelas' in locals() else [],
            error=str(error)
        ), 400
    except pymysql.err.IntegrityError:
        if conn:
            conn.rollback()
        if foto_baru and os.path.isfile(foto_baru):
            os.remove(foto_baru)
        return render_template(
            'admin/edit_siswa.html',
            siswa=siswa,
            daftar_kelas=daftar_kelas,
            error='Email tersebut sudah digunakan.'
        ), 400
    except Exception:
        if conn:
            conn.rollback()
        if foto_baru and os.path.isfile(foto_baru):
            os.remove(foto_baru)
        print('Gagal mengubah data siswa.')
        traceback.print_exc()
        return 'Terjadi kesalahan saat mengubah data siswa.', 500
    finally:
        if conn:
            conn.close()


@app.route('/admin/siswa/arsip/<nisn>', methods=['POST'])
def admin_arsip_siswa(nisn):
    if 'admin_id' not in session or session.get('role') != 'admin':
        return redirect(url_for('login_admin'))

    conn = get_db_connection()
    try:
        with conn.cursor() as cursor:
            cursor.execute(
                "SELECT NISN, status_siswa FROM siswa WHERE NISN = %s LIMIT 1",
                (nisn,)
            )
            siswa = cursor.fetchone()
            if not siswa:
                flash('Data siswa tidak ditemukan.', 'error')
                return redirect(url_for('admin_data_siswa'))

            cursor.execute("""
                UPDATE siswa
                SET status_siswa = 'Nonaktif'
                WHERE NISN = %s
            """, (nisn,))
        conn.commit()
        flash(
            'Data siswa diarsipkan. Riwayat absensi dan kelas tetap tersimpan.',
            'success'
        )
        return redirect(url_for('admin_data_siswa'))
    except Exception:
        conn.rollback()
        print('GAGAL MENGARSIPKAN DATA SISWA.')
        traceback.print_exc()
        return 'Terjadi kesalahan saat mengarsipkan data siswa.', 500
    finally:
        conn.close()


@app.route('/admin/guru')
def admin_data_guru():
    if session.get('role') != 'admin':
        return redirect(url_for('login_admin'))

    cari = request.args.get('cari', '').strip()
    role = request.args.get('role', '').strip()

    conn = get_db_connection()

    try:
        with conn.cursor() as cursor:
            query = """
                SELECT
                    g.id_guru,
                    g.nip,
                    g.nama_lengkap,
                    g.email,
                    g.role,
                    g.created_at,
                    g.foto_profil,
                    CASE
                        WHEN g.role = 'admin' THEN 'Admin'
                        WHEN EXISTS (
                            SELECT 1
                            FROM kelas k
                            WHERE k.wali_kelas_id = g.id_guru
                        ) THEN 'Wali Kelas'
                        ELSE 'Guru'
                    END AS jabatan,
                    (
                        SELECT GROUP_CONCAT(
                            k.nama_kelas
                            ORDER BY k.tingkat, k.nama_kelas
                            SEPARATOR ', '
                        )
                        FROM kelas k
                        WHERE k.wali_kelas_id = g.id_guru
                    ) AS kelas_binaan
                FROM guru g
                WHERE 1=1
            """

            params = []

            if cari:
                query += """
                    AND (
                        g.nip LIKE %s
                        OR g.nama_lengkap LIKE %s
                        OR g.email LIKE %s
                    )
                """
                kata = f"%{cari}%"
                params.extend([kata, kata, kata])

            if role in ['guru', 'admin']:
                query += " AND g.role = %s"
                params.append(role)

            query += " ORDER BY g.nama_lengkap ASC"

            cursor.execute(query, params)
            daftar_guru = cursor.fetchall()

            cursor.execute("SELECT COUNT(*) AS total FROM guru")
            total_guru = cursor.fetchone()['total']

            cursor.execute("""
                SELECT
                    SUM(CASE WHEN role = 'guru' THEN 1 ELSE 0 END) AS guru,
                    SUM(CASE WHEN role = 'admin' THEN 1 ELSE 0 END) AS admin
                FROM guru
            """)
            statistik = cursor.fetchone()

        return render_template(
            'admin/admin_data_guru.html',
            daftar_guru=daftar_guru,
            total_guru=total_guru,
            total_guru_biasa=statistik['guru'] or 0,
            total_admin_guru=statistik['admin'] or 0,
            cari=cari,
            role=role
        )

    except Exception as e:
        print("ERROR DATA GURU ADMIN:", repr(e))
        traceback.print_exc()
        return "Terjadi kesalahan saat membuka Data Guru.", 500

    finally:
        conn.close()


def rentang_rekap_absensi(periode, tanggal_acuan):
    if periode == 'mingguan':
        tanggal_mulai = tanggal_acuan - timedelta(days=tanggal_acuan.weekday())
        tanggal_selesai = tanggal_mulai + timedelta(days=6)
        label = 'Mingguan'
    elif periode == 'bulanan':
        tanggal_mulai = tanggal_acuan.replace(day=1)
        if tanggal_acuan.month == 12:
            bulan_berikutnya = date(tanggal_acuan.year + 1, 1, 1)
        else:
            bulan_berikutnya = date(
                tanggal_acuan.year, tanggal_acuan.month + 1, 1
            )
        tanggal_selesai = bulan_berikutnya - timedelta(days=1)
        label = 'Bulanan'
    elif periode == 'semester':
        if tanggal_acuan.month >= 7:
            tanggal_mulai = date(tanggal_acuan.year, 7, 1)
            tanggal_selesai = date(tanggal_acuan.year, 12, 31)
            tahun_ajaran_semester = (
                f'{tanggal_acuan.year}/{tanggal_acuan.year + 1}'
            )
            nama_semester = 'Ganjil'
        else:
            tanggal_mulai = date(tanggal_acuan.year, 1, 1)
            tanggal_selesai = date(tanggal_acuan.year, 6, 30)
            tahun_ajaran_semester = (
                f'{tanggal_acuan.year - 1}/{tanggal_acuan.year}'
            )
            nama_semester = 'Genap'
        label = f'Semester {nama_semester} {tahun_ajaran_semester}'
    else:
        raise ValueError('Periode rekap tidak valid.')

    return tanggal_mulai, tanggal_selesai, label


def hitung_rekap_absensi(cursor, id_kelas, tanggal_mulai, tanggal_selesai, now=None):
    cursor.execute("""
        SELECT k.id_kelas, k.nama_kelas, k.tingkat, k.tahun_ajaran,
               g.nama_lengkap AS nama_wali
        FROM kelas k
        LEFT JOIN guru g ON g.id_guru = k.wali_kelas_id
        WHERE k.id_kelas = %s
        LIMIT 1
    """, (id_kelas,))
    kelas = cursor.fetchone()
    if not kelas:
        return None

    cursor.execute("""
        SELECT NISN, Nama_Lengkap
        FROM siswa
        WHERE kelas_id = %s
        ORDER BY Nama_Lengkap ASC
    """, (id_kelas,))
    daftar_siswa = cursor.fetchall()

    cursor.execute("""
        SELECT jp.id_jadwal, jp.id_mapel, jp.hari, jp.jam_selesai,
               jp.tanggal_mulai, jp.tanggal_selesai,
               mp.nama_mapel, g.nama_lengkap AS nama_guru
        FROM jadwal_pelajaran jp
        INNER JOIN mata_pelajaran mp ON mp.id_mapel = jp.id_mapel
        LEFT JOIN guru g ON g.id_guru = jp.id_guru
        WHERE jp.id_kelas = %s
          AND jp.tahun_ajaran = %s
          AND (jp.tanggal_mulai IS NULL OR jp.tanggal_mulai <= %s)
          AND (jp.tanggal_selesai IS NULL OR jp.tanggal_selesai >= %s)
        ORDER BY jp.hari, jp.jam_mulai
    """, (
        id_kelas,
        kelas['tahun_ajaran'],
        tanggal_selesai,
        tanggal_mulai
    ))
    daftar_jadwal = cursor.fetchall()

    mapel_ids = sorted({jadwal['id_mapel'] for jadwal in daftar_jadwal})
    absensi_per_sesi = {}
    if mapel_ids:
        placeholders = ', '.join(['%s'] * len(mapel_ids))
        cursor.execute(f"""
            SELECT id_mapel, nisn, tanggal, status
            FROM absensi_pelajaran
            WHERE id_mapel IN ({placeholders})
              AND tanggal BETWEEN %s AND %s
            ORDER BY id_absensi_pelajaran ASC
        """, tuple(mapel_ids) + (tanggal_mulai, tanggal_selesai))
        for absensi in cursor.fetchall():
            tanggal_absensi = absensi['tanggal']
            if isinstance(tanggal_absensi, datetime):
                tanggal_absensi = tanggal_absensi.date()
            key = (
                absensi['id_mapel'],
                absensi['nisn'],
                tanggal_absensi
            )
            absensi_per_sesi[key] = absensi['status']

    cursor.execute("""
        SELECT id_libur, nama_libur, tanggal_mulai, tanggal_selesai
        FROM hari_libur
        WHERE tanggal_mulai <= %s
          AND tanggal_selesai >= %s
        ORDER BY tanggal_mulai, id_libur
    """, (tanggal_selesai, tanggal_mulai))
    daftar_hari_libur = cursor.fetchall()
    nama_libur_per_tanggal = {}
    for libur in daftar_hari_libur:
        mulai_libur = libur['tanggal_mulai']
        selesai_libur = libur['tanggal_selesai']
        if isinstance(mulai_libur, datetime):
            mulai_libur = mulai_libur.date()
        if isinstance(selesai_libur, datetime):
            selesai_libur = selesai_libur.date()
        tanggal_libur = max(mulai_libur, tanggal_mulai)
        akhir_libur = min(selesai_libur, tanggal_selesai)
        while tanggal_libur <= akhir_libur:
            nama_libur_per_tanggal.setdefault(tanggal_libur, []).append(
                libur['nama_libur']
            )
            tanggal_libur += timedelta(days=1)

    nama_hari = {
        'senin': 'Senin', 'monday': 'Senin',
        'selasa': 'Selasa', 'tuesday': 'Selasa',
        'rabu': 'Rabu', 'wednesday': 'Rabu',
        'kamis': 'Kamis', 'thursday': 'Kamis',
        'jumat': 'Jumat', 'friday': 'Jumat',
        'sabtu': 'Sabtu', 'saturday': 'Sabtu',
        'minggu': 'Minggu', 'sunday': 'Minggu'
    }
    jadwal_per_hari = {}
    for jadwal in daftar_jadwal:
        hari = nama_hari.get(str(jadwal['hari']).strip().casefold())
        if hari:
            jadwal_per_hari.setdefault(hari, []).append(jadwal)

    hasil = {}
    for siswa in daftar_siswa:
        hasil[siswa['NISN']] = {
            'siswa': siswa,
            'Hadir': 0,
            'Izin': 0,
            'Sakit': 0,
            'Alfa': 0
        }

    waktu_sekarang = now or datetime.now()
    tanggal_hari_ini = waktu_sekarang.date()
    tanggal = tanggal_mulai
    jumlah_sesi = 0
    while tanggal <= tanggal_selesai and tanggal <= tanggal_hari_ini:
        if tanggal in nama_libur_per_tanggal:
            tanggal += timedelta(days=1)
            continue
        hari = nama_hari.get(tanggal.strftime('%A').casefold())
        jadwal_aktif_per_mapel = {}
        for jadwal in jadwal_per_hari.get(hari, []):
            mulai_berlaku = jadwal['tanggal_mulai']
            selesai_berlaku = jadwal['tanggal_selesai']
            if isinstance(mulai_berlaku, datetime):
                mulai_berlaku = mulai_berlaku.date()
            if isinstance(selesai_berlaku, datetime):
                selesai_berlaku = selesai_berlaku.date()
            if mulai_berlaku and tanggal < mulai_berlaku:
                continue
            if selesai_berlaku and tanggal > selesai_berlaku:
                continue

            jadwal_aktif_per_mapel.setdefault(
                jadwal['id_mapel'], []
            ).append(jadwal)

        for id_mapel, jadwal_mapel in jadwal_aktif_per_mapel.items():
            jam_selesai_mapel = []
            for jadwal in jadwal_mapel:
                jam_selesai = jadwal['jam_selesai']
                if isinstance(jam_selesai, timedelta):
                    jam_selesai = (datetime.min + jam_selesai).time()
                elif isinstance(jam_selesai, str):
                    jam_selesai = datetime.strptime(
                        jam_selesai, '%H:%M:%S'
                    ).time()
                jam_selesai_mapel.append(jam_selesai)

            jam_selesai_terakhir = max(jam_selesai_mapel)
            sesi_sudah_selesai = (
                tanggal < tanggal_hari_ini
                or jam_selesai_terakhir <= waktu_sekarang.time()
            )

            jumlah_sesi += 1
            for siswa in daftar_siswa:
                key = (id_mapel, siswa['NISN'], tanggal)
                status = absensi_per_sesi.get(key)
                if not sesi_sudah_selesai and status is None:
                    continue
                if status not in ('Hadir', 'Izin', 'Sakit', 'Alfa'):
                    status = 'Alfa'
                hasil[siswa['NISN']][status] += 1
        tanggal += timedelta(days=1)

    return {
        'kelas': kelas,
        'hari_libur': [
            {
                'tanggal': tanggal_libur,
                'nama_libur': ', '.join(nama_libur)
            }
            for tanggal_libur, nama_libur in sorted(
                nama_libur_per_tanggal.items()
            )
        ],
        'daftar_siswa': [
            {
                'nomor': nomor,
                'nama': data['siswa']['Nama_Lengkap'],
                'Hadir': data['Hadir'],
                'Izin': data['Izin'],
                'Sakit': data['Sakit'],
                'Alfa': data['Alfa']
            }
            for nomor, data in enumerate(hasil.values(), start=1)
        ],
        'jumlah_sesi': jumlah_sesi
    }


def parse_parameter_rekap(args):
    periode = args.get('periode', 'mingguan')
    if periode not in ('mingguan', 'bulanan', 'semester'):
        raise ValueError('Pilih periode mingguan, bulanan, atau semester.')

    try:
        tanggal_acuan = date.fromisoformat(
            args.get('tanggal_acuan', date.today().isoformat())
        )
        id_kelas = int(args.get('kelas', ''))
    except (TypeError, ValueError):
        raise ValueError('Pilih kelas dan tanggal acuan yang valid.') from None

    if id_kelas <= 0:
        raise ValueError('Pilih kelas yang valid.')

    tanggal_mulai, tanggal_selesai, label_periode = rentang_rekap_absensi(
        periode, tanggal_acuan
    )
    return (
        periode,
        id_kelas,
        tanggal_acuan,
        tanggal_mulai,
        tanggal_selesai,
        label_periode
    )


def path_logo_sekolah(logo):
    if not logo:
        return None

    logo = str(logo).strip().replace('\\', '/')
    folder_static = os.path.abspath(os.path.join(app.root_path, 'static'))
    if os.path.isabs(logo):
        path_logo = os.path.abspath(logo)
    else:
        if logo.startswith('static/'):
            logo = logo[7:]
        path_logo = os.path.abspath(
            os.path.join(folder_static, logo.replace('/', os.sep))
        )
    try:
        if os.path.commonpath((folder_static, path_logo)) != folder_static:
            return None
    except ValueError:
        return None
    return path_logo if os.path.isfile(path_logo) else None


def buat_pdf_rekap_absensi(rekap, sekolah, label_periode, tanggal_mulai,
                           tanggal_selesai):
    from xml.sax.saxutils import escape
    from reportlab.lib import colors
    from reportlab.lib.enums import TA_CENTER, TA_LEFT
    from reportlab.lib.pagesizes import A4
    from reportlab.lib.styles import ParagraphStyle, getSampleStyleSheet
    from reportlab.lib.units import mm
    from reportlab.platypus import (
        Image, KeepTogether, LongTable, Paragraph, SimpleDocTemplate,
        Spacer, Table, TableStyle
    )

    buffer = BytesIO()
    dokumen = SimpleDocTemplate(
        buffer,
        pagesize=A4,
        leftMargin=15 * mm,
        rightMargin=15 * mm,
        topMargin=13 * mm,
        bottomMargin=18 * mm,
        title='Laporan Rekap Absensi Siswa'
    )
    styles = getSampleStyleSheet()
    style_sekolah = ParagraphStyle(
        'NamaMadrasah', parent=styles['Title'], fontName='Helvetica-Bold',
        fontSize=15, leading=19, alignment=TA_CENTER, textColor=colors.HexColor('#124d38')
    )
    style_judul = ParagraphStyle(
        'JudulRekap', parent=styles['Heading2'], fontName='Helvetica-Bold',
        fontSize=12, leading=15, alignment=TA_CENTER, spaceBefore=5, spaceAfter=8
    )
    style_meta = ParagraphStyle(
        'MetaRekap', parent=styles['Normal'], fontSize=9, leading=12,
        alignment=TA_LEFT
    )
    style_nama = ParagraphStyle(
        'NamaSiswa', parent=styles['Normal'], fontSize=8.5, leading=11
    )
    style_catatan = ParagraphStyle(
        'CatatanRekap', parent=styles['Normal'], fontSize=8.5, leading=12
    )
    style_tanda_tangan = ParagraphStyle(
        'TandaTangan', parent=styles['Normal'], fontSize=9,
        leading=13, alignment=TA_CENTER
    )

    def teks_pdf(value):
        return escape(str(value).encode('cp1252', 'replace').decode('cp1252'))

    nama_sekolah = (
        (sekolah or {}).get('nama_sekolah') or 'PRESMA - Presensi Madrasah'
    )
    story = []
    logo_path = path_logo_sekolah((sekolah or {}).get('logo'))
    if logo_path:
        try:
            logo = Image(logo_path, width=20 * mm, height=20 * mm, kind='proportional')
            header = Table(
                [[logo, Paragraph(teks_pdf(nama_sekolah), style_sekolah)]],
                colWidths=[25 * mm, 155 * mm]
            )
            header.setStyle(TableStyle([
                ('VALIGN', (0, 0), (-1, -1), 'MIDDLE'),
                ('ALIGN', (1, 0), (1, 0), 'CENTER'),
                ('LEFTPADDING', (0, 0), (-1, -1), 0),
                ('RIGHTPADDING', (0, 0), (-1, -1), 0),
                ('BOTTOMPADDING', (0, 0), (-1, -1), 5)
            ]))
            story.append(header)
        except (OSError, ValueError) as error:
            print('Logo sekolah tidak dapat dibaca untuk PDF:', repr(error))
            story.append(Paragraph(teks_pdf(nama_sekolah), style_sekolah))
    else:
        story.append(Paragraph(teks_pdf(nama_sekolah), style_sekolah))

    story.append(Paragraph('LAPORAN REKAP ABSENSI SISWA', style_judul))
    kelas = rekap['kelas']
    metadata = [
        [
            Paragraph('<b>Tahun Ajaran</b>', style_meta),
            Paragraph(teks_pdf(kelas['tahun_ajaran'] or '-'), style_meta),
            Paragraph('<b>Kelas</b>', style_meta),
            Paragraph(teks_pdf(kelas['nama_kelas']), style_meta)
        ],
        [
            Paragraph('<b>Periode</b>', style_meta),
            Paragraph(teks_pdf(label_periode), style_meta),
            Paragraph('<b>Wali Kelas</b>', style_meta),
            Paragraph(teks_pdf(kelas.get('nama_wali') or '-'), style_meta)
        ],
        [
            Paragraph('<b>Rentang Tanggal</b>', style_meta),
            Paragraph(
                f'{tanggal_mulai.strftime("%d-%m-%Y")} s.d. '
                f'{tanggal_selesai.strftime("%d-%m-%Y")}',
                style_meta
            ),
            '', ''
        ]
    ]
    tabel_metadata = Table(
        metadata, colWidths=[25 * mm, 65 * mm, 24 * mm, 66 * mm]
    )
    tabel_metadata.setStyle(TableStyle([
        ('VALIGN', (0, 0), (-1, -1), 'TOP'),
        ('BACKGROUND', (0, 0), (0, -1), colors.HexColor('#f1f6f3')),
        ('BACKGROUND', (2, 0), (2, 1), colors.HexColor('#f1f6f3')),
        ('BOX', (0, 0), (-1, -1), .5, colors.HexColor('#d5e2da')),
        ('INNERGRID', (0, 0), (-1, -1), .35, colors.HexColor('#d5e2da')),
        ('LEFTPADDING', (0, 0), (-1, -1), 6),
        ('RIGHTPADDING', (0, 0), (-1, -1), 6),
        ('TOPPADDING', (0, 0), (-1, -1), 5),
        ('BOTTOMPADDING', (0, 0), (-1, -1), 5)
    ]))
    story.extend((tabel_metadata, Spacer(1, 7 * mm)))

    isi_tabel = [[
        'No.', 'Nama Siswa', 'Hadir', 'Izin', 'Sakit', 'Alfa'
    ]]
    for baris in rekap['daftar_siswa']:
        isi_tabel.append([
            str(baris['nomor']),
            Paragraph(teks_pdf(baris['nama']), style_nama),
            str(baris['Hadir']),
            str(baris['Izin']),
            str(baris['Sakit']),
            str(baris['Alfa'])
        ])
    if not rekap['daftar_siswa']:
        isi_tabel.append([
            '', Paragraph('Tidak ada siswa pada kelas ini.', style_nama),
            '', '', '', ''
        ])

    tabel_absensi = LongTable(
        isi_tabel,
        colWidths=[12 * mm, 78 * mm, 22.5 * mm, 22.5 * mm, 22.5 * mm, 22.5 * mm],
        repeatRows=1,
        hAlign='LEFT'
    )
    gaya_tabel = [
        ('BACKGROUND', (0, 0), (-1, 0), colors.HexColor('#075c3b')),
        ('TEXTCOLOR', (0, 0), (-1, 0), colors.white),
        ('FONTNAME', (0, 0), (-1, 0), 'Helvetica-Bold'),
        ('FONTSIZE', (0, 0), (-1, 0), 9),
        ('ALIGN', (0, 0), (0, -1), 'CENTER'),
        ('ALIGN', (2, 0), (-1, -1), 'CENTER'),
        ('VALIGN', (0, 0), (-1, -1), 'MIDDLE'),
        ('GRID', (0, 0), (-1, -1), .45, colors.HexColor('#cbd5d0')),
        ('LEFTPADDING', (0, 0), (-1, -1), 6),
        ('RIGHTPADDING', (0, 0), (-1, -1), 6),
        ('TOPPADDING', (0, 0), (-1, -1), 6),
        ('BOTTOMPADDING', (0, 0), (-1, -1), 6)
    ]
    for nomor_baris in range(1, len(isi_tabel)):
        if nomor_baris % 2 == 0:
            gaya_tabel.append((
                'BACKGROUND', (0, nomor_baris), (-1, nomor_baris),
                colors.HexColor('#f7faf8')
            ))
    tabel_absensi.setStyle(TableStyle(gaya_tabel))
    story.append(tabel_absensi)
    if rekap.get('hari_libur'):
        rincian_hari_libur = '; '.join(
            f"{item['tanggal'].strftime('%d-%m-%Y')}: "
            f"{teks_pdf(item['nama_libur'])}"
            for item in rekap['hari_libur']
        )
        story.append(Spacer(1, 3 * mm))
        story.append(Paragraph(
            f'<b>Hari libur (tidak dihitung sebagai Alfa):</b> '
            f'{rincian_hari_libur}',
            style_catatan
        ))
    story.append(Spacer(1, 5 * mm))

    bulan_indonesia = (
        'Januari', 'Februari', 'Maret', 'April', 'Mei', 'Juni',
        'Juli', 'Agustus', 'September', 'Oktober', 'November', 'Desember'
    )
    hari_ini = date.today()
    tanggal_cetak = (
        f'{hari_ini.day} {bulan_indonesia[hari_ini.month - 1]} '
        f'{hari_ini.year}'
    )
    tempat_cetak = (
        (sekolah or {}).get('alamat')
        or nama_sekolah
        or 'Tempat'
    )
    tanda_tangan = Table([
        [
            Paragraph('', style_tanda_tangan),
            Paragraph(
                f'{teks_pdf(tempat_cetak)}, {tanggal_cetak}<br/>'
                'Wali Kelas',
                style_tanda_tangan
            )
        ],
        [
            '',
            Paragraph('<br/><br/><br/>(________________________)', style_tanda_tangan)
        ]
    ], colWidths=[90 * mm, 90 * mm])
    tanda_tangan.setStyle(TableStyle([
        ('VALIGN', (0, 0), (-1, -1), 'TOP'),
        ('ALIGN', (1, 0), (1, -1), 'CENTER'),
        ('LEFTPADDING', (0, 0), (-1, -1), 0),
        ('RIGHTPADDING', (0, 0), (-1, -1), 0)
    ]))
    story.append(KeepTogether([
        Paragraph(
            '<b>Keterangan:</b> H = Hadir, I = Izin, S = Sakit, A = Alfa.',
            style_catatan
        ),
        Spacer(1, 4 * mm),
        tanda_tangan
    ]))

    def gambar_footer(canvas, dokumen_selesai):
        canvas.saveState()
        canvas.setFont('Helvetica', 8)
        canvas.setFillColor(colors.HexColor('#64748b'))
        canvas.drawRightString(
            A4[0] - 15 * mm,
            9 * mm,
            f'Halaman {dokumen_selesai.page}'
        )
        canvas.restoreState()

    dokumen.build(story, onFirstPage=gambar_footer, onLaterPages=gambar_footer)
    buffer.seek(0)
    return buffer


def buat_pdf_arsip_konfirmasi(snapshot, arsip):
    from xml.sax.saxutils import escape
    from reportlab.lib import colors
    from reportlab.lib.enums import TA_CENTER
    from reportlab.lib.pagesizes import A4
    from reportlab.lib.styles import ParagraphStyle, getSampleStyleSheet
    from reportlab.lib.units import mm
    from reportlab.platypus import (
        LongTable, Paragraph, SimpleDocTemplate, Spacer, TableStyle
    )

    def teks(value):
        return escape(
            str(value if value is not None else '-')
            .encode('cp1252', 'replace')
            .decode('cp1252')
        )

    buffer = BytesIO()
    document = SimpleDocTemplate(
        buffer,
        pagesize=A4,
        leftMargin=15 * mm,
        rightMargin=15 * mm,
        topMargin=15 * mm,
        bottomMargin=15 * mm,
        title='Arsip Konfirmasi Kehadiran Guru'
    )
    styles = getSampleStyleSheet()
    title_style = ParagraphStyle(
        'ArsipTitle',
        parent=styles['Title'],
        fontName='Helvetica-Bold',
        fontSize=15,
        leading=19,
        alignment=TA_CENTER,
        textColor=colors.HexColor('#183b66'),
        spaceAfter=12
    )
    heading_style = ParagraphStyle(
        'ArsipHeading',
        parent=styles['Heading3'],
        fontName='Helvetica-Bold',
        fontSize=10,
        leading=13,
        textColor=colors.HexColor('#183b66'),
        spaceBefore=8,
        spaceAfter=4
    )
    normal_style = ParagraphStyle(
        'ArsipNormal',
        parent=styles['Normal'],
        fontSize=9,
        leading=12
    )
    cell_style = ParagraphStyle(
        'ArsipCell',
        parent=normal_style,
        fontSize=8,
        leading=10
    )

    guru = snapshot['guru']
    story = [
        Paragraph('ARSIP KONFIRMASI KETIDAKHADIRAN GURU', title_style),
        Paragraph(
            f"<b>Guru:</b> {teks(guru.get('nama_lengkap'))}"
            f" &nbsp;&nbsp; <b>NIP:</b> {teks(guru.get('nip'))}",
            normal_style
        ),
        Paragraph(
            f"<b>Tanggal tidak hadir:</b> "
            f"{teks(arsip['tanggal'].strftime('%d-%m-%Y'))}",
            normal_style
        ),
        Paragraph(
            f"<b>Alasan:</b> {teks(guru.get('keterangan'))}",
            normal_style
        ),
        Paragraph(
            f"<b>Waktu konfirmasi:</b> "
            f"{teks(guru.get('waktu_konfirmasi'))}"
            f" &nbsp;&nbsp; <b>Diarsipkan:</b> "
            f"{teks(arsip['diarsipkan_pada'])}",
            normal_style
        ),
        Spacer(1, 5 * mm)
    ]

    for nomor, jadwal in enumerate(snapshot.get('daftar_jadwal', []), start=1):
        if jadwal.get('status_pengganti') == 'Diganti':
            penanganan = (
                'Guru pengganti: '
                + str(jadwal.get('nama_pengganti') or '-')
            )
        else:
            penanganan = 'Jam Kosong'

        story.append(Paragraph(
            f"{nomor}. {teks(jadwal.get('nama_mapel'))} — "
            f"{teks(jadwal.get('nama_kelas'))}",
            heading_style
        ))
        story.append(Paragraph(
            f"<b>Jam:</b> {teks(jadwal.get('jam_mulai'))}–"
            f"{teks(jadwal.get('jam_selesai'))}"
            f" &nbsp;&nbsp; <b>Penanganan:</b> {teks(penanganan)}",
            normal_style
        ))

        rows = [[
            Paragraph('<b>No.</b>', cell_style),
            Paragraph('<b>Nama Siswa</b>', cell_style),
            Paragraph('<b>Status Absensi</b>', cell_style),
            Paragraph('<b>Waktu</b>', cell_style)
        ]]
        for nomor_siswa, siswa in enumerate(
            jadwal.get('daftar_siswa', []), start=1
        ):
            rows.append([
                str(nomor_siswa),
                Paragraph(teks(siswa.get('nama')), cell_style),
                Paragraph(teks(siswa.get('status')), cell_style),
                Paragraph(teks(siswa.get('waktu_absen')), cell_style)
            ])
        if len(rows) == 1:
            rows.append([
                '',
                Paragraph('Tidak ada data siswa di kelas ini.', cell_style),
                '',
                ''
            ])

        roster = LongTable(
            rows,
            colWidths=[12 * mm, 82 * mm, 43 * mm, 38 * mm],
            repeatRows=1,
            hAlign='LEFT'
        )
        roster.setStyle(TableStyle([
            ('BACKGROUND', (0, 0), (-1, 0), colors.HexColor('#183b66')),
            ('TEXTCOLOR', (0, 0), (-1, 0), colors.white),
            ('FONTNAME', (0, 0), (-1, 0), 'Helvetica-Bold'),
            ('GRID', (0, 0), (-1, -1), .4, colors.HexColor('#cbd5e1')),
            ('VALIGN', (0, 0), (-1, -1), 'MIDDLE'),
            ('ALIGN', (0, 0), (0, -1), 'CENTER'),
            ('LEFTPADDING', (0, 0), (-1, -1), 5),
            ('RIGHTPADDING', (0, 0), (-1, -1), 5),
            ('TOPPADDING', (0, 0), (-1, -1), 4),
            ('BOTTOMPADDING', (0, 0), (-1, -1), 4)
        ]))
        story.extend([roster, Spacer(1, 4 * mm)])

    def footer(canvas, doc):
        canvas.saveState()
        canvas.setFont('Helvetica', 8)
        canvas.setFillColor(colors.HexColor('#64748b'))
        canvas.drawRightString(
            A4[0] - 15 * mm,
            9 * mm,
            f'Halaman {doc.page}'
        )
        canvas.restoreState()

    document.build(story, onFirstPage=footer, onLaterPages=footer)
    buffer.seek(0)
    return buffer


@app.route('/admin/rekap-absensi')
def admin_rekap_absensi():
    if 'admin_id' not in session or session.get('role') != 'admin':
        return redirect(url_for('login_admin'))

    periode = request.args.get('periode', 'mingguan')
    tanggal_acuan = request.args.get('tanggal_acuan', date.today().isoformat())
    daftar_kelas = []
    rekap = None
    label_periode = None
    tanggal_mulai = None
    tanggal_selesai = None
    pesan_error = None
    status_kode = 200
    conn = get_db_connection()
    try:
        with conn.cursor() as cursor:
            cursor.execute("""
                SELECT id_kelas, nama_kelas, tingkat, tahun_ajaran
                FROM kelas
                ORDER BY tingkat, nama_kelas
            """)
            daftar_kelas = cursor.fetchall()

            if request.args.get('tampilkan') == '1':
                try:
                    (
                        periode,
                        id_kelas,
                        tanggal_acuan_obj,
                        tanggal_mulai,
                        tanggal_selesai,
                        label_periode
                    ) = parse_parameter_rekap(request.args)
                    tanggal_acuan = tanggal_acuan_obj.isoformat()
                    rekap = hitung_rekap_absensi(
                        cursor, id_kelas, tanggal_mulai, tanggal_selesai
                    )
                    if not rekap:
                        pesan_error = 'Kelas yang dipilih tidak ditemukan.'
                        status_kode = 404
                except ValueError as error:
                    pesan_error = str(error)
                    status_kode = 400

        return render_template(
            'admin/rekap_absensi.html',
            daftar_kelas=daftar_kelas,
            rekap=rekap,
            periode=periode,
            tanggal_acuan=tanggal_acuan,
            tanggal_mulai=tanggal_mulai.isoformat() if tanggal_mulai else '',
            tanggal_selesai=tanggal_selesai.isoformat() if tanggal_selesai else '',
            label_periode=label_periode,
            pesan_error=pesan_error,
            kelas_terpilih=request.args.get('kelas', '')
        ), status_kode
    except Exception:
        print('ERROR MEMBUKA REKAP ABSENSI ADMIN.')
        traceback.print_exc()
        return 'Terjadi kesalahan saat menampilkan rekap absensi.', 500
    finally:
        conn.close()


@app.route('/admin/rekap-absensi/cetak')
def admin_cetak_rekap_absensi():
    if 'admin_id' not in session or session.get('role') != 'admin':
        return redirect(url_for('login_admin'))

    try:
        (
            _,
            id_kelas,
            _,
            tanggal_mulai,
            tanggal_selesai,
            label_periode
        ) = parse_parameter_rekap(request.args)
    except ValueError as error:
        return str(error), 400

    conn = get_db_connection()
    try:
        with conn.cursor() as cursor:
            rekap = hitung_rekap_absensi(
                cursor, id_kelas, tanggal_mulai, tanggal_selesai
            )
            if not rekap:
                return 'Kelas yang dipilih tidak ditemukan.', 404
            cursor.execute("""
                SELECT nama_sekolah, logo, alamat
                FROM pengaturan_sekolah
                ORDER BY id DESC
                LIMIT 1
            """)
            sekolah = cursor.fetchone()

        pdf = buat_pdf_rekap_absensi(
            rekap,
            sekolah,
            label_periode,
            tanggal_mulai,
            tanggal_selesai
        )
        nama_file = (
            f"rekap_absensi_kelas_{id_kelas}_"
            f"{tanggal_mulai.isoformat()}_{tanggal_selesai.isoformat()}.pdf"
        )
        return send_file(
            pdf,
            mimetype='application/pdf',
            as_attachment=True,
            download_name=nama_file
        )
    except Exception:
        print('ERROR MEMBUAT PDF REKAP ABSENSI.')
        traceback.print_exc()
        return 'Terjadi kesalahan saat membuat PDF rekap absensi.', 500
    finally:
        conn.close()


@app.route('/admin/guru/<int:id_guru>')
def admin_detail_guru(id_guru):
    if 'admin_id' not in session or session.get('role') != 'admin':
        return redirect(url_for('login_admin'))

    conn = get_db_connection()
    try:
        with conn.cursor() as cursor:
            cursor.execute("""
                SELECT id_guru, nip, nama_lengkap, email, role,
                       created_at, foto_profil
                FROM guru
                WHERE id_guru = %s
                LIMIT 1
            """, (id_guru,))
            guru = cursor.fetchone()
        if not guru:
            return 'Data guru tidak ditemukan.', 404
        with conn.cursor() as cursor:
            cursor.execute("""
                SELECT nama_kelas, tingkat
                FROM kelas
                WHERE wali_kelas_id = %s
                ORDER BY tingkat, nama_kelas
            """, (id_guru,))
            kelas_wali = cursor.fetchall()
        return render_template(
            'admin/detail_guru.html',
            guru=guru,
            kelas_wali=kelas_wali
        )
    finally:
        conn.close()


@app.route('/admin/guru/edit/<int:id_guru>', methods=['GET', 'POST'])
def admin_edit_guru(id_guru):
    if 'admin_id' not in session or session.get('role') != 'admin':
        return redirect(url_for('login_admin'))

    conn = None
    foto_baru = None
    guru = None
    daftar_kelas = []
    kelas_wali_saat_ini = []
    kelas_wali_terpilih = ''
    try:
        conn = get_db_connection()
        with conn.cursor() as cursor:
            cursor.execute("""
                SELECT id_guru, nip, nama_lengkap, email, role,
                       created_at, foto_profil
                FROM guru
                WHERE id_guru = %s
                LIMIT 1
            """, (id_guru,))
            guru = cursor.fetchone()
            if not guru:
                return 'Data guru tidak ditemukan.', 404

            cursor.execute("""
                SELECT
                    k.id_kelas,
                    k.nama_kelas,
                    k.tingkat,
                    k.wali_kelas_id,
                    wali.nama_lengkap AS nama_wali
                FROM kelas k
                LEFT JOIN guru wali
                    ON wali.id_guru = k.wali_kelas_id
                ORDER BY k.tingkat, k.nama_kelas
            """)
            daftar_kelas = cursor.fetchall()
            kelas_wali_saat_ini = [
                kelas for kelas in daftar_kelas
                if kelas['wali_kelas_id'] == id_guru
            ]

            if request.method == 'POST':
                nip = request.form.get('nip', '').strip() or None
                nama = request.form.get('nama_lengkap', '').strip()
                email = request.form.get('email', '').strip()
                kelas_wali_terpilih = request.form.get(
                    'id_kelas_wali', ''
                ).strip()
                file_foto = request.files.get('foto_profil')
                if not nama or not email:
                    return render_template(
                        'admin/edit_guru.html',
                        guru=guru,
                        daftar_kelas=daftar_kelas,
                        kelas_wali_saat_ini=kelas_wali_saat_ini,
                        kelas_wali_terpilih=kelas_wali_terpilih,
                        error='Nama lengkap dan email wajib diisi.'
                    ), 400

                id_kelas_wali = None
                if kelas_wali_terpilih != '__berhenti__':
                    try:
                        id_kelas_wali = int(kelas_wali_terpilih)
                    except (TypeError, ValueError):
                        raise ValueError(
                            'Pilih satu kelas wali atau opsi berhenti menjadi wali.'
                        )

                    cursor.execute("""
                        SELECT wali_kelas_id
                        FROM kelas
                        WHERE id_kelas = %s
                        FOR UPDATE
                    """, (id_kelas_wali,))
                    kelas_tujuan = cursor.fetchone()
                    if not kelas_tujuan:
                        raise ValueError('Kelas yang dipilih tidak ditemukan.')
                    if (
                        kelas_tujuan['wali_kelas_id'] is not None
                        and kelas_tujuan['wali_kelas_id'] != id_guru
                    ):
                        raise ValueError(
                            'Kelas tersebut sudah memiliki wali kelas lain. '
                            'Pilih kelas yang belum memiliki wali.'
                        )

                foto_path = guru['foto_profil']
                if file_foto and file_foto.filename:
                    foto_path, foto_baru = simpan_foto_profil(
                        file_foto, f'guru_{id_guru}'
                    )

                cursor.execute("""
                    UPDATE guru
                    SET nip = %s, nama_lengkap = %s, email = %s,
                        foto_profil = %s
                    WHERE id_guru = %s
                """, (nip, nama, email, foto_path, id_guru))

                cursor.execute("""
                    UPDATE kelas
                    SET wali_kelas_id = NULL
                    WHERE wali_kelas_id = %s
                """, (id_guru,))
                if id_kelas_wali is not None:
                    cursor.execute("""
                        UPDATE kelas
                        SET wali_kelas_id = %s
                        WHERE id_kelas = %s
                    """, (id_guru, id_kelas_wali))
                conn.commit()
                return redirect(url_for('admin_data_guru'))

            if len(kelas_wali_saat_ini) == 1:
                kelas_wali_terpilih = str(
                    kelas_wali_saat_ini[0]['id_kelas']
                )
            elif not kelas_wali_saat_ini:
                kelas_wali_terpilih = '__berhenti__'

        return render_template(
            'admin/edit_guru.html',
            guru=guru,
            daftar_kelas=daftar_kelas,
            kelas_wali_saat_ini=kelas_wali_saat_ini,
            kelas_wali_terpilih=kelas_wali_terpilih
        )
    except ValueError as error:
        if conn:
            conn.rollback()
        return render_template(
            'admin/edit_guru.html',
            guru=guru if 'guru' in locals() else {'id_guru': id_guru},
            daftar_kelas=daftar_kelas,
            kelas_wali_saat_ini=kelas_wali_saat_ini,
            kelas_wali_terpilih=kelas_wali_terpilih,
            error=str(error)
        ), 400
    except pymysql.err.IntegrityError:
        if conn:
            conn.rollback()
        if foto_baru and os.path.isfile(foto_baru):
            os.remove(foto_baru)
        return render_template(
            'admin/edit_guru.html',
            guru=guru,
            daftar_kelas=daftar_kelas,
            kelas_wali_saat_ini=kelas_wali_saat_ini,
            kelas_wali_terpilih=kelas_wali_terpilih,
            error='NIP atau email tersebut sudah digunakan.'
        ), 400
    except Exception:
        if conn:
            conn.rollback()
        if foto_baru and os.path.isfile(foto_baru):
            os.remove(foto_baru)
        print('GAGAL MENGUBAH DATA GURU.')
        traceback.print_exc()
        return 'Terjadi kesalahan saat mengubah data guru.', 500
    finally:
        if conn:
            conn.close()


@app.route('/admin/guru/hapus/<int:id_guru>', methods=['POST'])
def admin_hapus_guru(id_guru):
    if 'admin_id' not in session or session.get('role') != 'admin':
        return redirect(url_for('login_admin'))

    conn = get_db_connection()
    try:
        with conn.cursor() as cursor:
            cursor.execute("""
                SELECT role, foto_profil
                FROM guru
                WHERE id_guru = %s
                LIMIT 1
            """, (id_guru,))
            guru = cursor.fetchone()
            if not guru:
                flash('Data guru tidak ditemukan.', 'error')
                return redirect(url_for('admin_data_guru'))
            if guru['role'] != 'guru':
                flash('Akun admin tidak dapat dihapus dari menu Data Guru.', 'error')
                return redirect(url_for('admin_data_guru'))

            cursor.execute("""
                SELECT COUNT(*) AS total
                FROM absensi_pelajaran ap
                INNER JOIN jadwal_pelajaran jp
                    ON jp.id_jadwal = ap.id_jadwal
                WHERE jp.id_guru = %s
            """, (id_guru,))
            if cursor.fetchone()['total']:
                flash(
                    'Guru tidak dapat dihapus karena jadwalnya memiliki riwayat absensi pelajaran.',
                    'error'
                )
                return redirect(url_for('admin_data_guru'))

            cursor.execute(
                "SELECT id_jadwal FROM jadwal_pelajaran WHERE id_guru = %s",
                (id_guru,)
            )
            jadwal = cursor.fetchall()
            id_jadwal = [item['id_jadwal'] for item in jadwal]

            if id_jadwal:
                placeholders = ', '.join(['%s'] * len(id_jadwal))
                cursor.execute(
                    "DELETE FROM sesi_pelajaran "
                    f"WHERE id_jadwal IN ({placeholders})",
                    id_jadwal
                )
                cursor.execute(
                    "DELETE FROM pengganti_jadwal_guru "
                    f"WHERE id_jadwal IN ({placeholders})",
                    id_jadwal
                )
                cursor.execute(
                    "DELETE FROM jadwal_pelajaran WHERE id_guru = %s",
                    (id_guru,)
                )

            cursor.execute(
                "DELETE FROM sesi_pelajaran WHERE id_guru = %s",
                (id_guru,)
            )
            cursor.execute("""
                UPDATE pengganti_jadwal_guru
                SET id_guru_pengganti = NULL
                WHERE id_guru_pengganti = %s
            """, (id_guru,))
            cursor.execute(
                "DELETE FROM guru WHERE id_guru = %s AND role = 'guru'",
                (id_guru,)
            )
        conn.commit()

        foto_terhapus = hapus_file_foto_profil(guru['foto_profil'])
        if foto_terhapus:
            flash(
                'Data guru beserta jadwal tanpa riwayat absensi berhasil dihapus.',
                'success'
            )
        else:
            flash(
                'Data guru berhasil dihapus, tetapi file foto profil gagal dihapus.',
                'warning'
            )
        return redirect(url_for('admin_data_guru'))
    except Exception:
        conn.rollback()
        print('GAGAL MENGHAPUS DATA GURU.')
        traceback.print_exc()
        return 'Terjadi kesalahan saat menghapus data guru.', 500
    finally:
        conn.close()


@app.route('/admin/kelas')
def admin_data_kelas():
    if session.get('role') != 'admin':
        return redirect(url_for('login_admin'))

    conn = get_db_connection()

    try:
        with conn.cursor() as cursor:
            cursor.execute("""
                SELECT
                    k.id_kelas,
                    k.nama_kelas,
                    k.tingkat,
                    k.tahun_ajaran,
                    g.nama_lengkap AS nama_wali,
                    (
                        SELECT COUNT(*)
                        FROM siswa s
                        WHERE s.kelas_id = k.id_kelas
                        AND s.status_siswa = 'Aktif'
                    ) AS jumlah_siswa
                FROM kelas k
                LEFT JOIN guru g
                    ON k.wali_kelas_id = g.id_guru
                ORDER BY k.tingkat, k.nama_kelas
            """)

            daftar_kelas = cursor.fetchall()

        return render_template(
            'admin/admin_data_kelas.html',
            daftar_kelas=daftar_kelas
        )

    except Exception as e:
        print("ERROR DATA KELAS ADMIN:", repr(e))
        traceback.print_exc()
        return "Terjadi kesalahan saat membuka Data Kelas.", 500

    finally:
        conn.close()



@app.route('/admin/mata-pelajaran')
def admin_mata_pelajaran():
    if session.get('role') != 'admin':
        return redirect(url_for('login_admin'))

    cari = request.args.get('cari', '').strip()
    conn = get_db_connection()

    try:
        with conn.cursor() as cursor:
            query = """
                SELECT id_mapel, nama_mapel, keterangan, created_at
                FROM mata_pelajaran
                WHERE 1=1
            """
            params = []

            if cari:
                query += " AND nama_mapel LIKE %s"
                params.append(f"%{cari}%")

            query += " ORDER BY nama_mapel ASC"

            cursor.execute(query, params)
            daftar_mapel = cursor.fetchall()

            cursor.execute("""
                SELECT COUNT(*) AS total
                FROM mata_pelajaran
            """)
            total_mapel = cursor.fetchone()['total']

        return render_template(
            'admin/admin_mata_pelajaran.html',
            daftar_mapel=daftar_mapel,
            total_mapel=total_mapel,
            cari=cari
        )

    except Exception as e:
        print("ERROR DATA MATA PELAJARAN:", repr(e))
        traceback.print_exc()
        return "Terjadi kesalahan saat membuka Mata Pelajaran.", 500

    finally:
        conn.close()


@app.route('/admin/mata-pelajaran/tambah', methods=['GET', 'POST'])
def admin_tambah_mapel():
    if session.get('role') != 'admin':
        return redirect(url_for('login_admin'))

    if request.method == 'POST':
        nama_mapel = request.form.get('nama_mapel', '').strip()
        keterangan = request.form.get('keterangan', '').strip()

        if not nama_mapel:
            return "Nama mata pelajaran wajib diisi.", 400

        conn = get_db_connection()
        try:
            with conn.cursor() as cursor:
                cursor.execute("""
                    INSERT INTO mata_pelajaran (nama_mapel, keterangan)
                    VALUES (%s, %s)
                """, (nama_mapel, keterangan or None))

            conn.commit()
            return redirect(url_for('admin_mata_pelajaran'))

        except Exception as e:
            conn.rollback()
            print("ERROR TAMBAH MAPEL:", repr(e))
            traceback.print_exc()
            return "Gagal menambahkan mata pelajaran.", 500

        finally:
            conn.close()

    return render_template('admin/form_tambah_mapel.html')


@app.route('/admin/mata-pelajaran/edit/<int:id_mapel>', methods=['GET', 'POST'])
def admin_edit_mapel(id_mapel):
    if session.get('role') != 'admin':
        return redirect(url_for('login_admin'))

    conn = get_db_connection()

    try:
        with conn.cursor() as cursor:
            if request.method == 'POST':
                nama_mapel = request.form.get('nama_mapel', '').strip()
                keterangan = request.form.get('keterangan', '').strip()

                if not nama_mapel:
                    return "Nama mata pelajaran wajib diisi.", 400

                cursor.execute("""
                    UPDATE mata_pelajaran
                    SET nama_mapel = %s, keterangan = %s
                    WHERE id_mapel = %s
                """, (nama_mapel, keterangan or None, id_mapel))

                conn.commit()
                return redirect(url_for('admin_mata_pelajaran'))

            cursor.execute("""
                SELECT id_mapel, nama_mapel, keterangan
                FROM mata_pelajaran
                WHERE id_mapel = %s
            """, (id_mapel,))

            mapel = cursor.fetchone()

            if not mapel:
                return "Mata pelajaran tidak ditemukan.", 404

        return render_template(
            'admin/form_edit_mapel.html',
            mapel=mapel
        )

    except Exception as e:
        conn.rollback()
        print("ERROR EDIT MAPEL:", repr(e))
        traceback.print_exc()
        return "Gagal mengedit mata pelajaran.", 500

    finally:
        conn.close()


@app.route('/admin/mata-pelajaran/hapus/<int:id_mapel>', methods=['POST'])
def admin_hapus_mapel(id_mapel):
    if session.get('role') != 'admin':
        return redirect(url_for('login_admin'))

    conn = get_db_connection()

    try:
        with conn.cursor() as cursor:
            cursor.execute("""
                DELETE FROM mata_pelajaran
                WHERE id_mapel = %s
            """, (id_mapel,))

        conn.commit()
        return redirect(url_for('admin_mata_pelajaran'))

    except Exception as e:
        conn.rollback()
        print("ERROR HAPUS MAPEL:", repr(e))
        traceback.print_exc()
        return "Gagal menghapus mata pelajaran. Pastikan mata pelajaran tidak sedang digunakan dalam jadwal.", 500

    finally:
        conn.close()





@app.route('/admin/jadwal-pelajaran')
def admin_jadwal_pelajaran():
    if session.get('role') != 'admin':
        return redirect(url_for('login_admin'))

    conn = get_db_connection()

    try:
        with conn.cursor() as cursor:
            cursor.execute("""
                SELECT
                    k.id_kelas,
                    k.nama_kelas,
                    k.tingkat,
                    COUNT(j.id_jadwal) AS total_jadwal
                FROM kelas k
                LEFT JOIN jadwal_pelajaran j
                    ON k.id_kelas = j.id_kelas
                GROUP BY
                    k.id_kelas,
                    k.nama_kelas,
                    k.tingkat
                ORDER BY
                    k.tingkat ASC,
                    k.nama_kelas ASC
            """)

            daftar_kelas = cursor.fetchall()

        return render_template(
            'admin/admin_jadwal_pelajaran.html',
            daftar_kelas=daftar_kelas
        )

    except Exception as e:
        print("ERROR DAFTAR KELAS JADWAL:", repr(e))
        traceback.print_exc()
        return "Terjadi kesalahan saat membuka Jadwal Pelajaran.", 500

    finally:
        conn.close()


@app.route('/admin/jadwal-pelajaran/kelas/<int:id_kelas>')
def admin_detail_jadwal_kelas(id_kelas):
    if session.get('role') != 'admin':
        return redirect(url_for('login_admin'))

    conn = get_db_connection()

    try:
        with conn.cursor() as cursor:
            cursor.execute("""
                SELECT id_kelas, nama_kelas
                FROM kelas
                WHERE id_kelas = %s
            """, (id_kelas,))

            data_kelas = cursor.fetchone()

            if not data_kelas:
                return "Kelas tidak ditemukan.", 404

            cursor.execute("""
                SELECT
                    j.id_jadwal,
                    j.hari,
                    j.jam_mulai,
                    j.jam_selesai,
                    j.tahun_ajaran,
                    m.nama_mapel,
                    g.nama_lengkap AS nama_guru
                FROM jadwal_pelajaran j
                INNER JOIN mata_pelajaran m
                    ON j.id_mapel = m.id_mapel
                INNER JOIN guru g
                    ON j.id_guru = g.id_guru
                WHERE j.id_kelas = %s
                ORDER BY
                    FIELD(j.hari, 'Senin', 'Selasa', 'Rabu',
                    'Kamis', 'Jumat', 'Sabtu', 'Minggu'),
                    j.jam_mulai ASC
            """, (id_kelas,))

            daftar_jadwal = cursor.fetchall()

        return render_template(
            'admin/admin_detail_jadwal_kelas.html',
            data_kelas=data_kelas,
            daftar_jadwal=daftar_jadwal
        )

    except Exception as e:
        print("ERROR DETAIL JADWAL KELAS:", repr(e))
        traceback.print_exc()
        return "Terjadi kesalahan saat membuka jadwal kelas.", 500

    finally:
        conn.close()


@app.route('/admin/jadwal-pelajaran/tambah', methods=['GET', 'POST'])
def admin_tambah_jadwal():
    if session.get('role') != 'admin':
        return redirect(url_for('login_admin'))

    conn = get_db_connection()

    try:
        with conn.cursor() as cursor:

            if request.method == 'POST':
                id_kelas = request.form.get('id_kelas')
                id_mapel = request.form.get('id_mapel')
                id_guru = request.form.get('id_guru')
                hari = request.form.get('hari')
                jam_mulai = request.form.get('jam_mulai')
                jam_selesai = request.form.get('jam_selesai')
                tahun_ajaran = request.form.get('tahun_ajaran', '').strip()

                if not all([
                    id_kelas, id_mapel, id_guru, hari,
                    jam_mulai, jam_selesai, tahun_ajaran
                ]):
                    return "Semua data wajib diisi.", 400

                if jam_selesai <= jam_mulai:
                    return "Jam selesai harus lebih besar dari jam mulai.", 400

                cursor.execute("""
                    INSERT INTO jadwal_pelajaran
                    (id_kelas, id_mapel, id_guru, hari,
                     jam_mulai, jam_selesai, tahun_ajaran)
                    VALUES (%s, %s, %s, %s, %s, %s, %s)
                """, (
                    id_kelas, id_mapel, id_guru, hari,
                    jam_mulai, jam_selesai, tahun_ajaran
                ))

                conn.commit()
                return redirect(url_for('admin_jadwal_pelajaran'))

            cursor.execute("""
                SELECT id_kelas, nama_kelas, tahun_ajaran
                FROM kelas
                ORDER BY tingkat, nama_kelas
            """)
            daftar_kelas = cursor.fetchall()

            cursor.execute("""
                SELECT id_mapel, nama_mapel
                FROM mata_pelajaran
                ORDER BY nama_mapel
            """)
            daftar_mapel = cursor.fetchall()

            cursor.execute("""
                SELECT id_guru, nama_lengkap
                FROM guru
                WHERE role = 'guru'
                ORDER BY nama_lengkap
            """)
            daftar_guru = cursor.fetchall()

        return render_template(
            'admin/form_tambah_jadwal.html',
            daftar_kelas=daftar_kelas,
            daftar_mapel=daftar_mapel,
            daftar_guru=daftar_guru
        )

    except Exception as e:
        conn.rollback()
        print("ERROR TAMBAH JADWAL:", repr(e))
        traceback.print_exc()
        return "Gagal menambahkan jadwal pelajaran.", 500

    finally:
        conn.close()


@app.route('/admin/jadwal-pelajaran/edit/<int:id_jadwal>', methods=['GET', 'POST'])
def admin_edit_jadwal(id_jadwal):
    if session.get('role') != 'admin':
        return redirect(url_for('login_admin'))

    conn = get_db_connection()

    try:
        with conn.cursor() as cursor:
            if request.method == 'POST':
                id_kelas = request.form.get('id_kelas')
                id_mapel = request.form.get('id_mapel')
                id_guru = request.form.get('id_guru')
                hari = request.form.get('hari')
                jam_mulai = request.form.get('jam_mulai')
                jam_selesai = request.form.get('jam_selesai')
                tahun_ajaran = request.form.get('tahun_ajaran', '').strip()

                if not all([id_kelas, id_mapel, id_guru, hari,
                            jam_mulai, jam_selesai, tahun_ajaran]):
                    return "Semua data wajib diisi.", 400

                if jam_selesai <= jam_mulai:
                    return "Jam selesai harus lebih besar dari jam mulai.", 400

                cursor.execute("""
                    UPDATE jadwal_pelajaran
                    SET id_kelas=%s,
                        id_mapel=%s,
                        id_guru=%s,
                        hari=%s,
                        jam_mulai=%s,
                        jam_selesai=%s,
                        tahun_ajaran=%s
                    WHERE id_jadwal=%s
                """, (
                    id_kelas, id_mapel, id_guru, hari,
                    jam_mulai, jam_selesai, tahun_ajaran,
                    id_jadwal
                ))

                conn.commit()
                return redirect(url_for('admin_jadwal_pelajaran'))

            cursor.execute("""
                SELECT * FROM jadwal_pelajaran
                WHERE id_jadwal=%s
            """, (id_jadwal,))
            jadwal = cursor.fetchone()

            if not jadwal:
                return "Jadwal tidak ditemukan.", 404

            cursor.execute("""
                SELECT id_kelas, nama_kelas
                FROM kelas ORDER BY nama_kelas
            """)
            daftar_kelas = cursor.fetchall()

            cursor.execute("""
                SELECT id_mapel, nama_mapel
                FROM mata_pelajaran ORDER BY nama_mapel
            """)
            daftar_mapel = cursor.fetchall()

            cursor.execute("""
                SELECT id_guru, nama_lengkap
                FROM guru
                WHERE role='guru'
                ORDER BY nama_lengkap
            """)
            daftar_guru = cursor.fetchall()

        return render_template(
            'admin/form_edit_jadwal.html',
            jadwal=jadwal,
            daftar_kelas=daftar_kelas,
            daftar_mapel=daftar_mapel,
            daftar_guru=daftar_guru
        )

    except Exception as e:
        conn.rollback()
        print("ERROR EDIT JADWAL:", repr(e))
        traceback.print_exc()
        return "Gagal mengedit jadwal pelajaran.", 500

    finally:
        conn.close()

        

@app.route('/admin/jadwal-pelajaran/hapus/<int:id_jadwal>', methods=['POST'])
def admin_hapus_jadwal(id_jadwal):
    if session.get('role') != 'admin':
        return redirect(url_for('login_admin'))

    conn = get_db_connection()
    try:
        with conn.cursor() as cursor:
            cursor.execute(
                "DELETE FROM jadwal_pelajaran WHERE id_jadwal = %s",
                (id_jadwal,)
            )
        conn.commit()
        return redirect(url_for('admin_jadwal_pelajaran'))

    except Exception as e:
        conn.rollback()
        print("ERROR HAPUS JADWAL:", repr(e))
        traceback.print_exc()
        return "Terjadi kesalahan saat menghapus jadwal.", 500

    finally:
        conn.close()

@app.route('/admin/tambah-guru', methods=['GET', 'POST'])
def admin_tambah_guru():
    if 'admin_id' not in session or session.get('role') != 'admin':
        return redirect(url_for('login_admin'))

    if request.method == 'GET':
        return render_template('admin/form_tambah_guru.html')

    nip = request.form.get('nip', '').strip()
    nama = request.form.get('nama_lengkap', '').strip()
    email = request.form.get('email', '').strip()
    password = request.form.get('password', '')
    role = request.form.get('role', 'guru')
    file_foto = request.files.get('foto_profil')
    if not nama or not email or not password:
        return render_template(
            'admin/form_tambah_guru.html',
            pesan='Nama, email, dan password wajib diisi.'
        ), 400
    if role not in ('guru', 'admin'):
        role = 'guru'

    conn = None
    foto_baru = None
    try:
        foto_path = None
        if file_foto and file_foto.filename:
            foto_path, foto_baru = simpan_foto_profil(
                file_foto, f'guru_{nip or email}'
            )

        conn = get_db_connection()
        with conn.cursor() as cursor:
            cursor.execute("""
                INSERT INTO guru
                    (nip, nama_lengkap, email, password_hash, role, foto_profil)
                VALUES (%s, %s, %s, %s, %s, %s)
            """, (
                nip or None,
                nama,
                email,
                generate_password_hash(password),
                role,
                foto_path
            ))
        conn.commit()
        return redirect(url_for('admin_data_guru'))
    except ValueError as error:
        if conn:
            conn.rollback()
        return render_template(
            'admin/form_tambah_guru.html',
            pesan=str(error)
        ), 400
    except pymysql.err.IntegrityError:
        if conn:
            conn.rollback()
        if foto_baru and os.path.isfile(foto_baru):
            os.remove(foto_baru)
        return render_template(
            'admin/form_tambah_guru.html',
            pesan='NIP atau email sudah terdaftar.'
        ), 400
    except Exception:
        if conn:
            conn.rollback()
        if foto_baru and os.path.isfile(foto_baru):
            os.remove(foto_baru)
        print('GAGAL MENAMBAHKAN DATA GURU.')
        traceback.print_exc()
        return 'Terjadi kesalahan saat menyimpan data guru.', 500
    finally:
        if conn:
            conn.close()



@app.route('/admin/konfirmasi-kehadiran-guru')
def admin_konfirmasi_kehadiran_guru():

    if session.get('role') != 'admin':
        return redirect(url_for('login_admin'))

    conn = None

    try:
        conn = get_db_connection()

        with conn.cursor() as cursor:
            cursor.execute("""
                SELECT
                    k.id_konfirmasi,
                    k.id_guru,
                    g.nama_lengkap,
                    g.nip,
                    k.tanggal,
                    k.status_kehadiran,
                    k.keterangan,
                    k.created_at
                FROM konfirmasi_kehadiran_guru k
                INNER JOIN guru g
                    ON k.id_guru = g.id_guru
                WHERE k.status_kehadiran = 'Tidak Hadir'
                  AND NOT EXISTS (
                      SELECT 1
                      FROM arsip_konfirmasi_guru ak
                      WHERE ak.id_konfirmasi_asal = k.id_konfirmasi
                  )
                ORDER BY k.tanggal DESC, k.created_at DESC
            """)

            daftar_konfirmasi = cursor.fetchall()

            kelompok_tanggal = {}
            for data in daftar_konfirmasi:
                cursor.execute("""
                    SELECT
                        COUNT(*) AS total_jadwal,
                        SUM(
                            CASE WHEN pg.id_jadwal IS NULL
                                THEN 1 ELSE 0
                            END
                        ) AS jadwal_belum_diputuskan
                    FROM jadwal_pelajaran jp
                    LEFT JOIN pengganti_jadwal_guru pg
                        ON pg.id_konfirmasi = %s
                       AND pg.id_jadwal = jp.id_jadwal
                    WHERE jp.id_guru = %s
                      AND jp.hari = CASE DAYOFWEEK(%s)
                          WHEN 2 THEN 'Senin'
                          WHEN 3 THEN 'Selasa'
                          WHEN 4 THEN 'Rabu'
                          WHEN 5 THEN 'Kamis'
                          WHEN 6 THEN 'Jumat'
                          WHEN 7 THEN 'Sabtu'
                          WHEN 1 THEN 'Minggu'
                      END
                      AND (jp.tanggal_mulai IS NULL
                           OR jp.tanggal_mulai <= %s)
                      AND (jp.tanggal_selesai IS NULL
                           OR jp.tanggal_selesai >= %s)
                """, (
                    data['id_konfirmasi'],
                    data['id_guru'],
                    data['tanggal'],
                    data['tanggal'],
                    data['tanggal']
                ))

                hasil = cursor.fetchone()
                data['total_jadwal'] = hasil['total_jadwal'] or 0
                data['jadwal_belum_diputuskan'] = (
                    hasil['jadwal_belum_diputuskan'] or 0
                )
                data['siap_diarsipkan'] = (
                    data['jadwal_belum_diputuskan'] == 0
                )

                if data['tanggal'] not in kelompok_tanggal:
                    kelompok_tanggal[data['tanggal']] = {
                        'tanggal': data['tanggal'],
                        'daftar_konfirmasi': []
                    }
                kelompok_tanggal[data['tanggal']][
                    'daftar_konfirmasi'
                ].append(data)

        return render_template(
            'admin/admin_konfirmasi_kehadiran_guru.html',
            kelompok_tanggal=list(kelompok_tanggal.values())
        )

    except Exception:
        print("ERROR KONFIRMASI KEHADIRAN GURU")
        traceback.print_exc()
        return "Terjadi kesalahan saat membuka konfirmasi kehadiran guru.", 500

    finally:
        if conn:
            conn.close()



@app.route('/guru/konfirmasi-kehadiran', methods=['GET', 'POST'])
def guru_konfirmasi_kehadiran():

    if session.get('role') != 'guru':
        return redirect(url_for('login_guru'))

    conn = None

    try:
        conn = get_db_connection()
        guru_id = session.get('guru_id')
        tanggal_hari_ini = datetime.now().date()

        with conn.cursor() as cursor:

            # Mengambil konfirmasi guru hari ini
            cursor.execute("""
                SELECT *
                FROM konfirmasi_kehadiran_guru
                WHERE id_guru = %s
                  AND tanggal = %s
            """, (guru_id, tanggal_hari_ini))

            konfirmasi = cursor.fetchone()

            if request.method == 'POST':

                if konfirmasi:
                    return "Kamu sudah mengirim konfirmasi kehadiran hari ini."

                status = request.form.get('status_kehadiran')
                keterangan = request.form.get('keterangan', '').strip()

                if status not in ['Hadir', 'Tidak Hadir']:
                    return "Status kehadiran tidak valid."

                if status == 'Tidak Hadir' and not keterangan:
                    return "Alasan tidak hadir wajib diisi."

                cursor.execute("""
                    INSERT INTO konfirmasi_kehadiran_guru
                    (id_guru, tanggal, status_kehadiran, keterangan)
                    VALUES (%s, %s, %s, %s)
                """, (
                    guru_id,
                    tanggal_hari_ini,
                    status,
                    keterangan if status == 'Tidak Hadir' else None
                ))

                conn.commit()

                return redirect(url_for('guru_konfirmasi_kehadiran'))

            # Mengambil jadwal mengajar guru hari ini
            nama_hari = [
                'Senin', 'Selasa', 'Rabu', 'Kamis',
                'Jumat', 'Sabtu', 'Minggu'
            ][tanggal_hari_ini.weekday()]

            cursor.execute("""
                SELECT
                    jp.id_jadwal,
                    jp.hari,
                    jp.jam_mulai,
                    jp.jam_selesai,
                    k.nama_kelas,
                    mp.nama_mapel
                FROM jadwal_pelajaran jp
                INNER JOIN kelas k
                    ON jp.id_kelas = k.id_kelas
                INNER JOIN mata_pelajaran mp
                    ON jp.id_mapel = mp.id_mapel
                WHERE jp.id_guru = %s
                  AND jp.hari = %s
                  AND (
                      jp.tanggal_mulai IS NULL
                      OR jp.tanggal_mulai <= %s
                  )
                  AND (
                      jp.tanggal_selesai IS NULL
                      OR jp.tanggal_selesai >= %s
                  )
                ORDER BY jp.jam_mulai ASC
            """, (
                guru_id,
                nama_hari,
                tanggal_hari_ini,
                tanggal_hari_ini
            ))

            jadwal_guru = cursor.fetchall()

        return render_template(
            'guru/konfirmasi_kehadiran_guru.html',
            nama_guru=session.get('nama_guru'),
            tanggal=tanggal_hari_ini,
            jadwal_guru=jadwal_guru,
            konfirmasi=konfirmasi
        )

    except Exception:
        print("ERROR KONFIRMASI KEHADIRAN GURU")
        traceback.print_exc()
        if conn:
            conn.rollback()
        return "Terjadi kesalahan saat memproses konfirmasi kehadiran.", 500

    finally:
        if conn:
            conn.close()



@app.route('/admin/konfirmasi-kehadiran-guru/<int:id_konfirmasi>',
           methods=['GET', 'POST'])
def admin_atur_guru_pengganti(id_konfirmasi):

    if session.get('role') != 'admin':
        return redirect(url_for('login_admin'))

    conn = None

    nama_hari = [
        'Senin', 'Selasa', 'Rabu', 'Kamis',
        'Jumat', 'Sabtu', 'Minggu'
    ]

    try:
        conn = get_db_connection()

        with conn.cursor() as cursor:

            # Pastikan konfirmasi benar-benar ada dan guru tidak hadir
            cursor.execute("""
                SELECT
                    k.id_konfirmasi,
                    k.id_guru,
                    k.tanggal,
                    k.keterangan,
                    g.nama_lengkap,
                    g.nip
                FROM konfirmasi_kehadiran_guru k
                INNER JOIN guru g ON k.id_guru = g.id_guru
                WHERE k.id_konfirmasi = %s
                  AND k.status_kehadiran = 'Tidak Hadir'
                FOR UPDATE
            """, (id_konfirmasi,))

            konfirmasi = cursor.fetchone()

            if not konfirmasi:
                return "Data konfirmasi tidak ditemukan.", 404

            cursor.execute("""
                SELECT id_arsip
                FROM arsip_konfirmasi_guru
                WHERE id_konfirmasi_asal = %s
                LIMIT 1
            """, (id_konfirmasi,))
            if cursor.fetchone():
                return 'Konfirmasi sudah diarsipkan dan tidak dapat diubah.', 409

            tanggal = konfirmasi['tanggal']
            hari = nama_hari[tanggal.weekday()]

            if request.method == 'POST':

                id_jadwal = request.form.get('id_jadwal')
                status_pengganti = request.form.get('status_pengganti')
                id_guru_pengganti = request.form.get('id_guru_pengganti')

                if status_pengganti not in ['Diganti', 'Jam Kosong']:
                    return "Pilihan pengganti tidak valid.", 400

                # Pastikan jadwal memang milik guru yang tidak hadir
                cursor.execute("""
                    SELECT id_jadwal, id_guru, hari,
                           jam_mulai, jam_selesai
                    FROM jadwal_pelajaran
                    WHERE id_jadwal = %s
                      AND id_guru = %s
                      AND hari = %s
                      AND (tanggal_mulai IS NULL OR tanggal_mulai <= %s)
                      AND (tanggal_selesai IS NULL OR tanggal_selesai >= %s)
                """, (
                    id_jadwal,
                    konfirmasi['id_guru'],
                    hari,
                    tanggal,
                    tanggal
                ))

                jadwal = cursor.fetchone()

                if not jadwal:
                    return "Jadwal tidak sesuai dengan konfirmasi guru.", 400

                if status_pengganti == 'Diganti':

                    if not id_guru_pengganti:
                        return "Silakan pilih guru pengganti.", 400

                    if int(id_guru_pengganti) == konfirmasi['id_guru']:
                        return "Guru yang tidak hadir tidak dapat menjadi pengganti.", 400

                    # Pastikan guru pengganti tidak memiliki jadwal bentrok
                    cursor.execute("""
                        SELECT COUNT(*) AS total
                        FROM jadwal_pelajaran
                        WHERE id_guru = %s
                          AND hari = %s
                          AND id_jadwal != %s
                          AND jam_mulai < %s
                          AND jam_selesai > %s
                          AND (tanggal_mulai IS NULL OR tanggal_mulai <= %s)
                          AND (tanggal_selesai IS NULL OR tanggal_selesai >= %s)
                    """, (
                        id_guru_pengganti,
                        hari,
                        id_jadwal,
                        jadwal['jam_selesai'],
                        jadwal['jam_mulai'],
                        tanggal,
                        tanggal
                    ))

                    bentrok = cursor.fetchone()['total']

                    if bentrok:
                        return "Guru tersebut memiliki jadwal lain pada jam yang sama.", 400

                    keterangan = None

                else:
                    id_guru_pengganti = None
                    keterangan = "Jam kosong"

                # Simpan keputusan admin
                cursor.execute("""
                    INSERT INTO pengganti_jadwal_guru
                    (
                        id_konfirmasi,
                        id_jadwal,
                        status_pengganti,
                        id_guru_pengganti,
                        keterangan
                    )
                    VALUES (%s, %s, %s, %s, %s)
                    ON DUPLICATE KEY UPDATE
                        status_pengganti = VALUES(status_pengganti),
                        id_guru_pengganti = VALUES(id_guru_pengganti),
                        keterangan = VALUES(keterangan)
                """, (
                    id_konfirmasi,
                    id_jadwal,
                    status_pengganti,
                    id_guru_pengganti,
                    keterangan
                ))

                conn.commit()

                return redirect(url_for(
                    'admin_atur_guru_pengganti',
                    id_konfirmasi=id_konfirmasi
                ))

            # Ambil semua jadwal guru yang tidak hadir pada tanggal tersebut
            cursor.execute("""
                SELECT
                    jp.id_jadwal,
                    jp.jam_mulai,
                    jp.jam_selesai,
                    k.nama_kelas,
                    mp.nama_mapel,
                    pg.status_pengganti,
                    pg.id_guru_pengganti,
                    gp.nama_lengkap AS nama_pengganti
                FROM jadwal_pelajaran jp
                INNER JOIN kelas k ON jp.id_kelas = k.id_kelas
                INNER JOIN mata_pelajaran mp ON jp.id_mapel = mp.id_mapel
                LEFT JOIN pengganti_jadwal_guru pg
                    ON pg.id_jadwal = jp.id_jadwal
                   AND pg.id_konfirmasi = %s
                LEFT JOIN guru gp
                    ON gp.id_guru = pg.id_guru_pengganti
                WHERE jp.id_guru = %s
                  AND jp.hari = %s
                  AND (jp.tanggal_mulai IS NULL OR jp.tanggal_mulai <= %s)
                  AND (jp.tanggal_selesai IS NULL OR jp.tanggal_selesai >= %s)
                ORDER BY jp.jam_mulai
            """, (
                id_konfirmasi,
                konfirmasi['id_guru'],
                hari,
                tanggal,
                tanggal
            ))

            daftar_jadwal = cursor.fetchall()

            # Ambil daftar guru untuk pilihan pengganti
            cursor.execute("""
                SELECT id_guru, nama_lengkap, nip
                FROM guru
                WHERE id_guru != %s
                ORDER BY nama_lengkap
            """, (konfirmasi['id_guru'],))

            daftar_guru = cursor.fetchall()

        return render_template(
            'admin/atur_guru_pengganti.html',
            konfirmasi=konfirmasi,
            daftar_jadwal=daftar_jadwal,
            daftar_guru=daftar_guru
        )

    except Exception:
        print("ERROR MENGATUR GURU PENGGANTI")
        traceback.print_exc()

        if conn:
            conn.rollback()

        return "Terjadi kesalahan saat mengatur guru pengganti.", 500

    finally:
        if conn:
            conn.close()


@app.route(
    '/admin/konfirmasi-kehadiran-guru/<int:id_konfirmasi>/arsipkan',
    methods=['POST']
)
def admin_arsipkan_konfirmasi_guru(id_konfirmasi):
    if session.get('role') != 'admin':
        return redirect(url_for('login_admin'))

    conn = None
    hari_indonesia = [
        'Senin', 'Selasa', 'Rabu', 'Kamis',
        'Jumat', 'Sabtu', 'Minggu'
    ]

    try:
        conn = get_db_connection()
        with conn.cursor() as cursor:
            cursor.execute("""
                SELECT
                    k.id_konfirmasi,
                    k.id_guru,
                    k.tanggal,
                    k.keterangan,
                    k.created_at,
                    g.nama_lengkap,
                    g.nip
                FROM konfirmasi_kehadiran_guru k
                INNER JOIN guru g ON g.id_guru = k.id_guru
                WHERE k.id_konfirmasi = %s
                  AND k.status_kehadiran = 'Tidak Hadir'
                FOR UPDATE
            """, (id_konfirmasi,))
            konfirmasi = cursor.fetchone()
            if not konfirmasi:
                return 'Data konfirmasi tidak ditemukan.', 404

            cursor.execute("""
                SELECT id_arsip
                FROM arsip_konfirmasi_guru
                WHERE id_konfirmasi_asal = %s
                LIMIT 1
            """, (id_konfirmasi,))
            if cursor.fetchone():
                flash('Konfirmasi ini sudah diarsipkan.', 'error')
                return redirect(url_for('admin_konfirmasi_kehadiran_guru'))

            hari = hari_indonesia[konfirmasi['tanggal'].weekday()]
            cursor.execute("""
                SELECT
                    jp.id_jadwal,
                    jp.id_kelas,
                    jp.jam_mulai,
                    jp.jam_selesai,
                    k.nama_kelas,
                    mp.nama_mapel,
                    pg.status_pengganti,
                    gp.nama_lengkap AS nama_pengganti
                FROM jadwal_pelajaran jp
                INNER JOIN kelas k ON k.id_kelas = jp.id_kelas
                INNER JOIN mata_pelajaran mp ON mp.id_mapel = jp.id_mapel
                LEFT JOIN pengganti_jadwal_guru pg
                    ON pg.id_konfirmasi = %s
                   AND pg.id_jadwal = jp.id_jadwal
                LEFT JOIN guru gp
                    ON gp.id_guru = pg.id_guru_pengganti
                WHERE jp.id_guru = %s
                  AND jp.hari = %s
                  AND (jp.tanggal_mulai IS NULL
                       OR jp.tanggal_mulai <= %s)
                  AND (jp.tanggal_selesai IS NULL
                       OR jp.tanggal_selesai >= %s)
                ORDER BY jp.jam_mulai
            """, (
                id_konfirmasi,
                konfirmasi['id_guru'],
                hari,
                konfirmasi['tanggal'],
                konfirmasi['tanggal']
            ))
            jadwal_terdampak = cursor.fetchall()

            belum_diputuskan = [
                jadwal for jadwal in jadwal_terdampak
                if not jadwal['status_pengganti']
            ]
            if belum_diputuskan:
                flash(
                    'Arsip belum dapat dibuat. Tentukan pengganti atau '
                    'jam kosong untuk semua jadwal terlebih dahulu.',
                    'error'
                )
                return redirect(url_for('admin_konfirmasi_kehadiran_guru'))

            daftar_jadwal_arsip = []
            jumlah_catatan_siswa = 0
            for jadwal in jadwal_terdampak:
                cursor.execute("""
                    SELECT
                        s.Nama_Lengkap AS nama_siswa,
                        ap.status AS status_absensi,
                        ap.waktu_absen
                    FROM siswa s
                    LEFT JOIN absensi_pelajaran ap
                        ON ap.nisn = s.NISN
                       AND ap.id_jadwal = %s
                       AND ap.tanggal = %s
                    WHERE s.kelas_id = %s
                    ORDER BY s.Nama_Lengkap
                """, (
                    jadwal['id_jadwal'],
                    konfirmasi['tanggal'],
                    jadwal['id_kelas']
                ))
                daftar_siswa = []
                for siswa in cursor.fetchall():
                    daftar_siswa.append({
                        'nama': siswa['nama_siswa'],
                        'status': (
                            siswa['status_absensi'] or 'Belum Absen'
                        ),
                        'waktu_absen': (
                            str(siswa['waktu_absen'])
                            if siswa['waktu_absen'] else None
                        )
                    })

                jumlah_catatan_siswa += len(daftar_siswa)
                daftar_jadwal_arsip.append({
                    'nama_mapel': jadwal['nama_mapel'],
                    'nama_kelas': jadwal['nama_kelas'],
                    'jam_mulai': str(jadwal['jam_mulai']),
                    'jam_selesai': str(jadwal['jam_selesai']),
                    'status_pengganti': jadwal['status_pengganti'],
                    'nama_pengganti': jadwal['nama_pengganti'],
                    'daftar_siswa': daftar_siswa
                })

            snapshot = {
                'guru': {
                    'nama_lengkap': konfirmasi['nama_lengkap'],
                    'nip': konfirmasi['nip'],
                    'tanggal': konfirmasi['tanggal'].isoformat(),
                    'keterangan': konfirmasi['keterangan'],
                    'waktu_konfirmasi': (
                        str(konfirmasi['created_at'])
                        if konfirmasi['created_at'] else None
                    )
                },
                'daftar_jadwal': daftar_jadwal_arsip
            }
            cursor.execute("""
                INSERT INTO arsip_konfirmasi_guru
                (
                    id_konfirmasi_asal,
                    id_guru,
                    tanggal,
                    nama_guru,
                    nip,
                    keterangan,
                    jumlah_jadwal,
                    jumlah_catatan_siswa,
                    snapshot_data
                )
                VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s)
            """, (
                konfirmasi['id_konfirmasi'],
                konfirmasi['id_guru'],
                konfirmasi['tanggal'],
                konfirmasi['nama_lengkap'],
                konfirmasi['nip'],
                konfirmasi['keterangan'],
                len(daftar_jadwal_arsip),
                jumlah_catatan_siswa,
                json.dumps(snapshot, ensure_ascii=False, default=str)
            ))

        conn.commit()
        flash('Konfirmasi dan data absensi siswa berhasil diarsipkan.', 'success')
        return redirect(url_for('admin_konfirmasi_kehadiran_guru'))
    except Exception:
        if conn:
            conn.rollback()
        print('ERROR MENGARSIPKAN KONFIRMASI GURU.')
        traceback.print_exc()
        return 'Terjadi kesalahan saat mengarsipkan konfirmasi guru.', 500
    finally:
        if conn:
            conn.close()


@app.route('/admin/arsip-konfirmasi-guru')
def admin_arsip_konfirmasi_guru():
    if session.get('role') != 'admin':
        return redirect(url_for('login_admin'))

    conn = None
    try:
        conn = get_db_connection()
        with conn.cursor() as cursor:
            cursor.execute("""
                SELECT
                    id_arsip,
                    tanggal,
                    nama_guru,
                    nip,
                    jumlah_jadwal,
                    jumlah_catatan_siswa,
                    diarsipkan_pada,
                    snapshot_data
                FROM arsip_konfirmasi_guru
                ORDER BY tanggal DESC, diarsipkan_pada DESC
            """)
            daftar_arsip = cursor.fetchall()

        kelompok_tanggal = {}
        for arsip in daftar_arsip:
            arsip['snapshot'] = json.loads(arsip.pop('snapshot_data'))
            if arsip['tanggal'] not in kelompok_tanggal:
                kelompok_tanggal[arsip['tanggal']] = {
                    'tanggal': arsip['tanggal'],
                    'daftar_arsip': []
                }
            kelompok_tanggal[arsip['tanggal']]['daftar_arsip'].append(arsip)

        return render_template(
            'admin/admin_arsip_konfirmasi_guru.html',
            kelompok_tanggal=list(kelompok_tanggal.values())
        )
    except Exception:
        print('ERROR MEMBUKA ARSIP KONFIRMASI GURU.')
        traceback.print_exc()
        return 'Terjadi kesalahan saat membuka arsip absensi.', 500
    finally:
        if conn:
            conn.close()


@app.route('/admin/arsip-konfirmasi-guru/<int:id_arsip>/cetak')
def admin_cetak_arsip_konfirmasi_guru(id_arsip):
    if session.get('role') != 'admin':
        return redirect(url_for('login_admin'))

    conn = None
    try:
        conn = get_db_connection()
        with conn.cursor() as cursor:
            cursor.execute("""
                SELECT
                    id_arsip,
                    tanggal,
                    nama_guru,
                    diarsipkan_pada,
                    snapshot_data
                FROM arsip_konfirmasi_guru
                WHERE id_arsip = %s
                LIMIT 1
            """, (id_arsip,))
            arsip = cursor.fetchone()
            if not arsip:
                return 'Arsip tidak ditemukan.', 404
            snapshot = json.loads(arsip['snapshot_data'])

        pdf = buat_pdf_arsip_konfirmasi(snapshot, arsip)
        nama_file = (
            f"arsip_konfirmasi_guru_{id_arsip}_"
            f"{arsip['tanggal'].isoformat()}.pdf"
        )
        return send_file(
            pdf,
            mimetype='application/pdf',
            as_attachment=True,
            download_name=nama_file
        )
    except Exception:
        print('ERROR MEMBUAT PDF ARSIP KONFIRMASI GURU.')
        traceback.print_exc()
        return 'Terjadi kesalahan saat membuat PDF arsip.', 500
    finally:
        if conn:
            conn.close()



@app.route('/admin/pengaturan-gps', methods=['GET', 'POST'])
def pengaturan_gps_admin():

    # Pastikan hanya admin yang bisa mengakses
    if session.get('role') != 'admin':
        return redirect(url_for('login_admin'))

    conn = None

    try:
        conn = get_db_connection()

        if request.method == 'POST':

            latitude = request.form.get('latitude_sekolah', '').strip()
            longitude = request.form.get('longitude_sekolah', '').strip()
            radius_sekolah = request.form.get(
                'radius_absensi', ''
            ).strip()
            radius_guru = request.form.get(
                'radius_absensi_guru', ''
            ).strip()
            status_gps = request.form.get('status_gps', '0')

            # Validasi input
            try:
                latitude = float(latitude)
                longitude = float(longitude)
                radius_sekolah = int(radius_sekolah)
                radius_guru = int(radius_guru)

                if not (-90 <= latitude <= 90):
                    raise ValueError("Latitude tidak valid")

                if not (-180 <= longitude <= 180):
                    raise ValueError("Longitude tidak valid")

                if radius_sekolah <= 0 or radius_guru <= 0:
                    raise ValueError("Radius harus lebih dari 0")

                if status_gps not in ['0', '1']:
                    raise ValueError("Status GPS tidak valid")

            except (ValueError, TypeError):
                flash('Koordinat, radius, atau status GPS tidak valid.', 'danger')
                return redirect(url_for('pengaturan_gps_admin'))

            with conn.cursor() as cursor:

                # Ambil pengaturan GPS terakhir
                cursor.execute("""
                    SELECT id
                    FROM pengaturan_gps
                    ORDER BY id DESC
                    LIMIT 1
                """)

                data_lama = cursor.fetchone()

                if data_lama:
                    # Perbarui pengaturan GPS
                    cursor.execute("""
                        UPDATE pengaturan_gps
                        SET latitude_sekolah = %s,
                            longitude_sekolah = %s,
                            radius_absensi = %s,
                            radius_absensi_guru = %s,
                            status_gps = %s
                        WHERE id = %s
                    """, (
                        latitude,
                        longitude,
                        radius_sekolah,
                        radius_guru,
                        int(status_gps),
                        data_lama['id']
                    ))

                else:
                    # Simpan pengaturan GPS pertama kali
                    cursor.execute("""
                        INSERT INTO pengaturan_gps
                        (
                            latitude_sekolah,
                            longitude_sekolah,
                            radius_absensi,
                            radius_absensi_guru,
                            status_gps
                        )
                        VALUES (%s, %s, %s, %s, %s)
                    """, (
                        latitude,
                        longitude,
                        radius_sekolah,
                        radius_guru,
                        int(status_gps)
                    ))

            conn.commit()

            # Notifikasi berhasil
            flash('Pengaturan GPS berhasil disimpan!', 'success')

            return redirect(url_for('pengaturan_gps_admin'))

        # Ambil pengaturan GPS untuk ditampilkan
        with conn.cursor() as cursor:
            cursor.execute("""
                SELECT *
                FROM pengaturan_gps
                ORDER BY id DESC
                LIMIT 1
            """)

            pengaturan_gps = cursor.fetchone()

        return render_template(
            'admin/pengaturan_gps_admin.html',
            pengaturan_gps=pengaturan_gps
        )

    except Exception:
        if conn:
            conn.rollback()

        print('ERROR PENGATURAN GPS')
        traceback.print_exc()

        flash('Terjadi kesalahan saat menyimpan pengaturan GPS.', 'danger')
        return redirect(url_for('pengaturan_gps_admin'))

    finally:
        if conn:
            conn.close()


# ------------------------------------------
# LOGOUT ADMIN
# ------------------------------------------

@app.route('/admin/logout')
def logout_admin():

    session.clear()

    return redirect(url_for('login_admin'))


@app.route('/service-worker.js')
def service_worker_cleanup():
    response = send_from_directory(
        os.path.join(app.root_path, 'static'),
        'service-worker.js',
        mimetype='application/javascript'
    )
    response.headers['Service-Worker-Allowed'] = '/'
    response.headers['Cache-Control'] = 'no-cache'
    return response
# ==========================================
# 10. MENJALANKAN APLIKASI
# ==========================================

if __name__ == '__main__':
    app.run(debug=True)
