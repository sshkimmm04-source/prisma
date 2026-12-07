ALTER TABLE absensi_pelajaran
    ADD COLUMN id_mapel INT NULL AFTER id_jadwal;

UPDATE absensi_pelajaran ap
INNER JOIN jadwal_pelajaran jp
    ON jp.id_jadwal = ap.id_jadwal
SET ap.id_mapel = jp.id_mapel
WHERE ap.id_mapel IS NULL;

ALTER TABLE absensi_pelajaran
    MODIFY COLUMN id_mapel INT NOT NULL,
    ADD UNIQUE KEY uq_absensi_siswa_mapel_harian
        (nisn, id_mapel, tanggal);
