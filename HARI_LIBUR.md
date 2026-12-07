# Pengaturan Hari Libur PRESMA

## Pemasangan

Jalankan migration berikut satu kali pada database PRESMA:

```sql
SOURCE migrations/20261206_add_hari_libur.sql;
```

Migration menggunakan `CREATE TABLE IF NOT EXISTS`, sehingga tidak membuat
tabel duplikat. Admin kemudian dapat membuka menu **Hari Libur** dan
menambahkan tanggal nasional, libur sekolah, semester, atau jenis lainnya.
Rentang tanggal bersifat inklusif.

## Dampak pada sistem

Hari libur yang mencakup tanggal hari ini ditampilkan di dashboard Admin,
Guru/Wali Kelas, dan Siswa. Backend menolak absensi siswa dan pembuatan sesi
pelajaran guru pada tanggal tersebut. Rekap pelajaran melewati tanggal libur agar tidak dihitung sebagai Alfa.

Tanggal merah nasional perlu dimasukkan oleh Admin; sistem tidak mengambil
kalender hari libur dari layanan eksternal.
