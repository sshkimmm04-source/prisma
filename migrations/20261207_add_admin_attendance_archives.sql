CREATE TABLE IF NOT EXISTS arsip_konfirmasi_guru (
    id_arsip BIGINT UNSIGNED NOT NULL AUTO_INCREMENT,
    id_konfirmasi_asal INT NOT NULL,
    id_guru INT NOT NULL,
    tanggal DATE NOT NULL,
    nama_guru VARCHAR(255) NOT NULL,
    nip VARCHAR(50) NULL,
    keterangan TEXT NULL,
    jumlah_jadwal INT NOT NULL DEFAULT 0,
    jumlah_catatan_siswa INT NOT NULL DEFAULT 0,
    snapshot_data LONGTEXT NOT NULL,
    diarsipkan_pada DATETIME NOT NULL DEFAULT CURRENT_TIMESTAMP,
    PRIMARY KEY (id_arsip),
    UNIQUE KEY uq_arsip_konfirmasi_asal (id_konfirmasi_asal),
    KEY idx_arsip_konfirmasi_tanggal (tanggal),
    KEY idx_arsip_konfirmasi_diarsipkan (diarsipkan_pada)
) ENGINE=InnoDB
  DEFAULT CHARSET=utf8mb4
  COLLATE=utf8mb4_unicode_ci;
