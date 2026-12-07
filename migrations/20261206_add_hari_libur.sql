CREATE TABLE IF NOT EXISTS hari_libur (
    id_libur INT UNSIGNED NOT NULL AUTO_INCREMENT,
    nama_libur VARCHAR(150) NOT NULL,
    jenis_libur VARCHAR(30) NOT NULL,
    tanggal_mulai DATE NOT NULL,
    tanggal_selesai DATE NOT NULL,
    keterangan TEXT DEFAULT NULL,
    created_at TIMESTAMP NOT NULL DEFAULT CURRENT_TIMESTAMP,
    PRIMARY KEY (id_libur),
    KEY idx_hari_libur_rentang (tanggal_mulai, tanggal_selesai)
) ENGINE=InnoDB
  DEFAULT CHARSET=utf8mb4
  COLLATE=utf8mb4_unicode_ci;
