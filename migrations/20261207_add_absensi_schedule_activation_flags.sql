ALTER TABLE pengaturan_absensi
    ADD COLUMN aktif_masuk TINYINT(1) NOT NULL DEFAULT 0,
    ADD COLUMN aktif_pulang TINYINT(1) NOT NULL DEFAULT 1;
