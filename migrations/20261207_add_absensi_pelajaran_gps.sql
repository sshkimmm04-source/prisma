ALTER TABLE absensi_pelajaran
    ADD COLUMN latitude DECIMAL(10,7) NULL,
    ADD COLUMN longitude DECIMAL(10,7) NULL,
    ADD COLUMN akurasi_gps DECIMAL(8,2) NULL;
