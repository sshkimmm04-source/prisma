ALTER TABLE lokasi_guru
    ADD COLUMN latitude_kunci DECIMAL(10,7) NULL,
    ADD COLUMN longitude_kunci DECIMAL(10,7) NULL,
    ADD COLUMN akurasi_kunci DECIMAL(10,2) NULL;

UPDATE lokasi_guru
SET latitude_kunci = latitude,
    longitude_kunci = longitude,
    akurasi_kunci = akurasi;

ALTER TABLE lokasi_guru
    MODIFY COLUMN latitude_kunci DECIMAL(10,7) NOT NULL,
    MODIFY COLUMN longitude_kunci DECIMAL(10,7) NOT NULL;
