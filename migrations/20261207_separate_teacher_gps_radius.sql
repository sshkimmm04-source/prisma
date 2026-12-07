ALTER TABLE pengaturan_gps
    ADD COLUMN radius_absensi_guru INT NOT NULL DEFAULT 20;

UPDATE pengaturan_gps
SET radius_absensi_guru = radius_absensi;
