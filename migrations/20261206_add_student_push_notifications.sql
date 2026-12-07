CREATE TABLE IF NOT EXISTS notifikasi_push_siswa (
    id BIGINT UNSIGNED NOT NULL AUTO_INCREMENT,
    nisn VARCHAR(20) COLLATE utf8mb4_0900_ai_ci NOT NULL,
    endpoint_hash CHAR(64) CHARACTER SET ascii COLLATE ascii_bin NOT NULL,
    endpoint TEXT NOT NULL,
    p256dh VARCHAR(255) NOT NULL,
    auth VARCHAR(255) NOT NULL,
    created_at TIMESTAMP NOT NULL DEFAULT CURRENT_TIMESTAMP,
    updated_at TIMESTAMP NOT NULL DEFAULT CURRENT_TIMESTAMP
        ON UPDATE CURRENT_TIMESTAMP,
    PRIMARY KEY (id),
    UNIQUE KEY uq_notifikasi_push_endpoint (endpoint_hash),
    KEY idx_notifikasi_push_nisn (nisn)
) ENGINE=InnoDB
  DEFAULT CHARSET=utf8mb4
  COLLATE=utf8mb4_0900_ai_ci;

CREATE TABLE IF NOT EXISTS notifikasi_push_kiriman (
    id BIGINT UNSIGNED NOT NULL AUTO_INCREMENT,
    subscription_id BIGINT UNSIGNED NOT NULL,
    event_key VARCHAR(120) COLLATE utf8mb4_0900_ai_ci NOT NULL,
    title VARCHAR(120) NOT NULL,
    body VARCHAR(255) NOT NULL,
    target_url VARCHAR(255) NOT NULL DEFAULT '/dashboard-siswa',
    status ENUM('pending', 'sending', 'sent', 'failed')
        NOT NULL DEFAULT 'pending',
    attempt_count TINYINT UNSIGNED NOT NULL DEFAULT 0,
    next_attempt_at DATETIME NOT NULL,
    last_error_code VARCHAR(48) DEFAULT NULL,
    created_at TIMESTAMP NOT NULL DEFAULT CURRENT_TIMESTAMP,
    updated_at TIMESTAMP NOT NULL DEFAULT CURRENT_TIMESTAMP
        ON UPDATE CURRENT_TIMESTAMP,
    sent_at DATETIME DEFAULT NULL,
    PRIMARY KEY (id),
    UNIQUE KEY uq_notifikasi_push_event (subscription_id, event_key),
    KEY idx_notifikasi_push_due (status, next_attempt_at),
    KEY idx_notifikasi_push_stale (status, updated_at)
) ENGINE=InnoDB
  DEFAULT CHARSET=utf8mb4
  COLLATE=utf8mb4_0900_ai_ci;
