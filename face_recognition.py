
import os
from deepface import DeepFace


def cocokkan_wajah(foto_kamera, foto_terdaftar):

    if not os.path.isfile(foto_kamera):
        return False

    if not os.path.isfile(foto_terdaftar):
        return False

    try:
        hasil = DeepFace.verify(
            img1_path=foto_kamera,
            img2_path=foto_terdaftar,
            model_name="Facenet",
            detector_backend="opencv",
            enforce_detection=True
        )

        return bool(hasil.get("verified", False))

    except Exception as error:
        print("Gagal memeriksa wajah:", error)
        return False
