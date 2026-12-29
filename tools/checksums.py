"""Hash only files already reviewed and staged in the Git index."""
import hashlib
import subprocess
from pathlib import Path

files = subprocess.check_output(["git", "ls-files", "-z"]).decode().split("\0")
with Path("SHA256SUMS").open("w") as manifest:
    for name in sorted(files):
        if name and name != "SHA256SUMS":
            data = subprocess.check_output(["git", "show", ":" + name])
            print(hashlib.sha256(data).hexdigest(), name, sep="  ", file=manifest)
