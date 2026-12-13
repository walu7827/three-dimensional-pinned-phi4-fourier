"""Export exact source bytes for the extended microscopic arguments."""
import hashlib
import io
import re
import subprocess
import tarfile
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[2]
REV = "fb4a8b058f1ae4d9914fa379de8b51927f708de3"
OUT = Path(__file__).with_name("Slab_Technical_Derivations.zip")
guide = """# Extended derivations for the three-dimensional Fourier manuscript

This is a frozen record of the long arguments in their original Chinese
and mathematical notation. S56, for example, denotes ROUND56_CROSS.md.
Use the displayed equation numbers, which continue across files. Earlier
goals and statements of what remained open refer to their own stage.
The manuscript gives the section transfer and the two-current theorem
directly. Appendix A follows the corrected S24 (212), including its factor n.

## Reading order

* For the measured crossing response start at S24 (227) and S25 (233).
  Consult S1 for the heat convention, S4 and S6 for dispersion and the
  first collision, S20 for Gibbs polynomial degrees and S23 for loss.
* For growing times start at S99 (2460)--(2462), which replaces the scales
  in S56 (1019), (1036) and (1037). Check
  S42 (542) and (556) for the quadratic inverse. S44 through S47 give
  the estimates on which the growing-degree argument relies.
* S27 (251) to (262) fixes normalization, slab traces and kinetic DC.
* Only the stationary order uses S26, S28, S31 and S50 for the existence,
  moments and actual derivative on a fixed plate.
* S91 (2276) separates the polynomial degrees. S94 (2360) and (2386)
  localize the remaining signed return. Its vanishing is open.

The archive includes all mathematical notes through S99 to preserve
their internal references. Only the dependencies listed in the paper
and their antecedents enter its conclusions. Numerical scripts, logs
and project administration remain in the source repository. Links to
such material require the repository. No independent certification of
the full dependency chain is implied.

Source revision https://github.com/walu7827/three-dimensional-pinned-phi4-fourier/tree/""" + REV


def build():
    raw = subprocess.check_output(["git", "archive", "--format=tar", REV,
                                   "--", "ROUND*.md"], cwd=ROOT)
    with tarfile.open(fileobj=io.BytesIO(raw)) as tf:
        notes = {f.name: tf.extractfile(f).read() for f in tf
                 if f.isfile() and (match := re.fullmatch(r"ROUND(\d+)_.*\.md", f.name))
                 and 1 <= int(match[1]) <= 99}
    ordered = sorted(notes, key=lambda f: int(re.match(r"ROUND(\d+)_", f)[1]))
    assert [int(re.match(r"ROUND(\d+)_", f)[1]) for f in ordered] == list(range(1, 100))
    lines = [guide, "\n## Index\n"]
    for j, name in enumerate(ordered, 1):
        title = notes[name].decode().splitlines()[0].lstrip("# ")
        lines.append(f"* [S{j}]({name})  {title}")
    hashes = "".join(f"{hashlib.sha256(notes[f]).hexdigest()}  {f}\n" for f in ordered)
    with ZipFile(OUT, "w") as zf:
        for name, data in [("README.md", "\n".join(lines).encode()),
                           ("SHA256SUMS", hashes.encode())] + [(f, notes[f]) for f in ordered]:
            zi = ZipInfo(name, (2026, 12, 12, 0, 0, 0))
            zi.external_attr = 0o100644 << 16
            zf.writestr(zi, data, compress_type=ZIP_DEFLATED)
    with ZipFile(OUT) as zf:
        assert zf.testzip() is None
        assert all(zf.read(name) == notes[name] for name in ordered)
    print(f"Verified {len(ordered)} original derivations against {REV}.")


if __name__ == "__main__":
    build()
