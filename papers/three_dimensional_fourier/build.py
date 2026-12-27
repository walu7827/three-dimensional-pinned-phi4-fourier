"""Build the named paper from LaTeX and verify references before publishing it."""
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "Fourier_Law_and_Contact_Resistance_in_a_Three_Dimensional_Crystal.pdf"
CACHE = Path.home() / ".cache/codex-tex/tectonic-0.15.0/tectonic"
FILES = [ROOT / x for x in ("main.tex", "preamble.tex", "references.bib")]
FILES += sorted((ROOT / "sections").glob("*.tex"))
FILES += sorted((ROOT / "figures").glob("*.pdf"))
SCRIPTS = sorted((ROOT / "figures").glob("*.py"))


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run():
    tex = os.environ.get("TECTONIC") or (str(CACHE) if CACHE.is_file()
                                        else shutil.which("tectonic"))
    latexmk = shutil.which("latexmk")
    out = ROOT / ".build"
    out.mkdir(exist_ok=True)
    if tex:
        cmd = [tex, "--keep-logs", "--keep-intermediates", "--reruns", "3", "main.tex"]
    elif latexmk:
        cmd = [latexmk, "-pdf", "-halt-on-error", "-interaction=nonstopmode", "main.tex"]
    else:
        raise SystemExit("Install Tectonic or latexmk with pdfLaTeX and BibTeX.")
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        work = Path(tmp)
        (work / "sections").mkdir()
        (work / "figures").mkdir()
        for f in FILES:
            shutil.copyfile(f, work / f.relative_to(ROOT))
        env = dict(os.environ, SOURCE_DATE_EPOCH="1797076800")
        result = subprocess.run(cmd, cwd=work, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True)
        (out / "build.log").write_text(result.stdout)
        if result.returncode:
            raise SystemExit(result.stdout[-2500:])
        for ext in ("log", "blg", "aux", "bbl"):
            shutil.copyfile(work / ("main." + ext), out / ("main." + ext))
        log = (out / "main.log").read_text(errors="replace")
        issues = [line for line in log.splitlines() if re.search(
            r"undefined (references|citations)|multiply defined|multiply-defined|"
            r"Overfull |Missing character|Rerun to get cross-references right|"
            r"LaTeX Error|Package natbib Warning", line, re.I)]
        bib = (out / "main.blg").read_text(errors="replace")
        if issues or "Warning--" in bib or "error message" in bib:
            raise SystemExit("\n".join(issues) + "\n" + bib)
        aux = (out / "main.aux").read_text()
        cited = {key for keys in re.findall(r"\\citation\{([^}]*)\}", aux)
                 for key in keys.split(",")}
        listed = set(re.findall(r"\\bibcite\{([^}]*)\}", aux))
        if not cited or cited != listed:
            raise SystemExit(f"Bibliography mismatch {cited ^ listed}")
        os.replace(work / "main.pdf", OUT)
        version = subprocess.check_output([cmd[0], "--version" if tex else "-v"],
                                          text=True).strip().splitlines()[0]
        docs = FILES + SCRIPTS + [OUT, ROOT / "build.py", ROOT / "supplement.py",
                        ROOT / "Slab_Technical_Derivations.zip", ROOT / "check_contact.py"]
        manifest = dict(engine=version, citations=len(cited),
                        sha256={str(f.relative_to(ROOT)): sha(f) for f in docs})
        (ROOT / "BUILD_MANIFEST.json").write_text(json.dumps(manifest, indent=2) + "\n")
        print(f"Built {OUT.name} with {len(cited)} resolved citations.")


if __name__ == "__main__":
    run()
