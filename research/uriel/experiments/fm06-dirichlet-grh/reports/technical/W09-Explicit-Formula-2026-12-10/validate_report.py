#!/usr/bin/env python3
"""Check generated document structure; this is not formal proof validation."""
from __future__ import annotations
import hashlib
import json
from pathlib import Path
import re
import subprocess
import fitz

HERE = Path(__file__).resolve().parent
STEM = "FM06_W09_Explicit_Formula_2026-12-10"
pdf = HERE / f"{STEM}.pdf"
tex = HERE / f"{STEM}.tex"
data = json.loads((HERE / "report_data.json").read_text())
build = json.loads((HERE / "BUILD-VALIDATION.json").read_text())
raw = tex.read_bytes()
bad = [(i, b) for i, b in enumerate(raw) if b < 32 and b not in (9, 10)]
if bad:
    raise ValueError(f"Unexpected control bytes in TeX: {bad}")
if build["overfull_boxes"] or build["missing_characters"] or build["latex_warnings"]:
    raise ValueError("LaTeX layout/character/reference warnings require review")
source = raw.decode("utf-8")
if "@@" in source:
    raise ValueError("Unresolved template placeholder")
required_source = [
    r"\frac{x^\rho}{(\rho+a)^2}",
    r"\frac{x^{-m_k}}{(a-m_k)^2}",
    r"-x^{-a}\bigl[\ell_\chi(-a)\log x+\ell_\chi'(-a)\bigr]",
    "normalizedUnpairedNegativeShiftIdentity",
    "globalSharpEquality", "globalStrict", "weakUniversalIffCoefficient",
    "No new R verdict", "All twelve",
    data["custody"]["custody_commit"],
    data["global"]["artifact_sha256"],
    data["expanded_analytic"]["artifact"]["digest"].removeprefix("sha256:"),
]
for exact in required_source:
    if exact not in source:
        raise ValueError(f"Missing evidence-sensitive source string: {exact}")
cells = json.loads((HERE / "EXACT-MIDDLE-CELLS.json").read_text())["cells"]
for cell in cells:
    row = (f"{cell['cell']} & {cell['lower']} & {cell['upper']} & "
           f"{cell['cutoff']} & {cell['smoothing']}" + r"\\")
    if row not in source:
        raise ValueError(f"Missing exact cell: {cell['cell']}")
document = fitz.open(pdf)
if len(document) != 11:
    raise ValueError(f"Unexpected pagination: {len(document)}")
page_info = []
for i, page in enumerate(document, 1):
    text = page.get_text()
    if not re.search(rf"(?m)^{i}\.", text):
        raise ValueError(f"Expected section {i} on page {i}")
    if not text.strip():
        raise ValueError(f"Blank page: {i}")
    outside = []
    for block in page.get_text("dict")["blocks"]:
        for line in block.get("lines", []):
            for span in line.get("spans", []):
                x0, y0, x1, y1 = span["bbox"]
                if x0 < 15 or x1 > page.rect.width - 15 or y0 < 8 or y1 > page.rect.height - 8:
                    outside.append({"text": span["text"], "bbox": span["bbox"]})
    if outside:
        raise ValueError(f"Out-of-page text on page {i}: {outside}")
    image = HERE / "rendered" / f"page-{i:02d}.png"
    if not image.is_file():
        raise ValueError(f"Missing rendered inspection page: {i}")
    page_info.append({
        "page": i, "text_characters": len(text), "links": len(page.get_links()),
        "width_pt": page.rect.width, "height_pt": page.rect.height,
        "render_sha256": hashlib.sha256(image.read_bytes()).hexdigest(),
    })
all_text = "\n".join(p.get_text() for p in document)
for needle in ("110,243,721", "11.45", "9:04.96", "2,492,673", "67,742"):
    if needle not in all_text:
        raise ValueError(f"Missing measured value in rendered PDF text: {needle}")
if "\ufffd" in all_text:
    raise ValueError("Unicode replacement character in PDF extraction")
pdfinfo = subprocess.run(["pdfinfo", str(pdf)], capture_output=True, text=True, check=True)
(HERE / "pdfinfo.txt").write_text(pdfinfo.stdout)
visual = json.loads((HERE / "VISUAL-REVIEW.json").read_text())
if visual["pdf_sha256"] != hashlib.sha256(pdf.read_bytes()).hexdigest():
    raise ValueError("Visual review belongs to different PDF bytes; inspect the new PDF")
if visual["page_render_sha256"] != [p["render_sha256"] for p in page_info]:
    raise ValueError("Visual review belongs to different rendered pages")
record = {
    "status": "PASS",
    "scope": "Document structure, exact literals and rendering; not Lean acceptance",
    "pages": len(document),
    "tex_bytes": tex.stat().st_size,
    "tex_sha256": hashlib.sha256(raw).hexdigest(),
    "pdf_bytes": pdf.stat().st_size,
    "pdf_sha256": hashlib.sha256(pdf.read_bytes()).hexdigest(),
    "source_control_bytes": bad,
    "unresolved_placeholders": False,
    "exact_middle_rows": 12,
    "latex_overfull_boxes": 0,
    "latex_missing_characters": 0,
    "latex_warnings": 0,
    "visual_review": visual,
    "page_details": page_info,
}
(HERE / "PDF-VALIDATION.json").write_text(json.dumps(record, indent=2) + "\n")
build["status"] = "PASS"
build["pdf_validation_sha256"] = hashlib.sha256(
    (HERE / "PDF-VALIDATION.json").read_bytes()).hexdigest()
(HERE / "BUILD-VALIDATION.json").write_text(json.dumps(build, indent=2) + "\n")
print(json.dumps({key: record[key] for key in (
    "status", "pages", "tex_sha256", "pdf_sha256", "pdf_bytes")}, indent=2))
