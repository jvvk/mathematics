# Journal-ready audit: "Catching the centroid", version 2 (PAPER_STANDARD gates)

Audit 28 December 2026, updated after the referee pass. Verdict: ready for release as a preprint; one part of J1 is still open.
The audit of version 1 is at the tag `catching-the-centroid-v1`.

| # | Item | Verdict | Evidence |
|---|---|---|---|
| Gate 0 | Admission | PASS | N1 no proof found in the sources searched; N2 question open 14 months, 4 answers, conjecture stated; N3(a) settled as posed, (b) any interior point; N4 new argument; N5 ours. |
| J1 | Novelty | OPEN | 28 Dec 2026: question read live (4 answers, none a proof for all shapes); arXiv newest-first for "spherical depth" (12 results; only 2608.27491 is related: incentre of a triangle), "random circle" convex centroid (0), circle "random diameter" convex (0); Zenodo, OpenAlex, GitHub, web. Owed: full-text search of Mathematics Stack Exchange and MathOverflow, citing papers of 2608.04516. |
| J2 | Claims match the record | PASS | The conjecture, the value and the arguments for regular polygons are credited to the thread by name; the incentre case and the directional formula to Rabinowitz; the averaging of determinants to Ogranovich; Winternitz, Gruenbaum and Stewart quoted. |
| J3 | References verified | PASS | New entries checked: Elmore-Hettmansperger-Xuan and Schneider (Crossref), Rabinowitz (arXiv page). Schneider is cited by section only (1.4 Straszewicz, 1.8 Blaschke), since the book was not to hand to confirm theorem numbers. |
| J4 | Independent recheck | PASS | verify/triangle/recheck.py: 5200 comparisons, shares no code; mutants.py 8/8 rejected, each in the stated way; run.py 32/32 parts; correct program is the control. |
| J5 | Referee read | PASS | Each part of the proof checked by a second model as separate claims; then the whole folder refereed: no error in a theorem, 17 points on credit, detail, wording and test harnesses, all addressed. |
| J6 | AI policy | PASS for a preprint | "Prepared with AI assistance." No journal targeted. |
| J7 | Venue and format | PASS for a preprint | British spelling. |
| J8 | Code availability | PASS (on push) | Folder in jvvk/mathematics. |
| J9 | Self-reference | PASS | Version 1 is public. |
| A1 | Author's read | OPEN | |
| A2 | Courtesy contacts | NOT BLOCKING | Dan and the answerers; Rabinowitz. |
| A3 | Commitments | PASS | |
