# Codex's independent check of Sections 12 and 13 (version 2)

Written by Codex (OpenAI) in a fresh session that had only the working proof, the three research records it
audits and the source paper (Marberg–Morales–Yu, arXiv:2611.19371v1). It shares no code with `../claude-bpd/`
or `../claude-e2e/`. Python 3, no dependencies beyond the standard library. Every check is an `assert`, so a
failure exits with status 1 (do not run with `python3 -O`).

`audit-report.txt` is Codex's audit of the working draft, with its verdict (correct after five local repairs, all
made before version 2), the exact commands and their complete output. It uses the working draft's labels:

| working draft | paper |
|---|---|
| Lemma T, T′ | Theorem 12.1, Lemma 13.2(c) |
| P31 splicing | Lemma 13.11 |
| P30, P33 | Lemma 13.12 |
| Base Lemma; (7.1) two-star factorisation | Proposition 13.10; Theorem 13.9 |
| S1 + S2, the map t | Theorem 13.13 and Corollary 13.14 |
| the conjecture | Theorem 13.15 |

Commands (each size is one argument; the outputs are in `audit-report.txt`):

```
python3 check.py asm 1 2 3 4 5 6 7 8     # Theorem 13.13 on every symmetric ASM, keys by pipe labels
python3 check.py base 2 3 4 5 6 7 8      # Proposition 13.10, z in I_n against every v in I_{n+1}
python3 check.py star 2 3 4 5 6 7        # Theorem 13.9 on raw rank fibres of S_n
python3 extra.py splice 1 2 3 4          # Lemma 13.11 on every ASM and order ideal
python3 extra.py reduce 2 3 4 5 6 7      # Lemma 13.12
python3 extra.py poly 1 2 3 4 5 6 7      # Theorem 13.15 as exact polynomial identities
python3 lemmas.py 2 3 4 5 6 7 8          # free rises, (13.2), pivots, Theorem 12.1, M_0
```
