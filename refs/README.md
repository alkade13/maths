# Cached arXiv sources

LaTeX sources of the papers that the audits quote. The sources themselves are not committed (see `.gitignore`: most are under arXiv's default licence, which does not allow redistribution). To get them:

```
./fetch.sh            # download what is missing
./fetch.sh --force    # download everything again
```

- `LOCATIONS.md`: where each statement is, with line numbers, printed theorem numbers and short quotations.
- Versions are pinned to the latest on arXiv on 23 December 2026. Line numbers and checksums hold only for these versions.
- Titles, authors and dates are from the arXiv abstract pages.

## Mismatches

- **1608.05749 is the wrong id.** It is a machine-learning paper by Yi, Caramanis and Sanghavi, not Buhovsky–Humilière–Seyfaddini. The paper meant is **1808.09790**, which is cached as well.
- The other 12 requested ids are the expected papers. For 1810.09865 only the authors were given, and they match.

Two papers changed this month, so check the version when citing a number:

- **2412.21057** (Asano–Ike): v5 of 10 December 2026 corrects an error in Section 4. Lemma 4.7 is new; v4's Lemma 4.6 is now Lemma 4.8.
- **2404.05179** (Greene–Lobb): v3 of 16 December 2026 adds details to the comparison with Morse homology.

## Papers

| id | title | authors | version, date | main file | id and expected title agree |
|---|---|---|---|---|---|
| 1505.07430 | Spectral invariants for monotone Lagrangians | Rémi Leclercq, Frol Zapolsky | v2, 28 Sep 2015 | `MonotoneLagrSI.tex` | yes |
| 1507.02253 | The Lagrangian Floer-quantum-PSS package and canonical orientations in Floer theory | Frol Zapolsky | v2, 10 Jul 2015 | `Full.tex` | yes |
| 2404.05179 | Floer homology and square pegs | Joshua Evan Greene, Andrew Lobb | v3, 16 Dec 2026 | `JF.tex` (text in `gobbets/`) | yes |
| 2604.17116 | Jordan curves inscribe a positive measure of rectangles | Joshua Evan Greene, Andrew Lobb | v1, 18 Apr 2026 | `arxiv.tex` | yes |
| 2005.09193 | The Rectangular Peg Problem | Joshua Evan Greene, Andrew Lobb | v1, 19 May 2020 | `inscribed_rectangles.tex` (text in `sections/`) | yes |
| 2412.21057 | The Rectifiable Rectangular Peg Problem | Tomohiro Asano, Yuichi Ike | v5, 10 Dec 2026 | `main.tex` | yes |
| 2609.11598 | Liouville regular Jordan curves | Tomohiro Asano, Yuichi Ike | v3, 17 Nov 2026 | `main.tex` | yes |
| 2609.04918 | Rectangular Pegs on Jordan Curves of Finite p-Variation | Xiangfei Li, Yichen Pan | v1, 4 Sep 2026 | `finite_p_variation_rectangular_pegs.tex` | yes |
| 1810.09865 | Bounds on spectral norms and barcodes | Asaf Kislev, Egor Shelukhin | v1, 23 Oct 2018 | `BoundedBoundaryDepth3.tex` (inputs the others) | yes (authors) |
| 1608.05749 | Solving a Mixture of Many Random Linear Equations by Tensor Decomposition and Alternating Minimization | Xinyang Yi, Constantine Caramanis, Sujay Sanghavi | v1, 19 Aug 2016 | `mlr.tex` | **NO: MISMATCH** |
| 1808.09790 | The action spectrum and C^0 symplectic topology | Lev Buhovsky, Vincent Humilière, Sobhan Seyfaddini | v2, 30 Jan 2020 | `c0barcode.tex` | added; replaces 1608.05749 |
| 0708.4221 | Quantum Structures for Lagrangian Submanifolds | Paul Biran, Octav Cornea | v1, 30 Aug 2007 | `qrel.tex` | yes |
| 2203.02613 | On the square peg problem | Gregory R. Chambers | v1, 4 Mar 2022 | `Inscribed.tex` | yes |
| 2301.01340 | Inscribed Squares and Relation Avoiding Paths | Cole Hugelmeyer | v1, 3 Jan 2023 | `Squares.tex` | yes |

Not cached, but cited in `LOCATIONS.md`: arXiv:2407.07798, Greene–Lobb, "Square pegs between two graphs". It is the sequel that 2404.05179 refers to for the proof of duality.

## SHA-256 of the main files

To check, run `sha256sum -c` on this list from `refs/`. For 2404.05179, 2005.09193 and 1810.09865 the main file mostly inputs other files, which its checksum does not cover.

```
efe2dbc59045f5b40c19988620b06498c08b2425e45dd43231c444ed1e0a5b01  1505.07430/MonotoneLagrSI.tex
593478b443fbb009238881b4a75d22e1f2d1ee36a63976d264b3fefffccdc5a3  1507.02253/Full.tex
cb22de61560e1529bc94d39fa28b77a4e3a55c62739e5023ccb5be8241f296b4  2404.05179/JF.tex
f75ca33448b652d25383f597eb3a7d0a0ef31741cac00747ec7df0d63f1703d6  2604.17116/arxiv.tex
b30fc0f2a087036e283b44858f42a7e0ab2d9210df8e2e55856f7f0000171326  2005.09193/inscribed_rectangles.tex
63fd09aa623c83a1201b7bc1e45cc90a28302523dc0aa2f682dda032fbda2fa5  2412.21057/main.tex
12b66170242eaceeaed268e2dc1a587f9a8e10be4675011ac9ccda0ed44e39bd  2609.11598/main.tex
9afac03262adb5f58ca2bbc8739cf512513e1c2c1df06148a8508a4dbcdd9686  2609.04918/finite_p_variation_rectangular_pegs.tex
add15b7c88014d5837c4794ccc449404f19e89544a5ac1ce9f6ccb9421d99325  1810.09865/BoundedBoundaryDepth3.tex
38bfccd2f572a3917028f16395fb4e27b358a902a9dd1a3aa40bf21adc669cf5  1608.05749/mlr.tex
fa8b01dd0f0715bea96b94faaa4b1eeef0347f02207d0aa897476d58effef38c  1808.09790/c0barcode.tex
33da0d52c428b4b074a9d6b11bfce67ce6f3d576a7d296bcf7f7861e74f239d6  0708.4221/qrel.tex
c9a662645639d6881960e26273416681d7f5c1c72f9d215c9715984fb20132b7  2203.02613/Inscribed.tex
48ec180583b82f4effba5381425a70354b18f8b56b79348841bc5ab4c8f90246  2301.01340/Squares.tex
```
