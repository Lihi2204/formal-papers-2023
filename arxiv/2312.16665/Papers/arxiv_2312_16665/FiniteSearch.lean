module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James D. Currie, Narad Rampersad, "A small
   morphism giving Abelian repetition threshold less than 2", arXiv:2312.16665v1,
   https://arxiv.org/abs/2312.16665v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_16665.FiniteSearchCert

import Papers.arxiv_2312_16665.AbelianPowerPreimage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Verified Finite Search Over `crWord` and `crIter 5` (`arXiv:2312.16665v1`)

Formalizes the finite search results of Section 6 (`Search result and bound`) of James D. Currie
and Narad Rampersad, *"A small morphism giving Abelian repetition threshold less than 2"*
(`main.tex`, `arXiv:2312.16665v1`) completely inside Lean's kernel:

1. **Two-level preimage certificate for `|X_1| ≤ 1000` (`abelianExponent_le_crWord_of_le_1000`)**:
   proves that every Abelian factor `X_1 ++ Y ++ X_2` occurring in `crWord` (`f^ω(0)`) with
   `X_1.length ≤ 1000` satisfies `List.abelianExponent X_1 Y X_2 ≤ 841 / 491`:
   - For `1 ≤ |X_1| ≤ 24`, any factor with `350 * |Y| < 141 * |X_1|` has total length `≤ 57` and
     sits inside `f(w)` for a normalized length-`7` factor `w ∈ f7Words`, eliminated by
     `checkSmallWords`.
   - For `25 ≤ |X_1| ≤ 1000`, `exists_extended_preimage_crWord` descends to a Level-1 preimage
     `(startIdx_1, l_1, y_1)` with `1 ≤ l_1 ≤ 78` and `350 * y_1 ≤ 141 * l_1 + 2459`; interior
     windows with `1 ≤ l_1 ≤ 24` are catalogued in `lvl1SmallBkts` (`119` normalized windows),
     interior windows with `25 ≤ l_1 ≤ 78` descend once more to `1 ≤ l_2 ≤ 7` (`lvl2Bkts`, `92`
     windows) and expand to `8` normalized windows in `lvl1LargeBkts`, and `checkExtExpandNoHit`
     eliminates all `127` Level-1 windows while `checkSmallSPtr` eliminates the `startIdx = 0`
     boundary.
2. **Sharpness on `crIter 5` (`abelianExponent_le_crIter_five`,
   `exists_abelianFactor_crIter_five_eq`)**: every Abelian factor `X_1 ++ Y ++ X_2` in `crIter 5`
   (`f^5(0)`) with `|X_1| ≤ 1000` obeys `abelianExponent X_1 Y X_2 ≤ 841 / 491`, and `crIter 5`
   contains an explicit factor (`|X_1| = 350`, `|Y| = 141`) attaining `841 / 491`.
3. **Avoidance of `> 1.713` for `|X_1| ≤ 1000` (`not_exists_abelianFactor_crWord_gt_1713`)**:
   `crWord` contains no factor `X_1 ++ Y ++ X_2` with `X_1 ~ X_2`, `|X_1| ≤ 1000`, and
   `abelianExponent X_1 Y X_2 > 1713 / 1000`.

## Main declarations

- `Papers.arxiv_2312_16665.abelianExponent_le_crWord_of_le_1000`.
- `Papers.arxiv_2312_16665.abelianExponent_le_crIter_five`.
- `Papers.arxiv_2312_16665.exists_abelianFactor_crIter_five_eq`.
- `Papers.arxiv_2312_16665.not_exists_abelianFactor_crWord_gt_1713`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.16665v1`),
Section 6 (`Search result and bound`):
- Search bound on `f^5(0)` (`|X_1 Y X_2| / |X_1 Y| ≤ 841 / 491` for `|X_1| ≤ 1000`):
  `abelianExponent_le_crIter_five`, `exists_abelianFactor_crIter_five_eq`.
- Concluded avoidance on `f^ω(0)` (`≤ 841 / 491` and `¬ > 1.713` for `|X_1| ≤ 1000`):
  `abelianExponent_le_crWord_of_le_1000`, `not_exists_abelianFactor_crWord_gt_1713`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_16665

/-! ### 1. Preimage Bucket Tables and Kernel Certificates -/

section Certificates

private def lvl2Bkts : List (List (ℕ × List ℕ)) :=
  [[(1, [0, 4, 5, 4, 7]), (3, [0, 4, 5, 4, 7, 4, 1]), (5, [0, 4, 5, 4, 7, 4, 1, 4, 6]),
    (1, [0, 7, 2, 7, 4]), (3, [0, 7, 2, 7, 4, 7, 1]), (6, [0, 7, 2, 7, 4, 7, 1, 5, 7, 6]),
    (1, [0, 5, 2, 5, 7]), (4, [0, 5, 2, 5, 7, 3, 5, 4]), (2, [0, 3, 5, 1, 3, 2]),
    (7, [0, 3, 5, 1, 3, 2, 1, 6, 2, 3, 2]), (2, [0, 4, 6, 5, 4, 1]),
    (4, [0, 2, 1, 0, 5, 1, 2, 1]), (2, [0, 7, 6, 3, 7, 0]), (4, [0, 7, 6, 3, 7, 0, 7, 2]),
    (6, [0, 7, 6, 3, 7, 0, 7, 2, 7, 4]), (6, [0, 7, 2, 7, 4, 7, 1, 5, 7, 4]),
    (4, [0, 5, 2, 5, 7, 3, 5, 2]), (4, [0, 5, 0, 2, 6, 0, 5, 4]),
    (7, [0, 5, 0, 2, 6, 0, 5, 4, 1, 5, 6]), (2, [0, 3, 5, 1, 3, 0]),
    (5, [0, 4, 6, 3, 2, 7, 3, 4, 3]), (6, [0, 2, 7, 6, 3, 7, 0, 7, 2, 7]),
    (2, [0, 5, 4, 1, 5, 6]), (4, [0, 5, 4, 1, 5, 6, 5, 0]), (6, [0, 5, 4, 1, 5, 6, 5, 0, 5, 2]),
    (6, [0, 7, 2, 7, 4, 7, 1, 5, 7, 3]), (7, [0, 3, 0, 5, 0, 2, 6, 0, 4, 3, 0]),
    (4, [0, 5, 2, 5, 7, 3, 5, 1]), (7, [0, 5, 2, 5, 7, 3, 5, 1, 0, 5, 1]),
    (2, [0, 3, 5, 1, 3, 7]), (5, [0, 3, 5, 1, 3, 7, 6, 3, 7]), (2, [0, 2, 6, 5, 2, 6]),
    (2, [0, 4, 3, 0, 4, 5]), (4, [0, 4, 3, 0, 4, 5, 4, 7]), (6, [0, 4, 3, 0, 4, 5, 4, 7, 4, 1]),
    (6, [0, 7, 2, 7, 4, 7, 1, 5, 7, 0]), (4, [0, 5, 2, 5, 7, 3, 5, 6]),
    (6, [0, 5, 2, 5, 7, 3, 5, 6, 5, 2]), (6, [0, 5, 0, 2, 6, 0, 1, 0, 5, 1]),
    (2, [0, 3, 5, 1, 3, 4]), (4, [0, 3, 5, 1, 3, 4, 3, 0]), (6, [0, 2, 6, 0, 1, 0, 5, 1, 2, 1]),
    (1, [0, 2, 3, 2, 7]), (2, [0, 1, 0, 5, 1, 2]), (4, [0, 1, 0, 5, 1, 2, 1, 4]),
    (6, [0, 1, 0, 5, 1, 2, 1, 4, 1, 6]), (6, [0, 7, 2, 7, 4, 7, 1, 5, 7, 2]),
    (6, [0, 3, 0, 5, 0, 2, 6, 0, 3, 2]), (4, [0, 5, 2, 5, 7, 3, 5, 0]), (2, [0, 3, 5, 1, 3, 6]),
    (3, [0, 2, 6, 0, 3, 2, 7]), (7, [0, 4, 6, 1, 0, 5, 1, 2, 1, 4, 1]), (2, [0, 3, 2, 7, 3, 4]),
    (4, [0, 3, 2, 7, 3, 4, 3, 6]), (6, [0, 3, 2, 7, 3, 4, 3, 6, 3, 0]),
    (6, [0, 7, 2, 7, 4, 7, 1, 5, 7, 1]), (4, [0, 5, 2, 5, 7, 3, 5, 7]), (2, [0, 3, 5, 1, 3, 5]),
    (2, [0, 2, 6, 0, 2, 1]), (5, [0, 2, 6, 0, 2, 1, 6, 2, 3]),
    (7, [0, 2, 6, 0, 2, 1, 6, 2, 3, 2, 5]), (3, [0, 4, 6, 0, 7, 4, 0]), (2, [0, 2, 1, 6, 2, 3]),
    (4, [0, 2, 1, 6, 2, 3, 2, 5]), (6, [0, 2, 1, 6, 2, 3, 2, 5, 2, 7])],
   [(2, [0, 2, 1, 0, 5, 1, 2, 1]), (3, [0, 2, 1, 0, 5, 1, 2, 1, 4]),
    (3, [0, 5, 2, 5, 7, 3, 5, 2, 1]), (2, [0, 5, 0, 2, 6, 0, 5, 4]),
    (8, [0, 5, 0, 2, 6, 0, 5, 4, 1, 5, 6, 5, 0, 5]), (4, [0, 2, 7, 6, 3, 7, 0, 7, 2, 7]),
    (5, [0, 2, 7, 6, 3, 7, 0, 7, 2, 7, 4]), (8, [0, 5, 1, 2, 1, 4, 1, 6, 1, 3, 7, 1, 5, 4]),
    (7, [0, 7, 2, 7, 4, 7, 1, 5, 7, 3, 2, 7, 3]), (6, [0, 3, 0, 5, 0, 2, 6, 0, 4, 3, 0, 4]),
    (1, [0, 2, 6, 5, 2, 6, 7]), (7, [0, 4, 5, 4, 7, 4, 1, 4, 6, 2, 4, 5, 4]),
    (8, [0, 4, 5, 4, 7, 4, 1, 4, 6, 2, 4, 5, 4, 1]), (6, [0, 1, 0, 3, 0, 5, 0, 2, 6, 0, 1, 0]),
    (7, [0, 1, 0, 3, 0, 5, 0, 2, 6, 0, 1, 0, 5]), (5, [0, 5, 2, 5, 7, 3, 5, 6, 5, 2, 6]),
    (4, [0, 5, 0, 2, 6, 0, 1, 0, 5, 1]), (5, [0, 7, 2, 7, 4, 7, 1, 5, 7, 2, 1]),
    (4, [0, 3, 0, 5, 0, 2, 6, 0, 3, 2]), (6, [0, 2, 5, 4, 1, 5, 6, 5, 0, 5, 2, 5]),
    (7, [0, 2, 5, 4, 1, 5, 6, 5, 0, 5, 2, 5, 7]), (1, [0, 3, 5, 1, 3, 5, 4]),
    (3, [0, 2, 6, 0, 2, 1, 6, 2, 3])],
   [(8, [0, 5, 0, 2, 6, 0, 5, 4, 1, 5, 6, 5, 0, 5, 2, 5]),
    (3, [0, 4, 6, 3, 2, 7, 3, 4, 3, 6, 3]), (6, [0, 4, 5, 4, 7, 4, 1, 4, 6, 2, 4, 5, 4, 1]),
    (5, [0, 4, 6, 1, 0, 5, 1, 2, 1, 4, 1, 6, 1])], [], [], [], []]

private def lvl1SmallBkts : List (List (ℕ × List ℕ)) :=
  [[(1, [0, 4, 5, 4, 7]), (3, [0, 4, 5, 4, 7, 4, 1]), (5, [0, 4, 5, 4, 7, 4, 1, 4, 6]),
    (1, [0, 7, 2, 7, 4]), (3, [0, 7, 2, 7, 4, 7, 1]), (6, [0, 7, 2, 7, 4, 7, 1, 5, 7, 6]),
    (1, [0, 5, 2, 5, 7]), (4, [0, 5, 2, 5, 7, 3, 5, 4]), (2, [0, 3, 5, 1, 3, 2]),
    (7, [0, 3, 5, 1, 3, 2, 1, 6, 2, 3, 2]), (2, [0, 4, 6, 5, 4, 1]),
    (4, [0, 2, 1, 0, 5, 1, 2, 1]), (2, [0, 7, 6, 3, 7, 0]), (4, [0, 7, 6, 3, 7, 0, 7, 2]),
    (6, [0, 7, 6, 3, 7, 0, 7, 2, 7, 4]), (6, [0, 7, 2, 7, 4, 7, 1, 5, 7, 4]),
    (4, [0, 5, 2, 5, 7, 3, 5, 2]), (4, [0, 5, 0, 2, 6, 0, 5, 4]),
    (7, [0, 5, 0, 2, 6, 0, 5, 4, 1, 5, 6]), (2, [0, 3, 5, 1, 3, 0]),
    (5, [0, 4, 6, 3, 2, 7, 3, 4, 3]), (6, [0, 2, 7, 6, 3, 7, 0, 7, 2, 7]),
    (2, [0, 5, 4, 1, 5, 6]), (4, [0, 5, 4, 1, 5, 6, 5, 0]), (6, [0, 5, 4, 1, 5, 6, 5, 0, 5, 2]),
    (6, [0, 7, 2, 7, 4, 7, 1, 5, 7, 3]), (7, [0, 3, 0, 5, 0, 2, 6, 0, 4, 3, 0]),
    (4, [0, 5, 2, 5, 7, 3, 5, 1]), (7, [0, 5, 2, 5, 7, 3, 5, 1, 0, 5, 1]),
    (2, [0, 3, 5, 1, 3, 7]), (5, [0, 3, 5, 1, 3, 7, 6, 3, 7]), (2, [0, 2, 6, 5, 2, 6]),
    (2, [0, 4, 3, 0, 4, 5]), (4, [0, 4, 3, 0, 4, 5, 4, 7]), (6, [0, 4, 3, 0, 4, 5, 4, 7, 4, 1]),
    (6, [0, 7, 2, 7, 4, 7, 1, 5, 7, 0]), (4, [0, 5, 2, 5, 7, 3, 5, 6]),
    (6, [0, 5, 2, 5, 7, 3, 5, 6, 5, 2]), (6, [0, 5, 0, 2, 6, 0, 1, 0, 5, 1]),
    (2, [0, 3, 5, 1, 3, 4]), (4, [0, 3, 5, 1, 3, 4, 3, 0]), (6, [0, 2, 6, 0, 1, 0, 5, 1, 2, 1]),
    (1, [0, 2, 3, 2, 7]), (2, [0, 1, 0, 5, 1, 2]), (4, [0, 1, 0, 5, 1, 2, 1, 4]),
    (6, [0, 1, 0, 5, 1, 2, 1, 4, 1, 6]), (6, [0, 7, 2, 7, 4, 7, 1, 5, 7, 2]),
    (6, [0, 3, 0, 5, 0, 2, 6, 0, 3, 2]), (4, [0, 5, 2, 5, 7, 3, 5, 0]), (2, [0, 3, 5, 1, 3, 6]),
    (3, [0, 2, 6, 0, 3, 2, 7]), (7, [0, 4, 6, 1, 0, 5, 1, 2, 1, 4, 1]), (2, [0, 3, 2, 7, 3, 4]),
    (4, [0, 3, 2, 7, 3, 4, 3, 6]), (6, [0, 3, 2, 7, 3, 4, 3, 6, 3, 0]),
    (6, [0, 7, 2, 7, 4, 7, 1, 5, 7, 1]), (4, [0, 5, 2, 5, 7, 3, 5, 7]), (2, [0, 3, 5, 1, 3, 5]),
    (2, [0, 2, 6, 0, 2, 1]), (5, [0, 2, 6, 0, 2, 1, 6, 2, 3]),
    (7, [0, 2, 6, 0, 2, 1, 6, 2, 3, 2, 5]), (3, [0, 4, 6, 0, 7, 4, 0]), (2, [0, 2, 1, 6, 2, 3]),
    (4, [0, 2, 1, 6, 2, 3, 2, 5]), (6, [0, 2, 1, 6, 2, 3, 2, 5, 2, 7])],
   [(2, [0, 2, 1, 0, 5, 1, 2, 1]), (3, [0, 2, 1, 0, 5, 1, 2, 1, 4]),
    (3, [0, 5, 2, 5, 7, 3, 5, 2, 1]), (2, [0, 5, 0, 2, 6, 0, 5, 4]),
    (4, [0, 2, 7, 6, 3, 7, 0, 7, 2, 7]), (5, [0, 2, 7, 6, 3, 7, 0, 7, 2, 7, 4]),
    (7, [0, 7, 2, 7, 4, 7, 1, 5, 7, 3, 2, 7, 3]), (6, [0, 3, 0, 5, 0, 2, 6, 0, 4, 3, 0, 4]),
    (1, [0, 2, 6, 5, 2, 6, 7]), (7, [0, 4, 5, 4, 7, 4, 1, 4, 6, 2, 4, 5, 4]),
    (6, [0, 1, 0, 3, 0, 5, 0, 2, 6, 0, 1, 0]), (7, [0, 1, 0, 3, 0, 5, 0, 2, 6, 0, 1, 0, 5]),
    (5, [0, 5, 2, 5, 7, 3, 5, 6, 5, 2, 6]), (4, [0, 5, 0, 2, 6, 0, 1, 0, 5, 1]),
    (5, [0, 7, 2, 7, 4, 7, 1, 5, 7, 2, 1]), (4, [0, 3, 0, 5, 0, 2, 6, 0, 3, 2]),
    (6, [0, 2, 5, 4, 1, 5, 6, 5, 0, 5, 2, 5]), (7, [0, 2, 5, 4, 1, 5, 6, 5, 0, 5, 2, 5, 7]),
    (1, [0, 3, 5, 1, 3, 5, 4]), (3, [0, 2, 6, 0, 2, 1, 6, 2, 3])],
   [(8, [0, 5, 0, 2, 6, 0, 5, 4, 1, 5, 6, 5, 0, 5, 2, 5]),
    (3, [0, 4, 6, 3, 2, 7, 3, 4, 3, 6, 3]), (6, [0, 4, 5, 4, 7, 4, 1, 4, 6, 2, 4, 5, 4, 1]),
    (5, [0, 4, 6, 1, 0, 5, 1, 2, 1, 4, 1, 6, 1])], [], [], [], [], [], [], [], [], [],
   [
    (11, [0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2, 6, 0, 1, 0, 5, 1, 2, 1, 4, 1, 6, 1, 3, 7, 1, 0, 7, 4,
      0, 1, 0, 3, 0, 5, 0, 2, 6, 0]),
    (11, [0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2, 6, 0, 3, 2, 7, 3, 4, 3, 6, 3, 0, 3, 5, 1, 3, 0, 7, 4,
      0, 1, 0, 3, 0, 5, 0, 2, 6, 0]),
    (11, [0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2, 6, 0, 5, 4, 1, 5, 6, 5, 0, 5, 2, 5, 7, 3, 5, 0, 7, 4,
      0, 1, 0, 3, 0, 5, 0, 2, 6, 0])],
   [
    (11, [0, 4, 3, 0, 4, 5, 4, 7, 4, 1, 4, 6, 2, 4, 5, 4, 1, 5, 6, 5, 0, 5, 2, 5, 7, 3, 5, 4, 3,
      0, 4, 5, 4, 7, 4, 1, 4, 6, 2, 4, 7]),
    (10, [0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2, 6, 0, 1, 0, 5, 1, 2, 1, 4, 1, 6, 1, 3, 7, 1, 0, 7, 4,
      0, 1, 0, 3, 0, 5, 0, 2, 6, 0, 3]),
    (11, [0, 7, 6, 3, 7, 0, 7, 2, 7, 4, 7, 1, 5, 7, 2, 1, 6, 2, 3, 2, 5, 2, 7, 2, 4, 0, 2, 7, 6,
      3, 7, 0, 7, 2, 7, 4, 7, 1, 5, 7, 4]),
    (11, [0, 5, 4, 1, 5, 6, 5, 0, 5, 2, 5, 7, 3, 5, 2, 1, 6, 2, 3, 2, 5, 2, 7, 2, 4, 0, 2, 5, 4,
      1, 5, 6, 5, 0, 5, 2, 5, 7, 3, 5, 7]),
    (11, [0, 2, 1, 6, 2, 3, 2, 5, 2, 7, 2, 4, 0, 2, 3, 2, 7, 3, 4, 3, 6, 3, 0, 3, 5, 1, 3, 2, 1,
      6, 2, 3, 2, 5, 2, 7, 2, 4, 0, 2, 7]),
    (10, [0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2, 6, 0, 1, 0, 5, 1, 2, 1, 4, 1, 6, 1, 3, 7, 1, 0, 7, 4,
      0, 1, 0, 3, 0, 5, 0, 2, 6, 0, 5])],
   [
    (10, [0, 2, 1, 0, 5, 1, 2, 1, 4, 1, 6, 1, 3, 7, 1, 4, 3, 0, 4, 5, 4, 7, 4, 1, 4, 6, 2, 4, 1,
      0, 5, 1, 2, 1, 4, 1, 6, 1, 3, 7, 1, 6]),
    (10, [0, 2, 7, 6, 3, 7, 0, 7, 2, 7, 4, 7, 1, 5, 7, 4, 3, 0, 4, 5, 4, 7, 4, 1, 4, 6, 2, 4, 7,
      6, 3, 7, 0, 7, 2, 7, 4, 7, 1, 5, 7, 1]),
    (9, [0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2, 6, 0, 1, 0, 5, 1, 2, 1, 4, 1, 6, 1, 3, 7, 1, 0, 7, 4,
      0, 1, 0, 3, 0, 5, 0, 2, 6, 0, 5, 4])], [], [], [], [], [], [], [],
   [
    (16, [0, 2, 1, 6, 2, 3, 2, 5, 2, 7, 2, 4, 0, 2, 6, 5, 2, 6, 7, 6, 1, 6, 3, 6, 0, 4, 6, 5, 4,
      1, 5, 6, 5, 0, 5, 2, 5, 7, 3, 5, 2, 1, 6, 2, 3, 2, 5, 2, 7, 2, 4, 0, 2, 6, 5, 2, 6, 7, 6,
      1, 6, 3, 6, 0]),
    (16, [0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2, 6, 0, 4, 3, 0, 4, 5, 4, 7, 4, 1, 4, 6, 2, 4, 3, 2, 7,
      3, 4, 3, 6, 3, 0, 3, 5, 1, 3, 0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2, 6, 0, 4, 3, 0, 4, 5, 4, 7,
      4, 1, 4, 6, 2]),
    (16, [0, 5, 1, 2, 1, 4, 1, 6, 1, 3, 7, 1, 5, 4, 1, 5, 6, 5, 0, 5, 2, 5, 7, 3, 5, 4, 3, 0, 4,
      5, 4, 7, 4, 1, 4, 6, 2, 4, 1, 0, 5, 1, 2, 1, 4, 1, 6, 1, 3, 7, 1, 5, 4, 1, 5, 6, 5, 0, 5,
      2, 5, 7, 3, 5]),
    (15, [0, 4, 5, 4, 7, 4, 1, 4, 6, 2, 4, 0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2, 6, 0, 7, 6, 3, 7, 0,
      7, 2, 7, 4, 7, 1, 5, 7, 4, 3, 0, 4, 5, 4, 7, 4, 1, 4, 6, 2, 4, 0, 7, 4, 0, 1, 0, 3, 0, 5,
      0, 2, 6, 0]),
    (16, [0, 4, 5, 4, 7, 4, 1, 4, 6, 2, 4, 0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2, 6, 0, 7, 6, 3, 7, 0,
      7, 2, 7, 4, 7, 1, 5, 7, 4, 3, 0, 4, 5, 4, 7, 4, 1, 4, 6, 2, 4, 0, 7, 4, 0, 1, 0, 3, 0, 5,
      0, 2, 6, 0, 1]),
    (16, [0, 3, 2, 7, 3, 4, 3, 6, 3, 0, 3, 5, 1, 3, 5, 4, 1, 5, 6, 5, 0, 5, 2, 5, 7, 3, 5, 1, 0,
      5, 1, 2, 1, 4, 1, 6, 1, 3, 7, 1, 3, 2, 7, 3, 4, 3, 6, 3, 0, 3, 5, 1, 3, 5, 4, 1, 5, 6, 5,
      0, 5, 2, 5, 7]),
    (16, [0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2, 6, 0, 2, 1, 6, 2, 3, 2, 5, 2, 7, 2, 4, 0, 2, 6, 5, 2,
      6, 7, 6, 1, 6, 3, 6, 0, 4, 6, 0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2, 6, 0, 2, 1, 6, 2, 3, 2, 5,
      2, 7, 2, 4, 0]),
    (16, [0, 5, 1, 2, 1, 4, 1, 6, 1, 3, 7, 1, 3, 2, 7, 3, 4, 3, 6, 3, 0, 3, 5, 1, 3, 7, 6, 3, 7,
      0, 7, 2, 7, 4, 7, 1, 5, 7, 1, 0, 5, 1, 2, 1, 4, 1, 6, 1, 3, 7, 1, 3, 2, 7, 3, 4, 3, 6, 3,
      0, 3, 5, 1, 3]),
    (16, [0, 4, 5, 4, 7, 4, 1, 4, 6, 2, 4, 6, 5, 2, 6, 7, 6, 1, 6, 3, 6, 0, 4, 6, 2, 1, 6, 2, 3,
      2, 5, 2, 7, 2, 4, 0, 2, 4, 3, 0, 4, 5, 4, 7, 4, 1, 4, 6, 2, 4, 6, 5, 2, 6, 7, 6, 1, 6, 3,
      6, 0, 4, 6, 5])],
   [
    (16, [0, 2, 4, 3, 0, 4, 5, 4, 7, 4, 1, 4, 6, 2, 4, 0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2, 6, 0, 7,
      6, 3, 7, 0, 7, 2, 7, 4, 7, 1, 5, 7, 4, 3, 0, 4, 5, 4, 7, 4, 1, 4, 6, 2, 4, 0, 7, 4, 0, 1,
      0, 3, 0, 5, 0, 2, 6]),
    (15, [0, 2, 1, 6, 2, 3, 2, 5, 2, 7, 2, 4, 0, 2, 6, 5, 2, 6, 7, 6, 1, 6, 3, 6, 0, 4, 6, 5, 4,
      1, 5, 6, 5, 0, 5, 2, 5, 7, 3, 5, 2, 1, 6, 2, 3, 2, 5, 2, 7, 2, 4, 0, 2, 6, 5, 2, 6, 7, 6,
      1, 6, 3, 6, 0, 4]),
    (15, [0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2, 6, 0, 4, 3, 0, 4, 5, 4, 7, 4, 1, 4, 6, 2, 4, 3, 2, 7,
      3, 4, 3, 6, 3, 0, 3, 5, 1, 3, 0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2, 6, 0, 4, 3, 0, 4, 5, 4, 7,
      4, 1, 4, 6, 2, 4]),
    (15, [0, 5, 1, 2, 1, 4, 1, 6, 1, 3, 7, 1, 5, 4, 1, 5, 6, 5, 0, 5, 2, 5, 7, 3, 5, 4, 3, 0, 4,
      5, 4, 7, 4, 1, 4, 6, 2, 4, 1, 0, 5, 1, 2, 1, 4, 1, 6, 1, 3, 7, 1, 5, 4, 1, 5, 6, 5, 0, 5,
      2, 5, 7, 3, 5, 6]),
    (15, [0, 3, 2, 7, 3, 4, 3, 6, 3, 0, 3, 5, 1, 3, 5, 4, 1, 5, 6, 5, 0, 5, 2, 5, 7, 3, 5, 1, 0,
      5, 1, 2, 1, 4, 1, 6, 1, 3, 7, 1, 3, 2, 7, 3, 4, 3, 6, 3, 0, 3, 5, 1, 3, 5, 4, 1, 5, 6, 5,
      0, 5, 2, 5, 7, 3]),
    (16, [0, 3, 2, 7, 3, 4, 3, 6, 3, 0, 3, 5, 1, 3, 5, 4, 1, 5, 6, 5, 0, 5, 2, 5, 7, 3, 5, 1, 0,
      5, 1, 2, 1, 4, 1, 6, 1, 3, 7, 1, 3, 2, 7, 3, 4, 3, 6, 3, 0, 3, 5, 1, 3, 5, 4, 1, 5, 6, 5,
      0, 5, 2, 5, 7, 3, 5]),
    (14, [0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2, 6, 0, 2, 1, 6, 2, 3, 2, 5, 2, 7, 2, 4, 0, 2, 6, 5, 2,
      6, 7, 6, 1, 6, 3, 6, 0, 4, 6, 0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2, 6, 0, 2, 1, 6, 2, 3, 2, 5,
      2, 7, 2, 4, 0]),
    (15, [0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2, 6, 0, 2, 1, 6, 2, 3, 2, 5, 2, 7, 2, 4, 0, 2, 6, 5, 2,
      6, 7, 6, 1, 6, 3, 6, 0, 4, 6, 0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2, 6, 0, 2, 1, 6, 2, 3, 2, 5,
      2, 7, 2, 4, 0, 2]),
    (15, [0, 5, 1, 2, 1, 4, 1, 6, 1, 3, 7, 1, 3, 2, 7, 3, 4, 3, 6, 3, 0, 3, 5, 1, 3, 7, 6, 3, 7,
      0, 7, 2, 7, 4, 7, 1, 5, 7, 1, 0, 5, 1, 2, 1, 4, 1, 6, 1, 3, 7, 1, 3, 2, 7, 3, 4, 3, 6, 3,
      0, 3, 5, 1, 3, 2])]]

private def lvl1LargeBkts : List (List (ℕ × List ℕ)) :=
  [[
    (14, [0, 2, 1, 6, 2, 3, 2, 5, 2, 7, 2, 4, 0, 2, 6, 5, 2, 6, 7, 6, 1, 6, 3, 6, 0, 4, 6, 5, 4,
      1, 5, 6, 5, 0, 5, 2, 5, 7, 3, 5, 2, 1, 6, 2, 3, 2, 5, 2, 7, 2, 4, 0, 2, 6, 5, 2, 6, 7, 6,
      1, 6, 3, 6, 0, 4, 6]),
    (14, [0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2, 6, 0, 4, 3, 0, 4, 5, 4, 7, 4, 1, 4, 6, 2, 4, 3, 2, 7,
      3, 4, 3, 6, 3, 0, 3, 5, 1, 3, 0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2, 6, 0, 4, 3, 0, 4, 5, 4, 7,
      4, 1, 4, 6, 2, 4, 5]),
    (14, [0, 3, 2, 7, 3, 4, 3, 6, 3, 0, 3, 5, 1, 3, 5, 4, 1, 5, 6, 5, 0, 5, 2, 5, 7, 3, 5, 1, 0,
      5, 1, 2, 1, 4, 1, 6, 1, 3, 7, 1, 3, 2, 7, 3, 4, 3, 6, 3, 0, 3, 5, 1, 3, 5, 4, 1, 5, 6, 5,
      0, 5, 2, 5, 7, 3, 5]),
    (14, [0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2, 6, 0, 2, 1, 6, 2, 3, 2, 5, 2, 7, 2, 4, 0, 2, 6, 5, 2,
      6, 7, 6, 1, 6, 3, 6, 0, 4, 6, 0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2, 6, 0, 2, 1, 6, 2, 3, 2, 5,
      2, 7, 2, 4, 0, 2, 1])],
   [
    (13, [0, 2, 1, 6, 2, 3, 2, 5, 2, 7, 2, 4, 0, 2, 6, 5, 2, 6, 7, 6, 1, 6, 3, 6, 0, 4, 6, 5, 4,
      1, 5, 6, 5, 0, 5, 2, 5, 7, 3, 5, 2, 1, 6, 2, 3, 2, 5, 2, 7, 2, 4, 0, 2, 6, 5, 2, 6, 7, 6,
      1, 6, 3, 6, 0, 4, 6, 7]),
    (13, [0, 3, 2, 7, 3, 4, 3, 6, 3, 0, 3, 5, 1, 3, 5, 4, 1, 5, 6, 5, 0, 5, 2, 5, 7, 3, 5, 1, 0,
      5, 1, 2, 1, 4, 1, 6, 1, 3, 7, 1, 3, 2, 7, 3, 4, 3, 6, 3, 0, 3, 5, 1, 3, 5, 4, 1, 5, 6, 5,
      0, 5, 2, 5, 7, 3, 5, 4])],
   [
    (11, [0, 2, 1, 6, 2, 3, 2, 5, 2, 7, 2, 4, 0, 2, 6, 5, 2, 6, 7, 6, 1, 6, 3, 6, 0, 4, 6, 5, 4,
      1, 5, 6, 5, 0, 5, 2, 5, 7, 3, 5, 2, 1, 6, 2, 3, 2, 5, 2, 7, 2, 4, 0, 2, 6, 5, 2, 6, 7, 6,
      1, 6, 3, 6, 0, 4, 6, 7]),
    (11, [0, 3, 2, 7, 3, 4, 3, 6, 3, 0, 3, 5, 1, 3, 5, 4, 1, 5, 6, 5, 0, 5, 2, 5, 7, 3, 5, 1, 0,
      5, 1, 2, 1, 4, 1, 6, 1, 3, 7, 1, 3, 2, 7, 3, 4, 3, 6, 3, 0, 3, 5, 1, 3, 5, 4, 1, 5, 6, 5,
      0, 5, 2, 5, 7, 3, 5, 4])], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
   [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
   [], [], [], [], [], [], [], [], [], [], [], []]

private def smallTbl : List ℕ :=
  [1, 1, 2, 2, 3, 3, 3, 4, 4, 5, 5, 5, 6, 6, 7, 7, 7, 8, 8, 9, 9, 9, 10, 10]

private def lvl1SmallTbl : List ℕ :=
  [8, 8, 9, 9, 10, 10, 10, 11, 11, 12, 12, 12, 13, 13, 14, 14, 14, 15, 15, 16, 16, 16, 17, 17]

private def lvl2Tbl : List ℕ := [8, 9, 9, 10, 10, 10, 11]

private def posZeroTbl : List ℕ :=
  [0, 9, 9, 10, 10, 10, 11, 11, 12, 12, 12, 13, 13, 14, 14, 15, 15, 15, 16, 16, 17, 17, 17, 18,
   18, 19, 19, 19, 20, 20, 21, 21, 21, 22, 22, 23, 23, 23, 24, 24, 25, 25, 25, 26, 26, 27, 27,
   27, 28, 28, 29, 29, 29, 30, 30, 31, 31, 31, 32, 32, 33, 33, 33, 34, 34, 35, 35, 35, 36, 36,
   37, 37, 37, 38, 38, 39, 39, 39]

private def len25Tbl : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18]

private def flattenBkts (l₀ : ℕ) : List (List (ℕ × List ℕ)) → List (ℕ × ℕ × List ℕ)
  | [] => []
  | bkt :: bkts => bkt.map (fun p ↦ (l₀, p.1, p.2)) ++ flattenBkts (l₀ + 1) bkts

private lemma mem_flattenBkts {l₀ : ℕ} {bkts : List (List (ℕ × List ℕ))} {j y : ℕ} {se : List ℕ}
    (hj : j < bkts.length) (hm : (y, se) ∈ (bkts.drop j).headD []) :
    (l₀ + j, y, se) ∈ flattenBkts l₀ bkts := by
  induction bkts generalizing l₀ j with
  | nil => simp at hj
  | cons bkt rest ih =>
    simp only [flattenBkts, List.mem_append]
    rcases j with _ | j'
    · left
      simp only [List.drop_zero, List.headD_cons] at hm
      rw [Nat.add_zero, List.mem_map]
      exact ⟨(y, se), hm, rfl⟩
    · right
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
      simp only [List.drop_succ_cons] at hm
      simpa only [show l₀ + 1 + j' = l₀ + (j' + 1) by omega] using ih (l₀ := l₀ + 1) hj hm

private def lvl2Cands : List (ℕ × ℕ × List ℕ) := flattenBkts 1 lvl2Bkts
private def lvl1SmallCands : List (ℕ × ℕ × List ℕ) := flattenBkts 1 lvl1SmallBkts
private def lvl1LargeCands : List (ℕ × ℕ × List ℕ) := flattenBkts 25 lvl1LargeBkts

private lemma chk_small_0 : checkSmallWords smallTbl (f7Words.take 22) = true := rfl
private lemma chk_small_1 : checkSmallWords smallTbl (f7Words.drop 22) = true := rfl

private lemma chk_small_all : checkSmallWords smallTbl f7Words = true := by
  rw [← List.take_append_drop 22 f7Words]
  exact checkSmallWords_append chk_small_0 chk_small_1

private lemma chk_lvl1s_0 :
    checkPreWordsBucket lvl1SmallBkts lvl1SmallTbl (f7Words.take 15) = true := rfl
private lemma chk_lvl1s_1 :
    checkPreWordsBucket lvl1SmallBkts lvl1SmallTbl ((f7Words.drop 15).take 15) = true := rfl
private lemma chk_lvl1s_2 :
    checkPreWordsBucket lvl1SmallBkts lvl1SmallTbl (f7Words.drop 30) = true := rfl

private lemma chk_lvl1s_all :
    checkPreWordsBucket lvl1SmallBkts lvl1SmallTbl f7Words = true := by
  rw [← List.take_append_drop 15 f7Words]
  refine checkPreWordsBucket_append chk_lvl1s_0 ?_
  rw [← List.take_append_drop 15 (f7Words.drop 15), List.drop_drop]
  exact checkPreWordsBucket_append chk_lvl1s_1 chk_lvl1s_2

private lemma chk_lvl2_0 : checkPreWordsBucket lvl2Bkts lvl2Tbl (f7Words.take 22) = true := rfl
private lemma chk_lvl2_1 : checkPreWordsBucket lvl2Bkts lvl2Tbl (f7Words.drop 22) = true := rfl

private lemma chk_lvl2_all : checkPreWordsBucket lvl2Bkts lvl2Tbl f7Words = true := by
  rw [← List.take_append_drop 22 f7Words]
  exact checkPreWordsBucket_append chk_lvl2_0 chk_lvl2_1

private lemma chk_exp_0 : checkExtExpandBucket lvl1LargeBkts (lvl2Cands.take 23) = true := rfl
private lemma chk_exp_1 :
    checkExtExpandBucket lvl1LargeBkts ((lvl2Cands.drop 23).take 23) = true := rfl
private lemma chk_exp_2 :
    checkExtExpandBucket lvl1LargeBkts ((lvl2Cands.drop 46).take 23) = true := rfl
private lemma chk_exp_3 :
    checkExtExpandBucket lvl1LargeBkts (lvl2Cands.drop 69) = true := rfl

private lemma chk_exp_all : checkExtExpandBucket lvl1LargeBkts lvl2Cands = true := by
  rw [← List.take_append_drop 23 lvl2Cands]
  refine checkExtExpandBucket_append chk_exp_0 ?_
  rw [← List.take_append_drop 23 (lvl2Cands.drop 23), List.drop_drop]
  refine checkExtExpandBucket_append chk_exp_1 ?_
  rw [← List.take_append_drop 23 (lvl2Cands.drop 46), List.drop_drop]
  exact checkExtExpandBucket_append chk_exp_2 chk_exp_3

private lemma chk_term_s0 : checkExtExpandNoHit (lvl1SmallCands.take 24) = true := rfl
private lemma chk_term_s1 :
    checkExtExpandNoHit ((lvl1SmallCands.drop 24).take 24) = true := rfl
private lemma chk_term_s2 :
    checkExtExpandNoHit ((lvl1SmallCands.drop 48).take 24) = true := rfl
private lemma chk_term_s3 :
    checkExtExpandNoHit ((lvl1SmallCands.drop 72).take 24) = true := rfl
private lemma chk_term_s4 : checkExtExpandNoHit (lvl1SmallCands.drop 96) = true := rfl
private lemma chk_term_large : checkExtExpandNoHit lvl1LargeCands = true := rfl

private lemma chk_term_small_all : checkExtExpandNoHit lvl1SmallCands = true := by
  rw [← List.take_append_drop 24 lvl1SmallCands]
  refine checkExtExpandNoHit_append chk_term_s0 ?_
  rw [← List.take_append_drop 24 (lvl1SmallCands.drop 24), List.drop_drop]
  refine checkExtExpandNoHit_append chk_term_s1 ?_
  rw [← List.take_append_drop 24 (lvl1SmallCands.drop 48), List.drop_drop]
  refine checkExtExpandNoHit_append chk_term_s2 ?_
  rw [← List.take_append_drop 24 (lvl1SmallCands.drop 72), List.drop_drop]
  exact checkExtExpandNoHit_append chk_term_s3 chk_term_s4

private def pref16Fin : List (Fin 8) := [0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2, 6, 0, 7, 6, 3]

private lemma infPrefix_crWord_16 : List.infPrefix crWord 16 = pref16Fin := by
  have h26 : List.infPrefix crWord 26 = List.subst crSubst [0, 7] := by
    rw [show (26 : ℕ) = 13 * 2 from rfl, ← subst_crSubst_infPrefix 2]
    have h2 : List.infPrefix crWord 2 = (List.infPrefix crWord 11).take 2 := by
      rw [List.infPrefix_take]; rfl
    rw [h2, crWord_prefix_eleven]
    rfl
  have h16 : List.infPrefix crWord 16 = (List.infPrefix crWord 26).take 16 := by
    rw [List.infPrefix_take]; rfl
  rw [h16, h26]
  decide

private lemma chk_pos_zero :
    checkSmallSPtr posZeroTbl (prefPacked 0 (substNat (toNatWord pref16Fin))) 1 = true := rfl

private lemma chk_len25_s13 :
    checkSmallSPtr len25Tbl (prefPacked 0 (substNat (toNatWord crZero))) 13 = true := rfl

end Certificates

/-! ### 2. Structural Window Coverage and Preimage Elimination -/

section PreimageElimination

private lemma smallTbl_spec :
    smallTbl.length = 24 ∧
      ∀ (l : ℕ) (hl1 : 1 ≤ l) (hl24 : l ≤ 24) (y : ℕ),
        350 * y < 141 * l →
        y < smallTbl[l - 1]'(by
          have : smallTbl.length = 24 := rfl
          omega) := by
  refine ⟨rfl, fun l hl1 hl24 y hy ↦ ?_⟩
  have hidx : l - 1 < 24 := by omega
  have htbl : ∀ i : Fin 24, (141 * (i.1 + 1) - 1) / 350 + 1 = smallTbl[i.1]'(by
      have : smallTbl.length = 24 := rfl
      exact i.isLt) := by decide
  have hy_le : y ≤ (141 * l - 1) / 350 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 350)).mpr (by omega)
  have heq := htbl ⟨l - 1, hidx⟩
  simp only [show l - 1 + 1 = l by omega] at heq
  omega

private lemma lvl1SmallTbl_spec :
    lvl1SmallTbl.length = 24 ∧
      ∀ (l : ℕ) (hl1 : 1 ≤ l) (hl24 : l ≤ 24) (y : ℕ),
        350 * y ≤ 141 * l + 2459 →
        y < lvl1SmallTbl[l - 1]'(by
          have : lvl1SmallTbl.length = 24 := rfl
          omega) := by
  refine ⟨rfl, fun l hl1 hl24 y hy ↦ ?_⟩
  have hidx : l - 1 < 24 := by omega
  have htbl : ∀ i : Fin 24, (141 * (i.1 + 1) + 2459) / 350 + 1 = lvl1SmallTbl[i.1]'(by
      have : lvl1SmallTbl.length = 24 := rfl
      exact i.isLt) := by decide
  have hy_le : y ≤ (141 * l + 2459) / 350 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 350)).mpr (by omega)
  have heq := htbl ⟨l - 1, hidx⟩
  simp only [show l - 1 + 1 = l by omega] at heq
  omega

private lemma lvl2Tbl_spec :
    lvl2Tbl.length = 7 ∧
      ∀ (l : ℕ) (hl1 : 1 ≤ l) (hl7 : l ≤ 7) (y : ℕ),
        350 * y ≤ 141 * l + 2648 →
        y < lvl2Tbl[l - 1]'(by
          have : lvl2Tbl.length = 7 := rfl
          omega) := by
  refine ⟨rfl, fun l hl1 hl7 y hy ↦ ?_⟩
  have hidx : l - 1 < 7 := by omega
  have htbl : ∀ i : Fin 7, (141 * (i.1 + 1) + 2648) / 350 + 1 = lvl2Tbl[i.1]'(by
      have : lvl2Tbl.length = 7 := rfl
      exact i.isLt) := by decide
  have hy_le : y ≤ (141 * l + 2648) / 350 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 350)).mpr (by omega)
  have heq := htbl ⟨l - 1, hidx⟩
  simp only [show l - 1 + 1 = l by omega] at heq
  omega

private lemma posZeroTbl_spec :
    posZeroTbl.length = 78 ∧
      ∀ (l : ℕ) (hl2 : 2 ≤ l) (hl78 : l ≤ 78) (y : ℕ),
        350 * y ≤ 141 * l + 2648 →
        y < posZeroTbl[l - 1]'(by
          have : posZeroTbl.length = 78 := rfl
          omega) := by
  refine ⟨rfl, fun l hl2 hl78 y hy ↦ ?_⟩
  have hidx : l - 1 < 78 := by omega
  have htbl : ∀ i : Fin 78, 1 ≤ i.1 →
      (141 * (i.1 + 1) + 2648) / 350 + 1 = posZeroTbl[i.1]'(by
        have : posZeroTbl.length = 78 := rfl
        exact i.isLt) := by decide
  have hy_le : y ≤ (141 * l + 2648) / 350 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 350)).mpr (by omega)
  have h1 : 1 ≤ l - 1 := by omega
  have heq := htbl ⟨l - 1, hidx⟩ h1
  simp only [show l - 1 + 1 = l by omega] at heq
  omega

/-- Every slice `List.infSlice crWord S L` with `L ≤ 79` occurs at offset `S % 13 < 13` inside
`List.subst crSubst w` for a shift-equivalent `w` with `toNatWord w ∈ f7Words`. -/
private lemma exists_f7Word_covering_slice (S : ℕ) {L : ℕ} (hL : L ≤ 79) :
    ∃ (w : List (Fin 8)) (k : ℕ),
      toNatWord w ∈ f7Words ∧
      w.length = 7 ∧
      ((List.subst crSubst w).drop (S % 13)).take L =
        sigmaWord^[k] (List.infSlice crWord S L) := by
  set q := S / 13
  set r := S % 13
  have hqr : 13 * q + r = S := by rw [Nat.mul_comm]; exact Nat.div_add_mod' S 13
  have hr_lt : r < 13 := Nat.mod_lt S (by decide)
  let v := List.infSlice crWord q 7
  have hv_fac : List.IsFactorOfInf v crWord := List.isFactorOfInf_infSlice crWord q 7
  have hv_len : v.length = 7 := List.length_infSlice crWord q 7
  obtain ⟨w, hsh, hw_mem⟩ := mem_f7Words_of_length_seven hv_fac hv_len
  have hw_len : w.length = 7 := hsh.symm.length_eq.trans hv_len
  rcases hsh.symm with ⟨k, hk⟩
  refine ⟨w, k, hw_mem, hw_len, ?_⟩
  rw [hk, subst_crSubst_sigmaWord_iter, sigmaWord_iter_map, sigmaWord_iter_map,
    ← List.map_drop, ← List.map_take]
  congr 1
  rw [subst_crSubst_infSlice, List.infSlice_drop, List.infSlice_take,
    Nat.min_eq_left (by omega), hqr]

/-- Case `1 ≤ |X_1| ≤ 24`: no Abelian occurrence in `crWord` has `350 * |Y| < 141 * |X_1|`. -/
private lemma not_isAnagram_small_crWord {S : ℕ} {X₁ Y X₂ : List (Fin 8)}
    (hS : List.infSlice crWord S (X₁.length + Y.length + X₂.length) = X₁ ++ Y ++ X₂)
    (hX₁_pos : 1 ≤ X₁.length) (hX₁_le : X₁.length ≤ 24)
    (hY : 350 * Y.length < 141 * X₁.length) :
    ¬ X₁.IsAnagram X₂ := by
  intro hAna
  have hX₂_len : X₂.length = X₁.length := hAna.length_eq.symm
  have hL_le : X₁.length + Y.length + X₂.length ≤ 79 := by omega
  obtain ⟨w, k, hw_mem, _, hcov⟩ := exists_f7Word_covering_slice S hL_le
  rw [hS, sigmaWord_iter_append, sigmaWord_iter_append] at hcov
  have hlen1 : (sigmaWord^[k] X₁).length = X₁.length := sigmaWord_iter_length k X₁
  have hlenY : (sigmaWord^[k] Y).length = Y.length := sigmaWord_iter_length k Y
  have hlen2 : (sigmaWord^[k] X₂).length = X₂.length := sigmaWord_iter_length k X₂
  have hcov' : ((List.subst crSubst w).drop (S % 13)).take
      ((sigmaWord^[k] X₁).length + (sigmaWord^[k] Y).length + (sigmaWord^[k] X₂).length) =
      sigmaWord^[k] X₁ ++ sigmaWord^[k] Y ++ sigmaWord^[k] X₂ := by
    rwa [hlen1, hlenY, hlen2]
  have hy_tbl := smallTbl_spec.2 (sigmaWord^[k] X₁).length (by omega) (by omega)
    (sigmaWord^[k] Y).length (by omega)
  exact not_isAnagram_of_checkSmallWords chk_small_all hw_mem
    (Nat.mod_lt S (by decide)) hcov' (by omega) (by rw [smallTbl_spec.1]; omega) hy_tbl
    ((sigmaWord_iter_isAnagram_iff (n := k)).mpr hAna)

/-- At `startIdx = 0`, any Abelian slice pair `(0, l, y)` in `crWord` with `1 ≤ l ≤ 78` and
`350 * y ≤ 141 * l + 2648` must satisfy `l = 1`. -/
private lemma eq_one_of_startIdx_zero {l y : ℕ} (hl1 : 1 ≤ l) (hl78 : l ≤ 78)
    (hy : 350 * y ≤ 141 * l + 2648)
    (hAna : (List.infSlice crWord 0 l).IsAnagram (List.infSlice crWord (l + y) l)) :
    l = 1 := by
  by_contra hne
  have hl2 : 2 ≤ l := by omega
  let X₁ := List.infSlice crWord 0 l
  let Y := List.infSlice crWord l y
  let X₂ := List.infSlice crWord (l + y) l
  have hsl_inf : X₁ ++ Y ++ X₂ = List.infSlice crWord 0 (l + y + l) := by
    rw [show l + y + l = (l + y) + l by omega, List.infSlice_add crWord 0 (l + y) l,
      Nat.zero_add, List.infSlice_add crWord 0 l y, Nat.zero_add]
  have htot_le : l + y + l ≤ 208 := by omega
  have hpref208 : List.subst crSubst pref16Fin = List.infPrefix crWord 208 := by
    rw [← infPrefix_crWord_16, subst_crSubst_infPrefix]
  have hsl : ((List.subst crSubst pref16Fin).drop 0).take (X₁.length + Y.length + X₂.length) =
      X₁ ++ Y ++ X₂ := by
    rw [hpref208, List.drop_zero, List.infPrefix_take]
    simp only [X₁, Y, X₂, List.length_infSlice, Nat.min_eq_left htot_le,
      ← List.infSlice_zero_left]
    exact hsl_inf.symm
  have hX₁_len : X₁.length = l := List.length_infSlice crWord 0 l
  have hY_len : Y.length = y := List.length_infSlice crWord l y
  have hy_tbl := posZeroTbl_spec.2 X₁.length (by omega) (by omega) Y.length (by omega)
  exact not_isAnagram_of_checkSmallSPtr chk_pos_zero (by decide : 0 < 1) hsl
    (by omega) (by rw [posZeroTbl_spec.1]; omega) hy_tbl hAna

/-- On `S < 13`, `crWord` has no Abelian occurrence with `|X_1| = 25` and `350 * |Y| ≤ 5984`. -/
private lemma not_isAnagram_len25_s_lt_13 {S : ℕ} (hS_lt : S < 13) {X₁ Y X₂ : List (Fin 8)}
    (hS : List.infSlice crWord S (X₁.length + Y.length + X₂.length) = X₁ ++ Y ++ X₂)
    (hX₁_25 : X₁.length = 25) (hY : 350 * Y.length ≤ 141 * 25 + 2459) :
    ¬ X₁.IsAnagram X₂ := by
  intro hAna
  have hY_lt18 : Y.length < 18 := by omega
  have hX₂_25 : X₂.length = 25 := hAna.length_eq.symm.trans hX₁_25
  have htot_le : S + (X₁.length + Y.length + X₂.length) ≤ 169 := by omega
  have hpref169 : List.subst crSubst crZero = List.infPrefix crWord 169 := by
    have h13 : List.infPrefix crWord 13 = crZero := by
      rw [show (13 : ℕ) = 13 ^ 1 from rfl, ← crIter_eq_infPrefix 1, crIter_succ, crIter_zero,
        List.subst_singleton, crSubst_zero]
    rw [← h13, subst_crSubst_infPrefix]
  have hsl : ((List.subst crSubst crZero).drop S).take (X₁.length + Y.length + X₂.length) =
      X₁ ++ Y ++ X₂ := by
    rw [hpref169, List.infPrefix_drop, List.infSlice_take, Nat.min_eq_left (by omega)]
    exact hS
  have htbl_24 : len25Tbl[24]'(by decide) = 18 := rfl
  exact not_isAnagram_of_checkSmallSPtr chk_len25_s13 hS_lt hsl
    (by omega) (by change X₁.length ≤ 25; omega)
    (by simpa only [hX₁_25, show 25 - 1 = 24 from rfl, htbl_24] using hY_lt18) hAna

/-- Every interior preimage `(startIdx, l, y)` (`1 ≤ startIdx`) with `1 ≤ l ≤ 24` and
`350 * y ≤ 141 * l + 2459` has its normalized `(2 * l + y + 2)` window in `lvl1SmallCands`. -/
private lemma mem_lvl1SmallCands_of_interior {startIdx l y : ℕ}
    (hst : 1 ≤ startIdx) (hl1 : 1 ≤ l) (hl24 : l ≤ 24) (hy : 350 * y ≤ 141 * l + 2459)
    (hAna : (List.infSlice crWord startIdx l).IsAnagram
      (List.infSlice crWord (startIdx + l + y) l)) :
    (l, y, toNatWord (normFinWord (List.infSlice crWord (startIdx - 1) (2 * l + y + 2)))) ∈
      lvl1SmallCands := by
  have hwin_le : 2 * l + y + 2 ≤ 79 := by omega
  obtain ⟨w, k, hw_mem, _, hcov⟩ := exists_f7Word_covering_slice (startIdx - 1) hwin_le
  set posExt := (startIdx - 1) % 13
  set fw := List.subst crSubst w
  have hpos : posExt < 13 := Nat.mod_lt _ (by decide)
  have hX₁_sub : ((fw.drop (posExt + 1)).take l) =
      sigmaWord^[k] (List.infSlice crWord startIdx l) := by
    have h := congrArg (fun t ↦ (t.drop 1).take l) hcov
    rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)] at h
    rw [h, sigmaWord_iter_map, sigmaWord_iter_map, ← List.map_drop, ← List.map_take,
      List.infSlice_drop, List.infSlice_take, Nat.min_eq_left (by omega),
      show startIdx - 1 + 1 = startIdx by omega]
  have hX₂_sub : ((fw.drop (posExt + 1 + l + y)).take l) =
      sigmaWord^[k] (List.infSlice crWord (startIdx + l + y) l) := by
    have h := congrArg (fun t ↦ (t.drop (1 + l + y)).take l) hcov
    rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)] at h
    rw [show posExt + (1 + l + y) = posExt + 1 + l + y by omega] at h
    rw [h, sigmaWord_iter_map, sigmaWord_iter_map, ← List.map_drop, ← List.map_take,
      List.infSlice_drop, List.infSlice_take, Nat.min_eq_left (by omega),
      show startIdx - 1 + (1 + l + y) = startIdx + l + y by omega]
  have hAna_fw : ((fw.drop (posExt + 1)).take l).IsAnagram
      ((fw.drop (posExt + 1 + l + y)).take l) := by
    rw [hX₁_sub, hX₂_sub]
    exact (sigmaWord_iter_isAnagram_iff (n := k)).mpr hAna
  have hy_tbl := lvl1SmallTbl_spec.2 l hl1 hl24 y hy
  have hmem_bkt := mem_bucket_of_checkPreWordsBucket chk_lvl1s_all hw_mem hpos hl1
    (by rw [lvl1SmallTbl_spec.1]; exact hl24) hy_tbl hAna_fw
  have hnorm_eq : normFinWord ((fw.drop posExt).take (2 * l + y + 2)) =
      normFinWord (List.infSlice crWord (startIdx - 1) (2 * l + y + 2)) := by
    rw [hcov]
    exact normFinWord_eq_of_shiftEquiv ⟨k, rfl⟩
  rw [hnorm_eq] at hmem_bkt
  have hjb : l - 1 < lvl1SmallBkts.length := by
    have : lvl1SmallBkts.length = 24 := rfl
    omega
  simpa only [lvl1SmallCands, show 1 + (l - 1) = l by omega] using
    mem_flattenBkts (l₀ := 1) hjb hmem_bkt

/-- Every interior Level-2 preimage `(startIdx₂, l₂, y₂)` (`1 ≤ startIdx₂`) with `1 ≤ l₂ ≤ 7` and
`350 * y₂ ≤ 141 * l₂ + 2648` belongs to `lvl2Cands`. -/
private lemma mem_lvl2Cands_of_interior {startIdx₂ l₂ y₂ : ℕ}
    (hst : 1 ≤ startIdx₂) (hl1 : 1 ≤ l₂) (hl7 : l₂ ≤ 7) (hy : 350 * y₂ ≤ 141 * l₂ + 2648)
    (hAna : (List.infSlice crWord startIdx₂ l₂).IsAnagram
      (List.infSlice crWord (startIdx₂ + l₂ + y₂) l₂)) :
    (l₂, y₂, toNatWord (normFinWord (List.infSlice crWord (startIdx₂ - 1) (2 * l₂ + y₂ + 2)))) ∈
      lvl2Cands := by
  have hwin_le : 2 * l₂ + y₂ + 2 ≤ 79 := by omega
  obtain ⟨w, k, hw_mem, _, hcov⟩ := exists_f7Word_covering_slice (startIdx₂ - 1) hwin_le
  set posExt := (startIdx₂ - 1) % 13
  set fw := List.subst crSubst w
  have hpos : posExt < 13 := Nat.mod_lt _ (by decide)
  have hX₁_sub : ((fw.drop (posExt + 1)).take l₂) =
      sigmaWord^[k] (List.infSlice crWord startIdx₂ l₂) := by
    have h := congrArg (fun t ↦ (t.drop 1).take l₂) hcov
    rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)] at h
    rw [h, sigmaWord_iter_map, sigmaWord_iter_map, ← List.map_drop, ← List.map_take,
      List.infSlice_drop, List.infSlice_take, Nat.min_eq_left (by omega),
      show startIdx₂ - 1 + 1 = startIdx₂ by omega]
  have hX₂_sub : ((fw.drop (posExt + 1 + l₂ + y₂)).take l₂) =
      sigmaWord^[k] (List.infSlice crWord (startIdx₂ + l₂ + y₂) l₂) := by
    have h := congrArg (fun t ↦ (t.drop (1 + l₂ + y₂)).take l₂) hcov
    rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)] at h
    rw [show posExt + (1 + l₂ + y₂) = posExt + 1 + l₂ + y₂ by omega] at h
    rw [h, sigmaWord_iter_map, sigmaWord_iter_map, ← List.map_drop, ← List.map_take,
      List.infSlice_drop, List.infSlice_take, Nat.min_eq_left (by omega),
      show startIdx₂ - 1 + (1 + l₂ + y₂) = startIdx₂ + l₂ + y₂ by omega]
  have hAna_fw : ((fw.drop (posExt + 1)).take l₂).IsAnagram
      ((fw.drop (posExt + 1 + l₂ + y₂)).take l₂) := by
    rw [hX₁_sub, hX₂_sub]
    exact (sigmaWord_iter_isAnagram_iff (n := k)).mpr hAna
  have hy_tbl := lvl2Tbl_spec.2 l₂ hl1 hl7 y₂ hy
  have hmem_bkt := mem_bucket_of_checkPreWordsBucket chk_lvl2_all hw_mem hpos hl1
    (by rw [lvl2Tbl_spec.1]; exact hl7) hy_tbl hAna_fw
  have hnorm_eq : normFinWord ((fw.drop posExt).take (2 * l₂ + y₂ + 2)) =
      normFinWord (List.infSlice crWord (startIdx₂ - 1) (2 * l₂ + y₂ + 2)) := by
    rw [hcov]
    exact normFinWord_eq_of_shiftEquiv ⟨k, rfl⟩
  rw [hnorm_eq] at hmem_bkt
  have hjb : l₂ - 1 < lvl2Bkts.length := by
    have : lvl2Bkts.length = 7 := rfl
    omega
  simpa only [lvl2Cands, show 1 + (l₂ - 1) = l₂ by omega] using
    mem_flattenBkts (l₀ := 1) hjb hmem_bkt

/-- Every interior Level-1 preimage `(startIdx₁, l₁, y₁)` (`1 ≤ startIdx₁`) with `25 ≤ l₁ ≤ 78` and
`350 * y₁ ≤ 141 * l₁ + 2459` belongs to `lvl1LargeCands`. -/
private lemma mem_lvl1LargeCands_of_interior {startIdx₁ l₁ y₁ : ℕ}
    (hst₁ : 1 ≤ startIdx₁) (hl25 : 25 ≤ l₁) (hl78 : l₁ ≤ 78) (hy₁ : 350 * y₁ ≤ 141 * l₁ + 2459)
    (hAna₁ : (List.infSlice crWord startIdx₁ l₁).IsAnagram
      (List.infSlice crWord (startIdx₁ + l₁ + y₁) l₁)) :
    (l₁, y₁, toNatWord (normFinWord (List.infSlice crWord (startIdx₁ - 1) (2 * l₁ + y₁ + 2)))) ∈
      lvl1LargeCands := by
  let x₁ := List.infSlice crWord startIdx₁ l₁
  let yy₁ := List.infSlice crWord (startIdx₁ + l₁) y₁
  let x₂ := List.infSlice crWord (startIdx₁ + l₁ + y₁) l₁
  have hS₁ : List.infSlice crWord startIdx₁ (x₁.length + yy₁.length + x₂.length) =
      x₁ ++ yy₁ ++ x₂ := by
    simp only [x₁, yy₁, x₂, List.length_infSlice]
    rw [List.infSlice_add, List.infSlice_add, ← Nat.add_assoc]
  have hx₁_len : x₁.length = l₁ := List.length_infSlice crWord startIdx₁ l₁
  have hyy₁_len : yy₁.length = y₁ := List.length_infSlice crWord (startIdx₁ + l₁) y₁
  have hx₂_len : x₂.length = l₁ := List.length_infSlice crWord (startIdx₁ + l₁ + y₁) l₁
  obtain ⟨st₂, l₂, y₂, hl₂_pos, hl₂_ub, hAna₂, h13_xy₂, h13_tot₂,
      hst₁_ub, hst₁_lb, he₁_lb, he₁_ub, hs₂_lb, hs₂_ub, he₂_ub⟩ :=
    exists_extended_preimage_crWord hS₁ hAna₁ (by omega)
  simp only [hx₁_len] at hl₂_ub he₁_lb he₁_ub
  simp only [hx₁_len, hyy₁_len] at h13_xy₂ hs₂_lb hs₂_ub
  simp only [hx₁_len, hyy₁_len, hx₂_len] at h13_tot₂ he₂_ub
  have hl₂_le7 : l₂ ≤ 7 := by
    have hdiv : (l₁ + 12) / 13 ≤ 90 / 13 := Nat.div_le_div_right (by omega)
    omega
  clear hl₂_ub
  have hy₂_ub : 350 * y₂ ≤ 141 * l₂ + 2648 := by
    have h1 : 841 * (13 * (l₂ + y₂)) ≤ 841 * (l₁ + y₁ + 24) :=
      Nat.mul_le_mul_left 841 h13_xy₂
    have h2 : 841 * (l₁ + y₁) ≤ 491 * (2 * l₁ + y₁) + 2459 := by omega
    have h3 : 491 * (l₁ + y₁ + l₁) ≤ 491 * (13 * (2 * l₂ + y₂) + 24) :=
      Nat.mul_le_mul_left 491 h13_tot₂
    have h4 : 13 * (350 * y₂) ≤ 13 * (141 * l₂) + 34427 := by linarith
    omega
  rcases Nat.eq_zero_or_pos st₂ with rfl | hst₂_pos
  · have hl₂_1 : l₂ = 1 := eq_one_of_startIdx_zero hl₂_pos (by omega : l₂ ≤ 78) hy₂_ub
      (by simpa only [Nat.zero_add] using hAna₂)
    rw [hl₂_1] at he₁_ub
    have hst₁_lt13 : startIdx₁ < 13 := by omega
    have hl₁_25 : x₁.length = 25 := by omega
    exact absurd hAna₁ (not_isAnagram_len25_s_lt_13 hst₁_lt13 hS₁ hl₁_25 (by omega))
  · have hbase_le : 13 * (st₂ - 1) + 1 ≤ startIdx₁ := hst₁_lb hst₂_pos
    set base := 13 * (st₂ - 1)
    set sLoc := startIdx₁ - base
    set e1Loc := startIdx₁ + l₁ - base
    set s2Loc := startIdx₁ + l₁ + y₁ - base
    have hst₂_add : st₂ - 1 + 1 = st₂ := Nat.sub_add_cancel hst₂_pos
    have h13_st : 13 * st₂ = base + 13 := by rw [← hst₂_add, Nat.mul_succ]
    have hbase_st1 : base + sLoc = startIdx₁ := Nat.add_sub_cancel' (by omega)
    have hbase_e1 : base + e1Loc = startIdx₁ + l₁ := Nat.add_sub_cancel' (by omega)
    have hbase_s2 : base + s2Loc = startIdx₁ + l₁ + y₁ := Nat.add_sub_cancel' (by omega)
    have hs1 : 1 ≤ sLoc := by omega
    have hs25 : sLoc ≤ 25 := by omega
    have he_25 : sLoc + 25 ≤ e1Loc := by omega
    have he_78 : e1Loc ≤ sLoc + 78 := by omega
    have he_lo : 13 * l₂ + 1 ≤ e1Loc := by
      have hmul : 13 * (st₂ + l₂) = base + 13 + 13 * l₂ := by rw [Nat.mul_add, h13_st]
      omega
    have he_hi : e1Loc ≤ 13 * l₂ + 25 := by
      have hmul : 13 * (st₂ + l₂) = base + 13 + 13 * l₂ := by rw [Nat.mul_add, h13_st]
      omega
    have hs2_ge : e1Loc ≤ s2Loc := by omega
    have hs2_lo : 13 * (l₂ + y₂) + 1 ≤ s2Loc := by
      have hmul : 13 * (st₂ + l₂ + y₂) = base + 13 + 13 * (l₂ + y₂) := by
        rw [Nat.add_assoc st₂ l₂ y₂, Nat.mul_add, h13_st]
      omega
    have hs2_hi : s2Loc ≤ 13 * (l₂ + y₂) + 25 := by
      have hmul : 13 * (st₂ + l₂ + y₂) = base + 13 + 13 * (l₂ + y₂) := by
        rw [Nat.add_assoc st₂ l₂ y₂, Nat.mul_add, h13_st]
      omega
    have hs2_end' : s2Loc + (e1Loc - sLoc) + 1 ≤ 13 * (2 * l₂ + y₂ + 2) := by
      have hmul : 13 * (st₂ + 2 * l₂ + y₂) = base + 13 + 13 * (2 * l₂ + y₂) := by
        rw [Nat.add_assoc st₂ (2 * l₂) y₂, Nat.mul_add, h13_st]
      omega
    have hy_loc : 350 * (s2Loc - e1Loc) ≤ 141 * (e1Loc - sLoc) + 2459 := by omega
    have hmem₂ := mem_lvl2Cands_of_interior hst₂_pos hl₂_pos hl₂_le7 hy₂_ub hAna₂
    let u₂ := List.infSlice crWord (st₂ - 1) (2 * l₂ + y₂ + 2)
    let w₂ := normFinWord u₂
    obtain ⟨k, hk⟩ := (shiftEquiv_normFinWord u₂).symm
    have hw₂_len : w₂.length = 2 * l₂ + y₂ + 2 :=
      (shiftEquiv_normFinWord u₂).symm.length_eq.trans (List.length_infSlice _ _ _)
    have hs2_end : s2Loc + (e1Loc - sLoc) + 1 ≤ 13 * w₂.length := by
      rw [hw₂_len]; exact hs2_end'
    have hsub_eq : List.subst crSubst w₂ =
        sigmaWord^[k] (List.infSlice crWord base (13 * (2 * l₂ + y₂ + 2))) := by
      dsimp only [w₂]
      rw [hk, subst_crSubst_sigmaWord_iter, subst_crSubst_infSlice]
    have hslice_sub : ∀ a m : ℕ, a + m ≤ 13 * (2 * l₂ + y₂ + 2) →
        ((List.subst crSubst w₂).drop a).take m =
          sigmaWord^[k] (List.infSlice crWord (base + a) m) := fun a m ham ↦ by
      rw [hsub_eq, sigmaWord_iter_map, sigmaWord_iter_map, ← List.map_drop, ← List.map_take,
        List.infSlice_drop, List.infSlice_take, Nat.min_eq_left (by omega)]
    have hAna_w₂ : (((List.subst crSubst w₂).drop sLoc).take (e1Loc - sLoc)).IsAnagram
        (((List.subst crSubst w₂).drop s2Loc).take (e1Loc - sLoc)) := by
      rw [hslice_sub sLoc (e1Loc - sLoc) (by omega),
        hslice_sub s2Loc (e1Loc - sLoc) (by omega),
        hbase_st1, show e1Loc - sLoc = l₁ by omega, hbase_s2]
      exact (sigmaWord_iter_isAnagram_iff (n := k)).mpr hAna₁
    have hres := mem_bucket_of_checkExtExpandBucket chk_exp_all hmem₂ hs1 hs25 he_25 he_78
      he_lo he_hi hs2_ge hs2_lo hs2_hi hs2_end hy_loc hAna_w₂
    have hwin_eq : normFinWord (((List.subst crSubst w₂).drop (sLoc - 1)).take
        (2 * (e1Loc - sLoc) + (s2Loc - e1Loc) + 2)) =
        normFinWord (List.infSlice crWord (startIdx₁ - 1) (2 * l₁ + y₁ + 2)) := by
      rw [hslice_sub (sLoc - 1) (2 * (e1Loc - sLoc) + (s2Loc - e1Loc) + 2) (by omega),
        show base + (sLoc - 1) = startIdx₁ - 1 by omega,
        show 2 * (e1Loc - sLoc) + (s2Loc - e1Loc) + 2 = 2 * l₁ + y₁ + 2 by omega]
      exact normFinWord_eq_of_shiftEquiv ⟨k, rfl⟩
    rw [hwin_eq, show s2Loc - e1Loc = y₁ by omega, show e1Loc - sLoc = l₁ by omega] at hres
    have hjb : l₁ - 25 < lvl1LargeBkts.length := by
      have : lvl1LargeBkts.length = 54 := rfl
      omega
    simpa only [lvl1LargeCands, show 25 + (l₁ - 25) = l₁ by omega] using
      mem_flattenBkts (l₀ := 25) hjb hres

/-- Case `25 ≤ |X_1| ≤ 1000`: no Abelian occurrence in `crWord` has `350 * |Y| < 141 * |X_1|`. -/
private lemma not_isAnagram_large_crWord {S : ℕ} {X₁ Y X₂ : List (Fin 8)}
    (hS : List.infSlice crWord S (X₁.length + Y.length + X₂.length) = X₁ ++ Y ++ X₂)
    (hX₁_25 : 25 ≤ X₁.length) (hX₁_1000 : X₁.length ≤ 1000)
    (hY : 350 * Y.length < 141 * X₁.length) :
    ¬ X₁.IsAnagram X₂ := by
  intro hAna
  have hX₂_eq : X₂.length = X₁.length := hAna.length_eq.symm
  obtain ⟨st₁, l₁, y₁, hl₁_pos, hl₁_ub, hAna₁, h13_xy₁, h13_tot₁,
      hS_ub, hS_lb, he₁_lb, he₁_ub, hs₂_lb, hs₂_ub, he₂_ub⟩ :=
    exists_extended_preimage_crWord hS hAna (by omega)
  have hl₁_78 : l₁ ≤ 78 := by
    have hdiv : (X₁.length + 12) / 13 ≤ 1012 / 13 := Nat.div_le_div_right (by omega)
    omega
  clear hl₁_ub
  have hy₁_ub : 350 * y₁ ≤ 141 * l₁ + 2459 := by
    have h1 : 841 * (13 * (l₁ + y₁)) ≤ 841 * (X₁.length + Y.length + 24) :=
      Nat.mul_le_mul_left 841 h13_xy₁
    have h2 : 841 * (X₁.length + Y.length) + 1 ≤ 491 * (X₁.length + Y.length + X₂.length) := by
      omega
    have h3 : 491 * (X₁.length + Y.length + X₂.length) ≤ 491 * (13 * (2 * l₁ + y₁) + 24) :=
      Nat.mul_le_mul_left 491 h13_tot₁
    have h4 : 13 * (350 * y₁) ≤ 13 * (141 * l₁) + 31967 := by linarith
    omega
  rcases Nat.eq_zero_or_pos st₁ with rfl | hst₁_pos
  · have hl₁_1 : l₁ = 1 := eq_one_of_startIdx_zero (y := y₁) hl₁_pos hl₁_78 (by omega)
      (by simpa only [Nat.zero_add] using hAna₁)
    rw [hl₁_1] at he₁_ub
    have hS_lt13 : S < 13 := by omega
    have hX₁_eq25 : X₁.length = 25 := by omega
    exact not_isAnagram_len25_s_lt_13 hS_lt13 hS hX₁_eq25 (by omega) hAna
  · have hbase_le : 13 * (st₁ - 1) + 1 ≤ S := hS_lb hst₁_pos
    set base := 13 * (st₁ - 1)
    set sLoc := S - base
    set e1Loc := S + X₁.length - base
    set s2Loc := S + X₁.length + Y.length - base
    have hst₁_add : st₁ - 1 + 1 = st₁ := Nat.sub_add_cancel hst₁_pos
    have h13_st : 13 * st₁ = base + 13 := by rw [← hst₁_add, Nat.mul_succ]
    have hbase_S : base + sLoc = S := Nat.add_sub_cancel' (by omega)
    have hbase_e1 : base + e1Loc = S + X₁.length := Nat.add_sub_cancel' (by omega)
    have hbase_s2 : base + s2Loc = S + X₁.length + Y.length := Nat.add_sub_cancel' (by omega)
    have hs1 : 1 ≤ sLoc := by omega
    have hs25 : sLoc ≤ 25 := by omega
    have he_25 : sLoc + 25 ≤ e1Loc := by omega
    have he_1000 : e1Loc ≤ sLoc + 1000 := by omega
    have he_lo : 13 * l₁ + 1 ≤ e1Loc := by
      have hmul : 13 * (st₁ + l₁) = base + 13 + 13 * l₁ := by rw [Nat.mul_add, h13_st]
      omega
    have he_hi : e1Loc ≤ 13 * l₁ + 25 := by
      have hmul : 13 * (st₁ + l₁) = base + 13 + 13 * l₁ := by rw [Nat.mul_add, h13_st]
      omega
    have hs2_ge : e1Loc ≤ s2Loc := by omega
    have hs2_lo : 13 * (l₁ + y₁) + 1 ≤ s2Loc := by
      have hmul : 13 * (st₁ + l₁ + y₁) = base + 13 + 13 * (l₁ + y₁) := by
        rw [Nat.add_assoc st₁ l₁ y₁, Nat.mul_add, h13_st]
      omega
    have hs2_hi : s2Loc ≤ 13 * (l₁ + y₁) + 25 := by
      have hmul : 13 * (st₁ + l₁ + y₁) = base + 13 + 13 * (l₁ + y₁) := by
        rw [Nat.add_assoc st₁ l₁ y₁, Nat.mul_add, h13_st]
      omega
    have hs2_end' : s2Loc + (e1Loc - sLoc) ≤ 13 * (2 * l₁ + y₁ + 2) := by
      have hmul : 13 * (st₁ + 2 * l₁ + y₁) = base + 13 + 13 * (2 * l₁ + y₁) := by
        rw [Nat.add_assoc st₁ (2 * l₁) y₁, Nat.mul_add, h13_st]
      omega
    have hy_loc : 350 * (s2Loc - e1Loc) < 141 * (e1Loc - sLoc) := by omega
    let u₁ := List.infSlice crWord (st₁ - 1) (2 * l₁ + y₁ + 2)
    let w₁ := normFinWord u₁
    have hmem_all : (l₁, y₁, toNatWord w₁) ∈ lvl1SmallCands ++ lvl1LargeCands := by
      by_cases hl24 : l₁ ≤ 24
      · exact List.mem_append_left _
          (mem_lvl1SmallCands_of_interior hst₁_pos hl₁_pos hl24 hy₁_ub hAna₁)
      · exact List.mem_append_right _
          (mem_lvl1LargeCands_of_interior hst₁_pos (by omega) hl₁_78 hy₁_ub hAna₁)
    have hchk_all : checkExtExpandNoHit (lvl1SmallCands ++ lvl1LargeCands) = true :=
      checkExtExpandNoHit_append chk_term_small_all chk_term_large
    obtain ⟨k, hk⟩ := (shiftEquiv_normFinWord u₁).symm
    have hw₁_len : w₁.length = 2 * l₁ + y₁ + 2 :=
      (shiftEquiv_normFinWord u₁).symm.length_eq.trans (List.length_infSlice _ _ _)
    have hs2_end : s2Loc + (e1Loc - sLoc) ≤ 13 * w₁.length := by
      rw [hw₁_len]; exact hs2_end'
    have hsub_eq : List.subst crSubst w₁ =
        sigmaWord^[k] (List.infSlice crWord base (13 * (2 * l₁ + y₁ + 2))) := by
      dsimp only [w₁]
      rw [hk, subst_crSubst_sigmaWord_iter, subst_crSubst_infSlice]
    have hslice_sub : ∀ a m : ℕ, a + m ≤ 13 * (2 * l₁ + y₁ + 2) →
        ((List.subst crSubst w₁).drop a).take m =
          sigmaWord^[k] (List.infSlice crWord (base + a) m) := fun a m ham ↦ by
      rw [hsub_eq, sigmaWord_iter_map, sigmaWord_iter_map, ← List.map_drop, ← List.map_take,
        List.infSlice_drop, List.infSlice_take, Nat.min_eq_left (by omega)]
    have hX₁_slice : X₁ = List.infSlice crWord S X₁.length := by
      have h := congrArg (List.take X₁.length) hS.symm
      rw [List.infSlice_take, Nat.min_eq_left (by omega), List.append_assoc, List.take_left] at h
      exact h
    have hX₂_slice : X₂ = List.infSlice crWord (S + X₁.length + Y.length) X₁.length := by
      have h := congrArg (List.drop (X₁.length + Y.length)) hS.symm
      have hdrop : (X₁ ++ Y ++ X₂).drop (X₁.length + Y.length) = X₂ := by
        rw [← List.length_append]; exact List.drop_left
      rw [hdrop, List.infSlice_drop] at h
      simpa only [show X₁.length + Y.length + X₂.length - (X₁.length + Y.length) = X₁.length by
        omega, show S + (X₁.length + Y.length) = S + X₁.length + Y.length by omega] using h
    have hAna_w₁ : (((List.subst crSubst w₁).drop sLoc).take (e1Loc - sLoc)).IsAnagram
        (((List.subst crSubst w₁).drop s2Loc).take (e1Loc - sLoc)) := by
      rw [hslice_sub sLoc (e1Loc - sLoc) (by omega),
        hslice_sub s2Loc (e1Loc - sLoc) (by omega),
        hbase_S, show e1Loc - sLoc = X₁.length by omega, hbase_s2,
        ← hX₁_slice, ← hX₂_slice]
      exact (sigmaWord_iter_isAnagram_iff (n := k)).mpr hAna
    exact not_isAnagram_of_checkExtExpandNoHit hchk_all hmem_all hs1 hs25 he_25 he_1000
      he_lo he_hi hs2_ge hs2_lo hs2_hi hs2_end hy_loc hAna_w₁

end PreimageElimination

/-! ### 3. Section 6 Finite-Search Theorems and Sharpness Witness -/

section SearchResults

/-- Every Abelian factor `X_1 ++ Y ++ X_2` occurring in `crWord` (`f^ω(0)`) with `|X_1| ≤ 1000`
has Abelian exponent at most `841 / 491`. -/
theorem abelianExponent_le_crWord_of_le_1000 {X₁ Y X₂ : List (Fin 8)}
    (hfac : List.IsFactorOfInf (X₁ ++ Y ++ X₂) crWord)
    (hab : List.IsAbelianFactor X₁ Y X₂)
    (hX₁ : X₁.length ≤ 1000) :
    List.abelianExponent X₁ Y X₂ ≤ 841 / 491 := by
  rcases hfac with ⟨S, hS⟩
  simp only [List.length_append] at hS
  have hge_y : 141 * X₁.length ≤ 350 * Y.length := by
    by_contra hlt
    push Not at hlt
    by_cases h24 : X₁.length ≤ 24
    · exact not_isAnagram_small_crWord hS hab.length_pos h24 hlt hab.isAnagram
    · exact not_isAnagram_large_crWord hS (by omega) hX₁ hlt hab.isAnagram
  rw [hab.abelianExponent_le_iff]
  have hX₂_eq : X₂.length = X₁.length := hab.isAnagram.length_eq.symm
  have hnat : 491 * (X₁.length + Y.length + X₂.length) ≤ 841 * (X₁.length + Y.length) := by omega
  have hreal : (491 : ℝ) * ((X₁.length + Y.length + X₂.length : ℕ) : ℝ) ≤
      841 * ((X₁.length + Y.length : ℕ) : ℝ) := by exact_mod_cast hnat
  linarith

/-- Section 6 search theorem on `crIter 5` (`f^5(0)`): every Abelian factor `X_1 ++ Y ++ X_2`
occurring as a contiguous factor (infix) of `crIter 5` with `|X_1| ≤ 1000` satisfies
`abelianExponent X_1 Y X_2 ≤ 841 / 491`. -/
theorem abelianExponent_le_crIter_five {X₁ Y X₂ : List (Fin 8)}
    (hinf : (X₁ ++ Y ++ X₂) <:+: crIter 5)
    (hab : List.IsAbelianFactor X₁ Y X₂)
    (hX₁ : X₁.length ≤ 1000) :
    List.abelianExponent X₁ Y X₂ ≤ 841 / 491 :=
  abelianExponent_le_crWord_of_le_1000 ((isFactorOfInf_crIter 5).of_infix hinf) hab hX₁

private lemma witness_five_infix_crIter_two :
    ([0, 2, 6, 0, 2] : List (Fin 8)) <:+: crIter 2 := by
  have hsub : ([0, 2] : List (Fin 8)) <:+: crIter 1 := by
    rw [crIter_succ, crIter_zero, List.subst_singleton, crSubst_zero, crZero_def]
    exact ⟨[0, 7, 4, 0, 1, 0, 3, 0, 5], [6, 0], rfl⟩
  have hsub2 : List.subst crSubst [0, 2] <:+: crIter 2 := by
    rw [crIter_succ 1]
    exact List.subst_infix_of_infix (f := crSubst) hsub
  have hin : ([0, 2, 6, 0, 2] : List (Fin 8)) <:+: List.subst crSubst [0, 2] := by
    decide
  exact hin.trans hsub2

private def witnessV : List ℕ :=
  [0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2, 6, 0,
   2, 1, 6, 2, 3, 2, 5, 2, 7, 2, 4, 0, 2,
   6, 5, 2, 6, 7, 6, 1, 6, 3, 6, 0, 4, 6,
   0, 7, 4, 0, 1, 0, 3, 0, 5, 0, 2, 6, 0,
   2, 1, 6, 2, 3, 2, 5, 2, 7, 2, 4, 0, 2]

private lemma witness_wordPack_eq :
    let u := (List.subst crSubst)^[2] ([0, 2, 6, 0, 2] : List (Fin 8))
    wordPack (toNatWord ((u.drop 1).take 350)) =
      wordPack (toNatWord ((u.drop 492).take 350)) := by
  intro u
  let vFin : List (Fin 8) := List.subst crSubst ([0, 2, 6, 0, 2] : List (Fin 8))
  have hv_eq : toNatWord vFin = witnessV := by
    change toNatWord (List.subst crSubst [0, 2, 6, 0, 2]) = witnessV
    rw [← substNat_toNatWord]
    rfl
  have hv_len : 13 * witnessV.length = 845 := rfl
  have hu_eq : toNatWord u = substNat witnessV := by
    change toNatWord (List.subst crSubst vFin) = substNat witnessV
    rw [← substNat_toNatWord vFin, hv_eq]
  rw [toNatWord_take_drop, toNatWord_take_drop, hu_eq]
  conv_lhs => rw [show (350 : ℕ) = 351 - 1 from rfl]
  conv_rhs => rw [show (350 : ℕ) = 842 - 492 from rfl]
  rw [wordPack_slice_eq_iff (w := substNat witnessV) (a := 1) (b := 351) (c := 492) (d := 842)
    (by decide) (by decide)]
  rw [← headD_prefRange_one witnessV (by omega : 1 ≤ 13 * witnessV.length),
    ← headD_prefRange_one witnessV (by omega : 351 ≤ 13 * witnessV.length),
    ← headD_prefRange_one witnessV (by omega : 492 ≤ 13 * witnessV.length),
    ← headD_prefRange_one witnessV (by omega : 842 ≤ 13 * witnessV.length)]
  exact Nat.beq_eq.mp (rfl : Nat.beq
    ((prefRange witnessV 351 1).headD 0 + (prefRange witnessV 492 1).headD 0)
    ((prefRange witnessV 1 1).headD 0 + (prefRange witnessV 842 1).headD 0) = true)

/-- Sharpness witness for the Section 6 search bound: `crIter 5` (`f^5(0)`) contains an explicit
Abelian factor `X_1 ++ Y ++ X_2` with `|X_1| = 350 ≤ 1000`, `|Y| = 141`, and
`abelianExponent X_1 Y X_2 = 841 / 491`. -/
theorem exists_abelianFactor_crIter_five_eq :
    ∃ X₁ Y X₂ : List (Fin 8),
      (X₁ ++ Y ++ X₂) <:+: crIter 5 ∧
      List.IsAbelianFactor X₁ Y X₂ ∧
      X₁.length ≤ 1000 ∧
      List.abelianExponent X₁ Y X₂ = 841 / 491 := by
  let u := (List.subst crSubst)^[2] ([0, 2, 6, 0, 2] : List (Fin 8))
  have hu_len : u.length = 845 := by
    simp only [u, List.length_subst_iter_of_isUniformSubst isUniformSubst_crSubst]
    rfl
  let X₁ := (u.drop 1).take 350
  let Y := (u.drop 351).take 141
  let X₂ := (u.drop 492).take 350
  have hX₁_len : X₁.length = 350 := by simp [X₁, hu_len]
  have hY_len : Y.length = 141 := by simp [Y, hu_len]
  have hX₂_len : X₂.length = 350 := by simp [X₂, hu_len]
  have hcat : X₁ ++ Y ++ X₂ = (u.drop 1).take 841 := by
    have h1 : (u.drop 1).take 491 = X₁ ++ Y := by
      rw [show (491 : ℕ) = 350 + 141 from rfl, List.take_add, List.drop_drop]
    have h2 : (u.drop 1).take 841 = (u.drop 1).take 491 ++ X₂ := by
      rw [show (841 : ℕ) = 491 + 350 from rfl, List.take_add, List.drop_drop]
    rw [h2, h1]
  have hu_inf4 : u <:+: crIter 4 := by
    have h4 : crIter 4 = (List.subst crSubst)^[2] (crIter 2) := by
      rw [crIter_def, crIter_def, ← List.subst_iter_add]
    rw [h4]
    exact List.subst_iter_infix_of_infix crSubst 2 witness_five_infix_crIter_two
  have hu_inf5 : (X₁ ++ Y ++ X₂) <:+: crIter 5 := by
    rw [hcat]
    exact ((List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix).trans
      (hu_inf4.trans (crIter_prefix_succ 4).isInfix)
  have hAna : X₁.IsAnagram X₂ :=
    (isAnagram_iff_wordPack_eq (by omega) (by omega)).mpr witness_wordPack_eq
  refine ⟨X₁, Y, X₂, hu_inf5, ⟨hAna, by omega⟩, by omega, ?_⟩
  rw [List.abelianExponent_def, hX₁_len, hY_len, hX₂_len]
  norm_num

/-- Concluded Section 6 statement on `crWord` (`f^ω(0)`): `crWord` contains no factor
`X_1 ++ Y ++ X_2` with `X_1.IsAnagram X_2`, `|X_1| ≤ 1000`, and
`abelianExponent X_1 Y X_2 > 1713 / 1000`. -/
theorem not_exists_abelianFactor_crWord_gt_1713 :
    ¬ ∃ X₁ Y X₂ : List (Fin 8),
        List.IsFactorOfInf (X₁ ++ Y ++ X₂) crWord ∧
        X₁.IsAnagram X₂ ∧
        (1713 / 1000 : ℝ) < List.abelianExponent X₁ Y X₂ ∧
        X₁.length ≤ 1000 := by
  rintro ⟨X₁, Y, X₂, hfac, hAna, hexp, hX₁⟩
  obtain ⟨X₁', Y', X₂', hinf5, hAna', hexp', hX₁'⟩ :=
    exists_infix_crIter_five_of_gt hfac hAna hexp hX₁
  have hXY_pos : 0 < X₁'.length + Y'.length := by
    by_contra h0
    have hXY_eq0 : X₁'.length + Y'.length = 0 := by omega
    rw [List.abelianExponent_def, hXY_eq0, Nat.cast_zero, div_zero] at hexp'
    linarith
  have hX₁'_pos : 0 < X₁'.length := by
    by_contra h0
    have h0' : X₁'.length = 0 := by omega
    have h20 : X₂'.length = 0 := hAna'.length_eq.symm.trans h0'
    have hexp_one : List.abelianExponent X₁' Y' X₂' = 1 := by
      rw [List.abelianExponent_def, h0', h20, Nat.zero_add, Nat.add_zero, div_self]
      exact Nat.cast_ne_zero.mpr (by omega)
    rw [hexp_one] at hexp'
    linarith
  have hle := abelianExponent_le_crIter_five hinf5 ⟨hAna', hX₁'_pos⟩ hX₁'
  linarith

end SearchResults

end Papers.arxiv_2312_16665
