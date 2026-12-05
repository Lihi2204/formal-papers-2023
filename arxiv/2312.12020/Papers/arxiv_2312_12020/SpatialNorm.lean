module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Q. M. Danish Lohani, Ashutosh Tiwari, Mohd
   Shoaib Khan, "Spatial Metric Space for Pattern Recognition Problems", arXiv:2312.12020,
   https://arxiv.org/abs/2312.12020. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_12020/README.md.
-/

public import Papers.arxiv_2312_12020.SpatialMetric

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spatial Norms and Normability (`arXiv:2312.12020`, Section 3.2)

This module formalizes Theorem 3.4 and the spatial norms from Section 3.2 of Q. M. Danish Lohani,
Ashutosh Tiwari, and Mohd Shoaib Khan, *Spatial Metric Space for Pattern Recognition Problems*
(`arXiv:2312.12020`, CC0 1.0):

1. **Translation invariance and positive homogeneity**: `spatialDist1`, `spatialDist2`, and
   `spatialDist3` are translation-invariant (`D(y + w, x + w) = D(y, x)`) and `|η|`-homogeneous
   (`D(η • y, η • x) = |η| * D(y, x)`) on `PairSeq`.
2. **Induced spatial norms (`‖·‖₁`, `‖·‖₂`, `‖·‖₃`)**: definition of `spatialNorm1`–`3` as
   `spatialDist{1,2,3} k y 0`, explicit finite-sum formulas, coordinate-swap duality, subtraction
   representation `D(y, x) = ‖y - x‖`, nonnegativity, homogeneity, triangle inequality, and
   definiteness on `FinSupportPairSeq k`.
3. **General normability and normed space carriers**: general normability construction
   (`normedAddCommGroupOfInvariantHomogDist`, `normedSpaceOfInvariantHomogDist`) and tagged
   real normed space carriers `SpatialSpace` / `SpatialSpace1`–`3` over `FinSupportPairSeq k`.

## Main declarations

All declarations live in `Papers.arxiv_2312_12020`:
- `spatialDist1_add_add`–`3`, `spatialDist1_add_right`–`3`, `spatialDist1_smul`–`3`.
- `spatialNorm1`–`3`, `spatialNorm1_eq_sum`–`3`, `spatialNorm1_of_pos`–`3`,
  `spatialNorm2_eq_spatialNorm1_swap`, `spatialDist1_eq_spatialNorm1_sub`–`3`,
  `spatialNorm1_nonneg`–`3`, `spatialNorm1_smul`–`3`, `spatialNorm1_neg`–`3`,
  `spatialNorm1_add_le`–`3`, `spatialNorm1_eq_zero_iff`–`3`.
- `normedAddCommGroupOfInvariantHomogDist`, `normedSpaceOfInvariantHomogDist`.
- `SpatialBranch`, `SpatialSpace`, `SpatialSpace1`, `SpatialSpace2`, `SpatialSpace3`,
  `SpatialSpace.toFinSupportLinearEquiv`, `SpatialSpace1.instNormedAddCommGroup`–`3`,
  `SpatialSpace1.instNormedSpace`–`3`.

## Source correspondence

All citations refer to Section 3.2 of `main.tex`
(`arXiv:2312.12020`), under `Papers.arxiv_2312_12020`:
- Theorem 3.4 (`\label{3.4}`, lines 812–875): `spatialDist1_add_right`–`3`,
  `spatialDist1_add_add`–`3`, `spatialDist1_smul`–`3`, `normedAddCommGroupOfInvariantHomogDist`,
  `normedSpaceOfInvariantHomogDist`, `SpatialSpace1`–`3`.
- Remark (lines 879–887, Eqs. 882–884): `spatialNorm1`–`3`, `spatialNorm1_eq_sum`–`3`.

## Formalization Notes

None in the statements of Theorem 3.4 and the following Remark (lines 812–887).
-/

@[expose] public section

namespace Papers.arxiv_2312_12020

/-! ### 1. Translation Invariance and Positive Homogeneity of Spatial Distances -/

section InvarianceAndHomogeneity

private lemma novelDivDiff_fst_zero_add (y w : PairSeq) (j : ℕ) :
    novelDivDiff (fun i ↦ (((y + w) i).1, (0 : ℝ))) j =
      novelDivDiff (fun i ↦ ((y i).1, (0 : ℝ))) j +
        novelDivDiff (fun i ↦ ((w i).1, (0 : ℝ))) j := by
  rw [novelDivDiff_fst_zero, novelDivDiff_fst_zero, novelDivDiff_fst_zero]
  change diffOp ((fun i ↦ (y i).1) + (fun i ↦ (w i).1)) j = _
  rw [diffOp_add, Pi.add_apply]

private lemma novelDivDiff_zero_snd_add (y w : PairSeq) (j : ℕ) :
    novelDivDiff (fun i ↦ ((0 : ℝ), ((y + w) i).2)) j =
      novelDivDiff (fun i ↦ ((0 : ℝ), (y i).2)) j +
        novelDivDiff (fun i ↦ ((0 : ℝ), (w i).2)) j := by
  rw [novelDivDiff_zero_snd, novelDivDiff_zero_snd, novelDivDiff_zero_snd]
  change -diffOp ((fun i ↦ (y i).2) + (fun i ↦ (w i).2)) j = _
  rw [diffOp_add, Pi.add_apply, neg_add]

private lemma novelDivDiff_fst_zero_smul (η : ℝ) (y : PairSeq) (j : ℕ) :
    novelDivDiff (fun i ↦ (((η • y) i).1, (0 : ℝ))) j =
      η * novelDivDiff (fun i ↦ ((y i).1, (0 : ℝ))) j := by
  rw [novelDivDiff_fst_zero, novelDivDiff_fst_zero]
  change diffOp (η • (fun i ↦ (y i).1)) j = _
  rw [diffOp_smul, Pi.smul_apply, smul_eq_mul]

private lemma novelDivDiff_zero_snd_smul (η : ℝ) (y : PairSeq) (j : ℕ) :
    novelDivDiff (fun i ↦ ((0 : ℝ), ((η • y) i).2)) j =
      η * novelDivDiff (fun i ↦ ((0 : ℝ), (y i).2)) j := by
  rw [novelDivDiff_zero_snd, novelDivDiff_zero_snd]
  change -diffOp (η • (fun i ↦ (y i).2)) j = _
  rw [diffOp_smul, Pi.smul_apply, smul_eq_mul, mul_neg]

private lemma twoTerm_add_add {F G : PairSeq → ℕ → ℝ}
    (hF : ∀ y w j, F (y + w) j = F y j + F w j) (hG : ∀ y w j, G (y + w) j = G y j + G w j)
    (k : ℕ) (y x w : PairSeq) :
    (if k = 0 then 0 else (1 / (4 * (k : ℝ))) * ∑ j ∈ Finset.range k,
      (|F (y + w) j - F (x + w) j| + |G (y + w) j - G (x + w) j|)) =
    (if k = 0 then 0 else (1 / (4 * (k : ℝ))) * ∑ j ∈ Finset.range k,
      (|F y j - F x j| + |G y j - G x j|)) := by
  split_ifs
  · rfl
  · congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hF, hF, hG, hG, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

private lemma twoTerm_smul {F G : PairSeq → ℕ → ℝ}
    (hF : ∀ (η : ℝ) y j, F (η • y) j = η * F y j) (hG : ∀ (η : ℝ) y j, G (η • y) j = η * G y j)
    (k : ℕ) (η : ℝ) (y x : PairSeq) :
    (if k = 0 then 0 else (1 / (4 * (k : ℝ))) * ∑ j ∈ Finset.range k,
      (|F (η • y) j - F (η • x) j| + |G (η • y) j - G (η • x) j|)) =
    |η| * (if k = 0 then 0 else (1 / (4 * (k : ℝ))) * ∑ j ∈ Finset.range k,
      (|F y j - F x j| + |G y j - G x j|)) := by
  split_ifs
  · rw [mul_zero]
  · have hsum : ∑ j ∈ Finset.range k,
        (|F (η • y) j - F (η • x) j| + |G (η • y) j - G (η • x) j|) =
        |η| * ∑ j ∈ Finset.range k, (|F y j - F x j| + |G y j - G x j|) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hF, hF, hG, hG, ← mul_sub, ← mul_sub, abs_mul, abs_mul, ← mul_add]
    rw [hsum]; ring

/-- General right-translation invariance of `spatialDist1`. -/
theorem spatialDist1_add_add (k : ℕ) (y x w : PairSeq) :
    spatialDist1 k (y + w) (x + w) = spatialDist1 k y x := by
  simp only [spatialDist1_def]
  exact twoTerm_add_add (F := fun z j ↦ novelDivDiff (fun i ↦ ((z i).1, 0)) j)
    (G := novelDivDiff) novelDivDiff_fst_zero_add
    (fun a b j ↦ by rw [novelDivDiff_add, Pi.add_apply]) k y x w

/-- General right-translation invariance of `spatialDist2`. -/
theorem spatialDist2_add_add (k : ℕ) (y x w : PairSeq) :
    spatialDist2 k (y + w) (x + w) = spatialDist2 k y x := by
  simp only [spatialDist2_def]
  exact twoTerm_add_add (F := fun z j ↦ novelDivDiff (fun i ↦ (0, (z i).2)) j)
    (G := novelDivDiff) novelDivDiff_zero_snd_add
    (fun a b j ↦ by rw [novelDivDiff_add, Pi.add_apply]) k y x w

/-- General right-translation invariance of `spatialDist3`. -/
theorem spatialDist3_add_add (k : ℕ) (y x w : PairSeq) :
    spatialDist3 k (y + w) (x + w) = spatialDist3 k y x := by
  simp only [spatialDist3_def]
  exact twoTerm_add_add (F := fun z j ↦ novelDivDiff (fun i ↦ ((z i).1, 0)) j)
    (G := fun z j ↦ novelDivDiff (fun i ↦ (0, (z i).2)) j)
    novelDivDiff_fst_zero_add novelDivDiff_zero_snd_add k y x w

/-- Translation invariance `D₁(y + x, x + z) = D₁(y, z)` of `spatialDist1`. -/
theorem spatialDist1_add_right (k : ℕ) (y x z : PairSeq) :
    spatialDist1 k (y + x) (x + z) = spatialDist1 k y z := by
  rw [add_comm x z]; exact spatialDist1_add_add k y z x
/-- Translation invariance `D₂(y + x, x + z) = D₂(y, z)` of `spatialDist2`. -/
theorem spatialDist2_add_right (k : ℕ) (y x z : PairSeq) :
    spatialDist2 k (y + x) (x + z) = spatialDist2 k y z := by
  rw [add_comm x z]; exact spatialDist2_add_add k y z x
/-- Translation invariance `D₃(y + x, x + z) = D₃(y, z)` of `spatialDist3`. -/
theorem spatialDist3_add_right (k : ℕ) (y x z : PairSeq) :
    spatialDist3 k (y + x) (x + z) = spatialDist3 k y z := by
  rw [add_comm x z]; exact spatialDist3_add_add k y z x

/-- Positive homogeneity `D₁(η • y, η • x) = |η| * D₁(y, x)` of `spatialDist1`. -/
theorem spatialDist1_smul (k : ℕ) (η : ℝ) (y x : PairSeq) :
    spatialDist1 k (η • y) (η • x) = |η| * spatialDist1 k y x := by
  simp only [spatialDist1_def]
  exact twoTerm_smul (F := fun z j ↦ novelDivDiff (fun i ↦ ((z i).1, 0)) j)
    (G := novelDivDiff) novelDivDiff_fst_zero_smul
    (fun c a j ↦ by rw [novelDivDiff_smul, Pi.smul_apply, smul_eq_mul]) k η y x

/-- Positive homogeneity `D₂(η • y, η • x) = |η| * D₂(y, x)` of `spatialDist2`. -/
theorem spatialDist2_smul (k : ℕ) (η : ℝ) (y x : PairSeq) :
    spatialDist2 k (η • y) (η • x) = |η| * spatialDist2 k y x := by
  simp only [spatialDist2_def]
  exact twoTerm_smul (F := fun z j ↦ novelDivDiff (fun i ↦ (0, (z i).2)) j)
    (G := novelDivDiff) novelDivDiff_zero_snd_smul
    (fun c a j ↦ by rw [novelDivDiff_smul, Pi.smul_apply, smul_eq_mul]) k η y x

/-- Positive homogeneity `D₃(η • y, η • x) = |η| * D₃(y, x)` of `spatialDist3`. -/
theorem spatialDist3_smul (k : ℕ) (η : ℝ) (y x : PairSeq) :
    spatialDist3 k (η • y) (η • x) = |η| * spatialDist3 k y x := by
  simp only [spatialDist3_def]
  exact twoTerm_smul (F := fun z j ↦ novelDivDiff (fun i ↦ ((z i).1, 0)) j)
    (G := fun z j ↦ novelDivDiff (fun i ↦ (0, (z i).2)) j)
    novelDivDiff_fst_zero_smul novelDivDiff_zero_snd_smul k η y x

end InvarianceAndHomogeneity

/-! ### 2. Induced Spatial Norms (`‖·‖₁`, `‖·‖₂`, `‖·‖₃`) -/

section SpatialNorms

/-- Membership dominant spatial norm `‖y‖₁ = spatialDist1 k y 0`. -/
noncomputable def spatialNorm1 (k : ℕ) (y : PairSeq) : ℝ := spatialDist1 k y 0
/-- Non-membership dominant spatial norm `‖y‖₂ = spatialDist2 k y 0`. -/
noncomputable def spatialNorm2 (k : ℕ) (y : PairSeq) : ℝ := spatialDist2 k y 0
/-- Equidominant spatial norm `‖y‖₃ = spatialDist3 k y 0`. -/
noncomputable def spatialNorm3 (k : ℕ) (y : PairSeq) : ℝ := spatialDist3 k y 0

lemma spatialNorm1_def (k : ℕ) (y : PairSeq) : spatialNorm1 k y = spatialDist1 k y 0 := rfl
lemma spatialNorm2_def (k : ℕ) (y : PairSeq) : spatialNorm2 k y = spatialDist2 k y 0 := rfl
lemma spatialNorm3_def (k : ℕ) (y : PairSeq) : spatialNorm3 k y = spatialDist3 k y 0 := rfl

@[simp, grind =] lemma spatialNorm1_zero_left (y : PairSeq) : spatialNorm1 0 y = 0 := rfl
@[simp, grind =] lemma spatialNorm2_zero_left (y : PairSeq) : spatialNorm2 0 y = 0 := rfl
@[simp, grind =] lemma spatialNorm3_zero_left (y : PairSeq) : spatialNorm3 0 y = 0 := rfl
@[simp, grind =] lemma spatialNorm1_zero (k : ℕ) : spatialNorm1 k 0 = 0 := spatialDist1_self k 0
@[simp, grind =] lemma spatialNorm2_zero (k : ℕ) : spatialNorm2 k 0 = 0 := spatialDist2_self k 0
@[simp, grind =] lemma spatialNorm3_zero (k : ℕ) : spatialNorm3 k 0 = 0 := spatialDist3_self k 0

private lemma novelDivDiff_zero_pair (j : ℕ) :
    novelDivDiff (fun _ ↦ ((0 : ℝ), (0 : ℝ))) j = 0 := by
  change novelDivDiff (0 : PairSeq) j = 0; rw [novelDivDiff_zero, Pi.zero_apply]

/-- Explicit finite-sum representation of `spatialNorm1`. -/
theorem spatialNorm1_eq_sum (k : ℕ) (y : PairSeq) :
    spatialNorm1 k y = if k = 0 then 0 else (1 / (4 * (k : ℝ))) * ∑ j ∈ Finset.range k,
      (|novelDivDiff (fun i ↦ ((y i).1, 0)) j| + |novelDivDiff y j|) := by
  simp only [spatialNorm1_def, spatialDist1_def, Pi.zero_apply, Prod.fst_zero,
    novelDivDiff_zero_pair, novelDivDiff_zero, sub_zero]

/-- Explicit finite-sum representation of `spatialNorm2`. -/
theorem spatialNorm2_eq_sum (k : ℕ) (y : PairSeq) :
    spatialNorm2 k y = if k = 0 then 0 else (1 / (4 * (k : ℝ))) * ∑ j ∈ Finset.range k,
      (|novelDivDiff (fun i ↦ (0, (y i).2)) j| + |novelDivDiff y j|) := by
  simp only [spatialNorm2_def, spatialDist2_def, Pi.zero_apply, Prod.snd_zero,
    novelDivDiff_zero_pair, novelDivDiff_zero, sub_zero]

/-- Explicit finite-sum representation of `spatialNorm3`. -/
theorem spatialNorm3_eq_sum (k : ℕ) (y : PairSeq) :
    spatialNorm3 k y = if k = 0 then 0 else (1 / (4 * (k : ℝ))) * ∑ j ∈ Finset.range k,
      (|novelDivDiff (fun i ↦ ((y i).1, 0)) j| + |novelDivDiff (fun i ↦ (0, (y i).2)) j|) := by
  simp only [spatialNorm3_def, spatialDist3_def, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero,
    novelDivDiff_zero_pair, sub_zero]

/-- Positive-length sum representation of `spatialNorm1`. -/
theorem spatialNorm1_of_pos {k : ℕ} (hk : 0 < k) (y : PairSeq) :
    spatialNorm1 k y = (1 / (4 * (k : ℝ))) * ∑ j ∈ Finset.range k,
      (|novelDivDiff (fun i ↦ ((y i).1, 0)) j| + |novelDivDiff y j|) := by
  simp [spatialNorm1_eq_sum, hk.ne']
/-- Positive-length sum representation of `spatialNorm2`. -/
theorem spatialNorm2_of_pos {k : ℕ} (hk : 0 < k) (y : PairSeq) :
    spatialNorm2 k y = (1 / (4 * (k : ℝ))) * ∑ j ∈ Finset.range k,
      (|novelDivDiff (fun i ↦ (0, (y i).2)) j| + |novelDivDiff y j|) := by
  simp [spatialNorm2_eq_sum, hk.ne']
/-- Positive-length sum representation of `spatialNorm3`. -/
theorem spatialNorm3_of_pos {k : ℕ} (hk : 0 < k) (y : PairSeq) :
    spatialNorm3 k y = (1 / (4 * (k : ℝ))) * ∑ j ∈ Finset.range k,
      (|novelDivDiff (fun i ↦ ((y i).1, 0)) j| + |novelDivDiff (fun i ↦ (0, (y i).2)) j|) := by
  simp [spatialNorm3_eq_sum, hk.ne']

/-- Coordinate-swap duality `spatialNorm2 k y = spatialNorm1 k (swap ∘ y)`. -/
theorem spatialNorm2_eq_spatialNorm1_swap (k : ℕ) (y : PairSeq) :
    spatialNorm2 k y = spatialNorm1 k (fun i ↦ (y i).swap) := by
  rw [spatialNorm2_def, spatialNorm1_def, spatialDist2_eq_spatialDist1_swap]; rfl

/-- `spatialDist1` is induced by `spatialNorm1` via subtraction. -/
theorem spatialDist1_eq_spatialNorm1_sub (k : ℕ) (y x : PairSeq) :
    spatialDist1 k y x = spatialNorm1 k (y - x) := by
  rw [spatialNorm1_def, ← spatialDist1_add_add k (y - x) 0 x, sub_add_cancel, zero_add]
/-- `spatialDist2` is induced by `spatialNorm2` via subtraction. -/
theorem spatialDist2_eq_spatialNorm2_sub (k : ℕ) (y x : PairSeq) :
    spatialDist2 k y x = spatialNorm2 k (y - x) := by
  rw [spatialNorm2_def, ← spatialDist2_add_add k (y - x) 0 x, sub_add_cancel, zero_add]
/-- `spatialDist3` is induced by `spatialNorm3` via subtraction. -/
theorem spatialDist3_eq_spatialNorm3_sub (k : ℕ) (y x : PairSeq) :
    spatialDist3 k y x = spatialNorm3 k (y - x) := by
  rw [spatialNorm3_def, ← spatialDist3_add_add k (y - x) 0 x, sub_add_cancel, zero_add]

/-- Nonnegativity of `spatialNorm1`. -/
theorem spatialNorm1_nonneg (k : ℕ) (y : PairSeq) : 0 ≤ spatialNorm1 k y :=
  spatialDist1_nonneg k y 0
/-- Nonnegativity of `spatialNorm2`. -/
theorem spatialNorm2_nonneg (k : ℕ) (y : PairSeq) : 0 ≤ spatialNorm2 k y :=
  spatialDist2_nonneg k y 0
/-- Nonnegativity of `spatialNorm3`. -/
theorem spatialNorm3_nonneg (k : ℕ) (y : PairSeq) : 0 ≤ spatialNorm3 k y :=
  spatialDist3_nonneg k y 0

/-- Positive homogeneity of `spatialNorm1`. -/
theorem spatialNorm1_smul (k : ℕ) (η : ℝ) (y : PairSeq) :
    spatialNorm1 k (η • y) = |η| * spatialNorm1 k y := by
  rw [spatialNorm1_def, spatialNorm1_def]; simpa only [smul_zero] using spatialDist1_smul k η y 0
/-- Positive homogeneity of `spatialNorm2`. -/
theorem spatialNorm2_smul (k : ℕ) (η : ℝ) (y : PairSeq) :
    spatialNorm2 k (η • y) = |η| * spatialNorm2 k y := by
  rw [spatialNorm2_def, spatialNorm2_def]; simpa only [smul_zero] using spatialDist2_smul k η y 0
/-- Positive homogeneity of `spatialNorm3`. -/
theorem spatialNorm3_smul (k : ℕ) (η : ℝ) (y : PairSeq) :
    spatialNorm3 k (η • y) = |η| * spatialNorm3 k y := by
  rw [spatialNorm3_def, spatialNorm3_def]; simpa only [smul_zero] using spatialDist3_smul k η y 0

/-- Negation invariance of `spatialNorm1`. -/
theorem spatialNorm1_neg (k : ℕ) (y : PairSeq) : spatialNorm1 k (-y) = spatialNorm1 k y := by
  rw [← neg_one_smul ℝ y, spatialNorm1_smul, abs_neg, abs_one, one_mul]
/-- Negation invariance of `spatialNorm2`. -/
theorem spatialNorm2_neg (k : ℕ) (y : PairSeq) : spatialNorm2 k (-y) = spatialNorm2 k y := by
  rw [← neg_one_smul ℝ y, spatialNorm2_smul, abs_neg, abs_one, one_mul]
/-- Negation invariance of `spatialNorm3`. -/
theorem spatialNorm3_neg (k : ℕ) (y : PairSeq) : spatialNorm3 k (-y) = spatialNorm3 k y := by
  rw [← neg_one_smul ℝ y, spatialNorm3_smul, abs_neg, abs_one, one_mul]

/-- Subadditivity (triangle inequality) of `spatialNorm1`. -/
theorem spatialNorm1_add_le (k : ℕ) (y x : PairSeq) :
    spatialNorm1 k (y + x) ≤ spatialNorm1 k y + spatialNorm1 k x :=
  (spatialDist1_triangle k (y + x) x 0).trans_eq <| by
    rw [show spatialDist1 k (y + x) x = spatialDist1 k (y + x) (0 + x) by rw [zero_add],
      spatialDist1_add_add, spatialNorm1_def, spatialNorm1_def]
/-- Subadditivity (triangle inequality) of `spatialNorm2`. -/
theorem spatialNorm2_add_le (k : ℕ) (y x : PairSeq) :
    spatialNorm2 k (y + x) ≤ spatialNorm2 k y + spatialNorm2 k x :=
  (spatialDist2_triangle k (y + x) x 0).trans_eq <| by
    rw [show spatialDist2 k (y + x) x = spatialDist2 k (y + x) (0 + x) by rw [zero_add],
      spatialDist2_add_add, spatialNorm2_def, spatialNorm2_def]
/-- Subadditivity (triangle inequality) of `spatialNorm3`. -/
theorem spatialNorm3_add_le (k : ℕ) (y x : PairSeq) :
    spatialNorm3 k (y + x) ≤ spatialNorm3 k y + spatialNorm3 k x :=
  (spatialDist3_triangle k (y + x) x 0).trans_eq <| by
    rw [show spatialDist3 k (y + x) x = spatialDist3 k (y + x) (0 + x) by rw [zero_add],
      spatialDist3_add_add, spatialNorm3_def, spatialNorm3_def]

/-- Definiteness of `spatialNorm1` on `FinSupportPairSeq k` for every `k : ℕ`. -/
theorem spatialNorm1_eq_zero_iff {k : ℕ} (y : FinSupportPairSeq k) :
    spatialNorm1 k y = 0 ↔ y = 0 := spatialDist1_eq_zero_iff y 0
/-- Definiteness of `spatialNorm2` on `FinSupportPairSeq k` for every `k : ℕ`. -/
theorem spatialNorm2_eq_zero_iff {k : ℕ} (y : FinSupportPairSeq k) :
    spatialNorm2 k y = 0 ↔ y = 0 := spatialDist2_eq_zero_iff y 0
/-- Definiteness of `spatialNorm3` on `FinSupportPairSeq k` for every `k : ℕ`. -/
theorem spatialNorm3_eq_zero_iff {k : ℕ} (y : FinSupportPairSeq k) :
    spatialNorm3 k y = 0 ↔ y = 0 := spatialDist3_eq_zero_iff y 0

end SpatialNorms

/-! ### 3. General Normability and Spatial Normed Spaces (`SpatialSpace1`–`3`) -/

section Normability

/-- Any translation-invariant and `|η|`-homogeneous metric `D` on a real vector space `E` induces a
`NormedAddCommGroup` structure on `E` with `‖y‖ = D y 0` and `dist y x = D y x`. Symmetry is
derived directly from translation invariance and homogeneity at `η = -1`. -/
@[instance_reducible]
noncomputable def normedAddCommGroupOfInvariantHomogDist {E : Type*} [inst : AddCommGroup E]
    [Module ℝ E] (D : E → E → ℝ) (hself : ∀ y, D y y = 0)
    (htri : ∀ y z x, D y x ≤ D y z + D z x) (hsep : ∀ y x, D y x = 0 → y = x)
    (htrans : ∀ y x w, D (y + w) (x + w) = D y x)
    (hhomog : ∀ (η : ℝ) y x, D (η • y) (η • x) = |η| * D y x) : NormedAddCommGroup E :=
  let hsub : ∀ a b, D a b = D (a - b) 0 := fun a b ↦ by
    have h := htrans (a - b) 0 b; rw [sub_add_cancel, zero_add] at h; exact h
  let hneg : ∀ a, D (-a) 0 = D a 0 := fun a ↦ by
    have h := hhomog (-1 : ℝ) a 0
    rw [neg_one_smul, smul_zero, abs_neg, abs_one, one_mul] at h; exact h
  { toAddCommGroup := inst, norm := fun y ↦ D y 0, dist := D, dist_self := hself
    dist_comm := fun y x ↦ by rw [hsub y x, hsub x y, ← neg_sub x y, hneg]
    dist_triangle := htri
    dist_eq := fun y x ↦ by rw [hsub y x, show -y + x = -(y - x) by abel, hneg]
    eq_of_dist_eq_zero := hsep _ _ }

/-- The `NormedAddCommGroup` constructed by `normedAddCommGroupOfInvariantHomogDist` is a
`NormedSpace ℝ` whose `Module ℝ` instance is definitionally the original real vector space
structure. -/
@[instance_reducible]
noncomputable def normedSpaceOfInvariantHomogDist {E : Type*} [AddCommGroup E]
    [instMod : Module ℝ E] (D : E → E → ℝ) (hself : ∀ y, D y y = 0)
    (htri : ∀ y z x, D y x ≤ D y z + D z x) (hsep : ∀ y x, D y x = 0 → y = x)
    (htrans : ∀ y x w, D (y + w) (x + w) = D y x)
    (hhomog : ∀ (η : ℝ) y x, D (η • y) (η • x) = |η| * D y x) :
    @NormedSpace ℝ E _
      (normedAddCommGroupOfInvariantHomogDist D hself htri hsep
        htrans hhomog).toSeminormedAddCommGroup :=
  @NormedSpace.mk ℝ E _
    (normedAddCommGroupOfInvariantHomogDist D hself htri hsep
      htrans hhomog).toSeminormedAddCommGroup
    instMod fun η y ↦ by
      have h := hhomog η y 0; rw [smul_zero] at h; exact h.le

end Normability

/-! #### Spatial Normed Space Carriers `SpatialSpace1`, `SpatialSpace2`, `SpatialSpace3` -/

/-- Branch tag selecting one of the three spatial norms (`md`: `‖·‖₁`, `nmd`: `‖·‖₂`,
`ed`: `‖·‖₃`). -/
inductive SpatialBranch : Type
  /-- Membership dominant branch (`D₁`, `‖·‖₁`). -/ | md
  /-- Non-membership dominant branch (`D₂`, `‖·‖₂`). -/ | nmd
  /-- Equidominant branch (`D₃`, `‖·‖₃`). -/ | ed

/-- The finite-support sequence space `FinSupportPairSeq k` tagged by a `SpatialBranch` so each of
the three spatial norms carries diamond-free `NormedAddCommGroup`, `NormedSpace ℝ`, and
`CompleteSpace` instances. -/
@[ext]
structure SpatialSpace (b : SpatialBranch) (k : ℕ) where
  /-- The underlying finitely supported two-dimensional sequence. -/
  toSeq : FinSupportPairSeq k

/-- The finite-support sequence space `FinSupportPairSeq k` equipped with `spatialNorm1 k`. -/
abbrev SpatialSpace1 (k : ℕ) := SpatialSpace .md k
/-- The finite-support sequence space `FinSupportPairSeq k` equipped with `spatialNorm2 k`. -/
abbrev SpatialSpace2 (k : ℕ) := SpatialSpace .nmd k
/-- The finite-support sequence space `FinSupportPairSeq k` equipped with `spatialNorm3 k`. -/
abbrev SpatialSpace3 (k : ℕ) := SpatialSpace .ed k

namespace SpatialSpace
variable {b : SpatialBranch} {k : ℕ}

/-- Coercion from `SpatialSpace b k` to `ℕ → ℝ × ℝ`. -/
instance instCoeFun : CoeFun (SpatialSpace b k) (fun _ ↦ ℕ → ℝ × ℝ) := ⟨fun y j ↦ y.toSeq j⟩
/-- Zero element of `SpatialSpace b k`. -/
instance instZero : Zero (SpatialSpace b k) := ⟨⟨0⟩⟩
/-- Addition on `SpatialSpace b k`. -/
instance instAdd : Add (SpatialSpace b k) := ⟨fun y x ↦ ⟨y.toSeq + x.toSeq⟩⟩
/-- Negation on `SpatialSpace b k`. -/
instance instNeg : Neg (SpatialSpace b k) := ⟨fun y ↦ ⟨-y.toSeq⟩⟩
/-- Subtraction on `SpatialSpace b k`. -/
instance instSub : Sub (SpatialSpace b k) := ⟨fun y x ↦ ⟨y.toSeq - x.toSeq⟩⟩
/-- `ℕ`-scalar multiplication on `SpatialSpace b k`. -/
instance instSMulNat : SMul ℕ (SpatialSpace b k) := ⟨fun n y ↦ ⟨n • y.toSeq⟩⟩
/-- `ℤ`-scalar multiplication on `SpatialSpace b k`. -/
instance instSMulInt : SMul ℤ (SpatialSpace b k) := ⟨fun n y ↦ ⟨n • y.toSeq⟩⟩
/-- `ℝ`-scalar multiplication on `SpatialSpace b k`. -/
instance instSMulReal : SMul ℝ (SpatialSpace b k) := ⟨fun r y ↦ ⟨r • y.toSeq⟩⟩
/-- Default inhabitant `0` of `SpatialSpace b k`. -/
instance instInhabited : Inhabited (SpatialSpace b k) := ⟨0⟩

@[simp, grind =] lemma apply_eq (y : SpatialSpace b k) (j : ℕ) : y j = y.toSeq j := rfl
@[simp, grind =] lemma zero_toSeq : (0 : SpatialSpace b k).toSeq = 0 := rfl
@[simp, grind =] lemma add_toSeq (y x : SpatialSpace b k) : (y + x).toSeq = y.toSeq + x.toSeq := rfl
@[simp, grind =] lemma neg_toSeq (y : SpatialSpace b k) : (-y).toSeq = -y.toSeq := rfl
@[simp, grind =] lemma sub_toSeq (y x : SpatialSpace b k) : (y - x).toSeq = y.toSeq - x.toSeq := rfl
@[simp, grind =] lemma smul_toSeq (r : ℝ) (y : SpatialSpace b k) :
    (r • y).toSeq = r • y.toSeq := rfl

/-- Additive commutative group structure on `SpatialSpace b k`. -/
instance instAddCommGroup : AddCommGroup (SpatialSpace b k) where
  add_assoc a b c := SpatialSpace.ext (add_assoc a.toSeq b.toSeq c.toSeq)
  zero_add a := SpatialSpace.ext (zero_add a.toSeq)
  add_zero a := SpatialSpace.ext (add_zero a.toSeq)
  nsmul := (· • ·)
  nsmul_zero a := SpatialSpace.ext (zero_nsmul a.toSeq)
  nsmul_succ n a := SpatialSpace.ext (succ_nsmul a.toSeq n)
  zsmul := (· • ·)
  zsmul_zero' a := SpatialSpace.ext (zero_zsmul a.toSeq)
  zsmul_succ' n a := SpatialSpace.ext (SubNegMonoid.zsmul_succ' n a.toSeq)
  zsmul_neg' n a := SpatialSpace.ext (SubNegMonoid.zsmul_neg' n a.toSeq)
  neg_add_cancel a := SpatialSpace.ext (neg_add_cancel a.toSeq)
  sub_eq_add_neg a b := SpatialSpace.ext (sub_eq_add_neg a.toSeq b.toSeq)
  add_comm a b := SpatialSpace.ext (add_comm a.toSeq b.toSeq)

/-- Real vector space structure on `SpatialSpace b k`. -/
instance instModuleReal : Module ℝ (SpatialSpace b k) where
  one_smul a := SpatialSpace.ext (one_smul ℝ a.toSeq)
  mul_smul r s a := SpatialSpace.ext (mul_smul r s a.toSeq)
  smul_zero r := SpatialSpace.ext (smul_zero r)
  smul_add r a b := SpatialSpace.ext (smul_add r a.toSeq b.toSeq)
  add_smul r s a := SpatialSpace.ext (add_smul r s a.toSeq)
  zero_smul a := SpatialSpace.ext (zero_smul ℝ a.toSeq)

/-- Canonical linear equivalence `SpatialSpace b k ≃ₗ[ℝ] FinSupportPairSeq k`. -/
def toFinSupportLinearEquiv (b : SpatialBranch) (k : ℕ) :
    SpatialSpace b k ≃ₗ[ℝ] FinSupportPairSeq k where
  toFun := toSeq; invFun := mk; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] lemma toFinSupportLinearEquiv_apply (y : SpatialSpace b k) :
    toFinSupportLinearEquiv b k y = y.toSeq := rfl
@[simp, grind =] lemma toFinSupportLinearEquiv_symm_apply (y : FinSupportPairSeq k) :
    (toFinSupportLinearEquiv b k).symm y = ⟨y⟩ := rfl
end SpatialSpace

/-- Normed additive group structure on `SpatialSpace1 k` induced by `spatialDist1 k`. -/
noncomputable instance SpatialSpace1.instNormedAddCommGroup (k : ℕ) :
    NormedAddCommGroup (SpatialSpace1 k) :=
  normedAddCommGroupOfInvariantHomogDist
    (fun y x : SpatialSpace1 k ↦ spatialDist1 k y.toSeq x.toSeq)
    (fun y ↦ spatialDist1_self k y.toSeq)
    (fun y z x ↦ spatialDist1_triangle k y.toSeq z.toSeq x.toSeq)
    (fun y x h ↦ SpatialSpace.ext ((spatialDist1_eq_zero_iff y.toSeq x.toSeq).mp h))
    (fun y x w ↦ spatialDist1_add_add k y.toSeq x.toSeq w.toSeq)
    (fun η y x ↦ spatialDist1_smul k η y.toSeq x.toSeq)

/-- Normed real vector space structure on `SpatialSpace1 k` induced by `spatialDist1 k`. -/
noncomputable instance SpatialSpace1.instNormedSpace (k : ℕ) : NormedSpace ℝ (SpatialSpace1 k) :=
  normedSpaceOfInvariantHomogDist
    (fun y x : SpatialSpace1 k ↦ spatialDist1 k y.toSeq x.toSeq)
    (fun y ↦ spatialDist1_self k y.toSeq)
    (fun y z x ↦ spatialDist1_triangle k y.toSeq z.toSeq x.toSeq)
    (fun y x h ↦ SpatialSpace.ext ((spatialDist1_eq_zero_iff y.toSeq x.toSeq).mp h))
    (fun y x w ↦ spatialDist1_add_add k y.toSeq x.toSeq w.toSeq)
    (fun η y x ↦ spatialDist1_smul k η y.toSeq x.toSeq)

/-- Normed additive group structure on `SpatialSpace2 k` induced by `spatialDist2 k`. -/
noncomputable instance SpatialSpace2.instNormedAddCommGroup (k : ℕ) :
    NormedAddCommGroup (SpatialSpace2 k) :=
  normedAddCommGroupOfInvariantHomogDist
    (fun y x : SpatialSpace2 k ↦ spatialDist2 k y.toSeq x.toSeq)
    (fun y ↦ spatialDist2_self k y.toSeq)
    (fun y z x ↦ spatialDist2_triangle k y.toSeq z.toSeq x.toSeq)
    (fun y x h ↦ SpatialSpace.ext ((spatialDist2_eq_zero_iff y.toSeq x.toSeq).mp h))
    (fun y x w ↦ spatialDist2_add_add k y.toSeq x.toSeq w.toSeq)
    (fun η y x ↦ spatialDist2_smul k η y.toSeq x.toSeq)

/-- Normed real vector space structure on `SpatialSpace2 k` induced by `spatialDist2 k`. -/
noncomputable instance SpatialSpace2.instNormedSpace (k : ℕ) : NormedSpace ℝ (SpatialSpace2 k) :=
  normedSpaceOfInvariantHomogDist
    (fun y x : SpatialSpace2 k ↦ spatialDist2 k y.toSeq x.toSeq)
    (fun y ↦ spatialDist2_self k y.toSeq)
    (fun y z x ↦ spatialDist2_triangle k y.toSeq z.toSeq x.toSeq)
    (fun y x h ↦ SpatialSpace.ext ((spatialDist2_eq_zero_iff y.toSeq x.toSeq).mp h))
    (fun y x w ↦ spatialDist2_add_add k y.toSeq x.toSeq w.toSeq)
    (fun η y x ↦ spatialDist2_smul k η y.toSeq x.toSeq)

/-- Normed additive group structure on `SpatialSpace3 k` induced by `spatialDist3 k`. -/
noncomputable instance SpatialSpace3.instNormedAddCommGroup (k : ℕ) :
    NormedAddCommGroup (SpatialSpace3 k) :=
  normedAddCommGroupOfInvariantHomogDist
    (fun y x : SpatialSpace3 k ↦ spatialDist3 k y.toSeq x.toSeq)
    (fun y ↦ spatialDist3_self k y.toSeq)
    (fun y z x ↦ spatialDist3_triangle k y.toSeq z.toSeq x.toSeq)
    (fun y x h ↦ SpatialSpace.ext ((spatialDist3_eq_zero_iff y.toSeq x.toSeq).mp h))
    (fun y x w ↦ spatialDist3_add_add k y.toSeq x.toSeq w.toSeq)
    (fun η y x ↦ spatialDist3_smul k η y.toSeq x.toSeq)

/-- Normed real vector space structure on `SpatialSpace3 k` induced by `spatialDist3 k`. -/
noncomputable instance SpatialSpace3.instNormedSpace (k : ℕ) : NormedSpace ℝ (SpatialSpace3 k) :=
  normedSpaceOfInvariantHomogDist
    (fun y x : SpatialSpace3 k ↦ spatialDist3 k y.toSeq x.toSeq)
    (fun y ↦ spatialDist3_self k y.toSeq)
    (fun y z x ↦ spatialDist3_triangle k y.toSeq z.toSeq x.toSeq)
    (fun y x h ↦ SpatialSpace.ext ((spatialDist3_eq_zero_iff y.toSeq x.toSeq).mp h))
    (fun y x w ↦ spatialDist3_add_add k y.toSeq x.toSeq w.toSeq)
    (fun η y x ↦ spatialDist3_smul k η y.toSeq x.toSeq)

@[simp, grind =] lemma SpatialSpace1.norm_eq {k : ℕ} (y : SpatialSpace1 k) :
    ‖y‖ = spatialNorm1 k y.toSeq := rfl
@[simp, grind =] lemma SpatialSpace1.dist_eq {k : ℕ} (y x : SpatialSpace1 k) :
    dist y x = spatialDist1 k y.toSeq x.toSeq := rfl
@[simp, grind =] lemma SpatialSpace2.norm_eq {k : ℕ} (y : SpatialSpace2 k) :
    ‖y‖ = spatialNorm2 k y.toSeq := rfl
@[simp, grind =] lemma SpatialSpace2.dist_eq {k : ℕ} (y x : SpatialSpace2 k) :
    dist y x = spatialDist2 k y.toSeq x.toSeq := rfl
@[simp, grind =] lemma SpatialSpace3.norm_eq {k : ℕ} (y : SpatialSpace3 k) :
    ‖y‖ = spatialNorm3 k y.toSeq := rfl
@[simp, grind =] lemma SpatialSpace3.dist_eq {k : ℕ} (y x : SpatialSpace3 k) :
    dist y x = spatialDist3 k y.toSeq x.toSeq := rfl

end Papers.arxiv_2312_12020
