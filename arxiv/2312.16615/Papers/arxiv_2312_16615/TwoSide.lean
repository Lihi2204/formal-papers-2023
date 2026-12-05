module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pigar Biteng, Mathieu Caguiat, Dipok Deb,
   Mrinal Kanti Roychowdhury, Beatriz Vela Villanueva, "Constrained quantization for a uniform
   distribution", arXiv:2312.16615, https://arxiv.org/abs/2312.16615. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_16615.SingleSide

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two-Side $(\ell, m)$ Variational Grid Quantization, Uniqueness, and Balanced Splits

This module formalizes under standard Lean axioms the general two-side $(\ell, m)$ variational
grid optimization, global uniqueness, horizontal reflection symmetry, strict monotonicity, discrete
concavity, and unique balanced-split minimization on $S_1 \cup S_2$ with respect to the uniform
distribution on $[0, 2] \times \{0\}$, supporting Section 3 of Biteng, Caguiat, Deb, Roychowdhury,
and Villanueva, *Constrained quantization for a uniform distribution* (`arXiv:2312.16615v1`).

## Main declarations

- `twoSideU`, `twoSideV`, `twoSideSet`, `twoSideError`, `twoSideU_pos`, `twoSideV_pos`,
  `crossBisector_twoSide_extremal`: optimal $(\ell, m)$ step parameters, two-side grid
  configurations, closed-form distortion error, positivity, and cross-bisector split identity.
- `twoSideSet_subset_constraintSet`, `disjoint_gridS1Set_gridS2Set_twoSide`, `card_twoSideSet`,
  `twoSideSet_inter_sideS1`, `twoSideSet_inter_sideS2`: containment in `constraintSet`,
  disjointness, exact cardinality $\ell + m$, and side intersections of `twoSideSet l m`.
- `paperDistortion_twoSideSet`, `paperDistortion_twoSide_ge_and_eq_iff`: exact distortion and
  global optimality/uniqueness of `twoSideSet l m` over all nonempty $A \subseteq S_1$,
  $B \subseteq S_2$ with $\mathrm{card}(A) \le \ell$ and $\mathrm{card}(B) \le m$ ($\ell, m \ge 1$).
- `twoSideError_symm`, `twoSideU_symm`, `twoSideV_symm`, `image_reflectX1_twoSideSet`,
  `set_image_reflectX1_twoSideSet`, `twoSideU_diag`, `twoSideV_diag`, `twoSideError_diag`,
  `twoSideError_one_one`, `twoSideError_strict_anti_left`, `twoSideError_strict_anti_right`,
  `twoSideError_even_min_iff`, `twoSideError_odd_min_iff`: reflection symmetry, diagonal closed
  forms, strict monotonicity, discrete concavity, and unique balanced-split minimization over
  $\ell + m \le n$.

## Source correspondence

- Section 3 (`main.tex`, lines 321–632): two-side $(\ell, m)$
  variational optimization, symmetry, and balanced-split minimization underlying Propositions
  3.2–3.3 (`\label{propD1}`, `\label{propD2}`), Remark 3.4 (`\label{remD1}`), Lemmas 3.6–3.7
  (`\label{lemmaD2}`, `\label{lemmaD3}`), Theorem 3.8 (`\label{theo1}`), Remark 3.9
  (`\label{remD11}`), and Corollary 3.10 (`\label{corD1}`).

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2312_16615

/-! ### 1. Two-Side $(\ell, m)$ Parameters and Configurations -/

/-- Optimal step parameter $u(\ell, m)$ on $S_1$ for a two-side configuration with $\ell$ points
on $S_1$ and $m$ points on $S_2$. -/
def twoSideU (l m : ℕ) : ℝ :=
  1 / (2 * ((12 * (l : ℝ) ^ 2 + 1) * (m : ℝ) /
    Real.sqrt ((12 * (l : ℝ) ^ 2 + 1) * (12 * (m : ℝ) ^ 2 + 1)) + (l : ℝ)))

/-- Optimal step parameter $v(\ell, m)$ on $S_2$ for a two-side configuration with $\ell$ points
on $S_1$ and $m$ points on $S_2$. -/
def twoSideV (l m : ℕ) : ℝ :=
  1 / (2 * ((l : ℝ) * (12 * (m : ℝ) ^ 2 + 1) /
    Real.sqrt ((12 * (l : ℝ) ^ 2 + 1) * (12 * (m : ℝ) ^ 2 + 1)) + (m : ℝ)))

/-- Optimal $(\ell + m)$-point configuration on $S_1 \cup S_2$ with $\ell$ points on $S_1$ and
$m$ points on $S_2$. -/
def twoSideSet (l m : ℕ) : Finset Plane :=
  gridS1Set l (twoSideU l m) ∪ gridS2Set m (twoSideV l m)

/-- Minimum distortion error achieved by $(\ell, m)$-configurations with $\ell$ points on $S_1$
and $m$ points on $S_2$. -/
def twoSideError (l m : ℕ) : ℝ :=
  (12 * (l : ℝ) ^ 2 + 1) * (12 * (m : ℝ) ^ 2 + 1) /
    (12 * (24 * (l : ℝ) ^ 2 * (m : ℝ) ^ 2 +
      2 * (l : ℝ) * (m : ℝ) * Real.sqrt ((12 * (l : ℝ) ^ 2 + 1) * (12 * (m : ℝ) ^ 2 + 1)) +
      (l : ℝ) ^ 2 + (m : ℝ) ^ 2))

lemma twoSideU_def (l m : ℕ) :
    twoSideU l m = 1 / (2 * ((12 * (l : ℝ) ^ 2 + 1) * (m : ℝ) /
      Real.sqrt ((12 * (l : ℝ) ^ 2 + 1) * (12 * (m : ℝ) ^ 2 + 1)) + (l : ℝ))) := rfl

lemma twoSideV_def (l m : ℕ) :
    twoSideV l m = 1 / (2 * ((l : ℝ) * (12 * (m : ℝ) ^ 2 + 1) /
      Real.sqrt ((12 * (l : ℝ) ^ 2 + 1) * (12 * (m : ℝ) ^ 2 + 1)) + (m : ℝ))) := rfl

lemma twoSideSet_def (l m : ℕ) :
    twoSideSet l m = gridS1Set l (twoSideU l m) ∪ gridS2Set m (twoSideV l m) := rfl

lemma twoSideError_def (l m : ℕ) :
    twoSideError l m = (12 * (l : ℝ) ^ 2 + 1) * (12 * (m : ℝ) ^ 2 + 1) /
      (12 * (24 * (l : ℝ) ^ 2 * (m : ℝ) ^ 2 +
        2 * (l : ℝ) * (m : ℝ) * Real.sqrt ((12 * (l : ℝ) ^ 2 + 1) * (12 * (m : ℝ) ^ 2 + 1)) +
        (l : ℝ) ^ 2 + (m : ℝ) ^ 2)) := rfl

private def sideRad (k : ℕ) : ℝ := Real.sqrt (12 * (k : ℝ) ^ 2 + 1)
private lemma sideRad_pos (k : ℕ) : 0 < sideRad k := Real.sqrt_pos.2 (by positivity)
private lemma sideRad_sq (k : ℕ) : sideRad k ^ 2 = 12 * (k : ℝ) ^ 2 + 1 :=
  Real.sq_sqrt (by positivity)
private lemma sqrt_mul_sideRad (l m : ℕ) :
    Real.sqrt ((12 * (l : ℝ) ^ 2 + 1) * (12 * (m : ℝ) ^ 2 + 1)) = sideRad l * sideRad m :=
  Real.sqrt_mul (by positivity) _

private def optSplit (l m : ℕ) : ℝ :=
  2 * (l : ℝ) * sideRad m / ((m : ℝ) * sideRad l + (l : ℝ) * sideRad m)

private lemma optSplit_denom_pos {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) :
    0 < (m : ℝ) * sideRad l + (l : ℝ) * sideRad m := by
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl; have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have := sideRad_pos l; have := sideRad_pos m; positivity

private lemma optSplit_mem_Ioo {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) :
    optSplit l m ∈ Set.Ioo (0 : ℝ) 2 := by
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl; have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hs1 := sideRad_pos l; have hs2 := sideRad_pos m; have hW := optSplit_denom_pos hl hm
  exact ⟨div_pos (by positivity) hW, by rw [optSplit, div_lt_iff₀ hW]; nlinarith⟩

private lemma two_sub_optSplit {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) :
    2 - optSplit l m =
      2 * (m : ℝ) * sideRad l / ((m : ℝ) * sideRad l + (l : ℝ) * sideRad m) := by
  have hW := (optSplit_denom_pos hl hm).ne'; rw [optSplit]; field_simp [hW]; ring

private lemma twoSideU_eq_optSplit {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) :
    twoSideU l m = optSplit l m / (4 * (l : ℝ)) := by
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl
  have hs1 := (sideRad_pos l).ne'; have hs2 := (sideRad_pos m).ne'
  have hW := (optSplit_denom_pos hl hm).ne'
  rw [twoSideU_def, sqrt_mul_sideRad, ← sideRad_sq l, optSplit]
  field_simp [hs1, hs2, hl0.ne', hW]; ring

private lemma twoSideV_eq_optSplit {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) :
    twoSideV l m = (2 - optSplit l m) / (4 * (m : ℝ)) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hs1 := (sideRad_pos l).ne'; have hs2 := (sideRad_pos m).ne'
  have hW := (optSplit_denom_pos hl hm).ne'
  rw [twoSideV_def, sqrt_mul_sideRad, ← sideRad_sq m, two_sub_optSplit hl hm]
  field_simp [hs1, hs2, hm0.ne', hW]; ring

/-- Strict positivity of `twoSideU l m` for $\ell, m \ge 1$. -/
theorem twoSideU_pos {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) : 0 < twoSideU l m := by
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl
  rw [twoSideU_eq_optSplit hl hm]; exact div_pos (optSplit_mem_Ioo hl hm).1 (by positivity)

/-- Strict positivity of `twoSideV l m` for $\ell, m \ge 1$. -/
theorem twoSideV_pos {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) : 0 < twoSideV l m := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [twoSideV_eq_optSplit hl hm]
  exact div_pos (by linarith [(optSplit_mem_Ioo hl hm).2]) (by positivity)

private lemma twoSideError_eq_sideRad (l m : ℕ) :
    twoSideError l m =
      (sideRad l ^ 2 * sideRad m ^ 2) /
        (12 * ((m : ℝ) * sideRad l + (l : ℝ) * sideRad m) ^ 2) := by
  rw [twoSideError_def, sqrt_mul_sideRad, ← sideRad_sq l, ← sideRad_sq m]; congr 2
  have hsq : ((m : ℝ) * sideRad l + (l : ℝ) * sideRad m) ^ 2 =
      (m : ℝ) ^ 2 * sideRad l ^ 2 + 2 * (l : ℝ) * (m : ℝ) * (sideRad l * sideRad m) +
        (l : ℝ) ^ 2 * sideRad m ^ 2 := by ring
  rw [hsq, sideRad_sq l, sideRad_sq m]; ring

private lemma optSplit_stationary {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) :
    ((12 * (l : ℝ) ^ 2 + 1) / (96 * (l : ℝ) ^ 2)) * optSplit l m ^ 2 =
      ((12 * (m : ℝ) ^ 2 + 1) / (96 * (m : ℝ) ^ 2)) * (2 - optSplit l m) ^ 2 := by
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl; have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hW := (optSplit_denom_pos hl hm).ne'
  rw [← sideRad_sq l, ← sideRad_sq m, two_sub_optSplit hl hm, optSplit]
  field_simp [hl0.ne', hm0.ne', hW]

private lemma optSplit_cubic_val {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) :
    ((12 * (l : ℝ) ^ 2 + 1) / (96 * (l : ℝ) ^ 2)) * optSplit l m ^ 3 +
      ((12 * (m : ℝ) ^ 2 + 1) / (96 * (m : ℝ) ^ 2)) * (2 - optSplit l m) ^ 3 =
      twoSideError l m := by
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl; have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  let W := (m : ℝ) * sideRad l + (l : ℝ) * sideRad m
  have hW : W ≠ 0 := (optSplit_denom_pos hl hm).ne'
  rw [twoSideError_eq_sideRad, ← sideRad_sq l, ← sideRad_sq m, two_sub_optSplit hl hm, optSplit]
  change (sideRad l ^ 2 / (96 * (l : ℝ) ^ 2)) * (2 * (l : ℝ) * sideRad m / W) ^ 3 +
      (sideRad m ^ 2 / (96 * (m : ℝ) ^ 2)) * (2 * (m : ℝ) * sideRad l / W) ^ 3 =
      (sideRad l ^ 2 * sideRad m ^ 2) / (12 * W ^ 2)
  field_simp [hl0.ne', hm0.ne', hW]; ring

/-- Cross-bisector between the rightmost $S_1$-point and leftmost $S_2$-point of `twoSideSet l m`
coincides with the optimal split point $4 \ell \, u(\ell, m)$. -/
theorem crossBisector_twoSide_extremal {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) :
    crossBisector ((2 * (l : ℝ) - 1) * twoSideU l m / 2)
      (2 - (2 * (m : ℝ) - 1) * twoSideV l m / 2) = 4 * (l : ℝ) * twoSideU l m := by
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl; have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hd_mem := optSplit_mem_Ioo hl hm
  have hu := twoSideU_eq_optSplit hl hm; have hv := twoSideV_eq_optSplit hl hm
  rw [show 4 * (l : ℝ) * twoSideU l m = optSplit l m by rw [hu]; field_simp [hl0.ne']]
  let a := (2 * (l : ℝ) - 1) * twoSideU l m / 2; let b := 2 - (2 * (m : ℝ) - 1) * twoSideV l m / 2
  have ha_lt : a < 1 / 2 := by
    dsimp [a]; rw [hu, show (2 * (l : ℝ) - 1) * (optSplit l m / (4 * (l : ℝ))) / 2 =
      (2 * (l : ℝ) - 1) * optSplit l m / (8 * (l : ℝ)) by ring, div_lt_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ l := by exact_mod_cast hl
    nlinarith [hd_mem.1, hd_mem.2]
  have hb_gt : 3 / 2 < b := by
    dsimp [b]; rw [hv]
    have hlt : (2 * (m : ℝ) - 1) * ((2 - optSplit l m) / (4 * (m : ℝ))) / 2 < 1 / 2 := by
      rw [show (2 * (m : ℝ) - 1) * ((2 - optSplit l m) / (4 * (m : ℝ))) / 2 =
          (2 * (m : ℝ) - 1) * (2 - optSplit l m) / (8 * (m : ℝ)) by ring,
        div_lt_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith [hd_mem.1, hd_mem.2]
    linarith
  refine ((crossBisector_eq_iff (a := a) (b := b) (x := optSplit l m) (by linarith)).1 ?_).symm
  have h1 : sqDistBase (optSplit l m) (sideS1Pt a) =
      6 * (((12 * (l : ℝ) ^ 2 + 1) / (96 * (l : ℝ) ^ 2)) * optSplit l m ^ 2) := by
    rw [sqDistBase_sideS1Pt_decomp]; dsimp [a]; rw [hu]; field_simp [hl0.ne']; ring
  have h2 : sqDistBase (optSplit l m) (sideS2Pt b) =
      6 * (((12 * (m : ℝ) ^ 2 + 1) / (96 * (m : ℝ) ^ 2)) * (2 - optSplit l m) ^ 2) := by
    rw [sqDistBase_sideS2Pt_decomp]; dsimp [b]; rw [hv]; field_simp [hm0.ne']; ring
  rw [h1, h2, optSplit_stationary hl hm]

/-- Every element of `gridS1Set l (twoSideU l m)` lies in `sideS1` with horizontal coordinate
strictly below $1/2$. -/
lemma gridS1Set_twoSideU_coord_lt_half {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m)
    {p : Plane} (hp : p ∈ gridS1Set l (twoSideU l m)) :
    p ∈ sideS1 ∧ p 0 < 1 / 2 := by
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl; have hd := optSplit_mem_Ioo hl hm
  rw [gridS1Set_def, Finset.mem_image] at hp; rcases hp with ⟨i, hi, rfl⟩
  rw [Finset.mem_Icc] at hi
  have hi1 : (1 : ℝ) ≤ i := Nat.one_le_cast.2 hi.1; have hil : (i : ℝ) ≤ l := Nat.cast_le.2 hi.2
  rw [twoSideU_eq_optSplit hl hm]; simp only [mem_sideS1_iff, sideS1Pt_zero, sideS1Pt_one]
  have hlt : (2 * (i : ℝ) - 1) * (optSplit l m / (4 * (l : ℝ))) / 2 < 1 / 2 := by
    rw [show (2 * (i : ℝ) - 1) * (optSplit l m / (4 * (l : ℝ))) / 2 =
      (2 * (i : ℝ) - 1) * optSplit l m / (8 * (l : ℝ)) by ring, div_lt_iff₀ (by positivity)]
    nlinarith [hd.1, hd.2]
  have hnn : 0 ≤ (2 * (i : ℝ) - 1) * (optSplit l m / (4 * (l : ℝ))) / 2 := by
    have : 0 ≤ optSplit l m / (4 * (l : ℝ)) := div_nonneg hd.1.le (by positivity)
    nlinarith
  exact ⟨⟨hnn, by linarith, trivial⟩, hlt⟩

/-- Every element of `gridS2Set m (twoSideV l m)` lies in `sideS2` with horizontal coordinate
strictly above $3/2$. -/
lemma gridS2Set_twoSideV_coord_gt_three_halves {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m)
    {q : Plane} (hq : q ∈ gridS2Set m (twoSideV l m)) :
    q ∈ sideS2 ∧ 3 / 2 < q 0 := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm; have hd := optSplit_mem_Ioo hl hm
  rw [gridS2Set_def, Finset.mem_image] at hq; rcases hq with ⟨j, hj, rfl⟩
  rw [Finset.mem_Icc] at hj
  have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.2 hj.1; have hjm : (j : ℝ) ≤ m := Nat.cast_le.2 hj.2
  rw [twoSideV_eq_optSplit hl hm]; simp only [mem_sideS2_iff, sideS2Pt_zero, sideS2Pt_one]
  have hlt : (2 * (j : ℝ) - 1) * ((2 - optSplit l m) / (4 * (m : ℝ))) / 2 < 1 / 2 := by
    rw [show (2 * (j : ℝ) - 1) * ((2 - optSplit l m) / (4 * (m : ℝ))) / 2 =
      (2 * (j : ℝ) - 1) * (2 - optSplit l m) / (8 * (m : ℝ)) by ring, div_lt_iff₀ (by positivity)]
    nlinarith [hd.1, hd.2]
  have hnn : 0 ≤ (2 * (j : ℝ) - 1) * ((2 - optSplit l m) / (4 * (m : ℝ))) / 2 := by
    have : 0 ≤ (2 - optSplit l m) / (4 * (m : ℝ)) :=
      div_nonneg (by linarith [hd.2]) (by positivity)
    nlinarith
  exact ⟨⟨by linarith, by linarith, trivial⟩, by linarith⟩

/-- `twoSideSet l m` lies inside `constraintSet` for all $\ell, m \ge 1$. -/
theorem twoSideSet_subset_constraintSet {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) :
    (twoSideSet l m : Set Plane) ⊆ constraintSet := fun _ hp ↦ by
  rw [Finset.mem_coe, twoSideSet, Finset.mem_union] at hp
  exact hp.elim (fun h ↦ Or.inl (gridS1Set_twoSideU_coord_lt_half hl hm h).1)
    (fun h ↦ Or.inr (gridS2Set_twoSideV_coord_gt_three_halves hl hm h).1)

/-- The $S_1$ and $S_2$ components of `twoSideSet l m` are disjoint for all $\ell, m \ge 1$. -/
theorem disjoint_gridS1Set_gridS2Set_twoSide {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) :
    Disjoint (gridS1Set l (twoSideU l m)) (gridS2Set m (twoSideV l m)) :=
  Finset.disjoint_left.2 fun _ hp1 hp2 ↦ by
    linarith [(gridS1Set_twoSideU_coord_lt_half hl hm hp1).2,
      (gridS2Set_twoSideV_coord_gt_three_halves hl hm hp2).2]

/-- `twoSideSet l m` has exact cardinality $\ell + m$ for all $\ell, m \ge 1$. -/
theorem card_twoSideSet {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) :
    (twoSideSet l m).card = l + m := by
  rw [twoSideSet, Finset.card_union_of_disjoint (disjoint_gridS1Set_gridS2Set_twoSide hl hm),
    card_gridS1Set (twoSideU_pos hl hm).ne', card_gridS2Set (twoSideV_pos hl hm).ne']

/-- Intersection of `twoSideSet l m` with `sideS1` equals `gridS1Set l (twoSideU l m)`. -/
theorem twoSideSet_inter_sideS1 {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) :
    (twoSideSet l m : Set Plane) ∩ sideS1 = (gridS1Set l (twoSideU l m) : Set Plane) := by
  ext p; simp only [Set.mem_inter_iff, Finset.mem_coe, twoSideSet, Finset.mem_union]
  refine ⟨fun ⟨h, hs1⟩ ↦ h.elim id fun hp2 ↦ by
    linarith [(gridS2Set_twoSideV_coord_gt_three_halves hl hm hp2).2, (mem_sideS1_iff.1 hs1).2.1],
    fun hp1 ↦ ⟨Or.inl hp1, (gridS1Set_twoSideU_coord_lt_half hl hm hp1).1⟩⟩

/-- Intersection of `twoSideSet l m` with `sideS2` equals `gridS2Set m (twoSideV l m)`. -/
theorem twoSideSet_inter_sideS2 {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) :
    (twoSideSet l m : Set Plane) ∩ sideS2 = (gridS2Set m (twoSideV l m) : Set Plane) := by
  ext q; simp only [Set.mem_inter_iff, Finset.mem_coe, twoSideSet, Finset.mem_union]
  refine ⟨fun ⟨h, hs2⟩ ↦ h.elim (fun hq1 ↦ by
    linarith [(gridS1Set_twoSideU_coord_lt_half hl hm hq1).2, (mem_sideS2_iff.1 hs2).1]) id,
    fun hq2 ↦ ⟨Or.inr hq2, (gridS2Set_twoSideV_coord_gt_three_halves hl hm hq2).1⟩⟩

/-! ### 2. Master Two-Side $(\ell, m)$ Variational Theorem -/

private lemma exists_unique_twoSide_split {A' B' : Finset Plane}
    (hA' : A'.Nonempty) (hB' : B'.Nonempty)
    (hAS1 : (A' : Set Plane) ⊆ sideS1) (hBS2 : (B' : Set Plane) ⊆ sideS2)
    (hA_half : ∀ p ∈ A', p 0 ≤ 1 / 2) (hB_half : ∀ q ∈ B', 3 / 2 ≤ q 0) :
    ∃ d ∈ Set.Ioo (0 : ℝ) 2,
      B'.inf' hB' (fun q ↦ sqDistBase d q) = A'.inf' hA' (fun p ↦ sqDistBase d p) ∧
      (∀ d' : ℝ, B'.inf' hB' (fun q ↦ sqDistBase d' q) =
        A'.inf' hA' (fun p ↦ sqDistBase d' p) → d' = d) ∧
      distortionError baseUniformMeasure ((A' ∪ B' : Finset Plane) : Set Plane) =
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..d, A'.inf' hA' (fun p ↦ sqDistBase x p)) +
          (1 / 2 : ℝ) * ∫ x in d..2, B'.inf' hB' (fun q ↦ sqDistBase x q) := by
  let φ : ℝ → ℝ := fun x ↦
    B'.inf' hB' (fun q ↦ sqDistBase x q) - A'.inf' hA' (fun p ↦ sqDistBase x p)
  have hφ_cont : Continuous φ :=
    (continuous_finset_inf'_real hB' fun q _ ↦ continuous_sqDistBase_left q).sub
      (continuous_finset_inf'_real hA' fun p _ ↦ continuous_sqDistBase_left p)
  have hφ_anti : StrictAnti φ := fun x y hxy ↦ by
    obtain ⟨q₀, hq₀, hq₀_eq⟩ := Finset.exists_mem_eq_inf' hB' (fun q ↦ sqDistBase x q)
    obtain ⟨p₁, hp₁, hp₁_eq⟩ := Finset.exists_mem_eq_inf' hA' (fun p ↦ sqDistBase y p)
    have hB_y := Finset.inf'_le (fun q ↦ sqDistBase y q) hq₀
    have hA_x := Finset.inf'_le (fun p ↦ sqDistBase x p) hp₁
    have hdiff_id : (sqDistBase y q₀ - sqDistBase x q₀) + (sqDistBase x p₁ - sqDistBase y p₁) =
        -2 * (q₀ 0 - p₁ 0) * (y - x) := by
      simp only [sqDistBase_eq_dist_sq, dist_sq_plane, embedBase_zero, embedBase_one]; ring
    dsimp [φ]; nlinarith [hA_half p₁ hp₁, hB_half q₀ hq₀]
  have hφ0_pos : 0 < φ 0 := by
    obtain ⟨q₀, hq₀, hq₀_eq⟩ := Finset.exists_mem_eq_inf' hB' (fun q ↦ sqDistBase 0 q)
    obtain ⟨p₀, hp₀⟩ := id hA'
    have hq₀_s2 := mem_sideS2_iff.1 (hBS2 hq₀); have hp₀_s1 := mem_sideS1_iff.1 (hAS1 hp₀)
    have hB0 : 3 ≤ sqDistBase 0 q₀ := by
      rw [show q₀ = sideS2Pt (q₀ 0) by rw [← pt_eta q₀, hq₀_s2.2.2]; rfl, sqDistBase_sideS2Pt]
      nlinarith [hB_half q₀ hq₀, hq₀_s2.2.1, sq_nonneg (q₀ 0 - 3 / 2)]
    have hA0 : A'.inf' hA' (fun p ↦ sqDistBase 0 p) ≤ 1 := by
      refine (Finset.inf'_le (fun p ↦ sqDistBase 0 p) hp₀).trans ?_
      rw [show p₀ = sideS1Pt (p₀ 0) by rw [← pt_eta p₀, hp₀_s1.2.2]; rfl, sqDistBase_sideS1Pt]
      nlinarith [hp₀_s1.1, hA_half p₀ hp₀]
    dsimp [φ]; linarith
  have hφ2_neg : φ 2 < 0 := by
    obtain ⟨p₀, hp₀, hp₀_eq⟩ := Finset.exists_mem_eq_inf' hA' (fun p ↦ sqDistBase 2 p)
    obtain ⟨q₀, hq₀⟩ := id hB'
    have hp₀_s1 := mem_sideS1_iff.1 (hAS1 hp₀); have hq₀_s2 := mem_sideS2_iff.1 (hBS2 hq₀)
    have hA2 : 3 ≤ sqDistBase 2 p₀ := by
      rw [show p₀ = sideS1Pt (p₀ 0) by rw [← pt_eta p₀, hp₀_s1.2.2]; rfl, sqDistBase_sideS1Pt]
      nlinarith [hp₀_s1.1, hA_half p₀ hp₀, sq_nonneg (p₀ 0 - 1 / 2)]
    have hB2 : B'.inf' hB' (fun q ↦ sqDistBase 2 q) ≤ 1 := by
      refine (Finset.inf'_le (fun q ↦ sqDistBase 2 q) hq₀).trans ?_
      rw [show q₀ = sideS2Pt (q₀ 0) by rw [← pt_eta q₀, hq₀_s2.2.2]; rfl, sqDistBase_sideS2Pt]
      nlinarith [hB_half q₀ hq₀, hq₀_s2.2.1]
    dsimp [φ]; linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc ((-φ) 0) ((-φ) 2) :=
    ⟨by simp only [Pi.neg_apply]; linarith, by simp only [Pi.neg_apply]; linarith⟩
  obtain ⟨d, hd_Icc, hd_neg⟩ :=
    intermediate_value_Icc (a := (0 : ℝ)) (b := 2) (by norm_num) hφ_cont.neg.continuousOn h0_mem
  have hd_zero : φ d = 0 := neg_eq_zero.1 hd_neg
  have hd_pos : 0 < d := lt_of_le_of_ne hd_Icc.1 (fun h ↦ by subst h; linarith)
  have hd_lt2 : d < 2 := lt_of_le_of_ne hd_Icc.2 (fun h ↦ by subst h; linarith)
  have hAB : (A' ∪ B').Nonempty := hA'.mono Finset.subset_union_left
  refine ⟨d, ⟨hd_pos, hd_lt2⟩, sub_eq_zero.1 hd_zero, fun d' hd' ↦ ?_, ?_⟩
  · rcases lt_trichotomy d' d with hlt | heq | hgt
    · linarith [hφ_anti hlt, sub_eq_zero.2 hd']
    · exact heq
    · linarith [hφ_anti hgt, sub_eq_zero.2 hd']
  · rw [distortionError_baseUniformMeasure_finset hAB]
    have hcont_AB := continuous_finset_inf'_real hAB fun r _ ↦ continuous_sqDistBase_left r
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_AB.intervalIntegrable 0 d) (hcont_AB.intervalIntegrable d 2), mul_add]
    congr 2
    · refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hd_pos.le] at hx; rw [Finset.inf'_union hA' hB']
      exact min_eq_left (sub_nonneg.1 (hd_zero ▸ hφ_anti.antitone hx.2))
    · refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hd_lt2.le] at hx; rw [Finset.inf'_union hA' hB']
      have hle : φ x ≤ 0 := hd_zero ▸ hφ_anti.antitone hx.1
      exact min_eq_right (by dsimp [φ] at hle; linarith)

/-- Exact distortion error of `twoSideSet l m` equals `twoSideError l m` for all $\ell, m \ge 1$. -/
theorem paperDistortion_twoSideSet {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) :
    paperDistortion (twoSideSet l m : Set Plane) = twoSideError l m := by
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  let A₀ := gridS1Set l (twoSideU l m); let B₀ := gridS2Set m (twoSideV l m)
  have hA₀ := gridS1Set_nonempty hl (twoSideU l m)
  have hB₀ := gridS2Set_nonempty hm (twoSideV l m)
  obtain ⟨d, -, -, hd_uniq, hdist_split⟩ := exists_unique_twoSide_split hA₀ hB₀
    (fun _ hp ↦ (gridS1Set_twoSideU_coord_lt_half hl hm hp).1)
    (fun _ hq ↦ (gridS2Set_twoSideV_coord_gt_three_halves hl hm hq).1)
    (fun _ hp ↦ (gridS1Set_twoSideU_coord_lt_half hl hm hp).2.le)
    (fun _ hq ↦ (gridS2Set_twoSideV_coord_gt_three_halves hl hm hq).2.le)
  let d₀ := optSplit l m
  have hd₀_Ioo := optSplit_mem_Ioo hl hm
  let a_l := (2 * (l : ℝ) - 1) * twoSideU l m / 2
  let b_m := 2 - (2 * (m : ℝ) - 1) * twoSideV l m / 2
  have hA₀_at_d₀ : A₀.inf' hA₀ (fun p ↦ sqDistBase d₀ p) = sqDistBase d₀ (sideS1Pt a_l) := by
    refine le_antisymm (Finset.inf'_le (fun p ↦ sqDistBase d₀ p)
      (Finset.mem_image.2 ⟨l, Finset.mem_Icc.2 ⟨hl, le_rfl⟩, rfl⟩))
      (Finset.le_inf' hA₀ _ fun p hp ↦ ?_)
    rcases Finset.mem_image.1 hp with ⟨i, hi, rfl⟩
    have hil : (i : ℝ) ≤ l := Nat.cast_le.2 (Finset.mem_Icc.1 hi).2
    rw [sqDistBase_sideS1Pt_decomp, sqDistBase_sideS1Pt_decomp]; dsimp [a_l]
    rw [twoSideU_eq_optSplit hl hm]
    have h1 : 4 * ((2 * (i : ℝ) - 1) * (d₀ / (4 * (l : ℝ))) / 2) ≤
        4 * ((2 * (l : ℝ) - 1) * (d₀ / (4 * (l : ℝ))) / 2) := by
      have : 0 ≤ d₀ / (4 * (l : ℝ)) := div_nonneg hd₀_Ioo.1.le (by positivity)
      nlinarith
    have h2 : 4 * ((2 * (l : ℝ) - 1) * (d₀ / (4 * (l : ℝ))) / 2) < d₀ := by
      rw [show 4 * ((2 * (l : ℝ) - 1) * (d₀ / (4 * (l : ℝ))) / 2) =
        (2 * (l : ℝ) - 1) * d₀ / (2 * (l : ℝ)) by field_simp [hl0.ne'],
        div_lt_iff₀ (by positivity)]
      nlinarith [hd₀_Ioo.1]
    nlinarith
  have hB₀_at_d₀ : B₀.inf' hB₀ (fun q ↦ sqDistBase d₀ q) = sqDistBase d₀ (sideS2Pt b_m) := by
    refine le_antisymm (Finset.inf'_le (fun q ↦ sqDistBase d₀ q)
      (Finset.mem_image.2 ⟨m, Finset.mem_Icc.2 ⟨hm, le_rfl⟩, rfl⟩))
      (Finset.le_inf' hB₀ _ fun q hq ↦ ?_)
    rcases Finset.mem_image.1 hq with ⟨j, hj, rfl⟩
    have hjm : (j : ℝ) ≤ m := Nat.cast_le.2 (Finset.mem_Icc.1 hj).2
    rw [sqDistBase_sideS2Pt_decomp, sqDistBase_sideS2Pt_decomp]; dsimp [b_m]
    rw [twoSideV_eq_optSplit hl hm]
    have h1 : 4 * (2 - (2 * (m : ℝ) - 1) * ((2 - d₀) / (4 * (m : ℝ))) / 2) - 6 ≤
        4 * (2 - (2 * (j : ℝ) - 1) * ((2 - d₀) / (4 * (m : ℝ))) / 2) - 6 := by
      have : 0 ≤ (2 - d₀) / (4 * (m : ℝ)) := div_nonneg (by linarith [hd₀_Ioo.2]) (by positivity)
      nlinarith
    have h2 : d₀ < 4 * (2 - (2 * (m : ℝ) - 1) * ((2 - d₀) / (4 * (m : ℝ))) / 2) - 6 := by
      rw [show 4 * (2 - (2 * (m : ℝ) - 1) * ((2 - d₀) / (4 * (m : ℝ))) / 2) - 6 =
        2 - (2 * (m : ℝ) - 1) * (2 - d₀) / (2 * (m : ℝ)) by field_simp [hm0.ne']; ring]
      have : (2 * (m : ℝ) - 1) * (2 - d₀) / (2 * (m : ℝ)) < 2 - d₀ := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith [hd₀_Ioo.2]
      linarith
    nlinarith
  have hd₀_bal : B₀.inf' hB₀ (fun q ↦ sqDistBase d₀ q) =
      A₀.inf' hA₀ (fun p ↦ sqDistBase d₀ p) := by
    rw [hA₀_at_d₀, hB₀_at_d₀]
    have h1 : sqDistBase d₀ (sideS1Pt a_l) =
        6 * (((12 * (l : ℝ) ^ 2 + 1) / (96 * (l : ℝ) ^ 2)) * d₀ ^ 2) := by
      rw [sqDistBase_sideS1Pt_decomp]; dsimp [a_l, d₀]; rw [twoSideU_eq_optSplit hl hm]
      field_simp [hl0.ne']; ring
    have h2 : sqDistBase d₀ (sideS2Pt b_m) =
        6 * (((12 * (m : ℝ) ^ 2 + 1) / (96 * (m : ℝ) ^ 2)) * (2 - d₀) ^ 2) := by
      rw [sqDistBase_sideS2Pt_decomp]; dsimp [b_m, d₀]; rw [twoSideV_eq_optSplit hl hm]
      field_simp [hm0.ne']; ring
    rw [h1, h2, optSplit_stationary hl hm]
  change distortionError baseUniformMeasure ((A₀ ∪ B₀ : Finset Plane) : Set Plane) =
    twoSideError l m
  rw [hdist_split, (hd_uniq d₀ hd₀_bal).symm]
  have hA₀_grid : A₀ = gridS1Set l (d₀ / (4 * (l : ℝ))) := by
    dsimp [A₀, d₀]; rw [twoSideU_eq_optSplit hl hm]
  have hB₀_grid : B₀ = gridS2Set m ((2 - d₀) / (4 * (m : ℝ))) := by
    dsimp [B₀, d₀]; rw [twoSideV_eq_optSplit hl hm]
  rw [intervalIntegral.integral_congr (fun x _ ↦ Finset.inf'_congr _ hA₀_grid fun _ _ ↦ rfl),
    intervalIntegral.integral_congr (fun x _ ↦ Finset.inf'_congr _ hB₀_grid fun _ _ ↦ rfl),
    integral_gridS1Set_optStep hl hd₀_Ioo.1.le, integral_gridS2Set_optStep hm hd₀_Ioo.2.le,
    ← optSplit_cubic_val hl hm]
  ring

private def clampS1 (p : Plane) : Plane := sideS1Pt (min (max (p 0) 0) (1 / 2))

private def clampS2 (q : Plane) : Plane := sideS2Pt (max (min (q 0) 2) (3 / 2))

private lemma clampS1_mem_and_le {p : Plane} (hp : p ∈ sideS1) :
    clampS1 p ∈ sideS1 ∧ (clampS1 p) 0 ≤ 1 / 2 ∧
      (p 0 ≤ 1 / 2 → clampS1 p = p) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 2, sqDistBase x (clampS1 p) ≤ sqDistBase x p := by
  have hs1 := mem_sideS1_iff.1 hp
  have hp_eta : p = sideS1Pt (p 0) := by rw [← pt_eta p, hs1.2.2]; rfl
  have hmax : max (p 0) 0 = p 0 := max_eq_left hs1.1
  refine ⟨?_, min_le_right _ _, fun hle ↦ by dsimp [clampS1]; rw [hmax, min_eq_left hle, ← hp_eta],
    fun x hx ↦ ?_⟩
  · dsimp [clampS1]; rw [hmax, mem_sideS1_iff]
    exact ⟨le_min hs1.1 (by norm_num), (min_le_right _ _).trans (by norm_num), rfl⟩
  · dsimp [clampS1]; rw [hmax]
    rcases le_or_gt (p 0) (1 / 2) with hle | hgt
    · rw [min_eq_left hle, ← hp_eta]
    · rw [min_eq_right hgt.le, hp_eta]; exact (sqDistBase_sideS1Pt_half_lt hgt hx).le

private lemma clampS2_mem_and_le {q : Plane} (hq : q ∈ sideS2) :
    clampS2 q ∈ sideS2 ∧ 3 / 2 ≤ (clampS2 q) 0 ∧
      (3 / 2 ≤ q 0 → clampS2 q = q) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 2, sqDistBase x (clampS2 q) ≤ sqDistBase x q := by
  have hs2 := mem_sideS2_iff.1 hq
  have hq_eta : q = sideS2Pt (q 0) := by rw [← pt_eta q, hs2.2.2]; rfl
  have hmin : min (q 0) 2 = q 0 := min_eq_left hs2.2.1
  refine ⟨?_, le_max_right _ _, fun hge ↦ by dsimp [clampS2]; rw [hmin, max_eq_left hge, ← hq_eta],
    fun x hx ↦ ?_⟩
  · dsimp [clampS2]; rw [hmin, mem_sideS2_iff]
    exact ⟨(by norm_num : (1 : ℝ) ≤ 3 / 2).trans (le_max_right _ _),
      max_le hs2.2.1 (by norm_num), rfl⟩
  · dsimp [clampS2]; rw [hmin]
    rcases le_or_gt (3 / 2) (q 0) with hge | hlt
    · rw [max_eq_left hge, ← hq_eta]
    · rw [max_eq_right hlt.le, hq_eta]; exact (sqDistBase_sideS2Pt_three_halves_lt hlt hx).le

/-- Master two-side optimality and uniqueness theorem: for any $\ell, m \ge 1$ and nonempty
$A \subseteq S_1$, $B \subseteq S_2$ with $\mathrm{card}(A) \le \ell$ and
$\mathrm{card}(B) \le m$, `paperDistortion (A ∪ B)` is at least `twoSideError l m`, with equality
if and only if $A = \mathrm{gridS1Set}\,\ell\,(u(\ell, m))$ and
$B = \mathrm{gridS2Set}\,m\,(v(\ell, m))$. -/
theorem paperDistortion_twoSide_ge_and_eq_iff {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m)
    {A B : Finset Plane} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAS1 : (A : Set Plane) ⊆ sideS1) (hBS2 : (B : Set Plane) ⊆ sideS2)
    (hAcard : A.card ≤ l) (hBcard : B.card ≤ m) :
    twoSideError l m ≤ paperDistortion ((A ∪ B : Finset Plane) : Set Plane) ∧
      (paperDistortion ((A ∪ B : Finset Plane) : Set Plane) = twoSideError l m ↔
        A = gridS1Set l (twoSideU l m) ∧ B = gridS2Set m (twoSideV l m)) := by
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  let A' : Finset Plane := A.image clampS1; let B' : Finset Plane := B.image clampS2
  have hA' : A'.Nonempty := hA.image _; have hB' : B'.Nonempty := hB.image _
  have hA'S1 : (A' : Set Plane) ⊆ sideS1 := fun p hp ↦ by
    rcases Finset.mem_image.1 hp with ⟨p₀, hp₀, rfl⟩; exact (clampS1_mem_and_le (hAS1 hp₀)).1
  have hB'S2 : (B' : Set Plane) ⊆ sideS2 := fun q hq ↦ by
    rcases Finset.mem_image.1 hq with ⟨q₀, hq₀, rfl⟩; exact (clampS2_mem_and_le (hBS2 hq₀)).1
  have hA'half : ∀ p ∈ A', p 0 ≤ 1 / 2 := fun p hp ↦ by
    rcases Finset.mem_image.1 hp with ⟨p₀, hp₀, rfl⟩; exact (clampS1_mem_and_le (hAS1 hp₀)).2.1
  have hB'half : ∀ q ∈ B', 3 / 2 ≤ q 0 := fun q hq ↦ by
    rcases Finset.mem_image.1 hq with ⟨q₀, hq₀, rfl⟩; exact (clampS2_mem_and_le (hBS2 hq₀)).2.1
  have hAB : (A ∪ B).Nonempty := hA.mono Finset.subset_union_left
  have hA'B' : (A' ∪ B').Nonempty := hA'.mono Finset.subset_union_left
  have hclamp_le : distortionError baseUniformMeasure ((A' ∪ B' : Finset Plane) : Set Plane) ≤
      distortionError baseUniformMeasure ((A ∪ B : Finset Plane) : Set Plane) := by
    rw [distortionError_baseUniformMeasure_finset hA'B',
      distortionError_baseUniformMeasure_finset hAB]
    refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_finset_inf'_real hA'B' fun r _ ↦
        continuous_sqDistBase_left r).intervalIntegrable 0 2)
      ((continuous_finset_inf'_real hAB fun r _ ↦
        continuous_sqDistBase_left r).intervalIntegrable 0 2)
      fun x hx ↦ Finset.le_inf' hAB _ fun r hr ↦ ?_) (by norm_num)
    rcases Finset.mem_union.1 hr with hrA | hrB
    · exact (Finset.inf'_le (fun w ↦ sqDistBase x w)
        (Finset.mem_union_left B' (Finset.mem_image_of_mem clampS1 hrA))).trans
        ((clampS1_mem_and_le (hAS1 hrA)).2.2.2 x hx)
    · exact (Finset.inf'_le (fun w ↦ sqDistBase x w)
        (Finset.mem_union_right A' (Finset.mem_image_of_mem clampS2 hrB))).trans
        ((clampS2_mem_and_le (hBS2 hrB)).2.2.2 x hx)
  obtain ⟨d, hd_Ioo, -, -, hdist_split⟩ :=
    exists_unique_twoSide_split hA' hB' hA'S1 hB'S2 hA'half hB'half
  obtain ⟨hS1_ge, hS1_eq⟩ :=
    integral_sideS1_ge_and_eq_iff hl hd_Ioo.1.le hA' hA'S1 (Finset.card_image_le.trans hAcard)
  obtain ⟨hS2_ge, hS2_eq⟩ :=
    integral_sideS2_ge_and_eq_iff hm hd_Ioo.2.le hB' hB'S2 (Finset.card_image_le.trans hBcard)
  let p_c := (12 * (l : ℝ) ^ 2 + 1) / (96 * (l : ℝ) ^ 2)
  let q_c := (12 * (m : ℝ) ^ 2 + 1) / (96 * (m : ℝ) ^ 2)
  let d₀ := optSplit l m
  have hd₀_Ioo := optSplit_mem_Ioo hl hm
  have hp_pos : 0 < p_c := by dsimp [p_c]; positivity
  have hq_pos : 0 < q_c := by dsimp [q_c]; positivity
  have hcubic_diff : (p_c * d ^ 3 + q_c * (2 - d) ^ 3) - twoSideError l m =
      (d - d₀) ^ 2 * (p_c * (d + 2 * d₀) + q_c * (2 - d + 2 * (2 - d₀))) := by
    rw [← optSplit_cubic_val hl hm]
    linear_combination 3 * (d - d₀) * optSplit_stationary hl hm
  have hfactor_pos : 0 < p_c * (d + 2 * d₀) + q_c * (2 - d + 2 * (2 - d₀)) := by
    have : 0 < d + 2 * d₀ := by linarith [hd_Ioo.1, hd₀_Ioo.1]
    have : 0 < 2 - d + 2 * (2 - d₀) := by linarith [hd_Ioo.2, hd₀_Ioo.2]
    positivity
  have hcubic_nonneg : 0 ≤ (d - d₀) ^ 2 * (p_c * (d + 2 * d₀) + q_c * (2 - d + 2 * (2 - d₀))) :=
    mul_nonneg (sq_nonneg _) hfactor_pos.le
  have hS1_ge' : p_c * d ^ 3 ≤
      (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..d, A'.inf' hA' (fun p ↦ sqDistBase x p) := by
    have hmul : p_c * d ^ 3 = d ^ 3 * (12 * (l : ℝ) ^ 2 + 1) / (96 * (l : ℝ) ^ 2) := by
      dsimp [p_c]; ring
    exact hmul.symm ▸ hS1_ge
  have hS2_ge' : q_c * (2 - d) ^ 3 ≤
      (1 / 2 : ℝ) * ∫ x in d..2, B'.inf' hB' (fun q ↦ sqDistBase x q) := by
    have hmul : q_c * (2 - d) ^ 3 = (2 - d) ^ 3 * (12 * (m : ℝ) ^ 2 + 1) / (96 * (m : ℝ) ^ 2) := by
      dsimp [q_c]; ring
    exact hmul.symm ▸ hS2_ge
  refine ⟨by change twoSideError l m ≤ distortionError baseUniformMeasure _; linarith,
    ⟨fun heq ↦ ?_, fun ⟨hAe, hBe⟩ ↦ hAe ▸ hBe ▸ paperDistortion_twoSideSet hl hm⟩⟩
  change distortionError baseUniformMeasure ((A ∪ B : Finset Plane) : Set Plane) =
    twoSideError l m at heq
  have hsq0 : (d - d₀) ^ 2 * (p_c * (d + 2 * d₀) + q_c * (2 - d + 2 * (2 - d₀))) = 0 := by
    linarith [hclamp_le, hdist_split, hS1_ge', hS2_ge', hcubic_diff]
  have hd_eq_d₀ : d = d₀ :=
    sub_eq_zero.1 (sq_eq_zero_iff.1 ((mul_eq_zero.1 hsq0).resolve_right hfactor_pos.ne'))
  have hA'_int_eq : (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..d, A'.inf' hA' (fun p ↦ sqDistBase x p)) =
      d ^ 3 * (12 * (l : ℝ) ^ 2 + 1) / (96 * (l : ℝ) ^ 2) := by
    have h1 : (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..d, A'.inf' hA' (fun p ↦ sqDistBase x p)) =
        p_c * d ^ 3 := by linarith [hclamp_le, hdist_split, hS1_ge', hS2_ge', hcubic_diff, hsq0]
    rw [h1]; dsimp [p_c]; ring
  have hB'_int_eq : (1 / 2 : ℝ) * (∫ x in d..2, B'.inf' hB' (fun q ↦ sqDistBase x q)) =
      (2 - d) ^ 3 * (12 * (m : ℝ) ^ 2 + 1) / (96 * (m : ℝ) ^ 2) := by
    have h1 : (1 / 2 : ℝ) * (∫ x in d..2, B'.inf' hB' (fun q ↦ sqDistBase x q)) =
        q_c * (2 - d) ^ 3 := by
      linarith [hclamp_le, hdist_split, hS1_ge', hS2_ge', hcubic_diff, hsq0]
    rw [h1]; dsimp [q_c]; ring
  have hA'_eq : A' = gridS1Set l (twoSideU l m) := by
    rw [(hS1_eq hd_Ioo.1).1 hA'_int_eq, hd_eq_d₀, ← twoSideU_eq_optSplit hl hm]
  have hB'_eq : B' = gridS2Set m (twoSideV l m) := by
    rw [(hS2_eq hd_Ioo.2).1 hB'_int_eq, hd_eq_d₀, ← twoSideV_eq_optSplit hl hm]
  have hA_fix : ∀ p ∈ A, clampS1 p = p := fun p hp ↦
    (clampS1_mem_and_le (hAS1 hp)).2.2.1 <| by
      by_contra hgt; push Not at hgt
      have hmem : clampS1 p ∈ gridS1Set l (twoSideU l m) :=
        hA'_eq ▸ Finset.mem_image_of_mem clampS1 hp
      have hc0 : (clampS1 p) 0 = 1 / 2 := by
        dsimp [clampS1]; rw [max_eq_left (mem_sideS1_iff.1 (hAS1 hp)).1, min_eq_right hgt.le]
      linarith [(gridS1Set_twoSideU_coord_lt_half hl hm hmem).2]
  have hB_fix : ∀ q ∈ B, clampS2 q = q := fun q hq ↦
    (clampS2_mem_and_le (hBS2 hq)).2.2.1 <| by
      by_contra hlt; push Not at hlt
      have hmem : clampS2 q ∈ gridS2Set m (twoSideV l m) :=
        hB'_eq ▸ Finset.mem_image_of_mem clampS2 hq
      have hc0 : (clampS2 q) 0 = 3 / 2 := by
        dsimp [clampS2]; rw [min_eq_left (mem_sideS2_iff.1 (hBS2 hq)).2.1, max_eq_right hlt.le]
      linarith [(gridS2Set_twoSideV_coord_gt_three_halves hl hm hmem).2]
  refine ⟨?_, ?_⟩
  · rw [← hA'_eq]; ext w; simp only [A', Finset.mem_image]
    exact ⟨fun hw ↦ ⟨w, hw, hA_fix w hw⟩, fun ⟨p, hp, hp_eq⟩ ↦ by rwa [← hp_eq, hA_fix p hp]⟩
  · rw [← hB'_eq]; ext w; simp only [B', Finset.mem_image]
    exact ⟨fun hw ↦ ⟨w, hw, hB_fix w hw⟩, fun ⟨q, hq, hq_eq⟩ ↦ by rwa [← hq_eq, hB_fix q hq]⟩

/-! ### 3. Symmetry, Strict Monotonicity, Concavity, and Balanced Splits -/

/-- Symmetry `twoSideError l m = twoSideError m l` of the minimum $(\ell, m)$ distortion error. -/
theorem twoSideError_symm (l m : ℕ) : twoSideError l m = twoSideError m l := by
  rw [twoSideError_eq_sideRad, twoSideError_eq_sideRad]; ring

/-- Swapping $(\ell, m)$ exchanges `twoSideU` and `twoSideV`. -/
theorem twoSideU_symm (l m : ℕ) : twoSideU m l = twoSideV l m := by
  rw [twoSideU_def, twoSideV_def,
    mul_comm (12 * (m : ℝ) ^ 2 + 1) (12 * (l : ℝ) ^ 2 + 1),
    mul_comm (12 * (m : ℝ) ^ 2 + 1) (l : ℝ)]

/-- Swapping $(\ell, m)$ exchanges `twoSideV` and `twoSideU`. -/
theorem twoSideV_symm (l m : ℕ) : twoSideV m l = twoSideU l m := (twoSideU_symm m l).symm

/-- Horizontal reflection `reflectX1` maps `twoSideSet l m` onto `twoSideSet m l`. -/
@[simp]
theorem image_reflectX1_twoSideSet (l m : ℕ) :
    (twoSideSet l m).image reflectX1 = twoSideSet m l := by
  rw [twoSideSet, Finset.image_union, image_reflectX1_gridS1Set, image_reflectX1_gridS2Set,
    ← twoSideV_symm l m, ← twoSideU_symm l m, Finset.union_comm, twoSideSet]

/-- Set-level horizontal reflection `reflectX1` maps `twoSideSet l m` onto `twoSideSet m l`. -/
theorem set_image_reflectX1_twoSideSet (l m : ℕ) :
    reflectX1 '' (twoSideSet l m : Set Plane) = (twoSideSet m l : Set Plane) := by
  rw [← Finset.coe_image, image_reflectX1_twoSideSet]

/-- Closed-form diagonal step size $u(k, k) = \frac{1}{4k}$ for $k \ge 1$. -/
theorem twoSideU_diag {k : ℕ} (hk : 1 ≤ k) : twoSideU k k = 1 / (4 * (k : ℝ)) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk; have hs := (sideRad_pos k).ne'
  rw [twoSideU_eq_optSplit hk hk, optSplit]; field_simp [hk0.ne', hs]; ring

/-- Closed-form diagonal step size $v(k, k) = \frac{1}{4k}$ for $k \ge 1$. -/
theorem twoSideV_diag {k : ℕ} (hk : 1 ≤ k) : twoSideV k k = 1 / (4 * (k : ℝ)) := by
  rw [← twoSideU_symm, twoSideU_diag hk]

/-- Closed-form diagonal distortion error
`twoSideError k k = (1 / 48) * (12 + 1 / k ^ 2)` for $k \ge 1$. -/
theorem twoSideError_diag {k : ℕ} (hk : 1 ≤ k) :
    twoSideError k k = (1 / 48 : ℝ) * (12 + 1 / (k : ℝ) ^ 2) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk; have hs := (sideRad_pos k).ne'
  rw [twoSideError_eq_sideRad,
    show ((k : ℝ) * sideRad k + (k : ℝ) * sideRad k) ^ 2 =
      4 * (k : ℝ) ^ 2 * sideRad k ^ 2 by ring,
    show (sideRad k ^ 2 * sideRad k ^ 2) / (12 * (4 * (k : ℝ) ^ 2 * sideRad k ^ 2)) =
      sideRad k ^ 2 / (48 * (k : ℝ) ^ 2) by field_simp [hk0.ne', hs]; norm_num,
    sideRad_sq]; field_simp [hk0.ne']

/-- Exact evaluation `twoSideError 1 1 = 13 / 48`. -/
theorem twoSideError_one_one : twoSideError 1 1 = 13 / 48 := by
  rw [twoSideError_diag le_rfl]; norm_num

private def invSideTerm (t : ℝ) : ℝ := t / Real.sqrt (12 * t ^ 2 + 1)
private lemma invSideTerm_pos {t : ℝ} (ht : 0 < t) : 0 < invSideTerm t :=
  div_pos ht (Real.sqrt_pos.2 (by positivity))

private lemma twoSideError_eq_invSideTerm {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) :
    twoSideError l m = 1 / (12 * (invSideTerm (l : ℝ) + invSideTerm (m : ℝ)) ^ 2) := by
  have hs1 := (sideRad_pos l).ne'; have hs2 := (sideRad_pos m).ne'
  have hW := (optSplit_denom_pos hl hm).ne'
  rw [twoSideError_eq_sideRad]; dsimp [invSideTerm]
  change (sideRad l ^ 2 * sideRad m ^ 2) / (12 * ((m : ℝ) * sideRad l + (l : ℝ) * sideRad m) ^ 2) =
    1 / (12 * ((l : ℝ) / sideRad l + (m : ℝ) / sideRad m) ^ 2)
  field_simp [hs1, hs2, hW]; ring

private lemma twoSideError_lt_iff_invSideTerm {l₁ m₁ l₂ m₂ : ℕ}
    (hl₁ : 1 ≤ l₁) (hm₁ : 1 ≤ m₁) (hl₂ : 1 ≤ l₂) (hm₂ : 1 ≤ m₂) :
    twoSideError l₁ m₁ < twoSideError l₂ m₂ ↔
      invSideTerm (l₂ : ℝ) + invSideTerm (m₂ : ℝ) <
        invSideTerm (l₁ : ℝ) + invSideTerm (m₁ : ℝ) := by
  rw [twoSideError_eq_invSideTerm hl₁ hm₁, twoSideError_eq_invSideTerm hl₂ hm₂]
  have h1 : 0 < invSideTerm (l₁ : ℝ) + invSideTerm (m₁ : ℝ) :=
    add_pos (invSideTerm_pos (Nat.cast_pos.2 hl₁)) (invSideTerm_pos (Nat.cast_pos.2 hm₁))
  have h2 : 0 < invSideTerm (l₂ : ℝ) + invSideTerm (m₂ : ℝ) :=
    add_pos (invSideTerm_pos (Nat.cast_pos.2 hl₂)) (invSideTerm_pos (Nat.cast_pos.2 hm₂))
  rw [one_div_lt_one_div (by positivity) (by positivity)]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

private lemma invSideTerm_strictMonoOn : StrictMonoOn invSideTerm (Set.Ici 0) :=
  fun x hx y _ hxy ↦ by
  have hx_nn : 0 ≤ invSideTerm x := div_nonneg hx (Real.sqrt_nonneg _)
  have hy_nn : 0 ≤ invSideTerm y := (invSideTerm_pos (lt_of_le_of_lt hx hxy)).le
  rw [← sq_lt_sq₀ hx_nn hy_nn]; dsimp [invSideTerm]
  rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    div_lt_div_iff₀ (by positivity) (by positivity)]
  have hx0 : (0 : ℝ) ≤ x := hx
  nlinarith [sq_nonneg x,
    mul_pos (sub_pos.2 hxy) (add_pos_of_nonneg_of_pos hx0 (lt_of_le_of_lt hx0 hxy))]

/-- Strict decrease of `twoSideError l m` in the left count $\ell$. -/
theorem twoSideError_strict_anti_left {l₁ l₂ m : ℕ} (hl₁ : 1 ≤ l₁) (hll : l₁ < l₂) (hm : 1 ≤ m) :
    twoSideError l₂ m < twoSideError l₁ m := by
  rw [twoSideError_lt_iff_invSideTerm (by omega) hm hl₁ hm]
  linarith [invSideTerm_strictMonoOn (Nat.cast_nonneg l₁) (Nat.cast_nonneg l₂) (Nat.cast_lt.2 hll)]

/-- Strict decrease of `twoSideError l m` in the right count $m$. -/
theorem twoSideError_strict_anti_right {l m₁ m₂ : ℕ} (hl : 1 ≤ l) (hm₁ : 1 ≤ m₁) (hmm : m₁ < m₂) :
    twoSideError l m₂ < twoSideError l m₁ := by
  rw [twoSideError_symm l m₂, twoSideError_symm l m₁]
  exact twoSideError_strict_anti_left hm₁ hmm hl

private lemma hasDerivAt_invSideTerm (t : ℝ) :
    HasDerivAt invSideTerm (1 / ((12 * t ^ 2 + 1) * Real.sqrt (12 * t ^ 2 + 1))) t := by
  have hpos : 0 < 12 * t ^ 2 + 1 := by positivity
  have hs_pos : 0 < Real.sqrt (12 * t ^ 2 + 1) := Real.sqrt_pos.2 hpos
  have hpoly : HasDerivAt (fun x : ℝ ↦ 12 * x ^ 2 + 1) (24 * t) t := by
    have h2 : 12 * (↑(2 : ℕ) * t ^ (2 - 1)) = 24 * t := by ring
    exact h2 ▸ ((hasDerivAt_pow 2 t).const_mul 12).add_const 1
  change HasDerivAt (fun x : ℝ ↦ id x / Real.sqrt (12 * x ^ 2 + 1)) _ t
  convert (hasDerivAt_id t).div (hpoly.sqrt hpos.ne') hs_pos.ne' using 1
  have hsq : Real.sqrt (12 * t ^ 2 + 1) ^ 2 = 12 * t ^ 2 + 1 := Real.sq_sqrt hpos.le
  rw [id_eq, show 1 * Real.sqrt (12 * t ^ 2 + 1) - t * (24 * t / (2 * Real.sqrt (12 * t ^ 2 + 1))) =
      1 / Real.sqrt (12 * t ^ 2 + 1) by field_simp [hs_pos.ne']; linarith [hsq],
    div_div, mul_comm (Real.sqrt (12 * t ^ 2 + 1)), hsq]

private lemma invSideTerm_step_concave {a b : ℕ} (ha : 1 ≤ a) (hab : a + 2 ≤ b) :
    invSideTerm (a : ℝ) + invSideTerm (b : ℝ) <
      invSideTerm ((a + 1 : ℕ) : ℝ) + invSideTerm ((b - 1 : ℕ) : ℝ) := by
  let f' : ℝ → ℝ := fun t ↦ 1 / ((12 * t ^ 2 + 1) * Real.sqrt (12 * t ^ 2 + 1))
  have hf_cont : Continuous invSideTerm :=
    continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_invSideTerm t).continuousAt
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope invSideTerm f'
    (by linarith : (a : ℝ) < (a : ℝ) + 1) hf_cont.continuousOn (fun t _ ↦ hasDerivAt_invSideTerm t)
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope invSideTerm f'
    (by linarith : (b : ℝ) - 1 < (b : ℝ)) hf_cont.continuousOn (fun t _ ↦ hasDerivAt_invSideTerm t)
  have hab_cast : (a : ℝ) + 1 ≤ (b : ℝ) - 1 := by
    have : (a : ℝ) + 2 ≤ (b : ℝ) := by exact_mod_cast hab
    linarith
  have hc₁_pos : 0 < c₁ := lt_of_le_of_lt (Nat.cast_nonneg a) hc₁.1
  have hc₁₂ : c₁ < c₂ := lt_of_lt_of_le hc₁.2 (hab_cast.trans hc₂.1.le)
  have hpoly_lt : 12 * c₁ ^ 2 + 1 < 12 * c₂ ^ 2 + 1 := by nlinarith
  have hf'_lt : f' c₂ < f' c₁ := one_div_lt_one_div_of_lt (by positivity)
    (mul_lt_mul'' hpoly_lt (Real.sqrt_lt_sqrt (by positivity) hpoly_lt)
      (by positivity) (by positivity))
  rw [show ((a : ℝ) + 1) - (a : ℝ) = 1 by ring, div_one] at hslope₁
  rw [show (b : ℝ) - ((b : ℝ) - 1) = 1 by ring, div_one] at hslope₂
  have hb_cast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
    exact_mod_cast Nat.cast_sub (by omega : 1 ≤ b)
  rw [show ((a + 1 : ℕ) : ℝ) = (a : ℝ) + 1 by push_cast; rfl, hb_cast]; linarith

private lemma invSideTerm_even_balanced :
    ∀ (r : ℕ) {k a b : ℕ}, 1 ≤ k → 1 ≤ a → a ≤ b → a + b = 2 * k → k - a = r →
      (a < k → invSideTerm (a : ℝ) + invSideTerm (b : ℝ) < 2 * invSideTerm (k : ℝ)) ∧
        invSideTerm (a : ℝ) + invSideTerm (b : ℝ) ≤ 2 * invSideTerm (k : ℝ)
  | 0, k, a, b, _, _, _, _, _ => by
      have hak : a = k := (by omega); have hbk : b = k := by omega
      subst hak hbk; exact ⟨fun h ↦ absurd h (lt_irrefl _), by linarith⟩
  | r + 1, k, a, b, hk, ha, _, _, _ => by
      have hstep := invSideTerm_step_concave ha (by omega : a + 2 ≤ b)
      have ⟨_, hle⟩ := invSideTerm_even_balanced r (k := k) (a := a + 1) (b := b - 1)
        hk (by omega) (by omega) (by omega) (by omega)
      exact ⟨fun _ ↦ hstep.trans_le hle, (hstep.trans_le hle).le⟩

private lemma invSideTerm_odd_balanced :
    ∀ (r : ℕ) {k a b : ℕ}, 1 ≤ k → 1 ≤ a → a ≤ b → a + b = 2 * k + 1 → k - a = r →
      (a < k → invSideTerm (a : ℝ) + invSideTerm (b : ℝ) <
          invSideTerm (k : ℝ) + invSideTerm ((k + 1 : ℕ) : ℝ)) ∧
        invSideTerm (a : ℝ) + invSideTerm (b : ℝ) ≤
          invSideTerm (k : ℝ) + invSideTerm ((k + 1 : ℕ) : ℝ)
  | 0, k, a, b, _, _, _, _, _ => by
      have hak : a = k := (by omega); have hbk : b = k + 1 := by omega
      subst hak hbk; exact ⟨fun h ↦ absurd h (lt_irrefl _), le_rfl⟩
  | r + 1, k, a, b, hk, ha, _, _, _ => by
      have hstep := invSideTerm_step_concave ha (by omega : a + 2 ≤ b)
      have ⟨_, hle⟩ := invSideTerm_odd_balanced r (k := k) (a := a + 1) (b := b - 1)
        hk (by omega) (by omega) (by omega) (by omega)
      exact ⟨fun _ ↦ hstep.trans_le hle, (hstep.trans_le hle).le⟩

/-- Unique balanced-split minimization of `twoSideError` for even budgets $\ell + m \le 2 k$. -/
theorem twoSideError_even_min_iff {k l m : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (hlm : l + m ≤ 2 * k) :
    twoSideError k k ≤ twoSideError l m ∧
      (twoSideError l m = twoSideError k k ↔ l = k ∧ m = k) := by
  let l' : ℕ := 2 * k - m
  have hl_le_l' : l ≤ l' := (by omega); have hl'1 : 1 ≤ l' := by omega
  have hl'm : l' + m = 2 * k := by omega
  have hmon : twoSideError l' m ≤ twoSideError l m ∧
      (l < l' → twoSideError l' m < twoSideError l m) := by
    rcases hl_le_l'.eq_or_lt with rfl | hlt
    · exact ⟨le_rfl, fun h ↦ absurd h (lt_irrefl _)⟩
    · exact ⟨(twoSideError_strict_anti_left hl hlt hm).le,
        fun _ ↦ twoSideError_strict_anti_left hl hlt hm⟩
  let a := min l' m; let b := max l' m
  have hsym_sum : invSideTerm (l' : ℝ) + invSideTerm (m : ℝ) =
      invSideTerm (a : ℝ) + invSideTerm (b : ℝ) := by
    rcases le_total l' m with h | h <;> simp [a, b, h, add_comm]
  obtain ⟨hlt_bal, hle_bal⟩ := invSideTerm_even_balanced (k - a) hk (le_min hl'1 hm) min_le_max
    ((min_add_max l' m).trans hl'm) rfl
  have hbal_le : twoSideError k k ≤ twoSideError l' m := by
    by_contra hgt; push Not at hgt
    rw [twoSideError_lt_iff_invSideTerm hl'1 hm hk hk, hsym_sum] at hgt; linarith
  refine ⟨hbal_le.trans hmon.1, ⟨fun heq ↦ ?_, fun ⟨hl_eq, hm_eq⟩ ↦ by subst hl_eq hm_eq; rfl⟩⟩
  have hll' : l = l' := by by_contra hne; linarith [hmon.2 (lt_of_le_of_ne hl_le_l' hne), hbal_le]
  have hak : a = k := by
    by_contra hne
    have hstrict : twoSideError k k < twoSideError l' m := by
      rw [twoSideError_lt_iff_invSideTerm hk hk hl'1 hm, hsym_sum]; linarith [hlt_bal (by omega)]
    linarith [hmon.1]
  have hbk : b = k := by omega
  exact ⟨hll'.trans (le_antisymm (hbk ▸ le_max_left l' m) (hak ▸ min_le_left l' m)),
    le_antisymm (hbk ▸ le_max_right l' m) (hak ▸ min_le_right l' m)⟩

/-- Unique balanced-split minimization of `twoSideError` for odd budgets $\ell + m \le 2 k + 1$. -/
theorem twoSideError_odd_min_iff {k l m : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (hlm : l + m ≤ 2 * k + 1) :
    twoSideError (k + 1) k ≤ twoSideError l m ∧
      (twoSideError l m = twoSideError (k + 1) k ↔
        (l = k + 1 ∧ m = k) ∨ (l = k ∧ m = k + 1)) := by
  let l' : ℕ := 2 * k + 1 - m
  have hl_le_l' : l ≤ l' := (by omega); have hl'1 : 1 ≤ l' := by omega
  have hl'm : l' + m = 2 * k + 1 := by omega
  have hmon : twoSideError l' m ≤ twoSideError l m ∧
      (l < l' → twoSideError l' m < twoSideError l m) := by
    rcases hl_le_l'.eq_or_lt with rfl | hlt
    · exact ⟨le_rfl, fun h ↦ absurd h (lt_irrefl _)⟩
    · exact ⟨(twoSideError_strict_anti_left hl hlt hm).le,
        fun _ ↦ twoSideError_strict_anti_left hl hlt hm⟩
  let a := min l' m; let b := max l' m
  have hsym_sum : invSideTerm (l' : ℝ) + invSideTerm (m : ℝ) =
      invSideTerm (a : ℝ) + invSideTerm (b : ℝ) := by
    rcases le_total l' m with h | h <;> simp [a, b, h, add_comm]
  obtain ⟨hlt_bal, hle_bal⟩ := invSideTerm_odd_balanced (k - a) hk (le_min hl'1 hm) min_le_max
    ((min_add_max l' m).trans hl'm) rfl
  have hbal_le : twoSideError (k + 1) k ≤ twoSideError l' m := by
    by_contra hgt; push Not at hgt
    rw [twoSideError_lt_iff_invSideTerm hl'1 hm (by omega) hk, hsym_sum] at hgt; linarith
  refine ⟨hbal_le.trans hmon.1, ⟨fun heq ↦ ?_, ?_⟩⟩
  · have hll' : l = l' := by by_contra hne; linarith [hmon.2 (lt_of_le_of_ne hl_le_l' hne), hbal_le]
    have hak : a = k := by
      by_contra hne
      have hstrict : twoSideError (k + 1) k < twoSideError l' m := by
        rw [twoSideError_lt_iff_invSideTerm (by omega) hk hl'1 hm, hsym_sum]
        linarith [hlt_bal (by omega)]
      linarith [hmon.1]
    have hbk : b = k + 1 := by omega
    rcases le_total l' m with h | h
    · have hl'k : l' = k := by simpa [a, min_eq_left h] using hak
      exact Or.inr ⟨hll'.trans hl'k, by omega⟩
    · have hmk : m = k := by simpa [a, min_eq_right h] using hak
      exact Or.inl ⟨by omega, hmk⟩
  · rintro (⟨hl_eq, hm_eq⟩ | ⟨hl_eq, hm_eq⟩) <;> subst hl_eq <;> subst hm_eq
    · rfl
    · exact twoSideError_symm l (l + 1)

end Papers.arxiv_2312_16615
