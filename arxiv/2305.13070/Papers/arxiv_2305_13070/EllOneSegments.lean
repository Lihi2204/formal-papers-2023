module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, "Areas
   associated to a quadrilateral", arXiv:2305.13070 (v1), https://arxiv.org/abs/2305.13070, DOI:
   https://doi.org/10.53656/math2023-5-1-are. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2305_13070.NSegments

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Infinite Subdivision Strip Areas and Cone Decomposition in `ℓ¹`

Foundational infinite-subdivision definitions and cone-union characterization for Section 4
(`main.tex`, lines 412–460) of Oleg Mushkarov and Nikolai Nikolov,
*Areas associated to a quadrilateral* (`arXiv:2305.13070v1`):

* General subdivision parameters `IsSubdivParamsInf` and parameterized strip areas
  `stripAreaParams`, together with canonical endpoint-convergent subdivision points
  `subdivPointInf` and strip areas `stripAreaInf` (`main.tex`, lines 417–430).
* Geometric reduction `areaAttainableEllOne_iff_subdivPointInf` (shrinking opposite sides so that
  `A_n → B, D_n → C`, `main.tex`, lines 449–450) and necessity of summability
  `areaAttainableEllOne_eq_empty_of_not_summable` (`main.tex`, lines 428–429).
* Infinite suffix cross-weights `suffixWeightInf` (`t_i`), the identity
  `s_i + t_i = (∑' j, p'_j) * p i + (∑' j, p j) * p' i`, summability of `s` and `t`, and the
  total sum `∑' i, (s_i + t_i) = 2 * (∑' i, p i) * (∑' i, p' i)` (`main.tex`, lines 455–459).
* Generator vectors `vecV1EllOne`, `vecV2EllOne`, `vecV3EllOne`, `vecV4EllOne` in
  `EllOne := lp (fun _ : ℕ => ℝ) 1` and the exact cone-union characterization
  `areaAttainableEllOne_eq_union` of `AreaAttainableEllOne p p'`.
-/

@[expose] public section

namespace Papers.arxiv_2305_13070

open scoped BigOperators Filter Topology

/-! ### Infinite subdivision points and strip areas -/

/-- `i`-th subdivision point (`i : ℕ`) along segment `XY` in summable ratios `p : ℕ → ℝ`. -/
noncomputable def subdivPointInf (X Y : E2) (p : ℕ → ℝ) (i : ℕ) : E2 :=
  X + ((∑ j ∈ Finset.range i, p j) / (∑' j, p j)) • (Y - X)

theorem subdivPointInf_def (X Y : E2) (p : ℕ → ℝ) (i : ℕ) :
    subdivPointInf X Y p i = X + ((∑ j ∈ Finset.range i, p j) / (∑' j, p j)) • (Y - X) := rfl

@[simp]
theorem subdivPointInf_zero (X Y : E2) (p : ℕ → ℝ) : subdivPointInf X Y p 0 = X := by
  simp [subdivPointInf_def]

theorem subdivPointInf_succ_sub (X Y : E2) (p : ℕ → ℝ) (i : ℕ) :
    subdivPointInf X Y p (i + 1) - subdivPointInf X Y p i = (p i / (∑' j, p j)) • (Y - X) := by
  simp only [subdivPointInf_def, Finset.sum_range_succ]
  have hdiff : ((∑ j ∈ Finset.range i, p j) + p i) / (∑' j, p j) -
      (∑ j ∈ Finset.range i, p j) / (∑' j, p j) = p i / (∑' j, p j) := by ring
  rw [add_sub_add_left_eq_sub, ← sub_smul, hdiff]

/-- As `i → ∞`, the subdivision points `subdivPointInf X Y p i` converge to `Y` (`main.tex`,
line 450: `A_n → B`, `D_n → C`). -/
theorem tendsto_subdivPointInf (X Y : E2) {p : ℕ → ℝ}
    (hsum : Summable p) (hP : ∑' j, p j ≠ 0) :
    Filter.Tendsto (subdivPointInf X Y p) Filter.atTop (𝓝 Y) := by
  have h1 : Filter.Tendsto (fun i : ℕ ↦ (∑ j ∈ Finset.range i, p j) / (∑' j, p j))
      Filter.atTop (𝓝 ((∑' j, p j) / (∑' j, p j))) :=
    hsum.hasSum.tendsto_sum_nat.div_const _
  rw [div_self hP] at h1
  have h2 : Filter.Tendsto (subdivPointInf X Y p) Filter.atTop (𝓝 (X + (1 : ℝ) • (Y - X))) :=
    tendsto_const_nhds.add (h1.smul tendsto_const_nhds)
  simpa only [one_smul, add_sub_cancel] using h2

theorem subdivPointInf_reflectY (X Y : E2) (p : ℕ → ℝ) (i : ℕ) :
    subdivPointInf (reflectY X) (reflectY Y) p i = reflectY (subdivPointInf X Y p i) := by
  simp only [subdivPointInf_def, reflectY_sub, reflectY_smul, reflectY_add]

/-- Area `𝒜_i = [A_i A_{i+1} D_{i+1} D_i]` of the `i`-th strip quadrilateral (`i : ℕ`). -/
noncomputable def stripAreaInf (A B C D : E2) (p p' : ℕ → ℝ) (i : ℕ) : ℝ :=
  quadArea (subdivPointInf A B p i) (subdivPointInf A B p (i + 1))
    (subdivPointInf D C p' (i + 1)) (subdivPointInf D C p' i)

theorem stripAreaInf_def (A B C D : E2) (p p' : ℕ → ℝ) (i : ℕ) :
    stripAreaInf A B C D p p' i =
      quadArea (subdivPointInf A B p i) (subdivPointInf A B p (i + 1))
        (subdivPointInf D C p' (i + 1)) (subdivPointInf D C p' i) := rfl

theorem stripAreaInf_nonneg (A B C D : E2) (p p' : ℕ → ℝ) (i : ℕ) :
    0 ≤ stripAreaInf A B C D p p' i := by
  rw [stripAreaInf_def, quadArea_def]; positivity

theorem stripAreaInf_reflectY (A B C D : E2) (p p' : ℕ → ℝ) (i : ℕ) :
    stripAreaInf (reflectY A) (reflectY B) (reflectY C) (reflectY D) p p' i =
      stripAreaInf A B C D p p' i := by
  simp only [stripAreaInf_def, subdivPointInf_reflectY]; exact quadArea_reflectY _ _ _ _

/-- Signed determinant sum for the `i`-th strip quadrilateral whenever `∑' p ≠ 0` and
`∑' p' ≠ 0`. -/
theorem stripAreaInf_det_sum (A B C D : E2) {p p' : ℕ → ℝ}
    (hP : ∑' j, p j ≠ 0) (hP' : ∑' j, p' j ≠ 0) (i : ℕ) :
    planarDet (subdivPointInf A B p (i + 1) - subdivPointInf A B p i)
      (subdivPointInf D C p' i - subdivPointInf A B p i) +
    planarDet (subdivPointInf A B p (i + 1) - subdivPointInf D C p' i)
      (subdivPointInf D C p' (i + 1) - subdivPointInf D C p' i) =
    (planarDet (B - A) (D - A) / (∑' j, p j)) * p i +
    (planarDet (C - D) (D - A) / (∑' j, p' j)) * p' i +
    (planarDet (B - A) (C - D) / ((∑' j, p j) * (∑' j, p' j))) *
      seqPrefixWeight p p' i := by
  set R := ∑ j ∈ Finset.range i, p j; set R' := ∑ j ∈ Finset.range i, p' j
  have hs_eq : seqPrefixWeight p p' i = p i * R' + p' i * R + p i * p' i := by
    simp only [seqPrefixWeight_def, Finset.sum_range_succ, R, R']; ring
  have hBD : subdivPointInf A B p (i + 1) - subdivPointInf D C p' i =
      ((R + p i) / (∑' j, p j)) • (B - A) - (D - A) - (R' / (∑' j, p' j)) • (C - D) := by
    simp only [subdivPointInf_def, Finset.sum_range_succ]; dsimp [R, R']; module
  have hDA : subdivPointInf D C p' i - subdivPointInf A B p i =
      (D - A) + (R' / (∑' j, p' j)) • (C - D) - (R / (∑' j, p j)) • (B - A) := by
    simp only [subdivPointInf_def]; dsimp [R, R']; module
  rw [subdivPointInf_succ_sub A B p i, subdivPointInf_succ_sub D C p' i, hDA, hBD, hs_eq]
  simp only [planarDet_smul_left, planarDet_smul_right,
    planarDet_add_right, planarDet_sub_left, planarDet_sub_right, planarDet_self]
  simp only [planarDet_def]; field_simp [hP, hP']; ring

/-- Exact formula for `2 * stripAreaInf` in a strictly convex counter-clockwise quadrilateral for
any nonnegative summable sequences `p, p'` with positive total sums. -/
theorem two_mul_stripAreaInf_eq {A B C D : E2} (hconv : IsCCWConvexQuad A B C D)
    {p p' : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i)
    (hsum : Summable p) (hsum' : Summable p')
    (hP : 0 < ∑' j, p j) (hP' : 0 < ∑' j, p' j) (i : ℕ) :
    2 * stripAreaInf A B C D p p' i =
      (planarDet (B - A) (D - A) / (∑' j, p j)) * p i +
      (planarDet (C - D) (D - A) / (∑' j, p' j)) * p' i +
      (planarDet (B - A) (C - D) / ((∑' j, p j) * (∑' j, p' j))) *
        seqPrefixWeight p p' i := by
  set P := ∑' j, p j; set P' := ∑' j, p' j
  set R := ∑ j ∈ Finset.range i, p j; set R' := ∑ j ∈ Finset.range i, p' j
  have hR_nonneg : 0 ≤ R := Finset.sum_nonneg (fun j _ ↦ hp j)
  have hR'_nonneg : 0 ≤ R' := Finset.sum_nonneg (fun j _ ↦ hp' j)
  have hR_le : R + p i ≤ P := by
    have hle := hsum.sum_le_tsum (Finset.range (i + 1)) (fun j _ ↦ hp j)
    rwa [Finset.sum_range_succ] at hle
  have hR'_le : R' + p' i ≤ P' := by
    have hle := hsum'.sum_le_tsum (Finset.range (i + 1)) (fun j _ ↦ hp' j)
    rwa [Finset.sum_range_succ] at hle
  have hs_eq : seqPrefixWeight p p' i = p i * R' + p' i * R + p i * p' i := by
    simp only [seqPrefixWeight_def, Finset.sum_range_succ, R, R']; ring
  rw [stripAreaInf_def, quadArea_def,
    stripAreaInf_det_sum A B C D (ne_of_gt hP) (ne_of_gt hP') i]
  rcases (isCCWConvexQuad_iff_cross A B C D).mp hconv with ⟨hc1, hc2, hc1g, hc2g⟩
  set u := B - A; set v := C - D; set w := D - A
  have hnonneg : 0 ≤ (planarDet u w / P) * p i + (planarDet v w / P') * p' i +
      (planarDet u v / (P * P')) * seqPrefixWeight p p' i := by
    rw [hs_eq]
    have hnum : 0 ≤ planarDet u w * P' * p i + planarDet v w * P * p' i +
        planarDet u v * (p i * R' + p' i * R + p i * p' i) := by
      have hdecomp : planarDet u w * P' * p i + planarDet v w * P * p' i +
          planarDet u v * (p i * R' + p' i * R + p i * p' i) =
          planarDet u w * (P' - R' - p' i) * p i + planarDet v w * (P - R - p i) * p' i +
          (planarDet u w + planarDet u v) * (R' + p' i) * p i +
          (planarDet v w + planarDet u v) * R * p' i + planarDet v w * p i * p' i := by ring
      rw [hdecomp]
      have h1 : 0 ≤ planarDet u w * (P' - R' - p' i) * p i :=
        mul_nonneg (mul_nonneg (le_of_lt hc1) (by linarith)) (hp i)
      have h2 : 0 ≤ planarDet v w * (P - R - p i) * p' i :=
        mul_nonneg (mul_nonneg (le_of_lt hc2) (by linarith)) (hp' i)
      have h3 : 0 ≤ (planarDet u w + planarDet u v) * (R' + p' i) * p i :=
        mul_nonneg (mul_nonneg (le_of_lt hc1g) (by linarith [hp' i])) (hp i)
      have h4 : 0 ≤ (planarDet v w + planarDet u v) * R * p' i :=
        mul_nonneg (mul_nonneg (le_of_lt hc2g) hR_nonneg) (hp' i)
      have h5 : 0 ≤ planarDet v w * p i * p' i :=
        mul_nonneg (mul_nonneg (le_of_lt hc2) (hp i)) (hp' i)
      linarith
    have hquot : (planarDet u w / P) * p i + (planarDet v w / P') * p' i +
        (planarDet u v / (P * P')) * (p i * R' + p' i * R + p i * p' i) =
        (planarDet u w * P' * p i + planarDet v w * P * p' i +
          planarDet u v * (p i * R' + p' i * R + p i * p' i)) / (P * P') := by
      field_simp [ne_of_gt hP, ne_of_gt hP']
    rw [hquot]; exact div_nonneg hnum (le_of_lt (mul_pos hP hP'))
  rw [abs_of_nonneg hnonneg]; ring

/-! ### Infinite suffix cross-weights and summability -/

/-- Infinite suffix cross-weight `t_i = -p_i p'_i + p_i ∑_{j ≥ i} p'_j + p'_i ∑_{j ≥ i} p_j`
(`main.tex`, line 457). -/
noncomputable def suffixWeightInf (p p' : ℕ → ℝ) (i : ℕ) : ℝ :=
  -p i * p' i + p i * (∑' j : ℕ, p' (i + j)) + p' i * (∑' j : ℕ, p (i + j))

theorem suffixWeightInf_def (p p' : ℕ → ℝ) (i : ℕ) :
    suffixWeightInf p p' i =
      -p i * p' i + p i * (∑' j : ℕ, p' (i + j)) + p' i * (∑' j : ℕ, p (i + j)) := rfl

theorem seqPrefixWeight_swap (p p' : ℕ → ℝ) (i : ℕ) :
    seqPrefixWeight p' p i = seqPrefixWeight p p' i := by
  simp only [seqPrefixWeight_def]; ring

theorem suffixWeightInf_swap (p p' : ℕ → ℝ) (i : ℕ) :
    suffixWeightInf p' p i = suffixWeightInf p p' i := by
  simp only [suffixWeightInf_def]; ring

theorem tsum_nat_add_eq_add_succ {f : ℕ → ℝ} (hf : Summable f) (i : ℕ) :
    (∑' j : ℕ, f (i + j)) = f i + ∑' j : ℕ, f (i + 1 + j) := by
  have h1 : (∑ j ∈ Finset.range i, f j) + (∑' j : ℕ, f (i + j)) = ∑' j, f j := by
    simpa only [add_comm _ i] using hf.sum_add_tsum_nat_add i
  have h2 : (∑ j ∈ Finset.range (i + 1), f j) + (∑' j : ℕ, f (i + 1 + j)) = ∑' j, f j := by
    simpa only [add_comm _ (i + 1)] using hf.sum_add_tsum_nat_add (i + 1)
  rw [Finset.sum_range_succ] at h2; linarith

theorem sum_range_succ_add_tsum_nat_add {f : ℕ → ℝ} (hf : Summable f) (i : ℕ) :
    (∑ j ∈ Finset.range (i + 1), f j) + (∑' j : ℕ, f (i + j)) = (∑' j, f j) + f i := by
  have h1 : (∑ j ∈ Finset.range i, f j) + (∑' j : ℕ, f (i + j)) = ∑' j, f j := by
    simpa only [add_comm _ i] using hf.sum_add_tsum_nat_add i
  rw [Finset.sum_range_succ]; linarith

/-- Fundamental identity `s_i + t_i = (∑' j, p'_j) p_i + (∑' j, p_j) p'_i` (`main.tex`,
line 459). -/
theorem seqPrefixWeight_add_suffixWeightInf {p p' : ℕ → ℝ}
    (hsum : Summable p) (hsum' : Summable p') (i : ℕ) :
    seqPrefixWeight p p' i + suffixWeightInf p p' i =
      (∑' j, p' j) * p i + (∑' j, p j) * p' i := by
  have hp := sum_range_succ_add_tsum_nat_add hsum i
  have hp' := sum_range_succ_add_tsum_nat_add hsum' i
  simp only [seqPrefixWeight_def, suffixWeightInf_def]
  calc (-p i * p' i + p i * (∑ j ∈ Finset.range (i + 1), p' j) +
          p' i * (∑ j ∈ Finset.range (i + 1), p j)) +
        (-p i * p' i + p i * (∑' j : ℕ, p' (i + j)) + p' i * (∑' j : ℕ, p (i + j)))
      = -2 * p i * p' i +
          p i * ((∑ j ∈ Finset.range (i + 1), p' j) + ∑' j : ℕ, p' (i + j)) +
          p' i * ((∑ j ∈ Finset.range (i + 1), p j) + ∑' j : ℕ, p (i + j)) := by ring
    _ = -2 * p i * p' i + p i * ((∑' j, p' j) + p' i) + p' i * ((∑' j, p j) + p i) := by
          rw [hp, hp']
    _ = (∑' j, p' j) * p i + (∑' j, p j) * p' i := by ring

theorem seqPrefixWeight_nonneg {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i) (i : ℕ) : 0 ≤ seqPrefixWeight p p' i := by
  simp only [seqPrefixWeight_def, Finset.sum_range_succ]
  have h1 : 0 ≤ ∑ j ∈ Finset.range i, p' j := Finset.sum_nonneg (fun j _ ↦ hp' j)
  have h2 : 0 ≤ ∑ j ∈ Finset.range i, p j := Finset.sum_nonneg (fun j _ ↦ hp j)
  nlinarith [hp i, hp' i]

theorem seqPrefixWeight_pos {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) (i : ℕ) : 0 < seqPrefixWeight p p' i := by
  simp only [seqPrefixWeight_def, Finset.sum_range_succ]
  have h1 : 0 ≤ ∑ j ∈ Finset.range i, p' j := Finset.sum_nonneg (fun j _ ↦ le_of_lt (hp' j))
  have h2 : 0 ≤ ∑ j ∈ Finset.range i, p j := Finset.sum_nonneg (fun j _ ↦ le_of_lt (hp j))
  nlinarith [hp i, hp' i]

theorem suffixWeightInf_nonneg {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i)
    (hsum : Summable p) (hsum' : Summable p') (i : ℕ) : 0 ≤ suffixWeightInf p p' i := by
  have hs_i : Summable (fun j : ℕ ↦ p (i + j)) := by
    simpa only [add_comm _ i] using (summable_nat_add_iff i).mpr hsum
  have hs'_i : Summable (fun j : ℕ ↦ p' (i + j)) := by
    simpa only [add_comm _ i] using (summable_nat_add_iff i).mpr hsum'
  have hle1 : p i ≤ ∑' j : ℕ, p (i + j) := by
    simpa only [Nat.add_zero] using hs_i.le_tsum 0 (fun j _ ↦ hp (i + j))
  have hle2 : p' i ≤ ∑' j : ℕ, p' (i + j) := by
    simpa only [Nat.add_zero] using hs'_i.le_tsum 0 (fun j _ ↦ hp' (i + j))
  rw [suffixWeightInf_def]; nlinarith [hp i, hp' i]

theorem suffixWeightInf_pos {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i)
    (hsum : Summable p) (hsum' : Summable p') (i : ℕ) : 0 < suffixWeightInf p p' i := by
  have hs_i : Summable (fun j : ℕ ↦ p (i + j)) := by
    simpa only [add_comm _ i] using (summable_nat_add_iff i).mpr hsum
  have hs'_i : Summable (fun j : ℕ ↦ p' (i + j)) := by
    simpa only [add_comm _ i] using (summable_nat_add_iff i).mpr hsum'
  have hle1 : p i ≤ ∑' j : ℕ, p (i + j) := by
    simpa only [Nat.add_zero] using hs_i.le_tsum 0 (fun j _ ↦ le_of_lt (hp (i + j)))
  have hle2 : p' i ≤ ∑' j : ℕ, p' (i + j) := by
    simpa only [Nat.add_zero] using hs'_i.le_tsum 0 (fun j _ ↦ le_of_lt (hp' (i + j)))
  rw [suffixWeightInf_def]; nlinarith [hp i, hp' i]

/-- Summability of `seqPrefixWeight p p'` when `p, p' ≥ 0` are summable (`main.tex`, line 458). -/
theorem summable_seqPrefixWeight {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i)
    (hsum : Summable p) (hsum' : Summable p') : Summable (seqPrefixWeight p p') := by
  refine Summable.of_nonneg_of_le (seqPrefixWeight_nonneg hp hp') (fun i ↦ ?_)
    ((hsum.mul_left (∑' j, p' j)).add (hsum'.mul_left (∑' j, p j)))
  linarith [suffixWeightInf_nonneg hp hp' hsum hsum' i,
    seqPrefixWeight_add_suffixWeightInf hsum hsum' i]

/-- Summability of `suffixWeightInf p p'` when `p, p' ≥ 0` are summable (`main.tex`, line 458). -/
theorem summable_suffixWeightInf {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i)
    (hsum : Summable p) (hsum' : Summable p') : Summable (suffixWeightInf p p') := by
  refine Summable.of_nonneg_of_le (suffixWeightInf_nonneg hp hp' hsum hsum') (fun i ↦ ?_)
    ((hsum.mul_left (∑' j, p' j)).add (hsum'.mul_left (∑' j, p j)))
  linarith [seqPrefixWeight_nonneg hp hp' i, seqPrefixWeight_add_suffixWeightInf hsum hsum' i]

/-- Total series identity `∑' i, (s_i + t_i) = 2 * (∑' i, p_i) * (∑' i, p'_i)` (`main.tex`,
line 459). -/
theorem tsum_seqPrefixWeight_add_suffixWeightInf {p p' : ℕ → ℝ}
    (hsum : Summable p) (hsum' : Summable p') :
    ∑' i, (seqPrefixWeight p p' i + suffixWeightInf p p' i) =
      2 * (∑' i, p i) * (∑' i, p' i) := by
  simp_rw [seqPrefixWeight_add_suffixWeightInf hsum hsum']
  rw [(hsum.mul_left (∑' j, p' j)).tsum_add (hsum'.mul_left (∑' j, p j)),
    tsum_mul_left, tsum_mul_left]; ring

/-- Summability of `stripAreaInf A B C D p p'` for any planar points `A, B, C, D` and any
nonnegative summable sequences `p, p'`. -/
theorem summable_stripAreaInf (A B C D : E2) {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i)
    (hsum : Summable p) (hsum' : Summable p') : Summable (stripAreaInf A B C D p p') := by
  set P := ∑' j, p j; set P' := ∑' j, p' j
  set u := B - A; set v := C - D; set w := D - A
  set c₁ := |planarDet u w / P| / 2
  set c₂ := |planarDet v w / P'| / 2
  set c₃ := |planarDet u v / (P * P')| / 2
  refine Summable.of_nonneg_of_le (stripAreaInf_nonneg A B C D p p') (fun i ↦ ?_)
    (((hsum.mul_left c₁).add (hsum'.mul_left c₂)).add
      ((summable_seqPrefixWeight hp hp' hsum hsum').mul_left c₃))
  have h1 : 0 ≤ c₁ * p i := mul_nonneg (by positivity) (hp i)
  have h2 : 0 ≤ c₂ * p' i := mul_nonneg (by positivity) (hp' i)
  have h3 : 0 ≤ c₃ * seqPrefixWeight p p' i :=
    mul_nonneg (by positivity) (seqPrefixWeight_nonneg hp hp' i)
  by_cases hP0 : P = 0
  · have hP0' : ∑' j, p j = 0 := hP0
    simp only [stripAreaInf_def, quadArea_def, subdivPointInf_def, hP0', div_zero, zero_smul,
      add_zero, sub_self]
    have hdet0 : planarDet 0
        (D + ((∑ j ∈ Finset.range i, p' j) / ∑' j, p' j) • (C - D) - A) = 0 := by
      simp [planarDet_def]
    have hdet2 : planarDet (A - (D + ((∑ j ∈ Finset.range i, p' j) / ∑' j, p' j) • (C - D)))
        (D + ((∑ j ∈ Finset.range (i + 1), p' j) / ∑' j, p' j) • (C - D) -
          (D + ((∑ j ∈ Finset.range i, p' j) / ∑' j, p' j) • (C - D))) =
        (planarDet v w / P') * p' i := by
      simp only [Finset.sum_range_succ, planarDet_def, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, v, w, P']; ring
    rw [hdet0, zero_add, hdet2, abs_mul, abs_of_nonneg (hp' i)]
    dsimp [c₂]; linarith
  · by_cases hP'0 : P' = 0
    · have hP'0' : ∑' j, p' j = 0 := hP'0
      simp only [stripAreaInf_def, quadArea_def, subdivPointInf_def, hP'0', div_zero, zero_smul,
        add_zero, sub_self]
      have hdet0 : planarDet
          (A + ((∑ j ∈ Finset.range (i + 1), p j) / ∑' j, p j) • (B - A) - D) 0 = 0 := by
        simp [planarDet_def]
      have hdet1 : planarDet
          (A + ((∑ j ∈ Finset.range (i + 1), p j) / ∑' j, p j) • (B - A) -
            (A + ((∑ j ∈ Finset.range i, p j) / ∑' j, p j) • (B - A)))
          (D - (A + ((∑ j ∈ Finset.range i, p j) / ∑' j, p j) • (B - A))) =
          (planarDet u w / P) * p i := by
        simp only [Finset.sum_range_succ, planarDet_def, PiLp.sub_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, u, w, P]; ring
      rw [hdet0, add_zero, hdet1, abs_mul, abs_of_nonneg (hp i)]
      dsimp [c₁]; linarith
    · rw [stripAreaInf_def, quadArea_def, stripAreaInf_det_sum A B C D hP0 hP'0 i]
      have habs1 : |(planarDet u w / P) * p i| = |planarDet u w / P| * p i := by
        rw [abs_mul, abs_of_nonneg (hp i)]
      have habs2 : |(planarDet v w / P') * p' i| = |planarDet v w / P'| * p' i := by
        rw [abs_mul, abs_of_nonneg (hp' i)]
      have habs3 : |(planarDet u v / (P * P')) * seqPrefixWeight p p' i| =
          |planarDet u v / (P * P')| * seqPrefixWeight p p' i := by
        rw [abs_mul, abs_of_nonneg (seqPrefixWeight_nonneg hp hp' i)]
      have htri : |(planarDet u w / P) * p i + (planarDet v w / P') * p' i +
          (planarDet u v / (P * P')) * seqPrefixWeight p p' i| ≤
          |planarDet u w / P| * p i + |planarDet v w / P'| * p' i +
            |planarDet u v / (P * P')| * seqPrefixWeight p p' i := by
        calc _ ≤ |(planarDet u w / P) * p i + (planarDet v w / P') * p' i| +
              |(planarDet u v / (P * P')) * seqPrefixWeight p p' i| := abs_add_le _ _
          _ ≤ |(planarDet u w / P) * p i| + |(planarDet v w / P') * p' i| +
              |(planarDet u v / (P * P')) * seqPrefixWeight p p' i| := by
                gcongr; exact abs_add_le _ _
          _ = _ := by rw [habs1, habs2, habs3]
      dsimp [c₁, c₂, c₃]; linarith

/-! ### Generator vectors and area-attainable sequences in `ℓ¹` -/

/-- The Banach space `ℓ¹` of absolutely summable real sequences. -/
abbrev EllOne := lp (fun _ : ℕ => ℝ) 1

/-- Any nonnegative summable sequence `f : ℕ → ℝ` belongs to `ℓ¹`. -/
theorem memℓp_one_of_nonneg {f : ℕ → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf : Summable f) :
    Memℓp f 1 := by
  refine memℓp_gen ?_
  simpa [Real.norm_eq_abs, abs_of_nonneg (hf0 _)] using hf

/-- Generator vector `v₁ = (p₀, p₁, ...)` in `ℓ¹`. -/
noncomputable def vecV1EllOne {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : Summable p) : EllOne :=
  ⟨p, memℓp_one_of_nonneg hp hsum⟩

@[simp]
theorem vecV1EllOne_apply {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : Summable p) (i : ℕ) :
    vecV1EllOne hp hsum i = p i := rfl

/-- Generator vector `v₂ = (p'₀, p'₁, ...)` in `ℓ¹`. -/
noncomputable def vecV2EllOne {p' : ℕ → ℝ} (hp' : ∀ i, 0 ≤ p' i) (hsum' : Summable p') : EllOne :=
  ⟨p', memℓp_one_of_nonneg hp' hsum'⟩

@[simp]
theorem vecV2EllOne_apply {p' : ℕ → ℝ} (hp' : ∀ i, 0 ≤ p' i) (hsum' : Summable p') (i : ℕ) :
    vecV2EllOne hp' hsum' i = p' i := rfl

/-- Generator vector `v₃ = (s₀, s₁, ...)` in `ℓ¹`. -/
noncomputable def vecV3EllOne {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i)
    (hsum : Summable p) (hsum' : Summable p') : EllOne :=
  ⟨seqPrefixWeight p p', memℓp_one_of_nonneg (seqPrefixWeight_nonneg hp hp')
    (summable_seqPrefixWeight hp hp' hsum hsum')⟩

@[simp]
theorem vecV3EllOne_apply {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i)
    (hsum : Summable p) (hsum' : Summable p') (i : ℕ) :
    vecV3EllOne hp hp' hsum hsum' i = seqPrefixWeight p p' i := rfl

/-- Generator vector `v₄ = (t₀, t₁, ...)` in `ℓ¹`. -/
noncomputable def vecV4EllOne {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i)
    (hsum : Summable p) (hsum' : Summable p') : EllOne :=
  ⟨suffixWeightInf p p', memℓp_one_of_nonneg (suffixWeightInf_nonneg hp hp' hsum hsum')
    (summable_suffixWeightInf hp hp' hsum hsum')⟩

@[simp]
theorem vecV4EllOne_apply {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i)
    (hsum : Summable p) (hsum' : Summable p') (i : ℕ) :
    vecV4EllOne hp hp' hsum hsum' i = suffixWeightInf p p' i := rfl

theorem vecV3EllOne_swap {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i)
    (hsum : Summable p) (hsum' : Summable p') :
    vecV3EllOne hp' hp hsum' hsum = vecV3EllOne hp hp' hsum hsum' := by
  ext i; exact seqPrefixWeight_swap p p' i

theorem vecV4EllOne_swap {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i)
    (hsum : Summable p) (hsum' : Summable p') :
    vecV4EllOne hp' hp hsum' hsum = vecV4EllOne hp hp' hsum hsum' := by
  ext i; exact suffixWeightInf_swap p p' i

/-- Identity `v₃ + v₄ = (∑' j, p'_j) • v₁ + (∑' j, p_j) • v₂` in `ℓ¹`. -/
theorem vecV3EllOne_add_vecV4EllOne {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i)
    (hsum : Summable p) (hsum' : Summable p') :
    vecV3EllOne hp hp' hsum hsum' + vecV4EllOne hp hp' hsum hsum' =
      (∑' j, p' j) • vecV1EllOne hp hsum + (∑' j, p j) • vecV2EllOne hp' hsum' := by
  ext i
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    vecV1EllOne_apply, vecV2EllOne_apply, vecV3EllOne_apply, vecV4EllOne_apply]
  exact seqPrefixWeight_add_suffixWeightInf hsum hsum' i

/-- The strip area sequence `(𝒜₀, 𝒜₁, ...) ∈ EllOne`. -/
noncomputable def stripAreaEllOne (A B C D : E2) {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i)
    (hsum : Summable p) (hsum' : Summable p') : EllOne :=
  ⟨stripAreaInf A B C D p p', memℓp_one_of_nonneg (stripAreaInf_nonneg A B C D p p')
    (summable_stripAreaInf A B C D hp hp' hsum hsum')⟩

@[simp]
theorem stripAreaEllOne_apply (A B C D : E2) {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i)
    (hsum : Summable p) (hsum' : Summable p') (i : ℕ) :
    stripAreaEllOne A B C D hp hp' hsum hsum' i = stripAreaInf A B C D p p' i := rfl

theorem stripAreaEllOne_reflectY (A B C D : E2) {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i)
    (hsum : Summable p) (hsum' : Summable p') :
    stripAreaEllOne (reflectY A) (reflectY B) (reflectY C) (reflectY D) hp hp' hsum hsum' =
      stripAreaEllOne A B C D hp hp' hsum hsum' := by
  ext i; exact stripAreaInf_reflectY A B C D p p' i

/-- Representation of `stripAreaEllOne A B C D` for any counter-clockwise convex quadrilateral. -/
theorem stripAreaEllOne_eq_comb_of_ccw {A B C D : E2} (hconv : IsCCWConvexQuad A B C D)
    {p p' : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i)
    (hsum : Summable p) (hsum' : Summable p')
    (hP : 0 < ∑' j, p j) (hP' : 0 < ∑' j, p' j) :
    stripAreaEllOne A B C D hp hp' hsum hsum' =
      (planarDet (B - A) (D - A) / (2 * ∑' j, p j)) • vecV1EllOne hp hsum +
      (planarDet (C - D) (D - A) / (2 * ∑' j, p' j)) • vecV2EllOne hp' hsum' +
      (planarDet (B - A) (C - D) / (2 * ((∑' j, p j) * (∑' j, p' j)))) •
        vecV3EllOne hp hp' hsum hsum' := by
  set P := ∑' j, p j; set P' := ∑' j, p' j
  ext i
  have h2 := two_mul_stripAreaInf_eq hconv hp hp' hsum hsum' hP hP' i
  simp only [stripAreaEllOne_apply, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, vecV1EllOne_apply, vecV2EllOne_apply, vecV3EllOne_apply]
  have hdiv1 : planarDet (B - A) (D - A) / (2 * P) =
      (planarDet (B - A) (D - A) / P) / 2 := by rw [mul_comm 2 P, ← div_div]
  have hdiv2 : planarDet (C - D) (D - A) / (2 * P') =
      (planarDet (C - D) (D - A) / P') / 2 := by rw [mul_comm 2 P', ← div_div]
  have hdiv3 : planarDet (B - A) (C - D) / (2 * (P * P')) =
      (planarDet (B - A) (C - D) / (P * P')) / 2 := by rw [mul_comm 2 (P * P'), ← div_div]
  rw [hdiv1, hdiv2, hdiv3]; linarith

/-- Monotone subdivision parameters `t : ℕ → ℝ` on `[0, 1]` with `t 0 = 0` and consecutive
step lengths proportional to `p : ℕ → ℝ` (`t (i + 1) - t i = c * p i` for some `c > 0`),
corresponding to points `A_i = A + t i • (B - A)` on segment `AB` (`main.tex`,
lines 421–423). -/
def IsSubdivParamsInf (p t : ℕ → ℝ) : Prop :=
  t 0 = 0 ∧ (∀ i, 0 ≤ t i ∧ t i ≤ 1) ∧ ∃ c : ℝ, 0 < c ∧ ∀ i, t (i + 1) - t i = c * p i

theorem isSubdivParamsInf_def (p t : ℕ → ℝ) :
    IsSubdivParamsInf p t ↔
      t 0 = 0 ∧ (∀ i, 0 ≤ t i ∧ t i ≤ 1) ∧ ∃ c : ℝ, 0 < c ∧ ∀ i, t (i + 1) - t i = c * p i :=
  Iff.rfl

/-- Area `[A_i A_{i+1} D_{i+1} D_i]` of the `i`-th strip quadrilateral defined by subdivision
parameters `t, t' : ℕ → ℝ` along opposite sides `AB` and `DC`. -/
noncomputable def stripAreaParams (A B C D : E2) (t t' : ℕ → ℝ) (i : ℕ) : ℝ :=
  quadArea (A + t i • (B - A)) (A + t (i + 1) • (B - A))
    (D + t' (i + 1) • (C - D)) (D + t' i • (C - D))

theorem stripAreaParams_def (A B C D : E2) (t t' : ℕ → ℝ) (i : ℕ) :
    stripAreaParams A B C D t t' i =
      quadArea (A + t i • (B - A)) (A + t (i + 1) • (B - A))
        (D + t' (i + 1) • (C - D)) (D + t' i • (C - D)) := rfl

/-- Telescoping identity `t i = c * ∑ j < i, p j` for subdivision parameters `t` with step ratio
`c`. -/
theorem IsSubdivParamsInf.eq_mul_sum {p t : ℕ → ℝ} (ht : IsSubdivParamsInf p t)
    {c : ℝ} (hstep : ∀ i, t (i + 1) - t i = c * p i) (i : ℕ) :
    t i = c * ∑ j ∈ Finset.range i, p j := by
  have htele : ∑ j ∈ Finset.range i, (t (j + 1) - t j) = t i - t 0 := Finset.sum_range_sub t i
  have hsum : c * ∑ j ∈ Finset.range i, p j = ∑ j ∈ Finset.range i, (t (j + 1) - t j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ ↦ (hstep j).symm)
  linarith [ht.1]

/-- Any nonnegative ratio sequence `p` admitting subdivision parameters `t` on `[0, 1]` is
summable (`main.tex`, lines 428–429). -/
theorem IsSubdivParamsInf.summable {p t : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i)
    (ht : IsSubdivParamsInf p t) : Summable p := by
  rcases ht.2.2 with ⟨c, hc, hstep⟩
  refine summable_of_sum_range_le (c := 1 / c) hp (fun n ↦ ?_)
  have hmul : c * ∑ j ∈ Finset.range n, p j = t n := (ht.eq_mul_sum hstep n).symm
  exact (le_div_iff₀' hc).mpr (by linarith [(ht.2.1 n).2])

/-- The limiting parameter `c * ∑' j, p j` of subdivision parameters `t` on `[0, 1]` is at most
`1`. -/
theorem IsSubdivParamsInf.mul_tsum_le_one {p t : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i)
    (ht : IsSubdivParamsInf p t) {c : ℝ} (hstep : ∀ i, t (i + 1) - t i = c * p i) :
    c * ∑' j, p j ≤ 1 := by
  have hsum : Summable p := ht.summable hp
  have htend : Filter.Tendsto (fun n : ℕ ↦ c * ∑ j ∈ Finset.range n, p j)
      Filter.atTop (𝓝 (c * ∑' j, p j)) :=
    hsum.hasSum.tendsto_sum_nat.const_mul c
  refine le_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [← ht.eq_mul_sum hstep n]
  exact (ht.2.1 n).2

/-- Canonical subdivision parameters `t_i = (∑_{j < i} p_j) / (∑' j, p_j)` converging to `1`
(`A_n → B`) for a nonnegative summable sequence `p` with positive total sum. -/
theorem isSubdivParamsInf_canon {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : Summable p) (hP : 0 < ∑' j, p j) :
    IsSubdivParamsInf p (fun i ↦ (∑ j ∈ Finset.range i, p j) / (∑' j, p j)) := by
  refine ⟨by simp, fun i ↦ ⟨div_nonneg (Finset.sum_nonneg fun j _ ↦ hp j) (le_of_lt hP),
    (div_le_one hP).mpr (hsum.sum_le_tsum (Finset.range i) fun j _ ↦ hp j)⟩,
    (∑' j, p j)⁻¹, inv_pos.mpr hP, fun i ↦ ?_⟩
  dsimp only; rw [Finset.sum_range_succ]; ring

private theorem isCCWConvexQuad_shrink {A B C D : E2} (h : IsCCWConvexQuad A B C D)
    {T T' : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1) (hT'0 : 0 < T') (hT'1 : T' ≤ 1) :
    IsCCWConvexQuad A (A + T • (B - A)) (D + T' • (C - D)) D := by
  rcases (isCCWConvexQuad_iff_cross A B C D).mp h with ⟨hc1, hc2, hc1g, hc2g⟩
  rw [isCCWConvexQuad_iff_cross]
  simp only [add_sub_cancel_left, planarDet_smul_left, planarDet_smul_right]
  refine ⟨mul_pos hT0 hc1, mul_pos hT'0 hc2, ?_, ?_⟩
  · have hident : T * planarDet (B - A) (D - A) + T' * (T * planarDet (B - A) (C - D)) =
        T * ((1 - T') * planarDet (B - A) (D - A) +
          T' * (planarDet (B - A) (D - A) + planarDet (B - A) (C - D))) := by ring
    rw [hident]
    exact mul_pos hT0 (add_pos_of_nonneg_of_pos
      (mul_nonneg (by linarith) (le_of_lt hc1)) (mul_pos hT'0 hc1g))
  · have hident : T' * planarDet (C - D) (D - A) + T' * (T * planarDet (B - A) (C - D)) =
        T' * ((1 - T) * planarDet (C - D) (D - A) +
          T * (planarDet (C - D) (D - A) + planarDet (B - A) (C - D))) := by ring
    rw [hident]
    exact mul_pos hT'0 (add_pos_of_nonneg_of_pos
      (mul_nonneg (by linarith) (le_of_lt hc2)) (mul_pos hT0 hc2g))

private theorem isConvexQuad_shrink {A B C D : E2} (h : IsConvexQuad A B C D)
    {T T' : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1) (hT'0 : 0 < T') (hT'1 : T' ≤ 1) :
    IsConvexQuad A (A + T • (B - A)) (D + T' • (C - D)) D :=
  h.elim (fun h1 ↦ Or.inl (isCCWConvexQuad_shrink h1 hT0 hT1 hT'0 hT'1))
    (fun h2 ↦ Or.inr (isCCWConvexQuad_shrink h2 hT'0 hT'1 hT0 hT1))

private theorem areParallelOpposite_shrink {A B C D : E2} (h : AreParallelOpposite A B C D)
    (T T' : ℝ) :
    AreParallelOpposite A (A + T • (B - A)) (D + T' • (C - D)) D := by
  rw [areParallelOpposite_def] at h ⊢
  simp only [add_sub_cancel_left, planarDet_smul_left, planarDet_smul_right, h, mul_zero]

private theorem inRegimeQ1_shrink {A B C D : E2} (h : InRegimeQ1 A B C D)
    {T T' : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1) (hT'0 : 0 < T') (hT'1 : T' ≤ 1) :
    InRegimeQ1 A (A + T • (B - A)) (D + T' • (C - D)) D := by
  rcases h with ⟨h1, hg1⟩ | ⟨h2, hg2⟩
  · refine Or.inl ⟨isCCWConvexQuad_shrink h1 hT0 hT1 hT'0 hT'1, ?_⟩
    simp only [add_sub_cancel_left, planarDet_smul_left, planarDet_smul_right]
    exact mul_pos hT'0 (mul_pos hT0 hg1)
  · refine Or.inr ⟨isCCWConvexQuad_shrink h2 hT'0 hT'1 hT0 hT1, ?_⟩
    simp only [add_sub_cancel_left, planarDet_smul_left, planarDet_smul_right]
    exact mul_pos hT0 (mul_pos hT'0 hg2)

private theorem inRegimeQ2_shrink {A B C D : E2} (h : InRegimeQ2 A B C D)
    {T T' : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1) (hT'0 : 0 < T') (hT'1 : T' ≤ 1) :
    InRegimeQ2 A (A + T • (B - A)) (D + T' • (C - D)) D := by
  rcases h with ⟨h1, hg1⟩ | ⟨h2, hg2⟩
  · refine Or.inl ⟨isCCWConvexQuad_shrink h1 hT0 hT1 hT'0 hT'1, ?_⟩
    simp only [add_sub_cancel_left, planarDet_smul_left, planarDet_smul_right]
    exact mul_neg_of_pos_of_neg hT'0 (mul_neg_of_pos_of_neg hT0 hg1)
  · refine Or.inr ⟨isCCWConvexQuad_shrink h2 hT'0 hT'1 hT0 hT1, ?_⟩
    simp only [add_sub_cancel_left, planarDet_smul_left, planarDet_smul_right]
    exact mul_neg_of_pos_of_neg hT0 (mul_neg_of_pos_of_neg hT'0 hg2)

private theorem subdivPointInf_shrink (X Y : E2) {p t : ℕ → ℝ}
    (ht : IsSubdivParamsInf p t) {c : ℝ} (hstep : ∀ i, t (i + 1) - t i = c * p i)
    (hP : ∑' j, p j ≠ 0) (i : ℕ) :
    subdivPointInf X (X + (c * ∑' j, p j) • (Y - X)) p i = X + t i • (Y - X) := by
  rw [subdivPointInf_def, add_sub_cancel_left, smul_smul, ht.eq_mul_sum hstep i]
  congr 2
  field_simp [hP]

private theorem stripAreaInf_shrink (A B C D : E2) {p p' t t' : ℕ → ℝ}
    (ht : IsSubdivParamsInf p t) {c : ℝ} (hstep : ∀ i, t (i + 1) - t i = c * p i)
    (ht' : IsSubdivParamsInf p' t') {c' : ℝ} (hstep' : ∀ i, t' (i + 1) - t' i = c' * p' i)
    (hP : ∑' j, p j ≠ 0) (hP' : ∑' j, p' j ≠ 0) :
    stripAreaInf A (A + (c * ∑' j, p j) • (B - A))
      (D + (c' * ∑' j, p' j) • (C - D)) D p p' = stripAreaParams A B C D t t' := by
  funext i
  simp only [stripAreaInf_def, stripAreaParams_def,
    subdivPointInf_shrink A B ht hstep hP, subdivPointInf_shrink D C ht' hstep' hP']

/-- A sequence `x ∈ EllOne` is *area attainable* for `p, p' : ℕ → ℝ` if there exist a strictly
convex planar quadrilateral `ABCD` and monotone subdivision parameters `t, t'` on `[0, 1]` with
consecutive steps proportional to `p, p'` whose strip areas `(𝒜_i)_{i ∈ ℕ}` equal `x`
(`main.tex`, lines 417–430). -/
def AreaAttainableEllOne (p p' : ℕ → ℝ) : Set EllOne :=
  {x : EllOne | ∃ A B C D : E2, IsConvexQuad A B C D ∧
    ∃ t t' : ℕ → ℝ, IsSubdivParamsInf p t ∧ IsSubdivParamsInf p' t' ∧
      stripAreaParams A B C D t t' = (x : ℕ → ℝ)}

theorem areaAttainableEllOne_def (p p' : ℕ → ℝ) :
    AreaAttainableEllOne p p' =
      {x : EllOne | ∃ A B C D : E2, IsConvexQuad A B C D ∧
        ∃ t t' : ℕ → ℝ, IsSubdivParamsInf p t ∧ IsSubdivParamsInf p' t' ∧
          stripAreaParams A B C D t t' = (x : ℕ → ℝ)} := rfl

/-- Area-attainable sequences in `EllOne` arising from non-parallel convex quadrilaterals in
regime `𝒬₁`. -/
def AreaAttainableQ1EllOne (p p' : ℕ → ℝ) : Set EllOne :=
  {x : EllOne | ∃ A B C D : E2, InRegimeQ1 A B C D ∧
    ∃ t t' : ℕ → ℝ, IsSubdivParamsInf p t ∧ IsSubdivParamsInf p' t' ∧
      stripAreaParams A B C D t t' = (x : ℕ → ℝ)}

theorem areaAttainableQ1EllOne_def (p p' : ℕ → ℝ) :
    AreaAttainableQ1EllOne p p' =
      {x : EllOne | ∃ A B C D : E2, InRegimeQ1 A B C D ∧
        ∃ t t' : ℕ → ℝ, IsSubdivParamsInf p t ∧ IsSubdivParamsInf p' t' ∧
          stripAreaParams A B C D t t' = (x : ℕ → ℝ)} := rfl

/-- Area-attainable sequences in `EllOne` arising from non-parallel convex quadrilaterals in
regime `𝒬₂`. -/
def AreaAttainableQ2EllOne (p p' : ℕ → ℝ) : Set EllOne :=
  {x : EllOne | ∃ A B C D : E2, InRegimeQ2 A B C D ∧
    ∃ t t' : ℕ → ℝ, IsSubdivParamsInf p t ∧ IsSubdivParamsInf p' t' ∧
      stripAreaParams A B C D t t' = (x : ℕ → ℝ)}

theorem areaAttainableQ2EllOne_def (p p' : ℕ → ℝ) :
    AreaAttainableQ2EllOne p p' =
      {x : EllOne | ∃ A B C D : E2, InRegimeQ2 A B C D ∧
        ∃ t t' : ℕ → ℝ, IsSubdivParamsInf p t ∧ IsSubdivParamsInf p' t' ∧
          stripAreaParams A B C D t t' = (x : ℕ → ℝ)} := rfl

/-- Area-attainable sequences in `EllOne` arising from convex quadrilaterals with parallel opposite
sides `AB ∥ CD`. -/
def AreaAttainableParallelEllOne (p p' : ℕ → ℝ) : Set EllOne :=
  {x : EllOne | ∃ A B C D : E2, IsConvexQuad A B C D ∧ AreParallelOpposite A B C D ∧
    ∃ t t' : ℕ → ℝ, IsSubdivParamsInf p t ∧ IsSubdivParamsInf p' t' ∧
      stripAreaParams A B C D t t' = (x : ℕ → ℝ)}

theorem areaAttainableParallelEllOne_def (p p' : ℕ → ℝ) :
    AreaAttainableParallelEllOne p p' =
      {x : EllOne | ∃ A B C D : E2, IsConvexQuad A B C D ∧ AreParallelOpposite A B C D ∧
        ∃ t t' : ℕ → ℝ, IsSubdivParamsInf p t ∧ IsSubdivParamsInf p' t' ∧
          stripAreaParams A B C D t t' = (x : ℕ → ℝ)} := rfl

/-- Geometric endpoint reduction (`main.tex`, lines 449–450): for nonnegative summable `p, p'`
with positive total sums, we may assume `A_n → B` and `D_n → C`, reducing `AreaAttainableEllOne`
to `stripAreaInf`. -/
theorem areaAttainableEllOne_iff_subdivPointInf {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i)
    (hsum : Summable p) (hsum' : Summable p')
    (hP : 0 < ∑' j, p j) (hP' : 0 < ∑' j, p' j) (x : EllOne) :
    x ∈ AreaAttainableEllOne p p' ↔
      ∃ A B C D : E2, IsConvexQuad A B C D ∧ stripAreaInf A B C D p p' = (x : ℕ → ℝ) := by
  simp only [AreaAttainableEllOne, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨A, B, C, D, hconv, t, t', ht, ht', hx⟩
    rcases ht.2.2 with ⟨c, hc, hstep⟩
    rcases ht'.2.2 with ⟨c', hc', hstep'⟩
    refine ⟨A, A + (c * ∑' j, p j) • (B - A), D + (c' * ∑' j, p' j) • (C - D), D,
      isConvexQuad_shrink hconv (mul_pos hc hP) (ht.mul_tsum_le_one hp hstep)
        (mul_pos hc' hP') (ht'.mul_tsum_le_one hp' hstep'), ?_⟩
    rw [stripAreaInf_shrink A B C D ht hstep ht' hstep' (ne_of_gt hP) (ne_of_gt hP'), hx]
  · rintro ⟨A, B, C, D, hconv, hx⟩
    exact ⟨A, B, C, D, hconv, _, _,
      isSubdivParamsInf_canon hp hsum hP, isSubdivParamsInf_canon hp' hsum' hP', hx⟩

/-- Geometric endpoint reduction (`main.tex`, lines 449–450) in the parallel regime `AB ∥ CD`. -/
theorem areaAttainableParallelEllOne_iff_subdivPointInf {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i)
    (hsum : Summable p) (hsum' : Summable p')
    (hP : 0 < ∑' j, p j) (hP' : 0 < ∑' j, p' j) (x : EllOne) :
    x ∈ AreaAttainableParallelEllOne p p' ↔
      ∃ A B C D : E2, IsConvexQuad A B C D ∧ AreParallelOpposite A B C D ∧
        stripAreaInf A B C D p p' = (x : ℕ → ℝ) := by
  simp only [AreaAttainableParallelEllOne, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨A, B, C, D, hconv, hpar, t, t', ht, ht', hx⟩
    rcases ht.2.2 with ⟨c, hc, hstep⟩
    rcases ht'.2.2 with ⟨c', hc', hstep'⟩
    refine ⟨A, A + (c * ∑' j, p j) • (B - A), D + (c' * ∑' j, p' j) • (C - D), D,
      isConvexQuad_shrink hconv (mul_pos hc hP) (ht.mul_tsum_le_one hp hstep)
        (mul_pos hc' hP') (ht'.mul_tsum_le_one hp' hstep'),
      areParallelOpposite_shrink hpar _ _, ?_⟩
    rw [stripAreaInf_shrink A B C D ht hstep ht' hstep' (ne_of_gt hP) (ne_of_gt hP'), hx]
  · rintro ⟨A, B, C, D, hconv, hpar, hx⟩
    exact ⟨A, B, C, D, hconv, hpar, _, _,
      isSubdivParamsInf_canon hp hsum hP, isSubdivParamsInf_canon hp' hsum' hP', hx⟩

/-- Geometric endpoint reduction (`main.tex`, lines 449–450) in regime `𝒬₁`. -/
theorem areaAttainableQ1EllOne_iff_subdivPointInf {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i)
    (hsum : Summable p) (hsum' : Summable p')
    (hP : 0 < ∑' j, p j) (hP' : 0 < ∑' j, p' j) (x : EllOne) :
    x ∈ AreaAttainableQ1EllOne p p' ↔
      ∃ A B C D : E2, InRegimeQ1 A B C D ∧ stripAreaInf A B C D p p' = (x : ℕ → ℝ) := by
  simp only [AreaAttainableQ1EllOne, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨A, B, C, D, hq1, t, t', ht, ht', hx⟩
    rcases ht.2.2 with ⟨c, hc, hstep⟩
    rcases ht'.2.2 with ⟨c', hc', hstep'⟩
    refine ⟨A, A + (c * ∑' j, p j) • (B - A), D + (c' * ∑' j, p' j) • (C - D), D,
      inRegimeQ1_shrink hq1 (mul_pos hc hP) (ht.mul_tsum_le_one hp hstep)
        (mul_pos hc' hP') (ht'.mul_tsum_le_one hp' hstep'), ?_⟩
    rw [stripAreaInf_shrink A B C D ht hstep ht' hstep' (ne_of_gt hP) (ne_of_gt hP'), hx]
  · rintro ⟨A, B, C, D, hq1, hx⟩
    exact ⟨A, B, C, D, hq1, _, _,
      isSubdivParamsInf_canon hp hsum hP, isSubdivParamsInf_canon hp' hsum' hP', hx⟩

/-- Geometric endpoint reduction (`main.tex`, lines 449–450) in regime `𝒬₂`. -/
theorem areaAttainableQ2EllOne_iff_subdivPointInf {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i)
    (hsum : Summable p) (hsum' : Summable p')
    (hP : 0 < ∑' j, p j) (hP' : 0 < ∑' j, p' j) (x : EllOne) :
    x ∈ AreaAttainableQ2EllOne p p' ↔
      ∃ A B C D : E2, InRegimeQ2 A B C D ∧ stripAreaInf A B C D p p' = (x : ℕ → ℝ) := by
  simp only [AreaAttainableQ2EllOne, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨A, B, C, D, hq2, t, t', ht, ht', hx⟩
    rcases ht.2.2 with ⟨c, hc, hstep⟩
    rcases ht'.2.2 with ⟨c', hc', hstep'⟩
    refine ⟨A, A + (c * ∑' j, p j) • (B - A), D + (c' * ∑' j, p' j) • (C - D), D,
      inRegimeQ2_shrink hq2 (mul_pos hc hP) (ht.mul_tsum_le_one hp hstep)
        (mul_pos hc' hP') (ht'.mul_tsum_le_one hp' hstep'), ?_⟩
    rw [stripAreaInf_shrink A B C D ht hstep ht' hstep' (ne_of_gt hP) (ne_of_gt hP'), hx]
  · rintro ⟨A, B, C, D, hq2, hx⟩
    exact ⟨A, B, C, D, hq2, _, _,
      isSubdivParamsInf_canon hp hsum hP, isSubdivParamsInf_canon hp' hsum' hP', hx⟩

theorem areaAttainableParallelEllOne_eq_openAngle {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i) (hsum : Summable p) (hsum' : Summable p')
    (hP : 0 < ∑' j, p j) (hP' : 0 < ∑' j, p' j) :
    AreaAttainableParallelEllOne p p' =
      OpenAngle (vecV1EllOne hp hsum) (vecV2EllOne hp' hsum') := by
  set P := ∑' j, p j; set P' := ∑' j, p' j
  let v₁ := vecV1EllOne hp hsum; let v₂ := vecV2EllOne hp' hsum'
  ext x
  rw [areaAttainableParallelEllOne_iff_subdivPointInf hp hp' hsum hsum' hP hP', mem_openAngle_iff]
  constructor
  · rintro ⟨A, B, C, D, hconv, hpar, hx⟩
    have hx_eq : stripAreaEllOne A B C D hp hp' hsum hsum' = x := lp.ext hx
    subst hx_eq
    suffices hccw : ∀ A' B' C' D' : E2, IsCCWConvexQuad A' B' C' D' →
        AreParallelOpposite A' B' C' D' → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
          stripAreaEllOne A' B' C' D' hp hp' hsum hsum' = a • v₁ + b • v₂ by
      rcases hconv with h1 | h2
      · exact hccw A B C D h1 hpar
      · rw [← stripAreaEllOne_reflectY A B C D hp hp' hsum hsum']
        refine hccw _ _ _ _ h2.rev_reflectY ?_
        rw [areParallelOpposite_def, ← reflectY_sub, ← reflectY_sub, planarDet_reflectY]
        rw [areParallelOpposite_def] at hpar; rw [hpar, neg_zero]
    intro A' B' C' D' h1 hpar'
    rcases (isCCWConvexQuad_iff_cross A' B' C' D').mp h1 with ⟨hc1, hc2, _, _⟩
    refine ⟨planarDet (B' - A') (D' - A') / (2 * P), planarDet (C' - D') (D' - A') / (2 * P'),
      div_pos hc1 (by linarith), div_pos hc2 (by linarith), ?_⟩
    rw [stripAreaEllOne_eq_comb_of_ccw h1 hp hp' hsum hsum' hP hP', hpar', zero_div, zero_smul,
      add_zero]
  · rintro ⟨a, b, ha, hb, rfl⟩
    rcases exists_isCCWConvexQuad_of_cross (c₁ := 2 * P * a) (c₂ := 2 * P' * b) (γ := 0)
      (by positivity) (by positivity) (by positivity) (by positivity) with
      ⟨A, B, C, D, hccw, hdet1, hdet2, hdet3⟩
    refine ⟨A, B, C, D, hccw.isConvexQuad, hdet3, ?_⟩
    have hcomb := stripAreaEllOne_eq_comb_of_ccw hccw hp hp' hsum hsum' hP hP'
    rw [hdet1, hdet2, hdet3, zero_div, zero_smul, add_zero,
      mul_div_cancel_left₀ a (by positivity), mul_div_cancel_left₀ b (by positivity)] at hcomb
    exact funext (fun i ↦ congrArg (fun z : EllOne ↦ z i) hcomb)

theorem areaAttainableQ1EllOne_eq_openTrihedralAngle {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i) (hsum : Summable p) (hsum' : Summable p')
    (hP : 0 < ∑' j, p j) (hP' : 0 < ∑' j, p' j) :
    AreaAttainableQ1EllOne p p' =
      OpenTrihedralAngle (vecV1EllOne hp hsum) (vecV2EllOne hp' hsum')
        (vecV3EllOne hp hp' hsum hsum') := by
  set P := ∑' j, p j; set P' := ∑' j, p' j
  let v₁ := vecV1EllOne hp hsum; let v₂ := vecV2EllOne hp' hsum'
  let v₃ := vecV3EllOne hp hp' hsum hsum'
  ext x
  rw [areaAttainableQ1EllOne_iff_subdivPointInf hp hp' hsum hsum' hP hP',
    mem_openTrihedralAngle_iff]
  constructor
  · rintro ⟨A, B, C, D, hq1, hx⟩
    have hx_eq : stripAreaEllOne A B C D hp hp' hsum hsum' = x := lp.ext hx
    subst hx_eq
    suffices hccw : ∀ A' B' C' D' : E2, IsCCWConvexQuad A' B' C' D' →
        0 < planarDet (B' - A') (C' - D') → ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧
          stripAreaEllOne A' B' C' D' hp hp' hsum hsum' = a • v₁ + b • v₂ + c • v₃ by
      rcases hq1 with ⟨h1, hg1⟩ | ⟨h2, hg2⟩
      · exact hccw A B C D h1 hg1
      · rw [← stripAreaEllOne_reflectY A B C D hp hp' hsum hsum']
        refine hccw _ _ _ _ h2.rev_reflectY ?_
        rw [← reflectY_sub, ← reflectY_sub, planarDet_reflectY, planarDet_swap]; linarith
    intro A' B' C' D' h1 hg1
    rcases (isCCWConvexQuad_iff_cross A' B' C' D').mp h1 with ⟨hc1, hc2, _, _⟩
    exact ⟨planarDet (B' - A') (D' - A') / (2 * P), planarDet (C' - D') (D' - A') / (2 * P'),
      planarDet (B' - A') (C' - D') / (2 * (P * P')),
      div_pos hc1 (by linarith), div_pos hc2 (by linarith), div_pos hg1 (by positivity),
      stripAreaEllOne_eq_comb_of_ccw h1 hp hp' hsum hsum' hP hP'⟩
  · rintro ⟨a, b, c, ha, hb, hc, rfl⟩
    set c₁ := 2 * P * a; set c₂ := 2 * P' * b; set γ := 2 * (P * P') * c
    rcases exists_isCCWConvexQuad_of_cross (c₁ := c₁) (c₂ := c₂) (γ := γ)
      (by positivity) (by positivity) (by positivity) (by positivity) with
      ⟨A, B, C, D, hccw, hdet1, hdet2, hdet3⟩
    refine ⟨A, B, C, D, Or.inl ⟨hccw, hdet3 ▸ by positivity⟩, ?_⟩
    have hcomb := stripAreaEllOne_eq_comb_of_ccw hccw hp hp' hsum hsum' hP hP'
    rw [hdet1, hdet2, hdet3, mul_div_cancel_left₀ a (by positivity),
      mul_div_cancel_left₀ b (by positivity), mul_div_cancel_left₀ c (by positivity)] at hcomb
    exact funext (fun i ↦ congrArg (fun z : EllOne ↦ z i) hcomb)

theorem areaAttainableQ2EllOne_eq_openTrihedralAngle {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i) (hsum : Summable p) (hsum' : Summable p')
    (hP : 0 < ∑' j, p j) (hP' : 0 < ∑' j, p' j) :
    AreaAttainableQ2EllOne p p' =
      OpenTrihedralAngle (vecV1EllOne hp hsum) (vecV2EllOne hp' hsum')
        (vecV4EllOne hp hp' hsum hsum') := by
  set P := ∑' j, p j; set P' := ∑' j, p' j
  let v₁ := vecV1EllOne hp hsum; let v₂ := vecV2EllOne hp' hsum'
  let v₃ := vecV3EllOne hp hp' hsum hsum'; let v₄ := vecV4EllOne hp hp' hsum hsum'
  ext x
  rw [areaAttainableQ2EllOne_iff_subdivPointInf hp hp' hsum hsum' hP hP',
    mem_openTrihedralAngle_iff]
  constructor
  · rintro ⟨A, B, C, D, hq2, hx⟩
    have hx_eq : stripAreaEllOne A B C D hp hp' hsum hsum' = x := lp.ext hx
    subst hx_eq
    suffices hccw : ∀ A' B' C' D' : E2, IsCCWConvexQuad A' B' C' D' →
        planarDet (B' - A') (C' - D') < 0 → ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧
          stripAreaEllOne A' B' C' D' hp hp' hsum hsum' = a • v₁ + b • v₂ + c • v₄ by
      rcases hq2 with ⟨h1, hg1⟩ | ⟨h2, hg2⟩
      · exact hccw A B C D h1 hg1
      · rw [← stripAreaEllOne_reflectY A B C D hp hp' hsum hsum']
        refine hccw _ _ _ _ h2.rev_reflectY ?_
        rw [← reflectY_sub, ← reflectY_sub, planarDet_reflectY, planarDet_swap]; linarith
    intro A' B' C' D' h1 hg1
    rcases (isCCWConvexQuad_iff_cross A' B' C' D').mp h1 with ⟨hc1, hc2, _, _⟩
    have hc1g : 0 < planarDet (B' - A') (D' - A') + planarDet (B' - A') (C' - D') := by
      have hB : 0 < planarDet (C' - B') (A' - B') := h1.2.1
      have hB' : planarDet (C' - B') (A' - B') =
          planarDet (B' - A') (D' - A') + planarDet (B' - A') (C' - D') := by
        simp only [planarDet_def, PiLp.sub_apply]; ring
      linarith
    set δ := -planarDet (B' - A') (C' - D')
    refine ⟨(planarDet (B' - A') (D' - A') - δ) / (2 * P),
      (planarDet (C' - D') (D' - A') - δ) / (2 * P'), δ / (2 * (P * P')),
      div_pos (by dsimp [δ]; linarith) (by linarith),
      div_pos (by dsimp [δ]; linarith) (by linarith),
      div_pos (neg_pos.mpr hg1) (by positivity), ?_⟩
    dsimp [v₁, v₂, v₃, v₄]
    rw [stripAreaEllOne_eq_comb_of_ccw h1 hp hp' hsum hsum' hP hP',
      eq_sub_of_add_eq' (vecV3EllOne_add_vecV4EllOne hp hp' hsum hsum')]
    ext i
    simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, vecV1EllOne_apply, vecV2EllOne_apply, vecV3EllOne_apply]
    dsimp [P, P', δ]; have hP_ne : P ≠ 0 := ne_of_gt hP; have hP'_ne : P' ≠ 0 := ne_of_gt hP'
    dsimp [P, P'] at hP_ne hP'_ne; field_simp [hP_ne, hP'_ne]; ring
  · rintro ⟨a, b, c, ha, hb, hc, rfl⟩
    set δ := 2 * (P * P') * c; set c₁ := 2 * P * a + δ; set c₂ := 2 * P' * b + δ
    have hγ₁ : 0 < c₁ + (-δ) := by
      have h1 : c₁ + (-δ) = 2 * P * a := by dsimp [c₁]; ring
      rw [h1]; positivity
    have hγ₂ : 0 < c₂ + (-δ) := by
      have h1 : c₂ + (-δ) = 2 * P' * b := by dsimp [c₂]; ring
      rw [h1]; positivity
    rcases exists_isCCWConvexQuad_of_cross (c₁ := c₁) (c₂ := c₂) (γ := -δ)
      (by positivity) (by positivity) hγ₁ hγ₂ with ⟨A, B, C, D, hccw, hdet1, hdet2, hdet3⟩
    refine ⟨A, B, C, D, Or.inl ⟨hccw,
      by rw [hdet3]; linarith [show 0 < δ by positivity]⟩, ?_⟩
    have hcomb := stripAreaEllOne_eq_comb_of_ccw hccw hp hp' hsum hsum' hP hP'
    rw [hdet1, hdet2, hdet3] at hcomb
    have hV4 := eq_sub_of_add_eq' (vecV3EllOne_add_vecV4EllOne hp hp' hsum hsum')
    have hP_ne : P ≠ 0 := ne_of_gt hP; have hP'_ne : P' ≠ 0 := ne_of_gt hP'
    have hident : stripAreaEllOne A B C D hp hp' hsum hsum' = a • v₁ + b • v₂ + c • v₄ := by
      dsimp [v₁, v₂, v₃, v₄] at *; rw [hcomb, hV4]; ext i
      simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, vecV1EllOne_apply, vecV2EllOne_apply, vecV3EllOne_apply]
      dsimp [P, P', c₁, c₂, δ] at hP_ne hP'_ne ⊢; field_simp [hP_ne, hP'_ne]; ring
    exact funext (fun i ↦ congrArg (fun z : EllOne ↦ z i) hident)

/-- Decomposition `𝒜 = 𝒜_∥ ∪ 𝒜' ∪ 𝒜''` of area-attainable sequences in `ℓ¹`. -/
theorem areaAttainableEllOne_eq_union_regimes (p p' : ℕ → ℝ) :
    AreaAttainableEllOne p p' =
      AreaAttainableParallelEllOne p p' ∪
      AreaAttainableQ1EllOne p p' ∪
      AreaAttainableQ2EllOne p p' := by
  ext x
  simp only [AreaAttainableEllOne, AreaAttainableParallelEllOne, AreaAttainableQ1EllOne,
    AreaAttainableQ2EllOne, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨A, B, C, D, hconv, t, t', ht, ht', hx⟩
    rcases hconv with h1 | h2
    · rcases lt_trichotomy (planarDet (B - A) (C - D)) 0 with hlt | heq | hgt
      · right; exact ⟨A, B, C, D, Or.inl ⟨h1, hlt⟩, t, t', ht, ht', hx⟩
      · left; left; exact ⟨A, B, C, D, Or.inl h1, heq, t, t', ht, ht', hx⟩
      · left; right; exact ⟨A, B, C, D, Or.inl ⟨h1, hgt⟩, t, t', ht, ht', hx⟩
    · rcases lt_trichotomy (planarDet (C - D) (B - A)) 0 with hlt | heq | hgt
      · right; exact ⟨A, B, C, D, Or.inr ⟨h2, hlt⟩, t, t', ht, ht', hx⟩
      · left; left
        refine ⟨A, B, C, D, Or.inr h2, ?_, t, t', ht, ht', hx⟩
        rw [areParallelOpposite_def, planarDet_swap, heq, neg_zero]
      · left; right; exact ⟨A, B, C, D, Or.inr ⟨h2, hgt⟩, t, t', ht, ht', hx⟩
  · rintro ((⟨A, B, C, D, hconv, _, t, t', ht, ht', hx⟩ |
      ⟨A, B, C, D, hq1, t, t', ht, ht', hx⟩) | ⟨A, B, C, D, hq2, t, t', ht, ht', hx⟩)
    · exact ⟨A, B, C, D, hconv, t, t', ht, ht', hx⟩
    · rcases hq1 with ⟨h1, _⟩ | ⟨h2, _⟩ <;>
        exact ⟨A, B, C, D, by tauto, t, t', ht, ht', hx⟩
    · rcases hq2 with ⟨h1, _⟩ | ⟨h2, _⟩ <;>
        exact ⟨A, B, C, D, by tauto, t, t', ht, ht', hx⟩

/-- Exact cone characterization of `AreaAttainableEllOne p p'` for all nonnegative summable
sequences `p, p' : ℕ → ℝ` with positive total sums. -/
theorem areaAttainableEllOne_eq_union {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i)
    (hsum : Summable p) (hsum' : Summable p')
    (hP : 0 < ∑' j, p j) (hP' : 0 < ∑' j, p' j) :
    AreaAttainableEllOne p p' =
      OpenAngle (vecV1EllOne hp hsum) (vecV2EllOne hp' hsum') ∪
      OpenTrihedralAngle (vecV1EllOne hp hsum) (vecV2EllOne hp' hsum')
        (vecV3EllOne hp hp' hsum hsum') ∪
      OpenTrihedralAngle (vecV1EllOne hp hsum) (vecV2EllOne hp' hsum')
        (vecV4EllOne hp hp' hsum hsum') := by
  rw [areaAttainableEllOne_eq_union_regimes,
    areaAttainableParallelEllOne_eq_openAngle hp hp' hsum hsum' hP hP',
    areaAttainableQ1EllOne_eq_openTrihedralAngle hp hp' hsum hsum' hP hP',
    areaAttainableQ2EllOne_eq_openTrihedralAngle hp hp' hsum hsum' hP hP']

/-- Necessity of `p ∈ ℓ¹` (`main.tex`, lines 428–429): if subdivision parameters `0 ≤ t i ≤ 1`
along a finite segment `AB` satisfy `t (i + 1) - t i = c * p i` with `c > 0` and `p i > 0`, then
`p` is summable. -/
theorem summable_of_pos_subdiv_ratio {p : ℕ → ℝ} (hp : ∀ i, 0 < p i)
    {t : ℕ → ℝ} (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1)
    {c : ℝ} (hc : 0 < c) (hstep : ∀ i, t (i + 1) - t i = c * p i) :
    Summable p := by
  refine summable_of_sum_range_le (c := 1 / c) (fun i ↦ le_of_lt (hp i)) (fun n ↦ ?_)
  have hsum : c * ∑ i ∈ Finset.range n, p i = t n - t 0 := by
    calc c * ∑ i ∈ Finset.range n, p i
        = ∑ i ∈ Finset.range n, c * p i := Finset.mul_sum _ _ _
      _ = ∑ i ∈ Finset.range n, (t (i + 1) - t i) :=
          Finset.sum_congr rfl (fun i _ ↦ (hstep i).symm)
      _ = t n - t 0 := Finset.sum_range_sub t n
  exact (le_div_iff₀' hc).mpr (by linarith [ht0 0, ht1 n])

/-- `AreaAttainableEllOne p p'` is empty whenever `p ∉ ℓ¹` or `p' ∉ ℓ¹` (`main.tex`,
lines 428–429). -/
theorem areaAttainableEllOne_eq_empty_of_not_summable {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i)
    (h : ¬ Summable p ∨ ¬ Summable p') :
    AreaAttainableEllOne p p' = ∅ := by
  ext x
  simp only [AreaAttainableEllOne, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, _, _, _, _, _, _, ht, ht', _⟩
  exact h.elim (fun hn ↦ hn (ht.summable hp)) (fun hn ↦ hn (ht'.summable hp'))

/-- Every sequence in `AreaAttainableEllOne p p'` has strictly positive coordinates when `p` and
`p'` are positive. -/
theorem areaAttainableEllOne_pos {p p' : ℕ → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i)
    {x : EllOne} (hx : x ∈ AreaAttainableEllOne p p') (i : ℕ) :
    0 < x i := by
  rcases hx with ⟨A, B, C, D, hconv, t, t', ht, ht', hseq⟩
  let hp₀ : ∀ j, 0 ≤ p j := fun j ↦ le_of_lt (hp j)
  let hp'₀ : ∀ j, 0 ≤ p' j := fun j ↦ le_of_lt (hp' j)
  have hsum : Summable p := ht.summable hp₀
  have hsum' : Summable p' := ht'.summable hp'₀
  have hP : 0 < ∑' j, p j := lt_of_lt_of_le (hp 0) (hsum.le_tsum 0 (fun j _ ↦ hp₀ j))
  have hP' : 0 < ∑' j, p' j := lt_of_lt_of_le (hp' 0) (hsum'.le_tsum 0 (fun j _ ↦ hp'₀ j))
  have hx_mem : x ∈ AreaAttainableEllOne p p' := ⟨A, B, C, D, hconv, t, t', ht, ht', hseq⟩
  rw [areaAttainableEllOne_eq_union hp₀ hp'₀ hsum hsum' hP hP'] at hx_mem
  have hv1 : 0 < vecV1EllOne hp₀ hsum i := hp i
  have hv2 : 0 < vecV2EllOne hp'₀ hsum' i := hp' i
  have hv3 : 0 < vecV3EllOne hp₀ hp'₀ hsum hsum' i := seqPrefixWeight_pos hp hp' i
  have hv4 : 0 < vecV4EllOne hp₀ hp'₀ hsum hsum' i := suffixWeightInf_pos hp hp' hsum hsum' i
  rcases hx_mem with ((⟨a, b, ha, hb, rfl⟩ | ⟨a, b, c, ha, hb, hc, rfl⟩) |
    ⟨a, b, c, ha, hb, hc, rfl⟩)
  · simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
  · simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
  · simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity

/-- `AreaAttainableEllOne p p'` is closed under positive scalar multiplication. -/
theorem smul_mem_areaAttainableEllOne {p p' : ℕ → ℝ}
    {t : ℝ} (ht : 0 < t) {x : EllOne} (hx : x ∈ AreaAttainableEllOne p p') :
    t • x ∈ AreaAttainableEllOne p p' := by
  rcases hx with ⟨A, B, C, D, hconv, s, s', hs, hs', hseq⟩
  let sc : E2 → E2 := fun P ↦ mkE2 (t * P 0) (P 1)
  have hsc_sub : ∀ P Q : E2, sc P - sc Q = sc (P - Q) := fun P Q ↦ by
    ext i; fin_cases i <;> simp [sc]; ring
  have hsc_det : ∀ u v : E2, planarDet (sc u) (sc v) = t * planarDet u v := fun u v ↦ by
    simp only [sc, planarDet_def, mkE2_zero, mkE2_one]; ring
  have hsc_ccw : ∀ P Q R S : E2, IsCCWConvexQuad P Q R S →
      IsCCWConvexQuad (sc P) (sc Q) (sc R) (sc S) := by
    intro P Q R S ⟨h1, h2, h3, h4⟩
    simp only [isCCWConvexQuad_def, hsc_sub, hsc_det]
    exact ⟨mul_pos ht h1, mul_pos ht h2, mul_pos ht h3, mul_pos ht h4⟩
  have hsc_pt : ∀ X Y : E2, ∀ r : ℝ,
      sc X + r • (sc Y - sc X) = sc (X + r • (Y - X)) := by
    intro X Y r
    ext m; fin_cases m <;> simp [sc]; ring
  refine ⟨sc A, sc B, sc C, sc D,
    hconv.elim (fun h1 ↦ Or.inl (hsc_ccw A B C D h1))
      (fun h2 ↦ Or.inr (hsc_ccw D C B A h2)),
    s, s', hs, hs', ?_⟩
  ext j
  have hj := congrFun hseq j
  rw [stripAreaParams_def, hsc_pt, hsc_pt, hsc_pt, hsc_pt]
  simp only [quadArea_def, hsc_sub, hsc_det, ← mul_add, abs_mul, abs_of_pos ht, mul_div_assoc,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  simpa only [stripAreaParams_def, quadArea_def] using congrArg (t * ·) hj

end Papers.arxiv_2305_13070
