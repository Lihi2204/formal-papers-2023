module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiu-Yuen Cheng, Zhongzi Wang,
   "Distributions of points on non-extensible closed curves in $\R^3$ realizing maximum
   energies", arXiv:2306.10488, https://arxiv.org/abs/2306.10488, DOI:
   https://doi.org/10.1007/s10711-023-00808-9. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.10488/README.md.
-/

public import PaperLib.Geometry.Polygon.Chord.Concave
public import Papers.arxiv_2306_10488.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Pairwise Energy Functionals, Step Decomposition, Moment of Inertia, and Diameter Limit

Formalization of the energy functionals `E^f_n` and `E^\alpha_n`, their `k`-step chord
decompositions, the moment-of-inertia identity for `E^2_n`, the large-`\alpha` diameter limit, and
the statement of the double straight arc conjecture from Shiu-Yuen Cheng and Zhongzi Wang,
*Distributions of points on non-extensible closed curves in $\mathbb{R}^3$ realizing maximum
energies* (`arXiv:2306.10488`).

## Main declarations

* `Papers.«arxiv-2306.10488».pairEnergyWithBot`, `Papers.«arxiv-2306.10488».pairEnergy`,
  `Papers.«arxiv-2306.10488».pairEnergyWithBot_eq_coe_of_pos`,
  `Papers.«arxiv-2306.10488».pairEnergyWithBot_map_isometry`,
  `Papers.«arxiv-2306.10488».pairEnergyWithBot_comp_equiv`.
* `Papers.«arxiv-2306.10488».powerKernel`, `Papers.«arxiv-2306.10488».continuousOn_powerKernel`,
  `Papers.«arxiv-2306.10488».strictMonoOn_powerKernel`,
  `Papers.«arxiv-2306.10488».powerEnergyWithBot`, `Papers.«arxiv-2306.10488».powerEnergy`,
  `Papers.«arxiv-2306.10488».powerEnergyWithBot_eq_coe_of_pos_alpha`.
* `Papers.«arxiv-2306.10488».stepEnergyWithBot`, `Papers.«arxiv-2306.10488».stepEnergy`,
  `Papers.«arxiv-2306.10488».stepWeight`,
  `Papers.«arxiv-2306.10488».pairEnergy_eq_sum_stepEnergy`,
  `Papers.«arxiv-2306.10488».two_nsmul_pairEnergyWithBot_eq`.
* `Papers.«arxiv-2306.10488».powerEnergy_two_eq_mul_sum_dist_centroid_sq`,
  `Papers.«arxiv-2306.10488».powerEnergy_two_eq_mul_sum_norm_sq_of_sum_eq_zero`,
  `Papers.«arxiv-2306.10488».tendsto_powerEnergy_rpow_inv_atTop`,
  `Papers.«arxiv-2306.10488».DoubleStraightArcConjecture`.

## Source correspondence

* Section 1.1 (`Cheng-Wang_4.tex`, lines 128–164): equations `(1.1)` and `(1.2)`
  (`pairEnergyWithBot`, `pairEnergy`, `powerKernel`, `powerEnergyWithBot`, `powerEnergy`).
* Section 1.1 (`Cheng-Wang_4.tex`, lines 198–200): Conjecture `\label{large enough}`
  (`DoubleStraightArcConjecture`).
* Section 1.2 (`Cheng-Wang_4.tex`, line 231): large-`\alpha` diameter limit
  (`tendsto_powerEnergy_rpow_inv_atTop`).
* Section 4.3 (`Cheng-Wang_4.tex`, lines 626–652): Remark `\label{moment of inertia}`
  (`powerEnergy_two_eq_mul_sum_dist_centroid_sq`,
  `powerEnergy_two_eq_mul_sum_norm_sq_of_sum_eq_zero`).
* Section 5 (`Cheng-Wang_4.tex`, lines 664–668): equations `(5.1)` and `(5.2)`
  (`stepEnergyWithBot`, `stepEnergy`, `stepWeight`, `pairEnergy_eq_sum_stepEnergy`,
  `two_nsmul_pairEnergyWithBot_eq`).

-/

public section

open Filter Set
open scoped BigOperators Real RealInnerProductSpace Topology

namespace Papers.arxiv_2306_10488

/-! ### Section 1: Pairwise Energy and Power Kernels -/

section Energies

/-- Sum of `Polygon.evalIoiWithBot f` over unordered distinct vertex pairs `p < q` of
`poly : Polygon P n`, taking values in `WithBot ℝ`. -/
noncomputable def pairEnergyWithBot {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    (f : ℝ → ℝ) (poly : Polygon P n) : WithBot ℝ :=
  ∑ p : Fin n, ∑ q ∈ Finset.Ioi p, Polygon.evalIoiWithBot f (dist (poly p) (poly q))

/-- Definitional unfolding of `pairEnergyWithBot`. -/
theorem pairEnergyWithBot_def {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    (f : ℝ → ℝ) (poly : Polygon P n) :
    pairEnergyWithBot f poly =
      ∑ p : Fin n, ∑ q ∈ Finset.Ioi p, Polygon.evalIoiWithBot f (dist (poly p) (poly q)) := by rfl

/-- Real-valued pairwise energy sum `∑ p < q, f (dist (poly p) (poly q))`. -/
noncomputable def pairEnergy {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    (f : ℝ → ℝ) (poly : Polygon P n) : ℝ :=
  ∑ p : Fin n, ∑ q ∈ Finset.Ioi p, f (dist (poly p) (poly q))

/-- Definitional unfolding of `pairEnergy`. -/
theorem pairEnergy_def {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    (f : ℝ → ℝ) (poly : Polygon P n) :
    pairEnergy f poly = ∑ p : Fin n, ∑ q ∈ Finset.Ioi p, f (dist (poly p) (poly q)) := by rfl

/-- When all off-diagonal pairs `(p < q)` have strictly positive distance,
`pairEnergyWithBot f poly = (pairEnergy f poly : WithBot ℝ)`. -/
theorem pairEnergyWithBot_eq_coe_of_pos {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    (f : ℝ → ℝ) {poly : Polygon P n} (hpos : ∀ p q : Fin n, p < q → 0 < dist (poly p) (poly q)) :
    pairEnergyWithBot f poly = (pairEnergy f poly : WithBot ℝ) := by
  rw [pairEnergyWithBot_def, pairEnergy_def]
  have hrow : ∀ p : Fin n,
      (∑ q ∈ Finset.Ioi p, Polygon.evalIoiWithBot f (dist (poly p) (poly q))) =
        ((∑ q ∈ Finset.Ioi p, f (dist (poly p) (poly q)) : ℝ) : WithBot ℝ) := fun p ↦ by
    rw [WithBot.coe_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    exact Polygon.evalIoiWithBot_of_pos f (hpos p q (Finset.mem_Ioi.mp hq))
  simp_rw [hrow, WithBot.coe_sum]

/-- Mapping a polygon by an isometry preserves `pairEnergyWithBot`. -/
@[simp] theorem pairEnergyWithBot_map_isometry {P P' : Type*} [PseudoMetricSpace P]
    [PseudoMetricSpace P'] {f : P → P'} (hf : Isometry f) {n : ℕ} (g : ℝ → ℝ)
    (poly : Polygon P n) :
    pairEnergyWithBot g (poly.map f) = pairEnergyWithBot g poly := by
  simp [pairEnergyWithBot_def, hf.dist_eq]

/-- Mapping a polygon by an isometry preserves `pairEnergy`. -/
@[simp] theorem pairEnergy_map_isometry {P P' : Type*} [PseudoMetricSpace P] [PseudoMetricSpace P']
    {f : P → P'} (hf : Isometry f) {n : ℕ} (g : ℝ → ℝ) (poly : Polygon P n) :
    pairEnergy g (poly.map f) = pairEnergy g poly := by
  simp [pairEnergy_def, hf.dist_eq]

private lemma two_mul_sum_Ioi_eq_sum_erase {n : ℕ} (g : Fin n → Fin n → ℝ)
    (hgsym : ∀ p q : Fin n, g p q = g q p) :
    2 * ∑ p : Fin n, ∑ q ∈ Finset.Ioi p, g p q =
      ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, g p q := by
  have hsplit : ∀ p : Fin n,
      (∑ q ∈ Finset.univ.erase p, g p q) =
        (∑ q ∈ Finset.Ioi p, g p q) + (∑ q ∈ Finset.Iio p, g p q) := fun p ↦ by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      (Finset.mem_Ioi.mp hx1).not_gt (Finset.mem_Iio.mp hx2))]
    refine Finset.sum_congr (by
      ext x
      simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
        Finset.mem_univ, and_true, Fin.lt_def]
      omega) fun _ _ ↦ rfl
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : (∑ p : Fin n, ∑ q ∈ Finset.Iio p, g p q) =
      ∑ q : Fin n, ∑ p ∈ Finset.Ioi q, g q p := by
    have h1 : (∑ p : Fin n, ∑ q ∈ Finset.Iio p, g p q) =
        ∑ p : Fin n, ∑ q : Fin n, if q < p then g p q else 0 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext q; simp) fun _ _ ↦ rfl
    have h2 : (∑ q : Fin n, ∑ p ∈ Finset.Ioi q, g q p) =
        ∑ q : Fin n, ∑ p : Fin n, if q < p then g q p else 0 := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext p; simp) fun _ _ ↦ rfl
    rw [h1, h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs
    · exact hgsym p q
    · rfl
  rw [hswap, ← two_mul]

/-- Reindexing vertices by any permutation `σ : Fin n ≃ Fin n` preserves `pairEnergy`. -/
theorem pairEnergy_comp_equiv {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    (f : ℝ → ℝ) (poly : Polygon P n) (σ : Fin n ≃ Fin n) :
    pairEnergy f ⟨poly ∘ σ⟩ = pairEnergy f poly := by
  have h2 : ∀ q : Polygon P n, 2 * pairEnergy f q =
      ∑ p : Fin n, ∑ r ∈ Finset.univ.erase p, f (dist (q p) (q r)) := fun q ↦ by
    rw [pairEnergy_def]
    exact two_mul_sum_Ioi_eq_sum_erase (fun p r ↦ f (dist (q p) (q r)))
      fun p r ↦ by rw [dist_comm]
  have heq : 2 * pairEnergy f ⟨poly ∘ σ⟩ = 2 * pairEnergy f poly := by
    rw [h2 ⟨poly ∘ σ⟩, h2 poly]
    rw [← Equiv.sum_comp σ fun p ↦ ∑ r ∈ Finset.univ.erase p, f (dist (poly p) (poly r))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    refine Finset.sum_bij (fun r _ ↦ σ r)
      (fun r hr ↦ Finset.mem_erase.mpr ⟨fun h ↦ Finset.ne_of_mem_erase hr (σ.injective h),
        Finset.mem_univ _⟩)
      (fun r₁ _ r₂ _ h ↦ σ.injective h)
      (fun r hr ↦ ⟨σ.symm r, Finset.mem_erase.mpr
        ⟨fun h ↦ Finset.ne_of_mem_erase hr (by simpa using congrArg σ h), Finset.mem_univ _⟩,
        σ.apply_symm_apply r⟩)
      (fun _ _ ↦ rfl)
  linarith

/-- Reindexing vertices by any permutation `σ : Fin n ≃ Fin n` preserves `pairEnergyWithBot`. -/
theorem pairEnergyWithBot_comp_equiv {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    (f : ℝ → ℝ) (poly : Polygon P n) (σ : Fin n ≃ Fin n) :
    pairEnergyWithBot f ⟨poly ∘ σ⟩ = pairEnergyWithBot f poly := by
  by_cases hbdd : BddBelow (f '' Set.Ioi 0)
  · let f0 : ℝ → ℝ := fun x ↦ if 0 < x then f x else sInf (f '' Set.Ioi 0)
    have hcoe : ∀ q : Polygon P n, pairEnergyWithBot f q = (pairEnergy f0 q : WithBot ℝ) :=
      fun q ↦ by
        rw [pairEnergyWithBot_def, pairEnergy_def]
        have hrow : ∀ p : Fin n,
            (∑ r ∈ Finset.Ioi p, Polygon.evalIoiWithBot f (dist (q p) (q r))) =
              ((∑ r ∈ Finset.Ioi p, f0 (dist (q p) (q r)) : ℝ) : WithBot ℝ) := fun p ↦ by
          rw [WithBot.coe_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rcases eq_or_lt_of_le (dist_nonneg (x := q p) (y := q r)) with h0 | hpos
          · simp [f0, ← h0, Polygon.evalIoiWithBot_of_nonpos_of_bddBelow f le_rfl hbdd]
          · simp [f0, hpos]
        simp_rw [hrow, WithBot.coe_sum]
    rw [hcoe, hcoe, pairEnergy_comp_equiv]
  · by_cases hpos : ∀ p q : Fin n, p < q → 0 < dist (poly p) (poly q)
    · have hpos' : ∀ p q : Fin n, p < q → 0 < dist ((⟨poly ∘ σ⟩ : Polygon P n) p)
          ((⟨poly ∘ σ⟩ : Polygon P n) q) := fun p q hpq ↦ by
        have hne : σ p ≠ σ q := fun h ↦ hpq.ne (σ.injective h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hpos (σ p) (σ q) hlt
        · change 0 < dist (poly (σ p)) (poly (σ q))
          rw [dist_comm]
          exact hpos (σ q) (σ p) hgt
      rw [pairEnergyWithBot_eq_coe_of_pos f hpos', pairEnergyWithBot_eq_coe_of_pos f hpos,
        pairEnergy_comp_equiv]
    · push Not at hpos
      obtain ⟨p, q, hpq, hd⟩ := hpos
      have hd0 : dist (poly p) (poly q) = 0 := le_antisymm hd dist_nonneg
      have hbot_r : pairEnergyWithBot f poly = ⊥ := by
        rw [pairEnergyWithBot_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
          ← Finset.add_sum_erase _ _ (Finset.mem_Ioi.mpr hpq), hd0,
          Polygon.evalIoiWithBot_of_nonpos_of_not_bddBelow f le_rfl hbdd,
          WithBot.bot_add, WithBot.bot_add]
      have hne' : σ.symm p ≠ σ.symm q := fun h ↦ hpq.ne (σ.symm.injective h)
      have hbot_l : pairEnergyWithBot f ⟨poly ∘ σ⟩ = ⊥ := by
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · rw [pairEnergyWithBot_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (σ.symm p)),
            ← Finset.add_sum_erase _ _ (Finset.mem_Ioi.mpr hlt)]
          have hdeq : dist ((⟨poly ∘ σ⟩ : Polygon P n) (σ.symm p))
              ((⟨poly ∘ σ⟩ : Polygon P n) (σ.symm q)) = 0 := by simp [hd0]
          rw [hdeq, Polygon.evalIoiWithBot_of_nonpos_of_not_bddBelow f le_rfl hbdd,
            WithBot.bot_add, WithBot.bot_add]
        · rw [pairEnergyWithBot_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (σ.symm q)),
            ← Finset.add_sum_erase _ _ (Finset.mem_Ioi.mpr hgt)]
          have hdeq : dist ((⟨poly ∘ σ⟩ : Polygon P n) (σ.symm q))
              ((⟨poly ∘ σ⟩ : Polygon P n) (σ.symm p)) = 0 := by simp [dist_comm, hd0]
          rw [hdeq, Polygon.evalIoiWithBot_of_nonpos_of_not_bddBelow f le_rfl hbdd,
            WithBot.bot_add, WithBot.bot_add]
      rw [hbot_l, hbot_r]

/-- Cyclic rotation preserves `pairEnergyWithBot`. -/
@[simp] theorem pairEnergyWithBot_rotate {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    (f : ℝ → ℝ) (poly : Polygon P n) :
    pairEnergyWithBot f poly.rotate = pairEnergyWithBot f poly := by
  have hrot : poly.rotate = ⟨poly ∘ finRotate n⟩ :=
    Polygon.ext fun i ↦ Polygon.rotate_apply poly i
  rw [hrot]
  exact pairEnergyWithBot_comp_equiv f poly (finRotate n)

/-- Orientation reversal preserves `pairEnergyWithBot`. -/
@[simp] theorem pairEnergyWithBot_reverse {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    (f : ℝ → ℝ) (poly : Polygon P n) :
    pairEnergyWithBot f poly.reverse = pairEnergyWithBot f poly := by
  have hrev : poly.reverse = ⟨poly ∘ Equiv.neg (Fin n)⟩ :=
    Polygon.ext fun i ↦ Polygon.reverse_apply poly i
  rw [hrev]
  exact pairEnergyWithBot_comp_equiv f poly (Equiv.neg (Fin n))

/-- Power-type potential kernel: `x ^ α` for `0 < α`, `Real.log x` for `α = 0`, and `-(x ^ α)`
for `α < 0`. -/
noncomputable def powerKernel (α x : ℝ) : ℝ :=
  if 0 < α then x ^ α else if α = 0 then Real.log x else -(x ^ α)

/-- Definitional unfolding of `powerKernel`. -/
theorem powerKernel_def (α x : ℝ) :
    powerKernel α x = if 0 < α then x ^ α else if α = 0 then Real.log x else -(x ^ α) := by rfl

/-- Evaluation of `powerKernel` for positive exponents. -/
@[simp] theorem powerKernel_pos (α : ℝ) (hα : 0 < α) (x : ℝ) :
    powerKernel α x = x ^ α := by simp [powerKernel_def, hα]

/-- Evaluation of `powerKernel` at `α = 0`. -/
@[simp] theorem powerKernel_zero (x : ℝ) : powerKernel 0 x = Real.log x := by
  simp [powerKernel_def]

/-- Evaluation of `powerKernel` for negative exponents. -/
@[simp] theorem powerKernel_neg (α : ℝ) (hα : α < 0) (x : ℝ) :
    powerKernel α x = -(x ^ α) := by
  simp [powerKernel_def, hα.not_gt, hα.ne]

/-- For every `α : ℝ`, `powerKernel α` is continuous on `(0, ∞)`. -/
theorem continuousOn_powerKernel (α : ℝ) : ContinuousOn (powerKernel α) (Set.Ioi 0) := by
  rcases lt_trichotomy α 0 with hα | rfl | hα
  · refine (ContinuousOn.congr (f := fun x : ℝ ↦ -(x ^ α)) ?_
      fun x _ ↦ powerKernel_neg α hα x)
    exact (continuousOn_id.rpow_const fun x hx ↦ Or.inl (Set.mem_Ioi.mp hx).ne').neg
  · refine ContinuousOn.congr (f := Real.log) ?_ fun x _ ↦ powerKernel_zero x
    exact Real.continuousOn_log.mono fun x hx ↦ (Set.mem_Ioi.mp hx).ne'
  · refine ContinuousOn.congr (f := fun x : ℝ ↦ x ^ α) ?_ fun x _ ↦ powerKernel_pos α hα x
    exact continuousOn_id.rpow_const fun x hx ↦ Or.inl (Set.mem_Ioi.mp hx).ne'

/-- For every `α : ℝ`, `powerKernel α` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_powerKernel (α : ℝ) : StrictMonoOn (powerKernel α) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := Set.mem_Ioi.mp hx
  have hy0 : 0 < y := Set.mem_Ioi.mp hy
  rcases lt_trichotomy α 0 with hα | rfl | hα
  · rw [powerKernel_neg α hα, powerKernel_neg α hα, neg_lt_neg_iff]
    exact Real.rpow_lt_rpow_of_neg hx0 hxy hα
  · rw [powerKernel_zero, powerKernel_zero]
    exact Real.log_lt_log hx0 hxy
  · rw [powerKernel_pos α hα, powerKernel_pos α hα]
    exact Real.rpow_lt_rpow hx0.le hxy hα

/-- For every `α : ℝ`, `powerKernel α` is monotone on `(0, ∞)`. -/
theorem monotoneOn_powerKernel (α : ℝ) : MonotoneOn (powerKernel α) (Set.Ioi 0) :=
  (strictMonoOn_powerKernel α).monotoneOn

/-- For `0 < α`, `powerKernel α '' Set.Ioi 0` is bounded below with infimum `0`. -/
theorem sInf_powerKernel_Ioi_of_pos {α : ℝ} (hα : 0 < α) :
    BddBelow (powerKernel α '' Set.Ioi 0) ∧ sInf (powerKernel α '' Set.Ioi 0) = 0 := by
  have hbdd : BddBelow (powerKernel α '' Set.Ioi 0) :=
    ⟨0, by rintro _ ⟨x, hx, rfl⟩; rw [powerKernel_pos α hα]; exact (Real.rpow_pos_of_pos hx α).le⟩
  refine ⟨hbdd, le_antisymm ?_ ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hx_pos : 0 < ε ^ α⁻¹ := Real.rpow_pos_of_pos hε α⁻¹
    have hmem : powerKernel α (ε ^ α⁻¹) ∈ powerKernel α '' Set.Ioi 0 := ⟨ε ^ α⁻¹, hx_pos, rfl⟩
    have hval : powerKernel α (ε ^ α⁻¹) = ε := by
      rw [powerKernel_pos α hα, ← Real.rpow_mul hε.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
    exact (csInf_le hbdd hmem).trans_eq hval
  · refine le_csInf ⟨powerKernel α 1, 1, zero_lt_one, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [powerKernel_pos α hα]
    exact (Real.rpow_pos_of_pos hx α).le

/-- For `α ≤ 0`, `powerKernel α '' Set.Ioi 0` is unbounded below. -/
theorem not_bddBelow_powerKernel_Ioi_of_nonpos {α : ℝ} (hα : α ≤ 0) :
    ¬ BddBelow (powerKernel α '' Set.Ioi 0) := by
  rintro ⟨M, hM⟩
  rcases eq_or_lt_of_le hα with rfl | hneg
  · have hmem : powerKernel 0 (Real.exp (M - 1)) ∈ powerKernel 0 '' Set.Ioi 0 :=
      ⟨Real.exp (M - 1), Real.exp_pos _, rfl⟩
    have hle := hM hmem
    rw [powerKernel_zero, Real.log_exp] at hle
    linarith
  · set c : ℝ := max 1 (1 - M)
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hx_pos : 0 < c ^ α⁻¹ := Real.rpow_pos_of_pos hc_pos α⁻¹
    have hmem : powerKernel α (c ^ α⁻¹) ∈ powerKernel α '' Set.Ioi 0 := ⟨c ^ α⁻¹, hx_pos, rfl⟩
    have hle := hM hmem
    rw [powerKernel_neg α hneg, ← Real.rpow_mul hc_pos.le, inv_mul_cancel₀ hneg.ne,
      Real.rpow_one] at hle
    have : 1 - M ≤ c := le_max_right _ _
    linarith

/-- Guarded `WithBot ℝ` power energy `E^α_n`. -/
noncomputable def powerEnergyWithBot {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    (α : ℝ) (poly : Polygon P n) : WithBot ℝ :=
  pairEnergyWithBot (powerKernel α) poly

/-- Definitional unfolding of `powerEnergyWithBot`. -/
theorem powerEnergyWithBot_def {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    (α : ℝ) (poly : Polygon P n) :
    powerEnergyWithBot α poly = pairEnergyWithBot (powerKernel α) poly := by rfl

/-- Real-valued power energy `E^α_n`. -/
noncomputable def powerEnergy {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    (α : ℝ) (poly : Polygon P n) : ℝ :=
  pairEnergy (powerKernel α) poly

/-- Definitional unfolding of `powerEnergy`. -/
theorem powerEnergy_def {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    (α : ℝ) (poly : Polygon P n) :
    powerEnergy α poly = pairEnergy (powerKernel α) poly := by rfl

/-- Mapping a polygon by an isometry preserves `powerEnergyWithBot`. -/
@[simp] theorem powerEnergyWithBot_map_isometry {P P' : Type*} [PseudoMetricSpace P]
    [PseudoMetricSpace P'] {f : P → P'} (hf : Isometry f) {n : ℕ} (α : ℝ)
    (poly : Polygon P n) :
    powerEnergyWithBot α (poly.map f) = powerEnergyWithBot α poly :=
  pairEnergyWithBot_map_isometry hf (powerKernel α) poly

/-- Mapping a polygon by an isometry preserves `powerEnergy`. -/
@[simp] theorem powerEnergy_map_isometry {P P' : Type*} [PseudoMetricSpace P] [PseudoMetricSpace P']
    {f : P → P'} (hf : Isometry f) {n : ℕ} (α : ℝ) (poly : Polygon P n) :
    powerEnergy α (poly.map f) = powerEnergy α poly :=
  pairEnergy_map_isometry hf (powerKernel α) poly

/-- For `0 < α`, `powerEnergyWithBot α poly` agrees unconditionally with `(powerEnergy α poly)`. -/
theorem powerEnergyWithBot_eq_coe_of_pos_alpha {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    {α : ℝ} (hα : 0 < α) (poly : Polygon P n) :
    powerEnergyWithBot α poly = (powerEnergy α poly : WithBot ℝ) := by
  obtain ⟨hbdd, hinf⟩ := sInf_powerKernel_Ioi_of_pos hα
  rw [powerEnergyWithBot_def, pairEnergyWithBot_def, powerEnergy_def, pairEnergy_def]
  have hrow : ∀ p : Fin n,
      (∑ q ∈ Finset.Ioi p, Polygon.evalIoiWithBot (powerKernel α) (dist (poly p) (poly q))) =
        ((∑ q ∈ Finset.Ioi p, powerKernel α (dist (poly p) (poly q)) : ℝ) : WithBot ℝ) :=
    fun p ↦ by
      rw [WithBot.coe_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rcases eq_or_lt_of_le (dist_nonneg (x := poly p) (y := poly q)) with h0 | hpos
      · rw [← h0, Polygon.evalIoiWithBot_of_nonpos_of_bddBelow _ le_rfl hbdd, hinf,
          powerKernel_pos α hα, Real.zero_rpow hα.ne']
      · exact Polygon.evalIoiWithBot_of_pos _ hpos
  simp_rw [hrow, WithBot.coe_sum]

/-- Guarded `k`-step chord energy `∑ i, Polygon.evalIoiWithBot f (dist (poly i) (poly^[k] i))`. -/
noncomputable def stepEnergyWithBot {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    (f : ℝ → ℝ) (k : ℕ) (poly : Polygon P n) : WithBot ℝ :=
  ∑ i : Fin n, Polygon.evalIoiWithBot f (dist (poly i) (poly ((finRotate n)^[k] i)))

/-- Definitional unfolding of `stepEnergyWithBot`. -/
theorem stepEnergyWithBot_def {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    (f : ℝ → ℝ) (k : ℕ) (poly : Polygon P n) :
    stepEnergyWithBot f k poly =
      ∑ i : Fin n, Polygon.evalIoiWithBot f (dist (poly i) (poly ((finRotate n)^[k] i))) := by rfl

/-- Real-valued `k`-step chord energy `∑ i, f (dist (poly i) (poly^[k] i))`. -/
noncomputable def stepEnergy {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    (f : ℝ → ℝ) (k : ℕ) (poly : Polygon P n) : ℝ :=
  ∑ i : Fin n, f (dist (poly i) (poly ((finRotate n)^[k] i)))

/-- Definitional unfolding of `stepEnergy`. -/
theorem stepEnergy_def {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    (f : ℝ → ℝ) (k : ℕ) (poly : Polygon P n) :
    stepEnergy f k poly = ∑ i : Fin n, f (dist (poly i) (poly ((finRotate n)^[k] i))) := by rfl

/-- Step-energy weight `μ_{n,k}` (`1/2` when `2 * k = n`, else `1`). -/
noncomputable def stepWeight (n k : ℕ) : ℝ := if 2 * k = n then (1 / 2 : ℝ) else 1

/-- Definitional unfolding of `stepWeight`. -/
theorem stepWeight_def (n k : ℕ) :
    stepWeight n k = if 2 * k = n then (1 / 2 : ℝ) else 1 := by rfl

private lemma finRotate_iterate_val_eq' {n : ℕ} (k : ℕ) (i : Fin n) :
    ((finRotate n)^[k] i : ℕ) = (i.val + k) % n := by
  have h1 : (finRotate n)^[k] i = (finRotate n ^ k) i := by rw [Equiv.Perm.coe_pow]
  rw [h1, Fin.coe_finRotate_pow]

/-- Exact real-valued step-chord decomposition:
`pairEnergy f poly = ∑ k ∈ Finset.Icc 1 (n / 2), stepWeight n k * stepEnergy f k poly`. -/
theorem pairEnergy_eq_sum_stepEnergy {P : Type*} [PseudoMetricSpace P] {n : ℕ} (hn : 2 ≤ n)
    (f : ℝ → ℝ) (poly : Polygon P n) :
    pairEnergy f poly =
      ∑ k ∈ Finset.Icc 1 (n / 2), stepWeight n k * stepEnergy f k poly := by
  let g : Fin n × Fin n → ℝ := fun pq ↦ f (dist (poly pq.1) (poly pq.2))
  have hg_sym : ∀ p q : Fin n, g (p, q) = g (q, p) := fun p q ↦ by simp [g, dist_comm]
  have h2_pair : 2 * pairEnergy f poly =
      ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, g (p, q) := by
    rw [pairEnergy_def]
    exact two_mul_sum_Ioi_eq_sum_erase (fun p q ↦ g (p, q)) hg_sym
  have hstep_rev : ∀ k : ℕ, 1 ≤ k → k < n →
      stepEnergy f k poly =
        ∑ p : Fin n, g (p, (finRotate n)^[n - k] p) := fun k hk1 hkn ↦ by
    rw [stepEnergy_def]
    let σ : Fin n ≃ Fin n := (finRotate n ^ k : Equiv.Perm (Fin n))
    rw [← Equiv.sum_comp σ fun q ↦ g (q, (finRotate n)^[n - k] q)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hσp : σ p = (finRotate n)^[k] p := by simp [σ, Equiv.Perm.coe_pow]
    have hback : (finRotate n)^[n - k] (σ p) = p := by
      rw [hσp]
      ext
      rw [finRotate_iterate_val_eq', finRotate_iterate_val_eq']
      have hmod : ((p.val + k) % n + (n - k)) % n = p.val % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, Nat.add_sub_cancel' hkn.le,
          Nat.add_mod_right]
      exact hmod.trans (Nat.mod_eq_of_lt p.isLt)
    rw [hback, hσp, hg_sym]
  have h2_step : 2 * (∑ k ∈ Finset.Icc 1 (n / 2), stepWeight n k * stepEnergy f k poly) =
      ∑ k ∈ Finset.Icc 1 (n - 1), stepEnergy f k poly := by
    rw [Finset.mul_sum]
    have hpair_sum : (∑ k ∈ Finset.Icc 1 (n / 2), 2 * (stepWeight n k * stepEnergy f k poly)) =
        ∑ k ∈ Finset.Icc 1 (n / 2),
          (if 2 * k = n then stepEnergy f k poly
            else stepEnergy f k poly + stepEnergy f (n - k) poly) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 := (Finset.mem_Icc.mp hk).1
      have hk2 := (Finset.mem_Icc.mp hk).2
      rw [stepWeight_def]
      split_ifs with heven
      · ring
      · have hrev : stepEnergy f (n - k) poly = stepEnergy f k poly := by
          rw [hstep_rev k hk1 (by omega)]
          rfl
        rw [hrev]
        ring
    rw [hpair_sum]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hm1 : 1 ≤ m := by omega
      have hhalf : (2 * m) / 2 = m := Nat.mul_div_right m two_pos
      rw [hhalf]
      have hsplit_icc : Finset.Icc 1 (2 * m - 1) =
          Finset.Icc 1 (m - 1) ∪ insert m (Finset.Icc (m + 1) (2 * m - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega
      have hsplit_left : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hm_nmem : m ∉ Finset.Icc 1 (m - 1) := by simp only [Finset.mem_Icc]; omega
      have hm_nmem2 : m ∉ Finset.Icc (m + 1) (2 * m - 1) := by simp only [Finset.mem_Icc]; omega
      rw [hsplit_left, Finset.sum_insert hm_nmem]
      rw [show (if 2 * m = 2 * m then stepEnergy f m poly
          else stepEnergy f m poly + stepEnergy f (2 * m - m) poly) = stepEnergy f m poly from
        by simp]
      have hdisj_left : ∀ k ∈ Finset.Icc 1 (m - 1),
          (if 2 * k = 2 * m then stepEnergy f k poly
            else stepEnergy f k poly + stepEnergy f (2 * m - k) poly) =
            stepEnergy f k poly + stepEnergy f (2 * m - k) poly := fun k hk ↦ by
        have hk_lt : k < m := by have := (Finset.mem_Icc.mp hk).2; omega
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
      rw [Finset.sum_congr rfl hdisj_left, Finset.sum_add_distrib]
      have hmirror : ∑ k ∈ Finset.Icc 1 (m - 1), stepEnergy f (2 * m - k) poly =
          ∑ k ∈ Finset.Icc (m + 1) (2 * m - 1), stepEnergy f k poly :=
        Finset.sum_bij (fun k _ ↦ 2 * m - k)
          (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
          (fun a ha b hb h ↦ by simp only [Finset.mem_Icc] at ha hb; omega)
          (fun k hk ↦ ⟨2 * m - k, by simp only [Finset.mem_Icc] at hk ⊢; omega, by
            simp only [Finset.mem_Icc] at hk; omega⟩)
          (fun _ _ ↦ rfl)
      rw [hmirror, hsplit_icc,
        Finset.sum_union (by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_Icc, Finset.mem_insert] at hx1 hx2
          omega),
        Finset.sum_insert hm_nmem2]
      ring
    · have hhalf : (2 * m + 1) / 2 = m := by omega
      rw [hhalf]
      have hsplit_icc : Finset.Icc 1 (2 * m + 1 - 1) =
          Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hno_even : ∀ k ∈ Finset.Icc 1 m, ¬ (2 * k = 2 * m + 1) := fun k _ h ↦ by omega
      have hdisj : ∀ k ∈ Finset.Icc 1 m,
          (if 2 * k = 2 * m + 1 then stepEnergy f k poly
            else stepEnergy f k poly + stepEnergy f (2 * m + 1 - k) poly) =
            stepEnergy f k poly + stepEnergy f (2 * m + 1 - k) poly := fun k hk ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (hno_even k hk)
      rw [Finset.sum_congr rfl hdisj, Finset.sum_add_distrib]
      have hmirror : ∑ k ∈ Finset.Icc 1 m, stepEnergy f (2 * m + 1 - k) poly =
          ∑ k ∈ Finset.Icc (m + 1) (2 * m), stepEnergy f k poly :=
        Finset.sum_bij (fun k _ ↦ 2 * m + 1 - k)
          (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
          (fun a ha b hb h ↦ by simp only [Finset.mem_Icc] at ha hb; omega)
          (fun k hk ↦ ⟨2 * m + 1 - k, by simp only [Finset.mem_Icc] at hk ⊢; omega, by
            simp only [Finset.mem_Icc] at hk; omega⟩)
          (fun _ _ ↦ rfl)
      rw [hmirror, hsplit_icc,
        Finset.sum_union (by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_Icc] at hx1 hx2
          omega)]
  have hall_steps : (∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, g (p, q)) =
      ∑ k ∈ Finset.Icc 1 (n - 1), stepEnergy f k poly := by
    simp_rw [stepEnergy_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    refine Finset.sum_bij (fun (q : Fin n) _ ↦ (q.val + n - p.val) % n)
      (fun q hq ↦ ?_) (fun q₁ _ q₂ _ heq ↦ ?_) (fun k hk ↦ ?_) (fun q _ ↦ ?_)
    · have hne : q ≠ p := Finset.ne_of_mem_erase hq
      have hlt : (q.val + n - p.val) % n < n := Nat.mod_lt _ (by omega)
      have hnz : (q.val + n - p.val) % n ≠ 0 := by
        intro h0
        apply hne
        ext
        rcases le_or_gt p.val q.val with hpq | hpq
        · have hsub : q.val + n - p.val = (q.val - p.val) + n := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0
          omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h0
          omega
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · have hk_lt : ∀ a : Fin n, (a.val + n - p.val) % n =
          if p.val ≤ a.val then a.val - p.val else a.val + n - p.val := fun a ↦ by
        split_ifs with hpa
        · rw [show a.val + n - p.val = (a.val - p.val) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        · rw [Nat.mod_eq_of_lt (by omega)]
      rw [hk_lt q₁, hk_lt q₂] at heq
      ext
      split_ifs at heq <;> omega
    · refine ⟨(finRotate n)^[k] p, ?_, ?_⟩
      · simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff,
          finRotate_iterate_val_eq']
        simp only [Finset.mem_Icc] at hk
        intro h0
        rcases lt_or_ge (p.val + k) n with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at h0; omega
        · have hsub : (p.val + k) % n = p.val + k - n := by
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at h0; omega
      · simp only [Finset.mem_Icc] at hk
        rw [finRotate_iterate_val_eq']
        have h1 : ((p.val + k) % n + n - p.val) % n = k % n := by
          rcases lt_or_ge (p.val + k) n with hlt | hge
          · rw [Nat.mod_eq_of_lt hlt, show p.val + k + n - p.val = k + n by omega,
              Nat.add_mod_right]
          · rw [show (p.val + k) % n = p.val + k - n by
                rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)],
              show p.val + k - n + n - p.val = k by omega]
        exact h1.trans (Nat.mod_eq_of_lt (by omega))
    · simp only [g]
      have hidx : (finRotate n)^[(q.val + n - p.val) % n] p = q := by
        ext
        rw [finRotate_iterate_val_eq']
        rcases le_or_gt p.val q.val with hpq | hpq
        · have hmod : (q.val + n - p.val) % n = q.val - p.val := by
            rw [show q.val + n - p.val = (q.val - p.val) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [hmod, show p.val + (q.val - p.val) = q.val by omega, Nat.mod_eq_of_lt q.isLt]
        · have hmod : (q.val + n - p.val) % n = q.val + n - p.val :=
            Nat.mod_eq_of_lt (by omega)
          rw [hmod, show p.val + (q.val + n - p.val) = q.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt q.isLt]
      rw [hidx]
  linarith

/-- Guarded `ℕ`-scaled step decomposition in `WithBot ℝ` for possibly coincident vertices. -/
theorem two_nsmul_pairEnergyWithBot_eq {P : Type*} [PseudoMetricSpace P] {n : ℕ} (hn : 2 ≤ n)
    (f : ℝ → ℝ) (poly : Polygon P n) :
    (2 : ℕ) • pairEnergyWithBot f poly =
      ∑ k ∈ Finset.Icc 1 (n / 2),
        (if 2 * k = n then (1 : ℕ) else 2) • stepEnergyWithBot f k poly := by
  by_cases hpos : ∀ p q : Fin n, p < q → 0 < dist (poly p) (poly q)
  · have hstep_pos : ∀ k ∈ Finset.Icc 1 (n / 2), ∀ i : Fin n,
        0 < dist (poly i) (poly ((finRotate n)^[k] i)) := fun k hk i ↦ by
      have hk_mem := Finset.mem_Icc.mp hk
      have hne : i ≠ (finRotate n)^[k] i := by
        intro heq
        have hv : i.val = (i.val + k) % n := by
          simpa [finRotate_iterate_val_eq'] using congrArg Fin.val heq
        rcases lt_or_ge (i.val + k) n with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have : (i.val + k) % n = i.val + k - n := by
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
          rw [this] at hv; omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hpos i ((finRotate n)^[k] i) hlt
      · rw [dist_comm]; exact hpos ((finRotate n)^[k] i) i hgt
    have hpe : pairEnergyWithBot f poly = (pairEnergy f poly : WithBot ℝ) :=
      pairEnergyWithBot_eq_coe_of_pos f hpos
    have hse : ∀ k ∈ Finset.Icc 1 (n / 2),
        stepEnergyWithBot f k poly = (stepEnergy f k poly : WithBot ℝ) := fun k hk ↦ by
      rw [stepEnergyWithBot_def, stepEnergy_def, WithBot.coe_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact Polygon.evalIoiWithBot_of_pos f (hstep_pos k hk i)
    rw [hpe, ← WithBot.coe_nsmul]
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [hse k hk, ← WithBot.coe_nsmul], ← WithBot.coe_sum,
      WithBot.coe_inj, nsmul_eq_mul, pairEnergy_eq_sum_stepEnergy hn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [nsmul_eq_mul, stepWeight_def]
    split_ifs <;> ring
  · push Not at hpos
    obtain ⟨p, q, hpq, hdist0⟩ := hpos
    have hd0 : dist (poly p) (poly q) = 0 := le_antisymm hdist0 dist_nonneg
    by_cases hbdd : BddBelow (f '' Set.Ioi 0)
    · let f0 : ℝ → ℝ := fun x ↦ if 0 < x then f x else sInf (f '' Set.Ioi 0)
      have heval : ∀ x : ℝ, 0 ≤ x →
          Polygon.evalIoiWithBot f x = (f0 x : WithBot ℝ) := fun x hx ↦ by
        rcases eq_or_lt_of_le hx with rfl | hx_pos
        · simp [f0, Polygon.evalIoiWithBot_of_nonpos_of_bddBelow f le_rfl hbdd]
        · simp [f0, hx_pos]
      have hpe : pairEnergyWithBot f poly = (pairEnergy f0 poly : WithBot ℝ) := by
        rw [pairEnergyWithBot_def, pairEnergy_def]
        have hrow : ∀ a : Fin n,
            (∑ b ∈ Finset.Ioi a, Polygon.evalIoiWithBot f (dist (poly a) (poly b))) =
              ((∑ b ∈ Finset.Ioi a, f0 (dist (poly a) (poly b)) : ℝ) : WithBot ℝ) := fun a ↦ by
          rw [WithBot.coe_sum]
          exact Finset.sum_congr rfl fun b _ ↦ heval _ dist_nonneg
        simp_rw [hrow, WithBot.coe_sum]
      have hse : ∀ k : ℕ,
          stepEnergyWithBot f k poly = (stepEnergy f0 k poly : WithBot ℝ) := fun k ↦ by
        rw [stepEnergyWithBot_def, stepEnergy_def, WithBot.coe_sum]
        exact Finset.sum_congr rfl fun i _ ↦ heval _ dist_nonneg
      rw [hpe, ← WithBot.coe_nsmul]
      simp_rw [hse, ← WithBot.coe_nsmul]
      rw [← WithBot.coe_sum, WithBot.coe_inj, nsmul_eq_mul, pairEnergy_eq_sum_stepEnergy hn,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [nsmul_eq_mul, stepWeight_def]
      split_ifs <;> ring
    · have hbot_pq : Polygon.evalIoiWithBot f (dist (poly p) (poly q)) = ⊥ := by
        rw [hd0]
        exact Polygon.evalIoiWithBot_of_nonpos_of_not_bddBelow f le_rfl hbdd
      have hpe_bot : pairEnergyWithBot f poly = ⊥ := by
        rw [pairEnergyWithBot_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
          ← Finset.add_sum_erase _ _ (Finset.mem_Ioi.mpr hpq), hbot_pq, WithBot.bot_add,
          WithBot.bot_add]
      have hdiff_pos : 1 ≤ q.val - p.val := by
        have := Fin.lt_def.mp hpq; omega
      rcases le_or_gt (q.val - p.val) (n / 2) with hle | hgt
      · set k := q.val - p.val
        have hk_mem : k ∈ Finset.Icc 1 (n / 2) := Finset.mem_Icc.mpr ⟨hdiff_pos, hle⟩
        have hrot_p : (finRotate n)^[k] p = q := by
          ext; rw [finRotate_iterate_val_eq']
          have : p.val + k = q.val := by have := Fin.lt_def.mp hpq; omega
          rw [this, Nat.mod_eq_of_lt q.isLt]
        have hstep_bot : stepEnergyWithBot f k poly = ⊥ := by
          rw [stepEnergyWithBot_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ p), hrot_p,
            hbot_pq, WithBot.bot_add]
        have hterm_bot :
            (if 2 * k = n then (1 : ℕ) else 2) • stepEnergyWithBot f k poly = ⊥ := by
          rw [hstep_bot]
          cases c : (if 2 * k = n then (1 : ℕ) else 2) with
          | zero => exfalso; split_ifs at c
          | succ m => rw [succ_nsmul, WithBot.add_bot]
        rw [hpe_bot, succ_nsmul, WithBot.add_bot, ← Finset.add_sum_erase _ _ hk_mem, hterm_bot,
          WithBot.bot_add]
      · set k := n - (q.val - p.val)
        have hk_mem : k ∈ Finset.Icc 1 (n / 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hrot_q : (finRotate n)^[k] q = p := by
          ext; rw [finRotate_iterate_val_eq']
          have hsum_eq : q.val + k = p.val + n := by have := Fin.lt_def.mp hpq; omega
          rw [hsum_eq, Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
        have hbot_qp : Polygon.evalIoiWithBot f (dist (poly q) (poly p)) = ⊥ := by
          rwa [dist_comm]
        have hstep_bot : stepEnergyWithBot f k poly = ⊥ := by
          rw [stepEnergyWithBot_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ q), hrot_q,
            hbot_qp, WithBot.bot_add]
        have hterm_bot :
            (if 2 * k = n then (1 : ℕ) else 2) • stepEnergyWithBot f k poly = ⊥ := by
          rw [hstep_bot]
          cases c : (if 2 * k = n then (1 : ℕ) else 2) with
          | zero => exfalso; split_ifs at c
          | succ m => rw [succ_nsmul, WithBot.add_bot]
        rw [hpe_bot, succ_nsmul, WithBot.add_bot, ← Finset.add_sum_erase _ _ hk_mem, hterm_bot,
          WithBot.bot_add]

end Energies

/-! ### Section 2: Moment of Inertia, Large-Exponent Limit, and Open Conjecture -/

section MomentAndAsymptotics

/-- Quadratic energy equals `n` times the moment of inertia about the vertex mass center
(centroid) in any real inner product space, for `1 ≤ n`. -/
theorem powerEnergy_two_eq_mul_sum_dist_centroid_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (hn : 1 ≤ n) (poly : Polygon E n) :
    powerEnergy 2 poly =
      (n : ℝ) * ∑ i : Fin n,
        dist (poly i) ((Finset.univ : Finset (Fin n)).centroid ℝ poly) ^ 2 := by
  have h2_pair : 2 * powerEnergy 2 poly =
      ∑ i : Fin n, ∑ j : Fin n, ‖poly i - poly j‖ ^ 2 := by
    rw [powerEnergy_def, pairEnergy_def]
    have hpow : ∀ x : ℝ, powerKernel 2 x = x ^ 2 := fun x ↦ by
      rw [powerKernel_pos 2 two_pos, Real.rpow_two]
    simp_rw [hpow, dist_eq_norm]
    rw [two_mul_sum_Ioi_eq_sum_erase (fun p q ↦ ‖poly p - poly q‖ ^ 2)
      fun p q ↦ by rw [norm_sub_rev]]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), sub_self, norm_zero, zero_pow two_ne_zero,
      zero_add]
  set c : E := (Finset.univ : Finset (Fin n)).centroid ℝ poly
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc : c = (n : ℝ)⁻¹ • ∑ i : Fin n, poly i := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    rw [show c = (Finset.univ : Finset (Fin n)).centroid ℝ poly from rfl, Finset.centroid_def,
      Finset.affineCombination_eq_linear_combination _ _ _
        (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ hne)]
    simp [Finset.centroidWeights_apply, Finset.smul_sum]
  have hsum_shift : ∑ i : Fin n, (poly i - c) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      hc, smul_smul, mul_inv_cancel₀ hn_ne, one_smul, sub_self]
  have hexp : ∑ i : Fin n, ∑ j : Fin n, ‖poly i - poly j‖ ^ 2 =
      2 * (n : ℝ) * ∑ i : Fin n, dist (poly i) c ^ 2 := by
    have hrew : ∀ i j : Fin n, ‖poly i - poly j‖ ^ 2 =
        ‖poly i - c‖ ^ 2 - 2 * ⟪poly i - c, poly j - c⟫ + ‖poly j - c‖ ^ 2 := fun i j ↦ by
      rw [show poly i - poly j = (poly i - c) - (poly j - c) by abel, norm_sub_sq_real]
    have hcross : ∑ i : Fin n, ∑ j : Fin n, ⟪poly i - c, poly j - c⟫ = 0 := by
      simp_rw [← inner_sum, hsum_shift, inner_zero_right, Finset.sum_const_zero]
    simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcross,
      mul_zero, sub_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, dist_eq_norm]
    rw [← Finset.mul_sum]
    ring
  linarith

/-- When the vertex sum vanishes (mass center at the origin), `powerEnergy 2 poly` equals
`n * ∑ i, ‖poly i‖ ^ 2`. -/
theorem powerEnergy_two_eq_mul_sum_norm_sq_of_sum_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (hn : 1 ≤ n) {poly : Polygon E n}
    (hsum : ∑ i : Fin n, poly i = 0) :
    powerEnergy 2 poly = (n : ℝ) * ∑ i : Fin n, ‖poly i‖ ^ 2 := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hc : (Finset.univ : Finset (Fin n)).centroid ℝ poly = 0 := by
    rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
      (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ hne)]
    simp [Finset.centroidWeights_apply, ← Finset.smul_sum, hsum]
  rw [powerEnergy_two_eq_mul_sum_dist_centroid_sq hn poly, hc]
  simp [dist_zero_right]

/-- As `α → +∞`, `(powerEnergy α poly) ^ (1 / α)` converges to the diameter
`max_{p < q} dist (poly p) (poly q)` for any `n`-gon (`2 ≤ n`) with positive diameter. -/
theorem tendsto_powerEnergy_rpow_inv_atTop {P : Type*} [PseudoMetricSpace P] {n : ℕ} (hn : 2 ≤ n)
    (poly : Polygon P n) :
    let pairs := Finset.univ.filter fun pq : Fin n × Fin n ↦ pq.1 < pq.2
    let D := pairs.sup'
      (⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [pairs]⟩)
      fun pq ↦ dist (poly pq.1) (poly pq.2)
    0 < D → Tendsto (fun α : ℝ ↦ (powerEnergy α poly) ^ (1 / α)) atTop (𝓝 D) := by
  intro pairs D hD
  have hne : pairs.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [pairs]⟩
  have hsum_eq : ∀ α : ℝ, 0 < α →
      powerEnergy α poly = ∑ pq ∈ pairs, dist (poly pq.1) (poly pq.2) ^ α := fun α hα ↦ by
    rw [powerEnergy_def, pairEnergy_def]
    simp_rw [powerKernel_pos α hα]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ ↦ (x.1, x.2))
      (fun x hx ↦ by
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
      (fun x₁ _ x₂ _ h ↦ by
        cases x₁; cases x₂
        simp only [Prod.mk.injEq] at h
        rw [h.1, h.2])
      (fun pq hpq ↦ ⟨⟨pq.1, pq.2⟩, by
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and]
        exact (Finset.mem_filter.mp hpq).2, rfl⟩)
      (fun _ _ ↦ rfl)
  obtain ⟨pq₀, hpq₀_mem, hpq₀_eq⟩ := Finset.exists_mem_eq_sup' hne
    fun pq : Fin n × Fin n ↦ dist (poly pq.1) (poly pq.2)
  have hD_eq : D = dist (poly pq₀.1) (poly pq₀.2) := hpq₀_eq
  have hcard_pos : (0 : ℝ) < pairs.card := Nat.cast_pos.mpr hne.card_pos
  have hlow : ∀ᶠ α : ℝ in atTop, D ≤ (powerEnergy α poly) ^ (1 / α) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    rw [hsum_eq α hα]
    have hge : D ^ α ≤ ∑ pq ∈ pairs, dist (poly pq.1) (poly pq.2) ^ α := by
      rw [hD_eq]
      exact Finset.single_le_sum (f := fun pq : Fin n × Fin n ↦ dist (poly pq.1) (poly pq.2) ^ α)
        (fun pq _ ↦ Real.rpow_nonneg (dist_nonneg (x := poly pq.1) (y := poly pq.2)) α) hpq₀_mem
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hD.le α) hge (one_div_nonneg.mpr hα.le)
    rwa [← Real.rpow_mul hD.le, mul_one_div_cancel hα.ne', Real.rpow_one] at h1
  have hup : ∀ᶠ α : ℝ in atTop,
      (powerEnergy α poly) ^ (1 / α) ≤ (pairs.card : ℝ) ^ (1 / α) * D := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    rw [hsum_eq α hα]
    have hle : ∑ pq ∈ pairs, dist (poly pq.1) (poly pq.2) ^ α ≤ (pairs.card : ℝ) * D ^ α := by
      calc
        ∑ pq ∈ pairs, dist (poly pq.1) (poly pq.2) ^ α
          ≤ ∑ _pq ∈ pairs, D ^ α :=
            Finset.sum_le_sum fun pq hpq ↦
              Real.rpow_le_rpow dist_nonneg
                (Finset.le_sup' (f := fun x : Fin n × Fin n ↦ dist (poly x.1) (poly x.2)) hpq)
                hα.le
        _ = (pairs.card : ℝ) * D ^ α := by rw [Finset.sum_const, nsmul_eq_mul]
    have h1 := Real.rpow_le_rpow
      (Finset.sum_nonneg fun pq _ ↦
        Real.rpow_nonneg (dist_nonneg (x := poly pq.1) (y := poly pq.2)) α)
      hle (one_div_nonneg.mpr hα.le)
    rw [Real.mul_rpow hcard_pos.le (Real.rpow_nonneg hD.le α), ← Real.rpow_mul hD.le,
      mul_one_div_cancel hα.ne', Real.rpow_one] at h1
    exact h1
  have hlim_up : Tendsto (fun α : ℝ ↦ (pairs.card : ℝ) ^ (1 / α) * D) atTop (𝓝 D) := by
    have h0 : Tendsto (fun α : ℝ ↦ (1 : ℝ) / α) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hrpow :
        Tendsto (fun α : ℝ ↦ (pairs.card : ℝ) ^ (1 / α)) atTop (𝓝 ((pairs.card : ℝ) ^ (0 : ℝ))) :=
      (ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl hcard_pos.ne')).tendsto.comp h0
    simpa [Real.rpow_zero] using hrpow.mul_const D
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_up hlow hup

/-- Open conjecture for even `n = 2 * m` (`1 ≤ m`): there exists `α₀ > 0` such that for all
`α > α₀`, a unit-edge convex `2m`-gon in `ℝ³` maximizes `powerEnergy α` iff it is congruent to the
double straight arc. -/
def DoubleStraightArcConjecture (m : ℕ) : Prop :=
  1 ≤ m →
  ∃ α₀ > (0 : ℝ), ∀ α > α₀,
    ∀ poly : Polygon (EuclideanSpace ℝ (Fin 3)) (2 * m),
      IsConvexSpacePolygon poly → IsUnitEdges poly →
        ((∀ q : Polygon (EuclideanSpace ℝ (Fin 3)) (2 * m),
            IsConvexSpacePolygon q → IsUnitEdges q → powerEnergy α q ≤ powerEnergy α poly) ↔
          IsCongruentToDoubleArc poly)

end MomentAndAsymptotics

end Papers.arxiv_2306_10488
