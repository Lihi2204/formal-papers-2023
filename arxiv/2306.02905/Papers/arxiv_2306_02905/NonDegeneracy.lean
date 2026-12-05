module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bode, Eder L. Sanchez Quiceno,
   "Inner and Partial non-degeneracy of mixed functions", arXiv:2306.02905,
   https://arxiv.org/abs/2306.02905, DOI: https://doi.org/10.2996/kmj48301. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.02905/README.md.
-/

public import Papers.arxiv_2306_02905.NewtonBoundary

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Newton, Inner, and Partial Non-Degeneracy of Mixed Polynomials

This module formalizes coordinate-axis restrictions of face functions, the complete slope-interval
partition of two-dimensional mixed Newton boundaries via effective extreme weights `firstWeight` and
`lastWeight`, Oka's (strong) Newton non-degeneracy, Araújo–Bode–Sánchez (strong) inner Newton
non-degeneracy, (strong) partial Newton non-degeneracy, unified weight-slope characterizations, and
the forward implications from convenient (strong) Newton non-degeneracy to (strong) inner Newton
non-degeneracy, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2306.02905».coeff_restrictUZero`,
  `Papers.«arxiv-2306.02905».coeff_restrictVZero`,
  `Papers.«arxiv-2306.02905».faceFunction_restrictUZero_eq`,
  `Papers.«arxiv-2306.02905».faceFunction_restrictVZero_eq`,
  `Papers.«arxiv-2306.02905».restrictUZero_faceFunction_eq_of_ne_zero`,
  `Papers.«arxiv-2306.02905».restrictVZero_faceFunction_eq_of_ne_zero`: monomial coefficients,
  radial supports, and weight-independence of face functions along coordinate-axis restrictions.
- `Papers.«arxiv-2306.02905».firstWeight`, `Papers.«arxiv-2306.02905».lastWeight`,
  `Papers.«arxiv-2306.02905».faceFunction_eq_extremeVertexLeft_of_slope_gt`,
  `Papers.«arxiv-2306.02905».faceFunction_eq_extremeVertexRight_of_slope_lt`,
  `Papers.«arxiv-2306.02905».faceFunction_of_slope_between`,
  `Papers.«arxiv-2306.02905».exists_weightVec_of_isNonExtremeVertex`,
  `Papers.«arxiv-2306.02905».pderiv_faceFunction_ne_zero_of_slope_between`: effective steepest and
  shallowest weights, slope-interval classification of all face functions, and non-vanishing of
  Wirtinger partial derivatives on inner faces.
- `Papers.«arxiv-2306.02905».IsFaceND`, `Papers.«arxiv-2306.02905».IsFaceSND`,
  `Papers.«arxiv-2306.02905».IsND`, `Papers.«arxiv-2306.02905».IsSND`,
  `Papers.«arxiv-2306.02905».IsIND`, `Papers.«arxiv-2306.02905».IsSIND`,
  `Papers.«arxiv-2306.02905».isIND_iff_effectiveWeights`,
  `Papers.«arxiv-2306.02905».isSIND_iff_effectiveWeights`,
  `Papers.«arxiv-2306.02905».IsPND`, `Papers.«arxiv-2306.02905».IsSPND`: Oka, inner, and partial
  Newton non-degeneracy predicates (weak and strong) and unified slope-range equivalences.
- `Papers.«arxiv-2306.02905».IsConvenient.isIND_of_isND`,
  `Papers.«arxiv-2306.02905».IsConvenient.isSIND_of_isSND`: every convenient (strongly) Newton
  non-degenerate mixed polynomial is (strongly) inner Newton non-degenerate.

## Source correspondence

Corresponds to `NecessaryCond_withoutsemi.tex`
(`arXiv:2306.02905v1`), Section 1 (lines 252, 304), Section 2 (lines 643–681), and Section 3
(lines 715–759, 799–805).
-/

public section

open scoped Topology ComplexConjugate

namespace Papers.arxiv_2306_02905

/-! ### Coordinate-axis restrictions and weight-independence -/

private theorem sum_support_monomial (f : MixedPolynomial) :
    ∑ m ∈ f.support, MvPolynomial.monomial m (f.coeff m) = f := by
  ext m; rw [MvPolynomial.coeff_sum]; simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq' f.support m f.coeff]
  by_cases hm : m ∈ f.support
  · simp [hm]
  · rw [MvPolynomial.mem_support_iff, not_not] at hm; simp [hm]

private theorem restrictUZero_eq_sum (f : MixedPolynomial) :
    restrictUZero f =
      ∑ m ∈ f.support with m 0 = 0 ∧ m 1 = 0, MvPolynomial.monomial m (f.coeff m) := by
  apply evalMixed_injective; funext z
  rw [evalMixed_restrictUZero, evalMixed_sum, Finset.sum_filter]
  conv_lhs => rw [← sum_support_monomial f]
  rw [evalMixed_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [evalMixed_monomial, evalMixed_monomial]
  simp only [mkC2_zero, mkC2_one, map_zero]
  by_cases h0 : m 0 = 0 <;> by_cases h1 : m 1 = 0
  · simp [h0, h1]
  · simp [h0, h1, zero_pow h1]
  · simp [h0, h1, zero_pow h0]
  · simp [h0, h1, zero_pow h0]

private theorem restrictVZero_eq_sum (f : MixedPolynomial) :
    restrictVZero f =
      ∑ m ∈ f.support with m 2 = 0 ∧ m 3 = 0, MvPolynomial.monomial m (f.coeff m) := by
  apply evalMixed_injective; funext z
  rw [evalMixed_restrictVZero, evalMixed_sum, Finset.sum_filter]
  conv_lhs => rw [← sum_support_monomial f]
  rw [evalMixed_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [evalMixed_monomial, evalMixed_monomial]
  simp only [mkC2_zero, mkC2_one, map_zero]
  by_cases h2 : m 2 = 0 <;> by_cases h3 : m 3 = 0
  · simp [h2, h3]
  · simp [h2, h3, zero_pow h3]
  · simp [h2, h3, zero_pow h2]
  · simp [h2, h3, zero_pow h2]

@[simp, grind =] theorem coeff_restrictUZero (f : MixedPolynomial) (m : Fin 4 →₀ ℕ) :
    (restrictUZero f).coeff m = if m 0 = 0 ∧ m 1 = 0 then f.coeff m else 0 := by
  rw [restrictUZero_eq_sum, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq' (f.support.filter fun d ↦ d 0 = 0 ∧ d 1 = 0) m f.coeff]
  simp only [Finset.mem_filter]
  by_cases hm : m ∈ f.support
  · simp [hm]
  · rw [MvPolynomial.mem_support_iff, not_not] at hm; simp [hm]

@[simp, grind =] theorem coeff_restrictVZero (f : MixedPolynomial) (m : Fin 4 →₀ ℕ) :
    (restrictVZero f).coeff m = if m 2 = 0 ∧ m 3 = 0 then f.coeff m else 0 := by
  rw [restrictVZero_eq_sum, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq' (f.support.filter fun d ↦ d 2 = 0 ∧ d 3 = 0) m f.coeff]
  simp only [Finset.mem_filter]
  by_cases hm : m ∈ f.support
  · simp [hm]
  · rw [MvPolynomial.mem_support_iff, not_not] at hm; simp [hm]

@[simp, grind =] theorem radialSupport_restrictUZero (f : MixedPolynomial) :
    radialSupport (restrictUZero f) = (radialSupport f).filter fun w ↦ w.1 = 0 := by
  ext w; simp only [mem_radialSupport_iff, Finset.mem_filter, MvPolynomial.mem_support_iff,
    coeff_restrictUZero]; constructor
  · rintro ⟨m, hm, rfl⟩
    split_ifs at hm with h0
    · exact ⟨⟨m, hm, rfl⟩, by simp [h0.1, h0.2]⟩
    · exact absurd rfl hm
  · rintro ⟨⟨m, hm, rfl⟩, hw1⟩
    have h0 : m 0 = 0 ∧ m 1 = 0 := by simp only [radialExp_fst] at hw1; omega
    exact ⟨m, by simp [h0, hm], rfl⟩

@[simp, grind =] theorem radialSupport_restrictVZero (f : MixedPolynomial) :
    radialSupport (restrictVZero f) = (radialSupport f).filter fun w ↦ w.2 = 0 := by
  ext w; simp only [mem_radialSupport_iff, Finset.mem_filter, MvPolynomial.mem_support_iff,
    coeff_restrictVZero]; constructor
  · rintro ⟨m, hm, rfl⟩
    split_ifs at hm with h0
    · exact ⟨⟨m, hm, rfl⟩, by simp [h0.1, h0.2]⟩
    · exact absurd rfl hm
  · rintro ⟨⟨m, hm, rfl⟩, hw2⟩
    have h0 : m 2 = 0 ∧ m 3 = 0 := by simp only [radialExp_snd] at hw2; omega
    exact ⟨m, by simp [h0, hm], rfl⟩

/-- For any coordinate-axis restricted polynomial $f(0, v)$, the $P$-face function is independent
of the positive weight vector $P$. -/
theorem faceFunction_restrictUZero_eq (P Q : WeightVec) (f : MixedPolynomial) :
    faceFunction P (restrictUZero f) = faceFunction Q (restrictUZero f) := by
  apply faceFunction_eq_of_faceSupport_eq
  ext w; simp only [mem_faceSupport_iff_forall_le, radialSupport_restrictUZero, Finset.mem_filter]
  refine ⟨fun ⟨⟨hw, hw1⟩, hle⟩ ↦ ⟨⟨hw, hw1⟩, fun z ⟨hz, hz1⟩ ↦ ?_⟩,
    fun ⟨⟨hw, hw1⟩, hle⟩ ↦ ⟨⟨hw, hw1⟩, fun z ⟨hz, hz1⟩ ↦ ?_⟩⟩
  · have h := hle z ⟨hz, hz1⟩
    simp only [radialWeight_def, hw1, hz1, mul_zero, zero_add] at h ⊢
    have hp2 := P.hp2; have hq2 := Q.hp2; nlinarith
  · have h := hle z ⟨hz, hz1⟩
    simp only [radialWeight_def, hw1, hz1, mul_zero, zero_add] at h ⊢
    have hp2 := P.hp2; have hq2 := Q.hp2; nlinarith

/-- For any coordinate-axis restricted polynomial $f(u, 0)$, the $P$-face function is independent
of the positive weight vector $P$. -/
theorem faceFunction_restrictVZero_eq (P Q : WeightVec) (f : MixedPolynomial) :
    faceFunction P (restrictVZero f) = faceFunction Q (restrictVZero f) := by
  apply faceFunction_eq_of_faceSupport_eq
  ext w; simp only [mem_faceSupport_iff_forall_le, radialSupport_restrictVZero, Finset.mem_filter]
  refine ⟨fun ⟨⟨hw, hw2⟩, hle⟩ ↦ ⟨⟨hw, hw2⟩, fun z ⟨hz, hz2⟩ ↦ ?_⟩,
    fun ⟨⟨hw, hw2⟩, hle⟩ ↦ ⟨⟨hw, hw2⟩, fun z ⟨hz, hz2⟩ ↦ ?_⟩⟩
  · have h := hle z ⟨hz, hz2⟩
    simp only [radialWeight_def, hw2, hz2, mul_zero, add_zero] at h ⊢
    have hp1 := P.hp1; have hq1 := Q.hp1; nlinarith
  · have h := hle z ⟨hz, hz2⟩
    simp only [radialWeight_def, hw2, hz2, mul_zero, add_zero] at h ⊢
    have hp1 := P.hp1; have hq1 := Q.hp1; nlinarith

/-- Whenever $f_P(0, v) \neq 0$, restricting $f_P$ to $u = 0$ coincides with $(f(0, v))_P$. -/
theorem restrictUZero_faceFunction_eq_of_ne_zero {P : WeightVec} {f : MixedPolynomial}
    (hne : restrictUZero (faceFunction P f) ≠ 0) :
    restrictUZero (faceFunction P f) = faceFunction P (restrictUZero f) := by
  obtain ⟨w₀, hw₀⟩ := radialSupport_nonempty_iff.mpr hne
  rw [radialSupport_restrictUZero, Finset.mem_filter, radialSupport_faceFunction] at hw₀
  obtain ⟨hw₀_fs, hw₀_1⟩ := hw₀
  have hfs : faceSupport P (restrictUZero f) = {w₀} := by
    ext w; simp only [mem_faceSupport_iff_forall_le, Finset.mem_singleton,
      radialSupport_restrictUZero, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hw, hw1⟩, hle⟩
      have h1 := hle w₀ ⟨(mem_faceSupport_iff.mp hw₀_fs).1, hw₀_1⟩
      have h2 := (mem_faceSupport_iff_forall_le.mp hw₀_fs).2 w hw
      simp only [radialWeight_def, hw1, hw₀_1, mul_zero, zero_add] at h1 h2
      have hp2 := P.hp2; exact Prod.ext (hw1.trans hw₀_1.symm) (by nlinarith)
    · rintro rfl
      exact ⟨⟨(mem_faceSupport_iff.mp hw₀_fs).1, hw₀_1⟩,
        fun z ⟨hz, _⟩ ↦ (mem_faceSupport_iff_forall_le.mp hw₀_fs).2 z hz⟩
  rw [faceFunction_eq_vertexPoly_of_faceSupport_eq_singleton hfs]
  ext m; rw [coeff_restrictUZero, coeff_faceFunction, coeff_vertexPoly, coeff_restrictUZero]
  by_cases hm : m ∈ f.support
  · split_ifs with h0 hd heq heq heq <;> try rfl
    · exfalso; apply heq
      have hw_fs : radialExp m ∈ faceSupport P f :=
        mem_faceSupport_iff.mpr ⟨mem_radialSupport_iff.mpr ⟨m, hm, rfl⟩,
          (monomialRadialDeg_def P m).symm.trans hd⟩
      have hm1 : (radialExp m).1 = 0 := by simp [h0.1, h0.2]
      have heq_w : radialWeight P (radialExp m) = radialWeight P w₀ :=
        (mem_faceSupport_iff.mp hw_fs).2.trans (mem_faceSupport_iff.mp hw₀_fs).2.symm
      simp only [radialWeight_def, hm1, hw₀_1, mul_zero, zero_add] at heq_w
      have hp2 := P.hp2; exact Prod.ext (hm1.trans hw₀_1.symm) (by nlinarith)
    · exfalso; apply hd; rw [monomialRadialDeg_def, heq, (mem_faceSupport_iff.mp hw₀_fs).2]
  · have hc0 : f.coeff m = 0 := by rwa [MvPolynomial.mem_support_iff, not_not] at hm
    split_ifs <;> simp [hc0]

/-- Whenever $f_P(u, 0) \neq 0$, restricting $f_P$ to $v = 0$ coincides with $(f(u, 0))_P$. -/
theorem restrictVZero_faceFunction_eq_of_ne_zero {P : WeightVec} {f : MixedPolynomial}
    (hne : restrictVZero (faceFunction P f) ≠ 0) :
    restrictVZero (faceFunction P f) = faceFunction P (restrictVZero f) := by
  obtain ⟨w₀, hw₀⟩ := radialSupport_nonempty_iff.mpr hne
  rw [radialSupport_restrictVZero, Finset.mem_filter, radialSupport_faceFunction] at hw₀
  obtain ⟨hw₀_fs, hw₀_2⟩ := hw₀
  have hfs : faceSupport P (restrictVZero f) = {w₀} := by
    ext w; simp only [mem_faceSupport_iff_forall_le, Finset.mem_singleton,
      radialSupport_restrictVZero, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hw, hw2⟩, hle⟩
      have h1 := hle w₀ ⟨(mem_faceSupport_iff.mp hw₀_fs).1, hw₀_2⟩
      have h2 := (mem_faceSupport_iff_forall_le.mp hw₀_fs).2 w hw
      simp only [radialWeight_def, hw2, hw₀_2, mul_zero, add_zero] at h1 h2
      have hp1 := P.hp1; exact Prod.ext (by nlinarith) (hw2.trans hw₀_2.symm)
    · rintro rfl
      exact ⟨⟨(mem_faceSupport_iff.mp hw₀_fs).1, hw₀_2⟩,
        fun z ⟨hz, _⟩ ↦ (mem_faceSupport_iff_forall_le.mp hw₀_fs).2 z hz⟩
  rw [faceFunction_eq_vertexPoly_of_faceSupport_eq_singleton hfs]
  ext m; rw [coeff_restrictVZero, coeff_faceFunction, coeff_vertexPoly, coeff_restrictVZero]
  by_cases hm : m ∈ f.support
  · split_ifs with h0 hd heq heq heq <;> try rfl
    · exfalso; apply heq
      have hw_fs : radialExp m ∈ faceSupport P f :=
        mem_faceSupport_iff.mpr ⟨mem_radialSupport_iff.mpr ⟨m, hm, rfl⟩,
          (monomialRadialDeg_def P m).symm.trans hd⟩
      have hm2 : (radialExp m).2 = 0 := by simp [h0.1, h0.2]
      have heq_w : radialWeight P (radialExp m) = radialWeight P w₀ :=
        (mem_faceSupport_iff.mp hw_fs).2.trans (mem_faceSupport_iff.mp hw₀_fs).2.symm
      simp only [radialWeight_def, hm2, hw₀_2, mul_zero, add_zero] at heq_w
      have hp1 := P.hp1; exact Prod.ext (by nlinarith) (hm2.trans hw₀_2.symm)
    · exfalso; apply hd; rw [monomialRadialDeg_def, heq, (mem_faceSupport_iff.mp hw₀_fs).2]
  · have hc0 : f.coeff m = 0 := by rwa [MvPolynomial.mem_support_iff, not_not] at hm
    split_ifs <;> simp [hc0]

/-! ### Effective extreme weights and Newton polygon face partition -/

/-- Steepest compact $1$-face weight $P_1$ of $\Gamma_f$ when `oneFaceWeights f` is nonempty,
defaulting to $(1, 1)$ when $\Gamma_f$ has no compact $1$-faces ($N = 0$). -/
noncomputable def firstWeight (f : MixedPolynomial) : WeightVec :=
  (oneFaceWeights f).headD (mkWeightVec 1 1)

/-- Shallowest compact $1$-face weight $P_N$ of $\Gamma_f$ when `oneFaceWeights f` is nonempty,
defaulting to $(1, 1)$ when $\Gamma_f$ has no compact $1$-faces ($N = 0$). -/
noncomputable def lastWeight (f : MixedPolynomial) : WeightVec :=
  (oneFaceWeights f).getLastD (mkWeightVec 1 1)

theorem firstWeight_of_nil {f : MixedPolynomial} (h : oneFaceWeights f = []) :
    firstWeight f = mkWeightVec 1 1 := by unfold firstWeight; rw [h]; rfl

theorem lastWeight_of_nil {f : MixedPolynomial} (h : oneFaceWeights f = []) :
    lastWeight f = mkWeightVec 1 1 := by simp [lastWeight, h]

private theorem headD_eq_head {α : Type*} (l : List α) (d : α) (hl : l ≠ []) :
    l.headD d = l.head hl := by
  cases l with | nil => exact absurd rfl hl | cons _ _ => rfl

private theorem getLastD_eq_getLast {α : Type*} (l : List α) (d : α) (hl : l ≠ []) :
    l.getLastD d = l.getLast hl := by
  induction l generalizing d with
  | nil => exact absurd rfl hl
  | cons a t ih => cases t with | nil => rfl | cons b u => simp [List.getLastD, List.getLast]

private theorem eq_or_rel_getLast_of_pairwise {α : Type*} {R : α → α → Prop} {l : List α}
    (hl : l ≠ []) (hp : List.Pairwise R l) {x : α} (hx : x ∈ l) :
    x = l.getLast hl ∨ R x (l.getLast hl) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil => simp only [List.mem_singleton] at hx; exact Or.inl hx
    | cons b u =>
      have hne : b :: u ≠ [] := List.cons_ne_nil b u
      obtain ⟨ha, hpt⟩ := List.pairwise_cons.mp hp
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact Or.inr (ha _ (List.getLast_mem hne))
      · exact ih hne hpt hxt

theorem firstWeight_eq_head {f : MixedPolynomial} (h : oneFaceWeights f ≠ []) :
    firstWeight f = (oneFaceWeights f).head h := by
  unfold firstWeight; exact headD_eq_head (oneFaceWeights f) (mkWeightVec 1 1) h

theorem lastWeight_eq_getLast {f : MixedPolynomial} (h : oneFaceWeights f ≠ []) :
    lastWeight f = (oneFaceWeights f).getLast h := by
  unfold lastWeight; exact getLastD_eq_getLast (oneFaceWeights f) (mkWeightVec 1 1) h

theorem firstWeight_mem_of_ne_nil {f : MixedPolynomial} (h : oneFaceWeights f ≠ []) :
    firstWeight f ∈ oneFaceWeights f := by
  rw [firstWeight_eq_head h]; exact List.head_mem h

theorem lastWeight_mem_of_ne_nil {f : MixedPolynomial} (h : oneFaceWeights f ≠ []) :
    lastWeight f ∈ oneFaceWeights f := by
  rw [lastWeight_eq_getLast h]; exact List.getLast_mem h

@[simp, grind =] theorem firstWeight_newtonPrincipalPart (f : MixedPolynomial) :
    firstWeight (newtonPrincipalPart f) = firstWeight f := by
  unfold firstWeight; rw [oneFaceWeights_newtonPrincipalPart]

@[simp, grind =] theorem lastWeight_newtonPrincipalPart (f : MixedPolynomial) :
    lastWeight (newtonPrincipalPart f) = lastWeight f := by simp [lastWeight]

theorem slope_le_firstWeight_of_mem {f : MixedPolynomial} {P : WeightVec}
    (hP : P ∈ oneFaceWeights f) : P.slope ≤ (firstWeight f).slope := by
  have hp := pairwise_slopeGt_oneFaceWeights f
  cases hlist : oneFaceWeights f with
  | nil => rw [hlist] at hP; simp at hP
  | cons Q t =>
    rw [hlist] at hP hp
    obtain ⟨hQ, _⟩ := List.pairwise_cons.mp hp
    have hfw : firstWeight f = Q := by unfold firstWeight; rw [hlist]; rfl
    rw [hfw]
    rcases List.mem_cons.mp hP with rfl | hPt
    · exact le_rfl
    · exact ((WeightVec.slopeGt_def Q P).mp (hQ P hPt)).le

theorem lastWeight_slope_le_of_mem {f : MixedPolynomial} {P : WeightVec}
    (hP : P ∈ oneFaceWeights f) : (lastWeight f).slope ≤ P.slope := by
  have hne : oneFaceWeights f ≠ [] := List.ne_nil_of_mem hP
  rw [lastWeight_eq_getLast hne]
  rcases eq_or_rel_getLast_of_pairwise hne (pairwise_slopeGt_oneFaceWeights f) hP with heq | hgt
  · rw [heq]
  · exact ((WeightVec.slopeGt_def P _).mp hgt).le

theorem lastWeight_slope_le_firstWeight_slope (f : MixedPolynomial) :
    (lastWeight f).slope ≤ (firstWeight f).slope := by
  by_cases h : oneFaceWeights f = []
  · rw [firstWeight_of_nil h, lastWeight_of_nil h]
  · exact slope_le_firstWeight_of_mem (lastWeight_mem_of_ne_nil h)

private theorem mem_oneFaceWeights_iff' {f : MixedPolynomial} {P : WeightVec} :
    P ∈ oneFaceWeights f ↔ P.IsPrimitive ∧ 2 ≤ (faceSupport P f).card :=
  mem_oneFaceWeights_iff.trans (isOneFaceWeight_def f P)

theorem mem_oneFaceWeights_or_singleton_faceSupport {f : MixedPolynomial} (hf : f ≠ 0)
    (P : WeightVec) :
    P.toPrim ∈ oneFaceWeights f ∨ ∃ w, faceSupport P f = {w} := by
  by_cases hcard : 2 ≤ (faceSupport P f).card
  · refine Or.inl (mem_oneFaceWeights_iff'.mpr ⟨P.isPrimitive_toPrim, ?_⟩)
    rwa [faceSupport_toPrim]
  · obtain ⟨w, hw⟩ := faceSupport_nonempty_iff (P := P).mpr hf
    refine Or.inr (Finset.card_eq_one.mp ?_)
    have hpos : 0 < (faceSupport P f).card := Finset.card_pos.mpr ⟨w, hw⟩
    omega

private theorem exists_oneFaceWeight_slope_gt_of_min_fst {f : MixedPolynomial} {P₀ : WeightVec}
    {z₀ w : ℕ × ℕ} (hz₀ : z₀ ∈ faceSupport P₀ f) (hmin : ∀ u ∈ faceSupport P₀ f, z₀.1 ≤ u.1)
    (hw : w ∈ radialSupport f) (hlt : w.1 < z₀.1) :
    ∃ Q ∈ oneFaceWeights f, P₀.slope < Q.slope ∧ z₀ ∈ faceSupport Q f := by
  let Cand := (radialSupport f).filter fun u ↦ u.1 < z₀.1
  have hCand : Cand.Nonempty := ⟨w, Finset.mem_filter.mpr ⟨hw, hlt⟩⟩
  have hCand_prop : ∀ u ∈ Cand, u.1 < z₀.1 ∧ z₀.2 < u.2 ∧
      P₀.p1 * (z₀.1 - u.1) < P₀.p2 * (u.2 - z₀.2) := by
    intro u hu
    obtain ⟨hu_rad, hu1⟩ := Finset.mem_filter.mp hu
    have hu_not : u ∉ faceSupport P₀ f := fun hufs ↦ not_le_of_gt hu1 (hmin u hufs)
    have hle := (mem_faceSupport_iff_forall_le.mp hz₀).2 u hu_rad
    have hne_w : radialWeight P₀ z₀ ≠ radialWeight P₀ u := fun heq ↦
      hu_not (mem_faceSupport_iff.mpr ⟨hu_rad, heq.symm.trans (mem_faceSupport_iff.mp hz₀).2⟩)
    have hstrict : radialWeight P₀ z₀ < radialWeight P₀ u := lt_of_le_of_ne hle hne_w
    simp only [radialWeight_def] at hstrict
    have hp1 := P₀.hp1; have hp2 := P₀.hp2
    have hu2 : z₀.2 < u.2 := by nlinarith
    refine ⟨hu1, hu2, ?_⟩
    zify [hu1.le, hu2.le] at hstrict ⊢; linarith
  let cSlope : ℕ × ℕ → ℚ := fun u ↦ ((u.2 - z₀.2 : ℕ) : ℚ) / ((z₀.1 - u.1 : ℕ) : ℚ)
  obtain ⟨uStar, huStar, hmin_slope⟩ := Finset.exists_mem_eq_inf' hCand cSlope
  obtain ⟨hu1, hu2, hP₀_lt⟩ := hCand_prop uStar huStar
  let R := mkWeightVec (uStar.2 - z₀.2) (z₀.1 - uStar.1) (by omega) (by omega)
  have hR_gt : P₀.slope < R.slope := by
    rw [WeightVec.slope_lt_iff]; simp only [R, mkWeightVec_p1, mkWeightVec_p2]; linarith
  have hR_eq : radialWeight R uStar = radialWeight R z₀ := by
    simp only [radialWeight_def, R, mkWeightVec_p1, mkWeightVec_p2]
    zify [hu1.le, hu2.le]; ring
  have hz₀_R : z₀ ∈ faceSupport R f := by
    rw [mem_faceSupport_iff_forall_le]
    refine ⟨(mem_faceSupport_iff.mp hz₀).1, fun v hv ↦ ?_⟩
    by_cases hv1 : v.1 < z₀.1
    · have hv_mem : v ∈ Cand := Finset.mem_filter.mpr ⟨hv, hv1⟩
      obtain ⟨_, hv2, _⟩ := hCand_prop v hv_mem
      have hle_q : cSlope uStar ≤ cSlope v := hmin_slope ▸ Finset.inf'_le cSlope hv_mem
      have hd1 : (0 : ℚ) < ((z₀.1 - uStar.1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < _)
      have hd2 : (0 : ℚ) < ((z₀.1 - v.1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < _)
      rw [div_le_div_iff₀ hd1 hd2] at hle_q
      have hle_n : (uStar.2 - z₀.2) * (z₀.1 - v.1) ≤ (v.2 - z₀.2) * (z₀.1 - uStar.1) := by
        exact_mod_cast hle_q
      simp only [radialWeight_def, R, mkWeightVec_p1, mkWeightVec_p2]
      zify [hv1.le, hv2.le] at hle_n ⊢; linarith
    · have hv1' : z₀.1 ≤ v.1 := Nat.le_of_not_lt hv1
      have hP₀_v : radialWeight P₀ z₀ ≤ radialWeight P₀ v :=
        (mem_faceSupport_iff_forall_le.mp hz₀).2 v hv
      have hP₀_R : P₀.p1 * R.p2 < R.p1 * P₀.p2 := WeightVec.slope_lt_iff.mp hR_gt
      simp only [radialWeight_def] at hP₀_v ⊢
      have hp2 : (0 : ℤ) < P₀.p2 := by exact_mod_cast P₀.hp2
      zify at hP₀_v hP₀_R hv1' ⊢
      have hident : (P₀.p2 : ℤ) * ((R.p1 * v.1 + R.p2 * v.2) - (R.p1 * z₀.1 + R.p2 * z₀.2)) =
          (R.p1 * P₀.p2 - P₀.p1 * R.p2) * (v.1 - z₀.1) +
            R.p2 * ((P₀.p1 * v.1 + P₀.p2 * v.2) - (P₀.p1 * z₀.1 + P₀.p2 * z₀.2)) := by ring
      nlinarith
  have huStar_R : uStar ∈ faceSupport R f := by
    rw [mem_faceSupport_iff]
    exact ⟨(Finset.mem_filter.mp huStar).1, hR_eq.trans (mem_faceSupport_iff.mp hz₀_R).2⟩
  refine ⟨R.toPrim, mem_oneFaceWeights_iff'.mpr ⟨R.isPrimitive_toPrim, ?_⟩, ?_, ?_⟩
  · rw [faceSupport_toPrim]
    exact Finset.one_lt_card_iff.mpr
      ⟨uStar, z₀, huStar_R, hz₀_R, fun heq ↦ by rw [heq] at hu1; omega⟩
  · rwa [R.slope_toPrim]
  · rwa [faceSupport_toPrim]

private theorem exists_oneFaceWeight_slope_lt_of_min_snd {f : MixedPolynomial} {P₀ : WeightVec}
    {z₀ w : ℕ × ℕ} (hz₀ : z₀ ∈ faceSupport P₀ f) (hmin : ∀ u ∈ faceSupport P₀ f, z₀.2 ≤ u.2)
    (hw : w ∈ radialSupport f) (hlt : w.2 < z₀.2) :
    ∃ Q ∈ oneFaceWeights f, Q.slope < P₀.slope ∧ z₀ ∈ faceSupport Q f := by
  let Cand := (radialSupport f).filter fun u ↦ u.2 < z₀.2
  have hCand : Cand.Nonempty := ⟨w, Finset.mem_filter.mpr ⟨hw, hlt⟩⟩
  have hCand_prop : ∀ u ∈ Cand, z₀.1 < u.1 ∧ u.2 < z₀.2 ∧
      P₀.p2 * (z₀.2 - u.2) < P₀.p1 * (u.1 - z₀.1) := by
    intro u hu
    obtain ⟨hu_rad, hu2⟩ := Finset.mem_filter.mp hu
    have hu_not : u ∉ faceSupport P₀ f := fun hufs ↦ not_le_of_gt hu2 (hmin u hufs)
    have hle := (mem_faceSupport_iff_forall_le.mp hz₀).2 u hu_rad
    have hne_w : radialWeight P₀ z₀ ≠ radialWeight P₀ u := fun heq ↦
      hu_not (mem_faceSupport_iff.mpr ⟨hu_rad, heq.symm.trans (mem_faceSupport_iff.mp hz₀).2⟩)
    have hstrict : radialWeight P₀ z₀ < radialWeight P₀ u := lt_of_le_of_ne hle hne_w
    simp only [radialWeight_def] at hstrict
    have hp1 := P₀.hp1; have hp2 := P₀.hp2
    have hu1 : z₀.1 < u.1 := by nlinarith
    refine ⟨hu1, hu2, ?_⟩
    zify [hu1.le, hu2.le] at hstrict ⊢; linarith
  let cSlope : ℕ × ℕ → ℚ := fun u ↦ ((z₀.2 - u.2 : ℕ) : ℚ) / ((u.1 - z₀.1 : ℕ) : ℚ)
  obtain ⟨uStar, huStar, hmax_slope⟩ := Finset.exists_mem_eq_sup' hCand cSlope
  obtain ⟨hu1, hu2, hP₀_gt⟩ := hCand_prop uStar huStar
  let R := mkWeightVec (z₀.2 - uStar.2) (uStar.1 - z₀.1) (by omega) (by omega)
  have hR_lt : R.slope < P₀.slope := by
    rw [WeightVec.slope_lt_iff]; simp only [R, mkWeightVec_p1, mkWeightVec_p2]; linarith
  have hR_eq : radialWeight R uStar = radialWeight R z₀ := by
    simp only [radialWeight_def, R, mkWeightVec_p1, mkWeightVec_p2]
    zify [hu1.le, hu2.le]; ring
  have hz₀_R : z₀ ∈ faceSupport R f := by
    rw [mem_faceSupport_iff_forall_le]
    refine ⟨(mem_faceSupport_iff.mp hz₀).1, fun v hv ↦ ?_⟩
    by_cases hv2 : v.2 < z₀.2
    · have hv_mem : v ∈ Cand := Finset.mem_filter.mpr ⟨hv, hv2⟩
      obtain ⟨hv1, _, _⟩ := hCand_prop v hv_mem
      have hle_q : cSlope v ≤ cSlope uStar := hmax_slope ▸ Finset.le_sup' cSlope hv_mem
      have hd1 : (0 : ℚ) < ((v.1 - z₀.1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < _)
      have hd2 : (0 : ℚ) < ((uStar.1 - z₀.1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < _)
      rw [div_le_div_iff₀ hd1 hd2] at hle_q
      have hle_n : (z₀.2 - v.2) * (uStar.1 - z₀.1) ≤ (z₀.2 - uStar.2) * (v.1 - z₀.1) := by
        exact_mod_cast hle_q
      simp only [radialWeight_def, R, mkWeightVec_p1, mkWeightVec_p2]
      zify [hv1.le, hv2.le] at hle_n ⊢; linarith
    · have hv2' : z₀.2 ≤ v.2 := Nat.le_of_not_lt hv2
      have hP₀_v : radialWeight P₀ z₀ ≤ radialWeight P₀ v :=
        (mem_faceSupport_iff_forall_le.mp hz₀).2 v hv
      have hP₀_R : R.p1 * P₀.p2 < P₀.p1 * R.p2 := WeightVec.slope_lt_iff.mp hR_lt
      simp only [radialWeight_def] at hP₀_v ⊢
      have hp1 : (0 : ℤ) < P₀.p1 := by exact_mod_cast P₀.hp1
      zify at hP₀_v hP₀_R hv2' ⊢
      have hident : (P₀.p1 : ℤ) * ((R.p1 * v.1 + R.p2 * v.2) - (R.p1 * z₀.1 + R.p2 * z₀.2)) =
          (P₀.p1 * R.p2 - R.p1 * P₀.p2) * (v.2 - z₀.2) +
            R.p1 * ((P₀.p1 * v.1 + P₀.p2 * v.2) - (P₀.p1 * z₀.1 + P₀.p2 * z₀.2)) := by ring
      nlinarith
  have huStar_R : uStar ∈ faceSupport R f := by
    rw [mem_faceSupport_iff]
    exact ⟨(Finset.mem_filter.mp huStar).1, hR_eq.trans (mem_faceSupport_iff.mp hz₀_R).2⟩
  refine ⟨R.toPrim, mem_oneFaceWeights_iff'.mpr ⟨R.isPrimitive_toPrim, ?_⟩, ?_, ?_⟩
  · rw [faceSupport_toPrim]
    exact Finset.one_lt_card_iff.mpr
      ⟨uStar, z₀, huStar_R, hz₀_R, fun heq ↦ by rw [heq] at hu2; omega⟩
  · rwa [R.slope_toPrim]
  · rwa [faceSupport_toPrim]

theorem faceSupport_eq_extremeVertexLeft_of_forall_slope_lt {f : MixedPolynomial} (hf : f ≠ 0)
    {P : WeightVec} (hgt : ∀ Q ∈ oneFaceWeights f, Q.slope < P.slope) :
    faceSupport P f = {extremeVertexLeft f} := by
  rcases mem_oneFaceWeights_or_singleton_faceSupport hf P with hmem | ⟨z₀, hz₀_eq⟩
  · exact absurd (P.slope_toPrim ▸ hgt P.toPrim hmem) (lt_irrefl _)
  · have hz₀ : z₀ ∈ faceSupport P f := by rw [hz₀_eq]; exact Finset.mem_singleton_self z₀
    have hz₀_rad : z₀ ∈ radialSupport f := (mem_faceSupport_iff.mp hz₀).1
    have hmin : ∀ u ∈ faceSupport P f, z₀.1 ≤ u.1 := fun u hu ↦ by
      have hu_eq : u = z₀ := Finset.mem_singleton.mp (by rwa [← hz₀_eq])
      rw [hu_eq]
    have hwL_rad : extremeVertexLeft f ∈ radialSupport f := extremeVertexLeft_mem hf
    rcases extremeVertexLeft_le hz₀_rad with hlt | ⟨heq1, hle2⟩
    · obtain ⟨Q, hQ, hPQ, _⟩ := exists_oneFaceWeight_slope_gt_of_min_fst hz₀ hmin hwL_rad hlt
      exact absurd (lt_trans hPQ (hgt Q hQ)) (lt_irrefl _)
    · have hle_w := (mem_faceSupport_iff_forall_le.mp hz₀).2 (extremeVertexLeft f) hwL_rad
      simp only [radialWeight_def, heq1] at hle_w
      have hp2 := P.hp2
      have heq2 : z₀.2 = (extremeVertexLeft f).2 := by nlinarith
      rw [hz₀_eq, Prod.ext heq1.symm heq2]

theorem faceSupport_eq_extremeVertexRight_of_forall_slope_gt {f : MixedPolynomial} (hf : f ≠ 0)
    {P : WeightVec} (hlt : ∀ Q ∈ oneFaceWeights f, P.slope < Q.slope) :
    faceSupport P f = {extremeVertexRight f} := by
  rcases mem_oneFaceWeights_or_singleton_faceSupport hf P with hmem | ⟨z₀, hz₀_eq⟩
  · exact absurd (P.slope_toPrim ▸ hlt P.toPrim hmem) (lt_irrefl _)
  · have hz₀ : z₀ ∈ faceSupport P f := by rw [hz₀_eq]; exact Finset.mem_singleton_self z₀
    have hz₀_rad : z₀ ∈ radialSupport f := (mem_faceSupport_iff.mp hz₀).1
    have hmin : ∀ u ∈ faceSupport P f, z₀.2 ≤ u.2 := fun u hu ↦ by
      have hu_eq : u = z₀ := Finset.mem_singleton.mp (by rwa [← hz₀_eq])
      rw [hu_eq]
    have hwR_rad : extremeVertexRight f ∈ radialSupport f := extremeVertexRight_mem hf
    rcases extremeVertexRight_le hz₀_rad with hlt2 | ⟨heq2, hle1⟩
    · obtain ⟨Q, hQ, hQP, _⟩ := exists_oneFaceWeight_slope_lt_of_min_snd hz₀ hmin hwR_rad hlt2
      exact absurd (lt_trans (hlt Q hQ) hQP) (lt_irrefl _)
    · have hle_w := (mem_faceSupport_iff_forall_le.mp hz₀).2 (extremeVertexRight f) hwR_rad
      simp only [radialWeight_def, heq2] at hle_w
      have hp1 := P.hp1
      have heq1 : z₀.1 = (extremeVertexRight f).1 := by nlinarith
      rw [hz₀_eq, Prod.ext heq1 heq2.symm]

/-- A mixed polynomial has no compact $1$-faces ($N = 0$) if and only if its left and right extreme
vertices coincide. -/
theorem oneFaceWeights_eq_nil_iff_extreme_eq {f : MixedPolynomial} :
    oneFaceWeights f = [] ↔ extremeVertexLeft f = extremeVertexRight f := by
  by_cases hf : f = 0
  · subst hf; simp
  · constructor
    · intro hnil
      have h1 := faceSupport_eq_extremeVertexLeft_of_forall_slope_lt hf (P := mkWeightVec 1 1)
        (by simp [hnil])
      have h2 := faceSupport_eq_extremeVertexRight_of_forall_slope_gt hf (P := mkWeightVec 1 1)
        (by simp [hnil])
      exact Finset.singleton_injective (h1.symm.trans h2)
    · intro heq
      rw [List.eq_nil_iff_forall_not_mem]
      intro P hP
      obtain ⟨w₁, hw₁, w₂, hw₂, h1, h2, _⟩ :=
        exists_ordered_pair_of_two_le_card_faceSupport (mem_oneFaceWeights_iff'.mp hP).2
      have hL1 : (extremeVertexLeft f).1 ≤ w₁.1 := by
        rcases extremeVertexLeft_le (mem_faceSupport_iff.mp hw₁).1 with h | h <;> omega
      have hR2 : (extremeVertexRight f).2 ≤ w₂.2 := by
        rcases extremeVertexRight_le (mem_faceSupport_iff.mp hw₂).1 with h | h <;> omega
      have hle_P := (mem_faceSupport_iff_forall_le.mp hw₁).2 (extremeVertexLeft f)
        (extremeVertexLeft_mem hf)
      have hw₁_eq : radialWeight P w₁ = radialWeight P w₂ :=
        (mem_faceSupport_iff.mp hw₁).2.trans (mem_faceSupport_iff.mp hw₂).2.symm
      rw [heq] at hL1 hle_P
      simp only [radialWeight_def] at hle_P hw₁_eq
      have hp1 := P.hp1; have hp2 := P.hp2
      nlinarith

/-- When $\Gamma_f$ has no compact $1$-faces and $f \neq 0$, `extremeVertexLeft f` is the unique
coordinatewise minimum of $\mathrm{supp}(f)$ and the unique point in every $P$-face support. -/
theorem faceSupport_eq_singleton_of_oneFaceWeights_eq_nil {f : MixedPolynomial} (hf : f ≠ 0)
    (hnil : oneFaceWeights f = []) (P : WeightVec) :
    faceSupport P f = {extremeVertexLeft f} ∧
      ∀ w ∈ radialSupport f, (extremeVertexLeft f).1 ≤ w.1 ∧ (extremeVertexLeft f).2 ≤ w.2 := by
  have heq := oneFaceWeights_eq_nil_iff_extreme_eq.mp hnil
  refine ⟨faceSupport_eq_extremeVertexLeft_of_forall_slope_lt hf (by simp [hnil]),
    fun w hw ↦ ⟨?_, ?_⟩⟩
  · rcases extremeVertexLeft_le hw with h | h <;> omega
  · rw [heq]; rcases extremeVertexRight_le hw with h | h <;> omega

/-- When $\Gamma_f$ has no compact $1$-faces ($N = 0$), every $P$-face function coincides with the
Newton principal part $f_\Gamma$ (and with `vertexPoly (extremeVertexLeft f) f`). -/
theorem faceFunction_eq_newtonPrincipalPart_of_oneFaceWeights_eq_nil {f : MixedPolynomial}
    (hnil : oneFaceWeights f = []) (P : WeightVec) :
    faceFunction P f = newtonPrincipalPart f ∧
      faceFunction P f = vertexPoly (extremeVertexLeft f) f := by
  by_cases hf : f = 0
  · subst hf; simp
  · obtain ⟨hfs, _⟩ := faceSupport_eq_singleton_of_oneFaceWeights_eq_nil hf hnil P
    have hfv : faceFunction P f = vertexPoly (extremeVertexLeft f) f :=
      faceFunction_eq_vertexPoly_of_faceSupport_eq_singleton hfs
    have hnb : newtonBoundarySupport f = {extremeVertexLeft f} := by
      ext w; rw [mem_newtonBoundarySupport_iff, Finset.mem_singleton]
      refine ⟨fun ⟨Q, hQ⟩ ↦ ?_, fun hw ↦ ⟨P, by rw [hw, hfs]; exact Finset.mem_singleton_self _⟩⟩
      have hQfs := (faceSupport_eq_singleton_of_oneFaceWeights_eq_nil hf hnil Q).1
      exact Finset.mem_singleton.mp (by rwa [← hQfs])
    rw [newtonPrincipalPart_def, hnb, Finset.sum_singleton]
    exact ⟨hfv, hfv⟩

theorem extremeVertexLeft_mem_faceSupport_firstWeight {f : MixedPolynomial} (hf : f ≠ 0) :
    extremeVertexLeft f ∈ faceSupport (firstWeight f) f := by
  by_cases hnil : oneFaceWeights f = []
  · rw [(faceSupport_eq_singleton_of_oneFaceWeights_eq_nil hf hnil (firstWeight f)).1]
    exact Finset.mem_singleton_self _
  · set P₁ := firstWeight f
    have hne : (faceSupport P₁ f).Nonempty := faceSupport_nonempty_iff.mpr hf
    obtain ⟨z₀, hz₀, hz₀_min⟩ := Finset.exists_mem_eq_inf' hne Prod.fst
    have hmin : ∀ u ∈ faceSupport P₁ f, z₀.1 ≤ u.1 := fun u hu ↦
      hz₀_min ▸ Finset.inf'_le Prod.fst hu
    have hwL_rad : extremeVertexLeft f ∈ radialSupport f := extremeVertexLeft_mem hf
    rcases extremeVertexLeft_le (mem_faceSupport_iff.mp hz₀).1 with hlt | ⟨heq1, hle2⟩
    · obtain ⟨Q, hQ, hgt, _⟩ := exists_oneFaceWeight_slope_gt_of_min_fst hz₀ hmin hwL_rad hlt
      exact absurd hgt (not_lt_of_ge (slope_le_firstWeight_of_mem hQ))
    · rw [mem_faceSupport_iff_forall_le]
      refine ⟨hwL_rad, fun w hw ↦ le_trans ?_ ((mem_faceSupport_iff_forall_le.mp hz₀).2 w hw)⟩
      simp only [radialWeight_def, heq1]; have hp2 := P₁.hp2; nlinarith

theorem extremeVertexRight_mem_faceSupport_lastWeight {f : MixedPolynomial} (hf : f ≠ 0) :
    extremeVertexRight f ∈ faceSupport (lastWeight f) f := by
  by_cases hnil : oneFaceWeights f = []
  · have heq := oneFaceWeights_eq_nil_iff_extreme_eq.mp hnil
    rw [← heq, (faceSupport_eq_singleton_of_oneFaceWeights_eq_nil hf hnil (lastWeight f)).1]
    exact Finset.mem_singleton_self _
  · set Pₙ := lastWeight f
    have hne : (faceSupport Pₙ f).Nonempty := faceSupport_nonempty_iff.mpr hf
    obtain ⟨z₀, hz₀, hz₀_min⟩ := Finset.exists_mem_eq_inf' hne Prod.snd
    have hmin : ∀ u ∈ faceSupport Pₙ f, z₀.2 ≤ u.2 := fun u hu ↦
      hz₀_min ▸ Finset.inf'_le Prod.snd hu
    have hwR_rad : extremeVertexRight f ∈ radialSupport f := extremeVertexRight_mem hf
    rcases extremeVertexRight_le (mem_faceSupport_iff.mp hz₀).1 with hlt | ⟨heq2, hle1⟩
    · obtain ⟨Q, hQ, hlt_s, _⟩ := exists_oneFaceWeight_slope_lt_of_min_snd hz₀ hmin hwR_rad hlt
      exact absurd hlt_s (not_lt_of_ge (lastWeight_slope_le_of_mem hQ))
    · rw [mem_faceSupport_iff_forall_le]
      refine ⟨hwR_rad, fun w hw ↦ le_trans ?_ ((mem_faceSupport_iff_forall_le.mp hz₀).2 w hw)⟩
      simp only [radialWeight_def, heq2]; have hp1 := Pₙ.hp1; nlinarith

theorem faceSupport_eq_extremeVertexLeft_of_slope_gt {f : MixedPolynomial} (hf : f ≠ 0)
    {P : WeightVec} (hgt : (firstWeight f).slope < P.slope) :
    faceSupport P f = {extremeVertexLeft f} :=
  faceSupport_eq_extremeVertexLeft_of_forall_slope_lt hf fun _ hQ ↦
    lt_of_le_of_lt (slope_le_firstWeight_of_mem hQ) hgt

theorem faceFunction_eq_extremeVertexLeft_of_slope_gt {f : MixedPolynomial}
    {P : WeightVec} (hgt : (firstWeight f).slope < P.slope) :
    faceFunction P f = vertexPoly (extremeVertexLeft f) f := by
  by_cases hf : f = 0
  · subst hf; simp
  · exact faceFunction_eq_vertexPoly_of_faceSupport_eq_singleton
      (faceSupport_eq_extremeVertexLeft_of_slope_gt hf hgt)

theorem faceSupport_eq_extremeVertexRight_of_slope_lt {f : MixedPolynomial} (hf : f ≠ 0)
    {P : WeightVec} (hlt : P.slope < (lastWeight f).slope) :
    faceSupport P f = {extremeVertexRight f} :=
  faceSupport_eq_extremeVertexRight_of_forall_slope_gt hf fun _ hQ ↦
    lt_of_lt_of_le hlt (lastWeight_slope_le_of_mem hQ)

theorem faceFunction_eq_extremeVertexRight_of_slope_lt {f : MixedPolynomial}
    {P : WeightVec} (hlt : P.slope < (lastWeight f).slope) :
    faceFunction P f = vertexPoly (extremeVertexRight f) f := by
  by_cases hf : f = 0
  · subst hf; simp
  · exact faceFunction_eq_vertexPoly_of_faceSupport_eq_singleton
      (faceSupport_eq_extremeVertexRight_of_slope_lt hf hlt)

/-- When $\Gamma_f$ has at least one compact $1$-face ($N \ge 1$) and $P$ has slope in
$[k_N, k_1]$, either $P^{\mathrm{prim}}$ is a compact $1$-face weight or $f_P = f_{\{w\}}$ at a
non-extreme vertex $w$. -/
theorem faceFunction_of_slope_between {f : MixedPolynomial} (hne : oneFaceWeights f ≠ [])
    {P : WeightVec} (hlo : (lastWeight f).slope ≤ P.slope)
    (hhi : P.slope ≤ (firstWeight f).slope) :
    (P.toPrim ∈ oneFaceWeights f ∧ faceFunction P f = faceFunction P.toPrim f) ∨
      ∃ w, IsNonExtremeVertex f w ∧ faceSupport P f = {w} ∧ faceFunction P f = vertexPoly w f := by
  have hf : f ≠ 0 := ne_zero_of_mem_oneFaceWeights (firstWeight_mem_of_ne_nil hne)
  rcases mem_oneFaceWeights_or_singleton_faceSupport hf P with hmem | ⟨z₀, hz₀_eq⟩
  · exact Or.inl ⟨hmem, (faceFunction_toPrim P f).symm⟩
  · right
    have hz₀ : z₀ ∈ faceSupport P f := by rw [hz₀_eq]; exact Finset.mem_singleton_self z₀
    have hz₀_rad : z₀ ∈ radialSupport f := (mem_faceSupport_iff.mp hz₀).1
    have hmem_z₀ {u : ℕ × ℕ} (hu : u ∈ faceSupport P f) : u = z₀ :=
      Finset.mem_singleton.mp (by rwa [← hz₀_eq])
    have hnot_mem : P.toPrim ∉ oneFaceWeights f := fun hm ↦ by
      have hc := (mem_oneFaceWeights_iff'.mp hm).2
      rw [faceSupport_toPrim, hz₀_eq, Finset.card_singleton] at hc; omega
    have hlo' : (lastWeight f).slope < P.slope := lt_of_le_of_ne hlo fun heq ↦ hnot_mem <| by
      have hprim := (mem_oneFaceWeights_iff'.mp (lastWeight_mem_of_ne_nil hne)).1
      rw [WeightVec.eq_of_isPrimitive_of_slope_eq P.isPrimitive_toPrim hprim
        (P.slope_toPrim.trans heq.symm)]
      exact lastWeight_mem_of_ne_nil hne
    have hhi' : P.slope < (firstWeight f).slope := lt_of_le_of_ne hhi fun heq ↦ hnot_mem <| by
      have hprim := (mem_oneFaceWeights_iff'.mp (firstWeight_mem_of_ne_nil hne)).1
      rw [WeightVec.eq_of_isPrimitive_of_slope_eq P.isPrimitive_toPrim hprim
        (P.slope_toPrim.trans heq)]
      exact firstWeight_mem_of_ne_nil hne
    have hwL_lt : (extremeVertexLeft f).1 < z₀.1 := by
      rcases extremeVertexLeft_le hz₀_rad with hlt | ⟨heq1, hle2⟩
      · exact hlt
      · exfalso
        have hle_w := (mem_faceSupport_iff_forall_le.mp hz₀).2 (extremeVertexLeft f)
          (extremeVertexLeft_mem hf)
        simp only [radialWeight_def, heq1] at hle_w
        have hp2 := P.hp2
        have hz₀_eq_wL : z₀ = extremeVertexLeft f := Prod.ext heq1.symm (by nlinarith)
        obtain ⟨a, ha, b, hb, hab1, _, _⟩ := exists_ordered_pair_of_two_le_card_faceSupport
          (mem_oneFaceWeights_iff'.mp (firstWeight_mem_of_ne_nil hne)).2
        have hwL_P₁ := extremeVertexLeft_mem_faceSupport_firstWeight hf
        have hwL_a : (extremeVertexLeft f).1 ≤ a.1 := by
          rcases extremeVertexLeft_le (mem_faceSupport_iff.mp ha).1 with h | h <;> omega
        have hwL_b1 : (extremeVertexLeft f).1 < b.1 := lt_of_le_of_lt hwL_a hab1
        have heq_P₁ : radialWeight (firstWeight f) (extremeVertexLeft f) =
            radialWeight (firstWeight f) b :=
          (mem_faceSupport_iff.mp hwL_P₁).2.trans (mem_faceSupport_iff.mp hb).2.symm
        have hne_b : b ∉ faceSupport P f := fun hbfs ↦ by
          rw [hmem_z₀ hbfs, hz₀_eq_wL] at hwL_b1; omega
        have hlt_P : radialWeight P (extremeVertexLeft f) < radialWeight P b := by
          rw [← hz₀_eq_wL]
          exact lt_of_le_of_ne
            ((mem_faceSupport_iff_forall_le.mp hz₀).2 b (mem_faceSupport_iff.mp hb).1)
            fun he ↦ hne_b (mem_faceSupport_iff.mpr ⟨(mem_faceSupport_iff.mp hb).1,
              he.symm.trans (mem_faceSupport_iff.mp hz₀).2⟩)
        have hP_lt_P₁ : P.p1 * (firstWeight f).p2 < (firstWeight f).p1 * P.p2 :=
          WeightVec.slope_lt_iff.mp hhi'
        simp only [radialWeight_def] at heq_P₁ hlt_P
        zify at heq_P₁ hlt_P hP_lt_P₁ hwL_b1; nlinarith
    have hwR_lt : (extremeVertexRight f).2 < z₀.2 := by
      rcases extremeVertexRight_le hz₀_rad with hlt | ⟨heq2, hle1⟩
      · exact hlt
      · exfalso
        have hle_w := (mem_faceSupport_iff_forall_le.mp hz₀).2 (extremeVertexRight f)
          (extremeVertexRight_mem hf)
        simp only [radialWeight_def, heq2] at hle_w
        have hp1 := P.hp1
        have hz₀_eq_wR : z₀ = extremeVertexRight f := Prod.ext (by nlinarith) heq2.symm
        obtain ⟨a, ha, b, hb, _, hba2, _⟩ := exists_ordered_pair_of_two_le_card_faceSupport
          (mem_oneFaceWeights_iff'.mp (lastWeight_mem_of_ne_nil hne)).2
        have hwR_Pₙ := extremeVertexRight_mem_faceSupport_lastWeight hf
        have hwR_b : (extremeVertexRight f).2 ≤ b.2 := by
          rcases extremeVertexRight_le (mem_faceSupport_iff.mp hb).1 with h | h <;> omega
        have hwR_a2 : (extremeVertexRight f).2 < a.2 := lt_of_le_of_lt hwR_b hba2
        have heq_Pₙ : radialWeight (lastWeight f) (extremeVertexRight f) =
            radialWeight (lastWeight f) a :=
          (mem_faceSupport_iff.mp hwR_Pₙ).2.trans (mem_faceSupport_iff.mp ha).2.symm
        have hne_a : a ∉ faceSupport P f := fun hafs ↦ by
          rw [hmem_z₀ hafs, hz₀_eq_wR] at hwR_a2; omega
        have hlt_P : radialWeight P (extremeVertexRight f) < radialWeight P a := by
          rw [← hz₀_eq_wR]
          exact lt_of_le_of_ne
            ((mem_faceSupport_iff_forall_le.mp hz₀).2 a (mem_faceSupport_iff.mp ha).1)
            fun he ↦ hne_a (mem_faceSupport_iff.mpr ⟨(mem_faceSupport_iff.mp ha).1,
              he.symm.trans (mem_faceSupport_iff.mp hz₀).2⟩)
        have hPₙ_lt_P : (lastWeight f).p1 * P.p2 < P.p1 * (lastWeight f).p2 :=
          WeightVec.slope_lt_iff.mp hlo'
        simp only [radialWeight_def] at heq_Pₙ hlt_P
        zify at heq_Pₙ hlt_P hPₙ_lt_P hwR_a2; nlinarith
    obtain ⟨Q₁, hQ₁, hgt₁, hz₀₁⟩ := exists_oneFaceWeight_slope_gt_of_min_fst hz₀
      (fun u hu ↦ by rw [hmem_z₀ hu]) (extremeVertexLeft_mem hf) hwL_lt
    obtain ⟨Q₂, hQ₂, hlt₂, hz₀₂⟩ := exists_oneFaceWeight_slope_lt_of_min_snd hz₀
      (fun u hu ↦ by rw [hmem_z₀ hu]) (extremeVertexRight_mem hf) hwR_lt
    refine ⟨z₀, (isNonExtremeVertex_def f z₀).mpr ⟨Q₁, Q₂, hQ₁, hQ₂, fun heq ↦ ?_, hz₀₁, hz₀₂⟩,
      hz₀_eq, faceFunction_eq_vertexPoly_of_faceSupport_eq_singleton hz₀_eq⟩
    rw [heq] at hgt₁; exact lt_irrefl _ (lt_trans hlt₂ hgt₁)

/-- Every non-extreme vertex $w$ of $\Gamma_f$ is realized as the unique face support of a weight
vector $P$ with $(P_N).\mathrm{slope} \le P.\mathrm{slope} \le (P_1).\mathrm{slope}$. -/
theorem exists_weightVec_of_isNonExtremeVertex {f : MixedPolynomial} {w : ℕ × ℕ}
    (hw : IsNonExtremeVertex f w) :
    ∃ P : WeightVec, (lastWeight f).slope ≤ P.slope ∧ P.slope ≤ (firstWeight f).slope ∧
      faceSupport P f = {w} ∧ faceFunction P f = vertexPoly w f := by
  obtain ⟨P₁, P₂, hP₁, hP₂, hne, hw₁, hw₂⟩ := (isNonExtremeVertex_def f w).mp hw
  let P := mkWeightVec (P₁.p1 + P₂.p1) (P₁.p2 + P₂.p2)
    (Nat.add_pos_left P₁.hp1 _) (Nat.add_pos_left P₁.hp2 _)
  have hrad (u : ℕ × ℕ) : radialWeight P u = radialWeight P₁ u + radialWeight P₂ u := by
    simp only [radialWeight_def, P, mkWeightVec_p1, mkWeightVec_p2]; ring
  have hfs : faceSupport P f = {w} := by
    ext u; rw [mem_faceSupport_iff_forall_le, Finset.mem_singleton]
    constructor
    · rintro ⟨hu_rad, hle⟩
      have h1 := (mem_faceSupport_iff_forall_le.mp hw₁).2 u hu_rad
      have h2 := (mem_faceSupport_iff_forall_le.mp hw₂).2 u hu_rad
      have h3 := hle w (mem_faceSupport_iff.mp hw₁).1
      rw [hrad, hrad] at h3
      have heq1 : radialWeight P₁ u = radialWeight P₁ w := by omega
      have heq2 : radialWeight P₂ u = radialWeight P₂ w := by omega
      by_contra huw
      have hne_s : P₁.slope ≠ P₂.slope := fun hs ↦ hne <|
        WeightVec.eq_of_isPrimitive_of_slope_eq (mem_oneFaceWeights_iff'.mp hP₁).1
          (mem_oneFaceWeights_iff'.mp hP₂).1 hs
      simp only [radialWeight_def] at heq1 heq2
      by_cases hu1 : u.1 = w.1
      · rw [hu1] at heq1; have hp2 := P₁.hp2
        exact huw (Prod.ext hu1 (by nlinarith))
      · apply hne_s; rw [WeightVec.slope_eq_iff]
        zify at heq1 heq2 hu1 ⊢
        apply mul_right_cancel₀ (sub_ne_zero.mpr hu1)
        linear_combination (P₂.p2 : ℤ) * heq1 - (P₁.p2 : ℤ) * heq2
    · rintro rfl
      refine ⟨(mem_faceSupport_iff.mp hw₁).1, fun z hz ↦ ?_⟩
      rw [hrad, hrad]
      exact add_le_add ((mem_faceSupport_iff_forall_le.mp hw₁).2 z hz)
        ((mem_faceSupport_iff_forall_le.mp hw₂).2 z hz)
  have hsl : (lastWeight f).slope ≤ P.slope ∧ P.slope ≤ (firstWeight f).slope := by
    have hlo1 := lastWeight_slope_le_of_mem hP₁
    have hlo2 := lastWeight_slope_le_of_mem hP₂
    have hhi1 := slope_le_firstWeight_of_mem hP₁
    have hhi2 := slope_le_firstWeight_of_mem hP₂
    rw [WeightVec.slope_le_iff] at hlo1 hlo2 hhi1 hhi2
    rw [WeightVec.slope_le_iff, WeightVec.slope_le_iff]
    simp only [P, mkWeightVec_p1, mkWeightVec_p2]
    exact ⟨by linarith, by linarith⟩
  exact ⟨P, hsl.1, hsl.2, hfs, faceFunction_eq_vertexPoly_of_faceSupport_eq_singleton hfs⟩

/-- Every non-extreme vertex $w$ of $\Gamma_f$ lies strictly inside the positive quadrant
$(\mathbb{N}_{>0})^2$. -/
theorem pos_of_isNonExtremeVertex {f : MixedPolynomial} {w : ℕ × ℕ} (hw : IsNonExtremeVertex f w) :
    0 < w.1 ∧ 0 < w.2 := by
  obtain ⟨P₁, P₂, hP₁, hP₂, hne, hw₁, hw₂⟩ := (isNonExtremeVertex_def f w).mp hw
  have hne_s : P₁.slope ≠ P₂.slope := fun hs ↦ hne <|
    WeightVec.eq_of_isPrimitive_of_slope_eq (mem_oneFaceWeights_iff'.mp hP₁).1
      (mem_oneFaceWeights_iff'.mp hP₂).1 hs
  have hsymm : ∀ {Q₁ Q₂ : WeightVec}, Q₁ ∈ oneFaceWeights f → Q₂ ∈ oneFaceWeights f →
      Q₂.slope < Q₁.slope → w ∈ faceSupport Q₁ f → w ∈ faceSupport Q₂ f → 0 < w.1 ∧ 0 < w.2 := by
    intro Q₁ Q₂ hQ₁ hQ₂ hsl hwQ₁ hwQ₂
    have hsl' : Q₂.p1 * Q₁.p2 < Q₁.p1 * Q₂.p2 := WeightVec.slope_lt_iff.mp hsl
    constructor
    · by_contra hw1_zero
      have hw1 : w.1 = 0 := by omega
      obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp
        (by have hc := (mem_oneFaceWeights_iff'.mp hQ₁).2; omega : 1 < (faceSupport Q₁ f).card)
      obtain ⟨u, hu, huw⟩ : ∃ u ∈ faceSupport Q₁ f, u ≠ w := by
        by_cases haw : a = w
        · exact ⟨b, hb, fun hbw ↦ hab (haw.trans hbw.symm)⟩
        · exact ⟨a, ha, haw⟩
      have heq_Q₁ : radialWeight Q₁ u = radialWeight Q₁ w :=
        (mem_faceSupport_iff.mp hu).2.trans (mem_faceSupport_iff.mp hwQ₁).2.symm
      have hu1_pos : 0 < u.1 := by
        by_contra hu1_zero; have hu1 : u.1 = 0 := by omega
        simp only [radialWeight_def, hw1, hu1, mul_zero, zero_add] at heq_Q₁
        have hp2 := Q₁.hp2; exact huw (Prod.ext (hu1.trans hw1.symm) (by nlinarith))
      have hle_Q₂ : radialWeight Q₂ w ≤ radialWeight Q₂ u :=
        (mem_faceSupport_iff_forall_le.mp hwQ₂).2 u (mem_faceSupport_iff.mp hu).1
      simp only [radialWeight_def, hw1, mul_zero, zero_add] at heq_Q₁ hle_Q₂
      zify at heq_Q₁ hle_Q₂ hsl' hu1_pos; nlinarith
    · by_contra hw2_zero
      have hw2 : w.2 = 0 := by omega
      obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp
        (by have hc := (mem_oneFaceWeights_iff'.mp hQ₂).2; omega : 1 < (faceSupport Q₂ f).card)
      obtain ⟨u, hu, huw⟩ : ∃ u ∈ faceSupport Q₂ f, u ≠ w := by
        by_cases haw : a = w
        · exact ⟨b, hb, fun hbw ↦ hab (haw.trans hbw.symm)⟩
        · exact ⟨a, ha, haw⟩
      have heq_Q₂ : radialWeight Q₂ u = radialWeight Q₂ w :=
        (mem_faceSupport_iff.mp hu).2.trans (mem_faceSupport_iff.mp hwQ₂).2.symm
      have hu2_pos : 0 < u.2 := by
        by_contra hu2_zero; have hu2 : u.2 = 0 := by omega
        simp only [radialWeight_def, hw2, hu2, mul_zero, add_zero] at heq_Q₂
        have hp1 := Q₂.hp1; exact huw (Prod.ext (by nlinarith) (hu2.trans hw2.symm))
      have hle_Q₁ : radialWeight Q₁ w ≤ radialWeight Q₁ u :=
        (mem_faceSupport_iff_forall_le.mp hwQ₁).2 u (mem_faceSupport_iff.mp hu).1
      simp only [radialWeight_def, hw2, mul_zero, add_zero] at heq_Q₂ hle_Q₁
      zify at heq_Q₂ hle_Q₁ hsl' hu2_pos; nlinarith
  rcases lt_or_gt_of_ne hne_s with hlt | hgt
  · exact hsymm hP₂ hP₁ hlt hw₂ hw₁
  · exact hsymm hP₁ hP₂ hgt hw₁ hw₂

private theorem pderivU_or_pderivUbar_ne_zero_of_fst_pos {g : MixedPolynomial} {w : ℕ × ℕ}
    (hw : w ∈ radialSupport g) (h1 : 0 < w.1) :
    pderivU g ≠ 0 ∨ pderivUbar g ≠ 0 := by
  obtain ⟨m, hm, rfl⟩ := mem_radialSupport_iff.mp hw
  simp only [radialExp_fst] at h1
  rcases (by omega : m 0 ≠ 0 ∨ m 1 ≠ 0) with hm0 | hm1
  · left; rw [pderivU_def]; intro h0
    have hnot := (pderiv_eq_zero_iff_notMem_vars 0 g).mp h0
    rw [MvPolynomial.mem_vars_iff_mem_support] at hnot
    exact hnot ⟨m, hm, Finsupp.mem_support_iff.mpr hm0⟩
  · right; rw [pderivUbar_def]; intro h0
    have hnot := (pderiv_eq_zero_iff_notMem_vars 1 g).mp h0
    rw [MvPolynomial.mem_vars_iff_mem_support] at hnot
    exact hnot ⟨m, hm, Finsupp.mem_support_iff.mpr hm1⟩

private theorem pderivV_or_pderivVbar_ne_zero_of_snd_pos {g : MixedPolynomial} {w : ℕ × ℕ}
    (hw : w ∈ radialSupport g) (h2 : 0 < w.2) :
    pderivV g ≠ 0 ∨ pderivVbar g ≠ 0 := by
  obtain ⟨m, hm, rfl⟩ := mem_radialSupport_iff.mp hw
  simp only [radialExp_snd] at h2
  rcases (by omega : m 2 ≠ 0 ∨ m 3 ≠ 0) with hm2 | hm3
  · left; rw [pderivV_def]; intro h0
    have hnot := (pderiv_eq_zero_iff_notMem_vars 2 g).mp h0
    rw [MvPolynomial.mem_vars_iff_mem_support] at hnot
    exact hnot ⟨m, hm, Finsupp.mem_support_iff.mpr hm2⟩
  · right; rw [pderivVbar_def]; intro h0
    have hnot := (pderiv_eq_zero_iff_notMem_vars 3 g).mp h0
    rw [MvPolynomial.mem_vars_iff_mem_support] at hnot
    exact hnot ⟨m, hm, Finsupp.mem_support_iff.mpr hm3⟩

/-- When $\Gamma_f$ has at least one compact $1$-face ($N \ge 1$) and $P$ has slope in
$[k_N, k_1]$, the face function $f_P$ depends nontrivially on $(u \text{ or } \bar{u})$ and on
$(v \text{ or } \bar{v})$. -/
theorem pderiv_faceFunction_ne_zero_of_slope_between {f : MixedPolynomial}
    (hne : oneFaceWeights f ≠ []) {P : WeightVec} (hlo : (lastWeight f).slope ≤ P.slope)
    (hhi : P.slope ≤ (firstWeight f).slope) :
    (pderivU (faceFunction P f) ≠ 0 ∨ pderivUbar (faceFunction P f) ≠ 0) ∧
      (pderivV (faceFunction P f) ≠ 0 ∨ pderivVbar (faceFunction P f) ≠ 0) := by
  rcases faceFunction_of_slope_between hne hlo hhi with ⟨hmem, _⟩ | ⟨w, hw, hfs, _⟩
  · have hcard : 2 ≤ (faceSupport P f).card := by
      simpa [faceSupport_toPrim] using (mem_oneFaceWeights_iff'.mp hmem).2
    obtain ⟨w₁, hw₁, w₂, hw₂, h1, h2, _⟩ := exists_ordered_pair_of_two_le_card_faceSupport hcard
    rw [← radialSupport_faceFunction] at hw₁ hw₂
    exact ⟨pderivU_or_pderivUbar_ne_zero_of_fst_pos hw₂ (by omega),
      pderivV_or_pderivVbar_ne_zero_of_snd_pos hw₁ (by omega)⟩
  · obtain ⟨hw1, hw2⟩ := pos_of_isNonExtremeVertex hw
    have hw_supp : w ∈ radialSupport (faceFunction P f) := by
      rw [radialSupport_faceFunction, hfs]; exact Finset.mem_singleton_self w
    exact ⟨pderivU_or_pderivUbar_ne_zero_of_fst_pos hw_supp hw1,
      pderivV_or_pderivVbar_ne_zero_of_snd_pos hw_supp hw2⟩

/-! ### Newton, inner, and partial non-degeneracy predicates -/

/-- Oka Newton non-degeneracy of a single face polynomial $g$: $V_g \cap \Sigma_g \cap
(\mathbb{C}^*)^2 = \emptyset$. -/
def IsFaceND (g : MixedPolynomial) : Prop :=
  zeroSet g ∩ singularSet g ∩ torusC2 = ∅

/-- Strong Oka Newton non-degeneracy of a single face polynomial $g$: $\Sigma_g \cap
(\mathbb{C}^*)^2 = \emptyset$. -/
def IsFaceSND (g : MixedPolynomial) : Prop :=
  singularSet g ∩ torusC2 = ∅

theorem isFaceND_def (g : MixedPolynomial) :
    IsFaceND g ↔ zeroSet g ∩ singularSet g ∩ torusC2 = ∅ := by rfl

theorem isFaceSND_def (g : MixedPolynomial) :
    IsFaceSND g ↔ singularSet g ∩ torusC2 = ∅ := by rfl

theorem IsFaceSND.isFaceND {g : MixedPolynomial} (h : IsFaceSND g) : IsFaceND g := by
  rw [isFaceND_def, Set.eq_empty_iff_forall_notMem]
  intro z ⟨⟨_, hzS⟩, hzT⟩
  exact Set.eq_empty_iff_forall_notMem.mp ((isFaceSND_def g).mp h) z ⟨hzS, hzT⟩

theorem IsFaceND.ne_zero {g : MixedPolynomial} (h : IsFaceND g) : g ≠ 0 := by
  rintro rfl
  have hmem : mkC2 1 1 ∈ zeroSet 0 ∩ singularSet 0 ∩ torusC2 := by simp
  exact Set.eq_empty_iff_forall_notMem.mp ((isFaceND_def 0).mp h) (mkC2 1 1) hmem

theorem IsFaceSND.ne_zero {g : MixedPolynomial} (h : IsFaceSND g) : g ≠ 0 := h.isFaceND.ne_zero

/-- Oka Newton non-degeneracy (`ND`): every compact face function $f_P$ is Newton non-degenerate on
$(\mathbb{C}^*)^2$. -/
def IsND (f : MixedPolynomial) : Prop :=
  ∀ P : WeightVec, IsFaceND (faceFunction P f)

/-- Strong Oka Newton non-degeneracy (`SND`): every compact face function $f_P$ has no critical
points in $(\mathbb{C}^*)^2$. -/
def IsSND (f : MixedPolynomial) : Prop :=
  ∀ P : WeightVec, IsFaceSND (faceFunction P f)

theorem isND_def (f : MixedPolynomial) : IsND f ↔ ∀ P : WeightVec, IsFaceND (faceFunction P f) :=
  by rfl

theorem isSND_def (f : MixedPolynomial) : IsSND f ↔ ∀ P : WeightVec, IsFaceSND (faceFunction P f) :=
  by rfl

theorem IsSND.isND {f : MixedPolynomial} (h : IsSND f) : IsND f := fun P ↦ (h P).isFaceND

theorem IsND.ne_zero {f : MixedPolynomial} (h : IsND f) : f ≠ 0 :=
  faceFunction_eq_zero_iff.not.mp (h (mkWeightVec 1 1)).ne_zero

theorem IsSND.ne_zero {f : MixedPolynomial} (h : IsSND f) : f ≠ 0 := h.isND.ne_zero

@[simp, grind =] theorem isND_newtonPrincipalPart_iff {f : MixedPolynomial} :
    IsND (newtonPrincipalPart f) ↔ IsND f := by simp [isND_def]

@[simp, grind =] theorem isSND_newtonPrincipalPart_iff {f : MixedPolynomial} :
    IsSND (newtonPrincipalPart f) ↔ IsSND f := by simp [isSND_def]

/-- Equivalence of `IsND` with non-degeneracy over all compact $1$-faces and compact $0$-faces
(vertices) of $\Gamma_f$. -/
theorem isND_iff_compactFaces {f : MixedPolynomial} :
    IsND f ↔ f ≠ 0 ∧ (∀ P ∈ oneFaceWeights f, IsFaceND (faceFunction P f)) ∧
      ∀ w, IsCompactVertex f w → IsFaceND (vertexPoly w f) := by
  refine ⟨fun h ↦ ⟨h.ne_zero, fun P _ ↦ h P, fun w hwc ↦ ?_⟩, fun ⟨hf, h1, h0⟩ P ↦ ?_⟩
  · obtain ⟨_, P, hfs⟩ := (isCompactVertex_def f w).mp hwc
    rw [← faceFunction_eq_vertexPoly_of_faceSupport_eq_singleton hfs]; exact h P
  · rcases mem_oneFaceWeights_or_singleton_faceSupport hf P with hmem | ⟨w, hfs⟩
    · rw [← faceFunction_toPrim]; exact h1 P.toPrim hmem
    · rw [faceFunction_eq_vertexPoly_of_faceSupport_eq_singleton hfs]
      exact h0 w ((isCompactVertex_def f w).mpr ⟨hf, P, hfs⟩)

/-- Equivalence of `IsSND` with strong non-degeneracy over all compact $1$-faces and compact
$0$-faces (vertices) of $\Gamma_f$. -/
theorem isSND_iff_compactFaces {f : MixedPolynomial} :
    IsSND f ↔ f ≠ 0 ∧ (∀ P ∈ oneFaceWeights f, IsFaceSND (faceFunction P f)) ∧
      ∀ w, IsCompactVertex f w → IsFaceSND (vertexPoly w f) := by
  refine ⟨fun h ↦ ⟨h.ne_zero, fun P _ ↦ h P, fun w hwc ↦ ?_⟩, fun ⟨hf, h1, h0⟩ P ↦ ?_⟩
  · obtain ⟨_, P, hfs⟩ := (isCompactVertex_def f w).mp hwc
    rw [← faceFunction_eq_vertexPoly_of_faceSupport_eq_singleton hfs]; exact h P
  · rcases mem_oneFaceWeights_or_singleton_faceSupport hf P with hmem | ⟨w, hfs⟩
    · rw [← faceFunction_toPrim]; exact h1 P.toPrim hmem
    · rw [faceFunction_eq_vertexPoly_of_faceSupport_eq_singleton hfs]
      exact h0 w ((isCompactVertex_def f w).mpr ⟨hf, P, hfs⟩)

/-- Inner Newton non-degeneracy (`IND`), including the single-vertex extension when $\Gamma_f$ has
no compact $1$-faces ($N = 0$). -/
def IsIND (f : MixedPolynomial) : Prop :=
  if hN : oneFaceWeights f ≠ [] then
    let P₁ := (oneFaceWeights f).head hN
    let Pₙ := (oneFaceWeights f).getLast hN
    (zeroSet (faceFunction P₁ f) ∩ singularSet (faceFunction P₁ f) ∩ {z : C2 | z 1 ≠ 0} = ∅ ∧
      zeroSet (faceFunction Pₙ f) ∩ singularSet (faceFunction Pₙ f) ∩ {z : C2 | z 0 ≠ 0} = ∅) ∧
      (∀ P ∈ oneFaceWeights f, IsFaceND (faceFunction P f)) ∧
      (∀ w, IsNonExtremeVertex f w → IsFaceND (vertexPoly w f))
  else
    zeroSet (newtonPrincipalPart f) ∩ singularSet (newtonPrincipalPart f) ∩ {z : C2 | z ≠ 0} = ∅

/-- Strong inner Newton non-degeneracy (`SIND`), including the single-vertex extension when
$\Gamma_f$ has no compact $1$-faces ($N = 0$). -/
def IsSIND (f : MixedPolynomial) : Prop :=
  if hN : oneFaceWeights f ≠ [] then
    let P₁ := (oneFaceWeights f).head hN
    let Pₙ := (oneFaceWeights f).getLast hN
    (singularSet (faceFunction P₁ f) ∩ {z : C2 | z 1 ≠ 0} = ∅ ∧
      singularSet (faceFunction Pₙ f) ∩ {z : C2 | z 0 ≠ 0} = ∅) ∧
      (∀ P ∈ oneFaceWeights f, IsFaceSND (faceFunction P f)) ∧
      (∀ w, IsNonExtremeVertex f w → IsFaceSND (vertexPoly w f))
  else
    singularSet (newtonPrincipalPart f) ∩ {z : C2 | z ≠ 0} = ∅

private theorem c2_ne_zero_iff {z : C2} : z ≠ 0 ↔ z 0 ≠ 0 ∨ z 1 ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun h hz ↦ ?_⟩
  · by_contra h0; push Not at h0; exact h (ext_C2 (by simp [h0.1]) (by simp [h0.2]))
  · rcases h with h0 | h1
    · exact h0 (by simp [hz])
    · exact h1 (by simp [hz])

/-- Unified weight-slope characterization of `IsIND` holding uniformly for both $N \ge 1$ and
$N = 0$. -/
theorem isIND_iff_effectiveWeights {f : MixedPolynomial} :
    IsIND f ↔
      zeroSet (faceFunction (firstWeight f) f) ∩
          singularSet (faceFunction (firstWeight f) f) ∩ {z : C2 | z 1 ≠ 0} = ∅ ∧
        zeroSet (faceFunction (lastWeight f) f) ∩
          singularSet (faceFunction (lastWeight f) f) ∩ {z : C2 | z 0 ≠ 0} = ∅ ∧
        ∀ P : WeightVec, (lastWeight f).slope ≤ P.slope → P.slope ≤ (firstWeight f).slope →
          IsFaceND (faceFunction P f) := by
  unfold IsIND
  split_ifs with hN
  · rw [← firstWeight_eq_head hN, ← lastWeight_eq_getLast hN]
    refine ⟨fun ⟨⟨hi1, hi2⟩, h1, h0⟩ ↦ ⟨hi1, hi2, fun P hlo hhi ↦ ?_⟩,
      fun ⟨hi1, hi2, hmid⟩ ↦ ⟨⟨hi1, hi2⟩, fun P hP ↦ ?_, fun w hw ↦ ?_⟩⟩
    · rcases faceFunction_of_slope_between hN hlo hhi with ⟨hmem, heq⟩ | ⟨w, hw, _, heq⟩
      · rw [heq]; exact h1 P.toPrim hmem
      · rw [heq]; exact h0 w hw
    · exact hmid P (lastWeight_slope_le_of_mem hP) (slope_le_firstWeight_of_mem hP)
    · obtain ⟨P, hlo, hhi, _, heq⟩ := exists_weightVec_of_isNonExtremeVertex hw
      rw [← heq]; exact hmid P hlo hhi
  · push Not at hN
    have hff (P : WeightVec) : faceFunction P f = newtonPrincipalPart f :=
      (faceFunction_eq_newtonPrincipalPart_of_oneFaceWeights_eq_nil hN P).1
    simp only [hff, isFaceND_def]
    set g := newtonPrincipalPart f
    simp only [Set.eq_empty_iff_forall_notMem, Set.mem_inter_iff, Set.mem_ofPred_eq,
      mem_torusC2_iff, c2_ne_zero_iff]
    exact ⟨fun h ↦ ⟨fun z ⟨hz, h1⟩ ↦ h z ⟨hz, Or.inr h1⟩, fun z ⟨hz, h0⟩ ↦ h z ⟨hz, Or.inl h0⟩,
        fun _ _ _ z ⟨hz, h0, _⟩ ↦ h z ⟨hz, Or.inl h0⟩⟩,
      fun ⟨h1, h0, _⟩ z ⟨hz, hor⟩ ↦ hor.elim (fun ha ↦ h0 z ⟨hz, ha⟩) (fun hb ↦ h1 z ⟨hz, hb⟩)⟩

/-- Unified weight-slope characterization of `IsSIND` holding uniformly for both $N \ge 1$ and
$N = 0$. -/
theorem isSIND_iff_effectiveWeights {f : MixedPolynomial} :
    IsSIND f ↔
      singularSet (faceFunction (firstWeight f) f) ∩ {z : C2 | z 1 ≠ 0} = ∅ ∧
        singularSet (faceFunction (lastWeight f) f) ∩ {z : C2 | z 0 ≠ 0} = ∅ ∧
        ∀ P : WeightVec, (lastWeight f).slope ≤ P.slope → P.slope ≤ (firstWeight f).slope →
          IsFaceSND (faceFunction P f) := by
  unfold IsSIND
  split_ifs with hN
  · rw [← firstWeight_eq_head hN, ← lastWeight_eq_getLast hN]
    refine ⟨fun ⟨⟨hi1, hi2⟩, h1, h0⟩ ↦ ⟨hi1, hi2, fun P hlo hhi ↦ ?_⟩,
      fun ⟨hi1, hi2, hmid⟩ ↦ ⟨⟨hi1, hi2⟩, fun P hP ↦ ?_, fun w hw ↦ ?_⟩⟩
    · rcases faceFunction_of_slope_between hN hlo hhi with ⟨hmem, heq⟩ | ⟨w, hw, _, heq⟩
      · rw [heq]; exact h1 P.toPrim hmem
      · rw [heq]; exact h0 w hw
    · exact hmid P (lastWeight_slope_le_of_mem hP) (slope_le_firstWeight_of_mem hP)
    · obtain ⟨P, hlo, hhi, _, heq⟩ := exists_weightVec_of_isNonExtremeVertex hw
      rw [← heq]; exact hmid P hlo hhi
  · push Not at hN
    have hff (P : WeightVec) : faceFunction P f = newtonPrincipalPart f :=
      (faceFunction_eq_newtonPrincipalPart_of_oneFaceWeights_eq_nil hN P).1
    simp only [hff, isFaceSND_def]
    set g := newtonPrincipalPart f
    simp only [Set.eq_empty_iff_forall_notMem, Set.mem_inter_iff, Set.mem_ofPred_eq,
      mem_torusC2_iff, c2_ne_zero_iff]
    exact ⟨fun h ↦ ⟨fun z ⟨hz, h1⟩ ↦ h z ⟨hz, Or.inr h1⟩, fun z ⟨hz, h0⟩ ↦ h z ⟨hz, Or.inl h0⟩,
        fun _ _ _ z ⟨hz, h0, _⟩ ↦ h z ⟨hz, Or.inl h0⟩⟩,
      fun ⟨h1, h0, _⟩ z ⟨hz, hor⟩ ↦ hor.elim (fun ha ↦ h0 z ⟨hz, ha⟩) (fun hb ↦ h1 z ⟨hz, hb⟩)⟩

theorem IsSIND.isIND {f : MixedPolynomial} (h : IsSIND f) : IsIND f := by
  obtain ⟨h1, h2, h3⟩ := isSIND_iff_effectiveWeights.mp h
  refine isIND_iff_effectiveWeights.mpr ⟨?_, ?_, fun P hlo hhi ↦ (h3 P hlo hhi).isFaceND⟩
  · rw [Set.eq_empty_iff_forall_notMem] at h1 ⊢
    exact fun z ⟨⟨_, hzS⟩, hz1⟩ ↦ h1 z ⟨hzS, hz1⟩
  · rw [Set.eq_empty_iff_forall_notMem] at h2 ⊢
    exact fun z ⟨⟨_, hzS⟩, hz0⟩ ↦ h2 z ⟨hzS, hz0⟩

theorem IsIND.ne_zero {f : MixedPolynomial} (h : IsIND f) : f ≠ 0 := by
  rintro rfl
  obtain ⟨h1, _, _⟩ := isIND_iff_effectiveWeights.mp h
  have hmem : mkC2 0 1 ∈ zeroSet (faceFunction (firstWeight 0) 0) ∩
      singularSet (faceFunction (firstWeight 0) 0) ∩ {z : C2 | z 1 ≠ 0} := by simp
  exact Set.eq_empty_iff_forall_notMem.mp h1 (mkC2 0 1) hmem

theorem IsSIND.ne_zero {f : MixedPolynomial} (h : IsSIND f) : f ≠ 0 := h.isIND.ne_zero

@[simp, grind =] theorem isIND_newtonPrincipalPart_iff {f : MixedPolynomial} :
    IsIND (newtonPrincipalPart f) ↔ IsIND f := by simp [isIND_iff_effectiveWeights]

@[simp, grind =] theorem isSIND_newtonPrincipalPart_iff {f : MixedPolynomial} :
    IsSIND (newtonPrincipalPart f) ↔ IsSIND f := by simp [isSIND_iff_effectiveWeights]

/-- Partial Newton non-degeneracy (`PND`) of a mixed polynomial $f$. -/
def IsPND (f : MixedPolynomial) : Prop :=
  ∀ P : WeightVec,
    ({z ∈ torusC2 | evalMixed (faceFunction P (restrictUZero (s1 f))) z = 0 ∧
        evalMixed (faceFunction P (restrictUZero (s2 f))) z = 0 ∧
        evalMixed (faceFunction P (restrictUZero (s3 f))) z = 0 ∧
        evalMixed (faceFunction P (restrictUZero f)) z = 0} = ∅ ∧
      {z ∈ torusC2 | evalMixed (faceFunction P (restrictVZero (s1 f))) z = 0 ∧
        evalMixed (faceFunction P (restrictVZero (s2 f))) z = 0 ∧
        evalMixed (faceFunction P (restrictVZero (s3 f))) z = 0 ∧
        evalMixed (faceFunction P (restrictVZero f)) z = 0} = ∅) ∧
      {z ∈ torusC2 | evalMixed (faceFunction P (s1 f)) z = 0 ∧
        evalMixed (faceFunction P (s2 f)) z = 0 ∧
        evalMixed (faceFunction P (s3 f)) z = 0 ∧
        evalMixed (faceFunction P f) z = 0} = ∅

/-- Strong partial Newton non-degeneracy (`SPND`) of a mixed polynomial $f$. -/
def IsSPND (f : MixedPolynomial) : Prop :=
  ∀ P : WeightVec,
    ({z ∈ torusC2 | evalMixed (faceFunction P (restrictUZero (s1 f))) z = 0 ∧
        evalMixed (faceFunction P (restrictUZero (s2 f))) z = 0 ∧
        evalMixed (faceFunction P (restrictUZero (s3 f))) z = 0} = ∅ ∧
      {z ∈ torusC2 | evalMixed (faceFunction P (restrictVZero (s1 f))) z = 0 ∧
        evalMixed (faceFunction P (restrictVZero (s2 f))) z = 0 ∧
        evalMixed (faceFunction P (restrictVZero (s3 f))) z = 0} = ∅) ∧
      {z ∈ torusC2 | evalMixed (faceFunction P (s1 f)) z = 0 ∧
        evalMixed (faceFunction P (s2 f)) z = 0 ∧
        evalMixed (faceFunction P (s3 f)) z = 0} = ∅

theorem isPND_def (f : MixedPolynomial) :
    IsPND f ↔ ∀ P : WeightVec,
      ({z ∈ torusC2 | evalMixed (faceFunction P (restrictUZero (s1 f))) z = 0 ∧
          evalMixed (faceFunction P (restrictUZero (s2 f))) z = 0 ∧
          evalMixed (faceFunction P (restrictUZero (s3 f))) z = 0 ∧
          evalMixed (faceFunction P (restrictUZero f)) z = 0} = ∅ ∧
        {z ∈ torusC2 | evalMixed (faceFunction P (restrictVZero (s1 f))) z = 0 ∧
          evalMixed (faceFunction P (restrictVZero (s2 f))) z = 0 ∧
          evalMixed (faceFunction P (restrictVZero (s3 f))) z = 0 ∧
          evalMixed (faceFunction P (restrictVZero f)) z = 0} = ∅) ∧
        {z ∈ torusC2 | evalMixed (faceFunction P (s1 f)) z = 0 ∧
          evalMixed (faceFunction P (s2 f)) z = 0 ∧
          evalMixed (faceFunction P (s3 f)) z = 0 ∧
          evalMixed (faceFunction P f) z = 0} = ∅ := by rfl

theorem isSPND_def (f : MixedPolynomial) :
    IsSPND f ↔ ∀ P : WeightVec,
      ({z ∈ torusC2 | evalMixed (faceFunction P (restrictUZero (s1 f))) z = 0 ∧
          evalMixed (faceFunction P (restrictUZero (s2 f))) z = 0 ∧
          evalMixed (faceFunction P (restrictUZero (s3 f))) z = 0} = ∅ ∧
        {z ∈ torusC2 | evalMixed (faceFunction P (restrictVZero (s1 f))) z = 0 ∧
          evalMixed (faceFunction P (restrictVZero (s2 f))) z = 0 ∧
          evalMixed (faceFunction P (restrictVZero (s3 f))) z = 0} = ∅) ∧
        {z ∈ torusC2 | evalMixed (faceFunction P (s1 f)) z = 0 ∧
          evalMixed (faceFunction P (s2 f)) z = 0 ∧
          evalMixed (faceFunction P (s3 f)) z = 0} = ∅ := by rfl

theorem IsSPND.isPND {f : MixedPolynomial} (h : IsSPND f) : IsPND f := by
  intro P
  obtain ⟨⟨hu, hv⟩, htor⟩ := h P
  rw [Set.eq_empty_iff_forall_notMem] at hu hv htor
  refine ⟨⟨Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzT, h1, h2, h3, _⟩ ↦ hu z ⟨hzT, h1, h2, h3⟩,
    Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzT, h1, h2, h3, _⟩ ↦ hv z ⟨hzT, h1, h2, h3⟩⟩,
    Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzT, h1, h2, h3, _⟩ ↦ htor z ⟨hzT, h1, h2, h3⟩⟩

theorem IsPND.ne_zero {f : MixedPolynomial} (h : IsPND f) : f ≠ 0 := by
  rintro rfl
  have htor := (h (mkWeightVec 1 1)).2
  have hmem : mkC2 1 1 ∈ {z ∈ torusC2 | evalMixed (faceFunction (mkWeightVec 1 1) (s1 0)) z = 0 ∧
      evalMixed (faceFunction (mkWeightVec 1 1) (s2 0)) z = 0 ∧
      evalMixed (faceFunction (mkWeightVec 1 1) (s3 0)) z = 0 ∧
      evalMixed (faceFunction (mkWeightVec 1 1) 0) z = 0} := by
    simp [s1_def, s2_def, s3_def]
  exact Set.eq_empty_iff_forall_notMem.mp htor (mkC2 1 1) hmem

theorem IsSPND.ne_zero {f : MixedPolynomial} (h : IsSPND f) : f ≠ 0 := h.isPND.ne_zero

/-! ### Forward implications: convenient `(S)ND` implies `(S)IND` -/

private theorem restrictUZero_faceFunction_firstWeight_of_isVConvenient {f : MixedPolynomial}
    (hv : IsVConvenient f) :
    restrictUZero (faceFunction (firstWeight f) f) = vertexPoly (extremeVertexLeft f) f := by
  obtain ⟨b, _, hb_mem⟩ := (isVConvenient_def f).mp hv
  have hf : f ≠ 0 := radialSupport_nonempty_iff.mp ⟨(0, b), hb_mem⟩
  have hwL1 : (extremeVertexLeft f).1 = 0 := by
    rcases extremeVertexLeft_le hb_mem with h | h <;> omega
  have hwL_fs := extremeVertexLeft_mem_faceSupport_firstWeight hf
  ext m; rw [coeff_restrictUZero, coeff_faceFunction, coeff_vertexPoly]
  by_cases hm : m ∈ f.support
  · by_cases h0 : m 0 = 0 ∧ m 1 = 0
    · have hm1 : (radialExp m).1 = 0 := by simp [h0.1, h0.2]
      have hiff : monomialRadialDeg (firstWeight f) m = minRadialDegNat (firstWeight f) f ↔
          radialExp m = extremeVertexLeft f := by
        rw [← (mem_faceSupport_iff.mp hwL_fs).2, monomialRadialDeg_def, radialWeight_def,
          radialWeight_def, hm1, hwL1, mul_zero, zero_add]
        have hp2 := (firstWeight f).hp2
        exact ⟨fun heq ↦ Prod.ext (hm1.trans hwL1.symm) (by nlinarith), fun heq ↦ by rw [heq]; simp⟩
      simp [h0, hiff]
    · have hne : radialExp m ≠ extremeVertexLeft f := fun heq ↦ h0 <| by
        have h1 : m 0 + m 1 = 0 := by simpa [radialExp_fst, hwL1] using congrArg Prod.fst heq
        omega
      simp [h0, hne]
  · have hc0 : f.coeff m = 0 := by rwa [MvPolynomial.mem_support_iff, not_not] at hm
    split_ifs <;> simp [hc0]

private theorem restrictVZero_faceFunction_lastWeight_of_isUConvenient {f : MixedPolynomial}
    (hu : IsUConvenient f) :
    restrictVZero (faceFunction (lastWeight f) f) = vertexPoly (extremeVertexRight f) f := by
  obtain ⟨a, _, ha_mem⟩ := (isUConvenient_def f).mp hu
  have hf : f ≠ 0 := radialSupport_nonempty_iff.mp ⟨(a, 0), ha_mem⟩
  have hwR2 : (extremeVertexRight f).2 = 0 := by
    rcases extremeVertexRight_le ha_mem with h | h <;> omega
  have hwR_fs := extremeVertexRight_mem_faceSupport_lastWeight hf
  ext m; rw [coeff_restrictVZero, coeff_faceFunction, coeff_vertexPoly]
  by_cases hm : m ∈ f.support
  · by_cases h0 : m 2 = 0 ∧ m 3 = 0
    · have hm2 : (radialExp m).2 = 0 := by simp [h0.1, h0.2]
      have hiff : monomialRadialDeg (lastWeight f) m = minRadialDegNat (lastWeight f) f ↔
          radialExp m = extremeVertexRight f := by
        rw [← (mem_faceSupport_iff.mp hwR_fs).2, monomialRadialDeg_def, radialWeight_def,
          radialWeight_def, hm2, hwR2, mul_zero, add_zero]
        have hp1 := (lastWeight f).hp1
        exact ⟨fun heq ↦ Prod.ext (by nlinarith) (hm2.trans hwR2.symm), fun heq ↦ by rw [heq]; simp⟩
      simp [h0, hiff]
    · have hne : radialExp m ≠ extremeVertexRight f := fun heq ↦ h0 <| by
        have h2 : m 2 + m 3 = 0 := by simpa [radialExp_snd, hwR2] using congrArg Prod.snd heq
        omega
      simp [h0, hne]
  · have hc0 : f.coeff m = 0 := by rwa [MvPolynomial.mem_support_iff, not_not] at hm
    split_ifs <;> simp [hc0]

private theorem mem_singularSet_restrictUZero_mkC2_one {g : MixedPolynomial} {z : C2}
    (hz0 : z 0 = 0) (hzS : z ∈ singularSet g) :
    mkC2 1 (z 1) ∈ singularSet (restrictUZero g) := by
  have hz_eq : mkC2 0 (z 1) = z := by rw [← hz0, mkC2_eta]
  have hs3 : evalMixed (s3 g) z = 0 := (mem_singularSet_iff.mp hzS).2.2
  rw [mem_singularSet_iff, evalMixed_s1, evalMixed_s2, evalMixed_s3]
  simp only [pderivU_restrictUZero, pderivUbar_restrictUZero, pderivV_restrictUZero,
    pderivVbar_restrictUZero, evalMixed_zero, evalMixed_restrictUZero, mkC2_one, hz_eq,
    zero_mul, map_zero, sub_self, norm_zero]
  rw [← evalMixed_s3 g z]; exact ⟨trivial, by simp, hs3⟩

private theorem mem_singularSet_restrictVZero_mkC2_one {g : MixedPolynomial} {z : C2}
    (hz1 : z 1 = 0) (hzS : z ∈ singularSet g) :
    mkC2 (z 0) 1 ∈ singularSet (restrictVZero g) := by
  have hz_eq : mkC2 (z 0) 0 = z := by rw [← hz1, mkC2_eta]
  have hs2 : evalMixed (s2 g) z = 0 := (mem_singularSet_iff.mp hzS).2.1
  rw [mem_singularSet_iff, evalMixed_s1, evalMixed_s2, evalMixed_s3]
  simp only [pderivV_restrictVZero, pderivVbar_restrictVZero, pderivU_restrictVZero,
    pderivUbar_restrictVZero, evalMixed_zero, evalMixed_restrictVZero, mkC2_zero, hz_eq,
    mul_zero, map_zero, sub_self, norm_zero]
  rw [← evalMixed_s2 g z]; exact ⟨trivial, hs2, by simp⟩

private theorem exists_torus_singular_of_firstWeight {f : MixedPolynomial} (hv : IsVConvenient f)
    {z : C2} (hzS : z ∈ singularSet (faceFunction (firstWeight f) f)) (hz1 : z 1 ≠ 0) :
    ∃ Q : WeightVec, ∃ z' ∈ torusC2, z' ∈ singularSet (faceFunction Q f) ∧
      (z ∈ zeroSet (faceFunction (firstWeight f) f) → z' ∈ zeroSet (faceFunction Q f)) := by
  by_cases hz0 : z 0 = 0
  · let Q := mkWeightVec ((firstWeight f).p1 + 1) (firstWeight f).p2
      (Nat.succ_pos _) (firstWeight f).hp2
    have hgt : (firstWeight f).slope < Q.slope := by
      rw [WeightVec.slope_lt_iff]; simp only [Q, mkWeightVec_p1, mkWeightVec_p2]
      have hp2 := (firstWeight f).hp2; nlinarith
    have hQ : faceFunction Q f = restrictUZero (faceFunction (firstWeight f) f) := by
      rw [faceFunction_eq_extremeVertexLeft_of_slope_gt hgt,
        restrictUZero_faceFunction_firstWeight_of_isVConvenient hv]
    refine ⟨Q, mkC2 1 (z 1), mkC2_mem_torusC2_iff.mpr ⟨one_ne_zero, hz1⟩,
      by rw [hQ]; exact mem_singularSet_restrictUZero_mkC2_one hz0 hzS, fun hzZ ↦ ?_⟩
    rw [mem_zeroSet_iff, hQ, evalMixed_restrictUZero, mkC2_one,
      show mkC2 0 (z 1) = z by rw [← hz0, mkC2_eta]]
    exact mem_zeroSet_iff.mp hzZ
  · exact ⟨firstWeight f, z, mem_torusC2_iff.mpr ⟨hz0, hz1⟩, hzS, id⟩

private theorem exists_torus_singular_of_lastWeight {f : MixedPolynomial} (hu : IsUConvenient f)
    {z : C2} (hzS : z ∈ singularSet (faceFunction (lastWeight f) f)) (hz0 : z 0 ≠ 0) :
    ∃ Q : WeightVec, ∃ z' ∈ torusC2, z' ∈ singularSet (faceFunction Q f) ∧
      (z ∈ zeroSet (faceFunction (lastWeight f) f) → z' ∈ zeroSet (faceFunction Q f)) := by
  by_cases hz1 : z 1 = 0
  · let Q := mkWeightVec (lastWeight f).p1 ((lastWeight f).p2 + 1)
      (lastWeight f).hp1 (Nat.succ_pos _)
    have hlt : Q.slope < (lastWeight f).slope := by
      rw [WeightVec.slope_lt_iff]; simp only [Q, mkWeightVec_p1, mkWeightVec_p2]
      have hp1 := (lastWeight f).hp1; nlinarith
    have hQ : faceFunction Q f = restrictVZero (faceFunction (lastWeight f) f) := by
      rw [faceFunction_eq_extremeVertexRight_of_slope_lt hlt,
        restrictVZero_faceFunction_lastWeight_of_isUConvenient hu]
    refine ⟨Q, mkC2 (z 0) 1, mkC2_mem_torusC2_iff.mpr ⟨hz0, one_ne_zero⟩,
      by rw [hQ]; exact mem_singularSet_restrictVZero_mkC2_one hz1 hzS, fun hzZ ↦ ?_⟩
    rw [mem_zeroSet_iff, hQ, evalMixed_restrictVZero, mkC2_zero,
      show mkC2 (z 0) 0 = z by rw [← hz1, mkC2_eta]]
    exact mem_zeroSet_iff.mp hzZ
  · exact ⟨lastWeight f, z, mem_torusC2_iff.mpr ⟨hz0, hz1⟩, hzS, id⟩

/-- Every convenient Newton non-degenerate mixed polynomial is inner Newton non-degenerate. -/
theorem IsConvenient.isIND_of_isND {f : MixedPolynomial} (hc : IsConvenient f) (hnd : IsND f) :
    IsIND f := by
  obtain ⟨hu, hv⟩ := (isConvenient_def f).mp hc
  refine isIND_iff_effectiveWeights.mpr ⟨?_, ?_, fun P _ _ ↦ hnd P⟩
  · rw [Set.eq_empty_iff_forall_notMem]; intro z ⟨⟨hzZ, hzS⟩, hz1⟩
    obtain ⟨Q, z', hz'T, hz'S, hz'Z⟩ := exists_torus_singular_of_firstWeight hv hzS hz1
    exact Set.eq_empty_iff_forall_notMem.mp ((isFaceND_def _).mp (hnd Q)) z'
      ⟨⟨hz'Z hzZ, hz'S⟩, hz'T⟩
  · rw [Set.eq_empty_iff_forall_notMem]; intro z ⟨⟨hzZ, hzS⟩, hz0⟩
    obtain ⟨Q, z', hz'T, hz'S, hz'Z⟩ := exists_torus_singular_of_lastWeight hu hzS hz0
    exact Set.eq_empty_iff_forall_notMem.mp ((isFaceND_def _).mp (hnd Q)) z'
      ⟨⟨hz'Z hzZ, hz'S⟩, hz'T⟩

/-- Every convenient strongly Newton non-degenerate mixed polynomial is strongly inner Newton
non-degenerate. -/
theorem IsConvenient.isSIND_of_isSND {f : MixedPolynomial} (hc : IsConvenient f) (hsnd : IsSND f) :
    IsSIND f := by
  obtain ⟨hu, hv⟩ := (isConvenient_def f).mp hc
  refine isSIND_iff_effectiveWeights.mpr ⟨?_, ?_, fun P _ _ ↦ hsnd P⟩
  · rw [Set.eq_empty_iff_forall_notMem]; intro z ⟨hzS, hz1⟩
    obtain ⟨Q, z', hz'T, hz'S, _⟩ := exists_torus_singular_of_firstWeight hv hzS hz1
    exact Set.eq_empty_iff_forall_notMem.mp ((isFaceSND_def _).mp (hsnd Q)) z' ⟨hz'S, hz'T⟩
  · rw [Set.eq_empty_iff_forall_notMem]; intro z ⟨hzS, hz0⟩
    obtain ⟨Q, z', hz'T, hz'S, _⟩ := exists_torus_singular_of_lastWeight hu hzS hz0
    exact Set.eq_empty_iff_forall_notMem.mp ((isFaceSND_def _).mp (hsnd Q)) z' ⟨hz'S, hz'T⟩

/-! ### Non-vacuity benchmark -/

/-- Joint non-vacuity witness: the holomorphic Morse polynomial $f(u, v) = u^2 + v^2$ is
convenient and satisfies `IsSND`, `IsND`, `IsSIND`, `IsIND`, `IsSPND`, and `IsPND`. -/
theorem nondegeneracy_varU_sq_add_varV_sq :
    IsConvenient (varU ^ 2 + varV ^ 2) ∧ IsSND (varU ^ 2 + varV ^ 2) ∧
      IsND (varU ^ 2 + varV ^ 2) ∧ IsSIND (varU ^ 2 + varV ^ 2) ∧
      IsIND (varU ^ 2 + varV ^ 2) ∧ IsSPND (varU ^ 2 + varV ^ 2) ∧
      IsPND (varU ^ 2 + varV ^ 2) := by
  set f : MixedPolynomial := varU ^ 2 + varV ^ 2
  have hu1 : varU = MvPolynomial.monomial (Finsupp.single 0 1) (1 : ℂ) := by
    rw [varU_def, ← pow_one (MvPolynomial.X 0), MvPolynomial.X_pow_eq_monomial]
  have hv1 : varV = MvPolynomial.monomial (Finsupp.single 2 1) (1 : ℂ) := by
    rw [varV_def, ← pow_one (MvPolynomial.X 2), MvPolynomial.X_pow_eq_monomial]
  have hu_eq : varU ^ 2 = MvPolynomial.monomial (Finsupp.single 0 2) (1 : ℂ) := by
    rw [varU_def, MvPolynomial.X_pow_eq_monomial]
  have hv_eq : varV ^ 2 = MvPolynomial.monomial (Finsupp.single 2 2) (1 : ℂ) := by
    rw [varV_def, MvPolynomial.X_pow_eq_monomial]
  have hre_u1 : radialExp (Finsupp.single 0 1) = (1, 0) := by ext <;> simp
  have hre_v1 : radialExp (Finsupp.single 2 1) = (0, 1) := by ext <;> simp
  have hre_u2 : radialExp (Finsupp.single 0 2) = (2, 0) := by ext <;> simp
  have hre_v2 : radialExp (Finsupp.single 2 2) = (0, 2) := by ext <;> simp
  have hne02 : Finsupp.single (0 : Fin 4) 2 ≠ Finsupp.single 2 2 := fun h ↦ by
    simpa using Finsupp.ext_iff.mp h 0
  have hconv : IsConvenient f := by
    rw [isConvenient_def, isUConvenient_def, isVConvenient_def]
    refine ⟨⟨2, by decide, mem_radialSupport_iff.mpr ⟨Finsupp.single 0 2, ?_, hre_u2⟩⟩,
      ⟨2, by decide, mem_radialSupport_iff.mpr ⟨Finsupp.single 2 2, ?_, hre_v2⟩⟩⟩
    · rw [MvPolynomial.mem_support_iff, show f.coeff (Finsupp.single 0 2) =
        (varU ^ 2).coeff (Finsupp.single 0 2) + (varV ^ 2).coeff (Finsupp.single 0 2) from rfl,
        hu_eq, hv_eq, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      simp only [↓reduceIte, hne02.symm, add_zero]; exact one_ne_zero
    · rw [MvPolynomial.mem_support_iff, show f.coeff (Finsupp.single 2 2) =
        (varU ^ 2).coeff (Finsupp.single 2 2) + (varV ^ 2).coeff (Finsupp.single 2 2) from rfl,
        hu_eq, hv_eq, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      simp only [↓reduceIte, hne02, zero_add]; exact one_ne_zero
  have hvpoly_u : vertexPoly (1, 0) varU = varU := by
    ext m; rw [coeff_vertexPoly, hu1, MvPolynomial.coeff_monomial]
    by_cases hm : m = Finsupp.single 0 1; · subst hm; simp [hre_u1]
    · simp only [Ne.symm hm, ↓reduceIte, ite_self]
  have hvpoly_v : vertexPoly (0, 1) varV = varV := by
    ext m; rw [coeff_vertexPoly, hv1, MvPolynomial.coeff_monomial]
    by_cases hm : m = Finsupp.single 2 1; · subst hm; simp [hre_v1]
    · simp only [Ne.symm hm, ↓reduceIte, ite_self]
  have hff_uu (P : WeightVec) : faceFunction P varU = varU := by
    conv_lhs => rw [← hvpoly_u]; rw [faceFunction_vertexPoly, hvpoly_u]
  have hff_vv (P : WeightVec) : faceFunction P varV = varV := by
    conv_lhs => rw [← hvpoly_v]; rw [faceFunction_vertexPoly, hvpoly_v]
  have hdeg_uu (P : WeightVec) : minRadialDeg P varU = (P.p1 : WithTop ℕ) := by
    have hsupp : radialSupport varU = {(1, 0)} := by
      rw [radialSupport_def, hu1, MvPolynomial.support_monomial]; simp [hre_u1]
    rw [minRadialDeg_def, hsupp, Finset.inf_singleton, radialWeight_def]; simp
  have hdeg_vv (P : WeightVec) : minRadialDeg P varV = (P.p2 : WithTop ℕ) := by
    have hsupp : radialSupport varV = {(0, 1)} := by
      rw [radialSupport_def, hv1, MvPolynomial.support_monomial]; simp [hre_v1]
    rw [minRadialDeg_def, hsupp, Finset.inf_singleton, radialWeight_def]; simp
  have hsnd : IsSND f := by
    intro P; rw [isFaceSND_def, Set.eq_empty_iff_forall_notMem]; intro z ⟨hzS, hzT⟩
    obtain ⟨hz0, hz1⟩ := mem_torusC2_iff.mp hzT
    have hff_u : faceFunction P (varU ^ 2) = varU ^ 2 := by simp [sq, hff_uu]
    have hff_v : faceFunction P (varV ^ 2) = varV ^ 2 := by simp [sq, hff_vv]
    have hdeg_u : minRadialDeg P (varU ^ 2) = ((P.p1 + P.p1 : ℕ) : WithTop ℕ) := by
      rw [sq, minRadialDeg_mul, hdeg_uu, Nat.cast_add]
    have hdeg_v : minRadialDeg P (varV ^ 2) = ((P.p2 + P.p2 : ℕ) : WithTop ℕ) := by
      rw [sq, minRadialDeg_mul, hdeg_vv, Nat.cast_add]
    rcases lt_trichotomy P.p1 P.p2 with hlt | heq | hgt
    · have hdeg_lt : minRadialDeg P (varU ^ 2) < minRadialDeg P (varV ^ 2) := by
        rw [hdeg_u, hdeg_v]; exact_mod_cast (by omega : P.p1 + P.p1 < P.p2 + P.p2)
      rw [show f = varU ^ 2 + varV ^ 2 from rfl, faceFunction_add_of_lt hdeg_lt, hff_u] at hzS
      have hs2 := (mem_singularSet_iff_norm_sq.mp hzS).2.1; simp [sq, hz0] at hs2
    · have hdeg_eq : minRadialDeg P (varU ^ 2) = minRadialDeg P (varV ^ 2) := by
        rw [hdeg_u, hdeg_v, heq]
      have hne_sum : faceFunction P (varU ^ 2) + faceFunction P (varV ^ 2) ≠ 0 := by
        rw [hff_u, hff_v]; intro h0
        have he := congrArg (fun g ↦ evalMixed g (mkC2 1 0)) h0; simp at he
      rw [show f = varU ^ 2 + varV ^ 2 from rfl, faceFunction_add_of_eq hdeg_eq hne_sum,
        hff_u, hff_v] at hzS
      have hs2 := (mem_singularSet_iff_norm_sq.mp hzS).2.1; simp [sq, hz0] at hs2
    · have hdeg_gt : minRadialDeg P (varV ^ 2) < minRadialDeg P (varU ^ 2) := by
        rw [hdeg_u, hdeg_v]; exact_mod_cast (by omega : P.p2 + P.p2 < P.p1 + P.p1)
      rw [show f = varU ^ 2 + varV ^ 2 from rfl, faceFunction_add_of_gt hdeg_gt, hff_v] at hzS
      have hs3 := (mem_singularSet_iff_norm_sq.mp hzS).2.2; simp [sq, hz1] at hs3
  have hsind : IsSIND f := hconv.isSIND_of_isSND hsnd
  have hs2_eq : s2 f = MvPolynomial.C 4 * (varU * varUbar) := by
    apply evalMixed_injective; funext z; simp [f, s2_def, sq]; ring
  have hs3_eq : s3 f = MvPolynomial.C 4 * (varV * varVbar) := by
    apply evalMixed_injective; funext z; simp [f, s3_def, sq]; ring
  have hspnd : IsSPND f := by
    intro P
    have hff_ub : faceFunction P varUbar = varUbar := by
      rw [← conjMixed_varU, faceFunction_conjMixed, hff_uu, conjMixed_varU]
    have hff_vb : faceFunction P varVbar = varVbar := by
      rw [← conjMixed_varV, faceFunction_conjMixed, hff_vv, conjMixed_varV]
    have hs2_P : faceFunction P (s2 f) = MvPolynomial.C 4 * (varU * varUbar) := by
      rw [hs2_eq, faceFunction_C_mul, faceFunction_mul, hff_uu, hff_ub]
    have hs3_u0 : faceFunction P (restrictUZero (s3 f)) = MvPolynomial.C 4 * (varV * varVbar) := by
      have hru : restrictUZero (s3 f) = MvPolynomial.C 4 * (varV * varVbar) := by rw [hs3_eq]; simp
      rw [hru, faceFunction_C_mul, faceFunction_mul, hff_vv, hff_vb]
    have hs2_v0 : faceFunction P (restrictVZero (s2 f)) = MvPolynomial.C 4 * (varU * varUbar) := by
      have hrv : restrictVZero (s2 f) = MvPolynomial.C 4 * (varU * varUbar) := by rw [hs2_eq]; simp
      rw [hrv, faceFunction_C_mul, faceFunction_mul, hff_uu, hff_ub]
    refine ⟨⟨Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzT, _, _, h3⟩ ↦ ?_,
        Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzT, _, h2, _⟩ ↦ ?_⟩,
      Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzT, _, h2, _⟩ ↦ ?_⟩
    · rw [hs3_u0] at h3; simp [(mem_torusC2_iff.mp hzT).2] at h3
    · rw [hs2_v0] at h2; simp [(mem_torusC2_iff.mp hzT).1] at h2
    · rw [hs2_P] at h2; simp [(mem_torusC2_iff.mp hzT).1] at h2
  exact ⟨hconv, hsnd, hsnd.isND, hsind, hsind.isIND, hspnd, hspnd.isPND⟩

end Papers.arxiv_2306_02905
