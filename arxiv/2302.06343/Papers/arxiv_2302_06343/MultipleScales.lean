module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Jelbart, Christian Kuehn, "A Formal
   Geometric Blow-up Method for Pattern Forming Systems", arXiv:2302.06343 (v1),
   https://arxiv.org/abs/2302.06343. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2302_06343.BlowUp

import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Multiple-Scales Differential Operators, Formal Power Series, and Matching Hierarchy

Formalization of Section 4.2 and Appendix A of Samuel Jelbart and Christian Kuehn, *A Formal
Geometric
Blow-up Method for Pattern Forming Systems* (`arXiv:2302.06343v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_06343.liftMultiIndex`, `multiScaleMonomialOp`, `multiScaleDiffOp`,
  `multiScaleDiffOpComplex`: multi-scale spatial partial derivative operators on
  `TauCeti.CoordinateSpace n` and `TauCeti.CoordinateSpace p`.
- `Papers.arxiv_2302_06343.coeff_prod_binomialSeries`, `multiScaleOpSeries`,
  `multiIndexDeriv_comp_twoScale`, `apply_comp_twoScale_self`: formal `PowerSeries` binomial and
  Cauchy product identities and analytical two-scale chain rule.
- `Papers.arxiv_2302_06343.multiScaleMonomialOp_const_fast`, `diagLaplacianOp`,
  `multiScaleDiffOp_dim_one`: fast-independent, diagonal Laplacian, and 1D specializations.
- `Papers.arxiv_2302_06343.matchingLHS`, `matchingRHS`, `SolvesMatchingEqn`,
  `desingularizedRHS`, `blownUpTruncatedRHS`, `tendsto_blownUpTruncatedResidual_nhdsWithin_zero`:
  recursive matching hierarchy, singular-power cancellation, and `r → 0` (`𝓝[≠] 0`) limit.

## Source correspondence

- `\eqref{eq:partial_derivatives}` (`arXiv_version.tex` L1186--1196), `\eqref{eq:D_replacement}`
  (L2373--2377): `multiIndexDeriv_comp_twoScale`, `apply_comp_twoScale`, `apply_comp_twoScale_self`
- `\eqref{eq:psi_series}` (L1207--1209), `\label{lem:L}` (L1229--1263), `\eqref{eq:mathcal_Lj}`
  (L1233--1235), `\eqref{eq:Calphak}` (L1247--1255), `\eqref{eq:Lj_psij}` (L1259--1262),
  `\label{app:proof_of_lemma_L}` (L2368--2436): `liftMultiIndex`, `multiScaleMonomialOp`,
  `multiScaleDiffOp`, `multiScaleDiffOpComplex`, `coeff_prod_binomialSeries`, `multiScaleOpSeries`,
  `coeff_sum_multiScaleOpSeries_mul_X_pow`, `multiScaleMonomialOp_const_fast`, `diagLaplacianOp`,
  `multiScaleDiffOp_dim_one`.
- `\eqref{eq:matching_eqn}`--`\eqref{eq:psi_r0}` (L1283--1313): `TwoScaleField`, `matchingLHS`,
  `matchingRHS`, `SolvesMatchingEqn`, `desingularizedRHS`, `matchingEqn_beta_iff_desingularized`,
  `blownUpTruncatedRHS`, `blownUpTruncatedRHS_eq_of_solvesMatching`,
  `tendsto_blownUpTruncatedRHS_nhdsWithin_zero`, `tendsto_blownUpTruncatedResidual_nhdsWithin_zero`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_06343

open Finset TauCeti
open scoped ContDiff Topology

section MultiScaleOperators
variable {n m N p : ℕ} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Spatial two-scale profile `(x, xbar) ↦ A` on `CoordinateSpace n` and `CoordinateSpace p`. -/
abbrev TwoScaleProfile (n p : ℕ) (A : Type*) := CoordinateSpace n → CoordinateSpace p → A

/-- Zero-extends a slow-coordinate multi-index `q : MultiIndex p` to `MultiIndex n`. -/
def liftMultiIndex (n : ℕ) {p : ℕ} (q : MultiIndex p) : MultiIndex n :=
  fun i ↦ if h : i.1 < p then q ⟨i.1, h⟩ else 0

section LiftProps
variable (hp : p ≤ n) (q q₁ q₂ : MultiIndex p)
theorem liftMultiIndex_apply (i : Fin n) :
    liftMultiIndex n q i = if h : i.1 < p then q ⟨i.1, h⟩ else 0 := rfl
@[simp, grind =] theorem liftMultiIndex_castLE (k : Fin p) :
    liftMultiIndex n q (Fin.castLE hp k) = q k := by simp [liftMultiIndex, k.2]
theorem liftMultiIndex_of_ge {i : Fin n} (hi : p ≤ i.1) : liftMultiIndex n q i = 0 :=
  dite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hi)
theorem liftMultiIndex_injective (hp : p ≤ n) : Function.Injective (liftMultiIndex n (p := p)) :=
  fun _ _ h ↦ funext fun k ↦ by simpa using congrFun h (Fin.castLE hp k)
@[simp] theorem liftMultiIndex_add :
    liftMultiIndex n (q₁ + q₂) = liftMultiIndex n q₁ + liftMultiIndex n q₂ := by
  ext i; by_cases hi : i.1 < p <;> simp [liftMultiIndex, hi]
theorem liftMultiIndex_single (k : Fin p) (c : ℕ) :
    liftMultiIndex n (Pi.single k c) = Pi.single (Fin.castLE hp k) c := by
  ext i; by_cases hi : i.1 < p
  · simp [liftMultiIndex, hi, Pi.single_apply,
      show ((⟨i.1, hi⟩ : Fin p) = k ↔ i = Fin.castLE hp k) by simp [Fin.ext_iff]]
  · simp [liftMultiIndex, hi, show i ≠ Fin.castLE hp k from fun h ↦ hi (h ▸ k.2)]
theorem degree_liftMultiIndex (hp : p ≤ n) (q : MultiIndex p) :
    (liftMultiIndex n q).degree = q.degree := by
  rw [MultiIndex.degree_def, MultiIndex.degree_def,
    ← sum_subset (subset_univ (univ.map (Fin.castLEEmb hp)))]; · simp
  intro i _ hi; rw [Finset.mem_map] at hi
  exact liftMultiIndex_of_ge q (le_of_not_gt fun hlt ↦ hi ⟨⟨i.1, hlt⟩, mem_univ _, Fin.ext rfl⟩)
theorem liftMultiIndex_le_iff (α : MultiIndex n) :
    liftMultiIndex n q ≤ α ↔ ∀ k : Fin p, q k ≤ α (Fin.castLE hp k) := by
  refine ⟨fun h k ↦ by simpa using h (Fin.castLE hp k), fun h i ↦ ?_⟩
  by_cases hi : i.1 < p
  · simpa [liftMultiIndex, hi] using h ⟨i.1, hi⟩
  · simp [liftMultiIndex, hi]
end LiftProps

private lemma degree_le_of_le {d : ℕ} {ρ σ : MultiIndex d} (h : ρ ≤ σ) : ρ.degree ≤ σ.degree := by
  rw [MultiIndex.degree_def, MultiIndex.degree_def]; exact sum_le_sum fun i _ ↦ h i

/-- Order-`l` multi-scale monomial differential operator on `TwoScaleProfile n p A`. -/
noncomputable def multiScaleMonomialOp (hp : p ≤ n) (α : MultiIndex n) (l : ℕ)
    (Ψ : TwoScaleProfile n p A) (x : CoordinateSpace n) (xbar : CoordinateSpace p) : A :=
  ∑ q ∈ (MultiIndex.iicFinset fun k : Fin p ↦ α (Fin.castLE hp k)).filter (fun q ↦ q.degree = l),
    (∏ k : Fin p, ((α (Fin.castLE hp k)).choose (q k) : ℝ)) •
      multiIndexDeriv (α - liftMultiIndex n q) (fun y ↦ multiIndexDeriv q (Ψ y) xbar) x

theorem multiScaleMonomialOp_def (hp : p ≤ n) (α : MultiIndex n) (l : ℕ)
    (Ψ : TwoScaleProfile n p A) (x : CoordinateSpace n) (xbar : CoordinateSpace p) :
    multiScaleMonomialOp hp α l Ψ x xbar =
      ∑ q ∈ (MultiIndex.iicFinset fun k : Fin p ↦ α (Fin.castLE hp k)).filter (·.degree = l),
        (∏ k : Fin p, ((α (Fin.castLE hp k)).choose (q k) : ℝ)) •
          multiIndexDeriv (α - liftMultiIndex n q) (fun y ↦ multiIndexDeriv q (Ψ y) xbar) x := rfl

@[simp, grind =] theorem multiScaleMonomialOp_zero (hp : p ≤ n) (α : MultiIndex n)
    (Ψ : TwoScaleProfile n p A) (x : CoordinateSpace n) (xbar : CoordinateSpace p) :
    multiScaleMonomialOp hp α 0 Ψ x xbar = multiIndexDeriv α (fun y ↦ Ψ y xbar) x := by
  have hfin : ((MultiIndex.iicFinset fun k : Fin p ↦ α (Fin.castLE hp k)).filter
      fun q ↦ q.degree = 0) = {0} := by
    ext q; simp only [mem_filter, MultiIndex.mem_iicFinset_iff, MultiIndex.le_iff,
      MultiIndex.degree_eq_zero_iff, mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ ↦ h ▸ Nat.zero_le _, h⟩⟩
  rw [multiScaleMonomialOp_def, hfin, sum_singleton,
    show α - liftMultiIndex n (0 : MultiIndex p) = α by ext; simp [liftMultiIndex]]; simp

theorem multiScaleMonomialOp_eq_zero_of_gt (hp : p ≤ n) {α : MultiIndex n} {l : ℕ}
    (hl : α.degree < l) (Ψ : TwoScaleProfile n p A) (x : CoordinateSpace n)
    (xbar : CoordinateSpace p) : multiScaleMonomialOp hp α l Ψ x xbar = 0 := by
  rw [multiScaleMonomialOp_def]; refine sum_eq_zero fun q hq ↦ ?_
  simp only [mem_filter, MultiIndex.mem_iicFinset_iff, MultiIndex.le_iff] at hq
  exact ((not_le.mpr hl) (hq.2 ▸ degree_liftMultiIndex hp q ▸
    degree_le_of_le ((liftMultiIndex_le_iff hp q α).mpr hq.1))).elim

@[simp] theorem multiScaleMonomialOp_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 A]
    [SMulCommClass ℝ 𝕜 A] (hp : p ≤ n) (α : MultiIndex n) (l : ℕ) (c : 𝕜)
    (Ψ : TwoScaleProfile n p A) (x : CoordinateSpace n) (xbar : CoordinateSpace p) :
    multiScaleMonomialOp hp α l (c • Ψ) x xbar = c • multiScaleMonomialOp hp α l Ψ x xbar := by
  rw [multiScaleMonomialOp_def, multiScaleMonomialOp_def, smul_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [show (fun y ↦ multiIndexDeriv q ((c • Ψ) y) xbar) = c • fun y ↦ multiIndexDeriv q (Ψ y) xbar
      from funext fun _ ↦ by simp [Pi.smul_apply, multiIndexDeriv_smul_fun],
    multiIndexDeriv_smul_fun, Pi.smul_apply, smul_comm]

private lemma multiScaleMonomialOp_comp_left {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (T : A →L[ℝ] B) (hp : p ≤ n) (α : MultiIndex n) (l : ℕ) {Ψ : TwoScaleProfile n p A}
    (hΨ : ContDiff ℝ α.degree (Function.uncurry Ψ)) (x : CoordinateSpace n)
    (xbar : CoordinateSpace p) : multiScaleMonomialOp hp α l (fun y yb ↦ T (Ψ y yb)) x xbar =
      T (multiScaleMonomialOp hp α l Ψ x xbar) := by
  rw [multiScaleMonomialOp_def, multiScaleMonomialOp_def, map_sum]
  refine sum_congr rfl fun q hq ↦ ?_
  have hle := (liftMultiIndex_le_iff hp q α).mpr
    (MultiIndex.mem_iicFinset_iff.mp (mem_filter.mp hq).1)
  have hqle : q.degree ≤ α.degree := degree_liftMultiIndex hp q ▸ degree_le_of_le hle
  have hdeg : ((α - liftMultiIndex n q).degree : WithTop ℕ∞) + (q.degree : WithTop ℕ∞) ≤
      (α.degree : WithTop ℕ∞) := by
    exact_mod_cast (by rw [MultiIndex.degree_sub hle, degree_liftMultiIndex hp]; omega :
      (α - liftMultiIndex n q).degree + q.degree ≤ α.degree)
  have hs (y : CoordinateSpace n) : ContDiff ℝ q.degree (Ψ y) :=
    (hΨ.comp (contDiff_const.prodMk contDiff_id)).of_le (by exact_mod_cast hqle)
  have hf : ContDiff ℝ (α - liftMultiIndex n q).degree (fun y ↦ multiIndexDeriv q (Ψ y) xbar) := by
    have hj : ContDiff ℝ (α - liftMultiIndex n q).degree
        (fun pair : CoordinateSpace n × CoordinateSpace p ↦ multiIndexDeriv q (Ψ pair.1) pair.2) :=
      by simpa only [multiIndexDeriv_def, Function.uncurry] using
        hΨ.coordinateDeriv_snd_of_le (multiIndexCoordList q)
          (by simpa [length_multiIndexCoordList] using hdeg)
    exact hj.comp (contDiff_id.prodMk contDiff_const)
  rw [show (fun y ↦ multiIndexDeriv q (fun yb ↦ T (Ψ y yb)) xbar) =
      T ∘ fun y ↦ multiIndexDeriv q (Ψ y) xbar from
      funext fun y ↦ multiIndexDeriv_comp_left T q (hs y) xbar,
    multiIndexDeriv_comp_left T _ hf x, map_smul]

theorem multiScaleMonomialOp_add (hp : p ≤ n) (α : MultiIndex n) (l : ℕ)
    {Ψ₁ Ψ₂ : TwoScaleProfile n p A} (hΨ₁ : ContDiff ℝ α.degree (Function.uncurry Ψ₁))
    (hΨ₂ : ContDiff ℝ α.degree (Function.uncurry Ψ₂)) (x : CoordinateSpace n)
    (xbar : CoordinateSpace p) : multiScaleMonomialOp hp α l (Ψ₁ + Ψ₂) x xbar =
      multiScaleMonomialOp hp α l Ψ₁ x xbar + multiScaleMonomialOp hp α l Ψ₂ x xbar := by
  have hP : ContDiff ℝ α.degree (Function.uncurry fun y yb ↦ (Ψ₁ y yb, Ψ₂ y yb)) :=
    hΨ₁.prodMk hΨ₂
  rw [show Ψ₁ + Ψ₂ = fun y yb ↦ (ContinuousLinearMap.fst ℝ A A + ContinuousLinearMap.snd ℝ A A)
      (Ψ₁ y yb, Ψ₂ y yb) from rfl, multiScaleMonomialOp_comp_left _ hp α l hP, add_apply,
    ← multiScaleMonomialOp_comp_left (ContinuousLinearMap.fst ℝ A A) hp α l hP,
    ← multiScaleMonomialOp_comp_left (ContinuousLinearMap.snd ℝ A A) hp α l hP]; rfl

/-- Real order-`l` multi-scale diagonal differential operator associated to `L`. -/
noncomputable def multiScaleDiffOp (L : LinearDiffOp n m N) (hp : p ≤ n) (l : ℕ)
    (Ψ : TwoScaleProfile n p (Fin N → ℝ)) (x : CoordinateSpace n) (xbar : CoordinateSpace p) :
    Fin N → ℝ := fun j ↦ ∑ α ∈ multiIndexDegreeLeFinset n m,
      L.coeffs j α x * multiScaleMonomialOp hp α l (fun y yb ↦ Ψ y yb j) x xbar

/-- Complex order-`l` multi-scale diagonal differential operator associated to `L` on `ℂ^N`. -/
noncomputable def multiScaleDiffOpComplex (L : LinearDiffOp n m N) (hp : p ≤ n) (l : ℕ)
    (Ψ : TwoScaleProfile n p (Fin N → ℂ)) (x : CoordinateSpace n) (xbar : CoordinateSpace p) :
    Fin N → ℂ := fun j ↦ ∑ α ∈ multiIndexDegreeLeFinset n m,
      (L.coeffs j α x : ℂ) * multiScaleMonomialOp hp α l (fun y yb ↦ Ψ y yb j) x xbar

private lemma sum_monomialOp_add {𝕜 : Type*} [NormedField 𝕜] [NormedSpace ℝ 𝕜] (m : ℕ)
    (c : Fin N → MultiIndex n → CoordinateSpace n → 𝕜) (hp : p ≤ n) (l : ℕ)
    {Ψ₁ Ψ₂ : TwoScaleProfile n p (Fin N → 𝕜)} (hΨ₁ : ContDiff ℝ m (Function.uncurry Ψ₁))
    (hΨ₂ : ContDiff ℝ m (Function.uncurry Ψ₂)) (x : CoordinateSpace n)
    (xbar : CoordinateSpace p) (j : Fin N) :
    (∑ α ∈ multiIndexDegreeLeFinset n m,
      c j α x * multiScaleMonomialOp hp α l (fun y yb ↦ (Ψ₁ + Ψ₂) y yb j) x xbar) =
    (∑ α ∈ multiIndexDegreeLeFinset n m,
      c j α x * multiScaleMonomialOp hp α l (fun y yb ↦ Ψ₁ y yb j) x xbar) +
    ∑ α ∈ multiIndexDegreeLeFinset n m,
      c j α x * multiScaleMonomialOp hp α l (fun y yb ↦ Ψ₂ y yb j) x xbar := by
  rw [← sum_add_distrib]; refine sum_congr rfl fun α hα ↦ ?_
  have hc {Ψ : TwoScaleProfile n p (Fin N → 𝕜)} (h : ContDiff ℝ m (Function.uncurry Ψ)) :
      ContDiff ℝ α.degree (Function.uncurry fun y yb ↦ Ψ y yb j) :=
    (contDiff_pi.mp h j).of_le (by exact_mod_cast mem_multiIndexDegreeLeFinset.mp hα)
  rw [show (fun y yb ↦ (Ψ₁ + Ψ₂) y yb j) = (fun y yb ↦ Ψ₁ y yb j) + fun y yb ↦ Ψ₂ y yb j from rfl,
    multiScaleMonomialOp_add hp α l (hc hΨ₁) (hc hΨ₂), mul_add]

section DiffOpProps
variable (L : LinearDiffOp n m N) (hp : p ≤ n)
theorem multiScaleDiffOp_def (l : ℕ) (Ψ : TwoScaleProfile n p (Fin N → ℝ)) (x : CoordinateSpace n)
    (xbar : CoordinateSpace p) (j : Fin N) : multiScaleDiffOp L hp l Ψ x xbar j =
      ∑ α ∈ multiIndexDegreeLeFinset n m,
        L.coeffs j α x * multiScaleMonomialOp hp α l (fun y yb ↦ Ψ y yb j) x xbar := rfl
theorem multiScaleDiffOpComplex_def (l : ℕ) (Ψ : TwoScaleProfile n p (Fin N → ℂ))
    (x : CoordinateSpace n) (xbar : CoordinateSpace p) (j : Fin N) :
    multiScaleDiffOpComplex L hp l Ψ x xbar j = ∑ α ∈ multiIndexDegreeLeFinset n m,
      (L.coeffs j α x : ℂ) * multiScaleMonomialOp hp α l (fun y yb ↦ Ψ y yb j) x xbar := rfl
@[simp, grind =] theorem multiScaleDiffOp_zero (Ψ : TwoScaleProfile n p (Fin N → ℝ))
    (x : CoordinateSpace n) (xbar : CoordinateSpace p) :
    multiScaleDiffOp L hp 0 Ψ x xbar = L.apply (fun y ↦ Ψ y xbar) x := by
  ext j; simp [multiScaleDiffOp_def, LinearDiffOp.apply_def]
@[simp, grind =] theorem multiScaleDiffOpComplex_zero (Ψ : TwoScaleProfile n p (Fin N → ℂ))
    (x : CoordinateSpace n) (xbar : CoordinateSpace p) :
    multiScaleDiffOpComplex L hp 0 Ψ x xbar = L.applyComplex (fun y ↦ Ψ y xbar) x := by
  ext j; simp [multiScaleDiffOpComplex_def, LinearDiffOp.applyComplex_def]
theorem multiScaleDiffOp_eq_zero_of_gt {l : ℕ} (hl : m < l) (Ψ : TwoScaleProfile n p (Fin N → ℝ))
    (x : CoordinateSpace n) (xbar : CoordinateSpace p) : multiScaleDiffOp L hp l Ψ x xbar = 0 := by
  ext j; rw [multiScaleDiffOp_def, Pi.zero_apply]; exact sum_eq_zero fun α hα ↦ by
    rw [multiScaleMonomialOp_eq_zero_of_gt hp ((mem_multiIndexDegreeLeFinset.mp hα).trans_lt hl),
      mul_zero]
theorem multiScaleDiffOpComplex_eq_zero_of_gt {l : ℕ} (hl : m < l)
    (Ψ : TwoScaleProfile n p (Fin N → ℂ)) (x : CoordinateSpace n) (xbar : CoordinateSpace p) :
    multiScaleDiffOpComplex L hp l Ψ x xbar = 0 := by
  ext j; rw [multiScaleDiffOpComplex_def, Pi.zero_apply]; exact sum_eq_zero fun α hα ↦ by
    rw [multiScaleMonomialOp_eq_zero_of_gt hp ((mem_multiIndexDegreeLeFinset.mp hα).trans_lt hl),
      mul_zero]
@[simp] theorem multiScaleDiffOp_smul (l : ℕ) (c : ℝ) (Ψ : TwoScaleProfile n p (Fin N → ℝ))
    (x : CoordinateSpace n) (xbar : CoordinateSpace p) :
    multiScaleDiffOp L hp l (c • Ψ) x xbar = c • multiScaleDiffOp L hp l Ψ x xbar := by
  ext j; simp only [multiScaleDiffOp_def, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun α _ ↦ by
    rw [show (fun y yb ↦ c * Ψ y yb j) = c • fun y yb ↦ Ψ y yb j from rfl,
      multiScaleMonomialOp_smul, smul_eq_mul]; ring
@[simp] theorem multiScaleDiffOp_zero_fun (l : ℕ) (x : CoordinateSpace n)
    (xbar : CoordinateSpace p) : multiScaleDiffOp L hp l 0 x xbar = 0 := by
  simpa using multiScaleDiffOp_smul L hp l 0 0 x xbar
@[simp] theorem multiScaleDiffOpComplex_smul (l : ℕ) (c : ℂ) (Ψ : TwoScaleProfile n p (Fin N → ℂ))
    (x : CoordinateSpace n) (xbar : CoordinateSpace p) :
    multiScaleDiffOpComplex L hp l (c • Ψ) x xbar = c • multiScaleDiffOpComplex L hp l Ψ x xbar :=
  by ext j; simp only [multiScaleDiffOpComplex_def, Pi.smul_apply, smul_eq_mul, mul_sum]
     exact sum_congr rfl fun α _ ↦ by
       rw [show (fun y yb ↦ c * Ψ y yb j) = c • fun y yb ↦ Ψ y yb j from rfl,
         multiScaleMonomialOp_smul, smul_eq_mul]; ring
theorem multiScaleDiffOp_add (l : ℕ) {Ψ₁ Ψ₂ : TwoScaleProfile n p (Fin N → ℝ)}
    (hΨ₁ : ContDiff ℝ m (Function.uncurry Ψ₁)) (hΨ₂ : ContDiff ℝ m (Function.uncurry Ψ₂))
    (x : CoordinateSpace n) (xbar : CoordinateSpace p) :
    multiScaleDiffOp L hp l (Ψ₁ + Ψ₂) x xbar =
      multiScaleDiffOp L hp l Ψ₁ x xbar + multiScaleDiffOp L hp l Ψ₂ x xbar := by
  ext j; exact sum_monomialOp_add m L.coeffs hp l hΨ₁ hΨ₂ x xbar j
theorem multiScaleDiffOpComplex_add (l : ℕ) {Ψ₁ Ψ₂ : TwoScaleProfile n p (Fin N → ℂ)}
    (hΨ₁ : ContDiff ℝ m (Function.uncurry Ψ₁)) (hΨ₂ : ContDiff ℝ m (Function.uncurry Ψ₂))
    (x : CoordinateSpace n) (xbar : CoordinateSpace p) :
    multiScaleDiffOpComplex L hp l (Ψ₁ + Ψ₂) x xbar =
      multiScaleDiffOpComplex L hp l Ψ₁ x xbar + multiScaleDiffOpComplex L hp l Ψ₂ x xbar := by
  ext j; rw [multiScaleDiffOpComplex_def, Pi.add_apply, multiScaleDiffOpComplex_def,
    multiScaleDiffOpComplex_def]
  exact sum_monomialOp_add m (fun j α y ↦ (L.coeffs j α y : ℂ)) hp l hΨ₁ hΨ₂ x xbar j
theorem multiScaleDiffOpComplex_ofReal (l : ℕ) {Ψ : TwoScaleProfile n p (Fin N → ℝ)}
    (hΨ : ContDiff ℝ m (Function.uncurry Ψ)) (x : CoordinateSpace n) (xbar : CoordinateSpace p)
    (j : Fin N) : multiScaleDiffOpComplex L hp l (fun y yb k ↦ (Ψ y yb k : ℂ)) x xbar j =
      (multiScaleDiffOp L hp l Ψ x xbar j : ℂ) := by
  simp only [multiScaleDiffOpComplex_def, multiScaleDiffOp_def, Complex.ofReal_sum,
    Complex.ofReal_mul]
  exact sum_congr rfl fun α hα ↦ congrArg _ (multiScaleMonomialOp_comp_left Complex.ofRealCLM hp α
    l ((contDiff_pi.mp hΨ j).of_le (by exact_mod_cast mem_multiIndexDegreeLeFinset.mp hα)) x xbar)
end DiffOpProps
end MultiScaleOperators

section PowerSeriesAndChainRule
variable {n m N p : ℕ} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

private lemma eq_sum_range_of_coeff_eq_zero {R : Type*} [Semiring R] {φ : PowerSeries R} {d : ℕ}
    (h : ∀ s, d < s → PowerSeries.coeff s φ = 0) :
    φ = ∑ q ∈ range (d + 1), PowerSeries.C (PowerSeries.coeff q φ) * PowerSeries.X ^ q := by
  ext s; rw [map_sum]; simp_rw [PowerSeries.coeff_C_mul_X_pow]
  by_cases hs : s ≤ d
  · rw [sum_eq_single s (fun q _ hqs ↦ ite_eq_right_iff.mpr fun h' ↦ (hqs h'.symm).elim)
      (fun hmem ↦ (hmem (mem_range.mpr (Nat.lt_succ_of_le hs))).elim)]; simp
  · rw [h s (not_le.mp hs), sum_eq_zero fun q hq ↦ ite_eq_right_iff.mpr fun (hsq : s = q) ↦
      (hs (hsq ▸ Nat.lt_succ_iff.mp (mem_range.mp hq))).elim]

/-- Binomial and Cauchy product identity in `PowerSeries R` for coordinate linear factors. -/
theorem coeff_prod_binomialSeries {R : Type*} [CommSemiring R] (σ : MultiIndex p)
    (a b : Fin p → R) (l : ℕ) :
    PowerSeries.coeff l
        (∏ k : Fin p, (PowerSeries.C (a k) + PowerSeries.C (b k) * PowerSeries.X) ^ σ k) =
      ∑ q ∈ (MultiIndex.iicFinset σ).filter (fun q ↦ q.degree = l),
        ∏ k : Fin p, ((σ k).choose (q k) : R) * (a k) ^ (σ k - q k) * (b k) ^ (q k) := by
  have hfac (k : Fin p) : (PowerSeries.C (a k) + PowerSeries.C (b k) * PowerSeries.X) ^ σ k =
      ∑ d ∈ range (σ k + 1),
        PowerSeries.monomial d (((σ k).choose d : R) * a k ^ (σ k - d) * b k ^ d) := by
    rw [add_comm, add_pow]; refine sum_congr rfl fun d _ ↦ PowerSeries.ext fun _ ↦ ?_
    rw [mul_pow, mul_right_comm _ (PowerSeries.X ^ d) _, mul_right_comm _ (PowerSeries.X ^ d) _,
      ← map_pow, ← map_pow, ← map_natCast PowerSeries.C, ← map_mul, ← map_mul,
      PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_monomial]
    exact if_congr Iff.rfl (by ring) rfl
  simp_rw [hfac]; rw [prod_univ_sum, ← MultiIndex.iicFinset_def]
  simp_rw [PowerSeries.prod_monomial, ← MultiIndex.degree_def]
  rw [map_sum, sum_filter]; refine sum_congr rfl fun q _ ↦ ?_
  rw [PowerSeries.coeff_monomial]
  by_cases hql : MultiIndex.degree q = l <;> [simp [hql]; simp [hql, Ne.symm hql]]

/-- Finite polynomial expansion of the product of binomial coordinate factors in `PowerSeries R`. -/
theorem prod_binomialSeries_eq_sum_range {R : Type*} [CommSemiring R] (σ : MultiIndex p)
    (a b : Fin p → R) :
    (∏ k : Fin p, (PowerSeries.C (a k) + PowerSeries.C (b k) * PowerSeries.X) ^ σ k) =
      ∑ l ∈ range (σ.degree + 1),
        PowerSeries.C (∑ q ∈ (MultiIndex.iicFinset σ).filter (fun q ↦ q.degree = l),
          ∏ k : Fin p, ((σ k).choose (q k) : R) * (a k) ^ (σ k - q k) * (b k) ^ (q k)) *
            PowerSeries.X ^ l := by
  refine (eq_sum_range_of_coeff_eq_zero fun l hl ↦ ?_).trans
    (sum_congr rfl fun l _ ↦ by rw [coeff_prod_binomialSeries])
  rw [coeff_prod_binomialSeries]; refine sum_eq_zero fun q hq ↦ ?_
  simp only [mem_filter, MultiIndex.mem_iicFinset_iff] at hq
  exact ((not_le.mpr hl) (hq.2 ▸ degree_le_of_le hq.1)).elim

/-- Formal power series in `PowerSeries ℝ` with `q`-th coefficient `multiScaleDiffOp L hp q Φ`. -/
noncomputable def multiScaleOpSeries (L : LinearDiffOp n m N) (hp : p ≤ n)
    (Φ : TwoScaleProfile n p (Fin N → ℝ)) (x : CoordinateSpace n) (xbar : CoordinateSpace p)
    (j : Fin N) : PowerSeries ℝ := PowerSeries.mk fun q ↦ multiScaleDiffOp L hp q Φ x xbar j

@[simp] theorem coeff_multiScaleOpSeries (L : LinearDiffOp n m N) (hp : p ≤ n)
    (Φ : TwoScaleProfile n p (Fin N → ℝ)) (x : CoordinateSpace n) (xbar : CoordinateSpace p)
    (j : Fin N) (q : ℕ) : PowerSeries.coeff q (multiScaleOpSeries L hp Φ x xbar j) =
      multiScaleDiffOp L hp q Φ x xbar j := PowerSeries.coeff_mk q _

theorem multiScaleOpSeries_eq_sum_range (L : LinearDiffOp n m N) (hp : p ≤ n)
    (Φ : TwoScaleProfile n p (Fin N → ℝ)) (x : CoordinateSpace n) (xbar : CoordinateSpace p)
    (j : Fin N) : multiScaleOpSeries L hp Φ x xbar j = ∑ q ∈ range (m + 1),
      PowerSeries.C (multiScaleDiffOp L hp q Φ x xbar j) * PowerSeries.X ^ q :=
  (eq_sum_range_of_coeff_eq_zero fun s hs ↦ by
    rw [coeff_multiScaleOpSeries, multiScaleDiffOp_eq_zero_of_gt L hp hs, Pi.zero_apply]).trans
    (sum_congr rfl fun q _ ↦ by rw [coeff_multiScaleOpSeries])

/-- Cauchy product formula in `PowerSeries ℝ` for `multiScaleOpSeries` applied termwise. -/
theorem coeff_sum_multiScaleOpSeries_mul_X_pow (L : LinearDiffOp n m N) (hp : p ≤ n)
    (ψ : ℕ → TwoScaleProfile n p (Fin N → ℝ)) (x : CoordinateSpace n) (xbar : CoordinateSpace p)
    (j : Fin N) {s K : ℕ} (hsK : s ≤ K) :
    PowerSeries.coeff s
        (∑ k ∈ range (K + 1), multiScaleOpSeries L hp (ψ k) x xbar j * PowerSeries.X ^ k) =
      ∑ q ∈ range (s + 1), multiScaleDiffOp L hp q (ψ (s - q)) x xbar j := by
  rw [map_sum]; simp_rw [PowerSeries.coeff_mul_X_pow', coeff_multiScaleOpSeries]
  rw [← sum_subset (range_mono (Nat.add_le_add_right hsK 1))]
  · rw [← sum_range_reflect]; simp only [Nat.add_sub_cancel]; refine sum_congr rfl fun k hk ↦ ?_
    rw [ite_eq_left_iff.mpr fun h ↦ (h (Nat.sub_le s k)).elim,
      Nat.sub_sub_self (Nat.lt_succ_iff.mp (mem_range.mp hk))]
  · exact fun k _ hks ↦ ite_eq_right_iff.mpr fun hle ↦
      (hks (mem_range.mpr (Nat.lt_succ_of_le hle))).elim

theorem sum_multiScaleDiffOp_range_eq_of_ge (L : LinearDiffOp n m N) (hp : p ≤ n)
    (ψ : ℕ → TwoScaleProfile n p (Fin N → ℝ)) (x : CoordinateSpace n) (xbar : CoordinateSpace p)
    (j : Fin N) {s : ℕ} (hms : m ≤ s) :
    (∑ q ∈ range (s + 1), multiScaleDiffOp L hp q (ψ (s - q)) x xbar j) =
      ∑ q ∈ range (m + 1), multiScaleDiffOp L hp q (ψ (s - q)) x xbar j :=
  (sum_subset (range_mono (Nat.add_le_add_right hms 1)) fun q _ hqm ↦ by
    rw [multiScaleDiffOp_eq_zero_of_gt L hp
      (not_le.mp fun hle ↦ hqm (mem_range.mpr (Nat.lt_succ_of_le hle))), Pi.zero_apply]).symm

private lemma coordinateDeriv_comm_prod {G : CoordinateSpace n × CoordinateSpace p → A}
    (hG : ContDiff ℝ ∞ G) (α : List (Fin n)) (β : List (Fin p)) (x : CoordinateSpace n)
    (ξ : CoordinateSpace p) :
    coordinateDeriv β (fun η ↦ coordinateDeriv α (fun y ↦ G (y, η)) x) ξ =
      coordinateDeriv α (fun y ↦ coordinateDeriv β (fun η ↦ G (y, η)) ξ) x := by
  have h1 {H : CoordinateSpace n × CoordinateSpace p → A} (hH : ContDiff ℝ ∞ H)
      (v : CoordinateSpace n) (γ : List (Fin p)) (y : CoordinateSpace n) (ζ : CoordinateSpace p) :
      coordinateDeriv γ (fun η ↦ fderiv ℝ (fun z ↦ H (z, η)) y v) ζ =
        fderiv ℝ (fun z ↦ coordinateDeriv γ (fun η ↦ H (z, η)) ζ) y v := by
    induction γ generalizing ζ with
    | nil => simp [coordinateDeriv_nil]
    | cons i is ih =>
      simp only [coordinateDeriv_cons]; rw [funext ih]
      exact fderiv_fderiv_slice_apply_comm
        (F := fun q : CoordinateSpace p × CoordinateSpace n ↦
          coordinateDeriv is (fun η ↦ H (q.2, η)) q.1)
        (((hH.coordinateDeriv_snd is).comp (contDiff_snd.prodMk contDiff_fst)).contDiffAt.of_le
          (by simp)) (EuclideanSpace.single i 1) v
  induction α generalizing x with
  | nil => simp [coordinateDeriv_nil]
  | cons j js ih =>
    simp only [coordinateDeriv_cons, h1 (hG.coordinateDeriv_fst js)]
    exact congrArg (fun F ↦ fderiv ℝ F x _) (funext ih)

private lemma contDiff_twoScaleGraph (hp : p ≤ n) (r : ℝ) (x₀ : CoordinateSpace n)
    (xbar₀ : CoordinateSpace p) :
    ContDiff ℝ ∞ (fun y : CoordinateSpace n ↦ (y, xbar₀ + r • unboundedProj p hp (y - x₀))) :=
  contDiff_id.prodMk (contDiff_const.add
    (((unboundedProj p hp).contDiff.comp (contDiff_id.sub contDiff_const)).const_smul r))

private lemma multiIndexDeriv_single_comp_twoScale (hp : p ≤ n)
    {F : CoordinateSpace n × CoordinateSpace p → A} (hF : ContDiff ℝ ∞ F) (r : ℝ)
    (x₀ x : CoordinateSpace n) (xbar₀ : CoordinateSpace p) (j : Fin n) :
    let σ := fun y : CoordinateSpace n ↦ xbar₀ + r • unboundedProj p hp (y - x₀)
    multiIndexDeriv (Pi.single j 1) (fun y ↦ F (y, σ y)) x =
      multiIndexDeriv (Pi.single j 1) (fun y ↦ F (y, σ x)) x +
        if hj : j.1 < p then
          r • multiIndexDeriv (Pi.single ⟨j.1, hj⟩ 1) (fun yb ↦ F (x, yb)) (σ x) else 0 := by
  intro σ; let e : CoordinateSpace n := EuclideanSpace.single j 1
  have hσ : HasFDerivAt σ (r • unboundedProj p hp) x := by
    simpa [σ] using (((unboundedProj p hp).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const x₀)).const_smul r).const_add xbar₀
  have hd : DifferentiableAt ℝ F (x, σ x) := (hF.differentiable (by simp)) (x, σ x)
  have hcomp := (hd.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hσ)).fderiv
  have hfst := (hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (σ x))).fderiv
  have hsnd := (hd.hasFDerivAt.comp (σ x) (hasFDerivAt_prodMk_right (𝕜 := ℝ) x (σ x))).fderiv
  have hproj : unboundedProj p hp e =
      if hj : j.1 < p then EuclideanSpace.single ⟨j.1, hj⟩ 1 else 0 := by
    ext k; rw [unboundedProj_apply]; by_cases hj : j.1 < p
    · simp [e, hj, show (Fin.castLE hp k = j ↔ k = ⟨j.1, hj⟩) by simp [Fin.ext_iff]]
    · simp [e, hj, show Fin.castLE hp k ≠ j from fun h ↦ hj (h ▸ k.2)]
  rw [multiIndexDeriv_single_apply, show (fun y ↦ F (y, σ y)) = F ∘ fun y ↦ (id y, σ y) from rfl,
    hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, FunLike.coe_smul, Pi.smul_apply,
    show (e, r • unboundedProj p hp e) = ContinuousLinearMap.inl ℝ _ _ e +
      r • ContinuousLinearMap.inr ℝ _ _ (unboundedProj p hp e) by ext <;> simp,
    map_add, map_smul, ← ContinuousLinearMap.comp_apply, ← hfst, ← multiIndexDeriv_single_apply,
    ← ContinuousLinearMap.comp_apply, ← hsnd, hproj]
  by_cases hj : j.1 < p <;> simp [hj, multiIndexDeriv_single_apply, Function.comp_def]

private lemma choose_add_single_eq (σ : MultiIndex p) (j : Fin p) (q : MultiIndex p) :
    (σ + Pi.single j 1).choose q =
      σ.choose q + if q j = 0 then 0 else σ.choose (q - Pi.single j 1) := by
  have he1 : ∏ i ∈ univ.erase j, ((σ + Pi.single j 1 : MultiIndex p) i).choose (q i) =
      ∏ i ∈ univ.erase j, (σ i).choose (q i) :=
    prod_congr rfl fun i hi ↦ by simp [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_erase hi)]
  rw [MultiIndex.choose_eq_mul_prod_erase (σ + Pi.single j 1) q j,
    MultiIndex.choose_eq_mul_prod_erase σ q j, he1]
  simp only [Pi.add_apply, Pi.single_eq_same]; cases hqj : q j with
  | zero => simp
  | succ d =>
    have he2 : ∏ i ∈ univ.erase j, (σ i).choose ((q - Pi.single j 1 : MultiIndex p) i) =
        ∏ i ∈ univ.erase j, (σ i).choose (q i) :=
      prod_congr rfl fun i hi ↦ by simp [Pi.sub_apply, Pi.single_eq_of_ne (ne_of_mem_erase hi)]
    rw [MultiIndex.choose_eq_mul_prod_erase σ (q - Pi.single j 1) j, he2]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Pi.sub_apply, hqj, Pi.single_eq_same,
      Nat.add_sub_cancel, Nat.choose_succ_succ]; ring

private noncomputable def mixedMultiDeriv (β : MultiIndex n) (q : MultiIndex p)
    (Ψ : CoordinateSpace n × CoordinateSpace p → A) (z : CoordinateSpace n × CoordinateSpace p) :=
  multiIndexDeriv β (fun y ↦ multiIndexDeriv q (fun yb ↦ Ψ (y, yb)) z.2) z.1

private lemma contDiff_mixedMultiDeriv (β : MultiIndex n) (q : MultiIndex p)
    {Ψ : CoordinateSpace n × CoordinateSpace p → A} (hΨ : ContDiff ℝ ∞ Ψ) :
    ContDiff ℝ ∞ (mixedMultiDeriv β q Ψ) := by
  change ContDiff ℝ ∞ (fun z : CoordinateSpace n × CoordinateSpace p ↦
    multiIndexDeriv β (fun y ↦ multiIndexDeriv q (fun yb ↦ Ψ (y, yb)) z.2) z.1)
  simp only [multiIndexDeriv_def]; exact (hΨ.coordinateDeriv_snd _).coordinateDeriv_fst _

private lemma multiIndex_induction {d : ℕ} {P : MultiIndex d → Prop} (h0 : P 0)
    (hstep : ∀ α j, P α → P (α + Pi.single j 1)) (α : MultiIndex d) : P α := by
  suffices ∀ k (β : MultiIndex d), β.degree = k → P β from this α.degree α rfl
  intro k; induction k with
  | zero => intro β h; exact MultiIndex.eq_zero_of_degree_eq_zero h ▸ h0
  | succ k ih =>
    intro β h
    have hne : β ≠ 0 := fun h0' ↦ Nat.succ_ne_zero k (by simpa [h0'] using h.symm)
    obtain ⟨j, hj⟩ : ∃ j, 0 < β j := by
      by_contra! h0'; exact hne (funext fun i ↦ Nat.le_zero.mp (h0' i))
    have hle : (Pi.single j 1 : MultiIndex d) ≤ β := fun i ↦ by
      rcases eq_or_ne i j with rfl | hij <;> [simpa using Nat.succ_le_of_lt hj; simp [hij]]
    have hdeg := MultiIndex.degree_sub hle; rw [h, MultiIndex.degree_single] at hdeg
    exact MultiIndex.sub_add_cancel hle ▸ hstep _ j (ih _ (hdeg.trans (Nat.add_sub_cancel k 1)))

private lemma multiIndexDeriv_comp_twoScale_iic (hp : p ≤ n)
    {Ψ : CoordinateSpace n × CoordinateSpace p → A} (hΨ : ContDiff ℝ ∞ Ψ) (r : ℝ)
    (x₀ : CoordinateSpace n) (xbar₀ : CoordinateSpace p) :
    ∀ (α : MultiIndex n) (x : CoordinateSpace n),
      multiIndexDeriv α (fun y ↦ Ψ (y, xbar₀ + r • unboundedProj p hp (y - x₀))) x =
        ∑ q ∈ MultiIndex.iicFinset (fun i : Fin p ↦ α (Fin.castLE hp i)),
          (r ^ q.degree * ((MultiIndex.choose (fun i : Fin p ↦ α (Fin.castLE hp i)) q : ℕ) : ℝ)) •
            mixedMultiDeriv (α - liftMultiIndex n q) q Ψ
              (x, xbar₀ + r • unboundedProj p hp (x - x₀)) := by
  let σ := fun y : CoordinateSpace n ↦ xbar₀ + r • unboundedProj p hp (y - x₀)
  refine multiIndex_induction (fun x ↦ ?_) (fun α j ih x ↦ ?_)
  · rw [show (fun i : Fin p ↦ (0 : MultiIndex n) (Fin.castLE hp i)) = 0 from rfl,
      MultiIndex.iicFinset_zero, sum_singleton,
      show (0 : MultiIndex n) - liftMultiIndex n (0 : MultiIndex p) = 0 by
        ext; simp [liftMultiIndex]]
    simp [mixedMultiDeriv]
  · let j1 : MultiIndex n := Pi.single j 1
    let αp : MultiIndex p := fun i ↦ α (Fin.castLE hp i)
    let tf (β : MultiIndex n) (q : MultiIndex p) := mixedMultiDeriv β q Ψ (x, σ x)
    let cf (γ q : MultiIndex p) : ℝ := r ^ q.degree * (γ.choose q : ℝ)
    rw [multiIndexDeriv_add_single α j (f := fun y ↦ Ψ (y, σ y))
        ((hΨ.comp (contDiff_twoScaleGraph hp r x₀ xbar₀)).of_le (by simp)), funext ih,
      show (fun y ↦ ∑ q ∈ MultiIndex.iicFinset αp,
          cf αp q • mixedMultiDeriv (α - liftMultiIndex n q) q Ψ (y, σ y)) =
        ∑ q ∈ MultiIndex.iicFinset αp,
          fun y ↦ cf αp q • mixedMultiDeriv (α - liftMultiIndex n q) q Ψ (y, σ y) from
        funext fun _ ↦ by simp only [Finset.sum_apply],
      multiIndexDeriv_sum_fun (Pi.single j 1)
        (f := fun q y ↦ cf αp q • mixedMultiDeriv (α - liftMultiIndex n q) q Ψ (y, σ y))
        (fun q _ ↦ (((contDiff_mixedMultiDeriv _ q hΨ).comp
          (contDiff_twoScaleGraph hp r x₀ xbar₀)).const_smul _).of_le (by simp)), Finset.sum_apply]
    have hfast_step (β : MultiIndex n) (q : MultiIndex p) (yb : CoordinateSpace p) :
        multiIndexDeriv (Pi.single j 1) (fun y ↦ mixedMultiDeriv β q Ψ (y, yb)) x =
          mixedMultiDeriv (β + j1) q Ψ (x, yb) :=
      (congrFun (multiIndexDeriv_add_single β j (f := fun y ↦ multiIndexDeriv q (Ψ ⟨y, ·⟩) yb)
        (((hΨ.coordinateDeriv_snd _).comp (contDiff_id.prodMk contDiff_const)).of_le
          (by simp))) x).symm
    by_cases hj : j.1 < p
    · let j' : Fin p := ⟨j.1, hj⟩
      have hj_eq : Fin.castLE hp j' = j := Fin.ext rfl
      let βp : MultiIndex p := αp + Pi.single j' 1
      have hβp : (fun i : Fin p ↦ (α + j1) (Fin.castLE hp i)) = βp := by
        ext i; simp only [βp, αp, j1, Pi.add_apply]; rcases eq_or_ne i j' with rfl | hi
        · simp [hj_eq]
        · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne
            (fun h ↦ hi (Fin.ext (by simpa using congrArg Fin.val h)))]
      have hslow_step (β : MultiIndex n) (q : MultiIndex p) :
          multiIndexDeriv (Pi.single j' 1) (fun yb ↦ mixedMultiDeriv β q Ψ (x, yb)) (σ x) =
            tf β (q + Pi.single j' 1) := by
        simp only [tf, mixedMultiDeriv, multiIndexDeriv_def]
        rw [coordinateDeriv_comm_prod (hΨ.coordinateDeriv_snd _) _ _ x (σ x)]
        congr 1; funext y; simp only [← multiIndexDeriv_def]
        exact (congrFun (multiIndexDeriv_add_single q j' (f := fun yb ↦ Ψ (y, yb))
          ((hΨ.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp))) (σ x)).symm
      have hsplit : ∀ q ∈ MultiIndex.iicFinset αp,
          multiIndexDeriv (Pi.single j 1) (fun y ↦ cf αp q •
            mixedMultiDeriv (α - liftMultiIndex n q) q Ψ (y, σ y)) x =
          cf αp q • tf (α + j1 - liftMultiIndex n q) q +
          (r ^ (q + Pi.single j' 1).degree * (αp.choose q : ℝ)) •
            tf (α + j1 - liftMultiIndex n (q + Pi.single j' 1)) (q + Pi.single j' 1) := by
        intro q hq
        have hq_le := (liftMultiIndex_le_iff hp q α).mpr (MultiIndex.mem_iicFinset_iff.mp hq)
        have hs1 : α - liftMultiIndex n q + j1 = α + j1 - liftMultiIndex n q :=
          funext fun i ↦ (Nat.sub_add_comm (hq_le i)).symm
        have hs2 : α - liftMultiIndex n q = α + j1 - liftMultiIndex n (q + Pi.single j' 1) := by
          rw [liftMultiIndex_add, liftMultiIndex_single hp, hj_eq]
          exact funext fun i ↦ by dsimp only [j1, Pi.add_apply, Pi.sub_apply]; omega
        rw [show (fun y ↦ cf αp q • mixedMultiDeriv (α - liftMultiIndex n q) q Ψ (y, σ y)) =
            cf αp q • fun y ↦ mixedMultiDeriv (α - liftMultiIndex n q) q Ψ (y, σ y) from rfl,
          multiIndexDeriv_smul_fun, Pi.smul_apply, multiIndexDeriv_single_comp_twoScale hp
          (contDiff_mixedMultiDeriv _ q hΨ) r x₀ x xbar₀ j]
        simp only [hj, ↓reduceDIte]
        rw [hfast_step, hslow_step, hs1, hs2, smul_add, smul_smul, MultiIndex.degree_add,
          MultiIndex.degree_single, pow_add, pow_one]
        dsimp only [tf, cf]; congr 2; ring
      rw [sum_congr rfl hsplit, sum_add_distrib, hβp]
      have hfast : (∑ q ∈ MultiIndex.iicFinset αp, cf αp q • tf (α + j1 - liftMultiIndex n q) q) =
          ∑ q ∈ MultiIndex.iicFinset βp, cf αp q • tf (α + j1 - liftMultiIndex n q) q :=
        sum_subset (fun q hq ↦ MultiIndex.mem_iicFinset_iff.mpr ((MultiIndex.mem_iicFinset_iff.mp
            hq).trans fun i ↦ Nat.le_add_right (αp i) _)) fun q _ hqn ↦ by
          dsimp only [cf]
          rw [MultiIndex.choose_eq_zero_of_not_le
            (fun hle ↦ hqn (MultiIndex.mem_iicFinset_iff.mpr hle))]; simp
      have hslow : (∑ q ∈ MultiIndex.iicFinset αp,
          (r ^ (q + Pi.single j' 1).degree * (αp.choose q : ℝ)) •
            tf (α + j1 - liftMultiIndex n (q + Pi.single j' 1)) (q + Pi.single j' 1)) =
          ∑ q₁ ∈ MultiIndex.iicFinset βp,
            (r ^ q₁.degree * ((if q₁ j' = 0 then 0 else αp.choose (q₁ - Pi.single j' 1)) : ℝ)) •
              tf (α + j1 - liftMultiIndex n q₁) q₁ := by
        conv_rhs =>
          rw [← sum_filter_of_ne (p := fun q₁ ↦ q₁ j' ≠ 0)
            (fun _ _ hne ↦ by by_contra h0; exact hne (by simp [h0]))]
        refine sum_nbij' (· + Pi.single j' 1) (· - Pi.single j' 1)
          (fun q hq ↦ mem_filter.mpr ⟨MultiIndex.mem_iicFinset_iff.mpr fun i ↦
            Nat.add_le_add_right ((MultiIndex.mem_iicFinset_iff.mp hq) i) _, by simp⟩)
          (fun q₁ hq₁ ↦ ?_) (fun _ _ ↦ funext fun _ ↦ Nat.add_sub_cancel _ _)
          (fun q₁ hq₁ ↦ MultiIndex.sub_add_cancel fun i ↦ by
            rcases eq_or_ne i j' with rfl | hij'
            · simpa using Nat.succ_le_of_lt (Nat.pos_of_ne_zero (mem_filter.mp hq₁).2)
            · simp [hij'])
          (fun q _ ↦ by simp [show q + Pi.single j' 1 - Pi.single j' 1 = q from
            funext fun _ ↦ Nat.add_sub_cancel _ _])
        rw [mem_filter, MultiIndex.mem_iicFinset_iff] at hq₁
        refine MultiIndex.mem_iicFinset_iff.mpr fun i ↦ ?_
        have hi := hq₁.1 i; rcases eq_or_ne i j' with rfl | hij'
        · simp only [βp, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same] at hi ⊢; omega
        · simpa [βp, Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hij'] using hi
      rw [hfast, hslow, ← sum_add_distrib]; refine sum_congr rfl fun q _ ↦ ?_
      dsimp only [cf, tf, βp, j1, σ]; rw [← add_smul, ← mul_add, choose_add_single_eq]
      by_cases hqj : q j' = 0 <;> simp [hqj]
    · have hβp : (fun i : Fin p ↦ (α + j1) (Fin.castLE hp i)) = αp := by
        ext i; simp only [αp, j1, Pi.add_apply]
        rw [Pi.single_eq_of_ne (fun h ↦ hj (by have := congrArg Fin.val h; dsimp at this; omega)),
          add_zero]
      rw [hβp]; refine sum_congr rfl fun q hq ↦ ?_
      have hq_le := (liftMultiIndex_le_iff hp q α).mpr (MultiIndex.mem_iicFinset_iff.mp hq)
      rw [show (fun y ↦ cf αp q • mixedMultiDeriv (α - liftMultiIndex n q) q Ψ (y, σ y)) =
          cf αp q • fun y ↦ mixedMultiDeriv (α - liftMultiIndex n q) q Ψ (y, σ y) from rfl,
        multiIndexDeriv_smul_fun, Pi.smul_apply, multiIndexDeriv_single_comp_twoScale hp
        (contDiff_mixedMultiDeriv _ q hΨ) r x₀ x xbar₀ j]
      simp only [hj, ↓reduceDIte]
      rw [add_zero, hfast_step,
        show α - liftMultiIndex n q + j1 = α + j1 - liftMultiIndex n q from
          funext fun i ↦ (Nat.sub_add_comm (hq_le i)).symm]

/-- Analytical multi-scale chain rule on `y ↦ Ψ (y, xbar₀ + r • unboundedProj p hp (y - x₀))`. -/
theorem multiIndexDeriv_comp_twoScale (hp : p ≤ n)
    {Ψ : CoordinateSpace n × CoordinateSpace p → A} (hΨ : ContDiff ℝ ∞ Ψ) (r : ℝ)
    (x₀ x : CoordinateSpace n) (xbar₀ : CoordinateSpace p) (α : MultiIndex n) :
    multiIndexDeriv α (fun y ↦ Ψ (y, xbar₀ + r • unboundedProj p hp (y - x₀))) x =
      ∑ l ∈ range (α.degree + 1), r ^ l • multiScaleMonomialOp hp α l (fun y yb ↦ Ψ (y, yb)) x
        (xbar₀ + r • unboundedProj p hp (x - x₀)) := by
  rw [multiIndexDeriv_comp_twoScale_iic hp hΨ r x₀ xbar₀ α x,
    ← sum_fiberwise_of_maps_to (t := range (α.degree + 1)) fun q hq ↦ mem_range.mpr
      (Nat.lt_succ_of_le (degree_liftMultiIndex hp q ▸ degree_le_of_le
        ((liftMultiIndex_le_iff hp q α).mpr (MultiIndex.mem_iicFinset_iff.mp hq))))]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [multiScaleMonomialOp_def, smul_sum]; refine sum_congr rfl fun q hq ↦ ?_
  rw [(mem_filter.mp hq).2, smul_smul, MultiIndex.choose_def, Nat.cast_prod]; rfl

/-- Evaluating `L.apply` on `y ↦ Ψ (y, xbar₀ + r • unboundedProj p hp (y - x₀))` at any `x`. -/
theorem apply_comp_twoScale (L : LinearDiffOp n m N) (hp : p ≤ n)
    {Ψ : CoordinateSpace n × CoordinateSpace p → Fin N → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (r : ℝ)
    (x₀ x : CoordinateSpace n) (xbar₀ : CoordinateSpace p) :
    L.apply (fun y ↦ Ψ (y, xbar₀ + r • unboundedProj p hp (y - x₀))) x =
      ∑ l ∈ range (m + 1), r ^ l • multiScaleDiffOp L hp l (fun y yb ↦ Ψ (y, yb)) x
        (xbar₀ + r • unboundedProj p hp (x - x₀)) := by
  ext j; rw [LinearDiffOp.apply_def, Finset.sum_apply]
  have hswap : ∀ α ∈ multiIndexDegreeLeFinset n m,
      L.coeffs j α x * multiIndexDeriv α
        (fun y ↦ Ψ (y, xbar₀ + r • unboundedProj p hp (y - x₀)) j) x =
      ∑ l ∈ range (m + 1), r ^ l * (L.coeffs j α x * multiScaleMonomialOp hp α l
        (fun y yb ↦ Ψ (y, yb) j) x (xbar₀ + r • unboundedProj p hp (x - x₀))) := fun α hα ↦ by
    rw [multiIndexDeriv_comp_twoScale hp (contDiff_pi.mp hΨ j) r x₀ x xbar₀ α,
      ← sum_subset (range_mono (Nat.add_le_add_right (mem_multiIndexDegreeLeFinset.mp hα) 1))]
    · rw [mul_sum]; exact sum_congr rfl fun l _ ↦ by simp only [smul_eq_mul]; ring
    · intro l _ hl; rw [multiScaleMonomialOp_eq_zero_of_gt hp
        (not_le.mp fun hle ↦ hl (mem_range.mpr (Nat.lt_succ_of_le hle))), mul_zero, mul_zero]
  rw [sum_congr rfl hswap, sum_comm]; exact sum_congr rfl fun l _ ↦ by
    simp [multiScaleDiffOp_def, mul_sum]

/-- Evaluating `L.apply` on `y ↦ Ψ (y, xbar₀ + r • unboundedProj p hp (y - x₀))` at `x₀`. -/
theorem apply_comp_twoScale_self (L : LinearDiffOp n m N) (hp : p ≤ n)
    {Ψ : CoordinateSpace n × CoordinateSpace p → Fin N → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (r : ℝ)
    (x₀ : CoordinateSpace n) (xbar₀ : CoordinateSpace p) :
    L.apply (fun y ↦ Ψ (y, xbar₀ + r • unboundedProj p hp (y - x₀))) x₀ =
      ∑ l ∈ range (m + 1), r ^ l • multiScaleDiffOp L hp l (fun y yb ↦ Ψ (y, yb)) x₀ xbar₀ := by
  simpa using apply_comp_twoScale L hp hΨ r x₀ x₀ xbar₀
end PowerSeriesAndChainRule

section ModelSpecializations
variable {n m N p : ℕ} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

private lemma multiIndexDeriv_const_of_ne_zero {β : MultiIndex n} (hβ : β ≠ 0) (c : A)
    (x : CoordinateSpace n) : multiIndexDeriv β (fun _ ↦ c) x = 0 := by
  rw [multiIndexDeriv_def, coordinateDeriv_const _ (List.length_pos_iff_ne_nil.mp
    (length_multiIndexCoordList β ▸ Nat.pos_of_ne_zero fun h0 ↦
      hβ (MultiIndex.eq_zero_of_degree_eq_zero h0))), Pi.zero_apply]

/-- Fast-`x`-independent specialization of `multiScaleMonomialOp`. -/
theorem multiScaleMonomialOp_const_fast (hp : p ≤ n) (α : MultiIndex n) (l : ℕ)
    (Φ : CoordinateSpace p → A) (x : CoordinateSpace n) (xbar : CoordinateSpace p) :
    multiScaleMonomialOp hp α l (fun _ yb ↦ Φ yb) x xbar =
      if (∀ s : Fin n, p ≤ s.1 → α s = 0) ∧ l = α.degree then
        multiIndexDeriv (fun k : Fin p ↦ α (Fin.castLE hp k)) Φ xbar else 0 := by
  rw [multiScaleMonomialOp_def]; let αp : MultiIndex p := fun k ↦ α (Fin.castLE hp k)
  have hsub0 (q : MultiIndex p) (hq : q ≤ αp) (h : α - liftMultiIndex n q = 0) :
      liftMultiIndex n q = α := funext fun s ↦ Nat.le_antisymm
    (((liftMultiIndex_le_iff hp q α).mpr hq) s) (Nat.sub_eq_zero_iff_le.mp (congrFun h s))
  by_cases hcond : (∀ s : Fin n, p ≤ s.1 → α s = 0) ∧ l = α.degree
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim]
    have hlift : liftMultiIndex n αp = α := by
      ext s; by_cases hs : s.1 < p <;> [simp [liftMultiIndex, hs, αp];
        rw [liftMultiIndex_of_ge αp (not_lt.mp hs), hcond.1 s (not_lt.mp hs)]]
    rw [sum_eq_single αp]
    · rw [hlift, show α - α = 0 from funext fun _ ↦ Nat.sub_self _]; simp [αp]
    · intro q hq hqne; rw [multiIndexDeriv_const_of_ne_zero fun h ↦ hqne <|
        liftMultiIndex_injective hp ((hsub0 q (MultiIndex.mem_iicFinset_iff.mp
          (mem_filter.mp hq).1) h).trans hlift.symm), smul_zero]
    · exact fun hmem ↦ (hmem (mem_filter.mpr ⟨MultiIndex.mem_iicFinset_iff.mpr fun _ ↦ le_rfl,
        by rw [← degree_liftMultiIndex hp αp, hlift, hcond.2]⟩)).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ (hcond h).elim]; refine sum_eq_zero fun q hq ↦ ?_
    simp only [mem_filter, MultiIndex.mem_iicFinset_iff] at hq
    rw [multiIndexDeriv_const_of_ne_zero fun h ↦ hcond <| by
      have heq := (hsub0 q hq.1 h).symm
      exact ⟨fun s hs ↦ by rw [heq, liftMultiIndex_of_ge q hs],
        by rw [heq, degree_liftMultiIndex hp, hq.2]⟩, smul_zero]

@[simp] theorem multiScaleMonomialOp_const_fast_same_dim (α : MultiIndex n) (l : ℕ)
    (Φ : CoordinateSpace n → A) (x xbar : CoordinateSpace n) :
    multiScaleMonomialOp le_rfl α l (fun _ yb ↦ Φ yb) x xbar =
      if l = α.degree then multiIndexDeriv α Φ xbar else 0 := by
  rw [multiScaleMonomialOp_const_fast]
  have hvac (s : Fin n) (hs : n ≤ s.1) : α s = 0 := absurd s.2 (not_lt.mpr hs)
  by_cases hl : l = α.degree
  · rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hvac, hl⟩).elim, ite_eq_left_iff.mpr fun h ↦ (h hl).elim]
    rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ (hl h.2).elim, ite_eq_right_iff.mpr fun h ↦ (hl h).elim]

theorem multiScaleDiffOp_const_fast (L : LinearDiffOp n m N) (l : ℕ)
    (Φ : CoordinateSpace n → Fin N → ℝ) (x xbar : CoordinateSpace n) (j : Fin N) :
    multiScaleDiffOp L le_rfl l (fun _ yb ↦ Φ yb) x xbar j =
      ∑ α ∈ (multiIndexDegreeLeFinset n m).filter (fun α ↦ α.degree = l),
        L.coeffs j α x * multiIndexDeriv α (fun yb ↦ Φ yb j) xbar := by
  rw [multiScaleDiffOp_def, sum_filter]; refine sum_congr rfl fun α _ ↦ ?_
  by_cases h : l = α.degree <;> [simp [h]; simp [h, Ne.symm h]]

theorem multiScaleDiffOpComplex_const_fast (L : LinearDiffOp n m N) (l : ℕ)
    (Φ : CoordinateSpace n → Fin N → ℂ) (x xbar : CoordinateSpace n) (j : Fin N) :
    multiScaleDiffOpComplex L le_rfl l (fun _ yb ↦ Φ yb) x xbar j =
      ∑ α ∈ (multiIndexDegreeLeFinset n m).filter (fun α ↦ α.degree = l),
        (L.coeffs j α x : ℂ) * multiIndexDeriv α (fun yb ↦ Φ yb j) xbar := by
  rw [multiScaleDiffOpComplex_def, sum_filter]; refine sum_congr rfl fun α _ ↦ ?_
  by_cases h : l = α.degree <;> [simp [h]; simp [h, Ne.symm h]]

/-- Diagonal second-order Laplacian `diag(d_0, ..., d_{N-1}) Δ` on `CoordinateSpace n`. -/
def diagLaplacianOp (n : ℕ) (d : Fin N → ℝ) : LinearDiffOp n 2 N where
  coeffs j α _ := ∑ i : Fin n, if α = Pi.single i 2 then d j else 0
  order_le _ α hdeg := funext fun _ ↦ sum_eq_zero fun _ _ ↦
    ite_eq_right_iff.mpr fun hα ↦ (hdeg.ne' (by rw [hα, MultiIndex.degree_single])).elim
  coeffs_smooth _ _ := contDiff_const

private lemma sum_diagLaplacianOp_mul {R : Type*} [CommSemiring R] (c : R)
    (g : MultiIndex n → R) :
    (∑ α ∈ multiIndexDegreeLeFinset n 2,
        (∑ i : Fin n, if α = Pi.single i 2 then c else 0) * g α) =
      c * ∑ i : Fin n, g (Pi.single i 2) := by
  simp_rw [sum_mul]; rw [sum_comm, mul_sum]; refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_eq_single (Pi.single i 2) (fun α _ hne ↦ by simp [hne])
    (fun hmem ↦ (hmem (mem_multiIndexDegreeLeFinset.mpr (by simp))).elim)]; simp

@[simp] theorem diagLaplacianOp_apply (d : Fin N → ℝ) (u : CoordinateSpace n → Fin N → ℝ)
    (x : CoordinateSpace n) (j : Fin N) : (diagLaplacianOp n d).apply u x j =
      d j * ∑ i : Fin n, multiIndexDeriv (Pi.single i 2) (fun y ↦ u y j) x := by
  rw [LinearDiffOp.apply_def]; dsimp only [diagLaplacianOp]; exact sum_diagLaplacianOp_mul (d j) _

theorem diagLaplacianOp_symbol (d : Fin N → ℝ) (x ξ : CoordinateSpace n) :
    (diagLaplacianOp n d).symbol x ξ =
      Matrix.diagonal fun j ↦ -(d j : ℂ) * ∑ i : Fin n, (ξ i : ℂ) ^ 2 := by
  rw [LinearDiffOp.symbol_def]; congr 1; ext j
  simp_rw [show ∀ α, (((diagLaplacianOp n d).coeffs j α x : ℝ) : ℂ) =
    ∑ i : Fin n, if α = Pi.single i 2 then (d j : ℂ) else 0 from fun _ ↦ by
      simp [diagLaplacianOp, Complex.ofReal_sum, apply_ite Complex.ofReal]]
  rw [sum_diagLaplacianOp_mul (d j : ℂ), mul_sum, mul_sum]; refine sum_congr rfl fun i _ ↦ ?_
  rw [prod_eq_single i (fun k _ hki ↦ by simp [Pi.single_eq_of_ne hki])
    (fun hi ↦ (hi (mem_univ i)).elim)]
  simp only [Pi.single_eq_same, mul_pow, Complex.I_sq]; ring

@[simp] theorem multiScaleDiffOp_diagLaplacianOp (d : Fin N → ℝ) (l : ℕ)
    (Φ : CoordinateSpace n → Fin N → ℝ) (x xbar : CoordinateSpace n) :
    multiScaleDiffOp (diagLaplacianOp n d) le_rfl l (fun _ yb ↦ Φ yb) x xbar =
      if l = 2 then (diagLaplacianOp n d).apply Φ xbar else 0 := by
  have hc0 (j : Fin N) {α : MultiIndex n} (hα : α.degree ≠ 2) (y : CoordinateSpace n) :
      (diagLaplacianOp n d).coeffs j α y = 0 := by
    dsimp only [diagLaplacianOp]; exact sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦
      (hα (by rw [h, MultiIndex.degree_single])).elim
  by_cases hl : l = 2
  · subst hl; simp only [↓reduceIte]; ext j
    rw [multiScaleDiffOp_const_fast, LinearDiffOp.apply_def]
    exact sum_subset (filter_subset _ _) fun α hα hnot ↦ by
      rw [hc0 j (fun h2 ↦ hnot (mem_filter.mpr ⟨hα, h2⟩)) x, zero_mul]
  · simp only [hl, ↓reduceIte]; ext j; rw [multiScaleDiffOp_const_fast, Pi.zero_apply]
    exact sum_eq_zero fun α hα ↦ by rw [hc0 j ((mem_filter.mp hα).2 ▸ hl) x, zero_mul]

theorem multiScaleMonomialOp_dim_one (d l : ℕ) (Ψ : TwoScaleProfile 1 1 A)
    (x xbar : CoordinateSpace 1) :
    multiScaleMonomialOp le_rfl (fun _ : Fin 1 ↦ d) l Ψ x xbar =
      if l ≤ d then (d.choose l : ℝ) • multiIndexDeriv (fun _ ↦ d - l)
        (fun y ↦ multiIndexDeriv (fun _ ↦ l) (Ψ y) xbar) x else 0 := by
  have hdeg1 (q : MultiIndex 1) : q.degree = q 0 := by
    rw [MultiIndex.degree_def, Fin.sum_univ_one]
  by_cases hld : l ≤ d
  · simp only [hld, ↓reduceIte]; rw [multiScaleMonomialOp_def, sum_eq_single (fun _ : Fin 1 ↦ l)]
    · rw [show ((fun _ : Fin 1 ↦ d) - liftMultiIndex 1 (fun _ : Fin 1 ↦ l)) =
        fun _ : Fin 1 ↦ d - l by ext; simp [liftMultiIndex], Fin.prod_univ_one]
    · exact fun q hq hne ↦ (hne (funext fun i ↦ Fin.eq_zero i ▸
        (hdeg1 q).symm.trans (mem_filter.mp hq).2)).elim
    · exact fun hmem ↦ (hmem (mem_filter.mpr
        ⟨MultiIndex.mem_iicFinset_iff.mpr fun _ ↦ hld, hdeg1 _⟩)).elim
  · simp only [hld, ↓reduceIte]
    exact multiScaleMonomialOp_eq_zero_of_gt le_rfl (by rw [hdeg1]; omega) Ψ x xbar

private def constOneEmb : ℕ ↪ MultiIndex 1 := ⟨fun d _ ↦ d, fun _ _ h ↦ congrFun h 0⟩
@[simp] private lemma constOneEmb_apply (d : ℕ) : constOneEmb d = fun _ ↦ d := rfl

private lemma sum_monomialOp_dim_one {𝕜 : Type*} [NormedField 𝕜] [NormedSpace ℝ 𝕜] (m : ℕ)
    (c : Fin N → MultiIndex 1 → CoordinateSpace 1 → 𝕜) (l : ℕ)
    (Ψ : TwoScaleProfile 1 1 (Fin N → 𝕜)) (x xbar : CoordinateSpace 1) (j : Fin N) :
    (∑ α ∈ multiIndexDegreeLeFinset 1 m,
        c j α x * multiScaleMonomialOp le_rfl α l (fun y yb ↦ Ψ y yb j) x xbar) =
      ∑ d ∈ Icc l m, c j (fun _ ↦ d) x * (d.choose l : 𝕜) * multiIndexDeriv (fun _ ↦ d - l)
        (fun y ↦ multiIndexDeriv (fun _ ↦ l) (fun yb ↦ Ψ y yb j) xbar) x := by
  have hmap : multiIndexDegreeLeFinset 1 m = (range (m + 1)).map constOneEmb := by
    ext α; simp only [mem_multiIndexDegreeLeFinset, Finset.mem_map, mem_range,
      MultiIndex.degree_def, Fin.sum_univ_one, constOneEmb_apply]
    exact ⟨fun h ↦ ⟨α 0, Nat.lt_succ_of_le h, funext fun i ↦ by rw [Fin.eq_zero i]⟩,
      by rintro ⟨d, hd, rfl⟩; dsimp; omega⟩
  have hite (f : ℕ → 𝕜) :
      (∑ d ∈ range (m + 1), if l ≤ d then f d else 0) = ∑ d ∈ Icc l m, f d := by
    rw [← sum_filter]; exact sum_congr (by ext; simp [and_comm]) fun _ _ ↦ rfl
  rw [hmap, sum_map, ← hite]; refine sum_congr rfl fun d _ ↦ ?_
  simp only [constOneEmb_apply, multiScaleMonomialOp_dim_one, mul_ite, mul_zero]
  split_ifs <;> [rw [Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul 𝕜, smul_eq_mul, mul_assoc];
    rfl]

/-- Explicit one-dimensional (`n = p = 1`) formula for `multiScaleDiffOp`. -/
theorem multiScaleDiffOp_dim_one (L : LinearDiffOp 1 m N) (l : ℕ)
    (Ψ : TwoScaleProfile 1 1 (Fin N → ℝ)) (x xbar : CoordinateSpace 1) (j : Fin N) :
    multiScaleDiffOp L le_rfl l Ψ x xbar j =
      ∑ d ∈ Icc l m, L.coeffs j (fun _ ↦ d) x * (d.choose l : ℝ) *
        multiIndexDeriv (fun _ ↦ d - l)
          (fun y ↦ multiIndexDeriv (fun _ ↦ l) (fun yb ↦ Ψ y yb j) xbar) x :=
  sum_monomialOp_dim_one m L.coeffs l Ψ x xbar j

/-- Explicit one-dimensional (`n = p = 1`) formula for `multiScaleDiffOpComplex`. -/
theorem multiScaleDiffOpComplex_dim_one (L : LinearDiffOp 1 m N) (l : ℕ)
    (Ψ : TwoScaleProfile 1 1 (Fin N → ℂ)) (x xbar : CoordinateSpace 1) (j : Fin N) :
    multiScaleDiffOpComplex L le_rfl l Ψ x xbar j =
      ∑ d ∈ Icc l m, (L.coeffs j (fun _ ↦ d) x : ℂ) * (d.choose l : ℂ) *
        multiIndexDeriv (fun _ ↦ d - l)
          (fun y ↦ multiIndexDeriv (fun _ ↦ l) (fun yb ↦ Ψ y yb j) xbar) x :=
  sum_monomialOp_dim_one m (fun j α y ↦ (L.coeffs j α y : ℂ)) l Ψ x xbar j

/-- Explicit one-dimensional (`n = 1`) formula for `LinearDiffOp.apply`. -/
theorem apply_dim_one (L : LinearDiffOp 1 m N) (u : CoordinateSpace 1 → Fin N → ℝ)
    (x : CoordinateSpace 1) (j : Fin N) : L.apply u x j =
      ∑ d ∈ range (m + 1), L.coeffs j (fun _ ↦ d) x * multiIndexDeriv (fun _ ↦ d) (u · j) x := by
  have h := multiScaleDiffOp_dim_one L 0 (fun y _ ↦ u y) x 0 j
  rw [multiScaleDiffOp_zero, show Icc 0 m = range (m + 1) by ext; simp] at h
  simpa [tsub_zero, show (fun _ : Fin 1 ↦ 0) = (0 : MultiIndex 1) from rfl] using h
end ModelSpecializations

section MatchingHierarchy
open Filter
variable {n m N p : ℕ}

/-- Spatiotemporal two-scale profile `(x, t, xbar, tbar) ↦ ℝ^N`. -/
abbrev TwoScaleField (n p N : ℕ) := CoordinateSpace n → ℝ → CoordinateSpace p → ℝ → Fin N → ℝ

/-- Left-hand side `(∂_t - M - L^(0)) Φ` of the formal multiple-scales matching hierarchy. -/
noncomputable def matchingLHS (M : Matrix (Fin N) (Fin N) ℝ) (L : LinearDiffOp n m N) (hp : p ≤ n)
    (Φ : TwoScaleField n p N) (x : CoordinateSpace n) (t : ℝ) (xbar : CoordinateSpace p)
    (tbar : ℝ) : Fin N → ℝ :=
  deriv (fun τ ↦ Φ x τ xbar tbar) t - M.mulVec (Φ x t xbar tbar) -
    multiScaleDiffOp L hp 0 (fun y yb ↦ Φ y t yb tbar) x xbar

/-- Right-hand side of the multiple-scales matching hierarchy at order `ν`. -/
noncomputable def matchingRHS (L : LinearDiffOp n m N) (hp : p ≤ n) (β : ℕ) (inv_r_dr : ℝ)
    (ψ nonlinTerm : ℕ → TwoScaleField n p N) (ν : ℕ) (x : CoordinateSpace n) (t : ℝ)
    (xbar : CoordinateSpace p) (tbar : ℝ) : Fin N → ℝ :=
  if ν = 0 then 0
  else if ν < β then
    (∑ q ∈ Icc 1 ν, multiScaleDiffOp L hp q (fun y yb ↦ ψ (ν - q) y t yb tbar) x xbar) +
      nonlinTerm ν x t xbar tbar
  else -(deriv (fun s ↦ ψ (ν - β) x t xbar s) tbar + inv_r_dr • ψ (ν - β) x t xbar tbar) +
    (∑ q ∈ Icc 1 ν, multiScaleDiffOp L hp q (fun y yb ↦ ψ (ν - q) y t yb tbar) x xbar) +
    nonlinTerm ν x t xbar tbar

/-- Global matching equation `(∂_t - M - L^(0)) ψ^(ν) = B^(ν)` across `(x, t, xbar, tbar)`. -/
def SolvesMatchingEqn (M : Matrix (Fin N) (Fin N) ℝ) (L : LinearDiffOp n m N) (hp : p ≤ n) (β : ℕ)
    (inv_r_dr : ℝ → ℝ) (ψ nonlinTerm : ℕ → TwoScaleField n p N) (ν : ℕ) : Prop :=
  ∀ x t xbar tbar, matchingLHS M L hp (ψ ν) x t xbar tbar =
    matchingRHS L hp β (inv_r_dr tbar) ψ nonlinTerm ν x t xbar tbar

/-- Right-hand side of the desingularized blow-up manifold equation on `{r = 0}`. -/
noncomputable def desingularizedRHS (M : Matrix (Fin N) (Fin N) ℝ) (L : LinearDiffOp n m N)
    (hp : p ≤ n) (β : ℕ) (inv_r_dr : ℝ) (ψ nonlinTerm : ℕ → TwoScaleField n p N)
    (x : CoordinateSpace n) (t : ℝ) (xbar : CoordinateSpace p) (tbar : ℝ) : Fin N → ℝ :=
  -inv_r_dr • ψ 0 x t xbar tbar - matchingLHS M L hp (ψ β) x t xbar tbar +
    (∑ q ∈ Icc 1 β, multiScaleDiffOp L hp q (fun y yb ↦ ψ (β - q) y t yb tbar) x xbar) +
    nonlinTerm β x t xbar tbar

/-- Single-scale blown-up evolution right-hand side evaluated at radius `r` on the composite
truncated two-scale ansatz `y ↦ ∑_{k=0}^β r^k ψ^(k)(y, t, xbar + r P(y - x), tbar)`. -/
noncomputable def blownUpTruncatedRHS (M : Matrix (Fin N) (Fin N) ℝ) (L : LinearDiffOp n m N)
    (hp : p ≤ n) (β : ℕ) (inv_r_dr : ℝ) (ψ nonlinTerm : ℕ → TwoScaleField n p N)
    (x : CoordinateSpace n) (t : ℝ) (xbar : CoordinateSpace p) (tbar r : ℝ) : Fin N → ℝ :=
  let ψComp : CoordinateSpace n → Fin N → ℝ := fun y ↦
    ∑ k ∈ range (β + 1), r ^ k • ψ k y t (xbar + r • unboundedProj p hp (y - x)) tbar
  (r ^ β)⁻¹ • (M.mulVec (ψComp x) + L.apply ψComp x -
    ∑ k ∈ range (β + 1), r ^ k • deriv (fun τ ↦ ψ k x τ xbar tbar) t +
    ∑ ν ∈ Icc 1 β, r ^ ν • nonlinTerm ν x t xbar tbar) - inv_r_dr • ψComp x

section MatchingLemmas
variable (M : Matrix (Fin N) (Fin N) ℝ) (L : LinearDiffOp n m N) (hp : p ≤ n)
theorem matchingLHS_def (Φ : TwoScaleField n p N) (x : CoordinateSpace n) (t : ℝ)
    (xbar : CoordinateSpace p) (tbar : ℝ) : matchingLHS M L hp Φ x t xbar tbar =
      deriv (fun τ ↦ Φ x τ xbar tbar) t - M.mulVec (Φ x t xbar tbar) -
        multiScaleDiffOp L hp 0 (fun y yb ↦ Φ y t yb tbar) x xbar := rfl
@[simp, grind =] theorem matchingRHS_zero (β : ℕ) (inv_r_dr : ℝ)
    (ψ nonlinTerm : ℕ → TwoScaleField n p N) (x : CoordinateSpace n) (t : ℝ)
    (xbar : CoordinateSpace p) (tbar : ℝ) :
    matchingRHS L hp β inv_r_dr ψ nonlinTerm 0 x t xbar tbar = 0 := rfl
theorem matchingRHS_of_pos_of_lt {β ν : ℕ} (hν0 : 1 ≤ ν) (hνβ : ν < β) (inv_r_dr : ℝ)
    (ψ nonlinTerm : ℕ → TwoScaleField n p N) (x : CoordinateSpace n) (t : ℝ)
    (xbar : CoordinateSpace p) (tbar : ℝ) :
    matchingRHS L hp β inv_r_dr ψ nonlinTerm ν x t xbar tbar =
      (∑ q ∈ Icc 1 ν, multiScaleDiffOp L hp q (fun y yb ↦ ψ (ν - q) y t yb tbar) x xbar) +
        nonlinTerm ν x t xbar tbar := by simp [matchingRHS, show ν ≠ 0 by omega, hνβ]
theorem matchingRHS_beta {β : ℕ} (hβ : 1 ≤ β) (inv_r_dr : ℝ)
    (ψ nonlinTerm : ℕ → TwoScaleField n p N) (x : CoordinateSpace n) (t : ℝ)
    (xbar : CoordinateSpace p) (tbar : ℝ) :
    matchingRHS L hp β inv_r_dr ψ nonlinTerm β x t xbar tbar =
      -(deriv (fun s ↦ ψ 0 x t xbar s) tbar + inv_r_dr • ψ 0 x t xbar tbar) +
        (∑ q ∈ Icc 1 β, multiScaleDiffOp L hp q (fun y yb ↦ ψ (β - q) y t yb tbar) x xbar) +
        nonlinTerm β x t xbar tbar := by simp [matchingRHS, show β ≠ 0 by omega]
@[simp, grind =] theorem solvesMatchingEqn_iff (β : ℕ) (inv_r_dr : ℝ → ℝ)
    (ψ nonlinTerm : ℕ → TwoScaleField n p N) (ν : ℕ) :
    SolvesMatchingEqn M L hp β inv_r_dr ψ nonlinTerm ν ↔
      ∀ x t xbar tbar, matchingLHS M L hp (ψ ν) x t xbar tbar =
        matchingRHS L hp β (inv_r_dr tbar) ψ nonlinTerm ν x t xbar tbar := Iff.rfl
theorem desingularizedRHS_def (β : ℕ) (inv_r_dr : ℝ) (ψ nonlinTerm : ℕ → TwoScaleField n p N)
    (x : CoordinateSpace n) (t : ℝ) (xbar : CoordinateSpace p) (tbar : ℝ) :
    desingularizedRHS M L hp β inv_r_dr ψ nonlinTerm x t xbar tbar =
      -inv_r_dr • ψ 0 x t xbar tbar - matchingLHS M L hp (ψ β) x t xbar tbar +
        (∑ q ∈ Icc 1 β, multiScaleDiffOp L hp q (fun y yb ↦ ψ (β - q) y t yb tbar) x xbar) +
        nonlinTerm β x t xbar tbar := rfl
theorem blownUpTruncatedRHS_def (β : ℕ) (inv_r_dr : ℝ) (ψ nonlinTerm : ℕ → TwoScaleField n p N)
    (x : CoordinateSpace n) (t : ℝ) (xbar : CoordinateSpace p) (tbar r : ℝ) :
    blownUpTruncatedRHS M L hp β inv_r_dr ψ nonlinTerm x t xbar tbar r =
      let ψComp : CoordinateSpace n → Fin N → ℝ := fun y ↦
        ∑ k ∈ range (β + 1), r ^ k • ψ k y t (xbar + r • unboundedProj p hp (y - x)) tbar
      (r ^ β)⁻¹ • (M.mulVec (ψComp x) + L.apply ψComp x -
        ∑ k ∈ range (β + 1), r ^ k • deriv (fun τ ↦ ψ k x τ xbar tbar) t +
        ∑ ν ∈ Icc 1 β, r ^ ν • nonlinTerm ν x t xbar tbar) - inv_r_dr • ψComp x := rfl
theorem matchingEqn_beta_iff_desingularized {β : ℕ} (hβ : 1 ≤ β) (inv_r_dr : ℝ)
    (ψ nonlinTerm : ℕ → TwoScaleField n p N) (x : CoordinateSpace n) (t : ℝ)
    (xbar : CoordinateSpace p) (tbar : ℝ) :
    matchingLHS M L hp (ψ β) x t xbar tbar =
        matchingRHS L hp β inv_r_dr ψ nonlinTerm β x t xbar tbar ↔
      deriv (fun s ↦ ψ 0 x t xbar s) tbar =
        desingularizedRHS M L hp β inv_r_dr ψ nonlinTerm x t xbar tbar := by
  rw [matchingRHS_beta L hp hβ, desingularizedRHS_def, neg_smul, ← sub_eq_zero,
    ← sub_eq_zero (a := deriv _ _)]
  exact ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [← h]; abel⟩
end MatchingLemmas

private lemma apply_sum_range (L : LinearDiffOp n m N) (f : ℕ → CoordinateSpace n → Fin N → ℝ)
    (hf : ∀ k, ContDiff ℝ m (f k)) (K : ℕ) (x : CoordinateSpace n) :
    L.apply (fun y ↦ ∑ k ∈ range K, f k y) x = ∑ k ∈ range K, L.apply (f k) x := by
  induction K with
  | zero => simp [show (fun _ : CoordinateSpace n ↦ (0 : Fin N → ℝ)) = 0 from rfl]
  | succ K ih =>
    simp only [sum_range_succ]; rw [show (fun y ↦ (∑ k ∈ range K, f k y) + f K y) =
      (fun y ↦ ∑ k ∈ range K, f k y) + f K from rfl,
      L.apply_add (ContDiff.sum fun k _ ↦ hf k) (hf K) x, ih]

private lemma sum_range_succ_eq_zero_add_Icc {G : Type*} [AddCommMonoid G] (K : ℕ) (f : ℕ → G) :
    (∑ k ∈ range (K + 1), f k) = f 0 + ∑ k ∈ Icc 1 K, f k := by
  rw [← sum_singleton (a := 0) f, ← sum_union (by simp)]
  exact congrArg (Finset.sum · f) (by ext; simp; omega)

private lemma continuous_sum_finset {ι E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℝ → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun r ↦ ∑ i ∈ s, f i r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma sum_product_split_beta {G : Type*} [AddCommMonoid G] (m β : ℕ) (g : ℕ → ℕ → G)
    (hg : ∀ q, m < q → ∀ k, g q k = 0) :
    (∑ pair ∈ Icc 1 m ×ˢ range (β + 1), g pair.1 pair.2) =
      (∑ ν ∈ Icc 1 β, ∑ q ∈ Icc 1 ν, g q (ν - q)) +
        ∑ pair ∈ (Icc 1 m ×ˢ range (β + 1)).filter (fun pair ↦ β < pair.1 + pair.2),
          g pair.1 pair.2 := by
  rw [← sum_filter_add_sum_filter_not (Icc 1 m ×ˢ range (β + 1)) (fun pair ↦ pair.1 + pair.2 ≤ β)]
  refine congrArg₂ (· + ·) ?_ (sum_congr (by ext; simp [not_le]) fun _ _ ↦ rfl)
  have hmax : (∑ pair ∈ (Icc 1 m ×ˢ range (β + 1)).filter (fun pair ↦ pair.1 + pair.2 ≤ β),
      g pair.1 pair.2) = ∑ pair ∈ (Icc 1 (max m β) ×ˢ range (β + 1)).filter
        (fun pair ↦ pair.1 + pair.2 ≤ β), g pair.1 pair.2 :=
    sum_subset (fun p hp' ↦ by
      simp only [mem_filter, mem_product, mem_Icc, mem_range] at hp' ⊢
      exact ⟨⟨⟨hp'.1.1.1, hp'.1.1.2.trans (le_max_left m β)⟩, hp'.1.2⟩, hp'.2⟩)
      fun p hp' hnot ↦ by
        simp only [mem_filter, mem_product, mem_Icc, mem_range] at hp' hnot
        exact hg p.1 (not_le.mp fun hle ↦ hnot ⟨⟨⟨hp'.1.1.1, hle⟩, hp'.1.2⟩, hp'.2⟩) p.2
  rw [hmax, sum_sigma' (Icc 1 β) (fun ν ↦ Icc 1 ν) (fun ν q ↦ g q (ν - q))]
  refine sum_nbij' (fun p ↦ ⟨p.1 + p.2, p.1⟩) (fun s ↦ (s.2, s.1 - s.2))
    (fun p hp' ↦ by
      simp only [mem_filter, mem_product, mem_Icc, mem_range, mem_sigma] at hp' ⊢
      refine ⟨⟨?_, hp'.2⟩, hp'.1.1.1, ?_⟩ <;> omega)
    (fun s hs ↦ by
      simp only [mem_sigma, mem_Icc, mem_filter, mem_product, mem_range] at hs ⊢
      refine ⟨⟨⟨hs.2.1, hs.2.2.trans (hs.1.2.trans (le_max_right m β))⟩, ?_⟩, ?_⟩ <;> omega)
    (fun _ _ ↦ by ext <;> dsimp; omega)
    (fun ⟨ν, q⟩ hs ↦ Sigma.ext (Nat.add_sub_of_le (mem_Icc.mp (mem_sigma.mp hs).2).2) HEq.rfl)
    (fun _ _ ↦ by dsimp; rw [Nat.add_sub_cancel_left])

section DesingularizedLimit
variable (M : Matrix (Fin N) (Fin N) ℝ) (L : LinearDiffOp n m N) (hp : p ≤ n) {β : ℕ}

/-- Exact algebraic cancellation of all singular powers `r^{-β}, ..., r^{-1}` in
`blownUpTruncatedRHS` for `r ≠ 0` whenever `ψ^(ν)` solves the matching equation for `ν < β`. -/
theorem blownUpTruncatedRHS_eq_of_solvesMatching (hβ : 1 ≤ β) (inv_r_dr : ℝ)
    (ψ nonlinTerm : ℕ → TwoScaleField n p N) (x : CoordinateSpace n) (t : ℝ)
    (xbar : CoordinateSpace p) (tbar : ℝ)
    (hSmooth : ∀ k ≤ β, ContDiff ℝ ∞
      (fun pair : CoordinateSpace n × CoordinateSpace p ↦ ψ k pair.1 t pair.2 tbar))
    (hMatch : ∀ ν < β, matchingLHS M L hp (ψ ν) x t xbar tbar =
      matchingRHS L hp β inv_r_dr ψ nonlinTerm ν x t xbar tbar) {r : ℝ} (hr : r ≠ 0) :
    blownUpTruncatedRHS M L hp β inv_r_dr ψ nonlinTerm x t xbar tbar r =
      desingularizedRHS M L hp β inv_r_dr ψ nonlinTerm x t xbar tbar -
        (∑ k ∈ Icc 1 β, r ^ k • (inv_r_dr • ψ k x t xbar tbar)) +
        ∑ pair ∈ (Icc 1 m ×ˢ range (β + 1)).filter (fun pair ↦ β < pair.1 + pair.2),
          r ^ (pair.1 + pair.2 - β) •
            multiScaleDiffOp L hp pair.1 (fun y yb ↦ ψ pair.2 y t yb tbar) x xbar := by
  let op (q k : ℕ) := multiScaleDiffOp L hp q (fun y yb ↦ ψ k y t yb tbar) x xbar
  let ψ₀ : ℕ → CoordinateSpace n → Fin N → ℝ := fun k y ↦
    if hk : k ≤ β then r ^ k • ψ k y t (xbar + r • unboundedProj p hp (y - x)) tbar else 0
  have hψ₀ (k : ℕ) : ContDiff ℝ m (ψ₀ k) := by
    dsimp only [ψ₀]; by_cases hk : k ≤ β <;> simp only [hk, ↓reduceDIte]
    · exact (((hSmooth k hk).comp (contDiff_twoScaleGraph hp r x xbar)).const_smul _).of_le
        (by simp)
    · exact contDiff_const
  have hComp : (fun y ↦ ∑ k ∈ range (β + 1),
      r ^ k • ψ k y t (xbar + r • unboundedProj p hp (y - x)) tbar) =
      fun y ↦ ∑ k ∈ range (β + 1), ψ₀ k y :=
    funext fun y ↦ sum_congr rfl fun k hk ↦ by simp [ψ₀, Nat.lt_succ_iff.mp (mem_range.mp hk)]
  have hterm (k : ℕ) (hk : k ∈ range (β + 1)) :
      L.apply (ψ₀ k) x = r ^ k • op 0 k + ∑ q ∈ Icc 1 m, r ^ (q + k) • op q k := by
    have hk' := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [show ψ₀ k = r ^ k • fun y ↦ ψ k y t (xbar + r • unboundedProj p hp (y - x)) tbar from
        funext fun y ↦ by simp [ψ₀, hk'], L.apply_smul,
      apply_comp_twoScale_self L hp (hSmooth k hk') r x xbar, sum_range_succ_eq_zero_add_Icc,
      smul_add, pow_zero, one_smul, smul_sum]
    exact congrArg (_ + ·) (sum_congr rfl fun q _ ↦ by rw [smul_smul, ← pow_add, add_comm])
  let gOp (q k : ℕ) : Fin N → ℝ := r ^ (q + k) • op q k
  have hL : L.apply (fun y ↦ ∑ k ∈ range (β + 1), ψ₀ k y) x =
      (∑ k ∈ range (β + 1), r ^ k • op 0 k) +
        (∑ ν ∈ Icc 1 β, r ^ ν • ∑ q ∈ Icc 1 ν, op q (ν - q)) +
        ∑ pair ∈ (Icc 1 m ×ˢ range (β + 1)).filter (fun pair ↦ β < pair.1 + pair.2),
          gOp pair.1 pair.2 := by
    rw [apply_sum_range L ψ₀ hψ₀, sum_congr rfl hterm, sum_add_distrib,
      ← sum_product_right' (Icc 1 m) (range (β + 1)) gOp,
      sum_product_split_beta m β gOp (fun q hq _ ↦ by
        dsimp only [gOp, op]; rw [multiScaleDiffOp_eq_zero_of_gt L hp hq, smul_zero]), add_assoc]
    refine congrArg (_ + ·) (congrArg (· + _) (sum_congr rfl fun ν _ ↦ ?_))
    rw [smul_sum]; exact sum_congr rfl fun q hq ↦ by
      dsimp only [gOp]; rw [Nat.add_sub_of_le (mem_Icc.mp hq).2]
  have hBase : (∑ k ∈ range (β + 1),
      r ^ k • ψ k x t (xbar + r • unboundedProj p hp (x - x)) tbar) =
      ∑ k ∈ range (β + 1), r ^ k • ψ k x t xbar tbar := sum_congr rfl fun _ _ ↦ by simp
  have hM : M.mulVec (∑ k ∈ range (β + 1), r ^ k • ψ k x t xbar tbar) =
      ∑ k ∈ range (β + 1), r ^ k • M.mulVec (ψ k x t xbar tbar) := by
    change (Matrix.mulVecLin M) _ = _; rw [map_sum]; simp
  let B' (ν : ℕ) : Fin N → ℝ :=
    if ν = 0 then 0 else (∑ q ∈ Icc 1 ν, op q (ν - q)) + nonlinTerm ν x t xbar tbar
  have hBsum : (∑ ν ∈ Icc 1 β, r ^ ν • ∑ q ∈ Icc 1 ν, op q (ν - q)) +
      (∑ ν ∈ Icc 1 β, r ^ ν • nonlinTerm ν x t xbar tbar) =
      ∑ ν ∈ range (β + 1), r ^ ν • B' ν := by
    rw [sum_range_succ_eq_zero_add_Icc, show B' 0 = 0 from rfl, smul_zero, zero_add,
      ← sum_add_distrib]
    exact sum_congr rfl fun ν hν ↦ by
      simp only [B', show ν ≠ 0 by have := (mem_Icc.mp hν).1; omega, ↓reduceIte, smul_add]
  have hCore : (∑ ν ∈ range (β + 1), r ^ ν • M.mulVec (ψ ν x t xbar tbar)) +
      (∑ ν ∈ range (β + 1), r ^ ν • op 0 ν) -
      (∑ ν ∈ range (β + 1), r ^ ν • deriv (fun τ ↦ ψ ν x τ xbar tbar) t) +
      ((∑ ν ∈ Icc 1 β, r ^ ν • ∑ q ∈ Icc 1 ν, op q (ν - q)) +
        ∑ ν ∈ Icc 1 β, r ^ ν • nonlinTerm ν x t xbar tbar) =
      r ^ β • (B' β - matchingLHS M L hp (ψ β) x t xbar tbar) := by
    rw [hBsum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib,
      show (∑ ν ∈ range (β + 1), (r ^ ν • M.mulVec (ψ ν x t xbar tbar) + r ^ ν • op 0 ν -
          r ^ ν • deriv (fun τ ↦ ψ ν x τ xbar tbar) t + r ^ ν • B' ν)) =
        ∑ ν ∈ range (β + 1), r ^ ν • (B' ν - matchingLHS M L hp (ψ ν) x t xbar tbar) from
        sum_congr rfl fun ν _ ↦ by
          rw [← smul_add, ← smul_sub, ← smul_add, matchingLHS_def]; congr 1; abel,
      sum_range_succ, sum_eq_zero fun ν hν ↦ by
        have hlt := mem_range.mp hν
        have hB' : B' ν = matchingRHS L hp β inv_r_dr ψ nonlinTerm ν x t xbar tbar := by
          by_cases h0 : ν = 0 <;> simp [B', matchingRHS, h0, hlt, op]
        rw [hB', hMatch ν hlt, sub_self, smul_zero], zero_add]
  have hTail : (r ^ β)⁻¹ • (∑ pair ∈ (Icc 1 m ×ˢ range (β + 1)).filter
      (fun pair ↦ β < pair.1 + pair.2), gOp pair.1 pair.2) =
      ∑ pair ∈ (Icc 1 m ×ˢ range (β + 1)).filter (fun pair ↦ β < pair.1 + pair.2),
        r ^ (pair.1 + pair.2 - β) • op pair.1 pair.2 := by
    rw [smul_sum]; refine sum_congr rfl fun pair hp' ↦ ?_
    dsimp only [gOp]; rw [smul_smul]
    have hpow : (r ^ β)⁻¹ * r ^ (pair.1 + pair.2) = r ^ (pair.1 + pair.2 - β) := by
      conv_lhs => rw [← Nat.add_sub_of_le (mem_filter.mp hp').2.le, pow_add]
      exact inv_mul_cancel_left₀ (pow_ne_zero β hr) _
    rw [hpow]
  rw [blownUpTruncatedRHS_def]; dsimp only; rw [hComp, hL, hBase, hM,
    show ∀ a b c d e f : Fin N → ℝ, a + (b + c + d) - e + f =
      (a + b - e + (c + f)) + d from fun _ _ _ _ _ _ ↦ by abel,
    hCore, smul_add, inv_smul_smul₀ (pow_ne_zero β hr), hTail,
    sum_range_succ_eq_zero_add_Icc β (fun k ↦ r ^ k • ψ k x t xbar tbar), pow_zero, one_smul,
    smul_add, smul_sum, show (∑ k ∈ Icc 1 β, inv_r_dr • r ^ k • ψ k x t xbar tbar) =
      ∑ k ∈ Icc 1 β, r ^ k • (inv_r_dr • ψ k x t xbar tbar) from
      sum_congr rfl fun _ _ ↦ smul_comm _ _ _,
    show B' β = (∑ q ∈ Icc 1 β, op q (β - q)) + nonlinTerm β x t xbar tbar by
      simp [B', show β ≠ 0 by omega], desingularizedRHS_def, neg_smul]
  dsimp only [op]; abel

/-- As `r → 0` (`𝓝[≠] 0`), `blownUpTruncatedRHS` converges to `desingularizedRHS`. -/
theorem tendsto_blownUpTruncatedRHS_nhdsWithin_zero (hβ : 1 ≤ β) (inv_r_dr : ℝ)
    (ψ nonlinTerm : ℕ → TwoScaleField n p N) (x : CoordinateSpace n) (t : ℝ)
    (xbar : CoordinateSpace p) (tbar : ℝ)
    (hSmooth : ∀ k ≤ β, ContDiff ℝ ∞
      (fun pair : CoordinateSpace n × CoordinateSpace p ↦ ψ k pair.1 t pair.2 tbar))
    (hMatch : ∀ ν < β, matchingLHS M L hp (ψ ν) x t xbar tbar =
      matchingRHS L hp β inv_r_dr ψ nonlinTerm ν x t xbar tbar) :
    Tendsto (blownUpTruncatedRHS M L hp β inv_r_dr ψ nonlinTerm x t xbar tbar)
      (𝓝[≠] 0) (𝓝 (desingularizedRHS M L hp β inv_r_dr ψ nonlinTerm x t xbar tbar)) := by
  let P : ℝ → Fin N → ℝ := fun r ↦
    desingularizedRHS M L hp β inv_r_dr ψ nonlinTerm x t xbar tbar -
      (∑ k ∈ Icc 1 β, r ^ k • (inv_r_dr • ψ k x t xbar tbar)) +
      ∑ pair ∈ (Icc 1 m ×ˢ range (β + 1)).filter (fun pair ↦ β < pair.1 + pair.2),
        r ^ (pair.1 + pair.2 - β) •
          multiScaleDiffOp L hp pair.1 (fun y yb ↦ ψ pair.2 y t yb tbar) x xbar
  have hP_cont : Continuous P :=
    (continuous_const.sub (continuous_sum_finset _ fun k _ ↦
      (continuous_pow k).smul continuous_const)).add (continuous_sum_finset _ fun pair _ ↦
        (continuous_pow (pair.1 + pair.2 - β)).smul continuous_const)
  have hP0 : P 0 = desingularizedRHS M L hp β inv_r_dr ψ nonlinTerm x t xbar tbar := by
    dsimp only [P]
    rw [sum_eq_zero fun k hk ↦ by rw [mem_Icc] at hk; rw [zero_pow (by omega), zero_smul],
      sum_eq_zero fun pair hp' ↦ by rw [mem_filter] at hp'; rw [zero_pow (by omega), zero_smul],
      sub_zero, add_zero]
  have hTend : Tendsto P (𝓝[≠] 0) (𝓝 (P 0)) := (hP_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [hP0] at hTend; refine hTend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (blownUpTruncatedRHS_eq_of_solvesMatching M L hp hβ inv_r_dr ψ nonlinTerm x t xbar tbar
    hSmooth hMatch hr).symm

/-- Full blown-up PDE residual converges as `r → 0` (`𝓝[≠] 0`) to
`desingularizedRHS - ∂_{tbar} ψ^(0)`. -/
theorem tendsto_blownUpTruncatedResidual_nhdsWithin_zero (hβ : 1 ≤ β) (inv_r_dr : ℝ)
    (ψ nonlinTerm : ℕ → TwoScaleField n p N) (x : CoordinateSpace n) (t : ℝ)
    (xbar : CoordinateSpace p) (tbar : ℝ)
    (hSmooth : ∀ k ≤ β, ContDiff ℝ ∞
      (fun pair : CoordinateSpace n × CoordinateSpace p ↦ ψ k pair.1 t pair.2 tbar))
    (hMatch : ∀ ν < β, matchingLHS M L hp (ψ ν) x t xbar tbar =
      matchingRHS L hp β inv_r_dr ψ nonlinTerm ν x t xbar tbar) :
    Tendsto (fun r ↦ blownUpTruncatedRHS M L hp β inv_r_dr ψ nonlinTerm x t xbar tbar r -
        (deriv (fun s ↦ ψ 0 x t xbar s) tbar +
          ∑ k ∈ Icc 1 β, r ^ k • (deriv (fun s ↦ ψ k x t xbar s) tbar +
            ((k : ℝ) * inv_r_dr) • ψ k x t xbar tbar))) (𝓝[≠] 0)
      (𝓝 (desingularizedRHS M L hp β inv_r_dr ψ nonlinTerm x t xbar tbar -
        deriv (fun s ↦ ψ 0 x t xbar s) tbar)) := by
  let S : ℝ → Fin N → ℝ := fun r ↦ deriv (fun s ↦ ψ 0 x t xbar s) tbar +
    ∑ k ∈ Icc 1 β, r ^ k • (deriv (fun s ↦ ψ k x t xbar s) tbar +
      ((k : ℝ) * inv_r_dr) • ψ k x t xbar tbar)
  have hSlowCont : Continuous S := continuous_const.add
    (continuous_sum_finset _ fun k _ ↦ (continuous_pow k).smul continuous_const)
  have hSlow0 : S 0 = deriv (fun s ↦ ψ 0 x t xbar s) tbar := by
    dsimp only [S]
    rw [sum_eq_zero fun k hk ↦ by
      rw [mem_Icc] at hk; rw [zero_pow (by omega), zero_smul], add_zero]
  have hTend : Tendsto S (𝓝[≠] 0) (𝓝 (S 0)) := (hSlowCont.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [hSlow0] at hTend
  exact (tendsto_blownUpTruncatedRHS_nhdsWithin_zero M L hp hβ inv_r_dr ψ nonlinTerm x t xbar tbar
    hSmooth hMatch).sub hTend
end DesingularizedLimit
end MatchingHierarchy

end Papers.arxiv_2302_06343
