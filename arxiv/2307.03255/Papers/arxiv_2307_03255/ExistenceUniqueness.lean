module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adolf Mirotin, "Some remarks on the
   solution of the cell growth equation", arXiv:2307.03255 (v1), https://arxiv.org/abs/2307.03255v1,
   DOI: https://doi.org/10.1098/rspa.2023.0534. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.DysonPhillips
public import PaperLib.Analysis.Semigroups.TranslationGroup
public import Papers.arxiv_2307_03255.ChangeOfVariables

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Existence, Uniqueness, and Dyson–Phillips Series for the Cell Growth Equation

Section 2 of A. R. Mirotin, *Some remarks on the solution of the cell growth equation*
(`arXiv:2307.03255v1`), on $X = L^p(\mathbb{R})$ ($1 \le p < \infty$) and
$X = C_{\mathrm{ub}}(\mathbb{R})$. Under $n(x, t) = e^{-(b + \mu) t} u(x, t)$ and zero extension
to $x \le 0$, $\partial_t u(x, t) = -g \partial_x u(x, t) + b \alpha^2 u(\alpha x, t)$ becomes
$u'(t) = G u(t)$, $u(0) = u_0$ in $X$ for $G = -g \frac{d}{dx} + \mathcal{H}$, where
$(\mathcal{H} f)(x) = b \alpha^2 f(\alpha x)$ perturbs $(S_0(t) f)(x) = f(x - g t)$.

## Main declarations

* `lpPantographOp`, `norm_lpPantographOp`, `norm_l1PantographOp`, `lpCellGrowthGroup`,
  `lpDysonTerm`, `lpSolution`
* `bucPantographOp`, `norm_bucPantographOp`, `bucCellGrowthGroup`, `bucDysonTerm`, `bucSolution`,
  `bucSolution_val_eq_tsum`, `abs_bucSolution_val_le_exp_mul_sSup_Ici`,
  `isWholeLineCauchySolution_bucSolution`, `isTransformedIBVPSolution_bucSolution`,
  `isCellGrowthIBVPSolution_gaugeTransform_bucSolution`
* `cellGrowth_existence_uniqueness_lp`, `cellGrowth_existence_uniqueness_buc`,
  `bucZeroNonpos`, `cellGrowth_existence_uniqueness_buc_of_apply_zero`,
  `exists_buc_probDensity_incompatible_at_zero`,
  `norm_lpSolution_sub_sum_lpDysonTerm_le`,
  `norm_l1Solution_sub_sum_lpDysonTerm_le_of_integral_eq_one`,
  `norm_bucSolution_sub_sum_bucDysonTerm_le`,
  `exists_buc_probDensity_remark_remainder_counterexample`

## Source correspondence

* $\mathcal{H}$, $G$, Footnote 1 (Section 2): `lpPantographOp`, `norm_lpPantographOp`,
  `norm_l1PantographOp`, `lpCellGrowthGroup`, `mem_lpCellGrowthGroup_domain_iff`,
  `lpCellGrowthGroup_generator_apply`, `bucPantographOp`, `norm_bucPantographOp`,
  `bucCellGrowthGroup`, `mem_bucCellGrowthGroup_domain_iff`, `bucCellGrowthGroup_generator_apply`.
* `\label{SOL}`, `\label{SOL2}`:
  `lpSolution`, `isClassicalSolution_lpSolution`, `lpSolution_eq_of_isClassicalSolution`,
  `isMildSolution_lpSolution`, `lpSolution_eq_of_isMildSolution`, `lpDysonTerm`,
  `norm_lpDysonTerm_le`, `lpDysonTerm_succ_apply`, `lpCellGrowthGroup_eq_tsum_lpDysonTerm`,
  `lpSolution_eq_tsum_lpDysonTerm`, `bucSolution`, `isClassicalSolution_bucSolution`,
  `isMildSolution_bucSolution`, `bucDysonTerm_succ_val_apply`, `bucSolution_val_eq_tsum`,
  `isTransformedIBVPSolution_bucSolution`, `isCellGrowthIBVPSolution_gaugeTransform_bucSolution`.
* Positivity, Theorem 2.1, Remark 1:
  `lpSolution_mem_lpNonnegCone`, `lpSolution_mem_lpSupportIciZeroSubmodule`,
  `exists_ac_representative_lpSolution_zero_nonpos`, `norm_lpSolution_le`, `norm_l1Solution_le`,
  `bucSolution_mem_bucNonnegCone`, `bucSolution_zero_val_eq_zero`,
  `abs_bucSolution_val_le_exp_mul_sSup_Ici`, `cellGrowth_existence_uniqueness_lp`,
  `cellGrowth_existence_uniqueness_buc`, `cellGrowth_existence_uniqueness_buc_of_apply_zero`,
  `exists_buc_probDensity_incompatible_at_zero`,
  `norm_lpSolution_sub_sum_lpDysonTerm_le`,
  `norm_l1Solution_sub_sum_lpDysonTerm_le_of_integral_eq_one`,
  `norm_bucSolution_sub_sum_bucDysonTerm_le`,
  `exists_buc_probDensity_remark_remainder_counterexample`.

## Formalization Notes

* **Theorem 2.1 on $C_{\mathrm{ub}}(\mathbb{R})$ (`arXiv:2307.03255v1`, Section 2)**: Combining
  initial condition `u(x, 0) = n₀(x)` (`x ≥ 0`) with boundary condition `u(0, t) = 0` (`t ≥ 0`) at
  `(0, 0)` requires `n₀(0) = 0` (automatic under the standing zero-extension convention `n₀(x) = 0`
  for `x ≤ 0`, and invisible on $L^p(\mathbb{R})$ where `{0}` is null, whereas a non-negative
  density in $C_{\mathrm{ub}}(\mathbb{R})$ with `n₀(0) > 0` admits neither a continuous zero
  cutoff at `0` nor any space-time function satisfying both conditions; see
  `cellGrowth_existence_uniqueness_buc_of_apply_zero` and
  `exists_buc_probDensity_incompatible_at_zero`).
* **Remark 1 (`arXiv:2307.03255v1`, Section 2)**: Applying `(13.2.6)` of Hille–Phillips to
  $u(\cdot, t) = S(t) u_0$, the displayed bound omits $\|u_0\|_X$. On $L^1(\mathbb{R})$, unit-mass
  non-negative densities have $\|u_0\|_{L^1} = 1$, whereas on $C_{\mathrm{ub}}(\mathbb{R})$ a
  smooth compactly supported probability density in $(0, \infty)$ can violate the unscaled bound
  (`exists_buc_probDensity_remark_remainder_counterexample`). -/

public section
noncomputable section
open Set Filter MeasureTheory TauCeti.Semigroups OperatorSemigroup
open scoped ENNReal NNReal Topology BoundedContinuousFunction OperatorSemigroup

namespace Papers.arxiv_2307_03255

private abbrev LpR (p : ℝ≥0∞) := Lp ℝ p (volume : Measure ℝ)

section GroupCauchyHelpers
private lemma linearPMap_congr_apply {X : Type*} [AddCommGroup X] [Module ℝ X]
    {P Q : X →ₗ.[ℝ] X} (h : P = Q) {x : X} (hxP : x ∈ P.domain) (hxQ : x ∈ Q.domain) :
    P ⟨x, hxP⟩ = Q ⟨x, hxQ⟩ := by subst h; rfl
private lemma isMildSolution_congr_Ici {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : X →ₗ.[ℝ] X} {x : X} {u w : ℝ → X} (hu : IsMildSolution A x u)
    (heq : EqOn u w (Ici 0)) : IsMildSolution A x w := by
  rw [isMildSolution_iff] at hu ⊢; obtain ⟨hcomp, hcont, h0, hint⟩ := hu
  refine ⟨hcomp, hcont.congr fun t ht ↦ (heq ht).symm, (heq self_mem_Ici).symm.trans h0,
    fun t ht ↦ ?_⟩; obtain ⟨hut, hmap⟩ := hint t ht
  have hi : (∫ s in Ioc 0 t, u s) = ∫ s in Ioc 0 t, w s :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ heq hs.1.le
  exact ⟨hi ▸ hut,
    (congrArg A (Subtype.ext hi.symm)).trans (hmap.trans (congrArg (· - x) (heq ht)))⟩
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
private lemma group_isClassicalSolution_orbit (U : StronglyContinuousGroup X) {x : X}
    (hx : x ∈ U.domain) : IsClassicalSolution U.generator x (fun t ↦ U t x) := by
  have hs := U.toSemigroup.isClassicalSolution_realOperator ⟨x, U.domain_def ▸ hx⟩
  rw [← U.generator_def, ← isInhomogeneousClassicalSolution_zero_iff] at hs
  exact isInhomogeneousClassicalSolution_zero_iff.mp (hs.congr (fun _ _ ↦ rfl) fun t ht ↦
    DFunLike.congr_fun (U.toSemigroup_realOperator_of_nonneg ht) x)
private lemma group_eq_orbit_of_isClassicalSolution (U : StronglyContinuousGroup X) {x : X}
    {v : ℝ → X} (hv : IsClassicalSolution U.generator x v) {t : ℝ} (ht : 0 ≤ t) : v t = U t x := by
  rw [U.generator_def] at hv; rw [hv.eq_realOperator ht, U.toSemigroup_realOperator_of_nonneg ht]
private lemma group_isMildSolution_orbit (U : StronglyContinuousGroup X) (x : X) :
    IsMildSolution U.generator x (fun t ↦ U t x) :=
  isMildSolution_congr_Ici (U.generator_def ▸ U.toSemigroup.isMildSolution_realOperator x)
    fun _ ht ↦ DFunLike.congr_fun (U.toSemigroup_realOperator_of_nonneg ht) x
private lemma group_eq_orbit_of_isMildSolution (U : StronglyContinuousGroup X) {x : X}
    {v : ℝ → X} (hv : IsMildSolution U.generator x v) {t : ℝ} (ht : 0 ≤ t) : v t = U t x := by
  rw [U.generator_def] at hv; rw [hv.eq_realOperator ht, U.toSemigroup_realOperator_of_nonneg ht]
end GroupCauchyHelpers

/-! ### 1. Pantograph operator, perturbed $C_0$-group, and Dyson–Phillips on $L^p(\mathbb{R})$ -/

/-- Bounded pantograph operator `(H f)(x) = b α² f(α x)` on `L^p(ℝ)` (`1 ≤ p < ∞`, `0 < α`). -/
def lpPantographOp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (b α : ℝ) (hα : 0 < α) :
    Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ) :=
  lpScaleCLM p hp (b * α ^ 2) α hα
theorem lpPantographOp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (b α : ℝ) (hα : 0 < α) :
    lpPantographOp p hp b α hα = lpScaleCLM p hp (b * α ^ 2) α hα := by rfl
/-- Almost-everywhere formula `(lpPantographOp p hp b α hα f) x = b * α ^ 2 * f (α * x)`. -/
theorem coeFn_lpPantographOp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (b α : ℝ) (hα : 0 < α)
    (f : Lp ℝ p (volume : Measure ℝ)) :
    (lpPantographOp p hp b α hα f : ℝ → ℝ) =ᵐ[volume] fun x ↦ b * α ^ 2 * (f : ℝ → ℝ) (α * x) :=
  coeFn_lpScaleCLM p hp (b * α ^ 2) α hα f
private lemma abs_mul_sq_mul_rpow_neg_inv {b α r : ℝ} (hα : 0 < α) :
    |b * α ^ 2| * α ^ (-(1 / r)) = |b| * α ^ (2 - 1 / r) := by
  rw [abs_mul, abs_of_nonneg (sq_nonneg α), ← Real.rpow_two α, mul_assoc, ← Real.rpow_add hα,
    ← sub_eq_add_neg]
@[simp, grind =] theorem norm_lpPantographOp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (b α : ℝ) (hα : 0 < α) (f : Lp ℝ p (volume : Measure ℝ)) :
    ‖lpPantographOp p hp b α hα f‖ = |b| * α ^ (2 - 1 / p.toReal) * ‖f‖ := by
  rw [lpPantographOp_def, norm_lpScaleCLM_apply, abs_mul_sq_mul_rpow_neg_inv hα]
/-- Exact operator norm `‖lpPantographOp p hp b α hα‖ = |b| * α ^ (2 - 1 / p.toReal)`. -/
@[simp, grind =] theorem norm_lpPantographOp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (b α : ℝ)
    (hα : 0 < α) : ‖lpPantographOp p hp b α hα‖ = |b| * α ^ (2 - 1 / p.toReal) := by
  rw [lpPantographOp_def, norm_lpScaleCLM, abs_mul_sq_mul_rpow_neg_inv hα]
theorem norm_lpPantographOp_of_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) {b : ℝ} (hb : 0 ≤ b)
    (α : ℝ) (hα : 0 < α) : ‖lpPantographOp p hp b α hα‖ = b * α ^ (2 - 1 / p.toReal) := by
  rw [norm_lpPantographOp, abs_of_nonneg hb]
/-- Exact operator norm `‖lpPantographOp 1 _ b α hα‖ = b * α` on `L¹(ℝ)` when `0 ≤ b`. -/
theorem norm_l1PantographOp {b : ℝ} (hb : 0 ≤ b) (α : ℝ) (hα : 0 < α) :
    ‖lpPantographOp 1 ENNReal.one_ne_top b α hα‖ = b * α := by
  rw [norm_lpPantographOp_of_nonneg 1 ENNReal.one_ne_top hb α hα, ENNReal.toReal_one]; norm_num
/-- Perturbed $C_0$-group `S(t)` on `L^p(ℝ)` (`1 ≤ p < ∞`, `0 < α`) generated by `-g d/dx + H`. -/
def lpCellGrowthGroup (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g b α : ℝ) (hα : 0 < α) :
    StronglyContinuousGroup (Lp ℝ p (volume : Measure ℝ)) :=
  (lpShiftGroup p hp g).perturb (lpPantographOp p hp b α hα)
theorem lpCellGrowthGroup_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g b α : ℝ) (hα : 0 < α) :
    lpCellGrowthGroup p hp g b α hα =
      (lpShiftGroup p hp g).perturb (lpPantographOp p hp b α hα) := by rfl
@[simp] theorem lpCellGrowthGroup_domain (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g b α : ℝ)
    (hα : 0 < α) : (lpCellGrowthGroup p hp g b α hα).domain = (lpShiftGroup p hp g).domain :=
  (lpShiftGroup p hp g).perturb_domain (lpPantographOp p hp b α hα)
/-- Domain characterization of `lpCellGrowthGroup` (`g ≠ 0`) via `HasLocallyACDerivLp`. -/
theorem mem_lpCellGrowthGroup_domain_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) {g : ℝ}
    (hg : g ≠ 0) (b α : ℝ) (hα : 0 < α) (f : Lp ℝ p (volume : Measure ℝ)) :
    f ∈ (lpCellGrowthGroup p hp g b α hα).domain ↔
      ∃ f' : Lp ℝ p (volume : Measure ℝ), HasLocallyACDerivLp p f f' := by
  rw [lpCellGrowthGroup_domain, mem_lpShiftGroup_domain_iff p hp hg f]
@[simp] theorem lpCellGrowthGroup_generator (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g b α : ℝ)
    (hα : 0 < α) : (lpCellGrowthGroup p hp g b α hα).generator =
      (lpPantographOp p hp b α hα :
        Lp ℝ p (volume : Measure ℝ) →ₗ[ℝ] Lp ℝ p (volume : Measure ℝ)) +ᵥ
        (lpShiftGroup p hp g).generator :=
  (lpShiftGroup p hp g).perturb_generator (lpPantographOp p hp b α hα)
private lemma lpCellGrowthGroup_toSemigroup_gen (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (g b α : ℝ) (hα : 0 < α) : (lpCellGrowthGroup p hp g b α hα).toSemigroup.generator =
      (lpPantographOp p hp b α hα : LpR p →ₗ[ℝ] LpR p) +ᵥ
        (lpShiftGroup p hp g).toSemigroup.generator :=
  (lpShiftGroup p hp g).perturb_toSemigroup_generator (lpPantographOp p hp b α hα)
/-- Explicit action `G f = -g • f' + H f` of `(lpCellGrowthGroup p hp g b α hα).generator`. -/
theorem lpCellGrowthGroup_generator_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g b α : ℝ)
    (hα : 0 < α) {f f' : Lp ℝ p (volume : Measure ℝ)} (hf : HasLocallyACDerivLp p f f') :
    (lpCellGrowthGroup p hp g b α hα).generator ⟨f, by
      rw [StronglyContinuousGroup.generator_domain, lpCellGrowthGroup_domain]
      exact hf.mem_lpShiftGroup_domain hp g⟩ = -g • f' + lpPantographOp p hp b α hα f := by
  rw [linearPMap_congr_apply (lpCellGrowthGroup_generator p hp g b α hα) _
      (by rw [LinearPMap.vadd_domain, StronglyContinuousGroup.generator_domain]
          exact hf.mem_lpShiftGroup_domain hp g),
    LinearPMap.vadd_apply, ContinuousLinearMap.coe_coe, lpShiftGroup_generator_apply p hp g hf,
    add_comm]
/-- The `n`-th Dyson–Phillips operator `S_n(t)` on `L^p(ℝ)` (`1 ≤ p < ∞`, `0 < α`). -/
def lpDysonTerm (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g b α : ℝ) (hα : 0 < α) (n : ℕ) (t : ℝ) :
    Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ) :=
  (lpShiftGroup p hp g).toSemigroup.dysonPhillipsTerm (lpPantographOp p hp b α hα) n t
theorem lpDysonTerm_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g b α : ℝ) (hα : 0 < α)
    (n : ℕ) (t : ℝ) : lpDysonTerm p hp g b α hα n t =
      (lpShiftGroup p hp g).toSemigroup.dysonPhillipsTerm (lpPantographOp p hp b α hα) n t := by rfl
theorem lpDysonTerm_zero_of_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g b α : ℝ)
    (hα : 0 < α) {t : ℝ} (ht : 0 ≤ t) : lpDysonTerm p hp g b α hα 0 t = lpShiftGroup p hp g t := by
  rw [lpDysonTerm_def, StronglyContinuousSemigroup.dysonPhillipsTerm_zero,
    (lpShiftGroup p hp g).toSemigroup_realOperator_of_nonneg ht]
@[simp] theorem lpDysonTerm_succ_zero_right (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g b α : ℝ)
    (hα : 0 < α) (n : ℕ) : lpDysonTerm p hp g b α hα (n + 1) 0 = 0 := by
  rw [lpDysonTerm_def, StronglyContinuousSemigroup.dysonPhillipsTerm_succ_zero_right]
/-- Orbit solution `u(t) = S(t) u₀` in `L^p(ℝ)` (`1 ≤ p < ∞`, `0 < α`). -/
def lpSolution (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g b α : ℝ) (hα : 0 < α)
    (u₀ : Lp ℝ p (volume : Measure ℝ)) (t : ℝ) : Lp ℝ p (volume : Measure ℝ) :=
  lpCellGrowthGroup p hp g b α hα t u₀
theorem lpSolution_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g b α : ℝ) (hα : 0 < α)
    (u₀ : Lp ℝ p (volume : Measure ℝ)) (t : ℝ) :
    lpSolution p hp g b α hα u₀ t = lpCellGrowthGroup p hp g b α hα t u₀ := by rfl
@[simp, grind =] theorem lpSolution_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g b α : ℝ)
    (hα : 0 < α) (u₀ : Lp ℝ p (volume : Measure ℝ)) : lpSolution p hp g b α hα u₀ 0 = u₀ :=
  (lpCellGrowthGroup p hp g b α hα).map_zero_apply u₀
/-- Classical Cauchy problem solvability on `L^p(ℝ)` for `u₀ ∈ (lpShiftGroup p hp g).domain`. -/
theorem isClassicalSolution_lpSolution (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g b α : ℝ)
    (hα : 0 < α) {u₀ : Lp ℝ p (volume : Measure ℝ)} (hu₀ : u₀ ∈ (lpShiftGroup p hp g).domain) :
    IsClassicalSolution (lpCellGrowthGroup p hp g b α hα).generator u₀
      (lpSolution p hp g b α hα u₀) :=
  group_isClassicalSolution_orbit (lpCellGrowthGroup p hp g b α hα)
    ((lpCellGrowthGroup_domain p hp g b α hα).symm ▸ hu₀)
/-- Uniqueness of classical solutions of `u'(t) = G u(t)`, `u(0) = u₀` on `L^p(ℝ)` over `[0, ∞)`. -/
theorem lpSolution_eq_of_isClassicalSolution (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g b α : ℝ)
    (hα : 0 < α) {u₀ : Lp ℝ p (volume : Measure ℝ)} {v : ℝ → Lp ℝ p (volume : Measure ℝ)}
    (hv : IsClassicalSolution (lpCellGrowthGroup p hp g b α hα).generator u₀ v) {t : ℝ}
    (ht : 0 ≤ t) : v t = lpSolution p hp g b α hα u₀ t :=
  group_eq_orbit_of_isClassicalSolution (lpCellGrowthGroup p hp g b α hα) hv ht
/-- Mild Cauchy problem solvability on `L^p(ℝ)` for every `u₀ ∈ L^p(ℝ)`. -/
theorem isMildSolution_lpSolution (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g b α : ℝ) (hα : 0 < α)
    (u₀ : Lp ℝ p (volume : Measure ℝ)) :
    IsMildSolution (lpCellGrowthGroup p hp g b α hα).generator u₀ (lpSolution p hp g b α hα u₀) :=
  group_isMildSolution_orbit (lpCellGrowthGroup p hp g b α hα) u₀
/-- Uniqueness of mild solutions of `u'(t) = G u(t)`, `u(0) = u₀` on `L^p(ℝ)` over `[0, ∞)`. -/
theorem lpSolution_eq_of_isMildSolution (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g b α : ℝ)
    (hα : 0 < α) {u₀ : Lp ℝ p (volume : Measure ℝ)} {v : ℝ → Lp ℝ p (volume : Measure ℝ)}
    (hv : IsMildSolution (lpCellGrowthGroup p hp g b α hα).generator u₀ v) {t : ℝ} (ht : 0 ≤ t) :
    v t = lpSolution p hp g b α hα u₀ t :=
  group_eq_orbit_of_isMildSolution (lpCellGrowthGroup p hp g b α hα) hv ht
/-- Recursive Bochner-integral identity `S_{n+1}(t) u₀ = ∫₀ᵗ S₀(t - s) H S_n(s) u₀ ds` (`0 ≤ t`). -/
theorem lpDysonTerm_succ_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g b α : ℝ) (hα : 0 < α)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (u₀ : Lp ℝ p (volume : Measure ℝ)) :
    lpDysonTerm p hp g b α hα (n + 1) t u₀ = ∫ s in Ioc 0 t, lpShiftGroup p hp g (t - s)
      (lpPantographOp p hp b α hα (lpDysonTerm p hp g b α hα n s u₀)) := by
  rw [lpDysonTerm_def, (lpShiftGroup p hp g).toSemigroup.dysonPhillipsTerm_succ_apply
    (lpPantographOp p hp b α hα) n ht u₀]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  rw [(lpShiftGroup p hp g).toSemigroup_realOperator_of_nonneg (sub_nonneg.mpr hs.2),
    ← lpDysonTerm_def]
/-- Factorial operator-norm bound `‖S_n(t)‖ ≤ ‖H‖ ^ n * t ^ n / n!` on `L^p(ℝ)` (`0 ≤ t`). -/
theorem norm_lpDysonTerm_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g b α : ℝ) (hα : 0 < α)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : ‖lpDysonTerm p hp g b α hα n t‖ ≤
      ‖lpPantographOp p hp b α hα‖ ^ n * t ^ n / (n.factorial : ℝ) :=
  (lpShiftGroup p hp g).toSemigroup.norm_dysonPhillipsTerm_le_of_hasGrowthBound_zero_one
    (lpShiftGroup_hasGrowthBound p hp g).toSemigroup (lpPantographOp p hp b α hα) n ht
theorem summable_lpDysonTerm (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g b α : ℝ) (hα : 0 < α)
    (t : ℝ) : Summable (fun n ↦ lpDysonTerm p hp g b α hα n t) :=
  (lpShiftGroup p hp g).toSemigroup.summable_dysonPhillipsTerm (lpPantographOp p hp b α hα) t
/-- Operator-norm Dyson–Phillips convergence `HasSum (S_n(t)) (S(t))` on `L^p(ℝ)` (`0 ≤ t`). -/
theorem hasSum_lpDysonTerm (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g b α : ℝ) (hα : 0 < α)
    {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n ↦ lpDysonTerm p hp g b α hα n t) (lpCellGrowthGroup p hp g b α hα t) := by
  rw [← (lpCellGrowthGroup p hp g b α hα).toSemigroup_realOperator_of_nonneg ht]
  exact StronglyContinuousSemigroup.hasSum_dysonPhillipsTerm_of_generator_eq_vadd
    (lpCellGrowthGroup_toSemigroup_gen p hp g b α hα) ht
/-- Operator-level `tsum` Dyson–Phillips expansion `S(t) = ∑' n, S_n(t)` on `L^p(ℝ)` (`0 ≤ t`). -/
theorem lpCellGrowthGroup_eq_tsum_lpDysonTerm (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g b α : ℝ)
    (hα : 0 < α) {t : ℝ} (ht : 0 ≤ t) :
    lpCellGrowthGroup p hp g b α hα t = ∑' n, lpDysonTerm p hp g b α hα n t :=
  (hasSum_lpDysonTerm p hp g b α hα ht).tsum_eq.symm
theorem summable_lpDysonTerm_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g b α : ℝ) (hα : 0 < α)
    (t : ℝ) (u₀ : Lp ℝ p (volume : Measure ℝ)) :
    Summable (fun n ↦ lpDysonTerm p hp g b α hα n t u₀) :=
  (lpShiftGroup p hp g).toSemigroup.summable_dysonPhillipsTerm_apply
    (lpPantographOp p hp b α hα) t u₀
/-- Dyson–Phillips series convergence `HasSum (fun n ↦ S_n(t) u₀) (u(t))` in `L^p(ℝ)` (`0 ≤ t`). -/
theorem hasSum_lpDysonTerm_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g b α : ℝ) (hα : 0 < α)
    {t : ℝ} (ht : 0 ≤ t) (u₀ : Lp ℝ p (volume : Measure ℝ)) :
    HasSum (fun n ↦ lpDysonTerm p hp g b α hα n t u₀) (lpSolution p hp g b α hα u₀ t) :=
  (hasSum_lpDysonTerm p hp g b α hα ht).mapL (ContinuousLinearMap.apply ℝ (LpR p) u₀)
/-- Series representation `u(t) = ∑' n, S_n(t) u₀` in `L^p(ℝ)` (`0 ≤ t`). -/
theorem lpSolution_eq_tsum_lpDysonTerm (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g b α : ℝ)
    (hα : 0 < α) {t : ℝ} (ht : 0 ≤ t) (u₀ : Lp ℝ p (volume : Measure ℝ)) :
    lpSolution p hp g b α hα u₀ t = ∑' n, lpDysonTerm p hp g b α hα n t u₀ :=
  (hasSum_lpDysonTerm_apply p hp g b α hα ht u₀).tsum_eq.symm
private lemma lpShiftSemigroup_mapsTo_lpNonnegCone {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (g t : ℝ) (ht : 0 ≤ t) :
    MapsTo ((lpShiftGroup p hp g).toSemigroup.realOperator t) (lpNonnegCone p) (lpNonnegCone p) :=
  fun _ hf ↦ (lpShiftGroup p hp g).toSemigroup_realOperator_of_nonneg ht ▸
    lpShiftGroup_mem_lpNonnegCone hp g t hf
/-- Every Dyson–Phillips term `S_n(t)` preserves `lpNonnegCone p` when `0 ≤ b` and `0 < α`. -/
theorem lpDysonTerm_mem_lpNonnegCone {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (g : ℝ)
    {b α : ℝ} (hb : 0 ≤ b) (hα : 0 < α) (n : ℕ) (t : ℝ)
    {u₀ : Lp ℝ p (volume : Measure ℝ)} (hu₀ : u₀ ∈ lpNonnegCone p) :
    lpDysonTerm p hp g b α hα n t u₀ ∈ lpNonnegCone p :=
  (lpShiftGroup p hp g).toSemigroup.dysonPhillipsTerm_mapsTo_closed_convexCone
    (lpPantographOp p hp b α hα) (isClosed_lpNonnegCone p) (convex_lpNonnegCone p)
    (zero_mem_lpNonnegCone p) (fun _ hr _ hw ↦ smul_mem_lpNonnegCone hr.le hw)
    (lpShiftSemigroup_mapsTo_lpNonnegCone hp g)
    (fun _ hf ↦ lpScaleCLM_mem_lpNonnegCone hp (mul_nonneg hb (sq_nonneg α)) hα hf) n t hu₀
/-- Positivity of `lpSolution` (`0 ≤ b`, `0 < α`, `0 ≤ t`, `u₀ ∈ lpNonnegCone p`). -/
theorem lpSolution_mem_lpNonnegCone {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (g : ℝ)
    {b α : ℝ} (hb : 0 ≤ b) (hα : 0 < α) {t : ℝ} (ht : 0 ≤ t)
    {u₀ : Lp ℝ p (volume : Measure ℝ)} (hu₀ : u₀ ∈ lpNonnegCone p) :
    lpSolution p hp g b α hα u₀ t ∈ lpNonnegCone p := by
  rw [lpSolution_def, ← (lpCellGrowthGroup p hp g b α hα).toSemigroup_realOperator_of_nonneg ht]
  exact StronglyContinuousSemigroup.mapsTo_closed_convexCone_of_generator_eq_vadd
    (lpCellGrowthGroup_toSemigroup_gen p hp g b α hα) (isClosed_lpNonnegCone p)
    (convex_lpNonnegCone p) (zero_mem_lpNonnegCone p)
    (fun _ hr _ hw ↦ smul_mem_lpNonnegCone hr.le hw) (lpShiftSemigroup_mapsTo_lpNonnegCone hp g)
    (fun _ hf ↦ lpScaleCLM_mem_lpNonnegCone hp (mul_nonneg hb (sq_nonneg α)) hα hf) ht hu₀
private lemma lpShiftSemigroup_mapsTo_lpSupportIciZero {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {g : ℝ} (hg : 0 ≤ g) (t : ℝ) (ht : 0 ≤ t) :
    MapsTo ((lpShiftGroup p hp g).toSemigroup.realOperator t)
      (lpSupportIciZeroSubmodule p) (lpSupportIciZeroSubmodule p) :=
  fun _ hf ↦ (lpShiftGroup p hp g).toSemigroup_realOperator_of_nonneg ht ▸
    lpShiftGroup_mem_lpSupportIciZeroSubmodule hp hg ht hf
/-- Every Dyson–Phillips term preserves `lpSupportIciZeroSubmodule p` (`0 ≤ g`, `0 < α`). -/
theorem lpDysonTerm_mem_lpSupportIciZeroSubmodule {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {g : ℝ} (hg : 0 ≤ g) (b : ℝ) {α : ℝ} (hα : 0 < α) (n : ℕ) (t : ℝ)
    {u₀ : Lp ℝ p (volume : Measure ℝ)} (hu₀ : u₀ ∈ lpSupportIciZeroSubmodule p) :
    lpDysonTerm p hp g b α hα n t u₀ ∈ lpSupportIciZeroSubmodule p :=
  (lpShiftGroup p hp g).toSemigroup.dysonPhillipsTerm_mapsTo_closed_submodule
    (lpPantographOp p hp b α hα) (isClosed_lpSupportIciZeroSubmodule p)
    (lpShiftSemigroup_mapsTo_lpSupportIciZero hp hg)
    (fun _ hf ↦ lpScaleCLM_mem_lpSupportIciZeroSubmodule hp (b * α ^ 2) hα hf) n t hu₀
/-- Half-line support preservation on `L^p(ℝ)` (`0 ≤ g`, `0 < α`, `0 ≤ t`). -/
theorem lpSolution_mem_lpSupportIciZeroSubmodule {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {g : ℝ} (hg : 0 ≤ g) (b : ℝ) {α : ℝ} (hα : 0 < α) {t : ℝ} (ht : 0 ≤ t)
    {u₀ : Lp ℝ p (volume : Measure ℝ)} (hu₀ : u₀ ∈ lpSupportIciZeroSubmodule p) :
    lpSolution p hp g b α hα u₀ t ∈ lpSupportIciZeroSubmodule p := by
  rw [lpSolution_def, ← (lpCellGrowthGroup p hp g b α hα).toSemigroup_realOperator_of_nonneg ht]
  exact StronglyContinuousSemigroup.mapsTo_closed_submodule_of_generator_eq_vadd
    (lpCellGrowthGroup_toSemigroup_gen p hp g b α hα) (isClosed_lpSupportIciZeroSubmodule p)
    (lpShiftSemigroup_mapsTo_lpSupportIciZero hp hg)
    (fun _ hf ↦ lpScaleCLM_mem_lpSupportIciZeroSubmodule hp (b * α ^ 2) hα hf) ht hu₀
/-- Classical `L^p(ℝ)` boundary condition (`0 < g`, `0 < α`, `0 ≤ t`, `u₀ ∈ D(A)`): `lpSolution`
admits a locally AC representative `F` vanishing on `(-∞, 0]` (`F 0 = 0`). -/
theorem exists_ac_representative_lpSolution_zero_nonpos (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {g : ℝ} (hg : 0 < g) (b : ℝ) {α : ℝ} (hα : 0 < α) {t : ℝ} (ht : 0 ≤ t)
    {u₀ : Lp ℝ p (volume : Measure ℝ)} (hu₀_dom : u₀ ∈ (lpShiftGroup p hp g).domain)
    (hu₀_supp : u₀ ∈ lpSupportIciZeroSubmodule p) :
    lpSolution p hp g b α hα u₀ t ∈ (lpShiftGroup p hp g).domain ∧
      ∃ (F : ℝ → ℝ) (f' : Lp ℝ p (volume : Measure ℝ)),
        (∀ a c : ℝ, a ≤ c → AbsolutelyContinuousOnInterval F a c) ∧
        (lpSolution p hp g b α hα u₀ t : ℝ → ℝ) =ᵐ[volume] F ∧
        (∀ a c : ℝ, F c - F a = ∫ y in a..c, (f' : ℝ → ℝ) y) ∧
        (∀ x : ℝ, x ≤ 0 → F x = 0) ∧ F 0 = 0 := by
  have hmem : lpSolution p hp g b α hα u₀ t ∈ (lpShiftGroup p hp g).domain := by
    rw [← lpCellGrowthGroup_domain p hp g b α hα]
    exact (lpCellGrowthGroup p hp g b α hα).map_mem_domain
      ⟨u₀, (lpCellGrowthGroup_domain p hp g b α hα).symm ▸ hu₀_dom⟩ t
  obtain ⟨f', hf'⟩ := (mem_lpShiftGroup_domain_iff_of_pos p hp hg _).mp hmem
  rw [hasLocallyACDerivLp_iff] at hf'; obtain ⟨F, hAC, hF, hFTC⟩ := hf'
  have h0 : ∀ x ≤ 0, F x = 0 := fun _ hx ↦ HasLocallyACDerivLp.eq_zero_of_nonpos hAC hF
    ((mem_lpSupportIciZeroSubmodule_iff _).mp
      (lpSolution_mem_lpSupportIciZeroSubmodule hp hg.le b hα ht hu₀_supp)) hx
  exact ⟨hmem, F, f', hAC, hF, hFTC, h0, h0 0 le_rfl⟩
/-- Exponential operator-norm bound `‖S(t)‖ ≤ exp (t * ‖H‖)` on `L^p(ℝ)` (`0 ≤ t`). -/
theorem norm_lpCellGrowthGroup_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g b α : ℝ) (hα : 0 < α)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖lpCellGrowthGroup p hp g b α hα t‖ ≤ Real.exp (t * ‖lpPantographOp p hp b α hα‖) :=
  (lpShiftGroup p hp g).norm_perturb_le_exp_of_norm_le_one (lpPantographOp p hp b α hα)
    (fun s ↦ (norm_lpShiftGroup p hp g s).le) ht
/-- Exponential solution-norm bound `‖u(t)‖ ≤ exp (t * ‖H‖) * ‖u₀‖` on `L^p(ℝ)` (`0 ≤ t`). -/
theorem norm_lpSolution_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g b α : ℝ) (hα : 0 < α)
    (u₀ : Lp ℝ p (volume : Measure ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    ‖lpSolution p hp g b α hα u₀ t‖ ≤ Real.exp (t * ‖lpPantographOp p hp b α hα‖) * ‖u₀‖ :=
  (lpShiftGroup p hp g).norm_perturb_apply_le_exp_of_norm_le_one (lpPantographOp p hp b α hα)
    (fun s ↦ (norm_lpShiftGroup p hp g s).le) ht u₀
/-- Specialization of `norm_lpSolution_le` to `L¹(ℝ)` (`0 ≤ b`, `0 ≤ t`). -/
theorem norm_l1Solution_le (g : ℝ) {b : ℝ} (hb : 0 ≤ b) (α : ℝ) (hα : 0 < α)
    (u₀ : Lp ℝ 1 (volume : Measure ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    ‖lpSolution 1 ENNReal.one_ne_top g b α hα u₀ t‖ ≤ Real.exp (b * α * t) * ‖u₀‖ := by
  refine (norm_lpSolution_le 1 ENNReal.one_ne_top g b α hα u₀ ht).trans_eq ?_
  rw [norm_l1PantographOp hb α hα]; ring_nf

/-! ### 2. Pantograph operator, group, and PDE bridge on $C_{\mathrm{ub}}(\mathbb{R})$ -/

/-- Bounded pantograph operator `(H f)(x) = b α² f(α x)` on `BoundedUniformContinuousFun`. -/
def bucPantographOp (b α : ℝ) : BoundedUniformContinuousFun →L[ℝ] BoundedUniformContinuousFun :=
  bucScaleCLM (b * α ^ 2) α
theorem bucPantographOp_def (b α : ℝ) : bucPantographOp b α = bucScaleCLM (b * α ^ 2) α := by rfl
@[simp, grind =] theorem coe_bucPantographOp_apply (b α : ℝ) (f : BoundedUniformContinuousFun)
    (x : ℝ) : (bucPantographOp b α f).val x = b * α ^ 2 * f.val (α * x) :=
  coe_bucScaleCLM_apply (b * α ^ 2) α f x
/-- Exact operator norm `‖bucPantographOp b α‖ = |b| * α ^ 2` on `BoundedUniformContinuousFun`. -/
@[simp, grind =] theorem norm_bucPantographOp (b α : ℝ) : ‖bucPantographOp b α‖ = |b| * α ^ 2 := by
  rw [bucPantographOp_def, norm_bucScaleCLM, abs_mul, abs_of_nonneg (sq_nonneg α)]
theorem norm_bucPantographOp_of_nonneg {b : ℝ} (hb : 0 ≤ b) (α : ℝ) :
    ‖bucPantographOp b α‖ = b * α ^ 2 := by rw [norm_bucPantographOp, abs_of_nonneg hb]
/-- Perturbed $C_0$-group `S(t)` on `BoundedUniformContinuousFun` generated by `-g d/dx + H`. -/
def bucCellGrowthGroup (g b α : ℝ) : StronglyContinuousGroup BoundedUniformContinuousFun :=
  (bucShiftGroup g).perturb (bucPantographOp b α)
theorem bucCellGrowthGroup_def (g b α : ℝ) :
    bucCellGrowthGroup g b α = (bucShiftGroup g).perturb (bucPantographOp b α) := by rfl
@[simp] theorem bucCellGrowthGroup_domain (g b α : ℝ) :
    (bucCellGrowthGroup g b α).domain = (bucShiftGroup g).domain :=
  (bucShiftGroup g).perturb_domain (bucPantographOp b α)
/-- Domain characterization of `bucCellGrowthGroup g b α` (`g ≠ 0`) by classical differentiability
with derivative in `BoundedUniformContinuousFun`. -/
theorem mem_bucCellGrowthGroup_domain_iff {g : ℝ} (hg : g ≠ 0) (b α : ℝ)
    (f : BoundedUniformContinuousFun) : f ∈ (bucCellGrowthGroup g b α).domain ↔
      ∃ f' : BoundedUniformContinuousFun, ∀ x : ℝ, HasDerivAt (f.val : ℝ → ℝ) (f'.val x) x := by
  rw [bucCellGrowthGroup_domain, mem_bucShiftGroup_domain_iff hg f]
@[simp] theorem bucCellGrowthGroup_generator (g b α : ℝ) : (bucCellGrowthGroup g b α).generator =
    (bucPantographOp b α : BoundedUniformContinuousFun →ₗ[ℝ] BoundedUniformContinuousFun) +ᵥ
      (bucShiftGroup g).generator := (bucShiftGroup g).perturb_generator (bucPantographOp b α)
private lemma bucCellGrowthGroup_toSemigroup_gen (g b α : ℝ) :
    (bucCellGrowthGroup g b α).toSemigroup.generator =
      (bucPantographOp b α : BoundedUniformContinuousFun →ₗ[ℝ] BoundedUniformContinuousFun) +ᵥ
        (bucShiftGroup g).toSemigroup.generator :=
  (bucShiftGroup g).perturb_toSemigroup_generator (bucPantographOp b α)
/-- Explicit generator evaluation `G f = -g • f' + H f` on `BoundedUniformContinuousFun`. -/
theorem bucCellGrowthGroup_generator_apply (g b α : ℝ) {f f' : BoundedUniformContinuousFun}
    (hf' : ∀ x : ℝ, HasDerivAt (f.val : ℝ → ℝ) (f'.val x) x) :
    (bucCellGrowthGroup g b α).generator ⟨f, by
      rw [StronglyContinuousGroup.generator_domain, bucCellGrowthGroup_domain]
      exact mem_bucShiftGroup_domain_of_hasDerivAt g hf'⟩ = -g • f' + bucPantographOp b α f := by
  rw [linearPMap_congr_apply (bucCellGrowthGroup_generator g b α) _
      (by rw [LinearPMap.vadd_domain, StronglyContinuousGroup.generator_domain]
          exact mem_bucShiftGroup_domain_of_hasDerivAt g hf'),
    LinearPMap.vadd_apply, ContinuousLinearMap.coe_coe, bucShiftGroup_generator_apply g hf',
    add_comm]
theorem bucCellGrowthGroup_generator_val_apply (g b α : ℝ) {f f' : BoundedUniformContinuousFun}
    (hf' : ∀ x : ℝ, HasDerivAt (f.val : ℝ → ℝ) (f'.val x) x) (x : ℝ) :
    ((bucCellGrowthGroup g b α).generator ⟨f, by
      rw [StronglyContinuousGroup.generator_domain, bucCellGrowthGroup_domain]
      exact mem_bucShiftGroup_domain_of_hasDerivAt g hf'⟩).val x =
      -g * f'.val x + b * α ^ 2 * f.val (α * x) := by
  rw [bucCellGrowthGroup_generator_apply g b α hf']
  change (-g) * f'.val x + (bucPantographOp b α f).val x = _; rw [coe_bucPantographOp_apply]
/-- The `n`-th Dyson–Phillips operator `S_n(t)` on `BoundedUniformContinuousFun`. -/
def bucDysonTerm (g b α : ℝ) (n : ℕ) (t : ℝ) :
    BoundedUniformContinuousFun →L[ℝ] BoundedUniformContinuousFun :=
  (bucShiftGroup g).toSemigroup.dysonPhillipsTerm (bucPantographOp b α) n t
theorem bucDysonTerm_def (g b α : ℝ) (n : ℕ) (t : ℝ) : bucDysonTerm g b α n t =
    (bucShiftGroup g).toSemigroup.dysonPhillipsTerm (bucPantographOp b α) n t := by rfl
theorem bucDysonTerm_zero_of_nonneg (g b α : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    bucDysonTerm g b α 0 t = bucShiftGroup g t := by
  rw [bucDysonTerm_def, StronglyContinuousSemigroup.dysonPhillipsTerm_zero,
    (bucShiftGroup g).toSemigroup_realOperator_of_nonneg ht]
@[simp] theorem bucDysonTerm_succ_zero_right (g b α : ℝ) (n : ℕ) :
    bucDysonTerm g b α (n + 1) 0 = 0 := by
  rw [bucDysonTerm_def, StronglyContinuousSemigroup.dysonPhillipsTerm_succ_zero_right]
/-- Orbit solution `u(t) = S(t) u₀` in `BoundedUniformContinuousFun`. -/
def bucSolution (g b α : ℝ) (u₀ : BoundedUniformContinuousFun) (t : ℝ) :
    BoundedUniformContinuousFun := bucCellGrowthGroup g b α t u₀
theorem bucSolution_def (g b α : ℝ) (u₀ : BoundedUniformContinuousFun) (t : ℝ) :
    bucSolution g b α u₀ t = bucCellGrowthGroup g b α t u₀ := by rfl
@[simp, grind =] theorem bucSolution_zero (g b α : ℝ) (u₀ : BoundedUniformContinuousFun) :
    bucSolution g b α u₀ 0 = u₀ := (bucCellGrowthGroup g b α).map_zero_apply u₀
/-- Classical Cauchy problem solvability on `BoundedUniformContinuousFun` (`u₀ ∈ D(A)`). -/
theorem isClassicalSolution_bucSolution (g b α : ℝ) {u₀ : BoundedUniformContinuousFun}
    (hu₀ : u₀ ∈ (bucShiftGroup g).domain) :
    IsClassicalSolution (bucCellGrowthGroup g b α).generator u₀ (bucSolution g b α u₀) :=
  group_isClassicalSolution_orbit (bucCellGrowthGroup g b α)
    ((bucCellGrowthGroup_domain g b α).symm ▸ hu₀)
/-- Uniqueness of classical solutions on `BoundedUniformContinuousFun` over `[0, ∞)`. -/
theorem bucSolution_eq_of_isClassicalSolution (g b α : ℝ) {u₀ : BoundedUniformContinuousFun}
    {v : ℝ → BoundedUniformContinuousFun}
    (hv : IsClassicalSolution (bucCellGrowthGroup g b α).generator u₀ v) {t : ℝ} (ht : 0 ≤ t) :
    v t = bucSolution g b α u₀ t :=
  group_eq_orbit_of_isClassicalSolution (bucCellGrowthGroup g b α) hv ht
/-- Mild Cauchy problem solvability on `BoundedUniformContinuousFun` for every `u₀`. -/
theorem isMildSolution_bucSolution (g b α : ℝ) (u₀ : BoundedUniformContinuousFun) :
    IsMildSolution (bucCellGrowthGroup g b α).generator u₀ (bucSolution g b α u₀) :=
  group_isMildSolution_orbit (bucCellGrowthGroup g b α) u₀
/-- Uniqueness of mild solutions on `BoundedUniformContinuousFun` over `[0, ∞)`. -/
theorem bucSolution_eq_of_isMildSolution (g b α : ℝ) {u₀ : BoundedUniformContinuousFun}
    {v : ℝ → BoundedUniformContinuousFun}
    (hv : IsMildSolution (bucCellGrowthGroup g b α).generator u₀ v) {t : ℝ} (ht : 0 ≤ t) :
    v t = bucSolution g b α u₀ t :=
  group_eq_orbit_of_isMildSolution (bucCellGrowthGroup g b α) hv ht
/-- Recursive Bochner-integral identity `S_{n+1}(t) u₀ = ∫₀ᵗ S₀(t - s) H S_n(s) u₀ ds` (`0 ≤ t`). -/
theorem bucDysonTerm_succ_apply (g b α : ℝ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (u₀ : BoundedUniformContinuousFun) : bucDysonTerm g b α (n + 1) t u₀ = ∫ s in Ioc 0 t,
      bucShiftGroup g (t - s) (bucPantographOp b α (bucDysonTerm g b α n s u₀)) := by
  rw [bucDysonTerm_def, (bucShiftGroup g).toSemigroup.dysonPhillipsTerm_succ_apply
    (bucPantographOp b α) n ht u₀]; refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  rw [(bucShiftGroup g).toSemigroup_realOperator_of_nonneg (sub_nonneg.mpr hs.2),
    ← bucDysonTerm_def]
/-- Pointwise recursion `(S_{n+1}(t) u₀)(x) = ∫₀ᵗ b α² (S_n(s) u₀)(α (x - g (t - s))) ds`. -/
theorem bucDysonTerm_succ_val_apply (g b α : ℝ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (u₀ : BoundedUniformContinuousFun) (x : ℝ) : (bucDysonTerm g b α (n + 1) t u₀).val x =
      ∫ s in Ioc 0 t, b * α ^ 2 * (bucDysonTerm g b α n s u₀).val (α * (x - g * (t - s))) := by
  have hint_raw := (bucShiftGroup g).toSemigroup.integrableOn_dysonPhillipsTerm_convolution
    (bucPantographOp b α) n t u₀
  rw [bucDysonTerm_def, (bucShiftGroup g).toSemigroup.dysonPhillipsTerm_succ_apply
    (bucPantographOp b α) n ht u₀, bucEvalCLM_integral hint_raw.integrable x]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  rw [(bucShiftGroup g).toSemigroup_realOperator_of_nonneg (sub_nonneg.mpr hs.2),
    coe_bucShiftGroup_apply, coe_bucPantographOp_apply, ← bucDysonTerm_def]
/-- Factorial operator-norm bound `‖S_n(t)‖ ≤ ‖H‖ ^ n * t ^ n / n!` (`0 ≤ t`). -/
theorem norm_bucDysonTerm_le (g b α : ℝ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖bucDysonTerm g b α n t‖ ≤ ‖bucPantographOp b α‖ ^ n * t ^ n / (n.factorial : ℝ) :=
  (bucShiftGroup g).toSemigroup.norm_dysonPhillipsTerm_le_of_hasGrowthBound_zero_one
    (bucShiftGroup_hasGrowthBound g).toSemigroup (bucPantographOp b α) n ht
theorem summable_bucDysonTerm (g b α t : ℝ) : Summable (fun n ↦ bucDysonTerm g b α n t) :=
  (bucShiftGroup g).toSemigroup.summable_dysonPhillipsTerm (bucPantographOp b α) t
/-- Operator-norm Dyson–Phillips series convergence `HasSum (S_n(t)) (S(t))` (`0 ≤ t`). -/
theorem hasSum_bucDysonTerm (g b α : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n ↦ bucDysonTerm g b α n t) (bucCellGrowthGroup g b α t) := by
  rw [← (bucCellGrowthGroup g b α).toSemigroup_realOperator_of_nonneg ht]
  exact StronglyContinuousSemigroup.hasSum_dysonPhillipsTerm_of_generator_eq_vadd
    (bucCellGrowthGroup_toSemigroup_gen g b α) ht
/-- Operator-level `tsum` Dyson–Phillips expansion `S(t) = ∑' n, S_n(t)` (`0 ≤ t`). -/
theorem bucCellGrowthGroup_eq_tsum_bucDysonTerm (g b α : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    bucCellGrowthGroup g b α t = ∑' n, bucDysonTerm g b α n t :=
  (hasSum_bucDysonTerm g b α ht).tsum_eq.symm
theorem summable_bucDysonTerm_apply (g b α t : ℝ) (u₀ : BoundedUniformContinuousFun) :
    Summable (fun n ↦ bucDysonTerm g b α n t u₀) :=
  (bucShiftGroup g).toSemigroup.summable_dysonPhillipsTerm_apply (bucPantographOp b α) t u₀
/-- Uniform-norm Dyson–Phillips series convergence `HasSum (fun n ↦ S_n(t) u₀) (u(t))` (`0 ≤ t`). -/
theorem hasSum_bucDysonTerm_apply (g b α : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (u₀ : BoundedUniformContinuousFun) :
    HasSum (fun n ↦ bucDysonTerm g b α n t u₀) (bucSolution g b α u₀ t) :=
  (hasSum_bucDysonTerm g b α ht).mapL (ContinuousLinearMap.apply ℝ BoundedUniformContinuousFun u₀)
/-- Uniform-norm `tsum` formula `u(t) = ∑' n, S_n(t) u₀` (`0 ≤ t`). -/
theorem bucSolution_eq_tsum_bucDysonTerm (g b α : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (u₀ : BoundedUniformContinuousFun) : bucSolution g b α u₀ t = ∑' n, bucDysonTerm g b α n t u₀ :=
  (hasSum_bucDysonTerm_apply g b α ht u₀).tsum_eq.symm
theorem summable_bucDysonTerm_eval (g b α t : ℝ) (u₀ : BoundedUniformContinuousFun) (x : ℝ) :
    Summable (fun n ↦ (bucDysonTerm g b α n t u₀).val x) :=
  (bucEvalCLM_hasSum (summable_bucDysonTerm_apply g b α t u₀).hasSum x).summable
/-- Pointwise Dyson–Phillips series convergence `HasSum (fun n ↦ (S_n(t) u₀)(x)) (u(x, t))`. -/
theorem hasSum_bucDysonTerm_eval (g b α : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (u₀ : BoundedUniformContinuousFun) (x : ℝ) :
    HasSum (fun n ↦ (bucDysonTerm g b α n t u₀).val x) ((bucSolution g b α u₀ t).val x) :=
  bucEvalCLM_hasSum (hasSum_bucDysonTerm_apply g b α ht u₀) x
/-- Pointwise Dyson–Phillips series formula `u(x, t) = ∑' n, (S_n(t) u₀)(x)` (`0 ≤ t`, `x ∈ ℝ`). -/
theorem bucSolution_val_eq_tsum (g b α : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (u₀ : BoundedUniformContinuousFun) (x : ℝ) :
    (bucSolution g b α u₀ t).val x = ∑' n, (bucDysonTerm g b α n t u₀).val x :=
  (hasSum_bucDysonTerm_eval g b α ht u₀ x).tsum_eq.symm
private lemma bucShiftSemigroup_mapsTo_bucNonnegCone (g t : ℝ) (ht : 0 ≤ t) :
    MapsTo ((bucShiftGroup g).toSemigroup.realOperator t) bucNonnegCone bucNonnegCone :=
  fun _ hf ↦ (bucShiftGroup g).toSemigroup_realOperator_of_nonneg ht ▸
    bucShiftGroup_mem_bucNonnegCone g t hf
/-- Every Dyson–Phillips term `bucDysonTerm g b α n t` preserves `bucNonnegCone` when `0 ≤ b`. -/
theorem bucDysonTerm_mem_bucNonnegCone (g : ℝ) {b : ℝ} (hb : 0 ≤ b) (α : ℝ) (n : ℕ) (t : ℝ)
    {u₀ : BoundedUniformContinuousFun} (hu₀ : u₀ ∈ bucNonnegCone) :
    bucDysonTerm g b α n t u₀ ∈ bucNonnegCone :=
  (bucShiftGroup g).toSemigroup.dysonPhillipsTerm_mapsTo_closed_convexCone
    (bucPantographOp b α) isClosed_bucNonnegCone convex_bucNonnegCone zero_mem_bucNonnegCone
    (fun _ hr _ hw ↦ smul_mem_bucNonnegCone hr.le hw) (bucShiftSemigroup_mapsTo_bucNonnegCone g)
    (fun _ hf ↦ bucScaleCLM_mem_bucNonnegCone (mul_nonneg hb (sq_nonneg α)) α hf) n t hu₀
/-- Positivity of `bucSolution` (`0 ≤ b`, `0 ≤ t`, `u₀ ∈ bucNonnegCone`). -/
theorem bucSolution_mem_bucNonnegCone (g : ℝ) {b : ℝ} (hb : 0 ≤ b) (α : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {u₀ : BoundedUniformContinuousFun} (hu₀ : u₀ ∈ bucNonnegCone) :
    bucSolution g b α u₀ t ∈ bucNonnegCone := by
  rw [bucSolution_def, ← (bucCellGrowthGroup g b α).toSemigroup_realOperator_of_nonneg ht]
  exact StronglyContinuousSemigroup.mapsTo_closed_convexCone_of_generator_eq_vadd
    (bucCellGrowthGroup_toSemigroup_gen g b α) isClosed_bucNonnegCone convex_bucNonnegCone
    zero_mem_bucNonnegCone (fun _ hr _ hw ↦ smul_mem_bucNonnegCone hr.le hw)
    (bucShiftSemigroup_mapsTo_bucNonnegCone g)
    (fun _ hf ↦ bucScaleCLM_mem_bucNonnegCone (mul_nonneg hb (sq_nonneg α)) α hf) ht hu₀
private lemma bucShiftSemigroup_mapsTo_bucSupportIciZero {g : ℝ} (hg : 0 ≤ g) (t : ℝ) (ht : 0 ≤ t) :
    MapsTo ((bucShiftGroup g).toSemigroup.realOperator t)
      bucSupportIciZeroSubmodule bucSupportIciZeroSubmodule :=
  fun _ hf ↦ (bucShiftGroup g).toSemigroup_realOperator_of_nonneg ht ▸
    bucShiftGroup_mem_bucSupportIciZeroSubmodule hg ht hf
/-- Every Dyson–Phillips term preserves `bucSupportIciZeroSubmodule` when `0 ≤ g` and `0 ≤ α`. -/
theorem bucDysonTerm_mem_bucSupportIciZeroSubmodule {g : ℝ} (hg : 0 ≤ g) (b : ℝ) {α : ℝ}
    (hα : 0 ≤ α) (n : ℕ) (t : ℝ) {u₀ : BoundedUniformContinuousFun}
    (hu₀ : u₀ ∈ bucSupportIciZeroSubmodule) :
    bucDysonTerm g b α n t u₀ ∈ bucSupportIciZeroSubmodule :=
  (bucShiftGroup g).toSemigroup.dysonPhillipsTerm_mapsTo_closed_submodule
    (bucPantographOp b α) isClosed_bucSupportIciZeroSubmodule
    (bucShiftSemigroup_mapsTo_bucSupportIciZero hg)
    (fun _ hf ↦ bucScaleCLM_mem_bucSupportIciZeroSubmodule (b * α ^ 2) hα hf) n t hu₀
/-- Half-line support preservation on `BoundedUniformContinuousFun` (`0 ≤ g`, `0 ≤ α`, `0 ≤ t`). -/
theorem bucSolution_mem_bucSupportIciZeroSubmodule {g : ℝ} (hg : 0 ≤ g) (b : ℝ) {α : ℝ}
    (hα : 0 ≤ α) {t : ℝ} (ht : 0 ≤ t) {u₀ : BoundedUniformContinuousFun}
    (hu₀ : u₀ ∈ bucSupportIciZeroSubmodule) :
    bucSolution g b α u₀ t ∈ bucSupportIciZeroSubmodule := by
  rw [bucSolution_def, ← (bucCellGrowthGroup g b α).toSemigroup_realOperator_of_nonneg ht]
  exact StronglyContinuousSemigroup.mapsTo_closed_submodule_of_generator_eq_vadd
    (bucCellGrowthGroup_toSemigroup_gen g b α) isClosed_bucSupportIciZeroSubmodule
    (bucShiftSemigroup_mapsTo_bucSupportIciZero hg)
    (fun _ hf ↦ bucScaleCLM_mem_bucSupportIciZeroSubmodule (b * α ^ 2) hα hf) ht hu₀
/-- Pointwise boundary condition `u(0, t) = 0` for all `t ≥ 0` (`0 ≤ g`, `0 ≤ α`). -/
theorem bucSolution_zero_val_eq_zero {g : ℝ} (hg : 0 ≤ g) (b : ℝ) {α : ℝ} (hα : 0 ≤ α)
    {t : ℝ} (ht : 0 ≤ t) {u₀ : BoundedUniformContinuousFun}
    (hu₀ : u₀ ∈ bucSupportIciZeroSubmodule) : (bucSolution g b α u₀ t).val 0 = 0 :=
  apply_zero_of_mem_bucSupportIciZeroSubmodule
    (bucSolution_mem_bucSupportIciZeroSubmodule hg b hα ht hu₀)
/-- Exponential operator-norm bound `‖S(t)‖ ≤ exp (t * ‖H‖)` on `BoundedUniformContinuousFun`. -/
theorem norm_bucCellGrowthGroup_le (g b α : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖bucCellGrowthGroup g b α t‖ ≤ Real.exp (t * ‖bucPantographOp b α‖) :=
  (bucShiftGroup g).norm_perturb_le_exp_of_norm_le_one (bucPantographOp b α)
    (fun s ↦ (norm_bucShiftGroup g s).le) ht
/-- Exponential solution-norm bound `‖u(t)‖ ≤ exp (t * ‖H‖) * ‖u₀‖` (`0 ≤ t`). -/
theorem norm_bucSolution_le (g b α : ℝ) (u₀ : BoundedUniformContinuousFun) {t : ℝ} (ht : 0 ≤ t) :
    ‖bucSolution g b α u₀ t‖ ≤ Real.exp (t * ‖bucPantographOp b α‖) * ‖u₀‖ :=
  (bucShiftGroup g).norm_perturb_apply_le_exp_of_norm_le_one (bucPantographOp b α)
    (fun s ↦ (norm_bucShiftGroup g s).le) ht u₀
/-- Half-line pointwise supremum bound: for `0 ≤ b`, `0 ≤ t`, and `u₀ ∈ bucSupportIciZeroSubmodule`,
`|u(x, t)| ≤ exp (b * α ^ 2 * t) * sSup ((fun y ↦ |u₀(y)|) '' [0, ∞))` at every `x ∈ ℝ`. -/
theorem abs_bucSolution_val_le_exp_mul_sSup_Ici (g : ℝ) {b : ℝ} (hb : 0 ≤ b) (α : ℝ)
    {u₀ : BoundedUniformContinuousFun} (hu₀ : u₀ ∈ bucSupportIciZeroSubmodule) (x : ℝ) {t : ℝ}
    (ht : 0 ≤ t) : |(bucSolution g b α u₀ t).val x| ≤
      Real.exp (b * α ^ 2 * t) * sSup ((fun y : ℝ ↦ |u₀.val y|) '' Ici 0) := by
  have hexp : Real.exp (t * ‖bucPantographOp b α‖) = Real.exp (b * α ^ 2 * t) := by
    rw [norm_bucPantographOp_of_nonneg hb α]; ring_nf
  calc |(bucSolution g b α u₀ t).val x|
      ≤ ‖bucSolution g b α u₀ t‖ := (bucSolution g b α u₀ t).val.norm_coe_le_norm x
    _ ≤ Real.exp (t * ‖bucPantographOp b α‖) * ‖u₀‖ := norm_bucSolution_le g b α u₀ ht
    _ = Real.exp (b * α ^ 2 * t) * sSup ((fun y : ℝ ↦ |u₀.val y|) '' Ici 0) := by
        rw [hexp, norm_eq_sSup_Ici_zero_of_mem_bucSupportIciZeroSubmodule hu₀]
/-- Classical whole-line PDE bridge (`g ≠ 0`, `u₀ ∈ (bucShiftGroup g).domain`). -/
theorem isWholeLineCauchySolution_bucSolution {g : ℝ} (hg : g ≠ 0) (b α : ℝ)
    {u₀ : BoundedUniformContinuousFun} (hu₀ : u₀ ∈ (bucShiftGroup g).domain) :
    IsWholeLineCauchySolution g b α u₀.val (fun x t ↦ (bucSolution g b α u₀ t).val x) := by
  rw [isWholeLineCauchySolution_iff]; refine ⟨fun _ ↦ by rw [bucSolution_zero], fun x t _ ↦ ?_⟩
  have hu₀S : u₀ ∈ (bucCellGrowthGroup g b α).domain := (bucCellGrowthGroup_domain g b α).symm ▸ hu₀
  have hut_dom : bucCellGrowthGroup g b α t u₀ ∈ (bucShiftGroup g).domain :=
    bucCellGrowthGroup_domain g b α ▸ (bucCellGrowthGroup g b α).map_mem_domain ⟨u₀, hu₀S⟩ t
  obtain ⟨ft', hft'⟩ := (mem_bucShiftGroup_domain_iff hg _).mp hut_dom
  have horbit := (bucCellGrowthGroup g b α).hasDerivAt ⟨u₀, hu₀S⟩ t
  rw [← (bucCellGrowthGroup g b α).generator_map ⟨u₀, hu₀S⟩ t] at horbit
  have hdom_ut : bucCellGrowthGroup g b α t u₀ ∈ (bucCellGrowthGroup g b α).generator.domain := by
    rw [StronglyContinuousGroup.generator_domain]
    exact (bucCellGrowthGroup g b α).map_mem_domain ⟨u₀, hu₀S⟩ t
  have hgen_val : ((bucCellGrowthGroup g b α).generator
      ⟨bucCellGrowthGroup g b α t u₀, hdom_ut⟩).val x =
      -g * ft'.val x + b * α ^ 2 * (bucSolution g b α u₀ t).val (α * x) := by
    rw [linearPMap_congr_apply rfl hdom_ut
        (by rw [StronglyContinuousGroup.generator_domain, bucCellGrowthGroup_domain]
            exact mem_bucShiftGroup_domain_of_hasDerivAt g hft'),
      bucCellGrowthGroup_generator_val_apply g b α hft' x, bucSolution_def]
  have heval : HasDerivAt (fun s ↦ (bucSolution g b α u₀ s).val x)
      (-g * ft'.val x + b * α ^ 2 * (bucSolution g b α u₀ t).val (α * x)) t :=
    (((bucEvalCLM x).hasFDerivAt.comp_hasDerivAt t horbit).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by rw [Function.comp_apply, bucEvalCLM_apply, bucSolution_def]))
      |>.congr_deriv (by rw [bucEvalCLM_apply, hgen_val])
  exact ⟨_, ft'.val x, heval.hasDerivWithinAt,
    (hft' x).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by rw [bucSolution_def]), rfl⟩
/-- Classical half-line IBVP bridge (`0 < g`, `0 ≤ α`, `u₀ ∈ D(A) ∩ bucSupportIciZeroSubmodule`). -/
theorem isTransformedIBVPSolution_bucSolution {g : ℝ} (hg : 0 < g) (b : ℝ) {α : ℝ} (hα : 0 ≤ α)
    {u₀ : BoundedUniformContinuousFun} (hu₀_dom : u₀ ∈ (bucShiftGroup g).domain)
    (hu₀_supp : u₀ ∈ bucSupportIciZeroSubmodule) :
    IsTransformedIBVPSolution g b α u₀.val (fun x t ↦ (bucSolution g b α u₀ t).val x) :=
  isTransformedIBVPSolution_of_isWholeLineCauchySolution
    (isWholeLineCauchySolution_bucSolution hg.ne' b α hu₀_dom)
    (fun _ ht ↦ bucSolution_zero_val_eq_zero hg.le b hα ht hu₀_supp)
/-- Classical IBVP bridge for the original cell growth equation via `gaugeTransform`. -/
theorem isCellGrowthIBVPSolution_gaugeTransform_bucSolution {g : ℝ} (hg : 0 < g) (μ b : ℝ)
    {α : ℝ} (hα : 0 ≤ α) {u₀ : BoundedUniformContinuousFun}
    (hu₀_dom : u₀ ∈ (bucShiftGroup g).domain) (hu₀_supp : u₀ ∈ bucSupportIciZeroSubmodule) :
    IsCellGrowthIBVPSolution g μ b α u₀.val
      (gaugeTransform b μ (fun x t ↦ (bucSolution g b α u₀ t).val x)) :=
  (isCellGrowthIBVPSolution_gaugeTransform_iff g μ b α u₀.val _).mpr
    (isTransformedIBVPSolution_bucSolution hg b hα hu₀_dom hu₀_supp)

/-! ### 3. Main existence, uniqueness, positivity, and growth-bound theorems -/

/-- Existence, uniqueness, Dyson–Phillips series representation, positivity, half-line vanishing,
boundary trace, and exponential norm estimate on `L^p(ℝ)` (`1 ≤ p < ∞`, `0 < g`, `0 < b`, `1 < α`)
for `n₀ ∈ lpNonnegCone p` cut off to `(0, ∞)` via `u₀ = lpZeroNonposCLM p n₀`. -/
theorem cellGrowth_existence_uniqueness_lp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {g b α : ℝ} (hg : 0 < g) (hb : 0 < b) (hα : 1 < α)
    {n₀ : Lp ℝ p (volume : Measure ℝ)} (hn₀ : n₀ ∈ lpNonnegCone p) :
    let hα0 : 0 < α := zero_lt_one.trans hα
    let u₀ := lpZeroNonposCLM p n₀; let u := lpSolution p hp g b α hα0 u₀
    (∀ t : ℝ, 0 ≤ t → HasSum (fun n ↦ lpDysonTerm p hp g b α hα0 n t u₀) (u t) ∧
      u t = ∑' n, lpDysonTerm p hp g b α hα0 n t u₀) ∧
    (∀ t : ℝ, 0 ≤ t → u t ∈ lpNonnegCone p) ∧ (∀ t : ℝ, 0 ≤ t → u t ∈ lpSupportIciZeroSubmodule p) ∧
    IsMildSolution (lpCellGrowthGroup p hp g b α hα0).generator u₀ u ∧
    (∀ v : ℝ → Lp ℝ p (volume : Measure ℝ),
      IsMildSolution (lpCellGrowthGroup p hp g b α hα0).generator u₀ v → EqOn v u (Ici 0)) ∧
    (u₀ ∈ (lpShiftGroup p hp g).domain →
      IsClassicalSolution (lpCellGrowthGroup p hp g b α hα0).generator u₀ u ∧
      ∀ t : ℝ, 0 ≤ t → ∃ F : ℝ → ℝ, (∀ a c : ℝ, a ≤ c → AbsolutelyContinuousOnInterval F a c) ∧
        (u t : ℝ → ℝ) =ᵐ[volume] F ∧ (∀ x : ℝ, x ≤ 0 → F x = 0) ∧ F 0 = 0) ∧
    (∀ t : ℝ, 0 ≤ t → ‖u t‖ ≤ Real.exp (t * ‖lpPantographOp p hp b α hα0‖) * ‖u₀‖) := by
  intro hα0 u₀ u; have hu₀_nn : u₀ ∈ lpNonnegCone p := lpZeroNonposCLM_mem_lpNonnegCone hn₀
  have hu₀_supp : u₀ ∈ lpSupportIciZeroSubmodule p :=
    lpZeroNonposCLM_mem_lpSupportIciZeroSubmodule p n₀
  refine ⟨fun t ht ↦ ⟨hasSum_lpDysonTerm_apply p hp g b α hα0 ht u₀,
      lpSolution_eq_tsum_lpDysonTerm p hp g b α hα0 ht u₀⟩,
    fun t ht ↦ lpSolution_mem_lpNonnegCone hp g hb.le hα0 ht hu₀_nn,
    fun t ht ↦ lpSolution_mem_lpSupportIciZeroSubmodule hp hg.le b hα0 ht hu₀_supp,
    isMildSolution_lpSolution p hp g b α hα0 u₀,
    fun v hv t ht ↦ lpSolution_eq_of_isMildSolution p hp g b α hα0 hv ht,
    fun hu₀_dom ↦ ⟨isClassicalSolution_lpSolution p hp g b α hα0 hu₀_dom, fun t ht ↦ ?_⟩,
    fun t ht ↦ norm_lpSolution_le p hp g b α hα0 u₀ ht⟩
  obtain ⟨_, F, _, hAC, hF, _, hx0, h0⟩ :=
    exists_ac_representative_lpSolution_zero_nonpos p hp hg b hα0 ht hu₀_dom hu₀_supp
  exact ⟨F, hAC, hF, hx0, h0⟩
/-- Direct `L^p(ℝ)` existence and uniqueness theorem when `n₀ ∈ lpSupportIciZeroSubmodule p`. -/
theorem cellGrowth_existence_uniqueness_lp_of_support (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {g b α : ℝ} (hg : 0 < g) (hb : 0 < b) (hα : 1 < α)
    {n₀ : Lp ℝ p (volume : Measure ℝ)} (hn₀_nn : n₀ ∈ lpNonnegCone p)
    (hn₀_supp : n₀ ∈ lpSupportIciZeroSubmodule p) :
    let hα0 : 0 < α := zero_lt_one.trans hα; let u := lpSolution p hp g b α hα0 n₀
    (∀ t : ℝ, 0 ≤ t → HasSum (fun n ↦ lpDysonTerm p hp g b α hα0 n t n₀) (u t) ∧
      u t = ∑' n, lpDysonTerm p hp g b α hα0 n t n₀) ∧
    (∀ t : ℝ, 0 ≤ t → u t ∈ lpNonnegCone p) ∧ (∀ t : ℝ, 0 ≤ t → u t ∈ lpSupportIciZeroSubmodule p) ∧
    IsMildSolution (lpCellGrowthGroup p hp g b α hα0).generator n₀ u ∧
    (∀ v : ℝ → Lp ℝ p (volume : Measure ℝ),
      IsMildSolution (lpCellGrowthGroup p hp g b α hα0).generator n₀ v → EqOn v u (Ici 0)) ∧
    (∀ t : ℝ, 0 ≤ t → ‖u t‖ ≤ Real.exp (t * ‖lpPantographOp p hp b α hα0‖) * ‖n₀‖) := by
  have hcut : lpZeroNonposCLM p n₀ = n₀ := lpZeroNonposCLM_eq_self_of_mem hn₀_supp
  obtain ⟨hser, hnn, hsupp, hmild, huniq, -, hest⟩ :=
    cellGrowth_existence_uniqueness_lp p hp hg hb hα hn₀_nn
  rw [hcut] at hser hnn hsupp hmild huniq hest; exact ⟨hser, hnn, hsupp, hmild, huniq, hest⟩
/-- Existence, uniqueness, uniform and pointwise Dyson–Phillips series representation, positivity,
pointwise initial and boundary conditions, classical IBVP regularity on `D(A)`, and exponential
growth bound on `BoundedUniformContinuousFun` (`0 < g`, `0 < b`, `1 < α`). -/
theorem cellGrowth_existence_uniqueness_buc {g b α : ℝ} (hg : 0 < g) (hb : 0 < b) (hα : 1 < α)
    {n₀ : BoundedUniformContinuousFun} (hn₀_nn : n₀ ∈ bucNonnegCone)
    (hn₀_supp : n₀ ∈ bucSupportIciZeroSubmodule) : let u := bucSolution g b α n₀
    (∀ t : ℝ, 0 ≤ t → HasSum (fun n ↦ bucDysonTerm g b α n t n₀) (u t) ∧
      u t = ∑' n, bucDysonTerm g b α n t n₀ ∧
      ∀ x : ℝ, (u t).val x = ∑' n, (bucDysonTerm g b α n t n₀).val x) ∧
    (∀ t : ℝ, 0 ≤ t → u t ∈ bucNonnegCone) ∧
    (∀ t : ℝ, 0 ≤ t → u t ∈ bucSupportIciZeroSubmodule ∧ (u t).val 0 = 0) ∧
    (∀ x : ℝ, (u 0).val x = n₀.val x) ∧ IsMildSolution (bucCellGrowthGroup g b α).generator n₀ u ∧
    (∀ v : ℝ → BoundedUniformContinuousFun,
      IsMildSolution (bucCellGrowthGroup g b α).generator n₀ v → EqOn v u (Ici 0)) ∧
    (n₀ ∈ (bucShiftGroup g).domain →
      IsTransformedIBVPSolution g b α n₀.val (fun x t ↦ (u t).val x)) ∧
    (∀ t : ℝ, 0 ≤ t → ‖u t‖ ≤ Real.exp (t * ‖bucPantographOp b α‖) * ‖n₀‖) := by
  have hα0 : 0 ≤ α := (zero_lt_one.trans hα).le
  refine ⟨fun t ht ↦ ⟨hasSum_bucDysonTerm_apply g b α ht n₀,
      bucSolution_eq_tsum_bucDysonTerm g b α ht n₀, bucSolution_val_eq_tsum g b α ht n₀⟩,
    fun t ht ↦ bucSolution_mem_bucNonnegCone g hb.le α ht hn₀_nn,
    fun t ht ↦ ⟨bucSolution_mem_bucSupportIciZeroSubmodule hg.le b hα0 ht hn₀_supp,
      bucSolution_zero_val_eq_zero hg.le b hα0 ht hn₀_supp⟩,
    fun x ↦ by rw [bucSolution_zero], isMildSolution_bucSolution g b α n₀,
    fun v hv t ht ↦ bucSolution_eq_of_isMildSolution g b α hv ht,
    fun hdom ↦ isTransformedIBVPSolution_bucSolution hg b hα0 hdom hn₀_supp,
    fun t ht ↦ norm_bucSolution_le g b α n₀ ht⟩

/-! ### 4. Dyson–Phillips truncation remainder bounds and probability-density counterexample -/

/-- Operator-norm Hille–Phillips remainder bound on `L^p(ℝ)` (`1 ≤ p < ∞`, `0 ≤ t`). -/
theorem norm_lpCellGrowthGroup_sub_sum_lpDysonTerm_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (g b α : ℝ) (hα : 0 < α) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖lpCellGrowthGroup p hp g b α hα t - ∑ k ∈ Finset.range (n + 1), lpDysonTerm p hp g b α hα k t‖
      ≤ ‖lpPantographOp p hp b α hα‖ ^ (n + 1) * t ^ (n + 1) *
        Real.exp (t * ‖lpPantographOp p hp b α hα‖) / ((n + 1).factorial : ℝ) := by
  rw [← (lpCellGrowthGroup p hp g b α hα).toSemigroup_realOperator_of_nonneg ht]
  exact StronglyContinuousSemigroup.norm_realOperator_sub_sum_dysonPhillipsTerm_le_of_zero_one
    (lpCellGrowthGroup_toSemigroup_gen p hp g b α hα)
    (lpShiftGroup_hasGrowthBound p hp g).toSemigroup n ht
/-- Sharp vector-norm Dyson–Phillips truncation remainder bound on `L^p(ℝ)` (`0 ≤ t`). -/
theorem norm_lpSolution_sub_sum_lpDysonTerm_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g b α : ℝ)
    (hα : 0 < α) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (u₀ : Lp ℝ p (volume : Measure ℝ)) :
    ‖lpSolution p hp g b α hα u₀ t - ∑ k ∈ Finset.range (n + 1), lpDysonTerm p hp g b α hα k t u₀‖
      ≤ ‖lpPantographOp p hp b α hα‖ ^ (n + 1) * t ^ (n + 1) *
        Real.exp (t * ‖lpPantographOp p hp b α hα‖) / ((n + 1).factorial : ℝ) * ‖u₀‖ := by
  rw [lpSolution_def, ← (lpCellGrowthGroup p hp g b α hα).toSemigroup_realOperator_of_nonneg ht]
  exact StronglyContinuousSemigroup.norm_realOperator_apply_sub_sum_dysonPhillipsTerm_le_of_zero_one
    (lpCellGrowthGroup_toSemigroup_gen p hp g b α hα)
    (lpShiftGroup_hasGrowthBound p hp g).toSemigroup n ht u₀
theorem norm_lpSolution_sub_sum_lpDysonTerm_le_of_norm_le_one (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (g b α : ℝ) (hα : 0 < α) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    {u₀ : Lp ℝ p (volume : Measure ℝ)} (hu₀ : ‖u₀‖ ≤ 1) :
    ‖lpSolution p hp g b α hα u₀ t - ∑ k ∈ Finset.range (n + 1), lpDysonTerm p hp g b α hα k t u₀‖
      ≤ ‖lpPantographOp p hp b α hα‖ ^ (n + 1) * t ^ (n + 1) *
        Real.exp (t * ‖lpPantographOp p hp b α hα‖) / ((n + 1).factorial : ℝ) :=
  (norm_lpSolution_sub_sum_lpDysonTerm_le p hp g b α hα n ht u₀).trans
    (mul_le_of_le_one_right (by positivity) hu₀)
private lemma norm_l1_eq_one_of_nonneg_integral {u₀ : LpR 1} (hu₀_nn : u₀ ∈ lpNonnegCone 1)
    (hu₀_mass : ∫ x, (u₀ : ℝ → ℝ) x = 1) : ‖u₀‖ = 1 := by
  rw [L1.norm_eq_integral_norm, ← hu₀_mass]
  refine integral_congr_ae (((mem_lpNonnegCone_iff_ae u₀).mp hu₀_nn).mono fun _ hx ↦ ?_)
  dsimp only [Pi.zero_apply] at hx; exact Real.norm_of_nonneg hx
/-- On `L¹(ℝ)`, every non-negative probability density (`∫ u₀ = 1`) satisfies the unscaled
Dyson–Phillips truncation remainder bound (`0 ≤ t`). -/
theorem norm_l1Solution_sub_sum_lpDysonTerm_le_of_integral_eq_one (g b α : ℝ) (hα : 0 < α)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) {u₀ : Lp ℝ 1 (volume : Measure ℝ)}
    (hu₀_nn : u₀ ∈ lpNonnegCone 1) (hu₀_mass : ∫ x, (u₀ : ℝ → ℝ) x = 1) :
    ‖lpSolution 1 ENNReal.one_ne_top g b α hα u₀ t -
        ∑ k ∈ Finset.range (n + 1), lpDysonTerm 1 ENNReal.one_ne_top g b α hα k t u₀‖ ≤
      ‖lpPantographOp 1 ENNReal.one_ne_top b α hα‖ ^ (n + 1) * t ^ (n + 1) *
        Real.exp (t * ‖lpPantographOp 1 ENNReal.one_ne_top b α hα‖) / ((n + 1).factorial : ℝ) :=
  norm_lpSolution_sub_sum_lpDysonTerm_le_of_norm_le_one 1 ENNReal.one_ne_top g b α hα n ht
    (norm_l1_eq_one_of_nonneg_integral hu₀_nn hu₀_mass).le
/-- Operator-norm Hille–Phillips remainder bound on `BoundedUniformContinuousFun` (`0 ≤ t`). -/
theorem norm_bucCellGrowthGroup_sub_sum_bucDysonTerm_le (g b α : ℝ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖bucCellGrowthGroup g b α t - ∑ k ∈ Finset.range (n + 1), bucDysonTerm g b α k t‖ ≤
      ‖bucPantographOp b α‖ ^ (n + 1) * t ^ (n + 1) *
        Real.exp (t * ‖bucPantographOp b α‖) / ((n + 1).factorial : ℝ) := by
  rw [← (bucCellGrowthGroup g b α).toSemigroup_realOperator_of_nonneg ht]
  exact StronglyContinuousSemigroup.norm_realOperator_sub_sum_dysonPhillipsTerm_le_of_zero_one
    (bucCellGrowthGroup_toSemigroup_gen g b α) (bucShiftGroup_hasGrowthBound g).toSemigroup n ht
/-- Sharp vector-norm Dyson–Phillips truncation remainder bound on `BoundedUniformContinuousFun`. -/
theorem norm_bucSolution_sub_sum_bucDysonTerm_le (g b α : ℝ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (u₀ : BoundedUniformContinuousFun) :
    ‖bucSolution g b α u₀ t - ∑ k ∈ Finset.range (n + 1), bucDysonTerm g b α k t u₀‖ ≤
      ‖bucPantographOp b α‖ ^ (n + 1) * t ^ (n + 1) *
        Real.exp (t * ‖bucPantographOp b α‖) / ((n + 1).factorial : ℝ) * ‖u₀‖ := by
  rw [bucSolution_def, ← (bucCellGrowthGroup g b α).toSemigroup_realOperator_of_nonneg ht]
  exact StronglyContinuousSemigroup.norm_realOperator_apply_sub_sum_dysonPhillipsTerm_le_of_zero_one
    (bucCellGrowthGroup_toSemigroup_gen g b α) (bucShiftGroup_hasGrowthBound g).toSemigroup n ht u₀
theorem norm_bucSolution_sub_sum_bucDysonTerm_le_of_norm_le_one (g b α : ℝ) (n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) {u₀ : BoundedUniformContinuousFun} (hu₀ : ‖u₀‖ ≤ 1) :
    ‖bucSolution g b α u₀ t - ∑ k ∈ Finset.range (n + 1), bucDysonTerm g b α k t u₀‖ ≤
      ‖bucPantographOp b α‖ ^ (n + 1) * t ^ (n + 1) *
        Real.exp (t * ‖bucPantographOp b α‖) / ((n + 1).factorial : ℝ) :=
  (norm_bucSolution_sub_sum_bucDysonTerm_le g b α n ht u₀).trans
    (mul_le_of_le_one_right (by positivity) hu₀)

private def quarticBumpRaw (x : ℝ) : ℝ := (75 / 4 : ℝ) * (max 0 (1 - 400 * (x - 21 / 20) ^ 2)) ^ 2
private def quarticBumpDerivRaw (x : ℝ) : ℝ :=
  -(30000 : ℝ) * (x - 21 / 20) * max 0 (1 - 400 * (x - 21 / 20) ^ 2)
private lemma quarticBump_arg_nonpos {x : ℝ} (hx : x ∉ Ioo (1 : ℝ) (11 / 10)) :
    1 - 400 * (x - 21 / 20) ^ 2 ≤ 0 := by
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx; rcases hx with h1 | h2 <;> nlinarith
private lemma quarticBumpRaw_eq_zero_of_notMem {x : ℝ} (hx : x ∉ Ioo (1 : ℝ) (11 / 10)) :
    quarticBumpRaw x = 0 := by simp [quarticBumpRaw, max_eq_left (quarticBump_arg_nonpos hx)]
private lemma quarticBumpDerivRaw_eq_zero_of_notMem {x : ℝ} (hx : x ∉ Ioo (1 : ℝ) (11 / 10)) :
    quarticBumpDerivRaw x = 0 := by
  simp [quarticBumpDerivRaw, max_eq_left (quarticBump_arg_nonpos hx)]
private lemma quarticBumpRaw_eq_poly_of_mem {x : ℝ} (hx : x ∈ Icc (1 : ℝ) (11 / 10)) :
    quarticBumpRaw x = (75 / 4 : ℝ) * (1 - 400 * (x - 21 / 20) ^ 2) ^ 2 := by
  simp [quarticBumpRaw, max_eq_right (by nlinarith [hx.1, hx.2] : 0 ≤ 1 - 400 * (x - 21 / 20) ^ 2)]
private lemma hasCompactSupport_quarticBumpRaw : HasCompactSupport quarticBumpRaw :=
  HasCompactSupport.intro isCompact_Icc fun _ hx ↦
    quarticBumpRaw_eq_zero_of_notMem fun h ↦ hx (Ioo_subset_Icc_self h)
private lemma continuous_quarticBumpRaw : Continuous quarticBumpRaw := by
  unfold quarticBumpRaw; fun_prop
private lemma continuous_quarticBumpDerivRaw : Continuous quarticBumpDerivRaw := by
  unfold quarticBumpDerivRaw; fun_prop
private lemma quarticBumpRaw_nonneg (x : ℝ) : 0 ≤ quarticBumpRaw x := by
  unfold quarticBumpRaw; positivity
private lemma norm_quarticBumpRaw_le (x : ℝ) : ‖quarticBumpRaw x‖ ≤ 75 / 4 := by
  rw [Real.norm_of_nonneg (quarticBumpRaw_nonneg x)]
  have h0 : 0 ≤ max 0 (1 - 400 * (x - 21 / 20) ^ 2) := le_max_left _ _
  have h1 := max_le zero_le_one (by nlinarith [sq_nonneg (x - 21 / 20)] :
    1 - 400 * (x - 21 / 20) ^ 2 ≤ 1)
  unfold quarticBumpRaw; nlinarith
private lemma norm_quarticBumpDerivRaw_le (x : ℝ) : ‖quarticBumpDerivRaw x‖ ≤ 1500 := by
  by_cases hx : x ∈ Ioo (1 : ℝ) (11 / 10)
  · have hnn : 0 ≤ 1 - 400 * (x - 21 / 20) ^ 2 := by nlinarith [hx.1, hx.2]
    have h1 : 1 - 400 * (x - 21 / 20) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x - 21 / 20)]
    have habs : |x - 21 / 20| ≤ 1 / 20 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [Real.norm_eq_abs]; unfold quarticBumpDerivRaw; rw [max_eq_right hnn, abs_mul, abs_mul,
      abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 30000), abs_of_nonneg hnn]; nlinarith
  · rw [quarticBumpDerivRaw_eq_zero_of_notMem hx, norm_zero]; norm_num
private def quarticBumpBUC : BoundedUniformContinuousFun :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup quarticBumpRaw continuous_quarticBumpRaw
      (75 / 4) norm_quarticBumpRaw_le, (BoundedContinuousFunction.mem_uniformContinuousSubmodule _)
      |>.mpr (hasCompactSupport_quarticBumpRaw.uniformContinuous_of_continuous
        continuous_quarticBumpRaw)⟩
private lemma quarticBumpBUC_val_eq : (quarticBumpBUC.val : ℝ → ℝ) = quarticBumpRaw := by rfl
private def quarticBumpDerivBUC : BoundedUniformContinuousFun :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup quarticBumpDerivRaw
      continuous_quarticBumpDerivRaw 1500 norm_quarticBumpDerivRaw_le,
    (BoundedContinuousFunction.mem_uniformContinuousSubmodule _).mpr
      ((HasCompactSupport.intro isCompact_Icc fun _ hx ↦ quarticBumpDerivRaw_eq_zero_of_notMem
        fun h ↦ hx (Ioo_subset_Icc_self h)).uniformContinuous_of_continuous
        continuous_quarticBumpDerivRaw)⟩
private lemma hasDerivAt_quarticBumpPoly (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (75 / 4 : ℝ) * (1 - 400 * (y - 21 / 20) ^ 2) ^ 2)
      (-(30000 : ℝ) * (x - 21 / 20) * (1 - 400 * (x - 21 / 20) ^ 2)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y - 21 / 20) 1 x := (hasDerivAt_id x).sub_const (21 / 20)
  have h2 : HasDerivAt (fun y : ℝ ↦ 1 - 400 * (y - 21 / 20) ^ 2) (-800 * (x - 21 / 20)) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub ((h1.pow 2).const_mul 400)).congr_deriv (by ring)
  exact ((h2.pow 2).const_mul (75 / 4 : ℝ)).congr_deriv (by ring)
private lemma hasDerivAt_quarticBumpRaw (x : ℝ) :
    HasDerivAt quarticBumpRaw (quarticBumpDerivRaw x) x := by
  rcases lt_trichotomy x 1 with hx_lt | rfl | hx_gt
  · rw [quarticBumpDerivRaw_eq_zero_of_notMem fun h ↦ hx_lt.not_ge h.1.le]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (eventually_of_mem
      (Iio_mem_nhds hx_lt) fun _ hy ↦ quarticBumpRaw_eq_zero_of_notMem fun h ↦ hy.not_ge h.1.le)
  · have hl : HasDerivWithinAt quarticBumpRaw 0 (Iic 1) 1 :=
      (hasDerivWithinAt_const (1 : ℝ) (Iic 1) (0 : ℝ)).congr
        (fun _ hy ↦ quarticBumpRaw_eq_zero_of_notMem fun h ↦ h.1.not_ge hy)
        (quarticBumpRaw_eq_zero_of_notMem fun h ↦ h.1.ne rfl)
    have hr : HasDerivWithinAt quarticBumpRaw 0 (Ici 1) 1 :=
      (((hasDerivAt_quarticBumpPoly 1).congr_deriv (by norm_num)).hasDerivWithinAt
        |>.congr_of_eventuallyEq (mem_nhdsWithin.mpr ⟨Iio (11 / 10), isOpen_Iio, by norm_num,
          fun _ hy ↦ quarticBumpRaw_eq_poly_of_mem ⟨hy.2, hy.1.le⟩⟩)
          (quarticBumpRaw_eq_poly_of_mem ⟨le_rfl, by norm_num⟩))
    have hu := hl.union hr; rw [Iic_union_Ici, hasDerivWithinAt_univ] at hu
    rwa [quarticBumpDerivRaw_eq_zero_of_notMem fun h ↦ h.1.ne rfl]
  · rcases lt_trichotomy x (11 / 10) with hx_in | rfl | hx_hi
    · have hdrv : quarticBumpDerivRaw x =
          -(30000 : ℝ) * (x - 21 / 20) * (1 - 400 * (x - 21 / 20) ^ 2) := by
        simp [quarticBumpDerivRaw,
          max_eq_right (by nlinarith [hx_gt, hx_in] : 0 ≤ 1 - 400 * (x - 21 / 20) ^ 2)]
      rw [hdrv]; exact (hasDerivAt_quarticBumpPoly x).congr_of_eventuallyEq (eventually_of_mem
        (Ioo_mem_nhds hx_gt hx_in) fun _ hy ↦ quarticBumpRaw_eq_poly_of_mem ⟨hy.1.le, hy.2.le⟩)
    · have hp11 : HasDerivAt _ (0 : ℝ) (11 / 10 : ℝ) :=
        (hasDerivAt_quarticBumpPoly (11 / 10)).congr_deriv (by norm_num)
      have hl : HasDerivWithinAt quarticBumpRaw 0 (Iic (11 / 10)) (11 / 10) :=
        hp11.hasDerivWithinAt.congr_of_eventuallyEq (mem_nhdsWithin.mpr ⟨Ioi 1, isOpen_Ioi,
          by norm_num, fun _ hy ↦ quarticBumpRaw_eq_poly_of_mem ⟨hy.1.le, hy.2⟩⟩)
          (quarticBumpRaw_eq_poly_of_mem ⟨by norm_num, le_rfl⟩)
      have hr : HasDerivWithinAt quarticBumpRaw 0 (Ici (11 / 10)) (11 / 10) :=
        (hasDerivWithinAt_const (11 / 10 : ℝ) (Ici (11 / 10)) (0 : ℝ)).congr
          (fun _ hy ↦ quarticBumpRaw_eq_zero_of_notMem fun h ↦ h.2.not_ge hy)
          (quarticBumpRaw_eq_zero_of_notMem fun h ↦ h.2.ne rfl)
      have hu := hl.union hr; rw [Iic_union_Ici, hasDerivWithinAt_univ] at hu
      rwa [quarticBumpDerivRaw_eq_zero_of_notMem fun h ↦ h.2.ne rfl]
    · rw [quarticBumpDerivRaw_eq_zero_of_notMem fun h ↦ hx_hi.not_ge h.2.le]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (eventually_of_mem
        (Ioi_mem_nhds hx_hi) fun _ hy ↦ quarticBumpRaw_eq_zero_of_notMem fun h ↦ hy.not_ge h.2.le)
private lemma integral_quarticBumpRaw_eq_one : ∫ x, quarticBumpRaw x = 1 := by
  let P : ℝ → ℝ := fun x ↦
    (75 / 4 : ℝ) * ((x - 21 / 20) - (800 / 3) * (x - 21 / 20) ^ 3 + 32000 * (x - 21 / 20) ^ 5)
  have hP : ∀ x ∈ uIcc (1 : ℝ) (11 / 10), HasDerivAt P (quarticBumpRaw x) x := fun x hx ↦ by
    rw [uIcc_of_le (by norm_num)] at hx; rw [quarticBumpRaw_eq_poly_of_mem hx]
    have h1 : HasDerivAt (fun y : ℝ ↦ y - 21 / 20) 1 x := (hasDerivAt_id x).sub_const (21 / 20)
    exact (((h1.sub ((h1.pow 3).const_mul (800 / 3 : ℝ))).add
      ((h1.pow 5).const_mul (32000 : ℝ))).const_mul (75 / 4 : ℝ)).congr_deriv (by ring)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (1 : ℝ) (11 / 10))
      (fun _ hx ↦ quarticBumpRaw_eq_zero_of_notMem fun h ↦ hx ⟨h.1, h.2.le⟩),
    ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_eq_sub_of_hasDerivAt
      hP (continuous_quarticBumpRaw.intervalIntegrable _ _)]; dsimp only [P]; norm_num
/-- Concrete probability-density counterexample on `BoundedUniformContinuousFun` at `g = 1 > 0`,
`μ = 1 > 0`, `b = 1 > 0`, `α = 2 > 1`: a compactly supported non-negative `C^1_{\mathrm{ub}}`
probability density `n₀` supported in `(0, ∞)` (solving the classical cell growth IBVP) and `t > 0`
at `n = 0` violate the unscaled Hille–Phillips bound without `‖n₀‖`. -/
theorem exists_buc_probDensity_remark_remainder_counterexample :
    let g : ℝ := 1; let μ : ℝ := 1; let b : ℝ := 1; let α : ℝ := 2
    0 < g ∧ 0 < μ ∧ 0 < b ∧ 1 < α ∧ ∃ (n₀ : BoundedUniformContinuousFun) (t : ℝ),
      0 < t ∧ n₀ ∈ bucNonnegCone ∧ n₀ ∈ bucSupportIciZeroSubmodule ∧
      n₀ ∈ (bucShiftGroup g).domain ∧ IsCellGrowthIBVPSolution g μ b α n₀.val
        (gaugeTransform b μ (fun x s ↦ (bucSolution g b α n₀ s).val x)) ∧
      HasCompactSupport (n₀.val : ℝ → ℝ) ∧ Integrable (n₀.val : ℝ → ℝ) volume ∧
      (∫ x, n₀.val x = 1) ∧ (∫ x in Ici 0, n₀.val x = 1) ∧
      ‖bucPantographOp b α‖ ^ (0 + 1) * t ^ (0 + 1) * Real.exp (t * ‖bucPantographOp b α‖) /
          ((0 + 1).factorial : ℝ) <
        ‖bucSolution g b α n₀ t - ∑ k ∈ Finset.range (0 + 1), bucDysonTerm g b α k t n₀‖ := by
  dsimp only; have hnn := (mem_bucNonnegCone_iff quarticBumpBUC).mpr quarticBumpRaw_nonneg
  have hsupp := (mem_bucSupportIciZeroSubmodule_iff quarticBumpBUC).mpr fun x hx ↦
    quarticBumpRaw_eq_zero_of_notMem fun h ↦ by linarith [h.1]
  have hdom : quarticBumpBUC ∈ (bucShiftGroup 1).domain :=
    mem_bucShiftGroup_domain_of_hasDerivAt 1 (f' := quarticBumpDerivBUC) hasDerivAt_quarticBumpRaw
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, quarticBumpBUC, 1 / 1000,
    by norm_num, hnn, hsupp, hdom,
    isCellGrowthIBVPSolution_gaugeTransform_bucSolution zero_lt_one 1 1 (by norm_num) hdom hsupp,
    quarticBumpBUC_val_eq.symm ▸ hasCompactSupport_quarticBumpRaw, quarticBumpBUC_val_eq.symm ▸
      continuous_quarticBumpRaw.integrable_of_hasCompactSupport hasCompactSupport_quarticBumpRaw,
    by rw [quarticBumpBUC_val_eq]; exact integral_quarticBumpRaw_eq_one, ?_, ?_⟩
  · rw [quarticBumpBUC_val_eq,
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici (0 : ℝ)) fun _ hx ↦
        quarticBumpRaw_eq_zero_of_notMem fun h ↦ hx (mem_Ici.mpr (zero_le_one.trans h.1.le))]
    exact integral_quarticBumpRaw_eq_one
  · let t : ℝ := 1 / 1000; let x₀ : ℝ := 21 / 40; have ht : 0 ≤ t := by positivity
    let R := bucSolution 1 1 2 quarticBumpBUC t -
      ∑ k ∈ Finset.range (0 + 1), bucDysonTerm 1 1 2 k t quarticBumpBUC
    have hR_val : R.val x₀ = (bucSolution 1 1 2 quarticBumpBUC t).val x₀ -
        (bucDysonTerm 1 1 2 0 t quarticBumpBUC).val x₀ := by dsimp only [R]; rw [← bucEvalCLM_apply,
      Finset.sum_range_one, map_sub, bucEvalCLM_apply, bucEvalCLM_apply]
    have htail : HasSum (fun k : ℕ ↦ (bucDysonTerm 1 1 2 (k + 1) t quarticBumpBUC).val x₀)
        (R.val x₀) := by rw [hR_val]; simpa only [Finset.sum_range_one] using
      (hasSum_nat_add_iff' 1).mpr (hasSum_bucDysonTerm_eval 1 1 2 ht quarticBumpBUC x₀)
    have hterm_le : (bucDysonTerm 1 1 2 1 t quarticBumpBUC).val x₀ ≤ R.val x₀ :=
      le_hasSum htail 0 fun k _ ↦ (mem_bucNonnegCone_iff _).mp
        (bucDysonTerm_mem_bucNonnegCone 1 zero_le_one 2 (k + 1) t hnn) x₀
    have hS1_ge : (36 / 1000 : ℝ) ≤ (bucDysonTerm 1 1 2 1 t quarticBumpBUC).val x₀ := by
      rw [bucDysonTerm_succ_val_apply 1 1 2 0 ht quarticBumpBUC x₀]
      have hcont : Continuous fun s : ℝ ↦
          (1 : ℝ) * 2 ^ 2 * quarticBumpRaw (2 * (x₀ - 1 * (t - s)) - 1 * s) :=
        continuous_const.mul (continuous_quarticBumpRaw.comp (by fun_prop))
      have hint : IntegrableOn (fun s : ℝ ↦ 1 * 2 ^ 2 *
          (bucDysonTerm 1 1 2 0 s quarticBumpBUC).val (2 * (x₀ - 1 * (t - s)))) (Ioc 0 t) volume :=
        hcont.integrableOn_Ioc.congr_fun (fun s hs ↦ by
          rw [bucDysonTerm_zero_of_nonneg 1 1 2 hs.1.le, coe_bucShiftGroup_apply]; rfl)
          measurableSet_Ioc
      have hpt : ∀ s ∈ Ioc 0 t, (36 : ℝ) ≤ 1 * 2 ^ 2 *
          (bucDysonTerm 1 1 2 0 s quarticBumpBUC).val (2 * (x₀ - 1 * (t - s))) := fun s hs ↦ by
        rw [bucDysonTerm_zero_of_nonneg 1 1 2 hs.1.le, coe_bucShiftGroup_apply]
        change (36 : ℝ) ≤ 1 * 2 ^ 2 * quarticBumpRaw (2 * (x₀ - 1 * (t - s)) - 1 * s)
        rw [quarticBumpRaw_eq_poly_of_mem ⟨by dsimp only [x₀, t] at hs ⊢; linarith [hs.1, hs.2],
          by dsimp only [x₀, t] at hs ⊢; linarith [hs.1, hs.2]⟩]
        have hsq : ((2 * (x₀ - 1 * (t - s)) - 1 * s) - 21 / 20) ^ 2 ≤ (1 / 500 : ℝ) ^ 2 := by
          dsimp only [x₀, t] at hs ⊢; nlinarith [hs.1, hs.2]
        nlinarith
      calc (36 / 1000 : ℝ) = ∫ _ in Ioc (0 : ℝ) t, (36 : ℝ) := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal ht, smul_eq_mul]; dsimp only [t]; norm_num
        _ ≤ _ := setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne) hint
            measurableSet_Ioc hpt
    have hnorm_R : (36 / 1000 : ℝ) ≤ ‖R‖ :=
      (hS1_ge.trans hterm_le).trans ((le_abs_self (R.val x₀)).trans (R.val.norm_coe_le_norm x₀))
    have hmul := mul_lt_mul_of_pos_right
      (Real.add_one_lt_exp (by norm_num : -(1 / 250 : ℝ) ≠ 0)) (Real.exp_pos (1 / 250 : ℝ))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul; rw [norm_bucPantographOp]
    have hrhs_eq : (|(1 : ℝ)| * 2 ^ 2) ^ (0 + 1) * t ^ (0 + 1) *
        Real.exp (t * (|(1 : ℝ)| * 2 ^ 2)) / ((0 + 1).factorial : ℝ) =
        (1 / 250 : ℝ) * Real.exp (1 / 250 : ℝ) := by dsimp only [t]; norm_num
    rw [hrhs_eq]; change _ < ‖R‖; linarith

private lemma uniformContinuous_max_zero : UniformContinuous (fun x : ℝ ↦ max x 0) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨ε, hε, fun {a b} hab ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hab ⊢
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
    simp only [ha, hb, max_eq_left, max_eq_right] <;> constructor <;> linarith

/-- Continuous half-line clamping map `x ↦ n₀(max x 0)` on `BoundedUniformContinuousFun`, realizing
the zero cutoff on `(-∞, 0]` within `C_{ub}(ℝ)` whenever `n₀(0) = 0`. -/
def bucZeroNonpos (n₀ : BoundedUniformContinuousFun) : BoundedUniformContinuousFun :=
  ⟨n₀.val.compContinuous ⟨fun x : ℝ ↦ max x 0, uniformContinuous_max_zero.continuous⟩,
    (BoundedContinuousFunction.mem_uniformContinuousSubmodule _).mpr <|
      ((BoundedContinuousFunction.mem_uniformContinuousSubmodule n₀.val).mp n₀.property).comp
        uniformContinuous_max_zero⟩

@[simp, grind =]
theorem coe_bucZeroNonpos_apply (n₀ : BoundedUniformContinuousFun) (x : ℝ) :
    (bucZeroNonpos n₀).val x = n₀.val (max x 0) := by
  rw [bucZeroNonpos]; rfl

theorem norm_bucZeroNonpos_le (n₀ : BoundedUniformContinuousFun) : ‖bucZeroNonpos n₀‖ ≤ ‖n₀‖ := by
  rw [bucZeroNonpos]; exact n₀.val.norm_compContinuous_le _

theorem bucZeroNonpos_mem_bucNonnegCone {n₀ : BoundedUniformContinuousFun}
    (hn₀ : n₀ ∈ bucNonnegCone) : bucZeroNonpos n₀ ∈ bucNonnegCone :=
  (mem_bucNonnegCone_iff _).mpr fun x ↦ by
    rw [coe_bucZeroNonpos_apply]
    exact (mem_bucNonnegCone_iff _).mp hn₀ (max x 0)

theorem bucZeroNonpos_mem_bucSupportIciZeroSubmodule {n₀ : BoundedUniformContinuousFun}
    (h0 : n₀.val 0 = 0) : bucZeroNonpos n₀ ∈ bucSupportIciZeroSubmodule :=
  (mem_bucSupportIciZeroSubmodule_iff _).mpr fun x hx ↦ by
    rw [coe_bucZeroNonpos_apply, max_eq_right hx, h0]

/-- Existence, uniqueness, Dyson–Phillips series representation, positivity, initial/boundary
conditions, and exponential norm bound on `BoundedUniformContinuousFun` (`0 < g`, `0 < b`, `1 < α`)
for any non-negative `n₀ ∈ C_{ub}(ℝ)` satisfying the corner compatibility condition `n₀(0) = 0`,
via `u₀ = bucZeroNonpos n₀`. -/
theorem cellGrowth_existence_uniqueness_buc_of_apply_zero {g b α : ℝ}
    (hg : 0 < g) (hb : 0 < b) (hα : 1 < α)
    {n₀ : BoundedUniformContinuousFun} (hn₀_nn : n₀ ∈ bucNonnegCone) (hn₀_zero : n₀.val 0 = 0) :
    let u₀ := bucZeroNonpos n₀; let u := bucSolution g b α u₀
    (∀ t : ℝ, 0 ≤ t → HasSum (fun n ↦ bucDysonTerm g b α n t u₀) (u t) ∧
      u t = ∑' n, bucDysonTerm g b α n t u₀ ∧
      ∀ x : ℝ, (u t).val x = ∑' n, (bucDysonTerm g b α n t u₀).val x) ∧
    (∀ t : ℝ, 0 ≤ t → u t ∈ bucNonnegCone) ∧
    (∀ t : ℝ, 0 ≤ t → u t ∈ bucSupportIciZeroSubmodule ∧ (u t).val 0 = 0) ∧
    (∀ x : ℝ, 0 ≤ x → (u 0).val x = n₀.val x) ∧
    IsMildSolution (bucCellGrowthGroup g b α).generator u₀ u ∧
    (∀ v : ℝ → BoundedUniformContinuousFun,
      IsMildSolution (bucCellGrowthGroup g b α).generator u₀ v → EqOn v u (Ici 0)) ∧
    (∀ t : ℝ, 0 ≤ t → ‖u t‖ ≤ Real.exp (t * ‖bucPantographOp b α‖) * ‖n₀‖) := by
  intro u₀ u
  obtain ⟨hser, hnn, hsupp, _, hmild, huniq, -, hest⟩ := cellGrowth_existence_uniqueness_buc hg hb
    hα (bucZeroNonpos_mem_bucNonnegCone hn₀_nn)
    (bucZeroNonpos_mem_bucSupportIciZeroSubmodule hn₀_zero)
  refine ⟨hser, hnn, hsupp, fun x hx ↦ ?_, hmild, huniq, fun t ht ↦ (hest t ht).trans
    (mul_le_mul_of_nonneg_left (norm_bucZeroNonpos_le n₀) (Real.exp_nonneg _))⟩
  dsimp only [u, u₀]
  rw [bucSolution_zero, coe_bucZeroNonpos_apply, max_eq_left hx]

/-- Necessity of `n₀(0) = 0` on `BoundedUniformContinuousFun`: there exists a smooth compactly
supported non-negative probability density `n₀ ∈ C^1_{ub}(ℝ)` (`∫ n₀ = 1`) with `n₀(0) > 0` for
which the negative-half-line zero cutoff `x ↦ if x < 0 then 0 else n₀(x)` is discontinuous at `0`
(hence outside `C_{ub}(ℝ)`) and no function `u : ℝ → ℝ → ℝ` can simultaneously satisfy `u(x, 0) =
n₀(x)` for `x ≥ 0` and `u(0, t) = 0` for `t ≥ 0`. -/
theorem exists_buc_probDensity_incompatible_at_zero :
    ∃ n₀ : BoundedUniformContinuousFun,
      n₀ ∈ bucNonnegCone ∧ n₀ ∈ (bucShiftGroup 1).domain ∧
      HasCompactSupport (n₀.val : ℝ → ℝ) ∧ Integrable (n₀.val : ℝ → ℝ) volume ∧
      (∫ x, n₀.val x = 1) ∧ 0 < n₀.val 0 ∧
      ¬ Continuous (fun x : ℝ ↦ if x < 0 then (0 : ℝ) else n₀.val x) ∧
      ¬ ∃ u : ℝ → ℝ → ℝ, (∀ x : ℝ, 0 ≤ x → u x 0 = n₀.val x) ∧ (∀ t : ℝ, 0 ≤ t → u 0 t = 0) := by
  let n₀ : BoundedUniformContinuousFun := bucShiftGroup 1 (-21 / 20) quarticBumpBUC
  have hnn : n₀ ∈ bucNonnegCone := bucShiftGroup_mem_bucNonnegCone 1 (-21 / 20)
    ((mem_bucNonnegCone_iff quarticBumpBUC).mpr quarticBumpRaw_nonneg)
  have hdom_q : quarticBumpBUC ∈ (bucShiftGroup 1).domain :=
    mem_bucShiftGroup_domain_of_hasDerivAt 1 (f' := quarticBumpDerivBUC) hasDerivAt_quarticBumpRaw
  have hdom : n₀ ∈ (bucShiftGroup 1).domain := (bucShiftGroup 1).map_mem_domain ⟨_, hdom_q⟩ _
  have hval : ∀ x : ℝ, n₀.val x = quarticBumpRaw (x + 21 / 20) := fun x ↦ by
    dsimp only [n₀]; rw [coe_bucShiftGroup_apply, quarticBumpBUC_val_eq]; ring_nf
  have hcs : HasCompactSupport (n₀.val : ℝ → ℝ) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1)) fun x hx ↦ ?_
    rw [hval]
    exact quarticBumpRaw_eq_zero_of_notMem fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩
  have hint : Integrable (n₀.val : ℝ → ℝ) volume :=
    n₀.val.continuous.integrable_of_hasCompactSupport hcs
  have hmass : ∫ x, n₀.val x = 1 := by
    simp_rw [hval]; rw [integral_add_right_eq_self quarticBumpRaw (21 / 20)]
    exact integral_quarticBumpRaw_eq_one
  have hpos0 : n₀.val 0 = 75 / 4 := by
    rw [hval, zero_add, quarticBumpRaw_eq_poly_of_mem ⟨by norm_num, by norm_num⟩]; norm_num
  refine ⟨n₀, hnn, hdom, hcs, hint, hmass, by linarith, fun hcont ↦ ?_, fun ⟨u, hic, hbc⟩ ↦ ?_⟩
  · have hseq : Tendsto (fun k : ℕ ↦ -(1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    have htend : Tendsto (fun k : ℕ ↦ if -(1 / ((k : ℝ) + 1)) < 0 then (0 : ℝ)
        else n₀.val (-(1 / ((k : ℝ) + 1)))) atTop (𝓝 (if (0 : ℝ) < 0 then 0 else n₀.val 0)) :=
      (hcont.tendsto 0).comp hseq
    have hzero_seq : (fun k : ℕ ↦ if -(1 / ((k : ℝ) + 1)) < 0 then (0 : ℝ)
        else n₀.val (-(1 / ((k : ℝ) + 1)))) = fun _ ↦ 0 := by
      ext k
      have hneg : -(1 / ((k : ℝ) + 1)) < 0 := neg_neg_of_pos (by positivity)
      split_ifs; rfl
    rw [hzero_seq] at htend
    simp only [lt_irrefl, ↓reduceIte, hpos0] at htend
    have heq := tendsto_nhds_unique htend tendsto_const_nhds; norm_num at heq
  · have h1 := hic 0 le_rfl; have h2 := hbc 0 le_rfl; linarith

end Papers.arxiv_2307_03255

end
