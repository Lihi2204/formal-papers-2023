module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Magal, "A return-to-home model with
   commuting people and workers", arXiv:2309.17030, https://arxiv.org/abs/2309.17030v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.DatkoPazy
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_2309_17030.Basic
public import Papers.arxiv_2309_17030.Convection
public import Papers.arxiv_2309_17030.Diffusion
public import Papers.arxiv_2309_17030.MildPerturbation
public import Papers.arxiv_2309_17030.MildPerturbationFixedPt
public import Papers.arxiv_2309_17030.MildPerturbationSemigroup
public import TauCeti.Analysis.Normed.Operator.LinearPMap.Yosida
public import TauCeti.Analysis.Semigroups.ExponentialShift
public import TauCeti.MeasureTheory.Function.Lp.Operator.Multiplication

import PaperLib.Analysis.Semigroups.Approximation
import PaperLib.Analysis.Semigroups.Duhamel
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
import TauCeti.Analysis.Semigroups.Generator.IteratedDomain
import TauCeti.Analysis.Semigroups.Resolvent.Identity
import TauCeti.LinearAlgebra.LinearPMap.Shift
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift

/-!
# Positivity, Protter–Weinberger Comparison, and Mass Conservation (Section 3.4)

Formalizes the Section 3.3 fixed-point-to-semigroup bridge and all Section 3.4 results of
Pierre Magal's return-to-home paper (`arXiv:2309.17030`) under standard Lean axioms:

1. `TH3.9` bridge: equality on `[0, ∞)` of the weighted contraction mild solution `fullMildSol`
   and the semigroup orbit `t ↦ fullOp hε C hC t v₀`.
2. Hille–Yosida approximations `convYosida` (`B_y^λ`) of the convection generator (`(3.23)–(3.24)`),
   approximating semigroups `fullYosidaSemigroup` (`v_λ`), growth bound `(0, 1)`, and the shifted
   Duhamel formula (`(3.29)`).
3. Compact-time uniform convergence `LE3.11` via Trotter–Kato resolvent convergence.
4. Positivity `TH3.12` on `L¹₊(ℝ²)` and Corollary `3.32` (Protter–Weinberger mild well-posedness
   and positivity for `χ` bounded and uniformly continuous).
5. Total mass conservation `TH3.14` and the `L¹`-contraction bound `‖fullOp hε C hC t‖ ≤ 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_17030

open Filter MeasureTheory Set TauCeti TauCeti.Semigroups Topology
open scoped BoundedContinuousFunction ENNReal NNReal Real

private lemma linearPMap_apply_congr {𝕜 X Y : Type*} [Ring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [AddCommGroup Y] [Module 𝕜 Y] {A B : X →ₗ.[𝕜] Y} (hAB : A = B) {x y : X} (hxy : x = y)
    (hx : x ∈ A.domain) (hy : y ∈ B.domain) : A ⟨x, hx⟩ = B ⟨y, hy⟩ := by
  subst hAB hxy; rfl

/-! ### Section 1: `TH3.9` mild-solution to semigroup bridge -/

/-- Agreement on `[0, ∞)` between the weighted fixed-point mild solution `fullMildSol` and the
analytic semigroup orbit `t ↦ fullOp hε C hC t v₀` (`TH3.9`). -/
theorem fullMildSol_eqOn_fullOp {ε α : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hα : 0 < α) (hK : convDiffContractK hε C hC α < 1)
    (v₀ : L1R2) :
    Set.EqOn (fullMildSol hε C hC hα hK v₀) (fun t ↦ fullOp hε C hC t v₀) (Set.Ici 0) :=
  eqOn_fullOp_of_isFullMildSol hε C hC (isFullMildSol_fullMildSol hε C hC hα hK v₀)

/-- Full Theorem 3.9 (`TH3.9`, `Magal-article.tex:919-925`): for `α₀ > 0` with `K(α₀) < 1`,
`A + B_y` generates an analytic `C₀`-semigroup `fullSemigroup hε C hC` on `L¹(ℝ²)`, every
initial datum `v₀ ∈ L¹(ℝ²)` admits a unique mild solution `t ↦ fullOp hε C hC t v₀` to `(3.14)`,
and on `[0, ∞)` this solution is represented via the unique fixed point `w ∈ L¹_{α₀}` of
`(3.22)`. -/
theorem th3_9 {ε α₀ : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (hα₀ : 0 < α₀) (hK : convDiffContractK hε C hC α₀ < 1) :
    (fullSemigroup hε C hC).complexify.IsAnalyticSemigroup
        (fullSemigroup hε C hC).isComplexLinear_complexify ∧
      (fullSemigroup hε C hC).generator = diffConvGen hε C hC ∧
      ∀ v₀ : L1R2,
        (IsFullMildSol hε C hC v₀ (fun t ↦ fullOp hε C hC t v₀) ∧
          ∀ v : ℝ → L1R2, IsFullMildSol hε C hC v₀ v →
            Set.EqOn v (fun t ↦ fullOp hε C hC t v₀) (Set.Ici 0)) ∧
        ∃ w : WeightedL1 α₀,
          Function.IsFixedPt (convDiffFixedMap hε C hC hα₀ v₀) w ∧
          (∀ w' : WeightedL1 α₀, Function.IsFixedPt (convDiffFixedMap hε C hC hα₀ v₀) w' →
            w' = w) ∧
          ∀ t : ℝ, 0 ≤ t →
            fullOp hε C hC t v₀ = diffOp ε t v₀ +
              ∫ s in Set.Ioc 0 t, diffOp ε (t - s) ((w : ℝ → L1R2) s) := by
  refine ⟨fullSemigroup_complexify_isAnalyticSemigroup hε C hC,
    fullSemigroup_generator hε C hC, fun v₀ ↦ ⟨existsUnique_isFullMildSol hε C hC v₀,
      fullConvFixPt hε C hC hα₀ hK v₀, fullConvFixPt_isFixedPt hε C hC hα₀ hK v₀,
      fun _ hw' ↦ eq_fullConvFixPt_of_isFixedPt hε C hC hα₀ hK v₀ hw', fun t ht ↦ ?_⟩⟩
  exact (fullMildSol_eqOn_fullOp hε C hC hα₀ hK v₀ ht).symm.trans
    (fullMildSol_apply hε C hC hα₀ hK v₀ t)

/-! ### Section 2: Hille–Yosida approximation of `B_y` (`(3.23)–(3.24)`) -/

private lemma mem_resolventSet_convGen (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    {lambda : ℝ} (hlam : 0 < lambda) :
    lambda ∈ LinearPMap.resolventSet (convGen C hC) := by
  rw [convGen_def]
  exact (convSemigroup C hC).mem_resolventSet_generator hlam

private lemma linearPMap_resolvent_convGen_eq (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    {lambda : ℝ} (hlam : 0 < lambda) :
    LinearPMap.resolvent (convGen C hC) lambda = convResolvent C hC lambda hlam := by
  rw [convGen_def, convResolvent_def]
  exact (convSemigroup C hC).generator_resolvent_eq hlam

/-- The convective resolvent `convResolvent` maps `L¹(ℝ²)` into `D(B_y)`. -/
theorem convResolvent_mem_domain (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    {lambda : ℝ} (hlam : 0 < lambda) (u : L1R2) :
    convResolvent C hC lambda hlam u ∈ (convGen C hC).domain := by
  rw [convGen_domain_eq, convResolvent_def]
  exact (convSemigroup C hC).resolvent_mem_domain lambda hlam u

/-- Hille–Yosida approximation `B_y^λ = λ² (λ I - B_y)⁻¹ - λ I` of the convection generator. -/
def convYosida (C : R2 → R2) (hC : IsAdmissibleVelocity C) (lambda : ℝ) : L1R2 →L[ℝ] L1R2 :=
  LinearPMap.yosidaApproximation (convGen C hC) lambda

theorem convYosida_def (C : R2 → R2) (hC : IsAdmissibleVelocity C) (lambda : ℝ) :
    convYosida C hC lambda = LinearPMap.yosidaApproximation (convGen C hC) lambda :=
  (rfl)

@[simp]
theorem convYosida_apply (C : R2 → R2) (hC : IsAdmissibleVelocity C) (lambda : ℝ) (u : L1R2) :
    convYosida C hC lambda u =
      lambda ^ 2 • LinearPMap.resolvent (convGen C hC) lambda u - lambda • u := by
  rw [convYosida_def, LinearPMap.yosidaApproximation_apply]

/-- Factorization `(3.23)`: `B_y^λ u = λ B_y (λ I - B_y)⁻¹ u` for `λ > 0`. -/
theorem convYosida_eq_smul_convGen_resolvent (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    {lambda : ℝ} (hlam : 0 < lambda) (u : L1R2) :
    convYosida C hC lambda u =
      lambda • convGen C hC
        ⟨convResolvent C hC lambda hlam u, convResolvent_mem_domain C hC hlam u⟩ := by
  rw [convYosida_def, LinearPMap.yosidaApproximation_apply_eq_smul_apply_resolvent
    (mem_resolventSet_convGen C hC hlam) u]
  congr 1
  exact congrArg (convGen C hC)
    (Subtype.ext (DFunLike.congr_fun (linearPMap_resolvent_convGen_eq C hC hlam) u))

/-- Explicit bounded-operator formula `(3.24)`: `B_y^λ = λ² (λ I - B_y)⁻¹ - λ I` for `λ > 0`. -/
theorem convYosida_eq (C : R2 → R2) (hC : IsAdmissibleVelocity C) {lambda : ℝ}
    (hlam : 0 < lambda) :
    convYosida C hC lambda =
      lambda ^ 2 • convResolvent C hC lambda hlam - lambda • (1 : L1R2 →L[ℝ] L1R2) := by
  rw [convYosida_def, LinearPMap.yosidaApproximation_def,
    linearPMap_resolvent_convGen_eq C hC hlam]

/-- Strong convergence `λ (λ I - B_y)⁻¹ u → u` as `λ → +∞` via `resolventFun`. -/
theorem tendsto_smul_convResolventFun_atTop (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (u : L1R2) :
    Tendsto (fun lambda : ℝ ↦ lambda • (convSemigroup C hC).resolventFun lambda u)
      atTop (𝓝 u) := by
  rw [ContractionSemigroup.resolventFun_eq]
  exact (convSemigroup C hC).toStronglyContinuousSemigroup.tendsto_smul_resolventFun_apply
    (convSemigroup C hC).hasGrowthBound u

/-- Strong convergence `λ (λ I - B_y)⁻¹ u → u` as `λ → +∞` on `λ > 0`. -/
theorem tendsto_smul_convResolvent_atTop (C : R2 → R2) (hC : IsAdmissibleVelocity C) (u : L1R2) :
    Tendsto (fun lambda : ℝ ↦ if h : 0 < lambda then lambda • convResolvent C hC lambda h u else 0)
      atTop (𝓝 u) := by
  refine (tendsto_smul_convResolventFun_atTop C hC u).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lambda hlam
  rw [dite_eq_left hlam, ContractionSemigroup.resolventFun_of_pos _ hlam,
    convResolvent_def]

/-- Strong convergence `B_y^λ u → B_y u` on `D(B_y)` as `λ → +∞`. -/
theorem tendsto_convYosida_atTop (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (u : (convGen C hC).domain) :
    Tendsto (fun lambda : ℝ ↦ convYosida C hC lambda (u : L1R2))
      atTop (𝓝 (convGen C hC u)) := by
  let S := (convSemigroup C hC).toStronglyContinuousSemigroup
  let u' : S.domain := ⟨(u : L1R2), (convGen_domain_eq C hC) ▸ u.property⟩
  have hgen : convGen C hC u =
      S.generator ⟨u', by rw [S.generator_domain]; exact u'.property⟩ :=
    linearPMap_apply_congr (convGen_def C hC) rfl u.property _
  rw [hgen]
  simpa only [convYosida_def, convGen_def] using S.tendsto_yosidaApproximation_generator u'

/-! ### Section 3: Approximating semigroup `v_λ(t)` and shifted Duhamel `(3.29)` -/

/-- Approximating strongly continuous semigroup generated by `A + B_y^λ` for `λ > 0`. -/
def fullYosidaSemigroup {ε lambda : ℝ} (_hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (_hlam : 0 < lambda) : StronglyContinuousSemigroup L1R2 :=
  (diffSemigroup ε).toStronglyContinuousSemigroup.boundedPerturb (convYosida C hC lambda)

theorem fullYosidaSemigroup_def {ε lambda : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hlam : 0 < lambda) :
    fullYosidaSemigroup hε C hC hlam =
      (diffSemigroup ε).toStronglyContinuousSemigroup.boundedPerturb (convYosida C hC lambda) :=
  (rfl)

/-- Real-time solution operator `v_λ(t)` for the Yosida-approximated problem (`t ≤ 0` as `id`). -/
def fullYosidaOp {ε lambda : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (hlam : 0 < lambda) (t : ℝ) : L1R2 →L[ℝ] L1R2 :=
  (fullYosidaSemigroup hε C hC hlam).realOperator t

theorem fullYosidaOp_def {ε lambda : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hlam : 0 < lambda) (t : ℝ) :
    fullYosidaOp hε C hC hlam t = (fullYosidaSemigroup hε C hC hlam).realOperator t :=
  (rfl)

@[simp]
theorem fullYosidaOp_zero {ε lambda : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hlam : 0 < lambda) :
    fullYosidaOp hε C hC hlam 0 = ContinuousLinearMap.id ℝ L1R2 :=
  (fullYosidaSemigroup hε C hC hlam).realOperator_zero

theorem fullYosidaOp_of_nonneg {ε lambda : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hlam : 0 < lambda) {t : ℝ} (ht : 0 ≤ t) :
    fullYosidaOp hε C hC hlam t = fullYosidaSemigroup hε C hC hlam ⟨t, ht⟩ := by
  rw [fullYosidaOp_def, StronglyContinuousSemigroup.realOperator_def]
  congr 1; exact Subtype.ext (Real.coe_toNNReal t ht)

theorem fullYosidaOp_of_nonpos {ε lambda : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hlam : 0 < lambda) {t : ℝ} (ht : t ≤ 0) :
    fullYosidaOp hε C hC hlam t = ContinuousLinearMap.id ℝ L1R2 :=
  (fullYosidaSemigroup hε C hC hlam).realOperator_of_nonpos ht

theorem continuous_fullYosidaOp_apply {ε lambda : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hlam : 0 < lambda) (v₀ : L1R2) :
    Continuous (fun t : ℝ ↦ fullYosidaOp hε C hC hlam t v₀) :=
  (fullYosidaSemigroup hε C hC hlam).continuous_realOperator_apply v₀

/-- The generator of `fullYosidaSemigroup` is `(convYosida C hC lambda) +ᵥ diffGen ε`. -/
theorem fullYosidaSemigroup_generator {ε lambda : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hlam : 0 < lambda) :
    (fullYosidaSemigroup hε C hC hlam).generator =
      (convYosida C hC lambda : L1R2 →ₗ[ℝ] L1R2) +ᵥ diffGen ε := by
  rw [fullYosidaSemigroup_def, StronglyContinuousSemigroup.boundedPerturb_generator, diffGen_def]

private lemma linearPMap_vadd_subScalar_sub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X →ₗ.[ℝ] X) (B : X →L[ℝ] X) (lambda : ℝ) :
    ((B : X →ₗ[ℝ] X) +ᵥ LinearPMap.subScalar A lambda) =
      (((B - lambda • (1 : X →L[ℝ] X) : X →L[ℝ] X) : X →ₗ[ℝ] X) +ᵥ A) := by
  rw [LinearPMap.vadd_subScalar, LinearPMap.subScalar_vadd]
  congr 1

/-- Shifted bounded-perturbation form of `fullYosidaSemigroup`: shifting `diffSemigroup ε` by
`-λ I` and perturbing by `λ² (λ I - B_y)⁻¹` yields the same semigroup. -/
theorem fullYosidaSemigroup_eq_expShift_boundedPerturb {ε lambda : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hlam : 0 < lambda) :
    fullYosidaSemigroup hε C hC hlam =
      ((diffSemigroup ε).toStronglyContinuousSemigroup.expShift lambda).boundedPerturb
        (lambda ^ 2 • convResolvent C hC lambda hlam) := by
  rw [StronglyContinuousSemigroup.eq_boundedPerturb_iff_generator_eq,
    fullYosidaSemigroup_generator, StronglyContinuousSemigroup.generator_expShift, ← diffGen_def,
    linearPMap_vadd_subScalar_sub, ← convYosida_eq C hC hlam]

/-- Uniform contraction growth bound `(0, 1)` for `fullYosidaSemigroup` for all `λ > 0`. -/
theorem fullYosidaSemigroup_hasGrowthBound {ε lambda : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hlam : 0 < lambda) :
    (fullYosidaSemigroup hε C hC hlam).HasGrowthBound 0 1 := by
  have hb0 := (diffSemigroup ε).hasGrowthBound.expShift (lambda := lambda)
  have hb1 := hb0.boundedPerturb (lambda ^ 2 • convResolvent C hC lambda hlam)
  rw [← fullYosidaSemigroup_eq_expShift_boundedPerturb hε C hC hlam] at hb1
  have hnorm : ‖lambda ^ 2 • convResolvent C hC lambda hlam‖ ≤ lambda := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg lambda), convResolvent_def]
    calc lambda ^ 2 * ‖(convSemigroup C hC).resolvent lambda hlam‖
        ≤ lambda ^ 2 * (1 / lambda) :=
          mul_le_mul_of_nonneg_left ((convSemigroup C hC).resolvent_norm_le lambda hlam)
            (sq_nonneg lambda)
      _ = lambda := by field_simp
  refine hb1.mono_omega ?_
  linarith

/-- Uniform operator-norm contraction bound `‖fullYosidaOp hε C hC hlam t‖ ≤ 1`. -/
theorem norm_fullYosidaOp_le_one {ε lambda : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hlam : 0 < lambda) (t : ℝ) :
    ‖fullYosidaOp hε C hC hlam t‖ ≤ 1 := by
  rcases le_or_gt 0 t with ht | ht
  · have hb := (fullYosidaSemigroup_hasGrowthBound hε C hC hlam).bound t ht
    simpa [fullYosidaOp_def] using hb
  · rw [fullYosidaOp_of_nonpos hε C hC hlam ht.le]
    exact ContinuousLinearMap.norm_id_le

/-- Duhamel representation of the Yosida-approximated trajectory `v_λ(t)`. -/
theorem fullYosidaOp_duhamel {ε lambda : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hlam : 0 < lambda) {t : ℝ} (ht : 0 ≤ t) (v₀ : L1R2) :
    fullYosidaOp hε C hC hlam t v₀ =
      diffOp ε t v₀ +
        ∫ s in Set.Ioc 0 t,
          diffOp ε (t - s) (convYosida C hC lambda (fullYosidaOp hε C hC hlam s v₀)) := by
  have hgen : (fullYosidaSemigroup hε C hC hlam).generator =
      (convYosida C hC lambda : L1R2 →ₗ[ℝ] L1R2) +ᵥ
        (diffSemigroup ε).toStronglyContinuousSemigroup.generator := by
    rw [fullYosidaSemigroup_def, StronglyContinuousSemigroup.boundedPerturb_generator]
  have hdu :=
    (diffSemigroup ε).toStronglyContinuousSemigroup.realOperator_eq_duhamel_of_generator_eq_vadd
      hgen v₀ ht
  rw [StronglyContinuousSemigroup.duhamel_apply] at hdu
  simpa only [fullYosidaOp_def, diffOp_def] using hdu

/-- Shifted Duhamel identity `(3.29)` (`Magal-article.tex:1032-1037`):
`v_λ(t) = e^{-λ t} T_{ε²Δ}(t) v₀ + ∫₀^t e^{-λ(t-s)} T_{ε²Δ}(t-s) λ² (λ I - B_y)⁻¹ v_λ(s) ds`. -/
theorem fullYosidaOp_shifted_duhamel {ε lambda : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hlam : 0 < lambda) {t : ℝ} (ht : 0 ≤ t) (v₀ : L1R2) :
    fullYosidaOp hε C hC hlam t v₀ =
      Real.exp (-(lambda * t)) • diffOp ε t v₀ +
        ∫ s in Set.Ioc 0 t,
          Real.exp (-(lambda * (t - s))) •
            diffOp ε (t - s) ((lambda ^ 2 • convResolvent C hC lambda hlam)
              (fullYosidaOp hε C hC hlam s v₀)) := by
  let S_shift := (diffSemigroup ε).toStronglyContinuousSemigroup.expShift lambda
  let B : L1R2 →L[ℝ] L1R2 := lambda ^ 2 • convResolvent C hC lambda hlam
  have hgen : (fullYosidaSemigroup hε C hC hlam).generator =
      (B : L1R2 →ₗ[ℝ] L1R2) +ᵥ S_shift.generator := by
    rw [fullYosidaSemigroup_eq_expShift_boundedPerturb hε C hC hlam,
      StronglyContinuousSemigroup.boundedPerturb_generator]
  have hdu := S_shift.realOperator_eq_duhamel_of_generator_eq_vadd hgen v₀ ht
  rw [S_shift.duhamel_apply,
    (diffSemigroup ε).toStronglyContinuousSemigroup.expShift_realOperator_apply_of_nonneg
      lambda t ht v₀] at hdu
  rw [fullYosidaOp_def, hdu, diffOp_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  rw [(diffSemigroup ε).toStronglyContinuousSemigroup.expShift_realOperator_apply_of_nonneg
      lambda (t - s) (sub_nonneg.mpr hs.2),
    diffOp_def, fullYosidaOp_def]

/-! ### Section 4: Compact-time uniform convergence (`LE3.11`) -/

private noncomputable def approxYosidaSemigroup {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (lam : ℝ) : StronglyContinuousSemigroup L1R2 :=
  if h : 0 < lam then fullYosidaSemigroup hε C hC h else
    (diffSemigroup ε).toStronglyContinuousSemigroup

private lemma approxYosidaSemigroup_hasGrowthBound {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (lam : ℝ) :
    (approxYosidaSemigroup hε C hC lam).HasGrowthBound 0 1 := by
  dsimp only [approxYosidaSemigroup]
  split_ifs with h
  · exact fullYosidaSemigroup_hasGrowthBound hε C hC h
  · exact (diffSemigroup ε).hasGrowthBound

private lemma tendsto_resolvent_approxYosidaSemigroup {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) {ω M mu₀ : ℝ}
    (hbS : (fullSemigroup hε C hC).HasGrowthBound ω M) (hω : 0 ≤ ω) (hmu₀ : ω < mu₀)
    (u : L1R2) :
    Tendsto (fun lam : ℝ ↦ LinearPMap.resolvent (approxYosidaSemigroup hε C hC lam).generator mu₀ u)
      atTop (𝓝 (LinearPMap.resolvent (fullSemigroup hε C hC).generator mu₀ u)) := by
  have hmu_pos : 0 < mu₀ := hω.trans_lt hmu₀
  have hresS : mu₀ ∈ LinearPMap.resolventSet (fullSemigroup hε C hC).generator :=
    (fullSemigroup hε C hC).mem_resolventSet_generator hbS hmu₀
  let x : L1R2 := LinearPMap.resolvent (fullSemigroup hε C hC).generator mu₀ u
  have hx_gen : x ∈ (fullSemigroup hε C hC).generator.domain :=
    LinearPMap.resolvent_mem_domain hresS u
  have hx_diff : x ∈ (diffGen ε).domain := by
    rwa [fullSemigroup_generator hε C hC, diffConvGen_domain_eq hε C hC] at hx_gen
  have hx_conv : x ∈ (convGen C hC).domain := domain_diffGen_le_convGen hε C hC hx_diff
  have hx_eq : mu₀ • x - (diffGen ε ⟨x, hx_diff⟩ + convGen C hC ⟨x, hx_conv⟩) = u := by
    have hsmul := LinearPMap.smul_sub_apply_resolvent hresS u
    have hcongr : (fullSemigroup hε C hC).generator ⟨x, hx_gen⟩ =
        diffGen ε ⟨x, hx_diff⟩ + convGen C hC ⟨x, hx_conv⟩ := by
      have h1 : (fullSemigroup hε C hC).generator ⟨x, hx_gen⟩ =
          diffConvGen hε C hC ⟨x, (diffConvGen_domain_eq hε C hC).symm ▸ hx_diff⟩ :=
        linearPMap_apply_congr (fullSemigroup_generator hε C hC) rfl hx_gen _
      exact h1.trans (diffConvGen_apply hε C hC hx_diff)
    rwa [hcongr] at hsmul
  have hnorm_lim : Tendsto
      (fun lam : ℝ ↦ (1 / mu₀) * ‖convYosida C hC lam x - convGen C hC ⟨x, hx_conv⟩‖)
      atTop (𝓝 0) := by
    have h0 : Tendsto
        (fun lam : ℝ ↦ ‖convYosida C hC lam x - convGen C hC ⟨x, hx_conv⟩‖)
        atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_convYosida_atTop C hC ⟨x, hx_conv⟩)
    simpa only [mul_zero] using h0.const_mul (1 / mu₀)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hnorm_lim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  let T := approxYosidaSemigroup hε C hC lam
  have hbT : T.HasGrowthBound 0 1 := approxYosidaSemigroup_hasGrowthBound hε C hC lam
  have hT_eq : T = fullYosidaSemigroup hε C hC hlam := by
    dsimp only [T, approxYosidaSemigroup]
    exact dite_eq_left hlam
  have hT_gen : T.generator = (convYosida C hC lam : L1R2 →ₗ[ℝ] L1R2) +ᵥ diffGen ε := by
    rw [hT_eq, fullYosidaSemigroup_generator hε C hC hlam]
  have hx_T : x ∈ T.generator.domain := by
    rw [hT_gen, LinearPMap.vadd_domain]
    exact hx_diff
  have hresT : mu₀ ∈ LinearPMap.resolventSet T.generator :=
    T.mem_resolventSet_generator hbT hmu_pos
  have hT_apply : T.generator ⟨x, hx_T⟩ = convYosida C hC lam x + diffGen ε ⟨x, hx_diff⟩ := by
    have hx_vadd : x ∈ ((convYosida C hC lam : L1R2 →ₗ[ℝ] L1R2) +ᵥ diffGen ε).domain := by
      rw [LinearPMap.vadd_domain]; exact hx_diff
    rw [linearPMap_apply_congr hT_gen rfl hx_T hx_vadd, LinearPMap.vadd_apply]
    rfl
  have hdiff_arg : mu₀ • x - T.generator ⟨x, hx_T⟩ =
      u + (convGen C hC ⟨x, hx_conv⟩ - convYosida C hC lam x) := by
    rw [hT_apply, ← hx_eq]
    abel
  have hx_res : x = LinearPMap.resolvent T.generator mu₀ u +
      LinearPMap.resolvent T.generator mu₀ (convGen C hC ⟨x, hx_conv⟩ - convYosida C hC lam x) := by
    have hinv := LinearPMap.resolvent_smul_sub_apply hresT ⟨x, hx_T⟩
    rw [hdiff_arg, map_add] at hinv
    exact hinv.symm
  have hsub_res : LinearPMap.resolvent T.generator mu₀ u - x =
      LinearPMap.resolvent T.generator mu₀ (convYosida C hC lam x - convGen C hC ⟨x, hx_conv⟩) := by
    have hsub : -(convGen C hC ⟨x, hx_conv⟩ - convYosida C hC lam x) =
        convYosida C hC lam x - convGen C hC ⟨x, hx_conv⟩ := by abel
    calc LinearPMap.resolvent T.generator mu₀ u - x
        = -LinearPMap.resolvent T.generator mu₀
            (convGen C hC ⟨x, hx_conv⟩ - convYosida C hC lam x) := by
            conv_lhs => rw [hx_res]
            abel
      _ = LinearPMap.resolvent T.generator mu₀
            (convYosida C hC lam x - convGen C hC ⟨x, hx_conv⟩) := by rw [← map_neg, hsub]
  have hnorm_res : ‖LinearPMap.resolvent T.generator mu₀‖ ≤ 1 / mu₀ := by
    simpa only [sub_zero] using T.norm_generator_resolvent_le hbT hmu_pos
  rw [hsub_res]
  exact ((LinearPMap.resolvent T.generator mu₀).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hnorm_res (norm_nonneg _))

/-- Generalized `LE3.11`: `v_λ(t) → T_{A + B_y}(t) v₀` uniformly on `[0, τ]` as `λ → +∞` for
every `v₀ ∈ L¹(ℝ²)` and every `τ : ℝ`. -/
theorem le3_11_tendstoUniformlyOn {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (v₀ : L1R2) (τ : ℝ) :
    TendstoUniformlyOn
      (fun lam t ↦ if h : 0 < lam then fullYosidaOp hε C hC h t v₀ else diffOp ε t v₀)
      (fun t ↦ fullOp hε C hC t v₀) atTop (Set.Icc 0 τ) := by
  obtain ⟨ω₀, M₀, hb₀⟩ := (fullSemigroup hε C hC).existsGrowthBound
  let ω : ℝ := max ω₀ 0
  let M : ℝ := max M₀ 1
  have hω : 0 ≤ ω := le_max_right ω₀ 0
  have hbS : (fullSemigroup hε C hC).HasGrowthBound ω M :=
    hb₀.mono (le_max_left ω₀ 0) (le_max_left M₀ 1)
  have hbT : ∀ lam : ℝ, (approxYosidaSemigroup hε C hC lam).HasGrowthBound ω M := fun lam ↦
    (approxYosidaSemigroup_hasGrowthBound hε C hC lam).mono hω (le_max_right M₀ 1)
  have htk := (fullSemigroup hε C hC).tendstoUniformlyOn_realOperator_of_tendsto_resolvent
    hbS hbT (lt_add_one ω)
    (tendsto_resolvent_approxYosidaSemigroup hε C hC hbS hω (lt_add_one ω)) v₀ τ
  have hlim_eq : (fun t ↦ (fullSemigroup hε C hC).realOperator t v₀) =
      fun t ↦ fullOp hε C hC t v₀ := funext fun t ↦ by rw [fullOp_def]
  rw [hlim_eq] at htk
  refine htk.congr ?_
  filter_upwards with lam t _
  dsimp only [approxYosidaSemigroup]
  split_ifs with h
  · rw [fullYosidaOp_def]
  · rw [diffOp_def]

/-- Lemma 3.11 (`LE3.11`, `Magal-article.tex:983-1028`): for `v₀ ∈ D(A)` and `τ > 0`,
`v_λ(t) → T_{A + B_y}(t) v₀` uniformly on `[0, τ]` as `λ → +∞`. -/
theorem le3_11 {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    {v₀ : L1R2} (_hv₀ : v₀ ∈ (diffGen ε).domain) {τ : ℝ} (_hτ : 0 < τ) :
    TendstoUniformlyOn
      (fun lam t ↦ if h : 0 < lam then fullYosidaOp hε C hC h t v₀ else diffOp ε t v₀)
      (fun t ↦ fullOp hε C hC t v₀) atTop (Set.Icc 0 τ) :=
  le3_11_tendstoUniformlyOn hε C hC v₀ τ

/-! ### Section 5: Positivity (`TH3.12`) -/

private lemma mapsTo_l1PosCone_of_boundedPerturb
    {S T : StronglyContinuousSemigroup L1R2} {B : L1R2 →L[ℝ] L1R2}
    (hgen : T.generator = (B : L1R2 →ₗ[ℝ] L1R2) +ᵥ S.generator)
    (hS_pos : ∀ t : ℝ≥0, MapsTo (S t) (l1PosCone : Set L1R2) (l1PosCone : Set L1R2))
    (hB_pos : MapsTo B (l1PosCone : Set L1R2) (l1PosCone : Set L1R2))
    {t : ℝ} (ht : 0 ≤ t) :
    MapsTo (T.realOperator t) (l1PosCone : Set L1R2) (l1PosCone : Set L1R2) := by
  obtain ⟨ωS, MS, hbS⟩ := S.existsGrowthBound
  obtain ⟨ωT, MT, hbT⟩ := T.existsGrowthBound
  let mu₀ : ℝ := max (max ωS ωT) 0 + MS * ‖B‖ + 1
  have h_ev : ∀ᶠ mu : ℝ in atTop,
      MapsTo (mu • LinearPMap.resolvent T.generator mu)
        (l1PosCone : Set L1R2) (l1PosCone : Set L1R2) := by
    filter_upwards [eventually_gt_atTop mu₀] with mu hmu
    have hmuS : ωS < mu := by
      have h0 : 0 ≤ MS * ‖B‖ := mul_nonneg (zero_le_one.trans hbS.one_le) (norm_nonneg B)
      have hω : ωS ≤ max (max ωS ωT) 0 := (le_max_left ωS ωT).trans (le_max_left _ 0)
      dsimp only [mu₀] at hmu; linarith
    have hmu0 : 0 < mu := by
      have h0 : 0 ≤ MS * ‖B‖ := mul_nonneg (zero_le_one.trans hbS.one_le) (norm_nonneg B)
      have h0' : 0 ≤ max (max ωS ωT) 0 := le_max_right _ 0
      dsimp only [mu₀] at hmu; linarith
    have hresS : mu ∈ LinearPMap.resolventSet S.generator :=
      S.mem_resolventSet_generator hbS hmuS
    let R : L1R2 →L[ℝ] L1R2 := LinearPMap.resolvent S.generator mu
    have hR_pos : MapsTo R (l1PosCone : Set L1R2) (l1PosCone : Set L1R2) :=
      S.mapsTo_resolvent_convexCone_of_mapsTo hbS isClosed_l1PosCone hS_pos hmuS
    have hR_norm : ‖R‖ ≤ MS / (mu - ωS) := S.norm_generator_resolvent_le hbS hmuS
    have hden_pos : 0 < mu - ωS := sub_pos.mpr hmuS
    have hBR_lt : ‖B * R‖ < 1 := by
      have hnum : MS * ‖B‖ < mu - ωS := by
        have hω : ωS ≤ max (max ωS ωT) 0 := (le_max_left ωS ωT).trans (le_max_left _ 0)
        dsimp only [mu₀] at hmu; linarith
      calc ‖B * R‖ ≤ ‖B‖ * ‖R‖ := norm_mul_le B R
        _ ≤ ‖B‖ * (MS / (mu - ωS)) := mul_le_mul_of_nonneg_left hR_norm (norm_nonneg B)
        _ = (MS * ‖B‖) / (mu - ωS) := by ring
        _ < 1 := (div_lt_one hden_pos).mpr hnum
    have hunit : IsUnit (1 - B * R) := isUnit_one_sub_of_norm_lt_one hBR_lt
    have hresT_eq : LinearPMap.resolvent T.generator mu = R * Ring.inverse (1 - B * R) := by
      rw [hgen]
      exact LinearPMap.resolvent_eq_of_isResolventAt
        (ContinuousLinearMap.isResolventAt_vadd_of_isUnit_one_sub_mul_resolvent B hresS hunit)
    intro u hu
    have hBR_pos : MapsTo (B * R) (l1PosCone : Set L1R2) (l1PosCone : Set L1R2) := fun z hz ↦
      hB_pos (hR_pos hz)
    have hpow_pos : ∀ k : ℕ, ((B * R) ^ k) u ∈ (l1PosCone : Set L1R2) := fun k ↦ by
      induction k with
      | zero => simpa using hu
      | succ k ih =>
        rw [pow_succ']
        exact hBR_pos ih
    have hsum_pos : ∀ n : ℕ, (∑ k ∈ Finset.range n, ((B * R) ^ k) u) ∈ (l1PosCone : Set L1R2) := by
      intro n
      induction n with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        exact (mem_l1PosCone_iff 0).mpr le_rfl
      | succ n ih =>
        rw [Finset.sum_range_succ]
        exact l1PosCone.add_mem ih (hpow_pos n)
    have hhas : HasSum (fun k : ℕ ↦ ((B * R) ^ k) u) (Ring.inverse (1 - B * R) u) := by
      simpa only [ContinuousLinearMap.apply_apply] using
        (ContinuousLinearMap.apply ℝ L1R2 u).hasSum (hasSum_geom_series_inverse (B * R) hBR_lt)
    have hinv_mem : Ring.inverse (1 - B * R) u ∈ (l1PosCone : Set L1R2) :=
      isClosed_l1PosCone.mem_of_tendsto hhas.tendsto_sum_nat (Eventually.of_forall hsum_pos)
    have hres_mem : LinearPMap.resolvent T.generator mu u ∈ (l1PosCone : Set L1R2) := by
      rw [hresT_eq]
      exact hR_pos hinv_mem
    exact l1PosCone.smul_mem hmu0 hres_mem
  have hT_nn := T.mapsTo_of_eventually_mapsTo_smul_resolvent isClosed_l1PosCone
    l1PosCone.convex h_ev
  intro u hu
  have hrew : T.realOperator t u = T ⟨t, ht⟩ u := by
    rw [T.realOperator_def]; congr 2; exact Subtype.ext (Real.coe_toNNReal t ht)
  rw [hrew]
  exact hT_nn ⟨t, ht⟩ hu

/-- Positivity of the Yosida-approximated semigroup: `v_λ(t)` preserves `L¹₊(ℝ²)` for `t ≥ 0`. -/
theorem fullYosidaOp_mapsTo_posCone {ε lambda : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hlam : 0 < lambda) {t : ℝ} (ht : 0 ≤ t) :
    MapsTo (fullYosidaOp hε C hC hlam t) (l1PosCone : Set L1R2) (l1PosCone : Set L1R2) := by
  let S_shift := (diffSemigroup ε).toStronglyContinuousSemigroup.expShift lambda
  let B : L1R2 →L[ℝ] L1R2 := lambda ^ 2 • convResolvent C hC lambda hlam
  have hgen : (fullYosidaSemigroup hε C hC hlam).generator =
      (B : L1R2 →ₗ[ℝ] L1R2) +ᵥ S_shift.generator := by
    rw [fullYosidaSemigroup_eq_expShift_boundedPerturb hε C hC hlam,
      StronglyContinuousSemigroup.boundedPerturb_generator]
  have hS_pos : ∀ s : ℝ≥0, MapsTo (S_shift s) (l1PosCone : Set L1R2) (l1PosCone : Set L1R2) := by
    intro s u hu
    rw [(diffSemigroup ε).toStronglyContinuousSemigroup.expShift_apply_apply]
    have hdiff : diffSemigroup ε s u ∈ (l1PosCone : Set L1R2) := by
      have heq : diffSemigroup ε s u = diffOp ε (s : ℝ) u := by
        rw [diffOp_def, StronglyContinuousSemigroup.realOperator_coe]; rfl
      rw [heq]
      exact diffOp_mapsTo_posCone ε s.coe_nonneg hu
    exact l1PosCone.smul_mem (Real.exp_pos _) hdiff
  have hB_pos : MapsTo B (l1PosCone : Set L1R2) (l1PosCone : Set L1R2) := fun u hu ↦ by
    exact l1PosCone.smul_mem (sq_pos_of_pos hlam) (convResolvent_mapsTo_posCone C hC hlam hu)
  rw [fullYosidaOp_def]
  exact mapsTo_l1PosCone_of_boundedPerturb hgen hS_pos hB_pos ht

/-- Density helper (`Magal-article.tex:1043-1050`): `λ (λ I - A)⁻¹ v₀ ∈ D(A) ∩ L¹₊(ℝ²)`. -/
theorem smul_diffResolvent_mem_domain_posCone (ε lambda : ℝ) (hlam : 0 < lambda)
    {v₀ : L1R2} (hv₀ : v₀ ∈ l1PosCone) :
    lambda • diffResolvent ε lambda hlam v₀ ∈ (diffGen ε).domain ∧
      lambda • diffResolvent ε lambda hlam v₀ ∈ l1PosCone :=
  ⟨(diffGen ε).domain.smul_mem lambda (diffResolvent_mem_domain ε lambda hlam v₀),
    l1PosCone.smul_mem hlam (diffResolvent_mapsTo_posCone ε lambda hlam hv₀)⟩

/-- Approximation `λ (λ I - A)⁻¹ v₀ → v₀` as `λ → +∞` (`Magal-article.tex:1048`). -/
theorem tendsto_smul_diffResolvent_atTop (ε : ℝ) (v₀ : L1R2) :
    Tendsto (fun lambda : ℝ ↦ if h : 0 < lambda then lambda • diffResolvent ε lambda h v₀ else 0)
      atTop (𝓝 v₀) :=
  tendsto_smul_diffResolvent ε v₀

/-- Positivity of the full diffusion–convection semigroup (`TH3.12`): for `v₀ ∈ L¹₊(ℝ²)` and
`t ≥ 0`, `T_{A + B_y}(t) v₀ ∈ L¹₊(ℝ²)`. -/
theorem fullOp_mapsTo_posCone {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) {t : ℝ} (ht : 0 ≤ t) :
    MapsTo (fullOp hε C hC t) (l1PosCone : Set L1R2) (l1PosCone : Set L1R2) := by
  intro v₀ hv₀
  have hlim := (le3_11_tendstoUniformlyOn hε C hC v₀ t).tendsto_at ⟨ht, le_rfl⟩
  have hev : ∀ᶠ lam : ℝ in atTop,
      (if h : 0 < lam then fullYosidaOp hε C hC h t v₀ else diffOp ε t v₀) ∈
        (l1PosCone : Set L1R2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [dite_eq_left hlam]
    exact fullYosidaOp_mapsTo_posCone hε C hC hlam ht hv₀
  exact isClosed_l1PosCone.mem_of_tendsto hlim hev

/-- Theorem 3.12 (`TH3.12`, `Magal-article.tex:1052-1057`): positivity of `T_{A + B_y}(t)`. -/
theorem th3_12 {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    {v₀ : L1R2} (hv₀ : v₀ ∈ l1PosCone) {t : ℝ} (ht : 0 ≤ t) :
    fullOp hε C hC t v₀ ∈ l1PosCone :=
  fullOp_mapsTo_posCone hε C hC ht hv₀

/-! ### Section 6: Corollary `3.32` (Protter–Weinberger) -/

/-- Bounded continuous scalar symbol `x ↦ (χ(x) + ∇ · C(x)) id` for `(3.32)`. -/
def reactConvMulFun (C : R2 → R2) (hC : IsAdmissibleVelocity C) (χ : R2 → ℝ)
    (hχ_uc : UniformContinuous χ) (hχ_bdd : ∃ M : ℝ, ∀ x : R2, |χ x| ≤ M) :
    R2 →ᵇ (ℝ →L[ℝ] ℝ) :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ (χ x + divR2 C x) • ContinuousLinearMap.id ℝ ℝ)
    ((hχ_uc.continuous.add hC.divR2_continuous).smul continuous_const)
    (max hχ_bdd.choose 0 + hC.divR2_bounded.choose) fun x ↦ by
      have h1 : |χ x| ≤ max hχ_bdd.choose 0 :=
        (hχ_bdd.choose_spec x).trans (le_max_left _ _)
      have h2 : |divR2 C x| ≤ hC.divR2_bounded.choose := hC.divR2_bounded.choose_spec.2 x
      calc ‖(χ x + divR2 C x) • ContinuousLinearMap.id ℝ ℝ‖
          ≤ ‖χ x + divR2 C x‖ * ‖ContinuousLinearMap.id ℝ ℝ‖ :=
            ContinuousLinearMap.opNorm_smul_le _ _
        _ ≤ |χ x + divR2 C x| * 1 := by
            rw [Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)
        _ ≤ max hχ_bdd.choose 0 + hC.divR2_bounded.choose := by
            rw [mul_one]
            exact (abs_add_le _ _).trans (add_le_add h1 h2)

theorem reactConvMulFun_coe (C : R2 → R2) (hC : IsAdmissibleVelocity C) (χ : R2 → ℝ)
    (hχ_uc : UniformContinuous χ) (hχ_bdd : ∃ M : ℝ, ∀ x : R2, |χ x| ≤ M) :
    (reactConvMulFun C hC χ hχ_uc hχ_bdd : R2 → (ℝ →L[ℝ] ℝ)) =
      fun x ↦ (χ x + divR2 C x) • ContinuousLinearMap.id ℝ ℝ :=
  BoundedContinuousFunction.coe_ofNormedAddCommGroup _ _ _ _

@[simp]
theorem reactConvMulFun_apply (C : R2 → R2) (hC : IsAdmissibleVelocity C) (χ : R2 → ℝ)
    (hχ_uc : UniformContinuous χ) (hχ_bdd : ∃ M : ℝ, ∀ x : R2, |χ x| ≤ M)
    (x : R2) (r : ℝ) :
    reactConvMulFun C hC χ hχ_uc hχ_bdd x r = (χ x + divR2 C x) * r := by
  rw [reactConvMulFun_coe]
  simp [smul_eq_mul]

/-- Bounded multiplication operator `L v(x) = (χ(x) + ∇ · C(x)) v(x)` on `L¹(ℝ²)`. -/
def reactConvMulOp (C : R2 → R2) (hC : IsAdmissibleVelocity C) (χ : R2 → ℝ)
    (hχ_uc : UniformContinuous χ) (hχ_bdd : ∃ M : ℝ, ∀ x : R2, |χ x| ≤ M) :
    L1R2 →L[ℝ] L1R2 :=
  let _ : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  (reactConvMulFun C hC χ hχ_uc hχ_bdd).mulLp (volume : Measure R2) 1 ENNReal.one_ne_top

theorem reactConvMulOp_def (C : R2 → R2) (hC : IsAdmissibleVelocity C) (χ : R2 → ℝ)
    (hχ_uc : UniformContinuous χ) (hχ_bdd : ∃ M : ℝ, ∀ x : R2, |χ x| ≤ M) :
    reactConvMulOp C hC χ hχ_uc hχ_bdd =
      let _ : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
      (reactConvMulFun C hC χ hχ_uc hχ_bdd).mulLp (volume : Measure R2) 1 ENNReal.one_ne_top :=
  (rfl)

theorem coeFn_reactConvMulOp (C : R2 → R2) (hC : IsAdmissibleVelocity C) (χ : R2 → ℝ)
    (hχ_uc : UniformContinuous χ) (hχ_bdd : ∃ M : ℝ, ∀ x : R2, |χ x| ≤ M) (u : L1R2) :
    (reactConvMulOp C hC χ hχ_uc hχ_bdd u : R2 → ℝ) =ᵐ[volume]
      fun x ↦ (χ x + divR2 C x) * u x := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  rw [reactConvMulOp_def]
  filter_upwards [(reactConvMulFun C hC χ hχ_uc hχ_bdd).coeFn_mulLp ENNReal.one_ne_top u]
    with x hx
  rw [hx, reactConvMulFun_apply]

/-- Combined generator `A + B_y + L` for the non-conservative problem `(3.32)`. -/
def reactConvGen {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C) (χ : R2 → ℝ)
    (hχ_uc : UniformContinuous χ) (hχ_bdd : ∃ M : ℝ, ∀ x : R2, |χ x| ≤ M) :
    L1R2 →ₗ.[ℝ] L1R2 :=
  (reactConvMulOp C hC χ hχ_uc hχ_bdd : L1R2 →ₗ[ℝ] L1R2) +ᵥ diffConvGen hε C hC

theorem reactConvGen_def {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (χ : R2 → ℝ) (hχ_uc : UniformContinuous χ) (hχ_bdd : ∃ M : ℝ, ∀ x : R2, |χ x| ≤ M) :
    reactConvGen hε C hC χ hχ_uc hχ_bdd =
      (reactConvMulOp C hC χ hχ_uc hχ_bdd : L1R2 →ₗ[ℝ] L1R2) +ᵥ diffConvGen hε C hC :=
  (rfl)

theorem reactConvGen_domain_eq {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (χ : R2 → ℝ) (hχ_uc : UniformContinuous χ) (hχ_bdd : ∃ M : ℝ, ∀ x : R2, |χ x| ≤ M) :
    (reactConvGen hε C hC χ hχ_uc hχ_bdd).domain = (diffGen ε).domain := by
  rw [reactConvGen_def, LinearPMap.vadd_domain, diffConvGen_domain_eq]

/-- Strongly continuous semigroup generated by `A + B_y + L` for `(3.32)`. -/
def reactConvSemigroup {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (χ : R2 → ℝ) (hχ_uc : UniformContinuous χ) (hχ_bdd : ∃ M : ℝ, ∀ x : R2, |χ x| ≤ M) :
    StronglyContinuousSemigroup L1R2 :=
  (fullSemigroup hε C hC).boundedPerturb (reactConvMulOp C hC χ hχ_uc hχ_bdd)

theorem reactConvSemigroup_def {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (χ : R2 → ℝ) (hχ_uc : UniformContinuous χ) (hχ_bdd : ∃ M : ℝ, ∀ x : R2, |χ x| ≤ M) :
    reactConvSemigroup hε C hC χ hχ_uc hχ_bdd =
      (fullSemigroup hε C hC).boundedPerturb (reactConvMulOp C hC χ hχ_uc hχ_bdd) :=
  (rfl)

/-- Real-time solution operator of `(3.32)` (`t ≤ 0` extended as `id`). -/
def reactConvOp {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C) (χ : R2 → ℝ)
    (hχ_uc : UniformContinuous χ) (hχ_bdd : ∃ M : ℝ, ∀ x : R2, |χ x| ≤ M) (t : ℝ) :
    L1R2 →L[ℝ] L1R2 :=
  (reactConvSemigroup hε C hC χ hχ_uc hχ_bdd).realOperator t

theorem reactConvOp_def {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (χ : R2 → ℝ) (hχ_uc : UniformContinuous χ) (hχ_bdd : ∃ M : ℝ, ∀ x : R2, |χ x| ≤ M)
    (t : ℝ) :
    reactConvOp hε C hC χ hχ_uc hχ_bdd t =
      (reactConvSemigroup hε C hC χ hχ_uc hχ_bdd).realOperator t :=
  (rfl)

theorem reactConvSemigroup_generator {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (χ : R2 → ℝ) (hχ_uc : UniformContinuous χ)
    (hχ_bdd : ∃ M : ℝ, ∀ x : R2, |χ x| ≤ M) :
    (reactConvSemigroup hε C hC χ hχ_uc hχ_bdd).generator =
      reactConvGen hε C hC χ hχ_uc hχ_bdd := by
  rw [reactConvSemigroup_def, StronglyContinuousSemigroup.boundedPerturb_generator,
    fullSemigroup_generator, reactConvGen_def]

private lemma reactConvSemigroup_generator_eq_expShift_vadd {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (χ : R2 → ℝ) (hχ_uc : UniformContinuous χ)
    (hχ_bdd : ∃ M : ℝ, ∀ x : R2, |χ x| ≤ M) (lambda : ℝ) :
    (reactConvSemigroup hε C hC χ hχ_uc hχ_bdd).generator =
      ((reactConvMulOp C hC χ hχ_uc hχ_bdd + lambda • (1 : L1R2 →L[ℝ] L1R2) : L1R2 →L[ℝ] L1R2) :
        L1R2 →ₗ[ℝ] L1R2) +ᵥ ((fullSemigroup hε C hC).expShift lambda).generator := by
  rw [StronglyContinuousSemigroup.generator_expShift, linearPMap_vadd_subScalar_sub,
    add_sub_cancel_right, reactConvSemigroup_generator, reactConvGen_def,
    fullSemigroup_generator]

/-- Shifted Duhamel identity (`Magal-article.tex:1088`) for `(3.32)`. -/
theorem reactConvOp_shifted_duhamel {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (χ : R2 → ℝ) (hχ_uc : UniformContinuous χ)
    (hχ_bdd : ∃ M : ℝ, ∀ x : R2, |χ x| ≤ M) (lambda : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (v₀ : L1R2) :
    reactConvOp hε C hC χ hχ_uc hχ_bdd t v₀ =
      ((fullSemigroup hε C hC).expShift lambda).realOperator t v₀ +
        ∫ s in Set.Ioc 0 t,
          ((fullSemigroup hε C hC).expShift lambda).realOperator (t - s)
            ((reactConvMulOp C hC χ hχ_uc hχ_bdd + lambda • (1 : L1R2 →L[ℝ] L1R2))
              (reactConvOp hε C hC χ hχ_uc hχ_bdd s v₀)) := by
  let S_shift := (fullSemigroup hε C hC).expShift lambda
  have hgen := reactConvSemigroup_generator_eq_expShift_vadd hε C hC χ hχ_uc hχ_bdd lambda
  have hdu := S_shift.realOperator_eq_duhamel_of_generator_eq_vadd hgen v₀ ht
  rw [S_shift.duhamel_apply] at hdu
  simpa only [reactConvOp_def] using hdu

/-- `t ↦ reactConvOp ... t v₀` is a mild solution of `(3.32)`. -/
theorem reactConvOp_isMildSolution {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (χ : R2 → ℝ) (hχ_uc : UniformContinuous χ)
    (hχ_bdd : ∃ M : ℝ, ∀ x : R2, |χ x| ≤ M) (v₀ : L1R2) :
    IsMildSolution (reactConvGen hε C hC χ hχ_uc hχ_bdd) v₀
      (fun t ↦ reactConvOp hε C hC χ hχ_uc hχ_bdd t v₀) := by
  rw [← reactConvSemigroup_generator hε C hC χ hχ_uc hχ_bdd]
  exact (reactConvSemigroup hε C hC χ hχ_uc hχ_bdd).isMildSolution_realOperator v₀

/-- Uniqueness of mild solutions of `(3.32)` on `[0, ∞)`. -/
theorem eqOn_reactConvOp_of_isMildSolution {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (χ : R2 → ℝ) (hχ_uc : UniformContinuous χ)
    (hχ_bdd : ∃ M : ℝ, ∀ x : R2, |χ x| ≤ M) {v₀ : L1R2} {v : ℝ → L1R2}
    (hv : IsMildSolution (reactConvGen hε C hC χ hχ_uc hχ_bdd) v₀ v) :
    Set.EqOn v (fun t ↦ reactConvOp hε C hC χ hχ_uc hχ_bdd t v₀) (Set.Ici 0) := by
  rw [← reactConvSemigroup_generator hε C hC χ hχ_uc hχ_bdd] at hv
  exact fun _ ht ↦ hv.eq_realOperator ht

/-- Positivity of the non-conservative semigroup `reactConvOp` on `L¹₊(ℝ²)`. -/
theorem reactConvOp_mapsTo_posCone {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (χ : R2 → ℝ) (hχ_uc : UniformContinuous χ)
    (hχ_bdd : ∃ M : ℝ, ∀ x : R2, |χ x| ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    MapsTo (reactConvOp hε C hC χ hχ_uc hχ_bdd t)
      (l1PosCone : Set L1R2) (l1PosCone : Set L1R2) := by
  let M_χ : ℝ := max hχ_bdd.choose 0
  let M_div : ℝ := hC.divR2_bounded.choose
  let lambda : ℝ := M_χ + M_div + 1
  let S_shift := (fullSemigroup hε C hC).expShift lambda
  let L_pos : L1R2 →L[ℝ] L1R2 :=
    reactConvMulOp C hC χ hχ_uc hχ_bdd + lambda • (1 : L1R2 →L[ℝ] L1R2)
  have hgen := reactConvSemigroup_generator_eq_expShift_vadd hε C hC χ hχ_uc hχ_bdd lambda
  have hS_pos : ∀ s : ℝ≥0, MapsTo (S_shift s) (l1PosCone : Set L1R2) (l1PosCone : Set L1R2) := by
    intro s u hu
    rw [(fullSemigroup hε C hC).expShift_apply_apply]
    have hfull : fullSemigroup hε C hC s u ∈ (l1PosCone : Set L1R2) := by
      have heq : fullSemigroup hε C hC s u = fullOp hε C hC (s : ℝ) u := by
        rw [fullOp_def, StronglyContinuousSemigroup.realOperator_coe]
      rw [heq]
      exact th3_12 hε C hC hu s.coe_nonneg
    exact l1PosCone.smul_mem (Real.exp_pos _) hfull
  have hL_pos : MapsTo L_pos (l1PosCone : Set L1R2) (l1PosCone : Set L1R2) := by
    intro u hu
    rw [mem_l1PosCone_coe_iff, ← Lp.coeFn_nonneg]
    have hu_ae := (Lp.coeFn_nonneg u).mpr ((mem_l1PosCone_iff u).mp hu)
    filter_upwards [Lp.coeFn_add (reactConvMulOp C hC χ hχ_uc hχ_bdd u)
        ((lambda • (1 : L1R2 →L[ℝ] L1R2)) u),
      coeFn_reactConvMulOp C hC χ hχ_uc hχ_bdd u,
      Lp.coeFn_smul lambda ((1 : L1R2 →L[ℝ] L1R2) u), hu_ae] with x h1 h2 h3 hux
    have hcoeff : 0 ≤ χ x + divR2 C x + lambda := by
      have h1' : -M_χ ≤ χ x := neg_le_of_abs_le ((hχ_bdd.choose_spec x).trans (le_max_left _ _))
      have h2' : -M_div ≤ divR2 C x := neg_le_of_abs_le (hC.divR2_bounded.choose_spec.2 x)
      dsimp only [lambda]; linarith
    change 0 ≤ (L_pos u : R2 → ℝ) x
    have hL_eq : (L_pos u : R2 → ℝ) x = (χ x + divR2 C x + lambda) * (u : R2 → ℝ) x := by
      dsimp only [L_pos]
      rw [add_apply, h1, Pi.add_apply, h2, smul_apply, h3,
        Pi.smul_apply, one_apply_eq_self, smul_eq_mul]
      ring
    rw [hL_eq]
    exact mul_nonneg hcoeff hux
  rw [reactConvOp_def]
  exact mapsTo_l1PosCone_of_boundedPerturb hgen hS_pos hL_pos ht

/-- Corollary `3.32` (Protter–Weinberger, `Magal-article.tex:1059-1094`): for admissible `C` and
bounded uniformly continuous `χ : ℝ² → ℝ`, `(3.32)` with initial data `v₀ ∈ L¹₊(ℝ²)` has a unique
mild solution on `[0, ∞)` and it stays in `L¹₊(ℝ²)`. -/
theorem cor3_32 {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (χ : R2 → ℝ) (hχ_uc : UniformContinuous χ) (hχ_bdd : ∃ M : ℝ, ∀ x : R2, |χ x| ≤ M)
    {v₀ : L1R2} (hv₀ : v₀ ∈ l1PosCone) :
    IsMildSolution (reactConvGen hε C hC χ hχ_uc hχ_bdd) v₀
        (fun t ↦ reactConvOp hε C hC χ hχ_uc hχ_bdd t v₀) ∧
      (∀ v : ℝ → L1R2, IsMildSolution (reactConvGen hε C hC χ hχ_uc hχ_bdd) v₀ v →
        Set.EqOn v (fun t ↦ reactConvOp hε C hC χ hχ_uc hχ_bdd t v₀) (Set.Ici 0)) ∧
      (∀ {t : ℝ}, 0 ≤ t → reactConvOp hε C hC χ hχ_uc hχ_bdd t v₀ ∈ l1PosCone) :=
  ⟨reactConvOp_isMildSolution hε C hC χ hχ_uc hχ_bdd v₀,
    fun _ hv ↦ eqOn_reactConvOp_of_isMildSolution hε C hC χ hχ_uc hχ_bdd hv,
    fun ht ↦ reactConvOp_mapsTo_posCone hε C hC χ hχ_uc hχ_bdd ht hv₀⟩

/-! ### Section 7: Total mass conservation (`TH3.14`) and `L¹` contraction bound -/

/-- Total mass of the convective resolvent: `∫ (λ I - B_y)⁻¹ u dx = λ⁻¹ ∫ u dx`. -/
theorem l1Mass_convResolvent (C : R2 → R2) (hC : IsAdmissibleVelocity C) {lambda : ℝ}
    (hlam : 0 < lambda) (u : L1R2) :
    l1Mass (convResolvent C hC lambda hlam u) = lambda⁻¹ * l1Mass u := by
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-(lambda * t)) • convOp C hC t u) (Ioi 0) := by
    simpa only [convOp_def] using
      (convSemigroup C hC).toStronglyContinuousSemigroup.integrableOn_resolvent_integrand
        (convSemigroup C hC).hasGrowthBound lambda (by simpa using hlam) u
  rw [convResolvent_def, ContractionSemigroup.resolvent_apply]
  have heq_int :
      ∫ t in Ioi (0 : ℝ), Real.exp (-(lambda * t)) • (convSemigroup C hC).realOperator t u =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(lambda * t)) • convOp C hC t u := by
    simp_rw [← convOp_def]
  rw [heq_int, ← l1Mass.integral_comp_comm hint.integrable]
  have hfun :
      (fun t : ℝ ↦ l1Mass (Real.exp (-(lambda * t)) • convOp C hC t u)) =ᶠ[
          ae (volume.restrict (Ioi 0))]
        fun t ↦ (t ^ 0 * Real.exp (-(lambda * t))) * l1Mass u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [ContinuousLinearMap.map_smul, l1Mass_convOp C hC ht.le u, smul_eq_mul, pow_zero, one_mul]
  rw [integral_congr_ae hfun, integral_mul_const, TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 hlam]
  simp

/-- Mass conservation for the Yosida approximation `v_λ(t)` (`Magal-article.tex:1100-1112`). -/
theorem l1Mass_fullYosidaOp {ε lambda : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hlam : 0 < lambda) {t : ℝ} (ht : 0 ≤ t) (v₀ : L1R2) :
    l1Mass (fullYosidaOp hε C hC hlam t v₀) = l1Mass v₀ := by
  let u : ℝ → L1R2 := fun r ↦ fullYosidaOp hε C hC hlam r v₀
  let m : ℝ → ℝ := fun r ↦ l1Mass (u r)
  let g : ℝ → ℝ := fun r ↦ Real.exp (lambda * r) * m r
  have hm_cont : Continuous m :=
    l1Mass.continuous.comp (continuous_fullYosidaOp_apply hε C hC hlam v₀)
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id')).mul hm_cont
  let G : ℝ → ℝ := fun r ↦ l1Mass v₀ + lambda * ∫ s in (0 : ℝ)..r, g s
  have hg_eq_G : ∀ r : ℝ, 0 ≤ r → g r = G r := fun r hr ↦ by
    let B : L1R2 →L[ℝ] L1R2 := lambda ^ 2 • convResolvent C hC lambda hlam
    let F : ℝ → L1R2 := fun s ↦
      Real.exp (-(lambda * (r - s))) • diffOp ε (r - s) (B (u s))
    have hF_cont : ContinuousOn F (Icc 0 r) := by
      have hexp : ContinuousOn (fun s ↦ Real.exp (-(lambda * (r - s)))) (Icc 0 r) :=
        (Real.continuous_exp.comp ((continuous_const.mul (continuous_sub_left r)).neg)).continuousOn
      have hdiff : ContinuousOn (fun s ↦ diffOp ε (r - s) (B (u s))) (Icc 0 r) := by
        simp_rw [diffOp_def]
        exact (diffSemigroup ε).toStronglyContinuousSemigroup.continuousOn_realOperator_apply
          (continuous_sub_left r).continuousOn
          (B.continuous.comp (continuous_fullYosidaOp_apply hε C hC hlam v₀)).continuousOn
      exact hexp.smul hdiff
    have hF_int : IntegrableOn F (Ioc 0 r) :=
      (hF_cont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hm_du := congrArg l1Mass (fullYosidaOp_shifted_duhamel hε C hC hlam hr v₀)
    rw [map_add, map_smul, l1Mass_diffOp ε hr v₀, ← l1Mass.integral_comp_comm hF_int.integrable]
      at hm_du
    have hF_mass : Set.EqOn (fun s ↦ l1Mass (F s))
        (fun s ↦ lambda * Real.exp (-(lambda * (r - s))) * m s) (Ioc 0 r) := fun s hs ↦ by
      dsimp only [F, B, m, u]
      rw [map_smul, l1Mass_diffOp ε (sub_nonneg.mpr hs.2), smul_apply,
        map_smul, l1Mass_convResolvent C hC hlam, smul_eq_mul, smul_eq_mul]
      have hlam2 : lambda ^ 2 * lambda⁻¹ = lambda := by field_simp
      calc Real.exp (-(lambda * (r - s))) *
            (lambda ^ 2 * (lambda⁻¹ * l1Mass (fullYosidaOp hε C hC hlam s v₀)))
          = (lambda ^ 2 * lambda⁻¹) * Real.exp (-(lambda * (r - s))) *
              l1Mass (fullYosidaOp hε C hC hlam s v₀) := by ring
        _ = lambda * Real.exp (-(lambda * (r - s))) *
              l1Mass (fullYosidaOp hε C hC hlam s v₀) := by rw [hlam2]
    rw [setIntegral_congr_fun measurableSet_Ioc hF_mass] at hm_du
    have hexp_mul :
        (fun s ↦ Real.exp (lambda * r) * (lambda * Real.exp (-(lambda * (r - s))) * m s)) =
          fun s ↦ lambda * g s := funext fun s ↦ by
      dsimp only [g]
      calc Real.exp (lambda * r) * (lambda * Real.exp (-(lambda * (r - s))) * m s)
          = lambda * ((Real.exp (lambda * r) * Real.exp (-(lambda * (r - s)))) * m s) := by ring
        _ = lambda * (Real.exp (lambda * s) * m s) := by
            rw [← Real.exp_add, show lambda * r + -(lambda * (r - s)) = lambda * s by ring]
    have hm_eq : m r = Real.exp (-(lambda * r)) * l1Mass v₀ +
        ∫ s in Ioc 0 r, lambda * Real.exp (-(lambda * (r - s))) * m s := by
      simpa only [m, u, smul_eq_mul] using hm_du
    calc g r = Real.exp (lambda * r) * m r := rfl
      _ = Real.exp (lambda * r) * (Real.exp (-(lambda * r)) * l1Mass v₀) +
            Real.exp (lambda * r) *
              ∫ s in Ioc 0 r, lambda * Real.exp (-(lambda * (r - s))) * m s := by
          rw [hm_eq, mul_add]
      _ = l1Mass v₀ + ∫ s in Ioc 0 r, lambda * g s := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
            ← integral_const_mul]
          congr 1
          exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ congrFun hexp_mul s
      _ = G r := by
          dsimp only [G]
          rw [intervalIntegral.integral_of_le hr, integral_const_mul]
  have hG_deriv : ∀ r : ℝ, HasDerivAt G (lambda * g r) r := fun r ↦ by
    have hI := intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 r)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
    exact (hI.const_mul lambda).const_add (l1Mass v₀)
  have hm_deriv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivWithinAt m 0 (Set.Ici 0) r := fun r hr ↦ by
    have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-(lambda * s)))
        (-lambda * Real.exp (-(lambda * r))) r := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -(lambda * s)) (-lambda) r :=
        (((hasDerivAt_id r).const_mul (-lambda)).congr_deriv (mul_one _)).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ (neg_mul lambda s).symm)
      have h2 := (Real.hasDerivAt_exp (-(lambda * r))).comp r h1
      exact h2.congr_deriv (by ring)
    have hprod := (hexp_d.mul (hG_deriv r)).hasDerivWithinAt (s := Set.Ici 0)
    have hzero : (-lambda * Real.exp (-(lambda * r))) * G r +
        Real.exp (-(lambda * r)) * (lambda * g r) = 0 := by
      rw [← hg_eq_G r hr]
      ring
    rw [hzero] at hprod
    refine hprod.congr (fun s hs ↦ ?_) ?_
    · rw [Pi.mul_apply, ← hg_eq_G s hs]
      dsimp only [g]
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    · rw [Pi.mul_apply, ← hg_eq_G r hr]
      dsimp only [g]
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hconst := IsPreconnected.eq_of_hasDerivWithinAt_zero isPreconnected_Ici hm_deriv
    (Set.mem_Ici.mpr le_rfl) ht
  simpa only [m, u, fullYosidaOp_zero, ContinuousLinearMap.id_apply] using hconst.symm

/-- Conservation of total mass (`TH3.14`) for arbitrary `v₀ ∈ L¹(ℝ²)` and `t ≥ 0`:
`∫ T_{A + B_y}(t) v₀ dx = ∫ v₀ dx`. -/
theorem l1Mass_fullOp {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    {t : ℝ} (ht : 0 ≤ t) (v₀ : L1R2) :
    l1Mass (fullOp hε C hC t v₀) = l1Mass v₀ := by
  have hlim : Tendsto
      (fun lam : ℝ ↦ l1Mass (if h : 0 < lam then fullYosidaOp hε C hC h t v₀ else diffOp ε t v₀))
      atTop (𝓝 (l1Mass (fullOp hε C hC t v₀))) :=
    (l1Mass.continuous.tendsto _).comp
      ((le3_11_tendstoUniformlyOn hε C hC v₀ t).tendsto_at ⟨ht, le_rfl⟩)
  have hconst : Tendsto
      (fun lam : ℝ ↦ l1Mass (if h : 0 < lam then fullYosidaOp hε C hC h t v₀ else diffOp ε t v₀))
      atTop (𝓝 (l1Mass v₀)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [dite_eq_left hlam, l1Mass_fullYosidaOp hε C hC hlam ht v₀]
  exact tendsto_nhds_unique hlim hconst

theorem l1Mass_fullOp_of_pos {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    {v₀ : L1R2} (_hv₀ : v₀ ∈ l1PosCone) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : R2, fullOp hε C hC t v₀ x = ∫ x : R2, v₀ x := by
  simpa only [l1Mass_apply] using l1Mass_fullOp hε C hC ht v₀

/-- Theorem 3.14 (`TH3.14`, `Magal-article.tex:1114-1120`): conservation of total mass on
`L¹₊(ℝ²)`. -/
theorem th3_14 {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    {v₀ : L1R2} (hv₀ : v₀ ∈ l1PosCone) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : R2, fullOp hε C hC t v₀ x = ∫ x : R2, v₀ x :=
  l1Mass_fullOp_of_pos hε C hC hv₀ ht

private lemma posPart_mem_l1PosCone (v₀ : L1R2) : MeasureTheory.Lp.posPart v₀ ∈ l1PosCone := by
  rw [mem_l1PosCone_iff, ← Lp.coeFn_nonneg]
  exact (Lp.coeFn_posPart v₀).mono fun x hx ↦ by rw [Pi.zero_apply, hx]; exact le_max_right _ _

private lemma negPart_mem_l1PosCone (v₀ : L1R2) : MeasureTheory.Lp.negPart v₀ ∈ l1PosCone := by
  rw [mem_l1PosCone_iff, ← Lp.coeFn_nonneg]
  exact (Lp.coeFn_negPart_eq_max v₀).mono fun x hx ↦ by
    rw [Pi.zero_apply, hx]; exact le_max_right _ _

private lemma norm_posPart_add_negPart (v₀ : L1R2) :
    ‖MeasureTheory.Lp.posPart v₀‖ + ‖MeasureTheory.Lp.negPart v₀‖ = ‖v₀‖ := by
  let vp := MeasureTheory.Lp.posPart v₀
  let vn := MeasureTheory.Lp.negPart v₀
  have hvp_int : Integrable (vp : R2 → ℝ) := memLp_one_iff_integrable.mp (Lp.memLp vp)
  have hvn_int : Integrable (vn : R2 → ℝ) := memLp_one_iff_integrable.mp (Lp.memLp vn)
  rw [← l1Mass_eq_norm_of_mem (posPart_mem_l1PosCone v₀),
    ← l1Mass_eq_norm_of_mem (negPart_mem_l1PosCone v₀), l1Mass_apply, l1Mass_apply,
    ← integral_add hvp_int hvn_int, norm_l1_eq_integral v₀]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_posPart v₀, Lp.coeFn_negPart_eq_max v₀] with x h1 h2
  rw [h1, h2, Real.norm_eq_abs]
  rcases le_total (v₀ x) 0 with hx | hx
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), abs_of_nonpos hx, zero_add]
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), abs_of_nonneg hx, add_zero]

private lemma eq_posPart_sub_negPart (v₀ : L1R2) :
    v₀ = MeasureTheory.Lp.posPart v₀ - MeasureTheory.Lp.negPart v₀ := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (MeasureTheory.Lp.posPart v₀) (MeasureTheory.Lp.negPart v₀),
    Lp.coeFn_posPart v₀, Lp.coeFn_negPart_eq_max v₀] with x hsub hpos hneg
  rw [hsub, Pi.sub_apply, hpos, hneg]
  rcases le_total (v₀ x) 0 with hx | hx
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]; linarith
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]; linarith

/-- Norm conservation on the positive cone: `‖T_{A + B_y}(t) v₀‖ = ‖v₀‖` for `v₀ ∈ L¹₊(ℝ²)`
and `t ≥ 0`. -/
theorem norm_fullOp_eq_of_mem_posCone {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) {t : ℝ} (ht : 0 ≤ t) {v₀ : L1R2} (hv₀ : v₀ ∈ l1PosCone) :
    ‖fullOp hε C hC t v₀‖ = ‖v₀‖ := by
  rw [← l1Mass_eq_norm_of_mem (th3_12 hε C hC hv₀ ht), l1Mass_fullOp hε C hC ht v₀,
    l1Mass_eq_norm_of_mem hv₀]

/-- Contraction bound `‖T_{A + B_y}(t)‖ ≤ 1` for all `t : ℝ`. -/
theorem norm_fullOp_le_one {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (t : ℝ) : ‖fullOp hε C hC t‖ ≤ 1 := by
  rcases le_or_gt 0 t with ht | ht
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v₀ ↦ ?_
    rw [one_mul]
    calc ‖fullOp hε C hC t v₀‖
        = ‖fullOp hε C hC t (MeasureTheory.Lp.posPart v₀) -
            fullOp hε C hC t (MeasureTheory.Lp.negPart v₀)‖ := by
          conv_lhs => rw [eq_posPart_sub_negPart v₀, map_sub]
      _ ≤ ‖fullOp hε C hC t (MeasureTheory.Lp.posPart v₀)‖ +
            ‖fullOp hε C hC t (MeasureTheory.Lp.negPart v₀)‖ := norm_sub_le _ _
      _ = ‖MeasureTheory.Lp.posPart v₀‖ + ‖MeasureTheory.Lp.negPart v₀‖ := by
          rw [norm_fullOp_eq_of_mem_posCone hε C hC ht (posPart_mem_l1PosCone v₀),
            norm_fullOp_eq_of_mem_posCone hε C hC ht (negPart_mem_l1PosCone v₀)]
      _ = ‖v₀‖ := norm_posPart_add_negPart v₀
  · rw [fullOp_def, (fullSemigroup hε C hC).realOperator_of_nonpos ht.le]
    exact ContinuousLinearMap.norm_id_le

/-- Contraction growth bound `(0, 1)` for `fullSemigroup`. -/
theorem fullSemigroup_hasGrowthBound {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) :
    (fullSemigroup hε C hC).HasGrowthBound 0 1 :=
  StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl fun t _ ↦ by
    simpa only [zero_mul, Real.exp_zero, mul_one, ← fullOp_def] using norm_fullOp_le_one hε C hC t

end Papers.arxiv_2309_17030

end
