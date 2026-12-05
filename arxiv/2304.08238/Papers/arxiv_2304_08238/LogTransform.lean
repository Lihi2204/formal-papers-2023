module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie He, Youde Wang, Guodong Wei, "Gradient
   estimate for solutions of the equation $$\Delta _pv +av^{q}=0$$ on a complete Riemannian
   manifold", arXiv:2304.08238, https://arxiv.org/abs/2304.08238, DOI:
   https://doi.org/10.1007/s00209-024-03446-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplaceRegularity
public import PaperLib.Geometry.Riemannian.PLaplaceDiv

import PaperLib.Geometry.Riemannian.LinearizedBochner
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Regularity

/-!
# Logarithmic Transformation and Master `p`-Bochner Inequality for the Lane–Emden `p`-Laplacian

Formalization (under standard Lean axioms) of the Lane–Emden `p`-Laplace weak formulation,
interior `C³` regularity for positive solutions via smooth bump localization of $s \mapsto a s^q$,
the logarithmic transformation $u = -(p - 1)\ln v$ and its transformed pointwise `p`-Laplace
equation, and the master pre-case normalized `p`-Bochner inequality on Riemannian manifolds for
He, Wang, and Wei, *Gradient estimate for solutions of the equation $\Delta_p v + a v^q = 0$ on a
complete Riemannian manifold* (`main.tex`, `arXiv:2304.08238`).

## Main declarations

- **Lane–Emden nonlinearity and weak solutions**:
  `Papers.arxiv_2304_08238.laneEmdenNonlin`, `laneEmdenNonlin_def`, `laneEmdenNonlin_zero_a`,
  `laneEmdenNonlin_eq_zero_iff_of_pos`, `Papers.arxiv_2304_08238.IsLaneEmdenPLaplaceSolOn`,
  `isLaneEmdenPLaplaceSolOn_def`, `isLaneEmdenPLaplaceSolOn_iff`,
  `isLaneEmdenPLaplaceSolOn_const_zero_a`, `a_eq_zero_of_isLaneEmdenPLaplaceSolOn_const_pos`,
  `IsLaneEmdenPLaplaceSolOn.mono`, `exists_isLaneEmdenPLaplaceSolOn_real`.
- **Interior `C³` regularity and pointwise `p`-Laplace equation for positive weak solutions**:
  `Papers.arxiv_2304_08238.contMDiffAt_three_and_pLaplaceBeltrami_eq_of_isLaneEmdenPLaplaceSolOn`.
- **Logarithmic transformation and transformed pointwise PDE**:
  `Papers.arxiv_2304_08238.logTransform`, `logTransform_def`, `exp_neg_logTransform_div`,
  `Papers.arxiv_2304_08238.logParamB`, `logParamB_def`, `logParamB_zero_a`,
  `Papers.arxiv_2304_08238.logParamC`, `logParamC_def`, `logParamC_add_two_div`,
  `contMDiffOn_one_logTransform`, `mgradient_logTransform`, `norm_mgradient_logTransform`,
  `pLaplaceBeltrami_logTransform`.
- **Master pre-case `p`-Bochner inequality and algebraic un-normalization**:
  `Papers.arxiv_2304_08238.logTransform_bochner_master`,
  `Papers.arxiv_2304_08238.linearizedPLaplaceDiv_ge_of_normalized_ge`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.08238`):
- Equation `\eqref{equ0}` (lines 171–174) and Definition 2.1 (`\label{def1}`, lines 306–313):
  `laneEmdenNonlin`, `IsLaneEmdenPLaplaceSolOn`, `isLaneEmdenPLaplaceSolOn_const_zero_a`,
  `a_eq_zero_of_isLaneEmdenPLaplaceSolOn_const_pos`,
  `contMDiffAt_three_and_pLaplaceBeltrami_eq_of_isLaneEmdenPLaplaceSolOn`.
- Logarithmic transformation and transformed equation (`\eqref{equ21}`, lines 325–332):
  `logTransform`, `exp_neg_logTransform_div`, `logParamB`, `logParamC`, `logParamC_add_two_div`,
  `contMDiffOn_one_logTransform`, `mgradient_logTransform`, `norm_mgradient_logTransform`,
  `pLaplaceBeltrami_logTransform`.
- Linearized `p`-Laplacian `p`-Bochner calculation and pre-case inequality in Lemma 3.1
  (`\label{lem31}`, `\eqref{linea}`, `\eqref{defofA}`, `\eqref{bochner1}`,
  `\eqref{equ:3.1}`–`\eqref{equa:3.7}`, lines 333–601):
  `logTransform_bochner_master`, `linearizedPLaplaceDiv_ge_of_normalized_ge`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2304_08238

open Bundle CovariantDerivative Filter MeasureTheory RiemannianGeometry Set TauCeti.Manifold
  Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold

/-! ### 1. Lane–Emden Nonlinearity and Weak Solutions -/

section LaneEmdenNonlin

/-- The Lane–Emden power nonlinearity $h(s) = a s^q$. -/
def laneEmdenNonlin (a q s : ℝ) : ℝ :=
  a * s ^ q

/-- Definitional unfolding of `laneEmdenNonlin`. -/
theorem laneEmdenNonlin_def (a q s : ℝ) :
    laneEmdenNonlin a q s = a * s ^ q := rfl

@[simp, grind =]
theorem laneEmdenNonlin_zero_a (q s : ℝ) :
    laneEmdenNonlin 0 q s = 0 := by
  simp [laneEmdenNonlin]

/-- For a strictly positive argument `0 < s`, `laneEmdenNonlin a q s` vanishes if and only if
`a = 0`. -/
theorem laneEmdenNonlin_eq_zero_iff_of_pos {a q s : ℝ} (hs : 0 < s) :
    laneEmdenNonlin a q s = 0 ↔ a = 0 := by
  rw [laneEmdenNonlin_def, mul_eq_zero]
  exact or_iff_left (Real.rpow_pos_of_pos hs q).ne'

end LaneEmdenNonlin

section LaneEmdenWeakSol

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- A `C¹` weak solution of the Lane–Emden `p`-Laplace equation $\Delta_p v + a v^q = 0$ on
`Ω ⊆ M`. -/
def IsLaneEmdenPLaplaceSolOn (p a q : ℝ) (Ω : Set M) (v : M → ℝ) : Prop :=
  IsWeakPLaplaceSolOn I p (laneEmdenNonlin a q) Ω v

/-- Definitional unfolding of `IsLaneEmdenPLaplaceSolOn`. -/
theorem isLaneEmdenPLaplaceSolOn_def (p a q : ℝ) (Ω : Set M) (v : M → ℝ) :
    IsLaneEmdenPLaplaceSolOn I p a q Ω v =
      IsWeakPLaplaceSolOn I p (laneEmdenNonlin a q) Ω v := rfl

/-- Characterization of `IsLaneEmdenPLaplaceSolOn` in terms of `IsWeakPLaplaceSolOn`. -/
@[grind =]
theorem isLaneEmdenPLaplaceSolOn_iff (p a q : ℝ) (Ω : Set M) (v : M → ℝ) :
    IsLaneEmdenPLaplaceSolOn I p a q Ω v ↔
      IsWeakPLaplaceSolOn I p (laneEmdenNonlin a q) Ω v := Iff.rfl

/-- Every constant function `Function.const M c` solves the homogeneous `p`-Laplace equation
(`a = 0`) on any subset `Ω ⊆ M`. -/
theorem isLaneEmdenPLaplaceSolOn_const_zero_a {p q c : ℝ} {Ω : Set M} :
    IsLaneEmdenPLaplaceSolOn I p 0 q Ω (Function.const M c) :=
  isWeakPLaplaceSolOn_const_of_eq_zero I (laneEmdenNonlin_zero_a q c)

/-- On a nonempty open subset `Ω` of a Hausdorff boundaryless Riemannian manifold, if a strictly
positive constant `0 < c` solves $\Delta_p v + a v^q = 0$ weakly on `Ω`, then `a = 0`. -/
theorem a_eq_zero_of_isLaneEmdenPLaplaceSolOn_const_pos [T2Space M] [I.Boundaryless]
    {p a q c : ℝ} {Ω : Set M} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hc : 0 < c)
    (hv : IsLaneEmdenPLaplaceSolOn I p a q Ω (Function.const M c)) :
    a = 0 :=
  (laneEmdenNonlin_eq_zero_iff_of_pos hc).mp
    (eq_zero_of_isWeakPLaplaceSolOn_const I hΩ hne hv)

end LaneEmdenWeakSol

/-- Restriction of a Lane–Emden `p`-Laplace weak solution to a subset `Ω' ⊆ Ω`. -/
theorem IsLaneEmdenPLaplaceSolOn.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {p a q : ℝ} {Ω Ω' : Set M} {v : M → ℝ}
    (hv : IsLaneEmdenPLaplaceSolOn I p a q Ω v) (hsub : Ω' ⊆ Ω) :
    IsLaneEmdenPLaplaceSolOn I p a q Ω' v :=
  IsWeakPLaplaceSolOn.mono hv hsub

/-- Non-vacuity and non-tautology witness on `ℝ`: for `a ≠ 0` and `0 < q`, the zero function solves
`IsLaneEmdenPLaplaceSolOn 𝓘(ℝ, ℝ) 2 a q Set.univ` whereas `Function.const ℝ 1` does not (and solves
it when `a = 0`). -/
theorem exists_isLaneEmdenPLaplaceSolOn_real {a q : ℝ} (ha : a ≠ 0) (hq : 0 < q) :
    ∃ (g : RiemannianBundle (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x))
      (hg : IsContinuousRiemannianBundle ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x)),
      @IsLaneEmdenPLaplaceSolOn ℝ _ _ _ ℝ _ 𝓘(ℝ, ℝ) ℝ _ _ _ _ _ _ g hg
        2 0 q (Set.univ : Set ℝ) (Function.const ℝ 1) ∧
      @IsLaneEmdenPLaplaceSolOn ℝ _ _ _ ℝ _ 𝓘(ℝ, ℝ) ℝ _ _ _ _ _ _ g hg
        2 a q (Set.univ : Set ℝ) (Function.const ℝ 0) ∧
      ¬ @IsLaneEmdenPLaplaceSolOn ℝ _ _ _ ℝ _ 𝓘(ℝ, ℝ) ℝ _ _ _ _ _ _ g hg
        2 a q (Set.univ : Set ℝ) (Function.const ℝ 1) := by
  let _ : RiemannianBundle (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
    ⟨(riemannianMetricVectorSpace ℝ).toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
    ⟨⟨_, (riemannianMetricVectorSpace ℝ).contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  refine ⟨inferInstance, inferInstance, isLaneEmdenPLaplaceSolOn_const_zero_a 𝓘(ℝ, ℝ),
    isWeakPLaplaceSolOn_const_of_eq_zero 𝓘(ℝ, ℝ) ?_, fun hsol ↦ ha ?_⟩
  · rw [laneEmdenNonlin_def, Real.zero_rpow hq.ne', mul_zero]
  · exact a_eq_zero_of_isLaneEmdenPLaplaceSolOn_const_pos 𝓘(ℝ, ℝ)
      isOpen_univ Set.univ_nonempty zero_lt_one hsol

/-! ### 2. Interior `C³` Regularity and Pointwise `p`-Laplace Equation -/

section LaneEmdenRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance instManifoldOne_LaneEmdenReg : IsManifold I 1 M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
local instance instContRiem_LaneEmdenReg :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- Interior `C³` regularity and pointwise `p`-Laplace–Beltrami equation for weak solutions of
$\Delta_p v + a v^q = 0$ at any noncritical interior point `x₀ ∈ Ω` where `0 < v x₀`. -/
theorem contMDiffAt_three_and_pLaplaceBeltrami_eq_of_isLaneEmdenPLaplaceSolOn
    {p : ℝ} (hp : 1 < p) {a q : ℝ} {Ω : Set M} (hΩ : IsOpen Ω) {v : M → ℝ}
    (hv : IsLaneEmdenPLaplaceSolOn I p a q Ω v)
    {x₀ : M} (hx₀ : x₀ ∈ Ω) (hvpos : 0 < v x₀) (hgrad : mgradient I v x₀ ≠ 0) :
    ContMDiffAt I 𝓘(ℝ) 3 v x₀ ∧ pLaplaceBeltrami I p v x₀ = -(a * v x₀ ^ q) := by
  set c₀ := v x₀
  let b : ContDiffBump c₀ := ⟨c₀ / 4, c₀ / 2, by positivity, by linarith⟩
  let h_tilde : ℝ → ℝ := fun s ↦ b s * (a * s ^ q)
  have hh_tilde : ContDiff ℝ 2 h_tilde := by
    refine contDiff_iff_contDiffAt.mpr fun s ↦ ?_
    rcases lt_or_ge 0 s with hs | hs
    · exact (b.contDiff (n := 2)).contDiffAt.mul
        (contDiffAt_const.mul (contDiffAt_id.rpow_const_of_ne hs.ne'))
    · have hev : h_tilde =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds (by linarith : s < c₀ / 2)] with t ht
        have ht_lt : t < c₀ / 2 := ht
        have hnot : t ∉ tsupport b := by
          rw [b.tsupport_eq]
          change t ∉ Metric.closedBall c₀ (c₀ / 2)
          rw [Metric.mem_closedBall, Real.dist_eq, abs_of_neg (by linarith)]
          linarith
        simp only [h_tilde, image_eq_zero_of_notMem_tsupport hnot, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  let U : Set M := Ω ∩ v ⁻¹' Metric.ball c₀ (c₀ / 4)
  have hv_c1 : ContMDiffOn I 𝓘(ℝ) 1 v Ω := ((isWeakPLaplaceSolOn_iff _ _ _ _ _).mp hv).1
  have hU_open : IsOpen U := hv_c1.continuousOn.isOpen_inter_preimage hΩ Metric.isOpen_ball
  have hx₀U : x₀ ∈ U := ⟨hx₀, Metric.mem_ball_self (by positivity)⟩
  have h_eq : ∀ x ∈ U, h_tilde (v x) = laneEmdenNonlin a q (v x) := fun x hx ↦ by
    have hb1 : b (v x) = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx.2)
    simp only [h_tilde, hb1, one_mul, laneEmdenNonlin_def]
  have hvU₀ : IsWeakPLaplaceSolOn I p (laneEmdenNonlin a q) U v := hv.mono Set.inter_subset_left
  have hvU : IsWeakPLaplaceSolOn I p h_tilde U v := by
    rw [isWeakPLaplaceSolOn_iff] at hvU₀ ⊢
    refine ⟨hvU₀.1, fun ψ hψ hψc hψs ↦ (hvU₀.2 ψ hψ hψc hψs).trans ?_⟩
    exact setIntegral_congr_fun hU_open.measurableSet fun x hx ↦ by rw [h_eq x hx]
  obtain ⟨hv_cd3, hpde⟩ :=
    contMDiffAt_three_and_pLaplaceBeltrami_eq_of_isWeakPLaplaceSolOn I hp hh_tilde hU_open hvU
      hx₀U hgrad
  rw [h_eq x₀ hx₀U, laneEmdenNonlin_def] at hpde
  exact ⟨hv_cd3, hpde⟩

end LaneEmdenRegularity

/-! ### Private Riemannian Chain-Rule and Calculus Helpers -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private lemma laplaceBeltrami_comp [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {φ : ℝ → ℝ} {v : M → ℝ} {x : M}
    (hφ : ContDiffAt ℝ 2 φ (v x)) (hv : ContMDiffAt I 𝓘(ℝ) 2 v x) :
    let _ : IsManifold I 1 M := IsManifold.of_le one_le_two
    laplaceBeltrami I (φ ∘ v) x =
      deriv φ (v x) * laplaceBeltrami I v x +
        deriv (deriv φ) (v x) * ‖mgradient I v x‖ ^ 2 := by
  let _ : IsManifold I 1 M := IsManifold.of_le one_le_two
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [laplaceBeltrami_eq_sum_hessian I (φ ∘ v) x b, laplaceBeltrami_eq_sum_hessian I v x b]
  simp_rw [hessian_comp hφ hv, Finset.sum_add_distrib, ← Finset.mul_sum,
    show ∀ i, deriv (deriv φ) (v x) * mvfderiv I v x (b i) * mvfderiv I v x (b i) =
      deriv (deriv φ) (v x) * (inner ℝ (mgradient I v x) (b i) ^ 2) from fun i ↦ by
        rw [← inner_mgradient]; ring,
    ← Finset.mul_sum, b.sum_sq_inner_left]

private lemma pLaplaceBeltrami_comp_of_deriv_ne_zero [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (p : ℝ) {φ : ℝ → ℝ} {v : M → ℝ} {x : M}
    (hφ : ContDiffAt ℝ 2 φ (v x)) (hv : ContMDiffAt I 𝓘(ℝ) 2 v x)
    (hφ' : deriv φ (v x) ≠ 0)
    (hgv : @mgradient E _ _ _ H _ I M _ _ (IsManifold.of_le one_le_two) _ v x ≠ 0) :
    let _ : IsManifold I 1 M := IsManifold.of_le one_le_two
    pLaplaceBeltrami I p (φ ∘ v) x =
      |deriv φ (v x)| ^ (p - 2) * deriv φ (v x) * pLaplaceBeltrami I p v x +
        (p - 1) * |deriv φ (v x)| ^ (p - 2) * deriv (deriv φ) (v x) * ‖mgradient I v x‖ ^ p := by
  let _ : IsManifold I 1 M := IsManifold.of_le one_le_two
  set c := deriv φ (v x)
  set c₂ := deriv (deriv φ) (v x)
  set g := mgradient I v x
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hgv
  have hgrad : mgradient I (φ ∘ v) x = c • g :=
    mgradient_comp_deriv (hφ.differentiableAt (by norm_num)) (hv.mdifferentiableAt (by norm_num))
  have hnorm : ‖mgradient I (φ ∘ v) x‖ = |c| * ‖g‖ := by
    rw [hgrad, norm_smul, Real.norm_eq_abs]
  have hlap : laplaceBeltrami I (φ ∘ v) x = c * laplaceBeltrami I v x + c₂ * ‖g‖ ^ 2 :=
    laplaceBeltrami_comp hφ hv
  have hhess : hessian I (φ ∘ v) x (mgradient I (φ ∘ v) x) (mgradient I (φ ∘ v) x) /
        ‖mgradient I (φ ∘ v) x‖ ^ 2 =
      c * (hessian I v x g g / ‖g‖ ^ 2) + c₂ * ‖g‖ ^ 2 := by
    rw [hgrad, norm_smul, Real.norm_eq_abs, hessian_smul_left, hessian_smul_right,
      hessian_comp hφ hv g g]
    have hmv : mvfderiv I v x g = ‖g‖ ^ 2 := by
      rw [← inner_mgradient, real_inner_self_eq_norm_sq]
    rw [hmv, mul_pow, sq_abs]
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hφ'
    have hg2 : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 hgn.ne'
    field_simp [hc2, hg2]
    dsimp only [c, c₂]; ring
  have hrpow_mul : (|c| * ‖g‖) ^ (p - 2) = |c| ^ (p - 2) * ‖g‖ ^ (p - 2) :=
    Real.mul_rpow (abs_nonneg c) hgn.le
  have hrpow_p : ‖g‖ ^ (p - 2) * ‖g‖ ^ 2 = ‖g‖ ^ p := by
    rw [← Real.rpow_natCast ‖g‖ 2, ← Real.rpow_add hgn]; congr 1; ring
  rw [pLaplaceBeltrami_def, pLaplaceBeltrami_def, hhess, hnorm, hlap, hrpow_mul]
  change |c| ^ (p - 2) * ‖g‖ ^ (p - 2) *
        (c * laplaceBeltrami I v x + c₂ * ‖g‖ ^ 2 +
          (p - 2) * (c * (hessian I v x g g / ‖g‖ ^ 2) + c₂ * ‖g‖ ^ 2)) =
      |c| ^ (p - 2) * c *
        (‖g‖ ^ (p - 2) * (laplaceBeltrami I v x + (p - 2) * (hessian I v x g g / ‖g‖ ^ 2))) +
        (p - 1) * |c| ^ (p - 2) * c₂ * ‖g‖ ^ p
  linear_combination (p - 1) * |c| ^ (p - 2) * c₂ * hrpow_p

private lemma mgradient_congr_of_eventuallyEq [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {f g : M → ℝ} {x : M} (h : f =ᶠ[𝓝 x] g) :
    mgradient I f x = mgradient I g x := by
  apply ext_inner_right ℝ; intro v
  rw [inner_mgradient, inner_mgradient, h.mvfderiv_eq]

private lemma mgradient_add_at [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {f g : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    mgradient I (fun y ↦ f y + g y) x = mgradient I f x + mgradient I g x := by
  apply ext_inner_right ℝ; intro v
  rw [inner_mgradient, inner_add_left, inner_mgradient, inner_mgradient]
  change mvfderiv I (f + g) x v = mvfderiv I f x v + mvfderiv I g x v
  rw [mvfderiv_add hf hg, add_apply]

private lemma contMDiffAt_two_norm_sq_mgradient [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {w : M → ℝ} {x : M} (hw : ContMDiffAt I 𝓘(ℝ) 3 w x) :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
    ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ‖mgradient I w y‖ ^ 2) x := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  let _ : IsManifold I (2 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hgw : ContMDiffAt I I.tangent 2 (T% (mgradient I w)) x :=
    contMDiffAt_mgradient (n := 2) (hw.of_le (by norm_num))
  have h1 := ContMDiffAt.inner_bundle (IB := I) (F := E)
    (E := fun y : M ↦ TangentSpace I y) (b := id) hgw hgw
  simpa only [real_inner_self_eq_norm_sq] using h1

private lemma abs_normalizedHessianGrad_mul_le [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {w : M → ℝ} {x : M} (hw : ContMDiffAt I 𝓘(ℝ) 2 w x)
    (hgrad : @mgradient E _ _ _ H _ I M _ _ (IsManifold.of_le one_le_two) _ w x ≠ 0) :
    let _ : IsManifold I 1 M := IsManifold.of_le one_le_two
    ‖mgradient I w x‖ ^ 2 * |normalizedHessianGrad I w x| ≤
      (1 / 2) * ‖mgradient I (fun y ↦ ‖mgradient I w y‖ ^ 2) x‖ *
        (‖mgradient I w x‖ ^ 2) ^ ((1 : ℝ) / 2) := by
  let _ : IsManifold I 1 M := IsManifold.of_le one_le_two
  set f : M → ℝ := fun y ↦ ‖mgradient I w y‖ ^ 2
  have hf_pos : 0 < f x := sq_pos_of_pos (norm_pos_iff.mpr hgrad)
  have hrad := four_mul_normalizedHessianGrad_sq_le hw hgrad
  have hsq : (2 * f x * |normalizedHessianGrad I w x|) ^ 2 ≤
      (‖mgradient I f x‖ * f x ^ ((1 : ℝ) / 2)) ^ 2 := by
    have hr1 : (f x ^ ((1 : ℝ) / 2)) ^ 2 = f x := by
      rw [← Real.rpow_natCast (f x ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hf_pos.le]
      norm_num
    rw [mul_pow ‖mgradient I f x‖, hr1]
    have hrad' : 4 * normalizedHessianGrad I w x ^ 2 * f x ≤ ‖mgradient I f x‖ ^ 2 :=
      (le_div_iff₀ hf_pos).mp hrad
    have hmul : 4 * normalizedHessianGrad I w x ^ 2 * f x * f x ≤ ‖mgradient I f x‖ ^ 2 * f x :=
      mul_le_mul_of_nonneg_right hrad' hf_pos.le
    have hlhs : (2 * f x * |normalizedHessianGrad I w x|) ^ 2 =
        4 * normalizedHessianGrad I w x ^ 2 * f x * f x := by
      rw [mul_pow, mul_pow, sq_abs]; ring
    linarith
  have hle : 2 * f x * |normalizedHessianGrad I w x| ≤
      ‖mgradient I f x‖ * f x ^ ((1 : ℝ) / 2) := by
    have hR : 0 ≤ ‖mgradient I f x‖ * f x ^ ((1 : ℝ) / 2) :=
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hf_pos.le _)
    have hL : 0 ≤ 2 * f x * |normalizedHessianGrad I w x| :=
      mul_nonneg (mul_nonneg two_pos.le hf_pos.le) (abs_nonneg _)
    nlinarith [sq_nonneg (‖mgradient I f x‖ * f x ^ ((1 : ℝ) / 2) -
      2 * f x * |normalizedHessianGrad I w x|)]
  linarith

end Helpers

/-! ### 3. Logarithmic Transformation and Transformed Pointwise PDE -/

section LogTransformDefs

/-- Logarithmic transformation $u(x) = -(p - 1) \ln v(x)$ converting positive Lane–Emden
`p`-Laplace solutions into solutions of $\Delta_p u = \|\nabla u\|^p + b e^{c u}$. -/
def logTransform {M : Type*} (p : ℝ) (v : M → ℝ) (x : M) : ℝ :=
  -(p - 1) * Real.log (v x)

/-- Definitional unfolding of `logTransform`. -/
theorem logTransform_def {M : Type*} (p : ℝ) (v : M → ℝ) (x : M) :
    logTransform p v x = -(p - 1) * Real.log (v x) := rfl

/-- Inversion identity $\exp(-u(x) / (p - 1)) = v(x)$ for `u = logTransform p v` when `1 < p` and
`0 < v x`. -/
theorem exp_neg_logTransform_div {M : Type*} {p : ℝ} (hp : 1 < p) {v : M → ℝ} {x : M}
    (hv : 0 < v x) :
    Real.exp (-logTransform p v x / (p - 1)) = v x := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  rw [logTransform_def]
  have harg : -(-(p - 1) * Real.log (v x)) / (p - 1) = Real.log (v x) := by
    field_simp [hp1]
  rw [harg, Real.exp_log hv]

/-- Coefficient $b = a (p - 1)^{p - 1}$ in the logarithmically transformed `p`-Laplace equation
$\Delta_p u - \|\nabla u\|^p - b e^{c u} = 0$. -/
def logParamB (a p : ℝ) : ℝ :=
  a * (p - 1) ^ (p - 1)

/-- Definitional unfolding of `logParamB`. -/
theorem logParamB_def (a p : ℝ) :
    logParamB a p = a * (p - 1) ^ (p - 1) := rfl

@[simp, grind =]
theorem logParamB_zero_a (p : ℝ) :
    logParamB 0 p = 0 := by
  simp [logParamB]

/-- Exponent parameter $c = (p - q - 1) / (p - 1)$ in the logarithmically transformed `p`-Laplace
equation $\Delta_p u - \|\nabla u\|^p - b e^{c u} = 0$. -/
def logParamC (p q : ℝ) : ℝ :=
  (p - q - 1) / (p - 1)

/-- Definitional unfolding of `logParamC`. -/
theorem logParamC_def (p q : ℝ) :
    logParamC p q = (p - q - 1) / (p - 1) := rfl

/-- Algebraic combination identity $c + \frac{2}{d - 1} = \frac{d + 1}{d - 1} - \frac{q}{p - 1}$
for $p \ne 1$ and $d \ne 1$. -/
theorem logParamC_add_two_div {p q d : ℝ} (hp : p ≠ 1) (hd : d ≠ 1) :
    logParamC p q + 2 / (d - 1) = (d + 1) / (d - 1) - q / (p - 1) := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  have hd1 : d - 1 ≠ 0 := sub_ne_zero.mpr hd
  rw [logParamC_def]
  field_simp [hp1, hd1]
  ring

private lemma hasDerivAt_logOrigin (p : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t ↦ -(p - 1) * Real.log t) (-(p - 1) / s) s := by
  convert (Real.hasDerivAt_log hs.ne').const_mul (-(p - 1)) using 1
  ring

private lemma deriv_deriv_logOrigin (p : ℝ) {s : ℝ} (hs : 0 < s) :
    deriv (deriv (fun t ↦ -(p - 1) * Real.log t)) s = (p - 1) / s ^ 2 := by
  have hev : deriv (fun t ↦ -(p - 1) * Real.log t) =ᶠ[𝓝 s] fun t ↦ -(p - 1) * t⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
    rw [(hasDerivAt_logOrigin p ht).deriv, div_eq_mul_inv]
  have hd : HasDerivAt (fun t ↦ -(p - 1) * t⁻¹) (-(p - 1) * -(s ^ 2)⁻¹) s :=
    (hasDerivAt_inv hs.ne').const_mul (-(p - 1))
  rw [hev.deriv_eq, hd.deriv]
  ring

private lemma contDiffAt_logOrigin {n : WithTop ℕ∞} (p : ℝ) {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ n (fun t ↦ -(p - 1) * Real.log t) s :=
  contDiffAt_const.mul (Real.contDiffAt_log.mpr hs.ne')

private lemma logParamB_mul_exp_logParamC_eq {p a q s : ℝ} (hp : 1 < p) (hs : 0 < s) :
    logParamB a p * Real.exp (logParamC p q * (-(p - 1) * Real.log s)) =
      ((p - 1) / s) ^ (p - 1) * (a * s ^ q) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have harg : logParamC p q * (-(p - 1) * Real.log s) = Real.log s * (q - (p - 1)) := by
    rw [logParamC_def]
    field_simp [hp1.ne']
    ring
  have hexp : Real.exp (Real.log s * (q - (p - 1))) = s ^ (q - (p - 1)) :=
    (Real.rpow_def_of_pos hs (q - (p - 1))).symm
  have hrpow_div : ((p - 1) / s) ^ (p - 1) = (p - 1) ^ (p - 1) * s ^ (-(p - 1)) := by
    rw [Real.div_rpow hp1.le hs.le, div_eq_mul_inv, ← Real.rpow_neg hs.le]
  have hs_add : s ^ (-(p - 1)) * s ^ q = s ^ (q - (p - 1)) := by
    rw [← Real.rpow_add hs]
    congr 1
    ring
  rw [logParamB_def, harg, hexp, hrpow_div, ← hs_add]
  ring

end LogTransformDefs

section LogTransformRegularityOn

/-- If `v` is `C¹` and strictly positive on `Ω`, then `logTransform p v` is `C¹` on `Ω`. -/
theorem contMDiffOn_one_logTransform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (p : ℝ) {v : M → ℝ} {Ω : Set M}
    (hv : ContMDiffOn I 𝓘(ℝ) 1 v Ω) (hvpos : ∀ x ∈ Ω, 0 < v x) :
    ContMDiffOn I 𝓘(ℝ) 1 (logTransform p v) Ω := fun x hx ↦
  (contDiffAt_logOrigin p (hvpos x hx)).contMDiffAt.comp_contMDiffWithinAt x (hv x hx)

end LogTransformRegularityOn

section LogTransformGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Gradient formula for the logarithmic transformation `u = -(p - 1) log v` at a differentiable
point where `0 < v x`. -/
theorem mgradient_logTransform (p : ℝ) {v : M → ℝ} {x : M}
    (hv : MDifferentiableAt I 𝓘(ℝ) v x) (hvpos : 0 < v x) :
    mgradient I (logTransform p v) x = (-(p - 1) / v x) • mgradient I v x :=
  mgradient_comp_hasDerivAt (hasDerivAt_logOrigin p hvpos) hv

/-- Gradient norm formula for `logTransform p v` when `1 < p` and `0 < v x`. -/
theorem norm_mgradient_logTransform {p : ℝ} (hp : 1 < p) {v : M → ℝ} {x : M}
    (hv : MDifferentiableAt I 𝓘(ℝ) v x) (hvpos : 0 < v x) :
    ‖mgradient I (logTransform p v) x‖ = (p - 1) * ‖mgradient I v x‖ / v x := by
  have hpos : 0 < (p - 1) / v x := div_pos (sub_pos.mpr hp) hvpos
  rw [mgradient_logTransform p hv hvpos, norm_smul, Real.norm_eq_abs, neg_div, abs_neg,
    abs_of_pos hpos, div_mul_eq_mul_div]

end LogTransformGradient

/-! ### 4. Transformed PDE and Master `p`-Bochner Inequality -/

section LogTransformBochner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance instManifoldOne_LogBoch : IsManifold I 1 M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
local instance instManifoldTwo_LogBoch : IsManifold I 2 M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
local instance instContRiem_LogBoch :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun x : M ↦ TangentSpace I x)
local instance instContMDiffRiemOne_LogBoch :
    IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)

/-- Pointwise regularity and transformed `p`-Laplace–Beltrami equation for $u = -(p - 1)\ln v$ at
any noncritical point `x ∈ Ω` of a positive Lane–Emden weak solution: `u` is `C³` at `x`,
$y \mapsto \|\nabla u(y)\|^2$ is `C²` at `x`, and
$\Delta_p u(x) = \|\nabla u(x)\|^p + b e^{c u(x)}$. -/
theorem pLaplaceBeltrami_logTransform
    {p a q : ℝ} (hp : 1 < p) {Ω : Set M} (hΩ : IsOpen Ω)
    {v : M → ℝ} (hv : IsLaneEmdenPLaplaceSolOn I p a q Ω v)
    (hvpos : ∀ y ∈ Ω, 0 < v y) {x : M} (hx : x ∈ Ω)
    (hfx : 0 < ‖mgradient I (logTransform p v) x‖ ^ 2) :
    ContMDiffAt I 𝓘(ℝ) 3 (logTransform p v) x ∧
      ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ‖mgradient I (logTransform p v) y‖ ^ 2) x ∧
      pLaplaceBeltrami I p (logTransform p v) x =
        ‖mgradient I (logTransform p v) x‖ ^ p +
          logParamB a p * Real.exp (logParamC p q * logTransform p v x) := by
  set u := logTransform p v
  have hvx_pos : 0 < v x := hvpos x hx
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hgu_ne : mgradient I u x ≠ 0 := fun h0 ↦ by
    have : ‖mgradient I u x‖ ^ 2 = 0 := by simp [h0]
    linarith
  have hv_md : MDifferentiableAt I 𝓘(ℝ) v x :=
    ((isWeakPLaplaceSolOn_iff _ _ _ _ _).mp hv).1.contMDiffAt (hΩ.mem_nhds hx)
      |>.mdifferentiableAt one_ne_zero
  have hgv_ne : mgradient I v x ≠ 0 := fun h0 ↦
    hgu_ne (by rw [mgradient_logTransform p hv_md hvx_pos, h0, smul_zero])
  obtain ⟨hv_cd3, hpde⟩ :=
    contMDiffAt_three_and_pLaplaceBeltrami_eq_of_isLaneEmdenPLaplaceSolOn I hp hΩ hv hx hvx_pos
      hgv_ne
  have hu_cd3 : ContMDiffAt I 𝓘(ℝ) 3 u x :=
    (contDiffAt_logOrigin p hvx_pos).contMDiffAt.comp x hv_cd3
  have hf_cd2 : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ‖mgradient I u y‖ ^ 2) x :=
    contMDiffAt_two_norm_sq_mgradient hu_cd3
  refine ⟨hu_cd3, hf_cd2, ?_⟩
  set s := v x
  set r := (p - 1) / s
  have hr : 0 < r := div_pos hp1 hvx_pos
  have hgn : 0 < ‖mgradient I v x‖ := norm_pos_iff.mpr hgv_ne
  let φ : ℝ → ℝ := fun t ↦ -(p - 1) * Real.log t
  have hφ : ContDiffAt ℝ 2 φ s := contDiffAt_logOrigin p hvx_pos
  have hd1 : deriv φ s = -r := by
    rw [(hasDerivAt_logOrigin p hvx_pos).deriv]
    dsimp only [r, s]
    ring
  have hd2 : deriv (deriv φ) s = (p - 1) / s ^ 2 := deriv_deriv_logOrigin p hvx_pos
  have hcomp := pLaplaceBeltrami_comp_of_deriv_ne_zero p hφ (hv_cd3.of_le (by norm_num))
    (by rw [hd1]; linarith) hgv_ne
  change pLaplaceBeltrami I p (φ ∘ v) x = _
  rw [hcomp, hd1, hd2, hpde, abs_neg, abs_of_pos hr]
  have hr_p1 : r ^ (p - 2) * (-r) = -r ^ (p - 1) := by
    have h1 : r ^ (p - 2) * r = r ^ (p - 1) := by
      rw [← Real.rpow_add_one hr.ne']; congr 1; ring
    linarith
  have hr_p : (p - 1) * r ^ (p - 2) * ((p - 1) / s ^ 2) = r ^ p := by
    have h1 : (p - 1) * ((p - 1) / s ^ 2) = r ^ (2 : ℝ) := by
      rw [Real.rpow_two]; dsimp only [r]; rw [div_pow]; ring
    have h2 : r ^ (p - 2) * r ^ (2 : ℝ) = r ^ p := by
      rw [← Real.rpow_add hr]; congr 1; ring
    calc (p - 1) * r ^ (p - 2) * ((p - 1) / s ^ 2)
        = r ^ (p - 2) * ((p - 1) * ((p - 1) / s ^ 2)) := by ring
      _ = r ^ (p - 2) * r ^ (2 : ℝ) := by rw [h1]
      _ = r ^ p := h2
  have hnorm_u : ‖mgradient I u x‖ ^ p = r ^ p * ‖mgradient I v x‖ ^ p := by
    rw [norm_mgradient_logTransform hp hv_md hvx_pos,
      show (p - 1) * ‖mgradient I v x‖ / s = r * ‖mgradient I v x‖ by dsimp only [r]; ring,
      Real.mul_rpow hr.le hgn.le]
  have hnonlin : logParamB a p * Real.exp (logParamC p q * u x) = r ^ (p - 1) * (a * s ^ q) :=
    logParamB_mul_exp_logParamC_eq hp hvx_pos
  rw [hnorm_u, hnonlin]
  linear_combination (-(a * s ^ q)) * hr_p1 + ‖mgradient I v x‖ ^ p * hr_p

/-- **Master pre-case normalized `p`-Bochner inequality for `u = -(p - 1) log v`.**
On a boundaryless smooth Hausdorff Riemannian manifold of dimension $n \ge 2$ satisfying
$\mathrm{Ric}_g \ge -(n - 1)\kappa g$ on an open set $\Omega$, if $p > 1$, $\alpha \ge 1$, and $v$
is a positive weak solution of $\Delta_p v + a v^q = 0$ on $\Omega$, then at every $x \in \Omega$
where $f(x) = \|\nabla u(x)\|^2 > 0$, $u$ is $C^3$ at $x$, $f$ is $C^2$ at $x$,
$S = (p - 1)^{p - 1} e^{c u(x)} f(x)^{1 - p / 2} > 0$, and the normalized linearized `p`-Laplace
quantity $\frac{f(x)^{2 - \alpha - p / 2}}{2\alpha} \mathcal{L}_u(f^\alpha)(x)$ is bounded below by
the explicit quadratic expression in $A = A_u(x)$ and $a S$. -/
theorem logTransform_bochner_master
    (hn : 2 ≤ Module.finrank ℝ E) {p a q κ α : ℝ} (hp : 1 < p) (hα : 1 ≤ α)
    {Ω : Set M} (hΩ : IsOpen Ω)
    (hRic : ∀ x ∈ Ω, ∀ V : TangentSpace I x,
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖V‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x V V)
    {v : M → ℝ} (hv : IsLaneEmdenPLaplaceSolOn I p a q Ω v)
    (hvpos : ∀ x ∈ Ω, 0 < v x) {x : M} (hx : x ∈ Ω)
    (hfx : 0 < ‖mgradient I (logTransform p v) x‖ ^ 2) :
    let u : M → ℝ := logTransform p v
    let f : M → ℝ := fun y ↦ ‖mgradient I u y‖ ^ 2
    let A : ℝ := normalizedHessianGrad I u x
    let n : ℕ := Module.finrank ℝ E
    let S : ℝ := (p - 1) ^ (p - 1) * Real.exp (logParamC p q * u x) * f x ^ (1 - p / 2)
    ContMDiffAt I 𝓘(ℝ) 3 u x ∧
      ContMDiffAt I 𝓘(ℝ) 2 f x ∧
      0 < S ∧
      (p - 1) * (2 * α - 1) * A ^ 2 +
        1 / ((n : ℝ) - 1) * f x ^ 2 +
        (a * S) * (((n : ℝ) + 1) / ((n : ℝ) - 1) - q / (p - 1)) * f x +
        1 / ((n : ℝ) - 1) * (a * S - (p - 1) * A) ^ 2 -
        ((n : ℝ) - 1) * κ * f x -
        (|p - 2 * (p - 1) / ((n : ℝ) - 1)| / 2) * ‖mgradient I f x‖ * f x ^ ((1 : ℝ) / 2) ≤
      f x ^ (2 - α - p / 2) / (2 * α) *
        linearizedPLaplaceDiv I p u (fun y ↦ f y ^ α) x := by
  intro u f A n S
  obtain ⟨hu_cd3, hf_cd2, hΔp_at_raw⟩ :=
    pLaplaceBeltrami_logTransform I hp hΩ hv hvpos hx hfx
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hS_pos : 0 < S :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hp1 _) (Real.exp_pos _))
      (Real.rpow_pos_of_pos hfx _)
  refine ⟨hu_cd3, hf_cd2, hS_pos, ?_⟩
  have hgu_ne : mgradient I u x ≠ 0 := fun h0 ↦ by
    have : f x = 0 := by simp [f, h0]
    linarith
  have hu_cd2 : ContMDiffAt I 𝓘(ℝ) 2 u x := hu_cd3.of_le (by norm_num)
  set b := logParamB a p
  set c := logParamC p q
  -- Express `‖∇u(y)‖ ^ p` as `f(y) ^ (p / 2)` at noncritical points.
  have hpow_fp : ∀ {y : M}, 0 < f y → ‖mgradient I u y‖ ^ p = f y ^ (p / 2) := fun {y} hfy ↦ by
    have hgn : 0 ≤ ‖mgradient I u y‖ := norm_nonneg _
    dsimp only [f]
    rw [← Real.rpow_natCast ‖mgradient I u y‖ 2, ← Real.rpow_mul hgn]
    push_cast
    congr 1; ring
  have hΔp_ev : pLaplaceBeltrami I p u =ᶠ[𝓝 x]
      fun y ↦ f y ^ (p / 2) + b * Real.exp (c * u y) := by
    filter_upwards [hΩ.mem_nhds hx,
      hf_cd2.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hfx)] with y hyΩ hy_pos
    have h_eq := (pLaplaceBeltrami_logTransform I hp hΩ hv hvpos hyΩ hy_pos).2.2
    change pLaplaceBeltrami I p u y = ‖mgradient I u y‖ ^ p + b * Real.exp (c * u y) at h_eq
    rwa [hpow_fp hy_pos] at h_eq
  have hΔp_at : pLaplaceBeltrami I p u x = f x ^ (p / 2) + b * Real.exp (c * u x) :=
    hΔp_ev.self_of_nhds
  -- Differentiate the transformed PDE along `∇u(x)`.
  have hf_md : MDifferentiableAt I 𝓘(ℝ) f x := hf_cd2.mdifferentiableAt (by norm_num)
  have hu_md : MDifferentiableAt I 𝓘(ℝ) u x := hu_cd3.mdifferentiableAt (by norm_num)
  have hrpow_d : HasDerivAt (fun t : ℝ ↦ t ^ (p / 2)) ((p / 2) * f x ^ (p / 2 - 1)) (f x) :=
    Real.hasDerivAt_rpow_const (Or.inl hfx.ne')
  have hexp_d : HasDerivAt (fun t : ℝ ↦ b * Real.exp (c * t))
      (b * c * Real.exp (c * u x)) (u x) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (c * t)) (Real.exp (c * u x) * c) (u x) := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_exp (c * u x)).comp (u x)
          (by simpa using (hasDerivAt_id' (u x)).const_mul c)
    convert h1.const_mul b using 1; ring
  have hgrad_Δp : mgradient I (pLaplaceBeltrami I p u) x =
      ((p / 2) * f x ^ (p / 2 - 1)) • mgradient I f x +
        (b * c * Real.exp (c * u x)) • mgradient I u x := by
    have hfp_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ f y ^ (p / 2)) x :=
      hrpow_d.differentiableAt.comp_mdifferentiableAt hf_md
    have hexp_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ b * Real.exp (c * u y)) x :=
      hexp_d.differentiableAt.comp_mdifferentiableAt hu_md
    rw [mgradient_congr_of_eventuallyEq hΔp_ev, mgradient_add_at hfp_md hexp_md]
    congr 1
    · exact mgradient_comp_hasDerivAt hrpow_d hf_md
    · exact mgradient_comp_hasDerivAt hexp_d hu_md
  have hb_exp_S : b * Real.exp (c * u x) * f x ^ (1 - p / 2) = a * S := by
    dsimp only [b, S, c]
    rw [logParamB_def]
    ring
  have hin_Δp : f x ^ (1 - p / 2) *
        inner ℝ (mgradient I (pLaplaceBeltrami I p u) x) (mgradient I u x) =
      p * f x * A + (a * S) * c * f x := by
    have hin_fg : inner ℝ (mgradient I f x) (mgradient I u x) = 2 * f x * A :=
      inner_mgradient_norm_sq_mgradient hu_cd2 hgu_ne
    have h1 : f x ^ (1 - p / 2) * f x ^ (p / 2 - 1) = 1 := by
      rw [← Real.rpow_add hfx]; convert Real.rpow_zero (f x) using 2; ring
    rw [hgrad_Δp, inner_add_left, real_inner_smul_left, real_inner_smul_left, hin_fg,
      real_inner_self_eq_norm_sq]
    change f x ^ (1 - p / 2) *
        (p / 2 * f x ^ (p / 2 - 1) * (2 * f x * A) + b * c * Real.exp (c * u x) * f x) = _
    linear_combination p * f x * A * h1 + c * f x * hb_exp_S
  have hΔp_scaled : pLaplaceBeltrami I p u x * f x ^ (1 - p / 2) = f x + a * S := by
    have h1 : f x ^ (p / 2) * f x ^ (1 - p / 2) = f x := by
      rw [← Real.rpow_add hfx]; convert Real.rpow_one (f x) using 2; ring
    rw [hΔp_at]
    linear_combination h1 + hb_exp_S
  -- Apply normalized `p`-Bochner lower bound for `α ≥ 1`.
  have hboch := div_two_mul_alpha_linearizedPLaplaceDiv_ge_of_one_le hn hp hα
    (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty]) hu_cd3 hgu_ne
  change f x ^ (2 - α - p / 2) / (2 * α) * linearizedPLaplaceDiv I p u (fun y ↦ f y ^ α) x ≥
      (2 * α - 1) * (p - 1) * A ^ 2 +
        1 / ((n : ℝ) - 1) *
          (pLaplaceBeltrami I p u x * f x ^ (1 - p / 2) - (p - 1) * A) ^ 2 +
        (leviCivitaConnection I M).ricciTensor x (mgradient I u x) (mgradient I u x) +
        f x ^ (1 - p / 2) *
          inner ℝ (mgradient I (pLaplaceBeltrami I p u) x) (mgradient I u x) at hboch
  rw [hΔp_scaled, hin_Δp] at hboch
  -- Expand `(f x + a * S - (p - 1) * A) ^ 2` and combine coefficients.
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  have hc_add : c + 2 / ((n : ℝ) - 1) = ((n : ℝ) + 1) / ((n : ℝ) - 1) - q / (p - 1) :=
    logParamC_add_two_div hp.ne' (by linarith)
  have hquad_id :
      (2 * α - 1) * (p - 1) * A ^ 2 +
        1 / ((n : ℝ) - 1) * (f x + a * S - (p - 1) * A) ^ 2 +
        (p * f x * A + (a * S) * c * f x) =
      (p - 1) * (2 * α - 1) * A ^ 2 +
        1 / ((n : ℝ) - 1) * f x ^ 2 +
        (a * S) * (((n : ℝ) + 1) / ((n : ℝ) - 1) - q / (p - 1)) * f x +
        1 / ((n : ℝ) - 1) * (a * S - (p - 1) * A) ^ 2 +
        (p - 2 * (p - 1) / ((n : ℝ) - 1)) * (f x * A) := by
    rw [← hc_add]
    field_simp [hn1_ne]
    ring
  have hric : -(((n : ℝ) - 1) * κ) * f x ≤
      (leviCivitaConnection I M).ricciTensor x (mgradient I u x) (mgradient I u x) :=
    hRic x hx (mgradient I u x)
  set a₁ := |p - 2 * (p - 1) / ((n : ℝ) - 1)|
  have hcross_abs : -a₁ * (f x * |A|) ≤ (p - 2 * (p - 1) / ((n : ℝ) - 1)) * (f x * A) := by
    have h1 := neg_abs_le ((p - 2 * (p - 1) / ((n : ℝ) - 1)) * (f x * A))
    rwa [abs_mul, abs_mul, abs_of_pos hfx, ← neg_mul] at h1
  have hrad_le : a₁ * (f x * |A|) ≤
      a₁ * ((1 / 2) * ‖mgradient I f x‖ * f x ^ ((1 : ℝ) / 2)) :=
    mul_le_mul_of_nonneg_left (abs_normalizedHessianGrad_mul_le hu_cd2 hgu_ne) (abs_nonneg _)
  linarith

end LogTransformBochner

/-- Algebraic un-normalization helper: converts the normalized pointwise Bochner bound
`R ≤ f ^ (2 - α - p / 2) / (2 * α) * L` into the direct form
`2 * α * f ^ (α + p / 2 - 2) * R ≤ L` for `0 < f` and `0 < α`. -/
theorem linearizedPLaplaceDiv_ge_of_normalized_ge {f α p R L : ℝ}
    (hf : 0 < f) (hα : 0 < α) (h : R ≤ f ^ (2 - α - p / 2) / (2 * α) * L) :
    2 * α * f ^ (α + p / 2 - 2) * R ≤ L := by
  have hfac_pos : 0 < 2 * α * f ^ (α + p / 2 - 2) :=
    mul_pos (mul_pos two_pos hα) (Real.rpow_pos_of_pos hf _)
  have hcancel : 2 * α * f ^ (α + p / 2 - 2) * (f ^ (2 - α - p / 2) / (2 * α)) = 1 := by
    have hr : f ^ (α + p / 2 - 2) * f ^ (2 - α - p / 2) = 1 := by
      rw [← Real.rpow_add hf]; convert Real.rpow_zero f using 2; ring
    have h2α : (2 * α : ℝ) ≠ 0 := (mul_pos two_pos hα).ne'
    calc 2 * α * f ^ (α + p / 2 - 2) * (f ^ (2 - α - p / 2) / (2 * α))
        = (2 * α / (2 * α)) * (f ^ (α + p / 2 - 2) * f ^ (2 - α - p / 2)) := by ring
      _ = 1 := by rw [div_self h2α, hr, mul_one]
  calc 2 * α * f ^ (α + p / 2 - 2) * R
      ≤ 2 * α * f ^ (α + p / 2 - 2) * (f ^ (2 - α - p / 2) / (2 * α) * L) :=
        mul_le_mul_of_nonneg_left h hfac_pos.le
    _ = (2 * α * f ^ (α + p / 2 - 2) * (f ^ (2 - α - p / 2) / (2 * α))) * L := by ring
    _ = L := by rw [hcancel, one_mul]

end Papers.arxiv_2304_08238

end
