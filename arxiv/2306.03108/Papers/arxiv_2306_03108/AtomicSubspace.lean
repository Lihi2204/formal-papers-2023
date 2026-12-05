module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Rossafi, Fakhr-dine Nhari, Abdeslam
   Touri, "Continuous generalized atomic subspaces for operators in Hilbert spaces",
   arXiv:2306.03108, https://arxiv.org/abs/2306.03108v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03108.WeakIntegrals

import PaperLib.Analysis.InnerProductSpace.DouglasFactorization
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Count

/-!
# Continuous $g$-Atomic Subspaces for Bounded Operators

This module formalizes Section 3 (Definition 4 and Theorems 9–12) of Mohamed Rossafi, Fakhr-dine
Nhari, and Abdeslam Touri, *"Continuous generalized atomic subspaces for operators in Hilbert
spaces"* (`arXiv:2306.03108v1`) under standard Lean axioms.

## Main declarations

- Continuous $g$-atomic subspace predicate (`Papers.arxiv_2306_03108`):
  `IsContinuousGAtomicSubspace`, `isContinuousGAtomicSubspace_def`,
  `isContinuousGAtomicSubspace_iff`, `isContinuousGAtomicSubspace_iff_exists_section`.
- Equivalence with continuous $K$-$g$-fusion frames and frame-operator realization
  (`Papers.arxiv_2306_03108`):
  `isContinuousGAtomicSubspace_iff_isContinuousKGFusionFrame`,
  `IsContinuousGFusionFrame.isContinuousGAtomicSubspace_frameOp`.
- Perturbation and invariance theorems (`Papers.arxiv_2306_03108`):
  `IsContinuousGAtomicSubspace.closureMap_add_of_comp_adjoint_eq_zero`,
  `gFusionFrameCLM_closureMap_comp_adjoint`,
  `IsContinuousGAtomicSubspace.closureMap_one_add_of_isPositive_of_commute`,
  `IsContinuousGAtomicSubspace.closureMap_one_add_comp_left_of_isUnit`,
  `exists_not_isContinuousGAtomicSubspace_closureMap_one_add`.

## Source correspondence

From `RMOH.tex` (Section 3, lines 338–446):

- Definition 4 (`\label{def1}`, lines 340–349): `IsContinuousGAtomicSubspace`,
  `isContinuousGAtomicSubspace_def`, `isContinuousGAtomicSubspace_iff`,
  `isContinuousGAtomicSubspace_iff_exists_section`.
- Theorem 9 (`\label{lem2}`, lines 350–389):
  `isContinuousGAtomicSubspace_iff_isContinuousKGFusionFrame`.
- Theorem 10 (lines 390–402):
  `IsContinuousGFusionFrame.isContinuousGAtomicSubspace_frameOp`.
- Theorem 11 (lines 403–433):
  `IsContinuousGAtomicSubspace.closureMap_add_of_comp_adjoint_eq_zero`.
- Theorem 12 (lines 434–445): `gFusionFrameCLM_closureMap_comp_adjoint` (frame-operator
  identity), `IsContinuousGAtomicSubspace.closureMap_one_add_of_isPositive_of_commute` (repair
  assuming `Commute K L`), `IsContinuousGAtomicSubspace.closureMap_one_add_comp_left_of_isUnit`
  (unconditional repair with respect to `(1 + L) ∘L K`), and
  `exists_not_isContinuousGAtomicSubspace_closureMap_one_add`
  (counterexample without `Commute K L`).

## Formalization Notes

In `RMOH.tex`, Section 3, Theorem 12 (lines 434–446) asserts that
if $\{F(w), \chi_w, v(w)\}_{w \in \Theta}$ is a continuous $g$-atomic subspace for $K \in B(U)$
and $L \in B(U)$ is positive and invertible, then
$\{(I_U + L)F(w), \chi_w \pi_{F(w)}(I_U + L)^*, v(w)\}_{w \in \Theta}$ is a continuous $g$-atomic
subspace of $U$ with respect to $K$. The proof establishes only that its frame operator is
$(I_U + L) S_\chi (I_U + L)^*$, which yields lower bound
$A (I_U + L) K K^* (I_U + L)^*$ rather than $A' K K^*$ when $K$ and $L$ do not commute.
`exists_not_isContinuousGAtomicSubspace_closureMap_one_add` exhibits an explicit counterexample on
$\mathbb{C}^2$ where $L$ is strictly positive and invertible yet the perturbed family fails to be
a continuous $g$-atomic subspace for $K$. Adding `Commute K L` repairs the conclusion for $K$
(`IsContinuousGAtomicSubspace.closureMap_one_add_of_isPositive_of_commute`), and without
commutativity the perturbed family is a continuous $g$-atomic subspace with respect to
$(I_U + L) K$ (`IsContinuousGAtomicSubspace.closureMap_one_add_comp_left_of_isUnit`).
-/

public section

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_2306_03108

/-! ### Section 3A: Definition 4 — Continuous $g$-atomic subspaces -/

section Definition4

variable {𝕜 U Θ : Type*} [RCLike 𝕜] [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]
  [CompleteSpace U] [MeasurableSpace Θ] {U_w : Θ → Type*} [∀ w, NormedAddCommGroup (U_w w)]
  [∀ w, InnerProductSpace 𝕜 (U_w w)] [∀ w, CompleteSpace (U_w w)]
  {e : ℕ → ∀ w : Θ, U_w w}

/-- `(F, χ, v)` is a **continuous $g$-atomic subspace** of `U` with respect to `K : U →L[𝕜] U`
(Definition 4 of `arXiv:2306.03108v1`) if `(F, χ, v)` is a continuous $g$-fusion Bessel family and
there exists `C > 0` such that every `f : U` satisfies `K f = T_χ Φ` for some direct-integral
section `Φ : FiberDirectIntegralL2 he μ` with `‖Φ‖ ≤ C * ‖f‖`. -/
def IsContinuousGAtomicSubspace (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (μ : Measure Θ) (K : U →L[𝕜] U) (F : Θ → ClosedSubmodule 𝕜 U)
    (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) : Prop :=
  IsContinuousGFusionBessel e μ F χ v ∧
    ∃ C > (0 : ℝ), ∀ f : U, ∃ Φ : InnerProductSpace.FiberDirectIntegralL2 he μ,
      K f = gFusionSynthesisCLM he μ F χ v Φ ∧ ‖Φ‖ ≤ C * ‖f‖

theorem isContinuousGAtomicSubspace_def (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
    (μ : Measure Θ) (K : U →L[𝕜] U) (F : Θ → ClosedSubmodule 𝕜 U)
    (χ : ∀ w : Θ, U →L[𝕜] U_w w) (v : Θ → ℝ) :
    IsContinuousGAtomicSubspace he μ K F χ v =
      (IsContinuousGFusionBessel e μ F χ v ∧
        ∃ C > (0 : ℝ), ∀ f : U, ∃ Φ : InnerProductSpace.FiberDirectIntegralL2 he μ,
          K f = gFusionSynthesisCLM he μ F χ v Φ ∧ ‖Φ‖ ≤ C * ‖f‖) := by
  rfl

variable {he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e}
  {μ : Measure Θ} {K : U →L[𝕜] U} {F : Θ → ClosedSubmodule 𝕜 U}
  {χ : ∀ w : Θ, U →L[𝕜] U_w w} {v : Θ → ℝ}

@[simp, grind =]
theorem isContinuousGAtomicSubspace_iff :
    IsContinuousGAtomicSubspace he μ K F χ v ↔
      IsContinuousGFusionBessel e μ F χ v ∧
        ∃ C > (0 : ℝ), ∀ f : U, ∃ Φ : InnerProductSpace.FiberDirectIntegralL2 he μ,
          K f = gFusionSynthesisCLM he μ F χ v Φ ∧ ‖Φ‖ ≤ C * ‖f‖ := Iff.rfl

/-- Explicit section characterization of `IsContinuousGAtomicSubspace`: every `K f` is the
synthesis of a square-integrable section `ϕ` bounded by `C * ‖f‖` in `FiberDirectIntegralL2`. -/
theorem isContinuousGAtomicSubspace_iff_exists_section :
    IsContinuousGAtomicSubspace he μ K F χ v ↔
      IsContinuousGFusionBessel e μ F χ v ∧
        ∃ C > (0 : ℝ), ∀ f : U,
          ∃ (ϕ : ∀ w : Θ, U_w w)
            (hϕ : InnerProductSpace.IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ ϕ),
            K f = gFusionSynthesisCLM he μ F χ v
              (InnerProductSpace.FiberDirectIntegralL2.mk he μ ϕ hϕ) ∧
            ‖InnerProductSpace.FiberDirectIntegralL2.mk he μ ϕ hϕ‖ ≤ C * ‖f‖ := by
  refine and_congr_right fun _ ↦ exists_congr fun C ↦ and_congr_right fun _ ↦
    forall_congr' fun f ↦ ⟨?_, ?_⟩
  · rintro ⟨Φ, hKf, hΦ⟩
    obtain ⟨⟨ϕ, hϕ⟩, rfl⟩ := Quotient.exists_rep Φ
    exact ⟨ϕ, hϕ, hKf, hΦ⟩
  · rintro ⟨ϕ, hϕ, hKf, hΦ⟩
    exact ⟨InnerProductSpace.FiberDirectIntegralL2.mk he μ ϕ hϕ, hKf, hΦ⟩

theorem IsContinuousGAtomicSubspace.isContinuousGFusionBessel
    (h : IsContinuousGAtomicSubspace he μ K F χ v) :
    IsContinuousGFusionBessel e μ F χ v := h.1

theorem IsContinuousGAtomicSubspace.isMeasurableGFusionFamily
    (h : IsContinuousGAtomicSubspace he μ K F χ v) :
    IsMeasurableGFusionFamily e μ F χ v := h.1.isMeasurableGFusionFamily

end Definition4

/-! ### Section 3B: Theorem 9 — Equivalence with continuous $K$-$g$-fusion frames -/

section Theorem9

variable {𝕜 U Θ : Type*} [RCLike 𝕜] [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]
  [CompleteSpace U] [MeasurableSpace Θ] {U_w : Θ → Type*} [∀ w, NormedAddCommGroup (U_w w)]
  [∀ w, InnerProductSpace 𝕜 (U_w w)] [∀ w, CompleteSpace (U_w w)]
  {e : ℕ → ∀ w : Θ, U_w w} (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
  {μ : Measure Θ} {K : U →L[𝕜] U}
  {F : Θ → ClosedSubmodule 𝕜 U} {χ : ∀ w : Θ, U →L[𝕜] U_w w} {v : Θ → ℝ}

/-- **Theorem 9 (`RMOH.tex:350-352`)**: `(F, χ, v)` is a continuous $g$-atomic
subspace of `U` with respect to `K` if and only if `(F, χ, v)` is a continuous $K$-$g$-fusion
frame for `U`. -/
theorem isContinuousGAtomicSubspace_iff_isContinuousKGFusionFrame :
    IsContinuousGAtomicSubspace he μ K F χ v ↔ IsContinuousKGFusionFrame e μ K F χ v := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hbess, C, hC, hsynth⟩
    obtain ⟨B₀, hB₀⟩ := hbess
    let A : ℝ := C⁻¹ ^ 2
    let B : ℝ := max B₀ A
    have hA : 0 < A := sq_pos_of_pos (inv_pos.mpr hC)
    have hB : IsContinuousGFusionBesselWithBound e μ F χ v B := hB₀.mono (le_max_left B₀ A)
    rw [isContinuousKGFusionFrame_iff]
    refine ⟨A, B, ?_⟩
    rw [isContinuousKGFusionFrameWithBounds_iff_integral]
    refine ⟨hB.1, hA, le_max_right B₀ A, fun f ↦ ⟨hB.integrable f, ?_, hB.integral_le f⟩⟩
    rw [← norm_gFusionAnalysisCLM_apply_sq he ⟨B₀, hB₀⟩ f]
    obtain ⟨Φ, hKf, hΦ⟩ := hsynth (K.adjoint f)
    have hsq : ‖K.adjoint f‖ ^ 2 ≤
        ‖gFusionAnalysisCLM he μ F χ v f‖ * (C * ‖K.adjoint f‖) := by
      have hre : ‖K.adjoint f‖ ^ 2 = RCLike.re ⟪gFusionAnalysisCLM he μ F χ v f, Φ⟫_𝕜 := by
        calc ‖K.adjoint f‖ ^ 2
            = RCLike.re ⟪K.adjoint f, K.adjoint f⟫_𝕜 := by
                rw [inner_self_eq_norm_sq]
          _ = RCLike.re ⟪f, K (K.adjoint f)⟫_𝕜 := by rw [K.adjoint_inner_left]
          _ = RCLike.re ⟪f, gFusionSynthesisCLM he μ F χ v Φ⟫_𝕜 := by rw [hKf]
          _ = RCLike.re ⟪(gFusionSynthesisCLM he μ F χ v).adjoint f, Φ⟫_𝕜 := by
                rw [ContinuousLinearMap.adjoint_inner_left]
          _ = RCLike.re ⟪gFusionAnalysisCLM he μ F χ v f, Φ⟫_𝕜 := by
                rw [adjoint_gFusionSynthesisCLM]
      rw [hre]
      refine ((le_abs_self _).trans (RCLike.abs_re_le_norm _)).trans ?_
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hΦ (norm_nonneg _))
    by_cases hKf0 : K.adjoint f = 0
    · simp [hKf0]
    · have hnorm_pos : 0 < ‖K.adjoint f‖ := norm_pos_iff.mpr hKf0
      have hlin : ‖K.adjoint f‖ ≤ C * ‖gFusionAnalysisCLM he μ F χ v f‖ := by
        have hsq' : ‖K.adjoint f‖ * ‖K.adjoint f‖ ≤
            (C * ‖gFusionAnalysisCLM he μ F χ v f‖) * ‖K.adjoint f‖ := by
          simpa only [sq, mul_assoc, mul_left_comm, mul_comm] using hsq
        exact le_of_mul_le_mul_right hsq' hnorm_pos
      have hinv : C⁻¹ * ‖K.adjoint f‖ ≤ ‖gFusionAnalysisCLM he μ F χ v f‖ := by
        rw [inv_mul_le_iff₀ hC]
        exact hlin
      calc A * ‖K.adjoint f‖ ^ 2
          = (C⁻¹ * ‖K.adjoint f‖) ^ 2 := by simp only [A, mul_pow]
        _ ≤ ‖gFusionAnalysisCLM he μ F χ v f‖ ^ 2 :=
              pow_le_pow_left₀ (by positivity) hinv 2
  · rintro ⟨A, B, hab⟩
    have hbess : IsContinuousGFusionBessel e μ F χ v :=
      hab.isContinuousGFusionBesselWithBound.isContinuousGFusionBessel
    have hadj_le : ∀ f : U,
        ‖K.adjoint f‖ ≤ (Real.sqrt A)⁻¹ * ‖(gFusionSynthesisCLM he μ F χ v).adjoint f‖ := by
      intro f
      have hsq : ‖K.adjoint f‖ ^ 2 ≤
          ((Real.sqrt A)⁻¹ * ‖(gFusionSynthesisCLM he μ F χ v).adjoint f‖) ^ 2 := by
        rw [mul_pow, inv_pow, Real.sq_sqrt hab.lower_pos.le, adjoint_gFusionSynthesisCLM,
          norm_gFusionAnalysisCLM_apply_sq he hbess f, inv_mul_eq_div, le_div_iff₀ hab.lower_pos,
          mul_comm]
        exact hab.lower_le f
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg A)) (norm_nonneg _))).mp hsq
    obtain ⟨L, hSL, _⟩ := ((ContinuousLinearMap.douglas_range_le_tfae K
      (gFusionSynthesisCLM he μ F χ v) (inv_nonneg.mpr (Real.sqrt_nonneg A))).out 1 3).mp hadj_le
    refine ⟨hbess, max ‖L‖ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun f ↦ ?_⟩
    refine ⟨L f, ?_, ?_⟩
    · exact (DFunLike.congr_fun hSL f).symm
    · exact (L.le_opNorm f).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg f))

alias ⟨IsContinuousGAtomicSubspace.isContinuousKGFusionFrame,
  IsContinuousKGFusionFrame.isContinuousGAtomicSubspace⟩ :=
  isContinuousGAtomicSubspace_iff_isContinuousKGFusionFrame

end Theorem9

/-! ### Section 3C: Theorem 10 — Continuous $g$-fusion frames as atomic subspaces for $S_\chi$ -/

section Theorem10

variable {𝕜 U Θ : Type*} [RCLike 𝕜] [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]
  [CompleteSpace U] [MeasurableSpace Θ] {U_w : Θ → Type*} [∀ w, NormedAddCommGroup (U_w w)]
  [∀ w, InnerProductSpace 𝕜 (U_w w)] [∀ w, CompleteSpace (U_w w)]
  {e : ℕ → ∀ w : Θ, U_w w} (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
  {μ : Measure Θ} {F : Θ → ClosedSubmodule 𝕜 U}
  {χ : ∀ w : Θ, U →L[𝕜] U_w w} {v : Θ → ℝ}

/-- **Theorem 10 (`RMOH.tex:390-402`)**: every continuous $g$-fusion frame `(F, χ, v)` for `U`
is a continuous $g$-atomic subspace of `U` with respect to its continuous $g$-fusion frame
operator `gFusionFrameCLM he μ F χ v`. -/
theorem IsContinuousGFusionFrame.isContinuousGAtomicSubspace_frameOp
    (hframe : IsContinuousGFusionFrame e μ F χ v) :
    IsContinuousGAtomicSubspace he μ (gFusionFrameCLM he μ F χ v) F χ v := by
  rw [isContinuousGAtomicSubspace_iff_isContinuousKGFusionFrame he]
  obtain ⟨A, B, hab⟩ := hframe
  have hbessB : IsContinuousGFusionBesselWithBound e μ F χ v B :=
    hab.isContinuousGFusionBesselWithBound
  have hBpos : 0 < B := hab.upper_pos
  let A' : ℝ := B⁻¹
  let B' : ℝ := max B A'
  have hA' : 0 < A' := inv_pos.mpr hBpos
  have hB' : IsContinuousGFusionBesselWithBound e μ F χ v B' := hbessB.mono (le_max_left B A')
  rw [isContinuousKGFusionFrame_iff]
  refine ⟨A', B', ?_⟩
  rw [isContinuousKGFusionFrameWithBounds_iff_integral]
  refine ⟨hB'.1, hA', le_max_right B A', fun f ↦ ⟨hB'.integrable f, ?_, hB'.integral_le f⟩⟩
  rw [← norm_gFusionAnalysisCLM_apply_sq he hbessB.isContinuousGFusionBessel f]
  have hadj : (gFusionFrameCLM he μ F χ v).adjoint f =
      gFusionSynthesisCLM he μ F χ v (gFusionAnalysisCLM he μ F χ v f) := by
    rw [(isSelfAdjoint_gFusionFrameCLM he μ F χ v).adjoint_eq, gFusionFrameCLM_apply]
  have hnorm_syn : ‖gFusionSynthesisCLM he μ F χ v‖ ≤ Real.sqrt B :=
    opNorm_gFusionSynthesisCLM_le he hbessB
  have hsq : ‖(gFusionFrameCLM he μ F χ v).adjoint f‖ ^ 2 ≤
      B * ‖gFusionAnalysisCLM he μ F χ v f‖ ^ 2 := by
    rw [hadj]
    calc ‖gFusionSynthesisCLM he μ F χ v (gFusionAnalysisCLM he μ F χ v f)‖ ^ 2
        ≤ (‖gFusionSynthesisCLM he μ F χ v‖ * ‖gFusionAnalysisCLM he μ F χ v f‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _)
              ((gFusionSynthesisCLM he μ F χ v).le_opNorm _) 2
      _ ≤ (Real.sqrt B * ‖gFusionAnalysisCLM he μ F χ v f‖) ^ 2 :=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_right hnorm_syn (norm_nonneg _)) 2
      _ = B * ‖gFusionAnalysisCLM he μ F χ v f‖ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hBpos.le]
  rw [inv_mul_le_iff₀ hBpos]
  exact hsq

end Theorem10

/-! ### Section 3D: Theorem 11 — Sum and invertible image invariance -/

section Theorem11

variable {𝕜 U Θ : Type*} [RCLike 𝕜] [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]
  [CompleteSpace U] [MeasurableSpace Θ] {U_w : Θ → Type*} [∀ w, NormedAddCommGroup (U_w w)]
  [∀ w, InnerProductSpace 𝕜 (U_w w)] [∀ w, CompleteSpace (U_w w)]
  {e : ℕ → ∀ w : Θ, U_w w} (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
  {μ : Measure Θ} {K : U →L[𝕜] U}
  {F : Θ → ClosedSubmodule 𝕜 U} {χ ξ : ∀ w : Θ, U →L[𝕜] U_w w} {v : Θ → ℝ}

/-- **Theorem 11 (`RMOH.tex:403-433`)**: if `(F, χ, v)` and `(F, ξ, v)` are continuous
$g$-atomic subspaces of `U` with respect to `K` satisfying `T_χ ∘L T_ξ^* = 0`, and
`L, G : U →L[𝕜] U` satisfy `IsUnit (L + G)` and `Commute K (L + G)`, then
`{(L + G)F(w), (χ_w + ξ_w) ∘L π_{F(w)} ∘L (L + G)^*, v(w)}_{w ∈ Θ}` is a continuous $g$-atomic
subspace of `U` with respect to `K`. -/
theorem IsContinuousGAtomicSubspace.closureMap_add_of_comp_adjoint_eq_zero
    {L G : U →L[𝕜] U}
    (hχ : IsContinuousGAtomicSubspace he μ K F χ v)
    (hξ : IsContinuousGAtomicSubspace he μ K F ξ v)
    (horth : gFusionSynthesisCLM he μ F χ v ∘L gFusionAnalysisCLM he μ F ξ v = 0)
    (hLG : IsUnit (L + G)) (hcomm : Commute K (L + G)) :
    IsContinuousGAtomicSubspace he μ K
      (fun w ↦ closureMapClosedSubmodule (L + G) (F w))
      (fun w ↦ (χ w + ξ w) ∘L (F w : Submodule 𝕜 U).starProjection ∘L (L + G).adjoint) v := by
  rw [isContinuousGAtomicSubspace_iff_isContinuousKGFusionFrame he] at hχ hξ ⊢
  obtain ⟨A₁, B₁, h₁⟩ := hχ
  obtain ⟨A₂, B₂, h₂⟩ := hξ
  let T : U →L[𝕜] U := L + G
  let F' : Θ → ClosedSubmodule 𝕜 U := fun w ↦ closureMapClosedSubmodule T (F w)
  let ψ' : ∀ w : Θ, U →L[𝕜] U_w w :=
    fun w ↦ (χ w + ξ w) ∘L (F w : Submodule 𝕜 U).starProjection ∘L T.adjoint
  have hmeas' : IsMeasurableGFusionFamily e μ F' ψ' v :=
    (h₁.1.add_op h₂.1).closureMap_of_isUnit hLG
  have hB₁_nonneg : 0 ≤ B₁ := h₁.isContinuousGFusionBesselWithBound.nonneg
  have hB₂_nonneg : 0 ≤ B₂ := h₂.isContinuousGFusionBesselWithBound.nonneg
  have hbessχ := h₁.isContinuousKGFusionFrame.isContinuousGFusionBessel
  have hbessξ := h₂.isContinuousKGFusionFrame.isContinuousGFusionBessel
  have hpoint (f : U) :
      (fun w ↦ (v w) ^ 2 * ‖ψ' w ((F' w : Submodule 𝕜 U).starProjection f)‖ ^ 2) =
        fun w ↦
          ((v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection (T.adjoint f))‖ ^ 2 +
            2 * RCLike.re ⟪weightedProjFamily F χ v w (T.adjoint f),
              weightedProjFamily F ξ v w (T.adjoint f)⟫_𝕜) +
          (v w) ^ 2 * ‖ξ w ((F w : Submodule 𝕜 U).starProjection (T.adjoint f))‖ ^ 2 := by
    ext w
    have hwp : weightedProjFamily F' ψ' v w f =
        weightedProjFamily F χ v w (T.adjoint f) + weightedProjFamily F ξ v w (T.adjoint f) := by
      have hw := congr_fun
        (weightedProjFamily_closureMap_comp_adjoint F (fun w ↦ χ w + ξ w) v T) w
      rw [DFunLike.congr_fun hw f]
      simp only [comp_apply, weightedProjFamily_apply, add_apply, smul_add]
    rw [← norm_weightedProjFamily_apply_sq, hwp, norm_add_sq (𝕜 := 𝕜),
      norm_weightedProjFamily_apply_sq, norm_weightedProjFamily_apply_sq]
  have hcross_int (f : U) :
      Integrable (fun w ↦ ⟪weightedProjFamily F χ v w (T.adjoint f),
        weightedProjFamily F ξ v w (T.adjoint f)⟫_𝕜) μ :=
    he.integrable_inner
      (hbessχ.isMeasurableGFusionFamily.2.isSquareIntegrableFiberSection_apply
        hbessχ.isContinuousGBessel (T.adjoint f))
      (hbessξ.isMeasurableGFusionFamily.2.isSquareIntegrableFiberSection_apply
        hbessξ.isContinuousGBessel (T.adjoint f))
  have hcross_zero (f : U) :
      (∫ w, RCLike.re ⟪weightedProjFamily F χ v w (T.adjoint f),
        weightedProjFamily F ξ v w (T.adjoint f)⟫_𝕜 ∂μ) = 0 := by
    have hinner0 :
        (∫ w, ⟪weightedProjFamily F χ v w (T.adjoint f),
          weightedProjFamily F ξ v w (T.adjoint f)⟫_𝕜 ∂μ) = 0 := by
      have h1 := inner_gFusionAnalysisCLM_apply he hbessχ hbessξ (T.adjoint f) (T.adjoint f)
      simp only [← weightedProjFamily_apply] at h1
      rw [← h1, ← ContinuousLinearMap.adjoint_inner_right, adjoint_gFusionAnalysisCLM,
        ← comp_apply, horth, zero_apply, inner_zero_right]
    have hcomm_re := (RCLike.reCLM : 𝕜 →L[ℝ] ℝ).integral_comp_comm (hcross_int f)
    change (∫ w, RCLike.re ⟪weightedProjFamily F χ v w (T.adjoint f),
      weightedProjFamily F ξ v w (T.adjoint f)⟫_𝕜 ∂μ) = _ at hcomm_re
    rw [hcomm_re, hinner0, map_zero]
  have hint_eq (f : U) :
      Integrable (fun w ↦ (v w) ^ 2 * ‖ψ' w ((F' w : Submodule 𝕜 U).starProjection f)‖ ^ 2) μ ∧
        (∫ w, (v w) ^ 2 * ‖ψ' w ((F' w : Submodule 𝕜 U).starProjection f)‖ ^ 2 ∂μ) =
          (∫ w, (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection (T.adjoint f))‖ ^ 2 ∂μ) +
          (∫ w, (v w) ^ 2 *
            ‖ξ w ((F w : Submodule 𝕜 U).starProjection (T.adjoint f))‖ ^ 2 ∂μ) := by
    have hre_int : Integrable (fun w ↦ 2 * RCLike.re ⟪weightedProjFamily F χ v w (T.adjoint f),
        weightedProjFamily F ξ v w (T.adjoint f)⟫_𝕜) μ :=
      ((RCLike.reCLM : 𝕜 →L[ℝ] ℝ).integrable_comp (hcross_int f)).const_mul 2
    rw [hpoint f]
    refine ⟨((h₁.integrable (T.adjoint f)).add hre_int).add (h₂.integrable (T.adjoint f)), ?_⟩
    rw [integral_add
        (f := fun w ↦ (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection (T.adjoint f))‖ ^ 2 +
          2 * RCLike.re ⟪weightedProjFamily F χ v w (T.adjoint f),
            weightedProjFamily F ξ v w (T.adjoint f)⟫_𝕜)
        (g := fun w ↦ (v w) ^ 2 * ‖ξ w ((F w : Submodule 𝕜 U).starProjection (T.adjoint f))‖ ^ 2)
        ((h₁.integrable (T.adjoint f)).add hre_int) (h₂.integrable (T.adjoint f)),
      integral_add
        (f := fun w ↦ (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection (T.adjoint f))‖ ^ 2)
        (g := fun w ↦ 2 * RCLike.re ⟪weightedProjFamily F χ v w (T.adjoint f),
          weightedProjFamily F ξ v w (T.adjoint f)⟫_𝕜)
        (h₁.integrable (T.adjoint f)) hre_int,
      integral_const_mul, hcross_zero f, mul_zero, add_zero]
  have hnonneg₂ (f : U) :
      0 ≤ ∫ w, (v w) ^ 2 * ‖ξ w ((F w : Submodule 𝕜 U).starProjection (T.adjoint f))‖ ^ 2 ∂μ :=
    integral_nonneg fun w ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hadj_comm (f : U) : K.adjoint (T.adjoint f) = T.adjoint (K.adjoint f) := by
    have hc : T.adjoint * K.adjoint = K.adjoint * T.adjoint := by
      simpa only [ContinuousLinearMap.mul_def, adjoint_comp] using
        congrArg adjoint hcomm.eq
    exact DFunLike.congr_fun hc.symm f
  have hlow_step (f : U) :
      A₁ * ‖T.adjoint (K.adjoint f)‖ ^ 2 ≤
        ∫ w, (v w) ^ 2 * ‖ψ' w ((F' w : Submodule 𝕜 U).starProjection f)‖ ^ 2 ∂μ := by
    rw [(hint_eq f).2, ← hadj_comm f]
    exact (h₁.lower_le (T.adjoint f)).trans (le_add_of_nonneg_right (hnonneg₂ f))
  have hup_step (f : U) :
      (∫ w, (v w) ^ 2 * ‖ψ' w ((F' w : Submodule 𝕜 U).starProjection f)‖ ^ 2 ∂μ) ≤
        ((B₁ + B₂) * ‖T‖ ^ 2) * ‖f‖ ^ 2 := by
    rw [(hint_eq f).2]
    have hnorm_adj : ‖T.adjoint f‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖f‖ ^ 2 := by
      calc ‖T.adjoint f‖ ^ 2
          ≤ (‖T.adjoint‖ * ‖f‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (T.adjoint.le_opNorm f) 2
        _ = ‖T‖ ^ 2 * ‖f‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map, mul_pow]
    calc (∫ w, (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection (T.adjoint f))‖ ^ 2 ∂μ) +
          (∫ w, (v w) ^ 2 * ‖ξ w ((F w : Submodule 𝕜 U).starProjection (T.adjoint f))‖ ^ 2 ∂μ)
        ≤ B₁ * ‖T.adjoint f‖ ^ 2 + B₂ * ‖T.adjoint f‖ ^ 2 :=
            add_le_add (h₁.le_upper (T.adjoint f)) (h₂.le_upper (T.adjoint f))
      _ = (B₁ + B₂) * ‖T.adjoint f‖ ^ 2 := (add_mul B₁ B₂ _).symm
      _ ≤ (B₁ + B₂) * (‖T‖ ^ 2 * ‖f‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hnorm_adj (add_nonneg hB₁_nonneg hB₂_nonneg)
      _ = ((B₁ + B₂) * ‖T‖ ^ 2) * ‖f‖ ^ 2 := (mul_assoc _ _ _).symm
  rw [isContinuousKGFusionFrame_iff]
  by_cases hU : Nontrivial U
  · have hTinv_pos : 0 < ‖Ring.inverse T‖ := by
      obtain ⟨x, hx⟩ := exists_ne (0 : U)
      have hcomp : Ring.inverse T (T x) = x :=
        DFunLike.congr_fun (Ring.inverse_mul_cancel T hLG) x
      by_contra! hle
      have h0 : ‖Ring.inverse T‖ = 0 := le_antisymm hle (norm_nonneg _)
      have hx0 : ‖x‖ ≤ 0 := by
        simpa only [hcomp, h0, zero_mul] using (Ring.inverse T).le_opNorm (T x)
      exact hx (norm_le_zero_iff.mp hx0)
    let A' : ℝ := A₁ * ‖Ring.inverse T‖⁻¹ ^ 2
    let B' : ℝ := max ((B₁ + B₂) * ‖T‖ ^ 2) A'
    have hA' : 0 < A' := mul_pos h₁.lower_pos (sq_pos_of_pos (inv_pos.mpr hTinv_pos))
    refine ⟨A', B', ?_⟩
    rw [isContinuousKGFusionFrameWithBounds_iff_integral]
    refine ⟨hmeas', hA', le_max_right _ _, fun f ↦ ⟨(hint_eq f).1, ?_, ?_⟩⟩
    · have hinv_apply : (Ring.inverse T).adjoint (T.adjoint (K.adjoint f)) = K.adjoint f := by
        have hmul : (Ring.inverse T).adjoint * T.adjoint = 1 := by
          simpa only [ContinuousLinearMap.mul_def, adjoint_comp, adjoint_one] using
            congrArg adjoint (Ring.mul_inverse_cancel T hLG)
        exact DFunLike.congr_fun hmul (K.adjoint f)
      have hnorm_le : ‖K.adjoint f‖ ≤ ‖Ring.inverse T‖ * ‖T.adjoint (K.adjoint f)‖ := by
        calc ‖K.adjoint f‖
            = ‖(Ring.inverse T).adjoint (T.adjoint (K.adjoint f))‖ := by rw [hinv_apply]
          _ ≤ ‖(Ring.inverse T).adjoint‖ * ‖T.adjoint (K.adjoint f)‖ :=
                (Ring.inverse T).adjoint.le_opNorm _
          _ = ‖Ring.inverse T‖ * ‖T.adjoint (K.adjoint f)‖ := by
                rw [LinearIsometryEquiv.norm_map]
      have hsq_le : ‖Ring.inverse T‖⁻¹ ^ 2 * ‖K.adjoint f‖ ^ 2 ≤
          ‖T.adjoint (K.adjoint f)‖ ^ 2 := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        rw [inv_mul_le_iff₀ hTinv_pos]
        exact hnorm_le
      calc A' * ‖K.adjoint f‖ ^ 2
          = A₁ * (‖Ring.inverse T‖⁻¹ ^ 2 * ‖K.adjoint f‖ ^ 2) := mul_assoc _ _ _
        _ ≤ A₁ * ‖T.adjoint (K.adjoint f)‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hsq_le h₁.lower_pos.le
        _ ≤ ∫ w, (v w) ^ 2 * ‖ψ' w ((F' w : Submodule 𝕜 U).starProjection f)‖ ^ 2 ∂μ :=
              hlow_step f
    · exact (hup_step f).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · rw [not_nontrivial_iff_subsingleton] at hU
    let B' : ℝ := max ((B₁ + B₂) * ‖T‖ ^ 2) A₁
    refine ⟨A₁, B', ?_⟩
    rw [isContinuousKGFusionFrameWithBounds_iff_integral]
    refine ⟨hmeas', h₁.lower_pos, le_max_right _ _, fun f ↦ ⟨(hint_eq f).1, ?_, ?_⟩⟩
    · have hKf0 : K.adjoint f = 0 := Subsingleton.elim _ 0
      rw [hKf0, norm_zero, sq, mul_zero, mul_zero]
      exact integral_nonneg fun w ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    · exact (hup_step f).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))

end Theorem11

/-! ### Section 3E: Theorem 12 — Frame-operator identity and sharp repairs -/

section Theorem12Repairs

variable {𝕜 U Θ : Type*} [RCLike 𝕜] [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]
  [CompleteSpace U] [MeasurableSpace Θ] {U_w : Θ → Type*} [∀ w, NormedAddCommGroup (U_w w)]
  [∀ w, InnerProductSpace 𝕜 (U_w w)] [∀ w, CompleteSpace (U_w w)]
  {e : ℕ → ∀ w : Θ, U_w w} (he : InnerProductSpace.IsMeasurableFiberSeq 𝕜 e)
  {μ : Measure Θ} {K : U →L[𝕜] U}
  {F : Θ → ClosedSubmodule 𝕜 U} {χ : ∀ w : Θ, U →L[𝕜] U_w w} {v : Θ → ℝ}

/-- **Frame-operator transformation identity (`RMOH.tex:441-445`)**: pushing `(F, χ, v)` forward
along `T : U →L[𝕜] U` transforms the continuous $g$-fusion frame operator `S_χ` into
`T ∘L S_χ ∘L T.adjoint`. -/
theorem gFusionFrameCLM_closureMap_comp_adjoint
    (hbess : IsContinuousGFusionBessel e μ F χ v) (T : U →L[𝕜] U) :
    gFusionFrameCLM he μ
        (fun w ↦ closureMapClosedSubmodule T (F w))
        (fun w ↦ (χ w) ∘L (F w : Submodule 𝕜 U).starProjection ∘L T.adjoint) v =
      T ∘L gFusionFrameCLM he μ F χ v ∘L T.adjoint := by
  rw [gFusionFrameCLM_def, InnerProductSpace.contGFrameCLM_def,
    weightedProjFamily_closureMap_comp_adjoint,
    InnerProductSpace.contGSynthesisCLM_comp_adjoint he
      hbess.isMeasurableGFusionFamily.2 hbess.isContinuousGBessel T,
    InnerProductSpace.contGAnalysisCLM_comp_right he
      hbess.isMeasurableGFusionFamily.2 hbess.isContinuousGBessel T.adjoint]
  ext f; rfl

/-- Specialization of `gFusionFrameCLM_closureMap_comp_adjoint` to `T = 1 + L`. -/
theorem gFusionFrameCLM_closureMap_one_add_comp_adjoint
    (hbess : IsContinuousGFusionBessel e μ F χ v) (L : U →L[𝕜] U) :
    gFusionFrameCLM he μ
        (fun w ↦ closureMapClosedSubmodule (1 + L) (F w))
        (fun w ↦ (χ w) ∘L (F w : Submodule 𝕜 U).starProjection ∘L (1 + L).adjoint) v =
      (1 + L) ∘L gFusionFrameCLM he μ F χ v ∘L (1 + L).adjoint :=
  gFusionFrameCLM_closureMap_comp_adjoint he hbess (1 + L)

/-- Every positive operator `L : U →L[𝕜] U` satisfies `IsUnit (1 + L)`. -/
theorem isUnit_one_add_of_isPositive {L : U →L[𝕜] U}
    (hL : ContinuousLinearMap.IsPositive L) : IsUnit (1 + L) := by
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map (1 + L) zero_lt_one fun x ↦ ?_
  have h1 : ‖x‖ ^ 2 ≤ RCLike.re ⟪(1 + L) x, x⟫_𝕜 := by
    have hre : RCLike.re ⟪(1 + L) x, x⟫_𝕜 = ‖x‖ ^ 2 + RCLike.re ⟪L x, x⟫_𝕜 := by
      simp only [add_apply, one_apply_eq_self, inner_add_left, map_add, inner_self_eq_norm_sq]
    linarith [hL.re_inner_nonneg_left x]
  have h2 : RCLike.re ⟪(1 + L) x, x⟫_𝕜 ≤ ‖⟪(1 + L) x, x⟫_𝕜‖ :=
    (le_abs_self _).trans (RCLike.abs_re_le_norm _)
  simpa only [NNReal.coe_one, mul_one] using h1.trans h2

/-- **Sharp Repair 2 for Theorem 12 (`RMOH.tex:434-445`)**: without assuming `Commute K L`, for
any `L : U →L[𝕜] U` with `IsUnit (1 + L)`, pushing `(F, χ, v)` forward along `1 + L` yields a
continuous $g$-atomic subspace of `U` with respect to `(1 + L) ∘L K`. -/
theorem IsContinuousGAtomicSubspace.closureMap_one_add_comp_left_of_isUnit
    {L : U →L[𝕜] U} (hχ : IsContinuousGAtomicSubspace he μ K F χ v)
    (h1L : IsUnit (1 + L)) :
    IsContinuousGAtomicSubspace he μ ((1 + L) ∘L K)
      (fun w ↦ closureMapClosedSubmodule (1 + L) (F w))
      (fun w ↦ (χ w) ∘L (F w : Submodule 𝕜 U).starProjection ∘L (1 + L).adjoint) v := by
  rw [isContinuousGAtomicSubspace_iff_isContinuousKGFusionFrame he] at hχ ⊢
  obtain ⟨A, B, hab⟩ := hχ
  let T : U →L[𝕜] U := 1 + L
  let F' : Θ → ClosedSubmodule 𝕜 U := fun w ↦ closureMapClosedSubmodule T (F w)
  let χ' : ∀ w : Θ, U →L[𝕜] U_w w :=
    fun w ↦ (χ w) ∘L (F w : Submodule 𝕜 U).starProjection ∘L T.adjoint
  have hmeas' : IsMeasurableGFusionFamily e μ F' χ' v := hab.1.closureMap_of_isUnit h1L
  have hint_eq (f : U) :
      (fun w ↦ (v w) ^ 2 * ‖χ' w ((F' w : Submodule 𝕜 U).starProjection f)‖ ^ 2) =
        fun w ↦ (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection (T.adjoint f))‖ ^ 2 := by
    ext w
    have hw := congr_fun (weightedProjFamily_closureMap_comp_adjoint F χ v T) w
    rw [← norm_weightedProjFamily_apply_sq, DFunLike.congr_fun hw f, comp_apply,
      norm_weightedProjFamily_apply_sq]
  let B' : ℝ := max (B * ‖T‖ ^ 2) A
  rw [isContinuousKGFusionFrame_iff]
  refine ⟨A, B', ?_⟩
  rw [isContinuousKGFusionFrameWithBounds_iff_integral]
  refine ⟨hmeas', hab.lower_pos, le_max_right _ _, fun f ↦ ?_⟩
  rw [hint_eq f]
  refine ⟨hab.integrable (T.adjoint f), ?_, ?_⟩
  · have hadj : (T ∘L K).adjoint f = K.adjoint (T.adjoint f) := by
      rw [adjoint_comp, comp_apply]
    rw [hadj]
    exact hab.lower_le (T.adjoint f)
  · have hnorm_adj : ‖T.adjoint f‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖f‖ ^ 2 := by
      calc ‖T.adjoint f‖ ^ 2
          ≤ (‖T.adjoint‖ * ‖f‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (T.adjoint.le_opNorm f) 2
        _ = ‖T‖ ^ 2 * ‖f‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map, mul_pow]
    calc (∫ w, (v w) ^ 2 * ‖χ w ((F w : Submodule 𝕜 U).starProjection (T.adjoint f))‖ ^ 2 ∂μ)
        ≤ B * ‖T.adjoint f‖ ^ 2 := hab.le_upper (T.adjoint f)
      _ ≤ B * (‖T‖ ^ 2 * ‖f‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hnorm_adj hab.2.upper_pos.le
      _ = (B * ‖T‖ ^ 2) * ‖f‖ ^ 2 := (mul_assoc _ _ _).symm
      _ ≤ B' * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)

/-- **Sharp Repair 1 for Theorem 12 (`RMOH.tex:434-445`)**: if `(F, χ, v)` is a continuous
$g$-atomic subspace for `K`, `L : U →L[𝕜] U` is positive (`ContinuousLinearMap.IsPositive L`)
and invertible (`IsUnit L`), and `Commute K L`, then
`{(1 + L)F(w), χ_w ∘L π_{F(w)} ∘L (1 + L)^*, v(w)}_{w ∈ Θ}` is a continuous $g$-atomic subspace
of `U` with respect to `K`. -/
theorem IsContinuousGAtomicSubspace.closureMap_one_add_of_isPositive_of_commute
    {L : U →L[𝕜] U} (hχ : IsContinuousGAtomicSubspace he μ K F χ v)
    (hL_pos : ContinuousLinearMap.IsPositive L) (_hL_unit : IsUnit L)
    (hcomm : Commute K L) :
    IsContinuousGAtomicSubspace he μ K
      (fun w ↦ closureMapClosedSubmodule (1 + L) (F w))
      (fun w ↦ (χ w) ∘L (F w : Submodule 𝕜 U).starProjection ∘L (1 + L).adjoint) v := by
  have h1L : IsUnit (1 + L) := isUnit_one_add_of_isPositive hL_pos
  have hcomm1L : Commute K (1 + L) := (Commute.one_right K).add_right hcomm
  have hrep2 := hχ.closureMap_one_add_comp_left_of_isUnit he h1L
  rw [isContinuousGAtomicSubspace_iff_isContinuousKGFusionFrame he] at hrep2 ⊢
  obtain ⟨A, B, hab⟩ := hrep2
  let T : U →L[𝕜] U := 1 + L
  let F' : Θ → ClosedSubmodule 𝕜 U := fun w ↦ closureMapClosedSubmodule T (F w)
  let χ' : ∀ w : Θ, U →L[𝕜] U_w w :=
    fun w ↦ (χ w) ∘L (F w : Submodule 𝕜 U).starProjection ∘L T.adjoint
  have hadj_comm (f : U) : (T ∘L K).adjoint f = T.adjoint (K.adjoint f) := by
    have hc : T * K = K * T := hcomm1L.eq.symm
    have hadj : K.adjoint * T.adjoint = T.adjoint * K.adjoint := by
      simpa only [ContinuousLinearMap.mul_def, adjoint_comp] using congrArg adjoint hc
    rw [adjoint_comp, comp_apply]
    exact DFunLike.congr_fun hadj f
  rw [isContinuousKGFusionFrame_iff]
  by_cases hU : Nontrivial U
  · have hTinv_pos : 0 < ‖Ring.inverse T‖ := by
      obtain ⟨x, hx⟩ := exists_ne (0 : U)
      have hcomp : Ring.inverse T (T x) = x :=
        DFunLike.congr_fun (Ring.inverse_mul_cancel T h1L) x
      by_contra! hle
      have h0 : ‖Ring.inverse T‖ = 0 := le_antisymm hle (norm_nonneg _)
      have hx0 : ‖x‖ ≤ 0 := by
        simpa only [hcomp, h0, zero_mul] using (Ring.inverse T).le_opNorm (T x)
      exact hx (norm_le_zero_iff.mp hx0)
    let A' : ℝ := A * ‖Ring.inverse T‖⁻¹ ^ 2
    let B' : ℝ := max B A'
    have hA' : 0 < A' := mul_pos hab.lower_pos (sq_pos_of_pos (inv_pos.mpr hTinv_pos))
    refine ⟨A', B', ?_⟩
    rw [isContinuousKGFusionFrameWithBounds_iff_integral]
    refine ⟨hab.1, hA', le_max_right _ _, fun f ↦ ⟨hab.integrable f, ?_, ?_⟩⟩
    · have hinv_apply : (Ring.inverse T).adjoint (T.adjoint (K.adjoint f)) = K.adjoint f := by
        have hmul : (Ring.inverse T).adjoint * T.adjoint = 1 := by
          simpa only [ContinuousLinearMap.mul_def, adjoint_comp, adjoint_one] using
            congrArg adjoint (Ring.mul_inverse_cancel T h1L)
        exact DFunLike.congr_fun hmul (K.adjoint f)
      have hnorm_le : ‖K.adjoint f‖ ≤ ‖Ring.inverse T‖ * ‖T.adjoint (K.adjoint f)‖ := by
        calc ‖K.adjoint f‖
            = ‖(Ring.inverse T).adjoint (T.adjoint (K.adjoint f))‖ := by rw [hinv_apply]
          _ ≤ ‖(Ring.inverse T).adjoint‖ * ‖T.adjoint (K.adjoint f)‖ :=
                (Ring.inverse T).adjoint.le_opNorm _
          _ = ‖Ring.inverse T‖ * ‖T.adjoint (K.adjoint f)‖ := by
                rw [LinearIsometryEquiv.norm_map]
      have hsq_le : ‖Ring.inverse T‖⁻¹ ^ 2 * ‖K.adjoint f‖ ^ 2 ≤
          ‖T.adjoint (K.adjoint f)‖ ^ 2 := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        rw [inv_mul_le_iff₀ hTinv_pos]
        exact hnorm_le
      calc A' * ‖K.adjoint f‖ ^ 2
          = A * (‖Ring.inverse T‖⁻¹ ^ 2 * ‖K.adjoint f‖ ^ 2) := mul_assoc _ _ _
        _ ≤ A * ‖T.adjoint (K.adjoint f)‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hsq_le hab.lower_pos.le
        _ = A * ‖(T ∘L K).adjoint f‖ ^ 2 := by rw [hadj_comm]
        _ ≤ ∫ w, (v w) ^ 2 * ‖χ' w ((F' w : Submodule 𝕜 U).starProjection f)‖ ^ 2 ∂μ :=
              hab.lower_le f
    · exact (hab.le_upper f).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · rw [not_nontrivial_iff_subsingleton] at hU
    refine ⟨A, B, ?_⟩
    rw [isContinuousKGFusionFrameWithBounds_iff_integral]
    refine ⟨hab.1, hab.lower_pos, hab.le, fun f ↦ ⟨hab.integrable f, ?_, hab.le_upper f⟩⟩
    have hKf0 : K.adjoint f = 0 := Subsingleton.elim _ 0
    rw [hKf0, norm_zero, sq, mul_zero, mul_zero]
    exact integral_nonneg fun w ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

end Theorem12Repairs

/-! ### Section 3F: Concrete counterexample to Theorem 12 without `Commute K L` -/

section Theorem12Counterexample

private abbrev C2 := EuclideanSpace ℂ (Fin 2)

private noncomputable def cexE0 : C2 := EuclideanSpace.single 0 1

private noncomputable def cexE1 : C2 := EuclideanSpace.single 1 1

private lemma cexE0_ofLp_zero : cexE0.ofLp 0 = 1 := by simp [cexE0]

private lemma cexE0_ofLp_one : cexE0.ofLp 1 = 0 := by simp [cexE0]

private lemma cexE1_ofLp_zero : cexE1.ofLp 0 = 0 := by simp [cexE1]

private lemma cexE1_ofLp_one : cexE1.ofLp 1 = 1 := by simp [cexE1]

private noncomputable def cexSubmodule : Submodule ℂ C2 :=
  Submodule.span ℂ ({cexE0} : Set C2)

private noncomputable def cexClosedSubmodule : ClosedSubmodule ℂ C2 where
  toSubmodule := cexSubmodule
  isClosed' := Submodule.isClosed_of_finiteDimensional cexSubmodule

private lemma cex_starProjection_apply (x : C2) :
    cexSubmodule.starProjection x = x.ofLp 0 • cexE0 := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton cexE0))) ?_
  intro y hy
  change y ∈ Submodule.span ℂ ({cexE0} : Set C2) at hy
  rw [Submodule.mem_span_singleton] at hy
  rcases hy with ⟨c, rfl⟩
  rw [inner_smul_right]
  suffices h0 : ⟪x - x.ofLp 0 • cexE0, cexE0⟫_ℂ = 0 by rw [h0, mul_zero]
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [cexE0_ofLp_zero, cexE0_ofLp_one]

private noncomputable def cexFiberSeq : ℕ → ∀ _ : Unit, C2 :=
  fun n _ ↦ if n = 0 then cexE0 else cexE1

private lemma cexIsMeasurableFiberSeq : InnerProductSpace.IsMeasurableFiberSeq ℂ cexFiberSeq := by
  refine ⟨fun _ ↦ ?_, fun m n ↦ measurable_const (a := ⟪cexFiberSeq m (), cexFiberSeq n ()⟫_ℂ)⟩
  have htop : Submodule.span ℂ (Set.range fun n : ℕ ↦ cexFiberSeq n ()) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = x.ofLp 0 • cexE0 + x.ofLp 1 • cexE1 := by
      ext i
      fin_cases i <;>
        simp [cexE0_ofLp_zero, cexE0_ofLp_one, cexE1_ofLp_zero, cexE1_ofLp_one]
    have he0 : cexE0 ∈ Submodule.span ℂ (Set.range fun n : ℕ ↦ cexFiberSeq n ()) :=
      Submodule.subset_span ⟨0, rfl⟩
    have he1 : cexE1 ∈ Submodule.span ℂ (Set.range fun n : ℕ ↦ cexFiberSeq n ()) :=
      Submodule.subset_span ⟨1, rfl⟩
    rw [hx]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ he0) (Submodule.smul_mem _ _ he1)
  rw [htop]
  exact dense_univ

private lemma cex_measure_count_unit : (Measure.count : Measure Unit) = Measure.dirac () := by
  ext s
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨⟨⟩, hs⟩
  · simp
  · have hs_univ : s = Set.univ := Set.eq_univ_of_forall fun ⟨⟩ ↦ hs
    subst hs_univ
    simp [Measure.count_apply_finite Set.univ Set.finite_univ]

private noncomputable def cexOpL : C2 →L[ℂ] C2 :=
  (Matrix.toEuclideanLin !![(1 : ℂ), 1; 1, 2]).toContinuousLinearMap

private noncomputable def cexOpLInv : C2 →L[ℂ] C2 :=
  (Matrix.toEuclideanLin !![(2 : ℂ), -1; -1, 1]).toContinuousLinearMap

private lemma cexOpL_ofLp_zero (x : C2) : (cexOpL x).ofLp 0 = x.ofLp 0 + x.ofLp 1 := by
  simp [cexOpL, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma cexOpL_ofLp_one (x : C2) : (cexOpL x).ofLp 1 = x.ofLp 0 + 2 * x.ofLp 1 := by
  simp [cexOpL, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma cexOpLInv_ofLp_zero (x : C2) :
    (cexOpLInv x).ofLp 0 = 2 * x.ofLp 0 - x.ofLp 1 := by
  simp [cexOpLInv, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    sub_eq_add_neg]

private lemma cexOpLInv_ofLp_one (x : C2) :
    (cexOpLInv x).ofLp 1 = -x.ofLp 0 + x.ofLp 1 := by
  simp [cexOpLInv, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma cexOpL_isPositive : ContinuousLinearMap.IsPositive cexOpL := by
  rw [ContinuousLinearMap.isPositive_def]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · change ⟪cexOpL x, y⟫_ℂ = ⟪x, cexOpL y⟫_ℂ
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, cexOpL_ofLp_zero, cexOpL_ofLp_one, map_add, map_mul, map_ofNat]
    ring
  · change 0 ≤ RCLike.re ⟪cexOpL x, x⟫_ℂ
    have hquad : ⟪cexOpL x, x⟫_ℂ =
        (x.ofLp 0 + x.ofLp 1) * starRingEnd ℂ (x.ofLp 0 + x.ofLp 1) +
          x.ofLp 1 * starRingEnd ℂ (x.ofLp 1) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, cexOpL_ofLp_zero, cexOpL_ofLp_one, map_add, map_mul,
        map_ofNat]
      ring
    rw [hquad, Complex.mul_conj, Complex.mul_conj]
    simp only [map_add]
    exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

private lemma cexOpL_isUnit : IsUnit cexOpL := by
  refine ⟨⟨cexOpL, cexOpLInv, ?_, ?_⟩, rfl⟩
  · ext x i
    fin_cases i
    · simp [cexOpL_ofLp_zero, cexOpLInv_ofLp_zero, cexOpLInv_ofLp_one]; ring
    · simp [cexOpL_ofLp_one, cexOpLInv_ofLp_zero, cexOpLInv_ofLp_one]; ring
  · ext x i
    fin_cases i
    · simp [cexOpL_ofLp_zero, cexOpL_ofLp_one, cexOpLInv_ofLp_zero]; ring
    · simp [cexOpL_ofLp_zero, cexOpL_ofLp_one, cexOpLInv_ofLp_one]; ring

/-- **Counterexample to Theorem 12 (`RMOH.tex:434-445`) without `Commute K L`**: on
`U = EuclideanSpace ℂ (Fin 2)` over `(Unit, Measure.count)` with `v _ = 1`,
`F _ = span {e₀}`, `χ _ = π_{F _}`, `K = π_{F _}`, and strictly positive invertible `L` given by
the matrix `[[1, 1], [1, 2]]`, `(F, χ, v)` is a continuous $g$-atomic subspace for `K`, yet
`{(1 + L)F(w), χ_w ∘L π_{F(w)} ∘L (1 + L)^*, v(w)}` is not a continuous $g$-atomic subspace for
`K`. -/
theorem exists_not_isContinuousGAtomicSubspace_closureMap_one_add :
    ∃ (e : ℕ → ∀ _ : Unit, EuclideanSpace ℂ (Fin 2))
      (he : InnerProductSpace.IsMeasurableFiberSeq ℂ e)
      (K L : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (F : Unit → ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2)))
      (χ : ∀ _ : Unit, EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (v : Unit → ℝ),
      L.IsPositive ∧ IsUnit L ∧
        IsContinuousGAtomicSubspace he Measure.count K F χ v ∧
        ¬ IsContinuousGAtomicSubspace he Measure.count K
          (fun w ↦ closureMapClosedSubmodule (1 + L) (F w))
          (fun w ↦ (χ w) ∘L (F w : Submodule ℂ (EuclideanSpace ℂ (Fin 2))).starProjection ∘L
            (1 + L).adjoint) v := by
  let K : C2 →L[ℂ] C2 := cexSubmodule.starProjection
  let F : Unit → ClosedSubmodule ℂ C2 := fun _ ↦ cexClosedSubmodule
  let χ : ∀ _ : Unit, C2 →L[ℂ] C2 := fun _ ↦ cexSubmodule.starProjection
  let v : Unit → ℝ := fun _ ↦ 1
  refine ⟨cexFiberSeq, cexIsMeasurableFiberSeq, K, cexOpL, F, χ, v,
    cexOpL_isPositive, cexOpL_isUnit, ?_, ?_⟩
  · rw [isContinuousGAtomicSubspace_iff_isContinuousKGFusionFrame cexIsMeasurableFiberSeq]
    have hmeas : IsMeasurableGFusionFamily cexFiberSeq Measure.count F χ v := by
      refine ⟨fun _ ↦ (stronglyMeasurable_const' fun _ _ ↦ rfl).aestronglyMeasurable,
        fun _ _ ↦ (stronglyMeasurable_const' fun _ _ ↦ rfl).aestronglyMeasurable⟩
    rw [isContinuousKGFusionFrame_iff]
    refine ⟨1, 1, ?_⟩
    rw [isContinuousKGFusionFrameWithBounds_iff_integral]
    refine ⟨hmeas, zero_lt_one, le_rfl, fun f ↦ ?_⟩
    rw [cex_measure_count_unit]
    have hidem : cexSubmodule.starProjection (cexSubmodule.starProjection f) =
        cexSubmodule.starProjection f :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ f)
    refine ⟨integrable_dirac (by simp [ENNReal.mul_lt_top]), ?_, ?_⟩
    · rw [integral_dirac]
      have hK_sa : K.adjoint = K := (isSelfAdjoint_starProjection cexSubmodule).adjoint_eq
      dsimp only [v, χ, F, cexClosedSubmodule]
      simp only [one_pow, one_mul, hK_sa, hidem]
      exact le_rfl
    · rw [integral_dirac]
      dsimp only [v, χ, F, cexClosedSubmodule]
      simp only [one_pow, one_mul, hidem]
      exact pow_le_pow_left₀ (norm_nonneg _) (cexSubmodule.norm_starProjection_apply_le f) 2
  · rw [isContinuousGAtomicSubspace_iff_isContinuousKGFusionFrame cexIsMeasurableFiberSeq]
    rintro ⟨A, B, hab⟩
    let f : C2 := WithLp.toLp 2 (![-1, 2] : Fin 2 → ℂ)
    have hlow := hab.lower_le f
    rw [cex_measure_count_unit, integral_dirac] at hlow
    have h1L_adj : (1 + cexOpL).adjoint = 1 + cexOpL := by
      rw [map_add adjoint, adjoint_one, cexOpL_isPositive.isSelfAdjoint.adjoint_eq]
    have h1Lf_zero : ((1 + cexOpL).adjoint f).ofLp 0 = 0 := by
      rw [h1L_adj]
      simp [f, cexOpL_ofLp_zero]
      ring
    have hproj_zero :
        (cexClosedSubmodule : Submodule ℂ C2).starProjection ((1 + cexOpL).adjoint f) = 0 := by
      change cexSubmodule.starProjection ((1 + cexOpL).adjoint f) = 0
      rw [cex_starProjection_apply, h1Lf_zero, zero_smul]
    have hpert_zero :
        ((χ () ∘L (F () : Submodule ℂ C2).starProjection ∘L (1 + cexOpL).adjoint)
          ((closureMapClosedSubmodule (1 + cexOpL) (F ()) :
            Submodule ℂ C2).starProjection f)) = 0 := by
      change cexSubmodule.starProjection
        ((cexClosedSubmodule : Submodule ℂ C2).starProjection
          ((1 + cexOpL).adjoint
            ((closureMapClosedSubmodule (1 + cexOpL) cexClosedSubmodule :
              Submodule ℂ C2).starProjection f))) = 0
      rw [starProjection_apply_adjoint_starProjection_closureMap (1 + cexOpL)
        cexClosedSubmodule f, hproj_zero, map_zero]
    simp only [hpert_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] at hlow
    have hKf : K.adjoint f = (-1 : ℂ) • cexE0 := by
      have hK_sa : K.adjoint = K := (isSelfAdjoint_starProjection cexSubmodule).adjoint_eq
      rw [hK_sa]
      change cexSubmodule.starProjection f = (-1 : ℂ) • cexE0
      rw [cex_starProjection_apply]
      simp [f]
    have hKf_norm_sq : ‖K.adjoint f‖ ^ 2 = 1 := by
      rw [hKf, norm_smul, norm_neg, norm_one, one_mul, EuclideanSpace.norm_eq]
      simp [cexE0, Fin.sum_univ_two]
    rw [hKf_norm_sq, mul_one] at hlow
    linarith [hab.lower_pos]

end Theorem12Counterexample

end Papers.arxiv_2306_03108
