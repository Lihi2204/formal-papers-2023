module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lernik Asserian, Susan E. Luczak, I. G.
   Rosen, "A Nonparametric, Mixed Effect, Maximum Likelihood Estimator for the Distribution of
   Random Parameters in Discrete-Time Abstract Parabolic Systems with Application to the
   Transdermal Transport of Alcohol", arXiv:2304.12327 (v1), https://arxiv.org/abs/2304.12327v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2304_12327.DiscreteParabolic

import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.LaxMilgram

/-!
# Finite-Dimensional Galerkin Approximation of Abstract Parabolic Systems

Constructs finite-dimensional Galerkin approximation subspaces under assumption **C1**, the
$H$-orthogonal and antidual projections $\pi^N$, and the finite-dimensional Galerkin sampled-time
operators $(\hat{\mathbf{A}}^N(\mathbf{q}), \hat{\mathbf{B}}^N(\mathbf{q}),
\hat{\mathbf{C}}^N(\mathbf{q}))$ and discrete trajectories $(x_k^N(\mathbf{q}),
y_k^N(\mathbf{q}))$. (Céa estimates and uniform-in-parameter convergence / verification of
**A1–A3** live in `GalerkinConvergence.lean` and `ParabolicConvergence.lean`.)

## Main declarations

* `Papers.arxiv_2304_12327.ApproxSubspaces`,
  `Papers.arxiv_2304_12327.projH`,
  `Papers.arxiv_2304_12327.projInitial`,
  `Papers.arxiv_2304_12327.projAntidual`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.galerkinInputOp`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.galerkinSemigroupVOp`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.galerkinDiscreteA`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.galerkinDiscreteB`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.galerkinDiscreteB_eq_dunford_integral`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.galerkinDiscreteC`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.galerkinState`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.galerkinOutput`: finite-dimensional Galerkin
  approximation (**C1**) and subspace sampled-time system.

## Source correspondence

* Asserian, Luczak, and Rosen (2023), Section 6 (lines 498–512): Galerkin
  approximation (**C1**), projections $\pi^N$, and subspace discrete-time system.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace Interval NNReal Real

namespace Papers.arxiv_2304_12327

/-! ### Private inner-product, contour, and uniform-convergence helpers -/

section Helpers

private lemma inner_self_eq_ofReal_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x : E) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl

private lemma re_inner_self_eq_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x : E) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_ofReal_norm_sq, Complex.ofReal_re]

private lemma complex_eq_of_conjLinear_re_eq {E : Type*} [AddCommGroup E] [Module ℂ E]
    {F G : E →ₗ⋆[ℂ] ℂ} (h : ∀ ψ : E, (F ψ).re = (G ψ).re) (ψ : E) : F ψ = G ψ := by
  apply Complex.ext
  · exact h ψ
  · have hI := h (Complex.I • ψ)
    simp only [map_smulₛₗ, Complex.conj_I, smul_eq_mul, neg_mul, Complex.neg_re,
      Complex.I_mul_re, neg_neg] at hI
    exact hI

private def galerkinPivotCLM {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : GelfandTriple V H) : H →L[ℝ] Antidual V :=
  LinearMap.mkContinuous
    { toFun := G.pivot
      map_add' := fun g₁ g₂ ↦ by ext ψ; simp [inner_add_right]
      map_smul' := fun r g ↦ by
        ext ψ
        rw [RingHom.id_apply]
        change ⟪G.embed ψ, r • g⟫_ℂ = r * ⟪G.embed ψ, g⟫_ℂ
        rw [← Complex.coe_smul, inner_smul_right] }
    ‖G.embed‖
    (fun g ↦ G.norm_pivot_le g)

end Helpers

/-! ### Galerkin finite-dimensional approximation (**C1**) and subspace system -/

/-- A sequence of finite-dimensional Galerkin subspaces $V^N \le V$ satisfying the strong
$V$-approximation assumption **C1**. -/
structure ApproxSubspaces (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] where
  /-- Sequence of finite-dimensional approximating subspaces $V^N \le V$. -/
  subspace : ℕ → Submodule ℂ V
  /-- Each approximating subspace $V^N$ is finite-dimensional. -/
  [finiteDim : ∀ N : ℕ, FiniteDimensional ℂ (subspace N)]
  /-- Approximation property (**C1**): every $x \in V$ is a $V$-norm limit of elements
  $x^N \in V^N$. -/
  approx : ∀ x : V, ∃ x_seq : ℕ → V,
    (∀ N : ℕ, x_seq N ∈ subspace N) ∧ Filter.Tendsto x_seq Filter.atTop (nhds x)

instance instFiniteDimensionalApproxSubspace {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (A : ApproxSubspaces V) (N : ℕ) :
    FiniteDimensional ℂ (A.subspace N) :=
  A.finiteDim N

section GalerkinProjections

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private abbrev embedSubmodule (G : GelfandTriple V H) (U : Submodule ℂ V) : Submodule ℂ H :=
  LinearMap.range (G.embed.toLinearMap.comp U.subtype)

private noncomputable def embedSubmoduleEquiv (G : GelfandTriple V H) (U : Submodule ℂ V) :
    U ≃ₗ[ℂ] embedSubmodule G U :=
  LinearEquiv.ofInjective (G.embed.toLinearMap.comp U.subtype)
    (G.injective_embed.comp U.injective_subtype)

private instance (G : GelfandTriple V H) (U : Submodule ℂ V) [FiniteDimensional ℂ U] :
    FiniteDimensional ℂ (embedSubmodule G U) :=
  LinearEquiv.finiteDimensional (embedSubmoduleEquiv G U)

private lemma exists_norm_le_embed_of_finiteDimensional (G : GelfandTriple V H)
    (U : Submodule ℂ V) [FiniteDimensional ℂ U] :
    ∃ C_U > 0, ∀ u : U, ‖u‖ ≤ C_U * ‖G.embed (u : V)‖ := by
  let eUC : U ≃L[ℂ] embedSubmodule G U := (embedSubmoduleEquiv G U).toContinuousLinearEquiv
  refine ⟨‖eUC.symm.toContinuousLinearMap‖ + 1, by positivity, fun u ↦ ?_⟩
  have h1 : u = eUC.symm ⟨G.embed (u : V), ⟨u, rfl⟩⟩ := by
    apply (embedSubmoduleEquiv G U).injective
    exact Subtype.ext (congrArg Subtype.val
      (eUC.apply_symm_apply ⟨G.embed (u : V), ⟨u, rfl⟩⟩)).symm
  calc ‖u‖ = ‖eUC.symm ⟨G.embed (u : V), ⟨u, rfl⟩⟩‖ := congrArg norm h1
    _ ≤ ‖eUC.symm.toContinuousLinearMap‖ * ‖(⟨G.embed (u : V), ⟨u, rfl⟩⟩ :
          embedSubmodule G U)‖ := eUC.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ (‖eUC.symm.toContinuousLinearMap‖ + 1) * ‖G.embed (u : V)‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- Orthogonal projection $\pi_U : H \to U$ onto a finite-dimensional subspace $U \le V$ with
respect to the $H$-inner product $\langle \iota \cdot, \iota \cdot \rangle_H$. -/
def projH (G : GelfandTriple V H) (U : Submodule ℂ V) [FiniteDimensional ℂ U] :
    H →L[ℂ] U :=
  have : CompleteSpace (embedSubmodule G U) := FiniteDimensional.completeSpace ℂ (embedSubmodule G
    U)
  have : (embedSubmodule G U).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace (embedSubmodule G U)
  ((embedSubmoduleEquiv G U).toContinuousLinearEquiv.symm.toContinuousLinearMap).comp
    (embedSubmodule G U).orthogonalProjectionOnto

private lemma embed_projH_eq_starProjection (G : GelfandTriple V H) (U : Submodule ℂ V)
    [FiniteDimensional ℂ U] (g : H) :
    have : CompleteSpace (embedSubmodule G U) := FiniteDimensional.completeSpace ℂ (embedSubmodule G
      U)
    have : (embedSubmodule G U).HasOrthogonalProjection :=
      Submodule.HasOrthogonalProjection.ofCompleteSpace (embedSubmodule G U)
    G.embed (projH G U g : V) = (embedSubmodule G U).starProjection g := by
  dsimp only
  have : CompleteSpace (embedSubmodule G U) := FiniteDimensional.completeSpace ℂ (embedSubmodule G
    U)
  have : (embedSubmodule G U).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace (embedSubmodule G U)
  have h1 : embedSubmoduleEquiv G U (projH G U g) =
      (embedSubmodule G U).orthogonalProjectionOnto g :=
    (embedSubmoduleEquiv G U).toContinuousLinearEquiv.apply_symm_apply _
  calc G.embed (projH G U g : V)
      = ((embedSubmoduleEquiv G U (projH G U g) : embedSubmodule G U) : H) := rfl
    _ = (((embedSubmodule G U).orthogonalProjectionOnto g : embedSubmodule G U) : H) :=
        congrArg Subtype.val h1
    _ = (embedSubmodule G U).starProjection g :=
        Submodule.coe_orthogonalProjectionOnto_apply _ g

theorem inner_embed_projH (G : GelfandTriple V H) (U : Submodule ℂ V)
    [FiniteDimensional ℂ U] (g : H) (ψ : U) :
    ⟪G.embed (ψ : V), G.embed (projH G U g : V)⟫_ℂ = ⟪G.embed (ψ : V), g⟫_ℂ := by
  have : CompleteSpace (embedSubmodule G U) := FiniteDimensional.completeSpace ℂ (embedSubmodule G
    U)
  have : (embedSubmodule G U).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace (embedSubmodule G U)
  rw [embed_projH_eq_starProjection]
  have horth : ⟪g - (embedSubmodule G U).starProjection g, G.embed (ψ : V)⟫_ℂ = 0 :=
    (embedSubmodule G U).starProjection_inner_eq_zero g (G.embed (ψ : V)) ⟨ψ, rfl⟩
  have hconj : ⟪G.embed (ψ : V), g - (embedSubmodule G U).starProjection g⟫_ℂ = 0 := by
    rw [← inner_conj_symm, horth, map_zero]
  rw [inner_sub_right, sub_eq_zero] at hconj
  exact hconj.symm

theorem norm_embed_projH_le (G : GelfandTriple V H) (U : Submodule ℂ V)
    [FiniteDimensional ℂ U] (g : H) :
    ‖G.embed (projH G U g : V)‖ ≤ ‖g‖ := by
  have : CompleteSpace (embedSubmodule G U) := FiniteDimensional.completeSpace ℂ (embedSubmodule G
    U)
  have : (embedSubmodule G U).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace (embedSubmodule G U)
  rw [embed_projH_eq_starProjection]
  exact (embedSubmodule G U).norm_starProjection_apply_le g

theorem projH_embed_coe (G : GelfandTriple V H) (U : Submodule ℂ V)
    [FiniteDimensional ℂ U] (u : U) :
    projH G U (G.embed (u : V)) = u := by
  have h0 : ⟪G.embed ((projH G U (G.embed (u : V)) - u : U) : V),
      G.embed ((projH G U (G.embed (u : V)) - u : U) : V)⟫_ℂ = 0 := by
    have hsub : G.embed ((projH G U (G.embed (u : V)) - u : U) : V) =
        G.embed (projH G U (G.embed (u : V)) : V) - G.embed (u : V) := by
      rw [Submodule.coe_sub, map_sub]
    calc ⟪G.embed ((projH G U (G.embed (u : V)) - u : U) : V),
            G.embed ((projH G U (G.embed (u : V)) - u : U) : V)⟫_ℂ
        = ⟪G.embed ((projH G U (G.embed (u : V)) - u : U) : V),
            G.embed (projH G U (G.embed (u : V)) : V) - G.embed (u : V)⟫_ℂ := by nth_rw 2 [hsub]
      _ = ⟪G.embed ((projH G U (G.embed (u : V)) - u : U) : V),
            G.embed (projH G U (G.embed (u : V)) : V)⟫_ℂ -
          ⟪G.embed ((projH G U (G.embed (u : V)) - u : U) : V), G.embed (u : V)⟫_ℂ :=
          inner_sub_right _ _ _
      _ = 0 := sub_eq_zero.mpr (inner_embed_projH G U (G.embed (u : V)) _)
  have hnorm : ‖G.embed ((projH G U (G.embed (u : V)) - u : U) : V)‖ = 0 :=
    sq_eq_zero_iff.mp (by rw [← re_inner_self_eq_norm_sq, h0, Complex.zero_re])
  exact sub_eq_zero.mp (Subtype.ext (G.injective_embed
    ((norm_eq_zero.mp hnorm).trans G.embed.map_zero.symm)))

/-- Initial-condition Galerkin projection $x_0^U = \pi_U(\iota x_0) \in U$. -/
@[expose] def projInitial (G : GelfandTriple V H) (U : Submodule ℂ V) [FiniteDimensional ℂ U]
    (x₀ : V) : U :=
  projH G U (G.embed x₀)

theorem projInitial_def (G : GelfandTriple V H) (U : Submodule ℂ V) [FiniteDimensional ℂ U]
    (x₀ : V) :
    projInitial G U x₀ = projH G U (G.embed x₀) := rfl

theorem norm_embed_projInitial_sub_le (G : GelfandTriple V H) (U : Submodule ℂ V)
    [FiniteDimensional ℂ U] (x₀ : V) (ψ : U) :
    ‖G.embed (projInitial G U x₀ : V) - G.embed x₀‖ ≤ ‖G.embed‖ * ‖(ψ : V) - x₀‖ := by
  have : CompleteSpace (embedSubmodule G U) := FiniteDimensional.completeSpace ℂ (embedSubmodule G
    U)
  have : (embedSubmodule G U).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace (embedSubmodule G U)
  let p : H := (embedSubmodule G U).starProjection (G.embed x₀)
  have hp_eq : G.embed (projInitial G U x₀ : V) = p :=
    embed_projH_eq_starProjection G U (G.embed x₀)
  have horth : ⟪G.embed x₀ - p, p - G.embed (ψ : V)⟫_ℂ = 0 :=
    (embedSubmodule G U).starProjection_inner_eq_zero (G.embed x₀) (p - G.embed (ψ : V))
      (Submodule.sub_mem _ ((embedSubmodule G U).starProjection_apply_mem _) ⟨ψ, rfl⟩)
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (G.embed x₀ - p)
    (p - G.embed (ψ : V)) horth
  have hsum : (G.embed x₀ - p) + (p - G.embed (ψ : V)) = G.embed x₀ - G.embed (ψ : V) := by abel
  rw [hsum] at hpyth
  have hsq : ‖p - G.embed x₀‖ ^ 2 ≤ ‖G.embed (ψ : V) - G.embed x₀‖ ^ 2 := by
    rw [norm_sub_rev p, norm_sub_rev (G.embed (ψ : V))]
    linarith [sq_nonneg ‖p - G.embed (ψ : V)‖]
  rw [hp_eq]
  calc ‖p - G.embed x₀‖ ≤ ‖G.embed (ψ : V) - G.embed x₀‖ :=
        le_of_sq_le_sq hsq (norm_nonneg _)
    _ = ‖G.embed ((ψ : V) - x₀)‖ := by rw [map_sub]
    _ ≤ ‖G.embed‖ * ‖(ψ : V) - x₀‖ := G.embed.le_opNorm _

/-- Strong $H$-convergence $\iota(\pi^N x_0) \to \iota x_0$ under **C1**. -/
theorem tendsto_embed_projInitial (G : GelfandTriple V H) (A : ApproxSubspaces V) (x₀ : V) :
    Tendsto (fun N : ℕ ↦ G.embed (projInitial G (A.subspace N) x₀ : V))
      atTop (nhds (G.embed x₀)) := by
  obtain ⟨x_seq, hx_mem, hx_tend⟩ := A.approx x₀
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun N ↦ norm_embed_projInitial_sub_le G (A.subspace N) x₀ ⟨x_seq N, hx_mem N⟩) ?_
  simpa using (tendsto_const_nhds (x := ‖G.embed‖)).mul
    (tendsto_iff_norm_sub_tendsto_zero.mp hx_tend)

private lemma exists_unique_projAntidual (G : GelfandTriple V H) (U : Submodule ℂ V)
    [FiniteDimensional ℂ U] (f : Antidual V) :
    ∃! g : U, ∀ ψ : U, ⟪G.embed (ψ : V), G.embed (g : V)⟫_ℂ = f (ψ : V) := by
  obtain ⟨C_U, hCU, hu_norm⟩ := exists_norm_le_embed_of_finiteDimensional G U
  let _ : InnerProductSpace ℝ U := InnerProductSpace.rclikeToReal ℂ U
  let BH : U →L[ℝ] U →L[ℝ] ℝ := LinearMap.mkContinuous₂
    ({ toFun := fun g : U ↦
        ({ toFun := fun ψ : U ↦ (⟪G.embed (ψ : V), G.embed (g : V)⟫_ℂ).re
           map_add' := fun ψ₁ ψ₂ ↦ by simp only [Submodule.coe_add, map_add, inner_add_left,
             Complex.add_re]
           map_smul' := fun (r : ℝ) (ψ : U) ↦ by
            change (⟪G.embed ((r : ℂ) • (ψ : V)), G.embed (g : V)⟫_ℂ).re = _
            simp only [map_smul, inner_smul_left, smul_eq_mul, Complex.conj_ofReal,
              Complex.re_ofReal_mul, RingHom.id_apply] } : U →ₗ[ℝ] ℝ)
       map_add' := fun g₁ g₂ ↦ by
        ext ψ
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Submodule.coe_add,
          map_add, inner_add_right, Complex.add_re]
       map_smul' := fun (r : ℝ) (g : U) ↦ by
        ext ψ
        change (⟪G.embed (ψ : V), G.embed ((r : ℂ) • (g : V))⟫_ℂ).re =
          r * (⟪G.embed (ψ : V), G.embed (g : V)⟫_ℂ).re
        simp only [map_smul, inner_smul_right, Complex.re_ofReal_mul] } :
      U →ₗ[ℝ] U →ₗ[ℝ] ℝ)
    (‖G.embed‖ ^ 2)
    (fun g ψ ↦ by
      change |(⟪G.embed (ψ : V), G.embed (g : V)⟫_ℂ).re| ≤ ‖G.embed‖ ^ 2 * ‖(g : V)‖ * ‖(ψ : V)‖
      calc |(⟪G.embed (ψ : V), G.embed (g : V)⟫_ℂ).re|
          ≤ ‖⟪G.embed (ψ : V), G.embed (g : V)⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ (‖G.embed‖ * ‖(ψ : V)‖) * (‖G.embed‖ * ‖(g : V)‖) :=
            (norm_inner_le_norm _ _).trans (mul_le_mul (G.embed.le_opNorm _)
              (G.embed.le_opNorm _) (norm_nonneg _) (by positivity))
        _ = ‖G.embed‖ ^ 2 * ‖(g : V)‖ * ‖(ψ : V)‖ := by ring)
  have hBH : _root_.IsCoercive BH := ⟨(C_U ^ 2)⁻¹, by positivity, fun g ↦ by
    dsimp only [BH, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk]
    change (C_U ^ 2)⁻¹ * ‖g‖ * ‖g‖ ≤ (⟪G.embed (g : V), G.embed (g : V)⟫_ℂ).re
    rw [mul_assoc, ← sq, re_inner_self_eq_norm_sq, inv_mul_eq_div, div_le_iff₀ (by positivity)]
    calc ‖g‖ ^ 2 ≤ (C_U * ‖G.embed (g : V)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg g) (hu_norm g) 2
      _ = ‖G.embed (g : V)‖ ^ 2 * C_U ^ 2 := by ring⟩
  let ℓ : StrongDual ℝ U := LinearMap.mkContinuous
    ({ toFun := fun ψ : U ↦ (f (ψ : V)).re
       map_add' := fun ψ₁ ψ₂ ↦ by simp only [Submodule.coe_add, map_add, Complex.add_re]
       map_smul' := fun (r : ℝ) (ψ : U) ↦ by
        change (f ((r : ℂ) • (ψ : V))).re = _
        simp only [map_smulₛₗ, Complex.conj_ofReal, smul_eq_mul, Complex.re_ofReal_mul,
          RingHom.id_apply] } : U →ₗ[ℝ] ℝ)
    ‖f‖
    (fun ψ ↦ by
      change |(f (ψ : V)).re| ≤ ‖f‖ * ‖(ψ : V)‖
      exact (Complex.abs_re_le_norm _).trans (f.le_opNorm _))
  obtain ⟨g, hg, huniq⟩ := hBH.existsUnique_forall_eq ℓ
  refine ⟨g, fun ψ ↦ ?_, fun g' hg' ↦ huniq g' fun ψ ↦ ?_⟩
  · exact complex_eq_of_conjLinear_re_eq
      (F := { toFun := fun φ : U ↦ ⟪G.embed (φ : V), G.embed (g : V)⟫_ℂ
              map_add' := fun φ₁ φ₂ ↦ by simp only [Submodule.coe_add, map_add, inner_add_left]
              map_smul' := fun c φ ↦ by
                simp only [Submodule.coe_smul, map_smul, inner_smul_left, smul_eq_mul] })
      (G := { toFun := fun φ : U ↦ f (φ : V)
              map_add' := fun φ₁ φ₂ ↦ by simp only [Submodule.coe_add, map_add]
              map_smul' := fun c φ ↦ by simp only [Submodule.coe_smul, map_smulₛₗ] })
      (fun φ ↦ hg φ) ψ
  · change (⟪G.embed (ψ : V), G.embed (g' : V)⟫_ℂ).re = (f (ψ : V)).re
    rw [hg' ψ]

/-- Natural extension $\pi_U^* : V^* \to U$ of the $H$-orthogonal projection $\pi_U : H \to U$ to
$V^*$, characterized by $\langle \iota \psi, \iota (\pi_U^* f) \rangle_H = f(\psi)$ for all
$\psi \in U$. -/
def projAntidual (G : GelfandTriple V H) (U : Submodule ℂ V) [FiniteDimensional ℂ U] :
    Antidual V →L[ℝ] U :=
  let sol : Antidual V → U := fun f ↦ (exists_unique_projAntidual G U f).choose
  let hsol : ∀ f : Antidual V, ∀ ψ : U, ⟪G.embed (ψ : V), G.embed (sol f : V)⟫_ℂ = f (ψ : V) :=
    fun f ↦ (exists_unique_projAntidual G U f).choose_spec.1
  let huniq : ∀ (f : Antidual V) (g' : U),
      (∀ ψ : U, ⟪G.embed (ψ : V), G.embed (g' : V)⟫_ℂ = f (ψ : V)) → g' = sol f := fun f ↦
    (exists_unique_projAntidual G U f).choose_spec.2
  let C_U : ℝ := (exists_norm_le_embed_of_finiteDimensional G U).choose
  LinearMap.mkContinuous
    { toFun := sol
      map_add' := fun f₁ f₂ ↦ (huniq (f₁ + f₂) (sol f₁ + sol f₂) fun ψ ↦ by
        rw [Submodule.coe_add, map_add, inner_add_right, add_apply, hsol f₁ ψ, hsol f₂ ψ]).symm
      map_smul' := fun r f ↦ (huniq (r • f) (r • sol f) fun ψ ↦ by
        have hcoe : ((r • sol f : U) : V) = (r : ℂ) • (sol f : V) := rfl
        rw [hcoe, map_smul, inner_smul_right, smul_apply,
          Complex.real_smul, hsol f ψ]).symm }
    (C_U ^ 2)
    (fun f ↦ by
      obtain ⟨hCU, hu_norm⟩ := (exists_norm_le_embed_of_finiteDimensional G U).choose_spec
      have hemb_sq : ‖G.embed (sol f : V)‖ ^ 2 ≤ ‖f‖ * ‖sol f‖ := by
        calc ‖G.embed (sol f : V)‖ ^ 2 = (⟪G.embed (sol f : V), G.embed (sol f : V)⟫_ℂ).re :=
              (re_inner_self_eq_norm_sq _).symm
          _ = (f (sol f : V)).re := by rw [hsol f (sol f)]
          _ ≤ ‖f (sol f : V)‖ := Complex.re_le_norm _
          _ ≤ ‖f‖ * ‖(sol f : V)‖ := f.le_opNorm _
      have hemb_le : ‖G.embed (sol f : V)‖ ≤ C_U * ‖f‖ := by
        rcases eq_or_lt_of_le (norm_nonneg (G.embed (sol f : V))) with h0 | hpos
        · rw [← h0]; positivity
        · have h1 : ‖G.embed (sol f : V)‖ ^ 2 ≤ (C_U * ‖f‖) * ‖G.embed (sol f : V)‖ :=
            hemb_sq.trans ((mul_le_mul_of_nonneg_left (hu_norm (sol f)) (norm_nonneg f)).trans_eq
              (by ring))
          nlinarith
      calc ‖sol f‖ ≤ C_U * ‖G.embed (sol f : V)‖ := hu_norm (sol f)
        _ ≤ C_U * (C_U * ‖f‖) := mul_le_mul_of_nonneg_left hemb_le hCU.le
        _ = C_U ^ 2 * ‖f‖ := by ring)

theorem projAntidual_spec (G : GelfandTriple V H) (U : Submodule ℂ V) [FiniteDimensional ℂ U]
    (f : Antidual V) (ψ : U) :
    ⟪G.embed (ψ : V), G.embed (projAntidual G U f : V)⟫_ℂ = f (ψ : V) :=
  (exists_unique_projAntidual G U f).choose_spec.1 ψ

theorem projAntidual_pivot (G : GelfandTriple V H) (U : Submodule ℂ V) [FiniteDimensional ℂ U]
    (g : H) :
    projAntidual G U (G.pivot g) = projH G U g := by
  refine ((exists_unique_projAntidual G U (G.pivot g)).choose_spec.2 (projH G U g) fun ψ ↦ ?_).symm
  rw [inner_embed_projH]; rfl

end GalerkinProjections

namespace ParabolicFormFamily

variable {Q : Type*} [MetricSpace Q]
  {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : GelfandTriple V H} {ν : ℕ}

/-- Galerkin projected input operator $\mathbf{B}_U(\mathbf{q}) = \pi_U^* \mathbf{B}(\mathbf{q}) :
\mathbb{R}^\nu \to U$. -/
@[expose] def galerkinInputOp (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (U : Submodule ℂ V) [FiniteDimensional ℂ U] : (Fin ν → ℝ) →L[ℝ] U :=
  (projAntidual G U).comp (P.inputOp q)

theorem galerkinInputOp_def (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (U : Submodule ℂ V) [FiniteDimensional ℂ U] :
    P.galerkinInputOp q U = (projAntidual G U).comp (P.inputOp q) := rfl

@[simp, grind =]
theorem galerkinInputOp_apply (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (U : Submodule ℂ V) [FiniteDimensional ℂ U] (u : Fin ν → ℝ) :
    P.galerkinInputOp q U u = projAntidual G U (P.inputOp q u) := rfl

/-- Unshifted Galerkin analytic semigroup $e^{t \mathbf{A}^U(\mathbf{q})} : U \to U$ for $t \ge 0$
on a complete subspace $U \le V$. -/
def galerkinSemigroupVOp (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (U : Submodule ℂ V) [CompleteSpace U] (t : ℝ) : U →L[ℝ] U :=
  by classical
  exact if 0 < t then
    Real.exp (P.shiftConst * t) •
      (P.subspaceSemigroup q U t).comp
        ((galerkinPivotCLM G).comp ((G.embed.comp U.subtypeL).restrictScalars ℝ))
  else ContinuousLinearMap.id ℝ U

theorem galerkinSemigroupVOp_zero (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (U : Submodule ℂ V) [CompleteSpace U] :
    P.galerkinSemigroupVOp q U 0 = ContinuousLinearMap.id ℝ U := by
  classical
  have h : P.galerkinSemigroupVOp q U 0 = ContinuousLinearMap.id ℝ U := by
    dsimp only [galerkinSemigroupVOp]
    exact ite_eq_right (lt_irrefl 0)
  exact h

theorem galerkinSemigroupVOp_of_pos (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (U : Submodule ℂ V) [CompleteSpace U] {t : ℝ} (ht : 0 < t) (v : U) :
    P.galerkinSemigroupVOp q U t v =
      Real.exp (P.shiftConst * t) • P.subspaceSemigroup q U t (G.pivot (G.embed (v : V))) := by
  classical
  have h : P.galerkinSemigroupVOp q U t v =
      Real.exp (P.shiftConst * t) • P.subspaceSemigroup q U t (G.pivot (G.embed (v : V))) := by
    dsimp only [galerkinSemigroupVOp]
    rw [ite_eq_left ht]
    rfl
  exact h

/-- Uniform-in-$\mathbf{q}$ and uniform-in-$U$ operator-norm bound for
$e^{s\mathbf{A}^U(\mathbf{q})}$ for $s > 0$. -/
theorem exists_norm_galerkinSemigroupVOp_le (P : ParabolicFormFamily Q V H G ν) :
    ∃ C_gal > 0, ∀ (q : Q) (U : Submodule ℂ V) [CompleteSpace U] {s : ℝ}, 0 < s →
      ‖P.galerkinSemigroupVOp q U s‖ ≤
        C_gal * Real.exp (P.shiftConst * s) * s ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨_, _, C_HV, _, _, hCHV, hbounds⟩ := P.exists_uniform_subspaceSemigroup_bounds
  refine ⟨C_HV * (‖G.embed‖ + 1), by positivity, fun q U _ s hs ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [P.galerkinSemigroupVOp_of_pos q U hs, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
    ← Submodule.norm_coe]
  calc Real.exp (P.shiftConst * s) *
        ‖(P.subspaceSemigroup q U s (G.pivot (G.embed (v : V))) : V)‖
      ≤ Real.exp (P.shiftConst * s) *
          (C_HV * s ^ (-(1 / 2 : ℝ)) * ‖G.embed (v : V)‖) :=
        mul_le_mul_of_nonneg_left ((hbounds q U hs).2.2 _) (Real.exp_nonneg _)
    _ ≤ Real.exp (P.shiftConst * s) *
          (C_HV * s ^ (-(1 / 2 : ℝ)) * (‖G.embed‖ * ‖(v : V)‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (G.embed.le_opNorm _) (by positivity))
          (Real.exp_nonneg _)
    _ ≤ C_HV * (‖G.embed‖ + 1) * Real.exp (P.shiftConst * s) *
          s ^ (-(1 / 2 : ℝ)) * ‖v‖ := by
        rw [Submodule.norm_coe]
        have hpos : 0 ≤ Real.exp (P.shiftConst * s) * C_HV * s ^ (-(1 / 2 : ℝ)) * ‖v‖ := by
          positivity
        nlinarith

/-- Sampled-time Galerkin state transition operator
$\hat{\mathbf{A}}^U(\mathbf{q}) = e^{\mathbf{A}^U(\mathbf{q})\tau} : U \to U$. -/
@[expose] def galerkinDiscreteA (P : ParabolicFormFamily Q V H G ν) (q : Q) (τ : ℝ)
    (U : Submodule ℂ V) [CompleteSpace U] : U →L[ℝ] U :=
  P.galerkinSemigroupVOp q U τ

theorem galerkinDiscreteA_def (P : ParabolicFormFamily Q V H G ν) (q : Q) (τ : ℝ)
    (U : Submodule ℂ V) [CompleteSpace U] :
    P.galerkinDiscreteA q τ U = P.galerkinSemigroupVOp q U τ := rfl

@[simp, grind =]
theorem galerkinDiscreteA_apply (P : ParabolicFormFamily Q V H G ν) (q : Q) (τ : ℝ)
    (U : Submodule ℂ V) [CompleteSpace U] (v : U) :
    P.galerkinDiscreteA q τ U v = P.galerkinSemigroupVOp q U τ v := rfl

/-- Uniform-in-$\mathbf{q}$ and uniform-in-$U$ operator-norm bound for
$\hat{\mathbf{A}}^U(\mathbf{q})$ at fixed $\tau > 0$. -/
theorem exists_norm_galerkinDiscreteA_le (P : ParabolicFormFamily Q V H G ν)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ M_A > 0, ∀ (q : Q) (U : Submodule ℂ V) [CompleteSpace U],
      ‖P.galerkinDiscreteA q τ U‖ ≤ M_A := by
  obtain ⟨C_gal, hC, hbound⟩ := P.exists_norm_galerkinSemigroupVOp_le
  refine ⟨C_gal * Real.exp (P.shiftConst * τ) * τ ^ (-(1 / 2 : ℝ)), by positivity,
    fun q U _ ↦ hbound q U hτ⟩

private lemma intervalIntegrable_galerkinSemigroupVOp_apply (P : ParabolicFormFamily Q V H G ν)
    (q : Q) (U : Submodule ℂ V) [CompleteSpace U] {τ : ℝ} (hτ : 0 < τ) (v : U) :
    IntervalIntegrable (fun s : ℝ ↦ P.galerkinSemigroupVOp q U s v) volume 0 τ := by
  refine (P.intervalIntegrable_exp_smul_subspaceSemigroup_pivot q U hτ
    (G.embed (v : V))).congr fun s hs ↦ ?_
  rw [Set.uIoc_of_le hτ.le] at hs
  rw [P.galerkinSemigroupVOp_of_pos q U hs.1]

/-- Bounded linear Bochner integral operator
$v \mapsto \int_0^\tau e^{s \mathbf{A}^U(\mathbf{q})} v \, \mathrm{d}s$ on $U$. -/
@[expose] def galerkinIntegralSemigroupVOp (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (U : Submodule ℂ V) [CompleteSpace U] (τ : ℝ) : U →L[ℝ] U :=
  by classical
  exact if hτ : 0 < τ then
    let C_HV : ℝ := P.exists_uniform_subspaceSemigroup_bounds.choose_spec.choose_spec.choose
    let C : ℝ := C_HV * ‖G.embed‖ * Real.exp (P.shiftConst * τ) * (2 * τ ^ (1 / 2 : ℝ))
    LinearMap.mkContinuous
      { toFun := fun v ↦ ∫ s in (0 : ℝ)..τ, P.galerkinSemigroupVOp q U s v
        map_add' := fun v₁ v₂ ↦ by
          simp_rw [map_add]
          exact intervalIntegral.integral_add
            (P.intervalIntegrable_galerkinSemigroupVOp_apply q U hτ v₁)
            (P.intervalIntegrable_galerkinSemigroupVOp_apply q U hτ v₂)
        map_smul' := fun r v ↦ by
          simp_rw [map_smul, RingHom.id_apply]
          exact intervalIntegral.integral_smul r _ }
      C
      (fun v ↦ by
        obtain ⟨_, _, hCHV, hbounds⟩ :=
          P.exists_uniform_subspaceSemigroup_bounds.choose_spec.choose_spec.choose_spec
        have hint_rpow : IntervalIntegrable (fun s : ℝ ↦
            (C_HV * ‖G.embed‖ * Real.exp (P.shiftConst * τ) * ‖v‖) *
              s ^ (-(1 / 2 : ℝ))) volume 0 τ :=
          (intervalIntegral.intervalIntegrable_rpow'
            (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).const_mul _
        have hle : ‖∫ s in (0 : ℝ)..τ, P.galerkinSemigroupVOp q U s v‖ ≤
            ∫ s in (0 : ℝ)..τ,
              (C_HV * ‖G.embed‖ * Real.exp (P.shiftConst * τ) * ‖v‖) *
                s ^ (-(1 / 2 : ℝ)) := by
          refine intervalIntegral.norm_integral_le_of_norm_le hτ.le ?_ hint_rpow
          filter_upwards with s hs
          rw [P.galerkinSemigroupVOp_of_pos q U hs.1, norm_smul,
            Real.norm_of_nonneg (Real.exp_nonneg _), ← Submodule.norm_coe]
          calc Real.exp (P.shiftConst * s) *
                ‖(P.subspaceSemigroup q U s (G.pivot (G.embed (v : V))) : V)‖
              ≤ Real.exp (P.shiftConst * s) *
                  (C_HV * s ^ (-(1 / 2 : ℝ)) * ‖G.embed (v : V)‖) :=
                mul_le_mul_of_nonneg_left ((hbounds q U hs.1).2.2 _) (Real.exp_nonneg _)
            _ ≤ Real.exp (P.shiftConst * τ) *
                  (C_HV * s ^ (-(1 / 2 : ℝ)) * (‖G.embed‖ * ‖(v : V)‖)) :=
                mul_le_mul
                  (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 P.shiftConst_pos.le))
                  (mul_le_mul_of_nonneg_left (G.embed.le_opNorm _)
                    (mul_nonneg hCHV.le (Real.rpow_nonneg hs.1.le _)))
                  (mul_nonneg (mul_nonneg hCHV.le (Real.rpow_nonneg hs.1.le _)) (norm_nonneg _))
                  (Real.exp_nonneg _)
            _ = (C_HV * ‖G.embed‖ * Real.exp (P.shiftConst * τ) * ‖v‖) *
                  s ^ (-(1 / 2 : ℝ)) := by
                rw [Submodule.norm_coe]; ring
        rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))] at hle
        rw [Real.zero_rpow (by norm_num : -(1 / 2 : ℝ) + 1 ≠ 0), sub_zero] at hle
        have hnum : (-(1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) := by norm_num
        rw [hnum] at hle
        refine hle.trans_eq ?_
        dsimp only [C]; ring)
  else 0

theorem galerkinIntegralSemigroupVOp_apply_of_pos (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (U : Submodule ℂ V) [CompleteSpace U] {τ : ℝ} (hτ : 0 < τ) (v : U) :
    P.galerkinIntegralSemigroupVOp q U τ v = ∫ s in (0 : ℝ)..τ, P.galerkinSemigroupVOp q U s v := by
  classical
  have h : P.galerkinIntegralSemigroupVOp q U τ v =
      ∫ s in (0 : ℝ)..τ, P.galerkinSemigroupVOp q U s v := by
    dsimp only [galerkinIntegralSemigroupVOp]
    rw [dite_eq_left hτ]
    rfl
  exact h

/-- Sampled-time Galerkin input operator $\hat{\mathbf{B}}^U(\mathbf{q}) : \mathbb{R}^\nu \to U$. -/
@[expose] def galerkinDiscreteB (P : ParabolicFormFamily Q V H G ν) (q : Q) (τ : ℝ)
    (U : Submodule ℂ V) [CompleteSpace U] : (Fin ν → ℝ) →L[ℝ] U :=
  ((P.galerkinSemigroupVOp q U τ - ContinuousLinearMap.id ℝ U) -
    P.shiftConst • P.galerkinIntegralSemigroupVOp q U τ).comp
      ((P.subspaceZeroResolvent q U).comp (P.inputOp q))

theorem galerkinDiscreteB_def (P : ParabolicFormFamily Q V H G ν) (q : Q) (τ : ℝ)
    (U : Submodule ℂ V) [CompleteSpace U] :
    P.galerkinDiscreteB q τ U =
      ((P.galerkinSemigroupVOp q U τ - ContinuousLinearMap.id ℝ U) -
        P.shiftConst • P.galerkinIntegralSemigroupVOp q U τ).comp
          ((P.subspaceZeroResolvent q U).comp (P.inputOp q)) := rfl

theorem galerkinDiscreteB_apply_of_pos (P : ParabolicFormFamily Q V H G ν) (q : Q)
    {τ : ℝ} (hτ : 0 < τ) (U : Submodule ℂ V) [CompleteSpace U] (u : Fin ν → ℝ) :
    P.galerkinDiscreteB q τ U u =
      let w := P.subspaceZeroResolvent q U (P.inputOp q u)
      P.galerkinSemigroupVOp q U τ w - w -
        P.shiftConst • ∫ s in (0 : ℝ)..τ, P.galerkinSemigroupVOp q U s w := by
  simp only [galerkinDiscreteB, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.id_apply, smul_apply,
    P.galerkinIntegralSemigroupVOp_apply_of_pos q U hτ]

/-- On every finite-dimensional subspace $U \le V$, the Duhamel integration-by-parts operator
$\hat{\mathbf{B}}^U(\mathbf{q}) u$ equals the Bochner integral
$\int_0^\tau e^{s \mathbf{A}^U(\mathbf{q})} \mathbf{B}_U(\mathbf{q}) u \, \mathrm{d}s$. -/
theorem galerkinDiscreteB_eq_dunford_integral (P : ParabolicFormFamily Q V H G ν) (q : Q)
    {τ : ℝ} (hτ : 0 < τ) (U : Submodule ℂ V) [FiniteDimensional ℂ U] (u : Fin ν → ℝ) :
    P.galerkinDiscreteB q τ U u =
      ∫ s in (0 : ℝ)..τ, P.galerkinSemigroupVOp q U s (P.galerkinInputOp q U u) := by
  let A_U := P.subspacePartOp q U
  let γ : ℝ := P.rayAngle
  let w : U := P.subspaceZeroResolvent q U (P.inputOp q u)
  let b : U := P.galerkinInputOp q U u
  have hneg1 : (-1 : ℂ) ∉ Complex.closedSector P.sectorAngle := by
    rw [Complex.mem_closedSector_iff, not_or, not_le]
    refine ⟨neg_ne_zero.mpr one_ne_zero, ?_⟩
    rw [Complex.arg_neg_one, abs_of_pos Real.pi_pos]
    linarith [P.sectorAngle_lt_pi_div_two, Real.pi_pos]
  have hw_res : w = P.subspaceHResolvent q hneg1 U ((-1 : ℂ) • w + b) := by
    rw [P.subspaceHResolvent_apply]
    refine P.subspaceResolvent_unique q hneg1 U _ w fun ψ ↦ ?_
    have h0 := P.subspaceZeroResolvent_spec q U (P.inputOp q u) ψ
    have hb := projAntidual_spec G U (P.inputOp q u) ψ
    rw [GelfandTriple.pivot_apply, Submodule.coe_add, Submodule.coe_smul, map_add, map_smul,
      inner_add_right, inner_smul_right]
    dsimp only [w, b, galerkinInputOp_apply]
    rw [hb]
    linear_combination h0
  have hw_mem : w ∈ A_U.domain :=
    hw_res ▸ (P.subspacePartOp_isResolventAt q hneg1 U).mem_domain ((-1 : ℂ) • w + b)
  have hAw : A_U ⟨w, hw_mem⟩ = -b := by
    have hres := (P.subspacePartOp_isResolventAt q hneg1 U).smul_sub_apply ((-1 : ℂ) • w + b)
    have hsub : A_U ⟨P.subspaceHResolvent q hneg1 U ((-1 : ℂ) • w + b),
        (P.subspacePartOp_isResolventAt q hneg1 U).mem_domain ((-1 : ℂ) • w + b)⟩ =
        A_U ⟨w, hw_mem⟩ := congrArg A_U (Subtype.ext hw_res.symm)
    rw [hsub, ← hw_res] at hres
    have hneg : -A_U ⟨w, hw_mem⟩ = b := by
      have h1 := congrArg (fun x ↦ x - (-1 : ℂ) • w) hres
      simpa only [sub_sub_cancel_left, add_sub_cancel_left] using h1
    rw [← neg_neg (A_U ⟨w, hw_mem⟩), hneg]
  have hsem_eq : ∀ {s : ℝ}, 0 < s → ∀ x : U,
      P.galerkinSemigroupVOp q U s x =
        Real.exp (P.shiftConst * s) • A_U.dunfordSemigroupOp γ (s : ℂ) x :=
    fun hs x ↦ by
      rw [P.galerkinSemigroupVOp_of_pos q U hs, P.subspaceSemigroup_eq_dunfordOp q U hs x]
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) τ,
      HasDerivAt (fun r : ℝ ↦ P.galerkinSemigroupVOp q U r w)
        (P.shiftConst • P.galerkinSemigroupVOp q U s w + P.galerkinSemigroupVOp q U s b) s := by
    intro s hs
    have hsec : (s : ℂ) ∈ Complex.openSector (Real.pi / 2 - γ) :=
      Complex.ofReal_mem_openSector hs.1 (by linarith [P.rayAngle_lt_pi_div_two])
    have hd_c : HasDerivAt (A_U.dunfordSemigroupOp γ)
        (deriv (A_U.dunfordSemigroupOp γ) (s : ℂ)) (s : ℂ) :=
      (LinearPMap.hasDerivAt_dunfordSemigroupOp (P.isSectorialOfAngle_subspacePartOp q U)
        P.sectorAngle_lt_rayAngle P.rayAngle_lt_pi_div_two hsec).differentiableAt.hasDerivAt
    have hd_op : HasDerivAt (fun r : ℝ ↦ A_U.dunfordSemigroupOp γ (r : ℂ))
        (deriv (A_U.dunfordSemigroupOp γ) (s : ℂ)) s := by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] using
        hd_c.scomp s Complex.ofRealCLM.hasDerivAt
    have hd_w : HasDerivAt (fun r : ℝ ↦ A_U.dunfordSemigroupOp γ (r : ℂ) w)
        (A_U.dunfordSemigroupOp γ (s : ℂ) b) s := by
      have h1 := ((ContinuousLinearMap.apply ℂ U w).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
        s hd_op
      have heval : (deriv (A_U.dunfordSemigroupOp γ) (s : ℂ)) w =
          A_U.dunfordSemigroupOp γ (s : ℂ) b := by
        rw [LinearPMap.deriv_dunfordSemigroupOp_apply_of_mem_domain
          (P.isSectorialOfAngle_subspacePartOp q U) P.sectorAngle_lt_rayAngle
          P.rayAngle_lt_pi_div_two hsec ⟨w, hw_mem⟩, hAw, map_neg, neg_neg]
      change HasDerivAt (fun r : ℝ ↦ A_U.dunfordSemigroupOp γ (r : ℂ) w)
        ((deriv (A_U.dunfordSemigroupOp γ) (s : ℂ)) w) s at h1
      rwa [heval] at h1
    have hexp_d : HasDerivAt (fun r : ℝ ↦ Real.exp (P.shiftConst * r))
        (Real.exp (P.shiftConst * s) * P.shiftConst) s := by
      have h1 := (Real.hasDerivAt_exp (P.shiftConst * s)).comp s
        ((hasDerivAt_id s).const_mul P.shiftConst)
      simpa only [Function.comp_def, id_eq, mul_one] using h1
    have hprod := hexp_d.smul hd_w
    have hnhds : Set.Ioi (0 : ℝ) ∈ 𝓝 s := isOpen_Ioi.mem_nhds hs.1
    refine (hprod.congr_of_eventuallyEq (eventually_of_mem hnhds fun r hr ↦
      hsem_eq hr w)).congr_deriv ?_
    rw [hsem_eq hs.1 w, hsem_eq hs.1 b, smul_smul, mul_comm (Real.exp _) P.shiftConst,
      ← smul_smul, add_comm]
  have ha_tend : Tendsto (fun s : ℝ ↦ P.galerkinSemigroupVOp q U s w) (𝓝[>] 0) (𝓝 w) := by
    have hlim : Tendsto (fun s : ℝ ↦ Real.exp (P.shiftConst * s) •
        A_U.dunfordSemigroupOp γ (s : ℂ) w) (𝓝[>] 0) (𝓝 (Real.exp (P.shiftConst * 0) • w)) :=
      ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).smul
      (LinearPMap.tendsto_dunfordSemigroupOp_apply (P.isSectorialOfAngle_subspacePartOp q U)
        P.sectorAngle_lt_rayAngle P.rayAngle_lt_pi_div_two w)
    simp only [mul_zero, Real.exp_zero, one_smul] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    exact (hsem_eq hs w).symm
  have hb_tend : Tendsto (fun s : ℝ ↦ P.galerkinSemigroupVOp q U s w) (𝓝[<] τ)
      (𝓝 (P.galerkinSemigroupVOp q U τ w)) := by
    have hsec : (τ : ℂ) ∈ Complex.openSector (Real.pi / 2 - γ) :=
      Complex.ofReal_mem_openSector hτ (by linarith [P.rayAngle_lt_pi_div_two])
    have hcont : ContinuousAt (fun r : ℝ ↦ Real.exp (P.shiftConst * r) •
        A_U.dunfordSemigroupOp γ (r : ℂ) w) τ :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt).smul
        (((ContinuousLinearMap.apply ℂ U w).continuous.continuousAt).comp
          (((LinearPMap.hasDerivAt_dunfordSemigroupOp (P.isSectorialOfAngle_subspacePartOp q U)
            P.sectorAngle_lt_rayAngle P.rayAngle_lt_pi_div_two hsec).continuousAt).comp
            Complex.continuous_ofReal.continuousAt))
    rw [hsem_eq hτ w]
    refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hτ)] with s (hs : 0 < s)
    exact (hsem_eq hs w).symm
  have hint_w := P.intervalIntegrable_galerkinSemigroupVOp_apply q U hτ w
  have hint_b := P.intervalIntegrable_galerkinSemigroupVOp_apply q U hτ b
  have hint_sw : IntervalIntegrable (fun s : ℝ ↦ P.shiftConst • P.galerkinSemigroupVOp q U s w)
      volume 0 τ := hint_w.smul P.shiftConst
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hτ hderiv
    (hint_sw.add hint_b) ha_tend hb_tend
  rw [intervalIntegral.integral_add hint_sw hint_b,
    intervalIntegral.integral_smul] at hftc
  rw [P.galerkinDiscreteB_apply_of_pos q hτ U u]
  dsimp only [w, b] at hftc ⊢
  exact sub_eq_iff_eq_add'.mpr hftc.symm

/-- Sampled-time Galerkin output operator $\hat{\mathbf{C}}^U(\mathbf{q}) : U \to \mathbb{R}$. -/
@[expose] def galerkinDiscreteC (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (U : Submodule ℂ V) : U →L[ℝ] ℝ :=
  (P.outputOp q).comp (U.subtypeL.restrictScalars ℝ)

theorem galerkinDiscreteC_def (P : ParabolicFormFamily Q V H G ν) (q : Q) (U : Submodule ℂ V) :
    P.galerkinDiscreteC q U = (P.outputOp q).comp (U.subtypeL.restrictScalars ℝ) := rfl

@[simp, grind =]
theorem galerkinDiscreteC_apply (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (U : Submodule ℂ V) (v : U) :
    P.galerkinDiscreteC q U v = P.outputOp q (v : V) := rfl

/-- Sampled-time Galerkin discrete state trajectory $x_k^U(\mathbf{q}) \in U$:
$x_0^U(\mathbf{q}) = \pi_U(\iota x_0)$ and
$x_{k+1}^U(\mathbf{q}) = \hat{\mathbf{A}}^U(\mathbf{q}) x_k^U(\mathbf{q}) +
\hat{\mathbf{B}}^U(\mathbf{q}) u_k$. -/
@[expose] def galerkinState (P : ParabolicFormFamily Q V H G ν) (q : Q) (τ : ℝ)
    (U : Submodule ℂ V) [FiniteDimensional ℂ U] (x₀ : V) (u : ℕ → Fin ν → ℝ) : ℕ → U
  | 0 => projInitial G U x₀
  | k + 1 =>
    P.galerkinDiscreteA q τ U (P.galerkinState q τ U x₀ u k) +
      P.galerkinDiscreteB q τ U (u k)

@[simp, grind =]
theorem galerkinState_zero (P : ParabolicFormFamily Q V H G ν) (q : Q) (τ : ℝ)
    (U : Submodule ℂ V) [FiniteDimensional ℂ U] (x₀ : V) (u : ℕ → Fin ν → ℝ) :
    P.galerkinState q τ U x₀ u 0 = projInitial G U x₀ := rfl

@[simp, grind =]
theorem galerkinState_succ (P : ParabolicFormFamily Q V H G ν) (q : Q) (τ : ℝ)
    (U : Submodule ℂ V) [FiniteDimensional ℂ U] (x₀ : V) (u : ℕ → Fin ν → ℝ) (k : ℕ) :
    P.galerkinState q τ U x₀ u (k + 1) =
      P.galerkinDiscreteA q τ U (P.galerkinState q τ U x₀ u k) +
        P.galerkinDiscreteB q τ U (u k) := rfl

/-- Sampled-time Galerkin discrete output $y_k^U(\mathbf{q}) =
\hat{\mathbf{C}}^U(\mathbf{q}) x_k^U(\mathbf{q}) \in \mathbb{R}$. -/
@[expose] def galerkinOutput (P : ParabolicFormFamily Q V H G ν) (q : Q) (τ : ℝ)
    (U : Submodule ℂ V) [FiniteDimensional ℂ U] (x₀ : V) (u : ℕ → Fin ν → ℝ) (k : ℕ) : ℝ :=
  P.galerkinDiscreteC q U (P.galerkinState q τ U x₀ u k)

theorem galerkinOutput_def (P : ParabolicFormFamily Q V H G ν) (q : Q) (τ : ℝ)
    (U : Submodule ℂ V) [FiniteDimensional ℂ U] (x₀ : V) (u : ℕ → Fin ν → ℝ) (k : ℕ) :
    P.galerkinOutput q τ U x₀ u k = P.galerkinDiscreteC q U (P.galerkinState q τ U x₀ u k) := rfl

end ParabolicFormFamily

end Papers.arxiv_2304_12327
