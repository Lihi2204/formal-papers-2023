module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Winfried Lohmiller, Philipp Gassert,
   Jean-Jacques Slotine, "MinMax Networks", arXiv:2306.09253 (v1),
   https://arxiv.org/abs/2306.09253v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09253.ConstrainedContraction
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Counterexamples for Discrete-Time Constrained Contraction Theory

This module collects sharp counterexamples illustrating the necessity of the hypotheses in
Theorem 1 from Section 2 of Lohmiller, Gassert,
and Slotine, "MinMax Networks" (`arXiv:2306.09253v1`), proved unconditionally under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2306_09253.nonisotropic_metric_euclidean_step_expansion_counterexample`: shows
  that for a non-isotropic positive-definite metric ${\bf M} = \mathrm{diag}(1, 100)$, Euclidean
  constrained updates `IsConstrainedStep` can strictly expand the ${\bf M}$-distance even when
  the dynamics are globally contractive.
- `Papers.arxiv_2306_09253.state_dependent_metric_constrained_expansion_counterexample`: shows
  that for smooth state-dependent metrics ${\bf M}({\bf x})$, metric-orthogonal constrained
  updates can strictly expand the geodesic $M$-length when a constraint becomes active.
- `Papers.arxiv_2306_09253.discrete_constrained_lower_bound_fails_under_active_constraint`:
  shows that even in 1D with ${\bf M} = {\bf I}$ and two-sided `IsTangentMetricContracting`,
  active constraints can collapse distinct trajectories and violate Theorem 1's lower bound
  $\sigma_{\min}^k$.
-/

public section

namespace Papers.arxiv_2306_09253

open scoped RealInnerProductSpace Matrix

section Counterexamples

/-- Concrete counterexample showing that with a non-isotropic positive-definite metric
${\bf M} = \mathrm{diag}(1, 100)$, globally contractive affine dynamics
${\bf f}({\bf x}) = \frac{1}{2} {\bf x} + (1, 0)$ ($\sigma_{\max} = \frac{1}{2}$), and Euclidean
constrained updates `IsConstrainedStep` (`x₁ 0 = (0, 0) ↦ (1/2, -1/2)`,
`x₂ 0 = (-2, 0) ↦ (0, 0)`), the ${\bf M}$-distance strictly expands from `2` to `√25.25`,
demonstrating that metric-orthogonal updates `IsMetricConstrainedStep` are required. -/
theorem nonisotropic_metric_euclidean_step_expansion_counterexample :
    ∃ (M : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
      (f : EuclideanSpace ℝ (Fin 2) → ℕ → EuclideanSpace ℝ (Fin 2))
      (g : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 2)) (h : ℕ → Fin 1 → ℝ)
      (x₁₀ x₂₀ x₁₁ x₂₁ : EuclideanSpace ℝ (Fin 2)),
      (∀ i : ℕ, (M i).PosDef) ∧
      (∀ i : ℕ, ∀ z : EuclideanSpace ℝ (Fin 2), DifferentiableAt ℝ (fun w ↦ f w i) z) ∧
      (∀ i : ℕ, ∀ z : EuclideanSpace ℝ (Fin 2), ∀ A : Finset (Fin 1),
        IsTangentMetricContracting g M (fderiv ℝ (fun w ↦ f w i) z) i A (1 / 2) (1 / 2)) ∧
      IsFeasibleState g h 0 x₁₀ ∧
      IsFeasibleState g h 0 x₂₀ ∧
      (∃ (A₁ : Finset (Fin 1)) (lam₁ : Fin 1 → ℝ),
        IsConstrainedStep f g h 0 x₁₀ x₁₁ A₁ lam₁) ∧
      (∃ (A₂ : Finset (Fin 1)) (lam₂ : Fin 1 → ℝ),
        IsConstrainedStep f g h 0 x₂₀ x₂₁ A₂ lam₂) ∧
      Real.sqrt ⟪x₁₀ - x₂₀, Matrix.toEuclideanLin (M 0) (x₁₀ - x₂₀)⟫ <
        Real.sqrt ⟪x₁₁ - x₂₁, Matrix.toEuclideanLin (M 1) (x₁₁ - x₂₁)⟫ ∧
      (1 / 2 : ℝ) * Real.sqrt ⟪x₁₀ - x₂₀, Matrix.toEuclideanLin (M 0) (x₁₀ - x₂₀)⟫ <
        Real.sqrt ⟪x₁₁ - x₂₁, Matrix.toEuclideanLin (M 1) (x₁₁ - x₂₁)⟫ := by
  let M : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![(1 : ℝ), 100]
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  let f : EuclideanSpace ℝ (Fin 2) → ℕ → EuclideanSpace ℝ (Fin 2) := fun x _ ↦ (1 / 2 : ℝ) • x + c
  let g : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ WithLp.toLp 2 ![(1 : ℝ), 1]
  let h : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
  let x₁₀ : EuclideanSpace ℝ (Fin 2) := 0
  let x₂₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-2 : ℝ), 0]
  let x₁₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), -1 / 2]
  let x₂₁ : EuclideanSpace ℝ (Fin 2) := 0
  have hf_fderiv : ∀ (i : ℕ) (z : EuclideanSpace ℝ (Fin 2)),
      HasFDerivAt (fun w ↦ f w i) ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ _) z := fun _ z ↦
    ((hasFDerivAt_id z).const_smul (1 / 2 : ℝ)).add_const c
  have hM_quad : ∀ (i : ℕ) (v : EuclideanSpace ℝ (Fin 2)),
      ⟪v, Matrix.toEuclideanLin (M i) v⟫ = v 0 ^ 2 + 100 * v 1 ^ 2 := fun _ v ↦ by
    simp only [M, PiLp.inner_apply, Fin.sum_univ_two, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hd0 : ⟪x₁₀ - x₂₀, Matrix.toEuclideanLin (M 0) (x₁₀ - x₂₀)⟫ = 4 := by
    rw [hM_quad 0]; simp [x₁₀, x₂₀]; norm_num
  have hd1 : ⟪x₁₁ - x₂₁, Matrix.toEuclideanLin (M 1) (x₁₁ - x₂₁)⟫ = 101 / 4 := by
    rw [hM_quad 1]; simp [x₁₁, x₂₁]; norm_num
  have hlt_sq : Real.sqrt 4 < Real.sqrt (101 / 4) :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨M, f, g, h, x₁₀, x₂₀, x₁₁, x₂₁, ?_, fun i z ↦ (hf_fderiv i z).differentiableAt, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    exact Matrix.posDef_diagonal_iff.mpr fun j ↦ by fin_cases j <;> norm_num
  · intro i z A
    rw [isTangentMetricContracting_iff]
    intro dx _
    rw [(hf_fderiv i z).fderiv]
    simp only [ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
      LinearMap.smul_apply, LinearMap.id_apply, map_smul, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    have hmul : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ⟪dx, Matrix.toEuclideanLin (M (i + 1)) dx⟫) =
        (1 / 2 : ℝ) ^ 2 * ⟪dx, Matrix.toEuclideanLin (M i) dx⟫ := by ring
    rw [hmul]; exact ⟨le_rfl, le_rfl⟩
  · rw [isFeasibleState_iff]; intro l; simp [x₁₀, h]
  · rw [isFeasibleState_iff]; intro l
    simp [g, h, x₂₀, PiLp.inner_apply, Fin.sum_univ_two]
  · refine ⟨{0}, fun _ ↦ -1 / 2, (isConstrainedStep_iff ..).mpr ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · ext j; fin_cases j <;> simp [f, c, g, x₁₀, x₁₁]; norm_num
    · rw [isFeasibleState_iff]; intro l
      simp [g, h, x₁₁, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
    · intro l _
      rw [mem_activeConstraints_iff, linearConstraintVal_apply]
      simp [g, h, x₁₁, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
    · intro l _; norm_num
    · intro l hl; exact absurd (Finset.mem_singleton.mpr (Subsingleton.elim l 0)) hl
  · refine ⟨∅, fun _ ↦ 0, (isConstrainedStep_iff ..).mpr ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · ext j; fin_cases j <;> simp [f, c, x₂₀, x₂₁]
    · rw [isFeasibleState_iff]; intro l; simp [x₂₁, h]
    · intro l hl; exact absurd hl (Finset.notMem_empty l)
    · intro l hl; exact absurd hl (Finset.notMem_empty l)
    · intro _ _; rfl
  · rw [hd0, hd1]; exact hlt_sq
  · rw [hd0, hd1]
    have hsqrt4_nn : 0 ≤ Real.sqrt 4 := Real.sqrt_nonneg 4
    linarith

/-- State-dependent metric counterexample to Theorem 1 (`\label{th:theoremFdis}`,
`MinMaxNetworks.tex:350, 364, 370-374`): for the smooth positive-definite metric
${\bf M}({\bf x}) = (1 + 99 / (1 + x_2^2)) {\bf I}_2$, globally contractive smooth dynamics
${\bf f}({\bf x}, i) = (\frac{1}{2} x_1, 10)$ with contraction ratio $\le 50 / 101$ in the
${\bf M}$-metric, and linear constraint $g_0({\bf x}) = x_2 \le 0$, the feasible initial states
${\bf x}_{1,0} = (0, -10)$ and ${\bf x}_{2,0} = (1, -10)$ have initial $M$-geodesic length $< 2$
along the straight segment $\gamma(s) = (s, -10)$, step via metric-orthogonal constrained updates
to ${\bf x}_{1,1} = (0, 0)$ and ${\bf x}_{2,1} = (\frac{1}{2}, 0)$ with $\lambda = -1000 \le 0$,
yet every $C^1$ path $\eta : [0, 1] \to \mathbb{R}^2$ connecting ${\bf x}_{1,1}$ to ${\bf x}_{2,1}$
has $M$-length $\ge 2$. -/
theorem state_dependent_metric_constrained_expansion_counterexample :
    ∃ (M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (f : EuclideanSpace ℝ (Fin 2) → ℕ → EuclideanSpace ℝ (Fin 2))
      (g : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 2)) (h : ℕ → Fin 1 → ℝ)
      (x₁₀ x₂₀ x₁₁ x₂₁ : EuclideanSpace ℝ (Fin 2))
      (lam₁ lam₂ : Fin 1 → ℝ)
      (γ : ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ x : EuclideanSpace ℝ (Fin 2), (M x).PosDef) ∧
      (∀ i j : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ M x i j)) ∧
      (∀ i : ℕ, ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ f x i)) ∧
      (∀ (i : ℕ) (x v : EuclideanSpace ℝ (Fin 2)),
        ⟪fderiv ℝ (fun w ↦ f w i) x v,
          Matrix.toEuclideanLin (M (f x i)) (fderiv ℝ (fun w ↦ f w i) x v)⟫ ≤
          (50 / 101 : ℝ) * ⟪v, Matrix.toEuclideanLin (M x) v⟫) ∧
      IsFeasibleState g h 0 x₁₀ ∧
      IsFeasibleState g h 0 x₂₀ ∧
      (x₁₁ = f x₁₀ 0 + ∑ l : Fin 1,
          lam₁ l • Matrix.toEuclideanLin (M x₁₁)⁻¹ (g 1 l) ∧
        IsFeasibleState g h 1 x₁₁ ∧
        0 ∈ activeConstraints g h 1 x₁₁ ∧
        lam₁ 0 ≤ 0) ∧
      (x₂₁ = f x₂₀ 0 + ∑ l : Fin 1,
          lam₂ l • Matrix.toEuclideanLin (M x₂₁)⁻¹ (g 1 l) ∧
        IsFeasibleState g h 1 x₂₁ ∧
        0 ∈ activeConstraints g h 1 x₂₁ ∧
        lam₂ 0 ≤ 0) ∧
      ContDiff ℝ (1 : ℕ∞) γ ∧ γ 0 = x₁₀ ∧ γ 1 = x₂₀ ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, IsFeasibleState g h 0 (γ s)) ∧
      (∫ s in (0 : ℝ)..1,
        Real.sqrt ⟪deriv γ s, Matrix.toEuclideanLin (M (γ s)) (deriv γ s)⟫) < 2 ∧
      ∀ η : ℝ → EuclideanSpace ℝ (Fin 2),
        ContDiff ℝ (1 : ℕ∞) η → η 0 = x₁₁ → η 1 = x₂₁ →
        (2 : ℝ) ≤ ∫ s in (0 : ℝ)..1,
          Real.sqrt ⟪deriv η s, Matrix.toEuclideanLin (M (η s)) (deriv η s)⟫ := by
  let phi : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 + 99 / (1 + x 1 ^ 2)
  let M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun x ↦ phi x • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 10]
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((1 / 2 : ℝ) • (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0)).smulRight
      (WithLp.toLp 2 ![(1 : ℝ), 0])
  let f : EuclideanSpace ℝ (Fin 2) → ℕ → EuclideanSpace ℝ (Fin 2) := fun x _ ↦ L0 x + c
  let g : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ WithLp.toLp 2 ![(0 : ℝ), 1]
  let h : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
  let x₁₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), -10]
  let x₂₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), -10]
  let x₁₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 0]
  let x₂₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
  let lam₁ : Fin 1 → ℝ := fun _ ↦ -1000
  let lam₂ : Fin 1 → ℝ := fun _ ↦ -1000
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![s, (-10 : ℝ)]
  have hphi_ge_one : ∀ x : EuclideanSpace ℝ (Fin 2), 1 ≤ phi x := fun x ↦ by
    dsimp [phi]
    have hpos : 0 < 1 + x 1 ^ 2 := by positivity
    linarith [div_pos (by norm_num : (0 : ℝ) < 99) hpos]
  have hphi_pos : ∀ x : EuclideanSpace ℝ (Fin 2), 0 < phi x := fun x ↦
    lt_of_lt_of_le (by norm_num) (hphi_ge_one x)
  have hphi_le : ∀ x : EuclideanSpace ℝ (Fin 2), phi x ≤ 100 := fun x ↦ by
    dsimp [phi]
    have hge : (1 : ℝ) ≤ 1 + x 1 ^ 2 := by linarith [sq_nonneg (x 1)]
    have hdiv : 99 / (1 + x 1 ^ 2) ≤ 99 / 1 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hge
    linarith
  have hM_inv : ∀ x : EuclideanSpace ℝ (Fin 2),
      (M x)⁻¹ = (phi x)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun x ↦ by
    dsimp [M]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (hphi_pos x).ne',
      one_smul, Matrix.one_mul]
  have hM_quad : ∀ x v : EuclideanSpace ℝ (Fin 2),
      ⟪v, Matrix.toEuclideanLin (M x) v⟫ = phi x * ‖v‖ ^ 2 := fun x v ↦ by
    dsimp [M]
    rw [map_smul, LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply,
      inner_smul_right, real_inner_self_eq_norm_sq]
  have hL0_apply : ∀ v : EuclideanSpace ℝ (Fin 2),
      L0 v = WithLp.toLp 2 ![(1 / 2 : ℝ) * v 0, 0] := fun v ↦ by
    ext j; fin_cases j <;>
      simp [L0, ContinuousLinearMap.smulRight_apply, EuclideanSpace.proj, mul_comm]
  have hf_fderiv : ∀ (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)),
      HasFDerivAt (fun w ↦ f w i) L0 x := fun _ x ↦
    L0.hasFDerivAt.add_const c
  refine ⟨M, f, g, h, x₁₀, x₂₀, x₁₁, x₂₁, lam₁, lam₂, γ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x ↦ Matrix.PosDef.one.smul (hphi_pos x)
  · intro i j
    have hproj1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
      (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1).contDiff
    have hphi_cd : ContDiff ℝ (⊤ : ℕ∞) phi := by
      refine contDiff_const.add (contDiff_const.div (contDiff_const.add (hproj1.pow 2)) ?_)
      intro x; positivity
    exact hphi_cd.smul_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
  · intro _
    exact L0.contDiff.add contDiff_const
  · intro i x v
    rw [(hf_fderiv i x).fderiv]
    rw [hM_quad (f x i) (L0 v), hM_quad x v]
    have hphi_f : phi (f x i) = 200 / 101 := by
      have hf1 : f x i 1 = 10 := by
        simp [f, hL0_apply, c]
      dsimp [phi]
      rw [hf1]
      norm_num
    have hL0_sq : ‖L0 v‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, hL0_apply, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      have h0 : (1 / 2 * v 0) ^ 2 = (1 / 4 : ℝ) * v 0 ^ 2 := by ring
      linarith [sq_nonneg (v 1)]
    have hphi_x : 1 ≤ phi x := hphi_ge_one x
    rw [hphi_f]
    calc (200 / 101 : ℝ) * ‖L0 v‖ ^ 2
        ≤ (200 / 101 : ℝ) * ((1 / 4 : ℝ) * ‖v‖ ^ 2) := by
          gcongr
      _ = (50 / 101 : ℝ) * (1 * ‖v‖ ^ 2) := by ring
      _ ≤ (50 / 101 : ℝ) * (phi x * ‖v‖ ^ 2) := by gcongr
  · rw [isFeasibleState_iff]; intro l
    simp [g, h, x₁₀, PiLp.inner_apply, Fin.sum_univ_two]
  · rw [isFeasibleState_iff]; intro l
    simp [g, h, x₂₀, PiLp.inner_apply, Fin.sum_univ_two]
  · refine ⟨?_, ?_, ?_, by simp [lam₁]⟩
    · have hphi0 : phi x₁₁ = 100 := by simp [phi, x₁₁]; norm_num
      rw [hM_inv x₁₁, hphi0]
      ext j; fin_cases j <;> simp [x₁₁, f, hL0_apply, c, x₁₀, lam₁, g]
      norm_num
    · rw [isFeasibleState_iff]; intro l; simp [g, h, x₁₁, PiLp.inner_apply]
    · rw [mem_activeConstraints_iff, linearConstraintVal_apply]
      simp [g, h, x₁₁, PiLp.inner_apply]
  · refine ⟨?_, ?_, ?_, by simp [lam₂]⟩
    · have hphi0 : phi x₂₁ = 100 := by simp [phi, x₂₁]; norm_num
      rw [hM_inv x₂₁, hphi0]
      ext j; fin_cases j <;> simp [x₂₁, f, hL0_apply, c, x₂₀, lam₂, g]
      norm_num
    · rw [isFeasibleState_iff]; intro l; simp [g, h, x₂₁, PiLp.inner_apply]
    · rw [mem_activeConstraints_iff, linearConstraintVal_apply]
      simp [g, h, x₂₁, PiLp.inner_apply]
  · refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp ?_
    rw [contDiff_pi]
    intro j
    fin_cases j
    · exact contDiff_id
    · exact contDiff_const
  · ext j; fin_cases j <;> simp [γ, x₁₀]
  · ext j; fin_cases j <;> simp [γ, x₂₀]
  · intro s _
    rw [isFeasibleState_iff]; intro l
    simp [g, h, γ, PiLp.inner_apply, Fin.sum_univ_two]
  · have hγ_deriv : ∀ s : ℝ, deriv γ s = WithLp.toLp 2 ![(1 : ℝ), 0] := fun s ↦ by
      let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
      let k₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), -10]
      have hγ_eq : γ = fun t : ℝ ↦ t • e₁ + k₀ := funext fun t ↦ by
        ext j; fin_cases j <;> simp [γ, e₁, k₀]
      have hd : HasDerivAt γ e₁ s := by
        rw [hγ_eq]
        simpa using ((hasDerivAt_id s).smul_const e₁).add_const k₀
      exact hd.deriv
    have hγ_int : ∀ s : ℝ,
        Real.sqrt ⟪deriv γ s, Matrix.toEuclideanLin (M (γ s)) (deriv γ s)⟫ =
          Real.sqrt (200 / 101) := fun s ↦ by
      rw [hM_quad (γ s) (deriv γ s), hγ_deriv s]
      have hnorm : ‖WithLp.toLp 2 ![(1 : ℝ), 0]‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two]
      have hphiγ : phi (γ s) = 200 / 101 := by
        have h1 : γ s 1 = -10 := by simp [γ]
        dsimp [phi]
        rw [h1]
        norm_num
      rw [hphiγ, hnorm, mul_one]
    simp_rw [hγ_int]
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
    have hlt : Real.sqrt (200 / 101 : ℝ) < Real.sqrt 4 :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  · intro η hη hη0 hη1
    have hη_cont : Continuous η := hη.continuous
    have hη'_cont : Continuous (deriv η) := hη.continuous_deriv le_rfl
    have hη_diff : Differentiable ℝ η := hη.differentiable (by decide)
    have hphi_cont : Continuous phi := by
      have hproj1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
        (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1).continuous
      exact continuous_const.add
        (continuous_const.div (continuous_const.add (hproj1.pow 2)) fun x ↦ by positivity)
    have hint_cont : Continuous (fun s : ℝ ↦
        Real.sqrt ⟪deriv η s, Matrix.toEuclideanLin (M (η s)) (deriv η s)⟫) := by
      simp_rw [hM_quad]
      exact ((hphi_cont.comp hη_cont).mul (hη'_cont.norm.pow 2)).sqrt
    have hderiv_coord : ∀ (j : Fin 2) (s : ℝ),
        HasDerivAt (fun t ↦ η t j) (deriv η s j) s := fun j s ↦ by
      let projj := EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) j
      exact projj.hasFDerivAt.comp_hasDerivAt s (hη_diff s).hasDerivAt
    have hcoord_cont : ∀ j : Fin 2, Continuous (fun s : ℝ ↦ deriv η s j) := fun j ↦
      (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) j).continuous.comp hη'_cont
    by_cases hband : ∀ s ∈ Set.Icc (0 : ℝ) 1, |η s 1| ≤ 1
    · have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          7 * (deriv η s 0) ≤
            Real.sqrt ⟪deriv η s, Matrix.toEuclideanLin (M (η s)) (deriv η s)⟫ := fun s hs ↦ by
        rw [hM_quad]
        have hsq1 : η s 1 ^ 2 ≤ 1 := by
          have := sq_le_sq' (abs_le.mp (hband s hs)).1 (abs_le.mp (hband s hs)).2
          linarith
        have hphi_ge49 : (49 : ℝ) ≤ phi (η s) := by
          dsimp [phi]
          have hdiv : (99 : ℝ) / 2 ≤ 99 / (1 + η s 1 ^ 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
          linarith
        have hnorm_ge : deriv η s 0 ^ 2 ≤ ‖deriv η s‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [Real.norm_eq_abs, sq_abs]
          linarith [sq_nonneg (deriv η s 1)]
        have hmul_ge : (7 * deriv η s 0) ^ 2 ≤ phi (η s) * ‖deriv η s‖ ^ 2 := by
          calc (7 * deriv η s 0) ^ 2 = 49 * deriv η s 0 ^ 2 := by ring
            _ ≤ 49 * ‖deriv η s‖ ^ 2 := by gcongr
            _ ≤ phi (η s) * ‖deriv η s‖ ^ 2 := by gcongr
        calc 7 * deriv η s 0 ≤ |7 * deriv η s 0| := le_abs_self _
          _ = Real.sqrt ((7 * deriv η s 0) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (phi (η s) * ‖deriv η s‖ ^ 2) := Real.sqrt_le_sqrt hmul_ge
      have hint_lhs : IntervalIntegrable (fun s : ℝ ↦ 7 * deriv η s 0) MeasureTheory.volume 0 1 :=
        (continuous_const.mul (hcoord_cont 0)).intervalIntegrable 0 1
      have hint_rhs : IntervalIntegrable
          (fun s : ℝ ↦ Real.sqrt ⟪deriv η s, Matrix.toEuclideanLin (M (η s)) (deriv η s)⟫)
          MeasureTheory.volume 0 1 :=
        hint_cont.intervalIntegrable 0 1
      have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        hint_lhs hint_rhs hpt
      have hftc : (∫ s in (0 : ℝ)..1, 7 * deriv η s 0) = 7 / 2 := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s _ ↦ hderiv_coord 0 s) ((hcoord_cont 0).intervalIntegrable 0 1),
          hη1, hη0]
        simp [x₂₁, x₁₁]
        norm_num
      linarith
    · push Not at hband
      rcases hband with ⟨s₀, hs₀, hs₀_gt⟩
      have hpt : ∀ s : ℝ,
          |deriv η s 1| ≤
            Real.sqrt ⟪deriv η s, Matrix.toEuclideanLin (M (η s)) (deriv η s)⟫ := fun s ↦ by
        rw [hM_quad]
        have hnorm_ge : deriv η s 1 ^ 2 ≤ ‖deriv η s‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [Real.norm_eq_abs, sq_abs]
          linarith [sq_nonneg (deriv η s 0)]
        have hmul_ge : deriv η s 1 ^ 2 ≤ phi (η s) * ‖deriv η s‖ ^ 2 := by
          calc deriv η s 1 ^ 2 = 1 * deriv η s 1 ^ 2 := by ring
            _ ≤ 1 * ‖deriv η s‖ ^ 2 := by gcongr
            _ ≤ phi (η s) * ‖deriv η s‖ ^ 2 := by
              gcongr
              exact hphi_ge_one (η s)
        calc |deriv η s 1| = Real.sqrt (deriv η s 1 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (phi (η s) * ‖deriv η s‖ ^ 2) := Real.sqrt_le_sqrt hmul_ge
      have hint_abs : IntervalIntegrable (fun s : ℝ ↦ |deriv η s 1|) MeasureTheory.volume 0 1 :=
        (hcoord_cont 1).abs.intervalIntegrable 0 1
      have hint_rhs : IntervalIntegrable
          (fun s : ℝ ↦ Real.sqrt ⟪deriv η s, Matrix.toEuclideanLin (M (η s)) (deriv η s)⟫)
          MeasureTheory.volume 0 1 :=
        hint_cont.intervalIntegrable 0 1
      have hmono := intervalIntegral.integral_mono (by norm_num : (0 : ℝ) ≤ 1)
        hint_abs hint_rhs hpt
      have hsplit : (∫ s in (0 : ℝ)..s₀, |deriv η s 1|) + ∫ s in s₀..1, |deriv η s 1| =
          ∫ s in (0 : ℝ)..1, |deriv η s 1| :=
        intervalIntegral.integral_add_adjacent_intervals
          ((hcoord_cont 1).abs.intervalIntegrable 0 s₀)
          ((hcoord_cont 1).abs.intervalIntegrable s₀ 1)
      have h0s : |η s₀ 1 - η 0 1| ≤ ∫ s in (0 : ℝ)..s₀, |deriv η s 1| := by
        have hftc0 : (∫ s in (0 : ℝ)..s₀, deriv η s 1) = η s₀ 1 - η 0 1 :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s _ ↦ hderiv_coord 1 s) ((hcoord_cont 1).intervalIntegrable 0 s₀)
        rw [← hftc0]
        exact intervalIntegral.abs_integral_le_integral_abs hs₀.1
      have hs1 : |η 1 1 - η s₀ 1| ≤ ∫ s in s₀..1, |deriv η s 1| := by
        have hftc1 : (∫ s in s₀..1, deriv η s 1) = η 1 1 - η s₀ 1 :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s _ ↦ hderiv_coord 1 s) ((hcoord_cont 1).intervalIntegrable s₀ 1)
        rw [← hftc1]
        exact intervalIntegral.abs_integral_le_integral_abs hs₀.2
      have hη0_1 : η 0 1 = 0 := by simp [hη0, x₁₁]
      have hη1_1 : η 1 1 = 0 := by simp [hη1, x₂₁]
      rw [hη0_1, sub_zero] at h0s
      rw [hη1_1, zero_sub, abs_neg] at hs1
      linarith

/-- One-dimensional counterexample showing that Theorem 1's lower contraction bound
$\sigma_{\min}^k$ (`\label{th:theoremFdis}`, `MinMaxNetworks.tex:370-374`) fails under active
constraints even with constant identity metric ${\bf M} = {\bf I}$, constant contractive Jacobian
($\sigma_{\min} = \sigma_{\max} = \frac{1}{2} > 0$), and `IsConstrainedStep`: the distinct feasible
initial states ${\bf x}_{1,0} = (0)$ and ${\bf x}_{2,0} = (-1)$ both step to $(0)$. -/
theorem discrete_constrained_lower_bound_fails_under_active_constraint :
    ∃ (M : ℕ → Matrix (Fin 1) (Fin 1) ℝ)
      (f : EuclideanSpace ℝ (Fin 1) → ℕ → EuclideanSpace ℝ (Fin 1))
      (g : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 1)) (h : ℕ → Fin 1 → ℝ)
      (x₁₀ x₂₀ x₁₁ x₂₁ : EuclideanSpace ℝ (Fin 1))
      (A₁ A₂ : Finset (Fin 1)) (lam₁ lam₂ : Fin 1 → ℝ),
      (∀ i : ℕ, M i = 1) ∧
      (∀ i : ℕ, (M i).PosDef) ∧
      (∀ i : ℕ, g i 0 ≠ 0) ∧
      (∀ i : ℕ, ∀ z : EuclideanSpace ℝ (Fin 1), DifferentiableAt ℝ (fun w ↦ f w i) z) ∧
      (∀ i : ℕ, ∀ z : EuclideanSpace ℝ (Fin 1), ∀ A : Finset (Fin 1),
        IsTangentMetricContracting g M (fderiv ℝ (fun w ↦ f w i) z) i A (1 / 2) (1 / 2)) ∧
      IsFeasibleState g h 0 x₁₀ ∧
      IsFeasibleState g h 0 x₂₀ ∧
      x₁₀ ≠ x₂₀ ∧
      A₁ = {0} ∧ A₂ = {0} ∧ lam₁ 0 < 0 ∧ lam₂ 0 < 0 ∧
      IsConstrainedStep f g h 0 x₁₀ x₁₁ A₁ lam₁ ∧
      IsConstrainedStep f g h 0 x₂₀ x₂₁ A₂ lam₂ ∧
      x₁₁ = x₂₁ ∧
      Real.sqrt ⟪x₁₁ - x₂₁, Matrix.toEuclideanLin (M 1) (x₁₁ - x₂₁)⟫ <
        (1 / 2 : ℝ) * Real.sqrt ⟪x₁₀ - x₂₀, Matrix.toEuclideanLin (M 0) (x₁₀ - x₂₀)⟫ ∧
      ‖x₁₁ - x₂₁‖ < (1 / 2 : ℝ) * ‖x₁₀ - x₂₀‖ := by
  let M : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
  let f : EuclideanSpace ℝ (Fin 1) → ℕ → EuclideanSpace ℝ (Fin 1) := fun x _ ↦ (1 / 2 : ℝ) • x + c
  let g : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ WithLp.toLp 2 ![(1 : ℝ)]
  let h : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
  let x₁₀ : EuclideanSpace ℝ (Fin 1) := 0
  let x₂₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(-1 : ℝ)]
  let x₁₁ : EuclideanSpace ℝ (Fin 1) := 0
  let x₂₁ : EuclideanSpace ℝ (Fin 1) := 0
  have hf_fderiv : ∀ (i : ℕ) (z : EuclideanSpace ℝ (Fin 1)),
      HasFDerivAt (fun w ↦ f w i) ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ _) z := fun _ z ↦
    ((hasFDerivAt_id z).const_smul (1 / 2 : ℝ)).add_const c
  have hnorm1 : ‖x₁₁ - x₂₁‖ = 0 := by simp [x₁₁, x₂₁]
  have hnorm0 : ‖x₁₀ - x₂₀‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg (x₁₀ - x₂₀)), EuclideanSpace.norm_sq_eq]
    simp [x₁₀, x₂₀]
  refine ⟨M, f, g, h, x₁₀, x₂₀, x₁₁, x₂₁, {0}, {0}, fun _ ↦ -1, fun _ ↦ -1 / 2,
    fun _ ↦ rfl, fun _ ↦ Matrix.PosDef.one, ?_,
    fun i z ↦ (hf_fderiv i z).differentiableAt, ?_, ?_, ?_, ?_,
    rfl, rfl, by norm_num, by norm_num, ?_, ?_, rfl, ?_, ?_⟩
  · intro i heq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    simp [g] at h0
  · intro i z A
    rw [isTangentMetricContracting_iff]
    intro dx _
    rw [(hf_fderiv i z).fderiv]
    simp only [ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
      LinearMap.smul_apply, LinearMap.id_apply, map_smul, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    have hmul : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ⟪dx, Matrix.toEuclideanLin (M (i + 1)) dx⟫) =
        (1 / 2 : ℝ) ^ 2 * ⟪dx, Matrix.toEuclideanLin (M i) dx⟫ := by ring
    rw [hmul]; exact ⟨le_rfl, le_rfl⟩
  · rw [isFeasibleState_iff]; intro l; simp [x₁₀, h]
  · rw [isFeasibleState_iff]; intro l; simp [g, h, x₂₀, PiLp.inner_apply]
  · intro heq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    simp [x₁₀, x₂₀] at h0
  · refine (isConstrainedStep_iff ..).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext j; fin_cases j; simp [x₁₁, f, c, x₁₀, g]
    · rw [isFeasibleState_iff]; intro l; simp [x₁₁, h]
    · intro l _; rw [mem_activeConstraints_iff, linearConstraintVal_apply]; simp [x₁₁, h]
    · intro l _; norm_num
    · intro l hl; exact absurd (Finset.mem_singleton.mpr (Subsingleton.elim l 0)) hl
  · refine (isConstrainedStep_iff ..).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext j; fin_cases j; simp [x₂₁, f, c, x₂₀, g]; norm_num
    · rw [isFeasibleState_iff]; intro l; simp [x₂₁, h]
    · intro l _; rw [mem_activeConstraints_iff, linearConstraintVal_apply]; simp [x₂₁, h]
    · intro l _; norm_num
    · intro l hl; exact absurd (Finset.mem_singleton.mpr (Subsingleton.elim l 0)) hl
  · simp only [M, Matrix.toLpLin_one, LinearMap.id_apply,
      real_inner_self_eq_norm_sq, hnorm1, hnorm0]
    norm_num
  · rw [hnorm1, hnorm0]
    norm_num

end Counterexamples

end Papers.arxiv_2306_09253
