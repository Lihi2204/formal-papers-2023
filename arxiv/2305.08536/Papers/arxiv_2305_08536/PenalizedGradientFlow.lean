module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tong Guanchun and Michael Muehlebach, "A Dynamical Systems Perspective on Discrete Optimization",
arXiv:2305.08536 (v1), https://arxiv.org/abs/2305.08536v1. Original paper copyright (c) 2023
Tong Guanchun and Michael Muehlebach, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2305_08536.PenalizedObjective

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Oscillator-Based Ising Machines and Gradient-Flow Equivalence

Formalization of Section 3.2 (Eqs. (6)–(8), Proposition 3, and Remark 4) and the associated
Lyapunov energy-descent structure from Tong Guanchun and Michael Muehlebach, *A Dynamical Systems
Perspective on Discrete Optimization* (`arXiv:2305.08536v1`).

For a symmetric coupling matrix $J \in \mathbb{R}^{V \times V}$, the Euclidean gradient-flow
dynamics of `Papers.arxiv_2305_08536.penalizedIsingObj` coincide with the coupled
oscillator-based Ising machine (OIM) differential equation
$$\dot{\theta}_i(t) = -K \sum_{j \neq i} J_{ij} \sin(\theta_i(t) - \theta_j(t))
  - K_s \sin(2\theta_i(t))$$
under the sub-harmonic injection-locking ratio $K_s / K = \mu / 2$, along which `penalizedIsingObj`
serves as an antitone Lyapunov energy functional when $K \ge 0$.

## Main declarations

- **Oscillator-based Ising machine (OIM) and Hilbert gradient-flow dynamics**:
  `Papers.arxiv_2305_08536.oimVectorField`, `oimVectorField_def`, `oimVectorField_apply`,
  `oimVectorField_eq_zero_of_sin_eq_zero`, `IsOIMTrajectory`, `isOIMTrajectory_def`,
  `isOIMTrajectory_iff`, `isOIMTrajectory_const_of_sin_eq_zero`, `IsGradientFlowTrajectory`,
  `isGradientFlowTrajectory_def`, `isGradientFlowTrajectory_iff`,
  `hasDerivAt_comp_isGradientFlowTrajectory`, `antitone_comp_isGradientFlowTrajectory`.
- **Exact Euclidean gradient, OIM equivalence, time-rescaling, and Lyapunov energy descent**:
  `Papers.arxiv_2305_08536.differentiable_penalizedIsingObj`, `hasGradientAt_penalizedIsingObj`,
  `gradient_penalizedIsingObj`, `gradient_penalizedIsingObj_apply`,
  `gradient_penalizedIsingObj_fin_apply`, `neg_gradient_penalizedIsingObj_eq_oimVectorField`,
  `isGradientFlowTrajectory_penalizedIsingObj_iff`,
  `oimVectorField_eq_neg_smul_gradient_penalizedIsingObj`,
  `oimVectorField_eq_smul_neg_gradient_penalizedIsingObj`,
  `oimVectorField_eq_neg_gradient_penalizedIsingObj_smul`,
  `isOIMTrajectory_iff_isGradientFlowTrajectory_rescaled`,
  `hasDerivAt_penalizedIsingObj_comp_oimTrajectory`,
  `antitone_penalizedIsingObj_comp_oimTrajectory`.
- **Non-degenerate antiferromagnetic two-oscillator witnesses on `Fin 2`**:
  `Papers.arxiv_2305_08536.antiferroEdgeMatrix`, `antiferroEdgeMatrix_def`,
  `antiferroEdgeMatrix_apply`, `isSymm_antiferroEdgeMatrix`, `antiPhasePair`, `antiPhasePair_def`,
  `antiPhasePair_zero`, `antiPhasePair_one`,
  `oimVectorField_antiferroEdgeMatrix_antiPhasePair`,
  `gradient_penalizedIsingObj_antiferroEdgeMatrix_antiPhasePair`,
  `isOIMTrajectory_const_antiPhasePair`,
  `penalizedIsingObj_antiferroEdgeMatrix_antiPhasePair`,
  `isMinOn_penalizedIsingObj_antiferroEdgeMatrix_antiPhasePair`, `syncRelaxTraj`,
  `syncRelaxTraj_def`, `syncRelaxTraj_apply`, `isOIMTrajectory_syncRelaxTraj`,
  `isGradientFlowTrajectory_syncRelaxTraj`, `syncRelaxTraj_zero_ne_one`,
  `gradient_penalizedIsingObj_syncRelaxTraj_zero_ne_zero`,
  `penalizedIsingObj_syncRelaxTraj_strict_decrease`.

## Source correspondence

Anchored to `l4dc2023-dsco.tex` (`arXiv:2305.08536v1`):
- Section 3.2, Eq. (6) (line 290): `oimVectorField`, `IsOIMTrajectory`,
  `IsGradientFlowTrajectory`.
- Section 3.2, Proposition 3 (`\label{gradient flow ising machine}`, lines 293–315) and Remark 4
  (lines 317–321), including Eqs. (7)–(8) (lines 305, 311) and parameter ratio $K_s / K = \mu / 2$
  (line 313): `hasGradientAt_penalizedIsingObj`, `gradient_penalizedIsingObj_apply`,
  `gradient_penalizedIsingObj_fin_apply`, `neg_gradient_penalizedIsingObj_eq_oimVectorField`,
  `isGradientFlowTrajectory_penalizedIsingObj_iff`,
  `oimVectorField_eq_smul_neg_gradient_penalizedIsingObj`,
  `oimVectorField_eq_neg_gradient_penalizedIsingObj_smul`,
  `isOIMTrajectory_iff_isGradientFlowTrajectory_rescaled`.
- Abstract (line 53) and Section 1 (line 75) Lyapunov energy property of OIM phase dynamics:
  `hasDerivAt_penalizedIsingObj_comp_oimTrajectory`,
  `antitone_penalizedIsingObj_comp_oimTrajectory`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_08536

noncomputable section

/-! ### Finite-sum off-diagonal splitting helpers -/

private lemma fin_erase_eq_Iio_union_Ioi {n : ℕ} (i : Fin n) :
    Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := by
  ext j
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Iio,
    Finset.mem_Ioi]
  exact ne_iff_lt_or_gt

private lemma disjoint_Iio_Ioi_fin {n : ℕ} (i : Fin n) :
    Disjoint (Finset.Iio i) (Finset.Ioi i) := by
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  exact lt_asymm (Finset.mem_Iio.mp hj₁) (Finset.mem_Ioi.mp hj₂)

private lemma sum_erase_swap {V : Type*} [Fintype V] [DecidableEq V] (F : V → V → ℝ) :
    (∑ i : V, ∑ j ∈ Finset.univ.erase i, F i j) =
      ∑ i : V, ∑ j ∈ Finset.univ.erase i, F j i := by
  have h1 : (∑ i : V, ∑ j ∈ Finset.univ.erase i, F i j) =
      ∑ i : V, ∑ j : V, if j ≠ i then F i j else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun j _ ↦ rfl
    ext j; simp
  have h2 : (∑ j : V, ∑ i ∈ Finset.univ.erase j, F i j) =
      ∑ j : V, ∑ i : V, if j ≠ i then F i j else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : (fun i ↦ if j ≠ i then F i j else 0) =
        fun i ↦ if i ≠ j then F i j else 0 := by
      ext i; simp [ne_comm]
    rw [heq, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun i _ ↦ rfl
    ext i; simp
  rw [h1, Finset.sum_comm, ← h2]

/-! ### Oscillator-based Ising machine (OIM) and Hilbert gradient-flow dynamics -/

section Dynamics

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Phase-dynamics vector field of an oscillator-based Ising machine (OIM) on
`EuclideanSpace ℝ V` with coupling strength `K` and sub-harmonic injection-locking amplitude `Ks`:
`(oimVectorField J K Ks θ) i = -K * ∑ j ≠ i, J i j * sin(θ i - θ j) - Ks * sin(2 * θ i)`. -/
@[expose] def oimVectorField (J : Matrix V V ℝ) (K Ks : ℝ) (θ : EuclideanSpace ℝ V) :
    EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun i ↦
    -K * (∑ j ∈ Finset.univ.erase i, J i j * Real.sin (θ i - θ j)) -
      Ks * Real.sin (2 * θ i)

/-- Definitional unfolding of `oimVectorField`. -/
theorem oimVectorField_def (J : Matrix V V ℝ) (K Ks : ℝ) (θ : EuclideanSpace ℝ V) :
    oimVectorField J K Ks θ =
      WithLp.toLp 2 fun i ↦
        -K * (∑ j ∈ Finset.univ.erase i, J i j * Real.sin (θ i - θ j)) -
          Ks * Real.sin (2 * θ i) :=
  rfl

/-- Coordinate formula for `oimVectorField J K Ks θ i`. -/
@[simp, grind =]
theorem oimVectorField_apply (J : Matrix V V ℝ) (K Ks : ℝ) (θ : EuclideanSpace ℝ V) (i : V) :
    oimVectorField J K Ks θ i =
      -K * (∑ j ∈ Finset.univ.erase i, J i j * Real.sin (θ i - θ j)) -
        Ks * Real.sin (2 * θ i) :=
  rfl

/-- Every binarized phase configuration satisfying `sin(θ i) = 0` for all `i` (phases in `πℤ`) is a
stationary point of `oimVectorField J K Ks` for arbitrary `J`, `K`, and `Ks`. -/
theorem oimVectorField_eq_zero_of_sin_eq_zero (J : Matrix V V ℝ) (K Ks : ℝ)
    {θ : EuclideanSpace ℝ V} (hθ : ∀ i : V, Real.sin (θ i) = 0) :
    oimVectorField J K Ks θ = 0 := by
  ext i
  rw [oimVectorField_apply, PiLp.zero_apply]
  have hsum : ∑ j ∈ Finset.univ.erase i, J i j * Real.sin (θ i - θ j) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Real.sin_sub, hθ i, hθ j]; ring
  rw [hsum, Real.sin_two_mul, hθ i]; ring

/-- Predicate asserting that `θ : ℝ → EuclideanSpace ℝ V` is a classical solution trajectory of the
oscillator-based Ising machine differential equation `dθ/dt = oimVectorField J K Ks (θ t)`. -/
@[expose] def IsOIMTrajectory (J : Matrix V V ℝ) (K Ks : ℝ) (θ : ℝ → EuclideanSpace ℝ V) : Prop :=
  ∀ t : ℝ, HasDerivAt θ (oimVectorField J K Ks (θ t)) t

/-- Definitional unfolding of `IsOIMTrajectory`. -/
theorem isOIMTrajectory_def (J : Matrix V V ℝ) (K Ks : ℝ) (θ : ℝ → EuclideanSpace ℝ V) :
    IsOIMTrajectory J K Ks θ = ∀ t : ℝ, HasDerivAt θ (oimVectorField J K Ks (θ t)) t :=
  rfl

/-- Characterization of `IsOIMTrajectory J K Ks θ`. -/
@[simp, grind =]
theorem isOIMTrajectory_iff (J : Matrix V V ℝ) (K Ks : ℝ) (θ : ℝ → EuclideanSpace ℝ V) :
    IsOIMTrajectory J K Ks θ ↔ ∀ t : ℝ, HasDerivAt θ (oimVectorField J K Ks (θ t)) t :=
  Iff.rfl

/-- Any constant binarized phase configuration with `sin(θ₀ i) = 0` for all `i` defines a
stationary OIM trajectory. -/
theorem isOIMTrajectory_const_of_sin_eq_zero (J : Matrix V V ℝ) (K Ks : ℝ)
    {θ₀ : EuclideanSpace ℝ V} (hθ₀ : ∀ i : V, Real.sin (θ₀ i) = 0) :
    IsOIMTrajectory J K Ks (fun _ ↦ θ₀) := fun t ↦ by
  rw [oimVectorField_eq_zero_of_sin_eq_zero J K Ks hθ₀]
  exact hasDerivAt_const t θ₀

end Dynamics

section HilbertGradientFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Predicate asserting that `θ : ℝ → E` is a classical gradient-flow trajectory of `f : E → ℝ` in
the real Hilbert space `E`, solving `dθ/dt = -∇f(θ(t))` for all `t : ℝ`. -/
@[expose] def IsGradientFlowTrajectory (f : E → ℝ) (θ : ℝ → E) : Prop :=
  ∀ t : ℝ, HasDerivAt θ (-gradient f (θ t)) t

/-- Definitional unfolding of `IsGradientFlowTrajectory`. -/
theorem isGradientFlowTrajectory_def (f : E → ℝ) (θ : ℝ → E) :
    IsGradientFlowTrajectory f θ = ∀ t : ℝ, HasDerivAt θ (-gradient f (θ t)) t :=
  rfl

/-- Characterization of `IsGradientFlowTrajectory f θ`. -/
@[simp, grind =]
theorem isGradientFlowTrajectory_iff (f : E → ℝ) (θ : ℝ → E) :
    IsGradientFlowTrajectory f θ ↔ ∀ t : ℝ, HasDerivAt θ (-gradient f (θ t)) t :=
  Iff.rfl

/-- Along any Hilbert-space gradient-flow trajectory of a differentiable objective `f`, the time
derivative of `t ↦ f (θ t)` equals `-‖gradient f (θ t)‖ ^ 2`. -/
theorem hasDerivAt_comp_isGradientFlowTrajectory {f : E → ℝ} {θ : ℝ → E}
    (hf : Differentiable ℝ f) (hθ : IsGradientFlowTrajectory f θ) (t : ℝ) :
    HasDerivAt (fun s ↦ f (θ s)) (-‖gradient f (θ t)‖ ^ 2) t := by
  have hg : HasFDerivAt f (InnerProductSpace.toDual ℝ E (gradient f (θ t))) (θ t) :=
    (hf (θ t)).hasGradientAt.hasFDerivAt
  have hcomp := hg.comp_hasDerivAt t (hθ t)
  have hval :
      InnerProductSpace.toDual ℝ E (gradient f (θ t)) (-gradient f (θ t)) =
        -‖gradient f (θ t)‖ ^ 2 := by
    rw [InnerProductSpace.toDual_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq]
  rw [hval] at hcomp
  exact hcomp

/-- Every differentiable objective `f` is nonincreasing along any gradient-flow trajectory. -/
theorem antitone_comp_isGradientFlowTrajectory {f : E → ℝ} {θ : ℝ → E}
    (hf : Differentiable ℝ f) (hθ : IsGradientFlowTrajectory f θ) :
    Antitone (fun t ↦ f (θ t)) :=
  antitone_of_hasDerivAt_nonpos (hasDerivAt_comp_isGradientFlowTrajectory hf hθ)
    fun _ ↦ neg_nonpos.mpr (sq_nonneg _)

end HilbertGradientFlow

/-! ### Exact Euclidean gradient, OIM equivalence, time-rescaling, and Lyapunov descent -/

section GradientEquivalence

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hasDerivAt_sin_sq (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.sin u ^ 2) (Real.sin (2 * x)) x := by
  have hmul := (Real.hasDerivAt_sin x).fun_mul (Real.hasDerivAt_sin x)
  have hfun : (fun u : ℝ ↦ Real.sin u * Real.sin u) = fun u : ℝ ↦ Real.sin u ^ 2 := by
    ext u; exact (sq (Real.sin u)).symm
  have hval : Real.cos x * Real.sin x + Real.sin x * Real.cos x = Real.sin (2 * x) := by
    rw [Real.sin_two_mul]; ring
  rw [hfun, hval] at hmul
  exact hmul

private lemma hasFDerivAt_penalizedIsingObj_raw (J : Matrix V V ℝ) (μ : ℝ)
    (θ : EuclideanSpace ℝ V) :
    HasFDerivAt (penalizedIsingObj J μ)
      (-(1 / 2 : ℝ) •
          (∑ i : V, ∑ j ∈ Finset.univ.erase i,
            J i j • ((-Real.sin (θ i - θ j)) •
              (EuclideanSpace.proj (𝕜 := ℝ) i - EuclideanSpace.proj (𝕜 := ℝ) j))) +
        (μ / 2) • ∑ i : V, Real.sin (2 * θ i) • EuclideanSpace.proj (𝕜 := ℝ) i)
      θ := by
  rw [show penalizedIsingObj J μ =
      fun x : EuclideanSpace ℝ V ↦
        -(1 / 2 : ℝ) * (∑ i : V, ∑ j ∈ Finset.univ.erase i, J i j * Real.cos (x i - x j)) +
          (μ / 2) * ∑ i : V, Real.sin (x i) ^ 2 from funext (penalizedIsingObj_def J μ)]
  refine HasFDerivAt.add ?_ ?_
  · refine HasFDerivAt.const_mul ?_ (-(1 / 2 : ℝ))
    refine HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ ?_
    refine HasFDerivAt.const_mul ?_ (J i j)
    have hproj : HasFDerivAt (fun x : EuclideanSpace ℝ V ↦ x i - x j)
        (EuclideanSpace.proj (𝕜 := ℝ) i - EuclideanSpace.proj (𝕜 := ℝ) j) θ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.sub
        (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
    exact (Real.hasDerivAt_cos (θ i - θ j)).comp_hasFDerivAt θ hproj
  · refine HasFDerivAt.const_mul ?_ (μ / 2)
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    exact (hasDerivAt_sin_sq (θ i)).comp_hasFDerivAt θ
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

/-- Differentiability of `penalizedIsingObj J μ` on `EuclideanSpace ℝ V` for any coupling matrix
`J` and penalty parameter `μ`. -/
@[fun_prop]
theorem differentiable_penalizedIsingObj (J : Matrix V V ℝ) (μ : ℝ) :
    Differentiable ℝ (penalizedIsingObj J μ) :=
  fun θ ↦ (hasFDerivAt_penalizedIsingObj_raw J μ θ).differentiableAt

/-- Exact Euclidean gradient of `penalizedIsingObj J μ` at `θ` when `J` is symmetric:
coordinate `i` equals `(∑ j ∈ univ.erase i, J i j * sin(θ i - θ j)) + (μ / 2) * sin(2 * θ i)`. -/
theorem hasGradientAt_penalizedIsingObj {J : Matrix V V ℝ} (hJ : J.IsSymm) (μ : ℝ)
    (θ : EuclideanSpace ℝ V) :
    HasGradientAt (penalizedIsingObj J μ)
      (WithLp.toLp 2 fun i ↦
        (∑ j ∈ Finset.univ.erase i, J i j * Real.sin (θ i - θ j)) +
          (μ / 2) * Real.sin (2 * θ i))
      θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_penalizedIsingObj_raw J μ θ).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, sum_apply, sub_apply, EuclideanSpace.coe_proj,
    smul_eq_mul, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  have hpair :
      -(1 / 2 : ℝ) *
          (∑ i : V, ∑ j ∈ Finset.univ.erase i,
            J i j * (-Real.sin (θ i - θ j) * (v i - v j))) =
        ∑ i : V, (∑ j ∈ Finset.univ.erase i, J i j * Real.sin (θ i - θ j)) * v i := by
    have hsplit : ∀ i : V,
        (∑ j ∈ Finset.univ.erase i, J i j * (-Real.sin (θ i - θ j) * (v i - v j))) =
          -(∑ j ∈ Finset.univ.erase i, J i j * Real.sin (θ i - θ j) * v i) +
            ∑ j ∈ Finset.univ.erase i, J i j * Real.sin (θ i - θ j) * v j := fun i ↦ by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [sum_erase_swap (fun i j ↦ J i j * Real.sin (θ i - θ j) * v j)]
    have hskew :
        (∑ i : V, ∑ j ∈ Finset.univ.erase i, J j i * Real.sin (θ j - θ i) * v i) =
          -∑ i : V, ∑ j ∈ Finset.univ.erase i, J i j * Real.sin (θ i - θ j) * v i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hJ.apply i j, ← neg_sub, Real.sin_neg]; ring
    have hmul : ∀ i : V,
        (∑ j ∈ Finset.univ.erase i, J i j * Real.sin (θ i - θ j)) * v i =
          ∑ j ∈ Finset.univ.erase i, J i j * Real.sin (θ i - θ j) * v i := fun i ↦
      Finset.sum_mul _ _ _
    rw [hskew]; simp_rw [hmul]; ring
  rw [hpair, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Vector formula for `gradient (penalizedIsingObj J μ) θ` when `J` is symmetric. -/
theorem gradient_penalizedIsingObj {J : Matrix V V ℝ} (hJ : J.IsSymm) (μ : ℝ)
    (θ : EuclideanSpace ℝ V) :
    gradient (penalizedIsingObj J μ) θ =
      WithLp.toLp 2 fun i ↦
        (∑ j ∈ Finset.univ.erase i, J i j * Real.sin (θ i - θ j)) +
          (μ / 2) * Real.sin (2 * θ i) :=
  (hasGradientAt_penalizedIsingObj hJ μ θ).gradient

/-- Coordinate formula for `gradient (penalizedIsingObj J μ) θ i` when `J` is symmetric. -/
@[simp, grind =]
theorem gradient_penalizedIsingObj_apply {J : Matrix V V ℝ} (hJ : J.IsSymm) (μ : ℝ)
    (θ : EuclideanSpace ℝ V) (i : V) :
    gradient (penalizedIsingObj J μ) θ i =
      (∑ j ∈ Finset.univ.erase i, J i j * Real.sin (θ i - θ j)) +
        (μ / 2) * Real.sin (2 * θ i) := by
  rw [gradient_penalizedIsingObj hJ μ θ, PiLp.toLp_apply]

/-- Lower/upper triangular decomposition of `gradient (penalizedIsingObj J μ) θ i` on `Fin n` for a
symmetric coupling matrix `J`:
`-(∑ j ∈ Iio i, J j i * sin(θ j - θ i)) + (∑ j ∈ Ioi i, J i j * sin(θ i - θ j)) + (μ/2)*sin(2θ i)`.
-/
theorem gradient_penalizedIsingObj_fin_apply {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsSymm) (μ : ℝ) (θ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gradient (penalizedIsingObj J μ) θ i =
      -(∑ j ∈ Finset.Iio i, J j i * Real.sin (θ j - θ i)) +
        (∑ j ∈ Finset.Ioi i, J i j * Real.sin (θ i - θ j)) +
        (μ / 2) * Real.sin (2 * θ i) := by
  rw [gradient_penalizedIsingObj_apply hJ μ θ i, fin_erase_eq_Iio_union_Ioi i,
    Finset.sum_union (disjoint_Iio_Ioi_fin i)]
  have hlow :
      (∑ j ∈ Finset.Iio i, J i j * Real.sin (θ i - θ j)) =
        -∑ j ∈ Finset.Iio i, J j i * Real.sin (θ j - θ i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hJ.apply j i, ← neg_sub, Real.sin_neg]; ring
  rw [hlow]

/-- For symmetric `J`, the negative gradient `-gradient (penalizedIsingObj J μ) θ` coincides with
the unit-coupling oscillator-based Ising machine vector field `oimVectorField J 1 (μ / 2) θ`. -/
theorem neg_gradient_penalizedIsingObj_eq_oimVectorField {J : Matrix V V ℝ} (hJ : J.IsSymm)
    (μ : ℝ) (θ : EuclideanSpace ℝ V) :
    -gradient (penalizedIsingObj J μ) θ = oimVectorField J 1 (μ / 2) θ := by
  ext i
  rw [PiLp.neg_apply, gradient_penalizedIsingObj_apply hJ, oimVectorField_apply]
  ring

/-- Equivalence between Euclidean gradient-flow trajectories of `penalizedIsingObj J μ` and
oscillator-based Ising machine trajectories with `K = 1` and `Ks = μ / 2`. -/
theorem isGradientFlowTrajectory_penalizedIsingObj_iff {J : Matrix V V ℝ} (hJ : J.IsSymm)
    (μ : ℝ) (θ : ℝ → EuclideanSpace ℝ V) :
    IsGradientFlowTrajectory (penalizedIsingObj J μ) θ ↔
      IsOIMTrajectory J 1 (μ / 2) θ := by
  simp only [isGradientFlowTrajectory_iff, isOIMTrajectory_iff,
    neg_gradient_penalizedIsingObj_eq_oimVectorField hJ]

/-- For symmetric `J` and arbitrary `K` with `Ks = K * (μ / 2)`, the OIM vector field equals
`(-K) • gradient (penalizedIsingObj J μ) θ`. -/
theorem oimVectorField_eq_neg_smul_gradient_penalizedIsingObj {J : Matrix V V ℝ} (hJ : J.IsSymm)
    {K Ks μ : ℝ} (hKs : Ks = K * (μ / 2)) (θ : EuclideanSpace ℝ V) :
    oimVectorField J K Ks θ = (-K) • gradient (penalizedIsingObj J μ) θ := by
  ext i
  rw [oimVectorField_apply, PiLp.smul_apply, gradient_penalizedIsingObj_apply hJ, smul_eq_mul, hKs]
  ring

/-- When `K ≠ 0` and the sub-harmonic injection-locking ratio satisfies `Ks / K = μ / 2`, the OIM
vector field is `K` times the negative gradient of `penalizedIsingObj J μ`. -/
theorem oimVectorField_eq_smul_neg_gradient_penalizedIsingObj {J : Matrix V V ℝ} (hJ : J.IsSymm)
    {K Ks μ : ℝ} (hK : K ≠ 0) (hKs : Ks / K = μ / 2) (θ : EuclideanSpace ℝ V) :
    oimVectorField J K Ks θ = K • (-gradient (penalizedIsingObj J μ) θ) := by
  have hKs' : Ks = K * (μ / 2) := by rw [← hKs, mul_div_cancel₀ _ hK]
  rw [oimVectorField_eq_neg_smul_gradient_penalizedIsingObj hJ hKs', neg_smul, smul_neg]

/-- When `K ≠ 0` and `Ks / K = μ / 2`, the OIM vector field equals the exact negative gradient of
the rescaled penalized Ising energy `penalizedIsingObj (K • J) (K * μ)`. -/
theorem oimVectorField_eq_neg_gradient_penalizedIsingObj_smul {J : Matrix V V ℝ} (hJ : J.IsSymm)
    {K Ks μ : ℝ} (hK : K ≠ 0) (hKs : Ks / K = μ / 2) (θ : EuclideanSpace ℝ V) :
    oimVectorField J K Ks θ = -gradient (penalizedIsingObj (K • J) (K * μ)) θ := by
  have hKJ : (K • J).IsSymm := Matrix.IsSymm.ext fun i j ↦ by
    simp [Matrix.smul_apply, hJ.apply i j]
  have hKs' : Ks = K * (μ / 2) := by rw [← hKs, mul_div_cancel₀ _ hK]
  ext i
  rw [oimVectorField_apply, PiLp.neg_apply, gradient_penalizedIsingObj_apply hKJ, hKs']
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hsum :
      (∑ j ∈ Finset.univ.erase i, K * J i j * Real.sin (θ i - θ j)) =
        K * ∑ j ∈ Finset.univ.erase i, J i j * Real.sin (θ i - θ j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum]; ring

/-- Time-rescaling equivalence between general OIM trajectories (`K ≠ 0`, `Ks / K = μ / 2`) and
unit-rate Euclidean gradient-flow trajectories `τ ↦ θ (τ / K)` of `penalizedIsingObj J μ`. -/
theorem isOIMTrajectory_iff_isGradientFlowTrajectory_rescaled {J : Matrix V V ℝ} (hJ : J.IsSymm)
    {K Ks μ : ℝ} (hK : K ≠ 0) (hKs : Ks / K = μ / 2) (θ : ℝ → EuclideanSpace ℝ V) :
    IsOIMTrajectory J K Ks θ ↔
      IsGradientFlowTrajectory (penalizedIsingObj J μ) (fun τ ↦ θ (τ / K)) := by
  rw [isOIMTrajectory_iff, isGradientFlowTrajectory_iff]
  constructor
  · intro hθ τ
    have hderiv := hθ (τ / K)
    rw [oimVectorField_eq_smul_neg_gradient_penalizedIsingObj hJ hK hKs] at hderiv
    have hcomp := hderiv.scomp τ ((hasDerivAt_id' τ).div_const K)
    have hsmul :
        (1 / K) • (K • -gradient (penalizedIsingObj J μ) (θ (τ / K))) =
          -gradient (penalizedIsingObj J μ) (θ (τ / K)) := by
      rw [smul_smul, one_div_mul_cancel hK, one_smul]
    rw [Function.comp_def, hsmul] at hcomp
    exact hcomp
  · intro hφ t
    have hderiv := hφ (t * K)
    have hcomp := hderiv.scomp t ((hasDerivAt_id' t).mul_const K)
    have hfun : (fun s : ℝ ↦ θ (s * K / K)) = θ := by
      ext s i; rw [mul_div_cancel_right₀ s hK]
    rw [Function.comp_def, one_mul, hfun, mul_div_cancel_right₀ t hK,
      ← oimVectorField_eq_smul_neg_gradient_penalizedIsingObj hJ hK hKs] at hcomp
    exact hcomp

/-- Exact Lyapunov dissipation identity for OIM trajectories: when `J` is symmetric and
`Ks = K * (μ / 2)`, the time derivative of `penalizedIsingObj J μ (θ s)` along any OIM trajectory
equals `-K * ‖gradient (penalizedIsingObj J μ) (θ t)‖ ^ 2`. -/
theorem hasDerivAt_penalizedIsingObj_comp_oimTrajectory {J : Matrix V V ℝ} (hJ : J.IsSymm)
    {K Ks μ : ℝ} (hKs : Ks = K * (μ / 2)) {θ : ℝ → EuclideanSpace ℝ V}
    (hθ : IsOIMTrajectory J K Ks θ) (t : ℝ) :
    HasDerivAt (fun s ↦ penalizedIsingObj J μ (θ s))
      (-K * ‖gradient (penalizedIsingObj J μ) (θ t)‖ ^ 2) t := by
  have hg : HasFDerivAt (penalizedIsingObj J μ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ V)
        (gradient (penalizedIsingObj J μ) (θ t)))
      (θ t) :=
    (hasGradientAt_penalizedIsingObj hJ μ (θ t)).differentiableAt.hasGradientAt.hasFDerivAt
  have hderiv := hθ t
  rw [oimVectorField_eq_neg_smul_gradient_penalizedIsingObj hJ hKs] at hderiv
  have hcomp := hg.comp_hasDerivAt t hderiv
  have hval :
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ V)
          (gradient (penalizedIsingObj J μ) (θ t))
          ((-K) • gradient (penalizedIsingObj J μ) (θ t)) =
        -K * ‖gradient (penalizedIsingObj J μ) (θ t)‖ ^ 2 := by
    rw [InnerProductSpace.toDual_apply_apply, inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hval] at hcomp
  exact hcomp

/-- Lyapunov monotonicity of `penalizedIsingObj J μ` along OIM trajectories when `0 ≤ K` and
`Ks = K * (μ / 2)`. -/
theorem antitone_penalizedIsingObj_comp_oimTrajectory {J : Matrix V V ℝ} (hJ : J.IsSymm)
    {K Ks μ : ℝ} (hK : 0 ≤ K) (hKs : Ks = K * (μ / 2)) {θ : ℝ → EuclideanSpace ℝ V}
    (hθ : IsOIMTrajectory J K Ks θ) :
    Antitone (fun t ↦ penalizedIsingObj J μ (θ t)) :=
  antitone_of_hasDerivAt_nonpos (hasDerivAt_penalizedIsingObj_comp_oimTrajectory hJ hKs hθ)
    fun _ ↦ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK) (sq_nonneg _)

end GradientEquivalence

/-! ### Non-degenerate antiferromagnetic two-oscillator witness on `Fin 2` -/

section FinTwoWitness

/-- Antiferromagnetic unit-edge coupling matrix `J = -A` on `Fin 2`, with `0` on the diagonal and
`-1` off the diagonal (corresponding to the single-edge Max-Cut graph $K_2$). -/
@[expose] def antiferroEdgeMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else -1

/-- Definitional unfolding of `antiferroEdgeMatrix`. -/
theorem antiferroEdgeMatrix_def :
    antiferroEdgeMatrix = Matrix.of fun i j ↦ if i = j then (0 : ℝ) else -1 :=
  rfl

/-- Entry formula for `antiferroEdgeMatrix i j`. -/
@[simp, grind =]
theorem antiferroEdgeMatrix_apply (i j : Fin 2) :
    antiferroEdgeMatrix i j = if i = j then 0 else -1 :=
  rfl

/-- Symmetry of `antiferroEdgeMatrix`. -/
theorem isSymm_antiferroEdgeMatrix : antiferroEdgeMatrix.IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  simp [antiferroEdgeMatrix_apply, eq_comm]

/-- Anti-phase two-oscillator configuration `(0, π)` in `EuclideanSpace ℝ (Fin 2)`, encoding the
optimal opposite-spin Max-Cut assignment `(+1, -1)` on $K_2$. -/
@[expose] def antiPhasePair : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, Real.pi]

/-- Definitional unfolding of `antiPhasePair`. -/
theorem antiPhasePair_def : antiPhasePair = WithLp.toLp 2 ![0, Real.pi] :=
  rfl

/-- First coordinate of `antiPhasePair`. -/
@[simp, grind =]
theorem antiPhasePair_zero : antiPhasePair 0 = 0 :=
  rfl

/-- Second coordinate of `antiPhasePair`. -/
@[simp, grind =]
theorem antiPhasePair_one : antiPhasePair 1 = Real.pi :=
  rfl

private lemma sin_antiPhasePair_eq_zero (i : Fin 2) : Real.sin (antiPhasePair i) = 0 := by
  fin_cases i <;> simp

/-- The anti-phase configuration `(0, π)` is an equilibrium of `oimVectorField` for the
antiferromagnetic edge coupling `antiferroEdgeMatrix` and all gains `K, Ks`. -/
@[simp, grind =]
theorem oimVectorField_antiferroEdgeMatrix_antiPhasePair (K Ks : ℝ) :
    oimVectorField antiferroEdgeMatrix K Ks antiPhasePair = 0 :=
  oimVectorField_eq_zero_of_sin_eq_zero antiferroEdgeMatrix K Ks sin_antiPhasePair_eq_zero

/-- The Euclidean gradient of `penalizedIsingObj antiferroEdgeMatrix μ` vanishes at the anti-phase
configuration `(0, π)` for every penalty weight `μ`. -/
@[simp, grind =]
theorem gradient_penalizedIsingObj_antiferroEdgeMatrix_antiPhasePair (μ : ℝ) :
    gradient (penalizedIsingObj antiferroEdgeMatrix μ) antiPhasePair = 0 := by
  rw [← neg_eq_zero,
    neg_gradient_penalizedIsingObj_eq_oimVectorField isSymm_antiferroEdgeMatrix,
    oimVectorField_antiferroEdgeMatrix_antiPhasePair]

/-- The constant curve at `antiPhasePair = (0, π)` is a stationary OIM trajectory for
`antiferroEdgeMatrix` and all gains `K, Ks` (including `K > 0` and `Ks = K * (μ / 2)` for `μ > 0`).
-/
theorem isOIMTrajectory_const_antiPhasePair (K Ks : ℝ) :
    IsOIMTrajectory antiferroEdgeMatrix K Ks (fun _ ↦ antiPhasePair) :=
  isOIMTrajectory_const_of_sin_eq_zero antiferroEdgeMatrix K Ks sin_antiPhasePair_eq_zero

/-- Exact ground-state energy `-1` of `penalizedIsingObj antiferroEdgeMatrix μ` at `antiPhasePair`.
-/
@[simp, grind =]
theorem penalizedIsingObj_antiferroEdgeMatrix_antiPhasePair (μ : ℝ) :
    penalizedIsingObj antiferroEdgeMatrix μ antiPhasePair = -1 := by
  rw [penalizedIsingObj_def, Fin.sum_univ_two, Fin.sum_univ_two,
    show Finset.univ.erase (0 : Fin 2) = {1} by decide,
    show Finset.univ.erase (1 : Fin 2) = {0} by decide]
  simp [Real.cos_pi]; ring

/-- Global optimality of `antiPhasePair = (0, π)` for `penalizedIsingObj antiferroEdgeMatrix μ`
whenever the penalty parameter satisfies `0 ≤ μ`. -/
theorem isMinOn_penalizedIsingObj_antiferroEdgeMatrix_antiPhasePair {μ : ℝ} (hμ : 0 ≤ μ) :
    IsMinOn (penalizedIsingObj antiferroEdgeMatrix μ) Set.univ antiPhasePair := by
  intro θ _
  change penalizedIsingObj antiferroEdgeMatrix μ antiPhasePair ≤
    penalizedIsingObj antiferroEdgeMatrix μ θ
  rw [penalizedIsingObj_antiferroEdgeMatrix_antiPhasePair, penalizedIsingObj_def,
    Fin.sum_univ_two, Fin.sum_univ_two, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
    show Finset.univ.erase (1 : Fin 2) = {0} by decide]
  simp only [Finset.sum_singleton, antiferroEdgeMatrix_apply, Fin.isValue, zero_ne_one, ↓reduceIte,
    one_ne_zero]
  have hcos_eq : Real.cos (θ 1 - θ 0) = Real.cos (θ 0 - θ 1) := by rw [← neg_sub, Real.cos_neg]
  have hcos_ge : -1 ≤ Real.cos (θ 0 - θ 1) := Real.neg_one_le_cos (θ 0 - θ 1)
  have hpen_nonneg : 0 ≤ (μ / 2) * (Real.sin (θ 0) ^ 2 + Real.sin (θ 1) ^ 2) :=
    mul_nonneg (by linarith) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [hcos_eq]; linarith

/-- Non-stationary synchronized two-oscillator phase relaxation trajectory on `Fin 2`:
`syncRelaxTraj t = arctan (exp (-2 * t)) • (1, 1)`, relaxing from `(π / 4, π / 4)` at `t = 0`
toward `(0, 0)` as `t → ∞` under unit-gain OIM and gradient-flow dynamics with `μ = 2`. -/
@[expose] noncomputable def syncRelaxTraj (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (Real.arctan (Real.exp (-2 * t))) • WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))

/-- Definitional unfolding of `syncRelaxTraj`. -/
theorem syncRelaxTraj_def (t : ℝ) :
    syncRelaxTraj t =
      (Real.arctan (Real.exp (-2 * t))) • WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)) :=
  rfl

/-- Coordinate formula for `syncRelaxTraj t`. -/
@[simp, grind =]
theorem syncRelaxTraj_apply (t : ℝ) (i : Fin 2) :
    syncRelaxTraj t i = Real.arctan (Real.exp (-2 * t)) := by
  rw [syncRelaxTraj_def, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul, mul_one]

private lemma sin_two_mul_arctan (x : ℝ) :
    Real.sin (2 * Real.arctan x) = 2 * x / (1 + x ^ 2) := by
  have hpos : 0 < 1 + x ^ 2 := by positivity
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  calc
    2 * (x / √(1 + x ^ 2)) * (1 / √(1 + x ^ 2))
      = 2 * ((x * 1) / (√(1 + x ^ 2) * √(1 + x ^ 2))) := by ring
    _ = 2 * x / (1 + x ^ 2) := by rw [Real.mul_self_sqrt hpos.le]; ring

/-- The synchronized relaxation curve `syncRelaxTraj` is a classical solution trajectory of the
unit-gain antiferromagnetic OIM differential equation (`K = 1`, `Ks = 1`). -/
theorem isOIMTrajectory_syncRelaxTraj :
    IsOIMTrajectory antiferroEdgeMatrix 1 1 syncRelaxTraj := by
  rw [isOIMTrajectory_iff]
  intro t
  have hsmul := (((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp.arctan).smul_const
    (WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ))
  refine hsmul.congr_deriv ?_
  ext i
  rw [PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul, oimVectorField_apply]
  have hsum :
      (∑ j ∈ Finset.univ.erase i,
          antiferroEdgeMatrix i j * Real.sin (syncRelaxTraj t i - syncRelaxTraj t j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [syncRelaxTraj_apply, syncRelaxTraj_apply, sub_self, Real.sin_zero, mul_zero]
  rw [hsum, syncRelaxTraj_apply, sin_two_mul_arctan]; ring

/-- The synchronized relaxation curve `syncRelaxTraj` is a classical Euclidean gradient-flow
trajectory of `penalizedIsingObj antiferroEdgeMatrix 2`. -/
theorem isGradientFlowTrajectory_syncRelaxTraj :
    IsGradientFlowTrajectory (penalizedIsingObj antiferroEdgeMatrix 2) syncRelaxTraj := by
  have htwo : (2 : ℝ) / 2 = 1 := by norm_num
  rw [isGradientFlowTrajectory_penalizedIsingObj_iff isSymm_antiferroEdgeMatrix, htwo]
  exact isOIMTrajectory_syncRelaxTraj

/-- Non-stationarity of `syncRelaxTraj`: the states at `t = 0` and `t = 1` are distinct. -/
theorem syncRelaxTraj_zero_ne_one : syncRelaxTraj 0 ≠ syncRelaxTraj 1 := by
  intro h
  have h0 : syncRelaxTraj 0 0 = syncRelaxTraj 1 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  rw [syncRelaxTraj_apply, syncRelaxTraj_apply] at h0
  have htan : Real.exp (-2 * (0 : ℝ)) = Real.exp (-2 * (1 : ℝ)) := by
    simpa only [Real.tan_arctan] using congrArg Real.tan h0
  linarith [Real.exp_injective htan]

/-- At `t = 0`, the Euclidean gradient of `penalizedIsingObj antiferroEdgeMatrix 2` at
`syncRelaxTraj 0` is nonzero. -/
theorem gradient_penalizedIsingObj_syncRelaxTraj_zero_ne_zero :
    gradient (penalizedIsingObj antiferroEdgeMatrix 2) (syncRelaxTraj 0) ≠ 0 := by
  intro h
  have h0 : gradient (penalizedIsingObj antiferroEdgeMatrix 2) (syncRelaxTraj 0) 0 = 0 := by
    rw [h, PiLp.zero_apply]
  rw [gradient_penalizedIsingObj_apply isSymm_antiferroEdgeMatrix] at h0
  have hsum :
      (∑ j ∈ Finset.univ.erase (0 : Fin 2),
          antiferroEdgeMatrix 0 j * Real.sin (syncRelaxTraj 0 0 - syncRelaxTraj 0 j)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [syncRelaxTraj_apply, syncRelaxTraj_apply, sub_self, Real.sin_zero, mul_zero]
  rw [hsum, syncRelaxTraj_apply, sin_two_mul_arctan, mul_zero, Real.exp_zero] at h0
  norm_num at h0

private lemma penalizedIsingObj_syncRelaxTraj_eq (t : ℝ) :
    penalizedIsingObj antiferroEdgeMatrix 2 (syncRelaxTraj t) =
      1 + 2 * (Real.exp (-2 * t) ^ 2 / (1 + Real.exp (-2 * t) ^ 2)) := by
  rw [penalizedIsingObj_fin_eq isSymm_antiferroEdgeMatrix, Fin.sum_univ_two, Fin.sum_univ_two,
    show Finset.Ioi (0 : Fin 2) = {1} by decide, show Finset.Ioi (1 : Fin 2) = ∅ by decide]
  simp only [Finset.sum_singleton, Finset.sum_empty, antiferroEdgeMatrix_apply, Fin.isValue,
    zero_ne_one, ↓reduceIte, syncRelaxTraj_apply, sub_self, Real.cos_zero, Real.sin_sq_arctan]
  ring

/-- Strict Lyapunov energy decrease of `penalizedIsingObj antiferroEdgeMatrix 2` along the
non-stationary trajectory `syncRelaxTraj` between `t = 0` and `t = 1`. -/
theorem penalizedIsingObj_syncRelaxTraj_strict_decrease :
    penalizedIsingObj antiferroEdgeMatrix 2 (syncRelaxTraj 1) <
      penalizedIsingObj antiferroEdgeMatrix 2 (syncRelaxTraj 0) := by
  rw [penalizedIsingObj_syncRelaxTraj_eq, penalizedIsingObj_syncRelaxTraj_eq, mul_zero,
    Real.exp_zero]
  have hsq : Real.exp (-2 * (1 : ℝ)) ^ 2 < 1 := by
    rw [sq, ← Real.exp_add]; exact Real.exp_lt_one_iff.mpr (by norm_num)
  have hdiv :
      2 * (Real.exp (-2 * (1 : ℝ)) ^ 2 / (1 + Real.exp (-2 * (1 : ℝ)) ^ 2)) < 1 := by
    rw [← mul_div_assoc, div_lt_one (by positivity)]; linarith
  linarith [show (1 + 2 * ((1 : ℝ) ^ 2 / (1 + 1 ^ 2)) : ℝ) = 2 by norm_num]

end FinTwoWitness

end

end Papers.arxiv_2305_08536
