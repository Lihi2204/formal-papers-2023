module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John Cao, Muhammad Umar B. Niazi, Matthieu Barreau, and Karl Henrik Johansson, "Sensor Fault
Detection and Isolation in Autonomous Nonlinear Systems Using Neural Network-Based Observers",
arXiv:2304.08837 (v1), https://arxiv.org/abs/2304.08837. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.Control.Controllability.Hautus
public import Papers.arxiv_2304_08837.ResidualBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Remark 2 Approximation Error Bounds and Non-Vacuity Witnesses

Approximation error boundedness results from Remark 2 (following Assumption 2) and non-degenerate
intended-domain witnesses for neural network-based Kazantzis-Kravaris/Luenberger (NN-KKL)
observer fault detection and isolation.

## Main declarations

1. **Remark 2 approximation error bounds and uniform injectivity**:
   `Papers.arxiv_2304_08837.norm_approxError_le_of_map_zero`,
   `Papers.arxiv_2304_08837.isUniformlyInjectiveOn_leftInv_of_lipschitz`,
   `Papers.arxiv_2304_08837.isBounded_of_mapsTo_of_isUniformlyInjectiveOn`,
   `Papers.arxiv_2304_08837.isBounded_image_of_isUniformlyInjectiveOn`,
   `Papers.arxiv_2304_08837.exists_bound_approxError_of_isBounded`,
   `Papers.arxiv_2304_08837.exists_bound_invApproxError_of_isBounded`,
   `Papers.arxiv_2304_08837.exists_bound_invApproxError_on_image_of_isBounded`, and
   `Papers.arxiv_2304_08837.exists_remark2_nonzero_origin_counterexample`.
2. **Non-vacuity witnesses**:
   `Papers.arxiv_2304_08837.exists_nontrivial_assumptions_witness` and
   `Papers.arxiv_2304_08837.exists_joint_residual_bounds_witness`.

## Source correspondence

- Paper: John Cao, M. Umar B. Niazi, Matthieu Barreau, and Karl Henrik Johansson,
  "Sensor Fault Detection and Isolation in Autonomous Nonlinear Systems Using Neural Network-Based
  Observers", `arXiv:2304.08837v1`.
- Assumption 2 and Remark 2: `norm_approxError_le_of_map_zero`,
  `isUniformlyInjectiveOn_leftInv_of_lipschitz`, `isBounded_of_mapsTo_of_isUniformlyInjectiveOn`,
  `isBounded_image_of_isUniformlyInjectiveOn`, `exists_bound_approxError_of_isBounded`,
  `exists_bound_invApproxError_of_isBounded`, `exists_bound_invApproxError_on_image_of_isBounded`,
  and `exists_remark2_nonzero_origin_counterexample`.
- Section II, Proposition 1, Lemma 1, Proposition 2: `exists_nontrivial_assumptions_witness` and
  `exists_joint_residual_bounds_witness`.
-/

public section

namespace Papers.arxiv_2304_08837

open Filter MeasureTheory Metric Set
open scoped Matrix Matrix.Norms.L2Operator

/-! ## 1. Remark 2 Approximation Error Bounds and Origin-Shift Counterexample -/

section Remark2ApproxBounds

private lemma exists_radius_of_isBounded {E : Type*} [SeminormedAddCommGroup E]
    {X : Set E} (hX : Bornology.IsBounded X) {x₀ : E} (hx₀ : x₀ ∈ X) :
    ∃ R, 0 ≤ R ∧ ∀ x ∈ X, ‖x - x₀‖ ≤ R := by
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall x₀).mp hX
  have hR0 : 0 ≤ R := by simpa [mem_closedBall, dist_self] using hR hx₀
  exact ⟨R, hR0, fun x hx ↦ by simpa [mem_closedBall, dist_eq_norm] using hR hx⟩

private lemma norm_sub_image_le_of_isUniformlyInjectiveOn {nx nz : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin nx))}
    {T : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nz)}
    {TStar : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin nx)}
    {ρStar : ℝ → ℝ}
    (hinv : ∀ x ∈ X, TStar (T x) = x)
    (hunif : IsUniformlyInjectiveOn (T '' X) TStar ρStar)
    {x₀ x : EuclideanSpace ℝ (Fin nx)} (hx₀ : x₀ ∈ X) (hx : x ∈ X)
    {R : ℝ} (hR0 : 0 ≤ R) (hxR : ‖x - x₀‖ ≤ R) :
    ‖T x - T x₀‖ ≤ ρStar R := by
  calc
    ‖T x - T x₀‖ ≤ ρStar ‖TStar (T x) - TStar (T x₀)‖ :=
      hunif.norm_sub_le (mem_image_of_mem T hx) (mem_image_of_mem T hx₀)
    _ = ρStar ‖x - x₀‖ := by rw [hinv x hx, hinv x₀ hx₀]
    _ ≤ ρStar R := hunif.isClassK.monotoneOn (norm_nonneg _) hR0 hxR

/-- Pointwise bound on the forward approximation error when $0 \in \mathcal{X}$ and both
$\mathcal{T}$ and $\hat{\mathcal{T}}_\theta$ vanish at $0$:
$\|\mathcal{T}(x) - \hat{\mathcal{T}}_\theta(x)\| \le \rho^*(\|x\|) + \ell_\theta \|x\|$. -/
theorem norm_approxError_le_of_map_zero {nx nz : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin nx))}
    {T THat : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nz)}
    {TStar : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin nx)}
    {ρStar : ℝ → ℝ} {lθ : ℝ}
    (h0 : (0 : EuclideanSpace ℝ (Fin nx)) ∈ X)
    (hT0 : T 0 = 0) (hTHat0 : THat 0 = 0)
    (hinv : ∀ x ∈ X, TStar (T x) = x)
    (hunif : IsUniformlyInjectiveOn (T '' X) TStar ρStar)
    (hlip : ∀ x ∈ X, ∀ y ∈ X, ‖THat x - THat y‖ ≤ lθ * ‖x - y‖) :
    ∀ x ∈ X, ‖approxError T THat x‖ ≤ ρStar ‖x‖ + lθ * ‖x‖ := by
  intro x hx
  have hT : ‖T x‖ ≤ ρStar ‖x‖ := by
    have h1 := hunif.norm_sub_le (mem_image_of_mem T hx) (mem_image_of_mem T h0)
    rw [hinv x hx, hinv 0 h0, hT0, sub_zero, sub_zero] at h1
    exact h1
  have hTHat : ‖THat x‖ ≤ lθ * ‖x‖ := by
    simpa only [hTHat0, sub_zero] using hlip x hx 0 h0
  rw [approxError_def]
  exact (norm_sub_le (T x) (THat x)).trans (add_le_add hT hTHat)

/-- If $\mathcal{T}$ is $L$-Lipschitz on $\mathcal{X}$ with $L > 0$ and $\mathcal{T}^*$ is a
left inverse of $\mathcal{T}$ on $\mathcal{X}$, then $\mathcal{T}^*$ is uniformly injective on
$\mathcal{T}(\mathcal{X})$ with linear class-$\mathcal{K}$ modulus $r \mapsto L r$. -/
theorem isUniformlyInjectiveOn_leftInv_of_lipschitz {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {X : Set E} {T : E → F} {TStar : F → E} {L : ℝ}
    (hL : 0 < L)
    (hinv : ∀ x ∈ X, TStar (T x) = x)
    (hlip : ∀ x ∈ X, ∀ y ∈ X, ‖T x - T y‖ ≤ L * ‖x - y‖) :
    IsUniformlyInjectiveOn (T '' X) TStar (fun r ↦ L * r) := by
  rw [isUniformlyInjectiveOn_def]
  refine ⟨ODE.isClassK_mul_left hL, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [hinv x hx, hinv y hy]
  exact hlip x hx y hy

/-- If $\mathcal{X}$ is bounded, $\mathcal{T}^*$ maps $\mathcal{Z}$ into $\mathcal{X}$, and
$\mathcal{T}^*$ is uniformly injective on $\mathcal{Z}$, then $\mathcal{Z}$ is bounded. -/
theorem isBounded_of_mapsTo_of_isUniformlyInjectiveOn {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {X : Set E} {Z : Set F} {TStar : F → E} {ρStar : ℝ → ℝ}
    (hX : Bornology.IsBounded X)
    (hmaps : MapsTo TStar Z X)
    (hunif : IsUniformlyInjectiveOn Z TStar ρStar) :
    Bornology.IsBounded Z := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp
  obtain ⟨R, hR0, hR⟩ := exists_radius_of_isBounded hX (hmaps hz₀)
  rw [isBounded_iff_subset_closedBall z₀]
  refine ⟨ρStar R, fun z hz ↦ ?_⟩
  rw [mem_closedBall, dist_eq_norm]
  calc
    ‖z - z₀‖ ≤ ρStar ‖TStar z - TStar z₀‖ := hunif.norm_sub_le hz hz₀
    _ ≤ ρStar R := hunif.isClassK.monotoneOn (norm_nonneg _) hR0 (hR (TStar z) (hmaps hz))

/-- If $\mathcal{X}$ is bounded, $\mathcal{T}^*$ is a left inverse of $\mathcal{T}$ on
$\mathcal{X}$, and $\mathcal{T}^*$ is uniformly injective on $\mathcal{T}(\mathcal{X})$, then
$\mathcal{T}(\mathcal{X})$ is bounded. -/
theorem isBounded_image_of_isUniformlyInjectiveOn {nx nz : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin nx))}
    {T : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nz)}
    {TStar : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin nx)}
    {ρStar : ℝ → ℝ}
    (hX : Bornology.IsBounded X)
    (hinv : ∀ x ∈ X, TStar (T x) = x)
    (hunif : IsUniformlyInjectiveOn (T '' X) TStar ρStar) :
    Bornology.IsBounded (T '' X) :=
  isBounded_of_mapsTo_of_isUniformlyInjectiveOn hX
    (by rintro _ ⟨x, hx, rfl⟩; rwa [hinv x hx]) hunif

/-- Uniform boundedness of the forward approximation error on any bounded set $\mathcal{X}$,
without assuming $0 \in \mathcal{X}$ or vanishing at $0$. -/
theorem exists_bound_approxError_of_isBounded {nx nz : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin nx))}
    {T THat : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nz)}
    {TStar : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin nx)}
    {ρStar : ℝ → ℝ} {lθ : ℝ}
    (hX : Bornology.IsBounded X)
    (hinv : ∀ x ∈ X, TStar (T x) = x)
    (hunif : IsUniformlyInjectiveOn (T '' X) TStar ρStar)
    (hlip : ∀ x ∈ X, ∀ y ∈ X, ‖THat x - THat y‖ ≤ lθ * ‖x - y‖) :
    ∃ C, ∀ x ∈ X, ‖approxError T THat x‖ ≤ C := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun _ h ↦ h.elim⟩
  obtain ⟨R, hR0, hR⟩ := exists_radius_of_isBounded hX hx₀
  refine ⟨ρStar R + ‖T x₀ - THat x₀‖ + max lθ 0 * R, fun x hx ↦ ?_⟩
  have hT := norm_sub_image_le_of_isUniformlyInjectiveOn hinv hunif hx₀ hx hR0 (hR x hx)
  have hTHat : ‖THat x - THat x₀‖ ≤ max lθ 0 * R := by
    calc
      ‖THat x - THat x₀‖ ≤ lθ * ‖x - x₀‖ := hlip x hx x₀ hx₀
      _ ≤ max lθ 0 * ‖x - x₀‖ := mul_le_mul_of_nonneg_right (le_max_left lθ 0) (norm_nonneg _)
      _ ≤ max lθ 0 * R := mul_le_mul_of_nonneg_left (hR x hx) (le_max_right lθ 0)
  have hsplit : T x - THat x = (T x - T x₀) + (T x₀ - THat x₀) - (THat x - THat x₀) := by abel
  rw [approxError_def, hsplit]
  calc
    ‖(T x - T x₀) + (T x₀ - THat x₀) - (THat x - THat x₀)‖
        ≤ ‖(T x - T x₀) + (T x₀ - THat x₀)‖ + ‖THat x - THat x₀‖ := norm_sub_le _ _
    _ ≤ (‖T x - T x₀‖ + ‖T x₀ - THat x₀‖) + ‖THat x - THat x₀‖ :=
          add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ρStar R + ‖T x₀ - THat x₀‖ + max lθ 0 * R := by linarith

/-- Uniform boundedness of the inverse approximation error across the entire latent domain
$\mathcal{Z}$ whenever $\mathcal{X}$ is bounded, $\mathcal{T}^*(\mathcal{Z}) \subseteq \mathcal{X}$,
$\mathcal{T}^*$ is uniformly injective on $\mathcal{Z}$, and $\hat{\mathcal{T}}^*_\eta$ is
Lipschitz on $\mathcal{Z}$. -/
theorem exists_bound_invApproxError_of_isBounded {nx nz : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin nx))}
    {Z : Set (EuclideanSpace ℝ (Fin nz))}
    {TStar TStarHat : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin nx)}
    {ρStar : ℝ → ℝ} {lη : ℝ}
    (hX : Bornology.IsBounded X)
    (hmaps : MapsTo TStar Z X)
    (hunif : IsUniformlyInjectiveOn Z TStar ρStar)
    (hlip : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, ‖TStarHat z₁ - TStarHat z₂‖ ≤ lη * ‖z₁ - z₂‖) :
    ∃ C, ∀ z ∈ Z, ‖invApproxError TStar TStarHat z‖ ≤ C := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨0, fun _ h ↦ h.elim⟩
  obtain ⟨R, hR0, hR⟩ := exists_radius_of_isBounded hX (hmaps hz₀)
  refine ⟨R + ‖TStar z₀ - TStarHat z₀‖ + max lη 0 * ρStar R, fun z hz ↦ ?_⟩
  have hTStar : ‖TStar z - TStar z₀‖ ≤ R := hR (TStar z) (hmaps hz)
  have hzdist : ‖z - z₀‖ ≤ ρStar R := by
    calc
      ‖z - z₀‖ ≤ ρStar ‖TStar z - TStar z₀‖ := hunif.norm_sub_le hz hz₀
      _ ≤ ρStar R := hunif.isClassK.monotoneOn (norm_nonneg _) hR0 hTStar
  have hTStarHat : ‖TStarHat z - TStarHat z₀‖ ≤ max lη 0 * ρStar R := by
    calc
      ‖TStarHat z - TStarHat z₀‖ ≤ lη * ‖z - z₀‖ := hlip z hz z₀ hz₀
      _ ≤ max lη 0 * ‖z - z₀‖ := mul_le_mul_of_nonneg_right (le_max_left lη 0) (norm_nonneg _)
      _ ≤ max lη 0 * ρStar R := mul_le_mul_of_nonneg_left hzdist (le_max_right lη 0)
  have hsplit : TStar z - TStarHat z =
      (TStar z - TStar z₀) + (TStar z₀ - TStarHat z₀) - (TStarHat z - TStarHat z₀) := by abel
  rw [invApproxError_def, hsplit]
  calc
    ‖(TStar z - TStar z₀) + (TStar z₀ - TStarHat z₀) - (TStarHat z - TStarHat z₀)‖
        ≤ ‖(TStar z - TStar z₀) + (TStar z₀ - TStarHat z₀)‖ +
          ‖TStarHat z - TStarHat z₀‖ := norm_sub_le _ _
    _ ≤ (‖TStar z - TStar z₀‖ + ‖TStar z₀ - TStarHat z₀‖) +
          ‖TStarHat z - TStarHat z₀‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ R + ‖TStar z₀ - TStarHat z₀‖ + max lη 0 * ρStar R := by linarith

/-- Uniform boundedness of the inverse approximation error on $\mathcal{T}(\mathcal{X})$ for any
bounded set $\mathcal{X}$, assuming $\mathcal{T}^*$ is a uniformly injective left inverse of
$\mathcal{T}$ on $\mathcal{T}(\mathcal{X})$ and $\hat{\mathcal{T}}^*_\eta$ is Lipschitz on
$\mathcal{Z} \supseteq \mathcal{T}(\mathcal{X})$. -/
theorem exists_bound_invApproxError_on_image_of_isBounded {nx nz : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin nx))}
    {Z : Set (EuclideanSpace ℝ (Fin nz))}
    {T : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nz)}
    {TStar TStarHat : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin nx)}
    {ρStar : ℝ → ℝ} {lη : ℝ}
    (hX : Bornology.IsBounded X)
    (hXZ : T '' X ⊆ Z)
    (hinv : ∀ x ∈ X, TStar (T x) = x)
    (hunif : IsUniformlyInjectiveOn (T '' X) TStar ρStar)
    (hlip : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, ‖TStarHat z₁ - TStarHat z₂‖ ≤ lη * ‖z₁ - z₂‖) :
    ∃ C, ∀ z ∈ T '' X, ‖invApproxError TStar TStarHat z‖ ≤ C :=
  exists_bound_invApproxError_of_isBounded hX
    (by rintro _ ⟨x, hx, rfl⟩; rwa [hinv x hx])
    hunif
    (fun z₁ hz₁ z₂ hz₂ ↦ hlip z₁ (hXZ hz₁) z₂ (hXZ hz₂))

private lemma norm_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]

/-- **Origin-shift counterexample for the unshifted pointwise approximation-error inequality.**
On the compact state set `X = closedBall 0 1 ⊂ ℝ¹` with compact image `Z = T(X) ⊂ ℝ³`, the affine
embedding `T(x) = (x₀ + 1, 0, 0)`, left inverse `T^*(z) = (z₀ - 1)`, and neural-network
approximations `T̂_θ(x) = (x₀, 0, 0)` and `T̂^*_η = T^*` satisfy Lipschitzness (`0 < ℓ_θ = 1`,
`0 < ℓ_η = 1`), uniform injectivity of `T` and `T^*` (`ρ = ρ^* = id`), and the left-inverse
property `T^*(T(x)) = x` with `T^*(z) ∈ X` on `Z`, yet at `x = 0 ∈ X` we have
`‖T(0) - T̂_θ(0)‖ = 1 > 0 = ρ^*(‖0‖) + ℓ_θ ‖0‖` (showing that the pointwise bound
`‖T(x) - T̂_θ(x)‖ ≤ ρ^*(‖x‖) + ℓ_θ ‖x‖` requires `T(0) = 0` and `T̂_θ(0) = 0`, whereas
`exists_bound_approxError_of_isBounded` establishes uniform boundedness on compact sets without
origin vanishing). -/
theorem exists_remark2_nonzero_origin_counterexample :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 1)))
      (Z : Set (EuclideanSpace ℝ (Fin 3)))
      (T THat : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 3))
      (TStar TStarHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 1))
      (ρ ρStar : ℝ → ℝ) (lθ lη : ℝ),
      IsCompact X ∧ IsCompact Z ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ X ∧
      Z = T '' X ∧ 0 < lθ ∧ 0 < lη ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), TStar (T x) = x) ∧
      (∀ z ∈ Z, TStar z ∈ X) ∧
      (∀ x ∈ X, ∀ y ∈ X, ‖THat x - THat y‖ ≤ lθ * ‖x - y‖) ∧
      (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, ‖TStarHat z₁ - TStarHat z₂‖ ≤ lη * ‖z₁ - z₂‖) ∧
      IsUniformlyInjectiveOn X T ρ ∧
      IsUniformlyInjectiveOn Z TStar ρStar ∧
      ρStar ‖(0 : EuclideanSpace ℝ (Fin 1))‖ + lθ * ‖(0 : EuclideanSpace ℝ (Fin 1))‖ <
        ‖approxError T THat 0‖ := by
  let X : Set (EuclideanSpace ℝ (Fin 1)) := closedBall 0 1
  let T : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ WithLp.toLp 2 ![x 0 + 1, 0, 0]
  let Z : Set (EuclideanSpace ℝ (Fin 3)) := T '' X
  let THat : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ WithLp.toLp 2 ![x 0, 0, 0]
  let TStar : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 1) :=
    fun z ↦ WithLp.toLp 2 ![z 0 - 1]
  have hT_cont : Continuous T := by
    let e : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm
    have hp : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 + 1) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous).add continuous_const
    have hcomp : T = fun x ↦ e ![x 0 + 1, 0, 0] := rfl
    rw [hcomp]
    refine e.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · dsimp only [Matrix.cons_val_zero]
      exact hp
    · exact continuous_const
    · exact continuous_const
  have hT_dist : ∀ x y : EuclideanSpace ℝ (Fin 1), ‖T x - T y‖ = ‖x - y‖ := by
    intro x y
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, norm_fin_one]
    simp only [T, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, add_sub_add_right_eq_sub, sub_self, norm_zero,
      Real.norm_eq_abs]
    have hsq : |x 0 - y 0| ^ 2 + 0 ^ 2 + 0 ^ 2 = |x 0 - y 0| ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (abs_nonneg _)]
  have hTHat_dist : ∀ x y : EuclideanSpace ℝ (Fin 1), ‖THat x - THat y‖ = ‖x - y‖ := by
    intro x y
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, norm_fin_one]
    simp only [THat, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sub_self, norm_zero,
      Real.norm_eq_abs]
    have hsq : |x 0 - y 0| ^ 2 + 0 ^ 2 + 0 ^ 2 = |x 0 - y 0| ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (abs_nonneg _)]
  have hinv : ∀ x : EuclideanSpace ℝ (Fin 1), TStar (T x) = x := by
    intro x
    ext i
    fin_cases i
    simp [T, TStar]
  refine ⟨X, Z, T, THat, TStar, TStar, id, id, 1, 1,
    isCompact_closedBall 0 1, (isCompact_closedBall 0 1).image hT_cont,
    mem_closedBall_self (by norm_num), rfl, by norm_num, by norm_num, hinv,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rwa [hinv x]
  · intro x _ y _
    rw [one_mul, hTHat_dist x y]
  · intro z₁ _ z₂ _
    rw [one_mul, norm_fin_one]
    have h0 : (TStar z₁ - TStar z₂) 0 = (z₁ - z₂) 0 := by
      simp only [TStar, PiLp.sub_apply, Matrix.cons_val_zero]
      ring
    rw [h0]
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (z₁ - z₂) 0
  · rw [isUniformlyInjectiveOn_def]
    exact ⟨ODE.isClassK_id, fun x _ y _ ↦ by rw [id_eq, hT_dist x y]⟩
  · rw [isUniformlyInjectiveOn_def]
    refine ⟨ODE.isClassK_id, ?_⟩
    rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩
    rw [id_eq, hinv x, hinv y, hT_dist x y]
  · rw [norm_zero, id_eq, mul_zero, add_zero, approxError_def, EuclideanSpace.norm_eq,
      Fin.sum_univ_three]
    simp [T, THat]

end Remark2ApproxBounds

/-! ## 2. Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete non-degenerate witness on $\mathbb{R}^2 \to \mathbb{R}^3$ showing that the system
dynamics, fault-free output, essential noise bounds, bounded noise effect, observer trajectory,
Lipschitz neural-network approximations, and uniform injectivity of both $\mathcal{T}$ and
$\mathcal{T}^*$ are jointly satisfiable with nonzero noise and nonzero approximation errors. -/
theorem exists_nontrivial_assumptions_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (w x xBar : ℝ → EuclideanSpace ℝ (Fin 2))
      (v ζ : ℝ → EuclideanSpace ℝ (Fin 2))
      (φ : ℝ → Fin 2 → ℝ)
      (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 2) ℝ)
      (zHat : ℝ → EuclideanSpace ℝ (Fin 3))
      (T THat : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
      (TStar TStarHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (X : Set (EuclideanSpace ℝ (Fin 2)))
      (ψ ρ ρStar : ℝ → ℝ) (wBar vBar lθ lη : ℝ),
      0 < wBar ∧ 0 < vBar ∧ 0 < lθ ∧ 0 < lη ∧
      Bornology.IsBounded X ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ X ∧
      IsSystemTrajectory f w x ∧
      IsSystemTrajectory f (fun _ ↦ 0) xBar ∧
      IsFaultIndicator φ ∧
      IsFaultFree φ ζ ∧
      IsEssBounded w wBar ∧
      IsEssBounded v vBar ∧
      IsCoordEssBounded v vBar ∧
      HasBoundedNoiseEffect x xBar ψ wBar ∧
      IsObserverTrajectory A B (measuredOutput h φ x v ζ) zHat ∧
      (∀ u ∈ X, TStar (T u) = u) ∧
      (∀ u ∈ X, ∀ u' ∈ X, ‖THat u - THat u'‖ ≤ lθ * ‖u - u'‖) ∧
      (∀ z ∈ T '' X, ∀ z' ∈ T '' X, ‖TStarHat z - TStarHat z'‖ ≤ lη * ‖z - z'‖) ∧
      IsUniformlyInjectiveOn X T ρ ∧
      IsUniformlyInjectiveOn (T '' X) TStar ρStar ∧
      (∃ u ∈ X, approxError T THat u ≠ 0) ∧
      (∃ z ∈ T '' X, invApproxError TStar TStarHat z ≠ 0) := by
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun u ↦ -u
  let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let w₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 4 : ℝ), -(1 / 4 : ℝ)]
  let w : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ w₀
  let v : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ v₀
  let ζ : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let φ : ℝ → Fin 2 → ℝ := fun _ _ ↦ 1
  let xBar : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.exp (-t) • x₀
  let x : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ Real.exp (-t) • x₀ + (1 - Real.exp (-t)) • w₀
  let A : Matrix (Fin 3) (Fin 3) ℝ := -(1 : Matrix (Fin 3) (Fin 3) ℝ)
  let B : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0
  let zHat : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
    (t * Real.exp (-t)) • B.toEuclideanLin (x₀ - w₀) +
      (1 - Real.exp (-t)) • B.toEuclideanLin (w₀ + v₀)
  let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun u ↦ WithLp.toLp 2 ![u 0, u 1, (1 / 2 : ℝ) * u 0]
  let THat : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun u ↦ WithLp.toLp 2 ![u 0, u 1, 0]
  let TStar : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ WithLp.toLp 2 ![z 0, z 1]
  let TStarHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ WithLp.toLp 2 ![(9 / 10 : ℝ) * z 0, (9 / 10 : ℝ) * z 1]
  let X : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1
  refine ⟨f, h, w, x, xBar, v, ζ, φ, A, B, zHat, T, THat, TStar, TStarHat, X,
    id, id, (fun r ↦ 2 * r), 1, 1, 1, (9 / 10 : ℝ), ?_⟩
  have hexp : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := fun t ↦ by
    simpa only [mul_neg_one] using (hasDerivAt_neg t).exp
  have h1mexp : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-t)) t :=
    fun t ↦ by simpa only [neg_neg] using (hexp t).const_sub (1 : ℝ)
  have htmexp : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s * Real.exp (-s))
      (Real.exp (-t) - t * Real.exp (-t)) t := fun t ↦ by
    simpa only [id_eq, one_mul, mul_neg, sub_eq_add_neg] using (hasDerivAt_id t).fun_mul (hexp t)
  have hw0_norm : ‖w₀‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h4 : (‖w₀ 0‖ ^ 2 + ‖w₀ 1‖ ^ 2 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num [w₀]
    rw [h4, Real.sqrt_sq (by norm_num)]
  have hv0_norm : ‖v₀‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hsq : (‖v₀ 0‖ ^ 2 + ‖v₀ 1‖ ^ 2 : ℝ) ≤ 1 := by norm_num [v₀]
    exact (Real.sqrt_le_sqrt hsq).trans_eq Real.sqrt_one
  have hv_ess : IsEssBounded v 1 :=
    IsEssBounded.of_forall_norm_le aestronglyMeasurable_const (fun _ ↦ hv0_norm)
  have hx0_mem : x₀ ∈ X := by
    rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num [x₀]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    isBounded_closedBall, mem_closedBall_self (by norm_num),
    ?_, ?_, ?_, ?_, ?_, hv_ess, hv_ess.isCoordEssBounded, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isSystemTrajectory_iff]
    intro t _
    have hd := ((hexp t).smul_const x₀).add ((h1mexp t).smul_const w₀)
    convert hd using 1
    simp only [f, x, w]
    module
  · rw [isSystemTrajectory_iff]
    intro t _
    have hd := (hexp t).smul_const x₀
    convert hd using 1
    simp only [f, xBar, add_zero, neg_smul]
  · rw [isFaultIndicator_iff]
    intro _ _; exact Or.inr rfl
  · rw [isFaultFree_iff]
    intro _; exact ⟨fun _ ↦ rfl, rfl⟩
  · exact IsEssBounded.of_forall_norm_le aestronglyMeasurable_const
      (fun _ ↦ by simp only [w, hw0_norm]; norm_num)
  · rw [hasBoundedNoiseEffect_iff]
    refine ⟨ODE.isClassKInf_id, fun t ht ↦ ?_⟩
    have hdiff : x t - xBar t = (1 - Real.exp (-t)) • w₀ := by
      simp only [x, xBar, add_sub_cancel_left]
    rw [hdiff, norm_smul, hw0_norm, Real.norm_eq_abs, id_eq]
    have hle1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hpos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    rw [abs_of_nonneg (by linarith)]
    linarith
  · rw [isObserverTrajectory_iff]
    intro t _
    have hd := ((htmexp t).smul_const (B.toEuclideanLin (x₀ - w₀))).add
      ((h1mexp t).smul_const (B.toEuclideanLin (w₀ + v₀)))
    have hff : IsFaultFreeAt φ ζ t := isFaultFreeAt_iff.mpr ⟨fun _ ↦ rfl, rfl⟩
    have hy : measuredOutput h φ x v ζ t =
        Real.exp (-t) • (x₀ - w₀) + (w₀ + v₀) := by
      rw [measuredOutput_of_isFaultFreeAt h φ x v ζ hff]
      simp only [h, id_eq, x, v]
      module
    have hA : ∀ z : EuclideanSpace ℝ (Fin 3), A.toEuclideanLin z = -z := by
      intro z
      simp only [A, map_neg, Matrix.toLpLin_one, LinearMap.neg_apply, LinearMap.id_apply]
    convert hd using 1
    rw [hA, hy, map_add, map_smul]
    simp only [zHat]
    module
  · intro u _
    ext i
    fin_cases i <;> rfl
  · intro u _ u' _
    rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Fin.sum_univ_three, Fin.sum_univ_two]
    simp only [THat, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sub_self, norm_zero, sq, mul_zero,
      add_zero, le_rfl]
  · intro z _ z' _
    have hsub : TStarHat z - TStarHat z' = (9 / 10 : ℝ) • (TStar z - TStar z') := by
      ext i; fin_cases i <;> (simp [TStarHat, TStar]; ring)
    have hproj : ‖TStar z - TStar z'‖ ≤ ‖z - z'‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_three]
      apply Real.sqrt_le_sqrt
      simp only [TStar, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [sq_nonneg ‖z 2 - z' 2‖]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10)]
    exact mul_le_mul_of_nonneg_left hproj (by norm_num)
  · refine isUniformlyInjectiveOn_iff.mpr ⟨ODE.isClassK_id, fun u _ u' _ ↦ ?_⟩
    rw [id_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Fin.sum_univ_two, Fin.sum_univ_three]
    apply Real.sqrt_le_sqrt
    simp only [T, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linarith [sq_nonneg ‖(1 / 2 : ℝ) * u 0 - (1 / 2 : ℝ) * u' 0‖]
  · refine isUniformlyInjectiveOn_leftInv_of_lipschitz (by norm_num)
      (fun u _ ↦ by ext i; fin_cases i <;> rfl) fun u _ u' _ ↦ ?_
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_two]
    have hle : ‖(T u - T u') 0‖ ^ 2 + ‖(T u - T u') 1‖ ^ 2 + ‖(T u - T u') 2‖ ^ 2 ≤
        (2 : ℝ) ^ 2 * (‖(u - u') 0‖ ^ 2 + ‖(u - u') 1‖ ^ 2) := by
      simp only [T, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, ← mul_sub,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      nlinarith [sq_nonneg |u 0 - u' 0|, sq_nonneg |u 1 - u' 1|]
    calc
      Real.sqrt (‖(T u - T u') 0‖ ^ 2 + ‖(T u - T u') 1‖ ^ 2 + ‖(T u - T u') 2‖ ^ 2)
          ≤ Real.sqrt ((2 : ℝ) ^ 2 * (‖(u - u') 0‖ ^ 2 + ‖(u - u') 1‖ ^ 2)) :=
            Real.sqrt_le_sqrt hle
      _ = 2 * Real.sqrt (‖(u - u') 0‖ ^ 2 + ‖(u - u') 1‖ ^ 2) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  · refine ⟨x₀, hx0_mem, fun heq ↦ ?_⟩
    have h2 : approxError T THat x₀ 2 = 0 := by rw [heq]; rfl
    simp only [approxError_apply, T, THat, x₀, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2
    norm_num at h2
  · refine ⟨T x₀, mem_image_of_mem T hx0_mem, fun heq ↦ ?_⟩
    have h0 : invApproxError TStar TStarHat (T x₀) 0 = 0 := by rw [heq]; rfl
    simp only [invApproxError_apply, T, TStar, TStarHat, x₀, Matrix.cons_val_zero] at h0
    norm_num at h0

private lemma hasDerivAt_exp_neg_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-a * s)) (-a * Real.exp (-a * t)) t := by
  refine (((hasDerivAt_id t).const_mul (-a)).exp).congr_deriv ?_
  simp only [id_eq]; ring

private lemma toEuclideanLin_diagonal_apply {n : ℕ} (d : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (Matrix.diagonal d).toEuclideanLin x j = d j * x j := by
  change ((Matrix.diagonal d) *ᵥ x.ofLp) j = d j * x j
  simp [Matrix.mulVec_diagonal]

private lemma isControllable_one_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.IsControllable A (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [Matrix.isControllable_iff_forall_exists_control]
  intro x₀ x_f
  exact ⟨1, fun _ ↦ x_f - A *ᵥ x₀, by simp⟩

private lemma diag_fin_two_hurwitz_props {d₀ d₁ : ℝ} (hd₀ : d₀ < 0) (hd₁ : d₁ ≤ d₀) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![d₀, d₁]
    let V : Matrix (Fin 2) (Fin 2) ℂ := 1
    let lam : Fin 2 → ℂ := ![(d₀ : ℂ), (d₁ : ℂ)]
    A.IsHurwitzStable ∧ IsUnit V.det ∧ A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹ ∧
      V.l2CondNumber = 1 ∧ spectralAbscissaGap lam = -d₀ := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![d₀, d₁]
  set V : Matrix (Fin 2) (Fin 2) ℂ := 1
  set lam : Fin 2 → ℂ := ![(d₀ : ℂ), (d₁ : ℂ)]
  have hV : IsUnit V.det := by simp [V]
  have hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, V, lam]
  have hA : A.IsHurwitzStable :=
    (isHurwitzStable_iff_of_diag hV hdiag).mpr fun i ↦ by fin_cases i <;> simp [lam] <;> linarith
  have hcond : V.l2CondNumber = 1 :=
    Matrix.l2CondNumber_eq_one_of_mem_unitaryGroup (one_mem _)
  have hgap : spectralAbscissaGap lam = -d₀ := by
    rw [spectralAbscissaGap_def]
    refine le_antisymm
      ((Finset.inf'_le (f := fun i : Fin 2 ↦ |(lam i).re|) (Finset.mem_univ 0)).trans
        (by simp [lam, abs_of_neg hd₀]))
      ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ by
        fin_cases i <;> simp [lam, abs_of_neg hd₀, abs_of_neg (hd₁.trans_lt hd₀)]; linarith)
  exact ⟨hA, hV, hdiag, hcond, hgap⟩

private lemma diag_scale_lipschitz {c₀ c₁ L : ℝ} (hc₀ : |c₀| ≤ L) (hc₁ : |c₁| ≤ L) (hL : 0 ≤ L)
    (a b : EuclideanSpace ℝ (Fin 2)) :
    ‖WithLp.toLp 2 ![c₀ * a 0, c₁ * a 1] - WithLp.toLp 2 ![c₀ * b 0, c₁ * b 1]‖ ≤
      L * ‖a - b‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two]
  have h0 : (c₀ * a 0 - c₀ * b 0) ^ 2 ≤ L ^ 2 * (a 0 - b 0) ^ 2 := by
    rw [← mul_sub, mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by rwa [abs_of_nonneg hL])) (sq_nonneg _)
  have h1 : (c₁ * a 1 - c₁ * b 1) ^ 2 ≤ L ^ 2 * (a 1 - b 1) ^ 2 := by
    rw [← mul_sub, mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by rwa [abs_of_nonneg hL])) (sq_nonneg _)
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  linarith

/-- **Joint intended-domain non-vacuity witness.**
Constructs an explicit diagonalizable Hurwitz-stable controllable system on
`EuclideanSpace ℝ (Fin 2)` with bounded sets `X`, `Z`, non-trivial contraction factors
`ℓ_θ = ℓ_η = 1 / 2`, non-zero state noise `x(1) ≠ x̄(1)`, non-zero initial observer error
`z̄(0) ≠ ẑ(0)`, and non-zero forward and inverse neural-network approximation errors, satisfying
every hypothesis and conclusion of the contraction residual bound, the observer error decay
estimate, and the corrected noisy-KKL general residual bound simultaneously. -/
theorem exists_joint_residual_bounds_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (V : Matrix (Fin 2) (Fin 2) ℂ) (lam : Fin 2 → ℂ)
      (B : Matrix (Fin 2) (Fin 2) ℝ)
      (f h T THat TStar TStarHat : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (X Z : Set (EuclideanSpace ℝ (Fin 2)))
      (w x xBar xHat v ζ yHat z zBar zHat : ℝ → EuclideanSpace ℝ (Fin 2))
      (φ : ℝ → Fin 2 → ℝ) (ψ ρ ρStar : ℝ → ℝ) (wBar vBar lθ lη : ℝ),
      0 < wBar ∧ 0 < vBar ∧ lθ ∈ Ico (0 : ℝ) 1 ∧ lη ∈ Ico (0 : ℝ) 1 ∧
      Bornology.IsBounded X ∧ Bornology.IsBounded Z ∧
      A.IsHurwitzStable ∧ Matrix.IsControllable A B ∧ IsUnit V.det ∧
      A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹ ∧
      IsSystemTrajectory f w x ∧ IsSystemTrajectory f (fun _ ↦ 0) xBar ∧
      IsObserverTrajectory A B (fun s ↦ h (xBar s)) zBar ∧
      IsObserverTrajectory A B (measuredOutput h φ x v ζ) zHat ∧
      IsFaultIndicator φ ∧ IsFaultFree φ ζ ∧
      IsEssBounded w wBar ∧ IsEssBounded v vBar ∧ IsCoordEssBounded v vBar ∧
      HasBoundedNoiseEffect x xBar ψ wBar ∧
      IsUniformlyInjectiveOn X T ρ ∧ IsUniformlyInjectiveOn (T '' X) TStar ρStar ∧
      (∀ u ∈ X, TStar (T u) = u) ∧
      (∀ s, xHat s = TStarHat (zHat s) ∧ yHat s = h (xHat s)) ∧
      (x 1 ≠ xBar 1) ∧ (zBar 0 ≠ zHat 0) ∧
      (∃ u ∈ X, approxError T THat u ≠ 0) ∧ (∃ q ∈ Z, invApproxError TStar TStarHat q ≠ 0) ∧
      (∀ i : Fin 2, ∀ t ≥ 0,
        sensorResidual (measuredOutput h φ x v ζ) yHat i t ≤
          1 * ((lη * approxErrorNorm T THat (x t) +
            invApproxErrorNorm TStar TStarHat (z t)) / (1 - lθ * lη)) + vBar ∧
        ‖zBar t - zHat t‖ ≤
          ‖zBar 0 - zHat 0‖ * V.l2CondNumber * Real.exp (-spectralAbscissaGap lam * t) +
            (V.l2CondNumber / spectralAbscissaGap lam) * ‖B‖ *
              (1 - Real.exp (-spectralAbscissaGap lam * t)) *
              (1 * ψ wBar + Real.sqrt 2 * vBar) ∧
        sensorResidual (measuredOutput h φ x v ζ) yHat i t ≤
          vBar + 1 * (ψ wBar + invApproxErrorNorm TStar TStarHat (zBar t) +
            lη * (‖zBar 0 - zHat 0‖ * V.l2CondNumber *
              Real.exp (-spectralAbscissaGap lam * t) +
              (V.l2CondNumber / spectralAbscissaGap lam) * ‖B‖ *
                (1 - Real.exp (-spectralAbscissaGap lam * t)) *
                (1 * ψ wBar + Real.sqrt 2 * vBar)))) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-2, -3]
  let V : Matrix (Fin 2) (Fin 2) ℂ := 1
  let lam : Fin 2 → ℂ := ![((-2 : ℝ) : ℂ), ((-3 : ℝ) : ℂ)]
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun u ↦ -u
  let z₀ : EuclideanSpace ℝ (Fin 2) := 0
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), (1 / 2 : ℝ)]
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 4 : ℝ), -(1 / 4 : ℝ)]
  let zHat₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 / 8 : ℝ), (1 / 12 : ℝ)]
  let xHat₀ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • zHat₀
  let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ WithLp.toLp 2 ![1 * u 0, (1 / 2 : ℝ) * u 1]
  let TStar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun q ↦ WithLp.toLp 2 ![1 * q 0, 2 * q 1]
  let TStarHat : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun q ↦ (1 / 2 : ℝ) • q
  let THat : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ (1 / 2 : ℝ) • (u - xHat₀) + zHat₀
  let X : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 2
  let xBar : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.exp (-1 * t) • x₀
  let zBar : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.exp (-1 * t) • T x₀
  let φ : ℝ → Fin 2 → ℝ := fun _ _ ↦ 1
  obtain ⟨hA, hV, hdiag, _, _⟩ :=
    diag_fin_two_hurwitz_props (d₀ := -2) (d₁ := -3) (by norm_num) (by norm_num)
  have hx0_norm : ‖x₀‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    exact (Real.sqrt_le_sqrt (by norm_num [x₀])).trans_eq Real.sqrt_one
  have hv0_norm : ‖v₀‖ ≤ 1 / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    exact (Real.sqrt_le_sqrt (by norm_num [v₀] : _ ≤ (1 / 2 : ℝ) ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num))
  have hTx0_norm : ‖T x₀‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    exact (Real.sqrt_le_sqrt (by norm_num [T, x₀])).trans_eq Real.sqrt_one
  have hzHat0_norm : ‖zHat₀‖ ≤ 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    exact (Real.sqrt_le_sqrt (by norm_num [zHat₀] : _ ≤ (2 : ℝ) ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num))
  have hxHat0_mem : xHat₀ ∈ X := by
    rw [mem_closedBall, dist_zero_right]; dsimp only [xHat₀]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  have hx0_mem : x₀ ∈ X := by rw [mem_closedBall, dist_zero_right]; linarith
  have hTx0_mem : T x₀ ∈ X := by rw [mem_closedBall, dist_zero_right]; linarith
  have hzHat0_mem : zHat₀ ∈ X := by rw [mem_closedBall, dist_zero_right]; exact hzHat0_norm
  have hsmul_mem : ∀ (u : EuclideanSpace ℝ (Fin 2)), ‖u‖ ≤ 1 → ∀ s ≥ (0 : ℝ),
      Real.exp (-1 * s) • u ∈ X := fun u hu s hs ↦ by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-1 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [norm_nonneg u]
  have hv_ess : IsEssBounded (fun _ : ℝ ↦ v₀) (1 / 2) :=
    IsEssBounded.of_forall_norm_le aestronglyMeasurable_const fun _ ↦ hv0_norm
  have hbne : HasBoundedNoiseEffect (fun _ ↦ x₀) xBar id 1 :=
    hasBoundedNoiseEffect_iff.mpr ⟨ODE.isClassKInf_id, fun t ht ↦ by
      have hdiff : x₀ - xBar t = (1 - Real.exp (-1 * t)) • x₀ := by simp [xBar, sub_smul]
      rw [hdiff, norm_smul, Real.norm_eq_abs, id_eq,
        abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
      nlinarith [Real.exp_pos (-1 * t), norm_nonneg x₀]⟩
  have hzBar_ode : IsObserverTrajectory A B (fun s ↦ id (xBar s)) zBar :=
    isObserverTrajectory_iff.mpr fun t _ ↦
      ((hasDerivAt_exp_neg_mul 1 t).smul_const (T x₀)).congr_deriv (by
        ext j
        simp only [PiLp.add_apply, A, B, toEuclideanLin_diagonal_apply, Matrix.toLpLin_one,
          LinearMap.id_apply, zBar, xBar, T, x₀, id_eq]
        fin_cases j <;> (simp; ring))
  have hzHat_ode : IsObserverTrajectory A B
      (measuredOutput id φ (fun _ ↦ x₀) (fun _ ↦ v₀) (fun _ ↦ z₀)) (fun _ ↦ zHat₀) :=
    isObserverTrajectory_iff.mpr fun t _ ↦ (hasDerivAt_const t zHat₀).congr_deriv (by
      ext j
      simp only [PiLp.add_apply, A, B, toEuclideanLin_diagonal_apply, Matrix.toLpLin_one,
        LinearMap.id_apply, measuredOutput_apply, φ, zHat₀, x₀, v₀, z₀, id_eq]
      fin_cases j <;> (simp; norm_num))
  have hff : IsFaultFree φ (fun _ ↦ z₀) := isFaultFree_iff.mpr fun _ ↦ ⟨fun _ ↦ rfl, rfl⟩
  have hlipTHat : ∀ a ∈ X, ∀ b ∈ X, ‖THat a - THat b‖ ≤ (1 / 2 : ℝ) * ‖a - b‖ := fun a _ b _ ↦ by
    have hsub : THat a - THat b = (1 / 2 : ℝ) • (a - b) := by dsimp only [THat]; module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hlipTSHat : ∀ a ∈ X, ∀ b ∈ X, ‖TStarHat a - TStarHat b‖ ≤ (1 / 2 : ℝ) * ‖a - b‖ :=
    fun a _ b _ ↦ by
      have hsub : TStarHat a - TStarHat b =
          (1 / 2 : ℝ) • (a - b) := by dsimp only [TStarHat]; module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hinv : ∀ u : EuclideanSpace ℝ (Fin 2), TStar (T u) = u := fun u ↦ by
    ext j; fin_cases j <;> simp [T, TStar]
  refine ⟨A, V, lam, B, f, id, T, THat, TStar, TStarHat, X, X, fun _ ↦ x₀, fun _ ↦ x₀,
    xBar, fun _ ↦ xHat₀, fun _ ↦ v₀, fun _ ↦ z₀, fun _ ↦ xHat₀, fun _ ↦ T x₀, zBar,
    fun _ ↦ zHat₀, φ, id, (fun r ↦ 2 * r), (fun r ↦ 2 * r), 1, 1 / 2, 1 / 2, 1 / 2,
    by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    isBounded_closedBall, isBounded_closedBall, hA, isControllable_one_right A, hV, hdiag,
    isSystemTrajectory_iff.mpr fun t _ ↦ by simpa [f] using hasDerivAt_const t x₀,
    isSystemTrajectory_iff.mpr fun t _ ↦
      ((hasDerivAt_exp_neg_mul 1 t).smul_const x₀).congr_deriv (by simp [f, xBar]),
    hzBar_ode, hzHat_ode, isFaultIndicator_iff.mpr fun _ _ ↦ Or.inr rfl, hff,
    IsEssBounded.of_forall_norm_le aestronglyMeasurable_const fun _ ↦ hx0_norm,
    hv_ess, hv_ess.isCoordEssBounded, hbne, ?_, ?_, fun u _ ↦ hinv u, fun _ ↦ ⟨rfl, rfl⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [isUniformlyInjectiveOn_def]
    refine ⟨ODE.isClassK_mul_left (by norm_num), fun a _ b _ ↦ ?_⟩
    have hle : ‖TStar (T a) - TStar (T b)‖ ≤ 2 * ‖T a - T b‖ :=
      diag_scale_lipschitz (c₀ := 1) (c₁ := 2) (L := 2) (by norm_num) (by norm_num)
        (by norm_num) (T a) (T b)
    rwa [hinv a, hinv b] at hle
  · exact isUniformlyInjectiveOn_leftInv_of_lipschitz (by norm_num) (fun u _ ↦ hinv u)
      fun a _ b _ ↦ diag_scale_lipschitz (c₀ := 1) (c₁ := 1 / 2) (L := 2)
        (by norm_num) (by norm_num) (by norm_num) a b
  · intro heq
    have h0 : (1 / 2 : ℝ) = Real.exp (-1 * 1) * (1 / 2 : ℝ) := by
      simpa [x₀, xBar] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    norm_num at h0
  · intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [zBar, T, x₀, zHat₀] at h0
    norm_num at h0
  · refine ⟨x₀, hx0_mem, fun heq ↦ ?_⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [approxError_apply, T, THat, x₀, xHat₀, zHat₀] at h0
    norm_num at h0
  · refine ⟨T x₀, hTx0_mem, fun heq ↦ ?_⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [invApproxError_apply, T, TStar, TStarHat, x₀] at h0
    norm_num at h0
  · intro i t ht
    have hvt : |v₀ i| ≤ 1 / 2 := by fin_cases i <;> norm_num [v₀]
    have hlipHi : ∀ a ∈ X, ∀ b ∈ X, |(id a : EuclideanSpace ℝ (Fin 2)) i - id b i| ≤
        1 * ‖a - b‖ := fun a _ b _ ↦ by simpa [one_mul] using PiLp.norm_apply_le (a - b) i
    have hxBar_zBar : xBar t = TStar (zBar t) := by
      ext j
      fin_cases j
      · simp [xBar, zBar, T, TStar, x₀]
      · simp [xBar, zBar, T, TStar, x₀]; ring
    have hTHat_fp : zHat₀ = THat xHat₀ := by simp [THat]
    have hff_t : IsFaultFreeAt φ (fun _ ↦ z₀) t := isFaultFreeAt_iff.mpr ⟨fun _ ↦ rfl, rfl⟩
    have hc1 := sensorResidual_contraction_le_pointwise (T := T) (THat := THat) (TStar := TStar)
      (TStarHat := TStarHat) (h := id) (φ := φ) (x := fun _ ↦ x₀) (xHat := fun _ ↦ xHat₀)
      (v := fun _ ↦ v₀) (ζ := fun _ ↦ z₀) (yHat := fun _ ↦ xHat₀) (z := fun _ ↦ T x₀)
      (zHat := fun _ ↦ zHat₀) (i := i) (t := t) (lθ := 1 / 2) (lη := 1 / 2) (lhi := 1)
      (vBar := 1 / 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ zero_le_one hff_t
      rfl (hinv x₀).symm hTHat_fp rfl rfl hx0_mem hxHat0_mem hTx0_mem hzHat0_mem
      hlipHi hlipTHat hlipTSHat hvt
    have hid_lipX : ∀ a ∈ X, ∀ b ∈ X, ‖id a - id b‖ ≤ 1 * ‖a - b‖ :=
      fun a _ b _ ↦ by rw [id_eq, id_eq, one_mul]
    have hc2 := norm_observer_error_le hA hV hdiag hzBar_ode hzHat_ode hff hbne
      (fun _ _ ↦ hx0_mem) (hsmul_mem x₀ hx0_norm) zero_le_one hid_lipX
      (by norm_num) hv_ess.isCoordEssBounded ht
    have hc3 := sensorResidual_general_noisy_le_pointwise (TStar := TStar) (TStarHat := TStarHat)
      (xHat := fun _ ↦ xHat₀) (yHat := fun _ ↦ xHat₀) (i := i) (lhi := 1) (lη := 1 / 2)
      hA hV hdiag hzBar_ode hzHat_ode hff hbne (fun _ _ ↦ hx0_mem) (hsmul_mem x₀ hx0_norm)
      zero_le_one hid_lipX (by norm_num) hv_ess.isCoordEssBounded ht
      hxBar_zBar rfl rfl hxHat0_mem (hsmul_mem (T x₀) hTx0_norm t ht) hzHat0_mem
      zero_le_one hlipHi (by norm_num) hlipTSHat hvt
    exact ⟨hc1, hc2, hc3⟩

end NonVacuityWitnesses

end Papers.arxiv_2304_08837
