module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin L. Badger, "Adversarial Examples
   from Dimensional Invariance", arXiv:2304.06575 (v1), https://arxiv.org/abs/2304.06575v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Topology.Algebra.Order.Field

/-!
# Empirical Approximate Discontinuity and Expansion Ratio

This module formalizes Section 4 ("Empirical Approximate Discontinuity in Models") of
Benjamin L. Badger, *Adversarial Examples from Dimensional Invariance* (`arXiv:2304.06575v1`).

## Main declarations

* `IsBinarySign`, `binarySign`, `fgsmPerturb`, `inputGrad`, `fgsmPerturbLoss`: binary sign
  maps $g : \mathbb{R} \to \{-1, 1\}$, FGSM perturbations
  $x_a = x + \eta \, g(\nabla_x L(O(x,\theta), y))$ with canonical Fréchet partial
  derivatives, and exact `L¹` norm formulas (`l1Norm_sub_fgsmPerturb`).
* `randomPerturb`, `adversarialExpansion`, `randomExpansion`, `expansionRatio`: the random
  perturbation $x' = x + \eta \xi$, the adversarial and random neighborhood expansion rates
  $e_a, e_n$, the expansion ratio $r$, nonnegativity lemmas, and the quotient identity
  `expansionRatio_eq_div`.
* `adversarialExpansion_le_of_bound`, `adversarialExpansion_fgsm_le_of_local_lipschitz`,
  `adversarialExpansion_fgsm_le_of_lipschitzOnWith`: local Lipschitz bounds on $e_a$.
* `tendsto_adversarialExpansion_nhdsGT_of_hasFDerivAt`,
  `tendsto_randomExpansion_nhdsGT_of_hasFDerivAt`,
  `tendsto_expansionRatio_nhdsGT_of_hasFDerivAt`,
  `not_tendsto_atTop_expansionRatio_of_hasFDerivAt`: convergence of $r_\eta$ to a finite constant
  (and hence non-divergence) as $\eta \to 0^+$ when $O(\cdot, \theta)$ is Fréchet differentiable
  with non-vanishing directional derivative along $\xi$.
* `tendsto_expansionRatio_atTop_of_jump`: divergence $r_\eta \to \infty$ as $\eta \to 0^+$ under a
  jump discontinuity in the adversarial direction and bounded expansion in the random direction.
* `diagLinearModel`, `gateStepModel`: concrete smooth linear and discontinuous threshold-gate
  witnesses on `Fin 2 → ℝ`.

## Source correspondence

* Section 4, : `fgsmPerturb`, `inputGrad`, `fgsmPerturbLoss`.
* Section 4, : `adversarialExpansion`.
* Section 4, : `randomPerturb`, `randomExpansion`.
* Section 4, : `expansionRatio`, `expansionRatio_eq_div`.
* Section 4, line 188: `tendsto_expansionRatio_nhdsGT_of_hasFDerivAt`,
  `tendsto_expansionRatio_atTop_of_jump`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Topology
open Filter Set

namespace Papers.arxiv_2304_06575

/-! ### Binary sign functions and FGSM perturbations -/

/-- A function `g : ℝ → ℝ` is a binary sign map if every value belongs to `{-1, 1}`. -/
def IsBinarySign (g : ℝ → ℝ) : Prop :=
  ∀ t, g t = 1 ∨ g t = -1

/-- Definitional unfolding of `IsBinarySign`. -/
theorem isBinarySign_def (g : ℝ → ℝ) : IsBinarySign g = ∀ t, g t = 1 ∨ g t = -1 := rfl

/-- Characterization of `IsBinarySign` in terms of membership in `{-1, 1}`. -/
@[simp, grind =]
theorem isBinarySign_iff (g : ℝ → ℝ) :
    IsBinarySign g ↔ ∀ t, g t = 1 ∨ g t = -1 :=
  Iff.rfl

/-- Every value of a binary sign function has absolute value `1`. -/
theorem IsBinarySign.abs_eq_one {g : ℝ → ℝ} (hg : IsBinarySign g) (t : ℝ) : |g t| = 1 := by
  rcases hg t with h | h <;> simp [h]

/-- Every value of a binary sign function has norm `1`. -/
theorem IsBinarySign.norm_eq_one {g : ℝ → ℝ} (hg : IsBinarySign g) (t : ℝ) : ‖g t‖ = 1 := by
  simpa [Real.norm_eq_abs] using hg.abs_eq_one t

/-- Every value of a binary sign function is nonzero. -/
theorem IsBinarySign.ne_zero {g : ℝ → ℝ} (hg : IsBinarySign g) (t : ℝ) : g t ≠ 0 := by
  rcases hg t with h | h <;> simp [h]

/-- Concrete binary sign function sending nonnegative reals to `1` and negative reals to `-1`. -/
noncomputable def binarySign (t : ℝ) : ℝ :=
  if 0 ≤ t then 1 else -1

/-- Definitional unfolding of `binarySign`. -/
theorem binarySign_def (t : ℝ) : binarySign t = if 0 ≤ t then 1 else -1 :=
  rfl

/-- On nonnegative reals, `binarySign` evaluates to `1`. -/
@[simp]
theorem binarySign_of_nonneg {t : ℝ} (ht : 0 ≤ t) : binarySign t = 1 := by
  simp [binarySign, ht]

/-- On negative reals, `binarySign` evaluates to `-1`. -/
@[simp]
theorem binarySign_of_neg {t : ℝ} (ht : t < 0) : binarySign t = -1 := by
  simp [binarySign, ht.not_ge]

/-- `binarySign` is a binary sign map. -/
theorem isBinarySign_binarySign : IsBinarySign binarySign := by
  intro t
  by_cases ht : 0 ≤ t
  · exact Or.inl (binarySign_of_nonneg ht)
  · exact Or.inr (binarySign_of_neg (lt_of_not_ge ht))

/-- Multiplying a real number by its `binarySign` yields its absolute value. -/
theorem binarySign_mul_self (t : ℝ) : binarySign t * t = |t| := by
  by_cases ht : 0 ≤ t
  · simp [ht, abs_of_nonneg ht]
  · have hlt : t < 0 := lt_of_not_ge ht
    simp [hlt, abs_of_neg hlt]

/-- Fast gradient sign method (FGSM) perturbation of `x` with step size `η`, sign map `g`,
and input gradient vector `grad`. -/
def fgsmPerturb {n : ℕ} (x : Fin n → ℝ) (η : ℝ) (g : ℝ → ℝ) (grad : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i ↦ x i + η * g (grad i)

/-- Definitional unfolding of `fgsmPerturb`. -/
theorem fgsmPerturb_def {n : ℕ} (x : Fin n → ℝ) (η : ℝ) (g : ℝ → ℝ) (grad : Fin n → ℝ) :
    fgsmPerturb x η g grad = fun i ↦ x i + η * g (grad i) :=
  rfl

/-- Coordinatewise evaluation of `fgsmPerturb`. -/
@[simp, grind =]
theorem fgsmPerturb_apply {n : ℕ} (x : Fin n → ℝ) (η : ℝ) (g : ℝ → ℝ) (grad : Fin n → ℝ)
    (i : Fin n) : fgsmPerturb x η g grad i = x i + η * g (grad i) :=
  rfl

/-- Zero step size leaves the input unperturbed under `fgsmPerturb`. -/
@[simp]
theorem fgsmPerturb_zero {n : ℕ} (x : Fin n → ℝ) (g : ℝ → ℝ) (grad : Fin n → ℝ) :
    fgsmPerturb x 0 g grad = x := by
  ext i
  simp

/-- Canonical Fréchet input gradient of the composed loss `z ↦ L (O z θ) y` at `x`. -/
noncomputable def inputGrad {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (L : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) (θ : Θ) (y : Fin m → ℝ) : Fin n → ℝ :=
  fun i ↦ fderiv ℝ (fun z ↦ L (O z θ) y) x (Pi.single i 1)

/-- Definitional unfolding of `inputGrad`. -/
theorem inputGrad_def {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (L : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) (θ : Θ) (y : Fin m → ℝ) :
    inputGrad O L x θ y = fun i ↦ fderiv ℝ (fun z ↦ L (O z θ) y) x (Pi.single i 1) :=
  rfl

/-- Coordinatewise evaluation of `inputGrad`. -/
@[simp, grind =]
theorem inputGrad_apply {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (L : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) (θ : Θ) (y : Fin m → ℝ) (i : Fin n) :
    inputGrad O L x θ y i = fderiv ℝ (fun z ↦ L (O z θ) y) x (Pi.single i 1) :=
  rfl

/-- When the composed loss `z ↦ L (O z θ) y` has Fréchet derivative `D` at `x`, `inputGrad`
equals `D` evaluated on the standard basis vectors. -/
theorem inputGrad_eq_of_hasFDerivAt {n m : ℕ} {Θ : Type*}
    {O : (Fin n → ℝ) → Θ → (Fin m → ℝ)} {L : (Fin m → ℝ) → (Fin m → ℝ) → ℝ}
    {x : Fin n → ℝ} {θ : Θ} {y : Fin m → ℝ} {D : (Fin n → ℝ) →L[ℝ] ℝ}
    (hD : HasFDerivAt (fun z ↦ L (O z θ) y) D x) (i : Fin n) :
    inputGrad O L x θ y i = D (Pi.single i 1) := by
  rw [inputGrad_apply, hD.fderiv]

/-- FGSM perturbation formed from the canonical Fréchet input gradient of `L (O · θ) y`. -/
noncomputable def fgsmPerturbLoss {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (L : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) (θ : Θ) (y : Fin m → ℝ) (η : ℝ) (g : ℝ → ℝ) : Fin n → ℝ :=
  fgsmPerturb x η g (inputGrad O L x θ y)

/-- Definitional unfolding of `fgsmPerturbLoss`. -/
theorem fgsmPerturbLoss_def {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (L : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) (θ : Θ) (y : Fin m → ℝ) (η : ℝ) (g : ℝ → ℝ) :
    fgsmPerturbLoss O L x θ y η g = fgsmPerturb x η g (inputGrad O L x θ y) :=
  rfl

/-- Coordinatewise evaluation of `fgsmPerturbLoss`. -/
@[simp, grind =]
theorem fgsmPerturbLoss_apply {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (L : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) (θ : Θ) (y : Fin m → ℝ) (η : ℝ) (g : ℝ → ℝ) (i : Fin n) :
    fgsmPerturbLoss O L x θ y η g i = x i + η * g (inputGrad O L x θ y i) :=
  rfl

/-- Zero step size leaves the input unperturbed under `fgsmPerturbLoss`. -/
@[simp]
theorem fgsmPerturbLoss_zero {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (L : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) (θ : Θ) (y : Fin m → ℝ) (g : ℝ → ℝ) :
    fgsmPerturbLoss O L x θ y 0 g = x := by
  simp [fgsmPerturbLoss]

/-- Among all perturbations `δ : Fin n → ℝ` of `L∞` norm at most `1`, the signed input gradient
vector `binarySign ∘ inputGrad O L x θ y` maximizes the first-order directional derivative of the
composed loss `z ↦ L (O z θ) y` at `x`. -/
theorem directionalDeriv_le_fgsm {n m : ℕ} {Θ : Type*}
    {O : (Fin n → ℝ) → Θ → (Fin m → ℝ)} {L : (Fin m → ℝ) → (Fin m → ℝ) → ℝ}
    {x : Fin n → ℝ} {θ : Θ} {y : Fin m → ℝ} {D : (Fin n → ℝ) →L[ℝ] ℝ}
    (hD : HasFDerivAt (fun z ↦ L (O z θ) y) D x)
    {δ : Fin n → ℝ} (hδ : ∀ i, |δ i| ≤ 1) :
    D δ ≤ D (fun i ↦ binarySign (inputGrad O L x θ y i)) := by
  have expand (v : Fin n → ℝ) :
      D v = ∑ i : Fin n, v i * inputGrad O L x θ y i := by
    have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, inputGrad_eq_of_hasFDerivAt hD i]
  rw [expand δ, expand (fun i ↦ binarySign (inputGrad O L x θ y i))]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc
    δ i * inputGrad O L x θ y i ≤ |δ i * inputGrad O L x θ y i| := le_abs_self _
    _ = |δ i| * |inputGrad O L x θ y i| := abs_mul _ _
    _ ≤ 1 * |inputGrad O L x θ y i| :=
      mul_le_mul_of_nonneg_right (hδ i) (abs_nonneg _)
    _ = binarySign (inputGrad O L x θ y i) * inputGrad O L x θ y i := by
      rw [one_mul, binarySign_mul_self]

/-- Exact `L¹` norm of the FGSM displacement `x - fgsmPerturb x η g grad` when `g` is a binary
sign map. -/
theorem l1Norm_sub_fgsmPerturb {n : ℕ} (x : Fin n → ℝ) (η : ℝ) {g : ℝ → ℝ}
    (hg : IsBinarySign g) (grad : Fin n → ℝ) :
    ‖WithLp.toLp 1 (x - fgsmPerturb x η g grad)‖ = (n : ℝ) * |η| := by
  rw [PiLp.norm_eq_of_L1]
  have hterm : ∀ i : Fin n,
      ‖(WithLp.toLp 1 (x - fgsmPerturb x η g grad)) i‖ = |η| := by
    intro i
    rw [PiLp.toLp_apply, Pi.sub_apply, fgsmPerturb_apply, Real.norm_eq_abs]
    have hsub : x i - (x i + η * g (grad i)) = -(η * g (grad i)) := by ring
    rw [hsub, abs_neg, abs_mul, hg.abs_eq_one (grad i), mul_one]
  calc
    ∑ i : Fin n, ‖(WithLp.toLp 1 (x - fgsmPerturb x η g grad)) i‖ = ∑ _i : Fin n, |η| :=
      Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = (n : ℝ) * |η| := by simp

/-- Exact `L¹` norm of the FGSM displacement `fgsmPerturb x η g grad - x` when `g` is a binary
sign map. -/
theorem l1Norm_fgsmPerturb_sub {n : ℕ} (x : Fin n → ℝ) (η : ℝ) {g : ℝ → ℝ}
    (hg : IsBinarySign g) (grad : Fin n → ℝ) :
    ‖WithLp.toLp 1 (fgsmPerturb x η g grad - x)‖ = (n : ℝ) * |η| := by
  have hneg : WithLp.toLp 1 (fgsmPerturb x η g grad - x) =
      -WithLp.toLp 1 (x - fgsmPerturb x η g grad) := by
    rw [← WithLp.toLp_neg, neg_sub]
  rw [hneg, norm_neg, l1Norm_sub_fgsmPerturb x η hg grad]

/-- Positivity criterion for the `L¹` norm of the FGSM displacement, guarding the denominator of
the adversarial expansion rate. -/
theorem l1Norm_sub_fgsmPerturb_pos_iff {n : ℕ} (x : Fin n → ℝ) (η : ℝ) {g : ℝ → ℝ}
    (hg : IsBinarySign g) (grad : Fin n → ℝ) :
    0 < ‖WithLp.toLp 1 (x - fgsmPerturb x η g grad)‖ ↔ 0 < n ∧ η ≠ 0 := by
  rw [l1Norm_sub_fgsmPerturb x η hg grad]
  constructor
  · intro h
    have hn0 : (0 : ℝ) < n := by
      by_contra hn
      have hne : n = 0 := Nat.eq_zero_of_not_pos (by exact_mod_cast hn)
      simp [hne] at h
    have hη : η ≠ 0 := by
      intro h0
      simp [h0] at h
    exact ⟨Nat.cast_pos.mp hn0, hη⟩
  · rintro ⟨hn, hη⟩
    exact mul_pos (Nat.cast_pos.mpr hn) (abs_pos.mpr hη)

/-- Criterion for an FGSM perturbation to be distinct from the base input `x`. -/
theorem fgsmPerturb_ne_self_iff {n : ℕ} (x : Fin n → ℝ) (η : ℝ) {g : ℝ → ℝ}
    (hg : IsBinarySign g) (grad : Fin n → ℝ) :
    fgsmPerturb x η g grad ≠ x ↔ 0 < n ∧ η ≠ 0 := by
  have hiff : fgsmPerturb x η g grad ≠ x ↔
      0 < ‖WithLp.toLp 1 (x - fgsmPerturb x η g grad)‖ := by
    rw [norm_pos_iff, ne_eq (a := WithLp.toLp 1 _), WithLp.toLp_eq_zero, sub_eq_zero, eq_comm]
  exact hiff.trans (l1Norm_sub_fgsmPerturb_pos_iff x η hg grad)

/-! ### Random perturbations, neighborhood expansions, and expansion ratio -/

/-- Random-direction perturbation `x' = x + η * ξ` of `x` with scale `η` and direction `ξ`. -/
def randomPerturb {n : ℕ} (x : Fin n → ℝ) (η : ℝ) (ξ : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ x i + η * ξ i

/-- Definitional unfolding of `randomPerturb`. -/
theorem randomPerturb_def {n : ℕ} (x : Fin n → ℝ) (η : ℝ) (ξ : Fin n → ℝ) :
    randomPerturb x η ξ = fun i ↦ x i + η * ξ i :=
  rfl

/-- Coordinatewise evaluation of `randomPerturb`. -/
@[simp, grind =]
theorem randomPerturb_apply {n : ℕ} (x : Fin n → ℝ) (η : ℝ) (ξ : Fin n → ℝ) (i : Fin n) :
    randomPerturb x η ξ i = x i + η * ξ i :=
  rfl

/-- Zero step size leaves the input unperturbed under `randomPerturb`. -/
@[simp]
theorem randomPerturb_zero {n : ℕ} (x : Fin n → ℝ) (ξ : Fin n → ℝ) :
    randomPerturb x 0 ξ = x := by
  ext i
  simp

/-- Exact `L¹` norm of the random displacement `x - randomPerturb x η ξ`. -/
theorem l1Norm_sub_randomPerturb {n : ℕ} (x : Fin n → ℝ) (η : ℝ) (ξ : Fin n → ℝ) :
    ‖WithLp.toLp 1 (x - randomPerturb x η ξ)‖ = |η| * ‖WithLp.toLp 1 ξ‖ := by
  have hvec : WithLp.toLp 1 (x - randomPerturb x η ξ) = (-η) • WithLp.toLp 1 ξ := by
    apply PiLp.ext
    intro i
    simp [randomPerturb_apply, smul_eq_mul]
  rw [hvec, norm_smul, Real.norm_eq_abs, abs_neg]

/-- Positivity criterion for the `L¹` norm of the random displacement. -/
theorem l1Norm_sub_randomPerturb_pos_iff {n : ℕ} (x : Fin n → ℝ) (η : ℝ) (ξ : Fin n → ℝ) :
    0 < ‖WithLp.toLp 1 (x - randomPerturb x η ξ)‖ ↔ η ≠ 0 ∧ ξ ≠ 0 := by
  rw [l1Norm_sub_randomPerturb x η ξ]
  constructor
  · intro h
    have hη : η ≠ 0 := by
      intro h0
      simp [h0] at h
    have hξ : ξ ≠ 0 := by
      intro h0
      simp [h0] at h
    exact ⟨hη, hξ⟩
  · rintro ⟨hη, hξ⟩
    have hξ_norm : 0 < ‖WithLp.toLp 1 ξ‖ := by
      rwa [norm_pos_iff, ne_eq, WithLp.toLp_eq_zero]
    exact mul_pos (abs_pos.mpr hη) hξ_norm

/-- Criterion for a random perturbation to be distinct from `x`. -/
theorem randomPerturb_ne_self_iff {n : ℕ} (x : Fin n → ℝ) (η : ℝ) (ξ : Fin n → ℝ) :
    randomPerturb x η ξ ≠ x ↔ η ≠ 0 ∧ ξ ≠ 0 := by
  have hiff : randomPerturb x η ξ ≠ x ↔
      0 < ‖WithLp.toLp 1 (x - randomPerturb x η ξ)‖ := by
    rw [norm_pos_iff, ne_eq (a := WithLp.toLp 1 _), WithLp.toLp_eq_zero, sub_eq_zero, eq_comm]
  exact hiff.trans (l1Norm_sub_randomPerturb_pos_iff x η ξ)

/-- Adversarial neighborhood `L¹` expansion rate `e_a` of `O (·) θ` from `x` to `x_a`. -/
noncomputable def adversarialExpansion {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x x_a : Fin n → ℝ) (θ : Θ) : ℝ :=
  ‖WithLp.toLp 1 (O x θ - O x_a θ)‖ / ‖WithLp.toLp 1 (x - x_a)‖

/-- Definitional unfolding of `adversarialExpansion`. -/
theorem adversarialExpansion_def {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x x_a : Fin n → ℝ) (θ : Θ) :
    adversarialExpansion O x x_a θ =
      ‖WithLp.toLp 1 (O x θ - O x_a θ)‖ / ‖WithLp.toLp 1 (x - x_a)‖ :=
  rfl

/-- At `x_a = x`, `adversarialExpansion` vanishes. -/
@[simp]
theorem adversarialExpansion_self {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : Fin n → ℝ) (θ : Θ) :
    adversarialExpansion O x x θ = 0 := by
  simp [adversarialExpansion]

/-- `adversarialExpansion` is always nonnegative. -/
theorem adversarialExpansion_nonneg {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x x_a : Fin n → ℝ) (θ : Θ) :
    0 ≤ adversarialExpansion O x x_a θ :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Simplified formula for `adversarialExpansion` along an FGSM perturbation. -/
theorem adversarialExpansion_fgsm_eq {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : Fin n → ℝ) (η : ℝ) {g : ℝ → ℝ}
    (hg : IsBinarySign g) (grad : Fin n → ℝ) (θ : Θ) :
    adversarialExpansion O x (fgsmPerturb x η g grad) θ =
      ‖WithLp.toLp 1 (O x θ - O (fgsmPerturb x η g grad) θ)‖ / ((n : ℝ) * |η|) := by
  rw [adversarialExpansion_def, l1Norm_sub_fgsmPerturb x η hg grad]

/-- Random-direction neighborhood `L¹` expansion rate `e_n` of `O (·) θ` from `x` to `x'`. -/
noncomputable def randomExpansion {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x x' : Fin n → ℝ) (θ : Θ) : ℝ :=
  ‖WithLp.toLp 1 (O x θ - O x' θ)‖ / ‖WithLp.toLp 1 (x - x')‖

/-- Definitional unfolding of `randomExpansion`. -/
theorem randomExpansion_def {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x x' : Fin n → ℝ) (θ : Θ) :
    randomExpansion O x x' θ =
      ‖WithLp.toLp 1 (O x θ - O x' θ)‖ / ‖WithLp.toLp 1 (x - x')‖ :=
  rfl

/-- At `x' = x`, `randomExpansion` vanishes. -/
@[simp]
theorem randomExpansion_self {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : Fin n → ℝ) (θ : Θ) :
    randomExpansion O x x θ = 0 := by
  simp [randomExpansion]

/-- `randomExpansion` is always nonnegative. -/
theorem randomExpansion_nonneg {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x x' : Fin n → ℝ) (θ : Θ) :
    0 ≤ randomExpansion O x x' θ :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Simplified formula for `randomExpansion` along a random perturbation `randomPerturb x η ξ`. -/
theorem randomExpansion_randomPerturb_eq {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : Fin n → ℝ) (η : ℝ) (ξ : Fin n → ℝ) (θ : Θ) :
    randomExpansion O x (randomPerturb x η ξ) θ =
      ‖WithLp.toLp 1 (O x θ - O (randomPerturb x η ξ) θ)‖ /
        (|η| * ‖WithLp.toLp 1 ξ‖) := by
  rw [randomExpansion_def, l1Norm_sub_randomPerturb x η ξ]

/-- Neighborhood expansion ratio `r` comparing adversarial displacement `x_a` against random
displacement `x'`. -/
noncomputable def expansionRatio {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x x_a x' : Fin n → ℝ) (θ : Θ) : ℝ :=
  (‖WithLp.toLp 1 (O x θ - O x_a θ)‖ * ‖WithLp.toLp 1 (x - x')‖) /
    (‖WithLp.toLp 1 (O x θ - O x' θ)‖ * ‖WithLp.toLp 1 (x - x_a)‖)

/-- Definitional unfolding of `expansionRatio`. -/
theorem expansionRatio_def {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x x_a x' : Fin n → ℝ) (θ : Θ) :
    expansionRatio O x x_a x' θ =
      (‖WithLp.toLp 1 (O x θ - O x_a θ)‖ * ‖WithLp.toLp 1 (x - x')‖) /
        (‖WithLp.toLp 1 (O x θ - O x' θ)‖ * ‖WithLp.toLp 1 (x - x_a)‖) :=
  rfl

/-- At `x_a = x`, `expansionRatio` vanishes. -/
@[simp]
theorem expansionRatio_self_left {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x x' : Fin n → ℝ) (θ : Θ) :
    expansionRatio O x x x' θ = 0 := by
  simp [expansionRatio]

/-- At `x' = x`, `expansionRatio` vanishes. -/
@[simp]
theorem expansionRatio_self_right {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x x_a : Fin n → ℝ) (θ : Θ) :
    expansionRatio O x x_a x θ = 0 := by
  simp [expansionRatio]

/-- `expansionRatio` is always nonnegative. -/
theorem expansionRatio_nonneg {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x x_a x' : Fin n → ℝ) (θ : Θ) :
    0 ≤ expansionRatio O x x_a x' θ := by
  unfold expansionRatio
  positivity

/-- Under nondegeneracy of `x_a ≠ x`, `x' ≠ x`, and `O x' θ ≠ O x θ`, `expansionRatio` equals the
ratio `adversarialExpansion / randomExpansion` with strictly positive denominators. -/
theorem expansionRatio_eq_div {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x x_a x' : Fin n → ℝ) (θ : Θ)
    (hx_a : x_a ≠ x) (hx' : x' ≠ x) (hO : O x' θ ≠ O x θ) :
    expansionRatio O x x_a x' θ =
      adversarialExpansion O x x_a θ / randomExpansion O x x' θ := by
  have hda : ‖WithLp.toLp 1 (x - x_a)‖ ≠ 0 := by
    rw [norm_ne_zero_iff, ne_eq, WithLp.toLp_eq_zero, sub_eq_zero]
    exact Ne.symm hx_a
  have hdn : ‖WithLp.toLp 1 (x - x')‖ ≠ 0 := by
    rw [norm_ne_zero_iff, ne_eq, WithLp.toLp_eq_zero, sub_eq_zero]
    exact Ne.symm hx'
  have hOn : ‖WithLp.toLp 1 (O x θ - O x' θ)‖ ≠ 0 := by
    rw [norm_ne_zero_iff, ne_eq, WithLp.toLp_eq_zero, sub_eq_zero]
    exact Ne.symm hO
  rw [expansionRatio_def, adversarialExpansion_def, randomExpansion_def]
  field_simp

/-! ### Asymptotic regimes as `η → 0⁺` -/

/-- If `O (·) θ` satisfies a `K`-Lipschitz bound at `x` with `0 ≤ K`, then
`adversarialExpansion O x x_a θ ≤ K`. -/
theorem adversarialExpansion_le_of_bound {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x x_a : Fin n → ℝ) (θ : Θ) {K : ℝ}
    (hK : 0 ≤ K)
    (hlip : ‖WithLp.toLp 1 (O x θ - O x_a θ)‖ ≤ K * ‖WithLp.toLp 1 (x - x_a)‖) :
    adversarialExpansion O x x_a θ ≤ K := by
  by_cases hx : x_a = x
  · subst hx
    simpa using hK
  · have hpos : 0 < ‖WithLp.toLp 1 (x - x_a)‖ := by
      rw [norm_pos_iff, ne_eq, WithLp.toLp_eq_zero, sub_eq_zero]
      exact Ne.symm hx
    rw [adversarialExpansion_def, div_le_iff₀ hpos]
    exact hlip

/-- If `O (·) θ` is locally `K`-Lipschitz in the `L¹` norm along the FGSM path on `(0, η₀)`,
then `adversarialExpansion ≤ K` on `(0, η₀)`. -/
theorem adversarialExpansion_fgsm_le_of_local_lipschitz {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : Fin n → ℝ) (θ : Θ)
    (g : ℝ → ℝ) (grad : Fin n → ℝ) {K η₀ : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ η ∈ Set.Ioo 0 η₀,
      ‖WithLp.toLp 1 (O x θ - O (fgsmPerturb x η g grad) θ)‖ ≤
        K * ‖WithLp.toLp 1 (x - fgsmPerturb x η g grad)‖) :
    ∀ η ∈ Set.Ioo 0 η₀, adversarialExpansion O x (fgsmPerturb x η g grad) θ ≤ K :=
  fun η hη ↦ adversarialExpansion_le_of_bound O x (fgsmPerturb x η g grad) θ hK (hlip η hη)

/-- If `O (·) θ` is `K`-Lipschitz in the `L¹` metric on a ball of radius `δ > 0` around `x`,
then `adversarialExpansion ≤ K` for all `η ∈ (0, δ / n)`. -/
theorem adversarialExpansion_fgsm_le_of_lipschitzOnWith {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : Fin n → ℝ) (θ : Θ)
    {g : ℝ → ℝ} (hg : IsBinarySign g) (grad : Fin n → ℝ)
    {K : NNReal} {δ : ℝ} (hδ : 0 < δ) (hn : 0 < n)
    (hlip : LipschitzOnWith K
      (fun z : PiLp 1 (fun _ : Fin n ↦ ℝ) ↦ WithLp.toLp 1 (O (WithLp.ofLp z) θ))
      (Metric.ball (WithLp.toLp 1 x) δ)) :
    ∀ η ∈ Set.Ioo 0 (δ / (n : ℝ)),
      adversarialExpansion O x (fgsmPerturb x η g grad) θ ≤ (K : ℝ) := by
  intro η hη
  have hx_mem : WithLp.toLp 1 x ∈ Metric.ball (WithLp.toLp 1 x) δ :=
    Metric.mem_ball_self hδ
  have hxa_mem : WithLp.toLp 1 (fgsmPerturb x η g grad) ∈ Metric.ball (WithLp.toLp 1 x) δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm : ‖WithLp.toLp 1 (fgsmPerturb x η g grad) - WithLp.toLp 1 x‖ = (n : ℝ) * η := by
      rw [← WithLp.toLp_sub, l1Norm_fgsmPerturb_sub x η hg grad, abs_of_pos hη.1]
    rw [hnorm]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    calc
      (n : ℝ) * η < (n : ℝ) * (δ / (n : ℝ)) := mul_lt_mul_of_pos_left hη.2 hn_pos
      _ = δ := mul_div_cancel₀ δ hn_pos.ne'
  have hdist := hlip.dist_le_mul (WithLp.toLp 1 x) hx_mem
    (WithLp.toLp 1 (fgsmPerturb x η g grad)) hxa_mem
  rw [dist_eq_norm, dist_eq_norm, ← WithLp.toLp_sub, ← WithLp.toLp_sub] at hdist
  exact adversarialExpansion_le_of_bound O x (fgsmPerturb x η g grad) θ K.coe_nonneg hdist

/-- Local upper bound on `expansionRatio` from an upper bound on `adversarialExpansion` and a
strictly positive lower bound on `randomExpansion`. -/
theorem expansionRatio_le_of_local_bounds {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : Fin n → ℝ) (θ : Θ)
    {g : ℝ → ℝ} (hg : IsBinarySign g) (grad ξ : Fin n → ℝ) (hn : 0 < n) (hξ : ξ ≠ 0)
    {K_a c_n η₀ : ℝ} (hc_n : 0 < c_n)
    (ha : ∀ η ∈ Set.Ioo 0 η₀, adversarialExpansion O x (fgsmPerturb x η g grad) θ ≤ K_a)
    (hr : ∀ η ∈ Set.Ioo 0 η₀, c_n ≤ randomExpansion O x (randomPerturb x η ξ) θ) :
    ∀ η ∈ Set.Ioo 0 η₀,
      expansionRatio O x (fgsmPerturb x η g grad) (randomPerturb x η ξ) θ ≤ K_a / c_n := by
  intro η hη
  have hη_ne : η ≠ 0 := hη.1.ne'
  have hxa : fgsmPerturb x η g grad ≠ x :=
    (fgsmPerturb_ne_self_iff x η hg grad).mpr ⟨hn, hη_ne⟩
  have hx' : randomPerturb x η ξ ≠ x :=
    (randomPerturb_ne_self_iff x η ξ).mpr ⟨hη_ne, hξ⟩
  have hr_pos : 0 < randomExpansion O x (randomPerturb x η ξ) θ := lt_of_lt_of_le hc_n (hr η hη)
  have hO : O (randomPerturb x η ξ) θ ≠ O x θ := by
    intro hEq
    have h0 : randomExpansion O x (randomPerturb x η ξ) θ = 0 := by
      simp [randomExpansion_def, hEq]
    linarith
  rw [expansionRatio_eq_div O x (fgsmPerturb x η g grad) (randomPerturb x η ξ) θ hxa hx' hO]
  exact div_le_div₀ (le_trans (adversarialExpansion_nonneg _ _ _ _) (ha η hη))
    (ha η hη) hc_n (hr η hη)

private theorem tendsto_l1_norm_line_deriv {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : Fin n → ℝ) (θ : Θ) (v : Fin n → ℝ)
    {D : PiLp 1 (fun _ : Fin n ↦ ℝ) →L[ℝ] PiLp 1 (fun _ : Fin m ↦ ℝ)}
    (hD : HasFDerivAt
      (fun z : PiLp 1 (fun _ : Fin n ↦ ℝ) ↦ WithLp.toLp 1 (O (WithLp.ofLp z) θ))
      D (WithLp.toLp 1 x)) :
    Tendsto (fun η : ℝ ↦ ‖WithLp.toLp 1 (O x θ - O (fun i ↦ x i + η * v i) θ)‖ / η)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ‖D (WithLp.toLp 1 v)‖) := by
  let u : PiLp 1 (fun _ : Fin n ↦ ℝ) := WithLp.toLp 1 v
  let line : ℝ → PiLp 1 (fun _ : Fin n ↦ ℝ) := fun η ↦ WithLp.toLp 1 x + η • u
  have hline : HasDerivAt line u 0 := by
    have hsmul : HasDerivAt (fun η : ℝ ↦ η • u) u 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
    simpa [line] using hsmul.const_add (WithLp.toLp 1 x)
  have hline0 : line 0 = WithLp.toLp 1 x := by simp [line]
  have hcomp : HasDerivAt
      (fun η : ℝ ↦ WithLp.toLp 1 (O (WithLp.ofLp (line η)) θ)) (D u) 0 :=
    hD.comp_hasDerivAt_of_eq 0 hline hline0.symm
  have hslope : Tendsto
      (fun η : ℝ ↦ η⁻¹ • (WithLp.toLp 1 (O (WithLp.ofLp (line η)) θ) - WithLp.toLp 1 (O x θ)))
      (nhdsWithin 0 ({0}ᶜ)) (𝓝 (D u)) := by
    simpa [line] using hcomp.tendsto_slope_zero
  have hslope_pos : Tendsto
      (fun η : ℝ ↦ ‖η⁻¹ • (WithLp.toLp 1 (O (WithLp.ofLp (line η)) θ) - WithLp.toLp 1 (O x θ))‖)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ‖D u‖) := by
    refine (continuous_norm.tendsto (D u)).comp ?_
    exact hslope.mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h)
  refine hslope_pos.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  have hline_ofLp : WithLp.ofLp (line η) = fun i ↦ x i + η * v i := by
    ext i
    simp [line, u, smul_eq_mul]
  rw [hline_ofLp, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hη),
    WithLp.toLp_sub, norm_sub_rev, ← WithLp.toLp_sub, inv_mul_eq_div]

/-- Along an FGSM path, if `O (·) θ` is Fréchet differentiable at `x`, then `adversarialExpansion`
converges as `η → 0⁺` to `‖D (WithLp.toLp 1 (g ∘ grad))‖ / n`. -/
theorem tendsto_adversarialExpansion_nhdsGT_of_hasFDerivAt {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : Fin n → ℝ) (θ : Θ)
    {g : ℝ → ℝ} (hg : IsBinarySign g) (grad : Fin n → ℝ) (hn : 0 < n)
    {D : PiLp 1 (fun _ : Fin n ↦ ℝ) →L[ℝ] PiLp 1 (fun _ : Fin m ↦ ℝ)}
    (hD : HasFDerivAt
      (fun z : PiLp 1 (fun _ : Fin n ↦ ℝ) ↦ WithLp.toLp 1 (O (WithLp.ofLp z) θ))
      D (WithLp.toLp 1 x)) :
    Tendsto (fun η : ℝ ↦ adversarialExpansion O x (fgsmPerturb x η g grad) θ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (‖D (WithLp.toLp 1 (g ∘ grad))‖ / (n : ℝ))) := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hlim := tendsto_l1_norm_line_deriv O x θ (g ∘ grad) hD
  have hdiv : Tendsto
      (fun η : ℝ ↦
        (‖WithLp.toLp 1 (O x θ - O (fun i ↦ x i + η * g (grad i)) θ)‖ / η) / (n : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (‖D (WithLp.toLp 1 (g ∘ grad))‖ / (n : ℝ))) :=
    hlim.div_const (n : ℝ)
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  have hη_ne : η ≠ 0 := hη.ne'
  rw [adversarialExpansion_fgsm_eq O x η hg grad θ, abs_of_pos hη]
  change ‖WithLp.toLp 1 (O x θ - O (fgsmPerturb x η g grad) θ)‖ / η / (n : ℝ) =
    ‖WithLp.toLp 1 (O x θ - O (fgsmPerturb x η g grad) θ)‖ / ((n : ℝ) * η)
  field_simp

/-- Along a random direction `ξ ≠ 0`, if `O (·) θ` is Fréchet differentiable at `x`, then
`randomExpansion` converges as `η → 0⁺` to `‖D (WithLp.toLp 1 ξ)‖ / ‖WithLp.toLp 1 ξ‖`. -/
theorem tendsto_randomExpansion_nhdsGT_of_hasFDerivAt {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : Fin n → ℝ) (θ : Θ) (ξ : Fin n → ℝ)
    (hξ : ξ ≠ 0)
    {D : PiLp 1 (fun _ : Fin n ↦ ℝ) →L[ℝ] PiLp 1 (fun _ : Fin m ↦ ℝ)}
    (hD : HasFDerivAt
      (fun z : PiLp 1 (fun _ : Fin n ↦ ℝ) ↦ WithLp.toLp 1 (O (WithLp.ofLp z) θ))
      D (WithLp.toLp 1 x)) :
    Tendsto (fun η : ℝ ↦ randomExpansion O x (randomPerturb x η ξ) θ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (‖D (WithLp.toLp 1 ξ)‖ / ‖WithLp.toLp 1 ξ‖)) := by
  have hξ_norm : ‖WithLp.toLp 1 ξ‖ ≠ 0 := by
    rw [norm_ne_zero_iff, ne_eq, WithLp.toLp_eq_zero]
    exact hξ
  have hlim := tendsto_l1_norm_line_deriv O x θ ξ hD
  have hdiv : Tendsto
      (fun η : ℝ ↦
        (‖WithLp.toLp 1 (O x θ - O (fun i ↦ x i + η * ξ i) θ)‖ / η) / ‖WithLp.toLp 1 ξ‖)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (‖D (WithLp.toLp 1 ξ)‖ / ‖WithLp.toLp 1 ξ‖)) :=
    hlim.div tendsto_const_nhds hξ_norm
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  rw [randomExpansion_randomPerturb_eq O x η ξ θ, abs_of_pos hη, div_div]
  rfl

/-- When `O (·) θ` is Fréchet differentiable at `x` with non-vanishing directional derivative
`D (WithLp.toLp 1 ξ) ≠ 0`, the expansion ratio `r_η` converges to a finite constant as
`η → 0⁺` rather than diverging to `∞`. -/
theorem tendsto_expansionRatio_nhdsGT_of_hasFDerivAt {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : Fin n → ℝ) (θ : Θ)
    {g : ℝ → ℝ} (hg : IsBinarySign g) (grad ξ : Fin n → ℝ)
    (hn : 0 < n) (hξ : ξ ≠ 0)
    {D : PiLp 1 (fun _ : Fin n ↦ ℝ) →L[ℝ] PiLp 1 (fun _ : Fin m ↦ ℝ)}
    (hD : HasFDerivAt
      (fun z : PiLp 1 (fun _ : Fin n ↦ ℝ) ↦ WithLp.toLp 1 (O (WithLp.ofLp z) θ))
      D (WithLp.toLp 1 x))
    (hDξ : D (WithLp.toLp 1 ξ) ≠ 0) :
    Tendsto
      (fun η : ℝ ↦ expansionRatio O x (fgsmPerturb x η g grad) (randomPerturb x η ξ) θ)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 ((‖D (WithLp.toLp 1 (g ∘ grad))‖ / (n : ℝ)) /
        (‖D (WithLp.toLp 1 ξ)‖ / ‖WithLp.toLp 1 ξ‖))) := by
  have ha := tendsto_adversarialExpansion_nhdsGT_of_hasFDerivAt O x θ hg grad hn hD
  have hr := tendsto_randomExpansion_nhdsGT_of_hasFDerivAt O x θ ξ hξ hD
  have hξ_norm : ‖WithLp.toLp 1 ξ‖ ≠ 0 := by
    rw [norm_ne_zero_iff, ne_eq, WithLp.toLp_eq_zero]
    exact hξ
  have hdenom_pos : 0 < ‖D (WithLp.toLp 1 ξ)‖ / ‖WithLp.toLp 1 ξ‖ :=
    div_pos (norm_pos_iff.mpr hDξ) (lt_of_le_of_ne (norm_nonneg _) hξ_norm.symm)
  have hdiv := ha.div hr hdenom_pos.ne'
  refine hdiv.congr' ?_
  have hr_pos : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < randomExpansion O x (randomPerturb x η ξ) θ :=
    hr.eventually (Ioi_mem_nhds hdenom_pos)
  filter_upwards [self_mem_nhdsWithin, hr_pos] with η (hη : 0 < η) hrand
  have hxa : fgsmPerturb x η g grad ≠ x :=
    (fgsmPerturb_ne_self_iff x η hg grad).mpr ⟨hn, hη.ne'⟩
  have hx' : randomPerturb x η ξ ≠ x :=
    (randomPerturb_ne_self_iff x η ξ).mpr ⟨hη.ne', hξ⟩
  have hO : O (randomPerturb x η ξ) θ ≠ O x θ := by
    intro hEq
    have h0 : randomExpansion O x (randomPerturb x η ξ) θ = 0 := by
      simp [randomExpansion_def, hEq]
    linarith
  rw [Pi.div_apply, expansionRatio_eq_div O x _ _ θ hxa hx' hO]

/-- A Fréchet-differentiable map with non-vanishing directional derivative along `ξ` cannot have
`expansionRatio → ∞` as `η → 0⁺`. -/
theorem not_tendsto_atTop_expansionRatio_of_hasFDerivAt {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : Fin n → ℝ) (θ : Θ)
    {g : ℝ → ℝ} (hg : IsBinarySign g) (grad ξ : Fin n → ℝ)
    (hn : 0 < n) (hξ : ξ ≠ 0)
    {D : PiLp 1 (fun _ : Fin n ↦ ℝ) →L[ℝ] PiLp 1 (fun _ : Fin m ↦ ℝ)}
    (hD : HasFDerivAt
      (fun z : PiLp 1 (fun _ : Fin n ↦ ℝ) ↦ WithLp.toLp 1 (O (WithLp.ofLp z) θ))
      D (WithLp.toLp 1 x))
    (hDξ : D (WithLp.toLp 1 ξ) ≠ 0) :
    ¬ Tendsto
      (fun η : ℝ ↦ expansionRatio O x (fgsmPerturb x η g grad) (randomPerturb x η ξ) θ)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hlim := tendsto_expansionRatio_nhdsGT_of_hasFDerivAt O x θ hg grad ξ hn hξ hD hDξ
  exact not_tendsto_atTop_of_tendsto_nhds hlim

/-- Coordinate-space variant of `tendsto_expansionRatio_nhdsGT_of_hasFDerivAt` starting from a
Fréchet derivative on `Fin n → ℝ`. -/
theorem tendsto_expansionRatio_nhdsGT_of_hasFDerivAt_pi {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : Fin n → ℝ) (θ : Θ)
    {g : ℝ → ℝ} (hg : IsBinarySign g) (grad ξ : Fin n → ℝ)
    (hn : 0 < n) (hξ : ξ ≠ 0)
    {D₀ : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)}
    (hD₀ : HasFDerivAt (fun z : Fin n → ℝ ↦ O z θ) D₀ x)
    (hDξ : D₀ ξ ≠ 0) :
    Tendsto
      (fun η : ℝ ↦ expansionRatio O x (fgsmPerturb x η g grad) (randomPerturb x η ξ) θ)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 ((‖WithLp.toLp 1 (D₀ (g ∘ grad))‖ / (n : ℝ)) /
        (‖WithLp.toLp 1 (D₀ ξ)‖ / ‖WithLp.toLp 1 ξ‖))) := by
  let e₁ : PiLp 1 (fun _ : Fin n ↦ ℝ) →L[ℝ] (Fin n → ℝ) :=
    (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap
  let e₂ : (Fin m → ℝ) →L[ℝ] PiLp 1 (fun _ : Fin m ↦ ℝ) :=
    (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap
  let D : PiLp 1 (fun _ : Fin n ↦ ℝ) →L[ℝ] PiLp 1 (fun _ : Fin m ↦ ℝ) := e₂.comp (D₀.comp e₁)
  have hD : HasFDerivAt
      (fun z : PiLp 1 (fun _ : Fin n ↦ ℝ) ↦ WithLp.toLp 1 (O (WithLp.ofLp z) θ))
      D (WithLp.toLp 1 x) := by
    have h1 : HasFDerivAt (fun z : PiLp 1 (fun _ : Fin n ↦ ℝ) ↦ O (WithLp.ofLp z) θ)
        (D₀.comp e₁) (WithLp.toLp 1 x) := by
      change HasFDerivAt ((fun z : Fin n → ℝ ↦ O z θ) ∘ e₁) (D₀.comp e₁) (WithLp.toLp 1 x)
      exact hD₀.comp (WithLp.toLp 1 x) e₁.hasFDerivAt
    change HasFDerivAt (e₂ ∘ fun z : PiLp 1 (fun _ : Fin n ↦ ℝ) ↦ O (WithLp.ofLp z) θ)
      (e₂.comp (D₀.comp e₁)) (WithLp.toLp 1 x)
    exact e₂.hasFDerivAt.comp (WithLp.toLp 1 x) h1
  have hD_eval (v : Fin n → ℝ) : D (WithLp.toLp 1 v) = WithLp.toLp 1 (D₀ v) := rfl
  have hDξ' : D (WithLp.toLp 1 ξ) ≠ 0 := by
    rw [hD_eval ξ, ne_eq, WithLp.toLp_eq_zero]
    exact hDξ
  simpa only [hD_eval] using
    tendsto_expansionRatio_nhdsGT_of_hasFDerivAt O x θ hg grad ξ hn hξ hD hDξ'

/-- Discontinuous jump divergence regime: if `O (·) θ` exhibits a jump of size at least `c > 0`
along the FGSM direction on `(0, η₀)`, while remaining strictly positive and `K`-Lipschitz along
the random direction `ξ`, then `expansionRatio` diverges to `∞` as `η → 0⁺`. -/
theorem tendsto_expansionRatio_atTop_of_jump {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : Fin n → ℝ) (θ : Θ)
    {g : ℝ → ℝ} (hg : IsBinarySign g) (grad ξ : Fin n → ℝ) (hn : 0 < n)
    {c K η₀ : ℝ} (hc₀ : 0 < c) (hK₀ : 0 < K) (hη₀ : 0 < η₀)
    (hc : ∀ η ∈ Set.Ioo 0 η₀,
      c ≤ ‖WithLp.toLp 1 (O x θ - O (fgsmPerturb x η g grad) θ)‖)
    (hpos : ∀ η ∈ Set.Ioo 0 η₀,
      0 < ‖WithLp.toLp 1 (O x θ - O (randomPerturb x η ξ) θ)‖)
    (hK : ∀ η ∈ Set.Ioo 0 η₀,
      ‖WithLp.toLp 1 (O x θ - O (randomPerturb x η ξ) θ)‖ ≤
        K * ‖WithLp.toLp 1 (x - randomPerturb x η ξ)‖) :
    Tendsto
      (fun η : ℝ ↦ expansionRatio O x (fgsmPerturb x η g grad) (randomPerturb x η ξ) θ)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hrate : 0 < c / (K * (n : ℝ)) := by positivity
  have hlower : Tendsto (fun η : ℝ ↦ (c / (K * (n : ℝ))) * η⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop hrate
  refine tendsto_atTop_mono' _ ?_ hlower
  filter_upwards [Ioo_mem_nhdsGT hη₀] with η hη
  have hη_pos : 0 < η := hη.1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfgsm_norm : ‖WithLp.toLp 1 (x - fgsmPerturb x η g grad)‖ = (n : ℝ) * η := by
    rw [l1Norm_sub_fgsmPerturb x η hg grad, abs_of_pos hη_pos]
  have hO'_pos : 0 < ‖WithLp.toLp 1 (O x θ - O (randomPerturb x η ξ) θ)‖ := hpos η hη
  have hO'_le : ‖WithLp.toLp 1 (O x θ - O (randomPerturb x η ξ) θ)‖ ≤
      K * ‖WithLp.toLp 1 (x - randomPerturb x η ξ)‖ := hK η hη
  have hx'_pos : 0 < ‖WithLp.toLp 1 (x - randomPerturb x η ξ)‖ := by
    have hmul : 0 < K * ‖WithLp.toLp 1 (x - randomPerturb x η ξ)‖ :=
      lt_of_lt_of_le hO'_pos hO'_le
    exact pos_of_mul_pos_right hmul hK₀.le
  have hnum : c * ‖WithLp.toLp 1 (x - randomPerturb x η ξ)‖ ≤
      ‖WithLp.toLp 1 (O x θ - O (fgsmPerturb x η g grad) θ)‖ *
        ‖WithLp.toLp 1 (x - randomPerturb x η ξ)‖ :=
    mul_le_mul_of_nonneg_right (hc η hη) hx'_pos.le
  have hden_pos : 0 < ‖WithLp.toLp 1 (O x θ - O (randomPerturb x η ξ) θ)‖ *
      ‖WithLp.toLp 1 (x - fgsmPerturb x η g grad)‖ :=
    mul_pos hO'_pos (by rw [hfgsm_norm]; exact mul_pos hn_pos hη_pos)
  have hden_le : ‖WithLp.toLp 1 (O x θ - O (randomPerturb x η ξ) θ)‖ *
      ‖WithLp.toLp 1 (x - fgsmPerturb x η g grad)‖ ≤
      (K * ‖WithLp.toLp 1 (x - randomPerturb x η ξ)‖) * ((n : ℝ) * η) := by
    rw [hfgsm_norm]
    exact mul_le_mul_of_nonneg_right hO'_le (mul_pos hn_pos hη_pos).le
  have hrewrite : (c / (K * (n : ℝ))) * η⁻¹ =
      (c * ‖WithLp.toLp 1 (x - randomPerturb x η ξ)‖) /
        ((K * ‖WithLp.toLp 1 (x - randomPerturb x η ξ)‖) * ((n : ℝ) * η)) := by
    have hx'_ne : ‖WithLp.toLp 1 (x - randomPerturb x η ξ)‖ ≠ 0 := hx'_pos.ne'
    have hK_ne : K ≠ 0 := hK₀.ne'
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hη_ne : η ≠ 0 := hη_pos.ne'
    field_simp
  rw [hrewrite, expansionRatio_def]
  calc
    (c * ‖WithLp.toLp 1 (x - randomPerturb x η ξ)‖) /
        ((K * ‖WithLp.toLp 1 (x - randomPerturb x η ξ)‖) * ((n : ℝ) * η))
        ≤ (‖WithLp.toLp 1 (O x θ - O (fgsmPerturb x η g grad) θ)‖ *
            ‖WithLp.toLp 1 (x - randomPerturb x η ξ)‖) /
            ((K * ‖WithLp.toLp 1 (x - randomPerturb x η ξ)‖) * ((n : ℝ) * η)) := by
      gcongr
    _ ≤ (‖WithLp.toLp 1 (O x θ - O (fgsmPerturb x η g grad) θ)‖ *
            ‖WithLp.toLp 1 (x - randomPerturb x η ξ)‖) /
            (‖WithLp.toLp 1 (O x θ - O (randomPerturb x η ξ) θ)‖ *
              ‖WithLp.toLp 1 (x - fgsmPerturb x η g grad)‖) := by
      gcongr

/-- Existential formulation of the discontinuous jump divergence regime as `η → 0⁺`. -/
theorem tendsto_expansionRatio_atTop_of_exists_jump {n m : ℕ} {Θ : Type*}
    (O : (Fin n → ℝ) → Θ → (Fin m → ℝ)) (x : Fin n → ℝ) (θ : Θ)
    {g : ℝ → ℝ} (hg : IsBinarySign g) (grad ξ : Fin n → ℝ) (hn : 0 < n)
    (hjump : ∃ c > 0, ∃ K > 0, ∃ η₀ > 0, ∀ η ∈ Set.Ioo 0 η₀,
      c ≤ ‖WithLp.toLp 1 (O x θ - O (fgsmPerturb x η g grad) θ)‖ ∧
      0 < ‖WithLp.toLp 1 (O x θ - O (randomPerturb x η ξ) θ)‖ ∧
      ‖WithLp.toLp 1 (O x θ - O (randomPerturb x η ξ) θ)‖ ≤
        K * ‖WithLp.toLp 1 (x - randomPerturb x η ξ)‖) :
    Tendsto
      (fun η : ℝ ↦ expansionRatio O x (fgsmPerturb x η g grad) (randomPerturb x η ξ) θ)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  obtain ⟨c, hc₀, K, hK₀, η₀, hη₀, h⟩ := hjump
  exact tendsto_expansionRatio_atTop_of_jump O x θ hg grad ξ hn hc₀ hK₀ hη₀
    (fun η hη ↦ (h η hη).1) (fun η hη ↦ (h η hη).2.1) (fun η hη ↦ (h η hη).2.2)

/-! ### Concrete witnesses on `Fin 2 → ℝ` -/

/-- Diagonal linear model on `Fin 2 → ℝ` parameterized by `θ : Fin 2 → ℝ`. -/
def diagLinearModel (x : Fin 2 → ℝ) (θ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ θ i * x i

/-- Definitional unfolding of `diagLinearModel`. -/
theorem diagLinearModel_def (x θ : Fin 2 → ℝ) :
    diagLinearModel x θ = fun i ↦ θ i * x i :=
  rfl

/-- Coordinatewise evaluation of `diagLinearModel`. -/
@[simp, grind =]
theorem diagLinearModel_apply (x θ : Fin 2 → ℝ) (i : Fin 2) :
    diagLinearModel x θ i = θ i * x i :=
  rfl

/-- Squared `L²` loss on `Fin 2 → ℝ`. -/
def sqLoss (u y : Fin 2 → ℝ) : ℝ :=
  ∑ i : Fin 2, (u i - y i) ^ 2

/-- Definitional unfolding of `sqLoss`. -/
theorem sqLoss_def (u y : Fin 2 → ℝ) :
    sqLoss u y = ∑ i : Fin 2, (u i - y i) ^ 2 :=
  rfl

/-- Fréchet derivative of `diagLinearModel (·) θ` in the `L¹` norm. -/
noncomputable def diagLinearMapL1 (θ : Fin 2 → ℝ) :
    PiLp 1 (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp 1 (fun _ : Fin 2 ↦ ℝ) :=
  (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun i : Fin 2 ↦
        θ i • ContinuousLinearMap.proj (R := ℝ) i).comp
      (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap)

/-- Definitional unfolding of `diagLinearMapL1`. -/
theorem diagLinearMapL1_def (θ : Fin 2 → ℝ) :
    diagLinearMapL1 θ =
      (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.pi fun i : Fin 2 ↦
            θ i • ContinuousLinearMap.proj (R := ℝ) i).comp
          (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap) :=
  rfl

/-- Pointwise evaluation of `diagLinearMapL1`. -/
@[simp, grind =]
theorem diagLinearMapL1_apply (θ : Fin 2 → ℝ) (z : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
    diagLinearMapL1 θ z = WithLp.toLp 1 (fun i ↦ θ i * z i) :=
  rfl

/-- `diagLinearModel (·) θ` is Fréchet differentiable everywhere in the `L¹` norm with derivative
`diagLinearMapL1 θ`. -/
theorem diagLinearModel_hasFDerivAt (x θ : Fin 2 → ℝ) :
    HasFDerivAt
      (fun z : PiLp 1 (fun _ : Fin 2 ↦ ℝ) ↦
        WithLp.toLp 1 (diagLinearModel (WithLp.ofLp z) θ))
      (diagLinearMapL1 θ) (WithLp.toLp 1 x) := by
  have hlin : (fun z : PiLp 1 (fun _ : Fin 2 ↦ ℝ) ↦
      WithLp.toLp 1 (diagLinearModel (WithLp.ofLp z) θ)) = diagLinearMapL1 θ := by
    ext z i
    simp [diagLinearMapL1, diagLinearModel]
  rw [hlin]
  exact (diagLinearMapL1 θ).hasFDerivAt

/-- Exact formula for `inputGrad` of the squared loss composed with `diagLinearModel`. -/
theorem inputGrad_diagLinearModel_sqLoss (x θ y : Fin 2 → ℝ) (i : Fin 2) :
    inputGrad diagLinearModel sqLoss x θ y i = 2 * (θ i * x i - y i) * θ i := by
  let term (j : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (2 * (θ j * x j - y j)) • (θ j • ContinuousLinearMap.proj (R := ℝ) j)
  have hterm (j : Fin 2) :
      HasFDerivAt (fun z : Fin 2 → ℝ ↦ (diagLinearModel z θ j - y j) ^ 2) (term j) x := by
    have hcoord : HasFDerivAt (fun z : Fin 2 → ℝ ↦ θ j * z j - y j)
        (θ j • ContinuousLinearMap.proj (R := ℝ) j) x := by
      have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).hasFDerivAt
        (x := x)
      exact (hp.const_smul (θ j)).sub_const (y j)
    simpa [term, diagLinearModel, pow_one] using hcoord.pow 2
  have hsum : HasFDerivAt (fun z : Fin 2 → ℝ ↦ sqLoss (diagLinearModel z θ) y)
      (∑ j : Fin 2, term j) x := by
    change HasFDerivAt (fun z : Fin 2 → ℝ ↦ ∑ j : Fin 2, (diagLinearModel z θ j - y j) ^ 2)
      (∑ j : Fin 2, term j) x
    exact HasFDerivAt.fun_sum fun j _ ↦ hterm j
  rw [inputGrad_eq_of_hasFDerivAt hsum i]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, term]
  rw [Finset.sum_eq_single i]
  · simp [mul_assoc]
  · intro j _ hji
    simp [hji.symm]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- On the linear benchmark `diagLinearModel` with `θ = ![2, 1]`, `x = ![1, 0]`, `y = ![0, 1]`,
and `ξ = ![0, 1]`, the FGSM loss-gradient expansion ratio `r_η` is identically `3 / 2` for all
`η > 0`. -/
theorem diagLinearModel_expansionRatio_eq {η : ℝ} (hη : 0 < η) :
    expansionRatio diagLinearModel ![1, 0]
      (fgsmPerturbLoss diagLinearModel sqLoss ![1, 0] ![2, 1] ![0, 1] η binarySign)
      (randomPerturb ![1, 0] η ![0, 1]) ![2, 1] = 3 / 2 := by
  have hgrad0 : inputGrad diagLinearModel sqLoss ![1, 0] ![2, 1] ![0, 1] 0 = 8 := by
    rw [inputGrad_diagLinearModel_sqLoss]
    norm_num
  have hgrad1 : inputGrad diagLinearModel sqLoss ![1, 0] ![2, 1] ![0, 1] 1 = -2 := by
    rw [inputGrad_diagLinearModel_sqLoss]
    norm_num
  have hfgsm0 :
      fgsmPerturbLoss diagLinearModel sqLoss ![1, 0] ![2, 1] ![0, 1] η binarySign 0 = 1 + η := by
    rw [fgsmPerturbLoss_apply, hgrad0, binarySign_of_nonneg (by norm_num)]
    norm_num
  have hfgsm1 :
      fgsmPerturbLoss diagLinearModel sqLoss ![1, 0] ![2, 1] ![0, 1] η binarySign 1 = -η := by
    rw [fgsmPerturbLoss_apply, hgrad1, binarySign_of_neg (by norm_num)]
    norm_num
  have hfgsm_out :
      ‖WithLp.toLp 1 (diagLinearModel ![1, 0] ![2, 1] -
        diagLinearModel
          (fgsmPerturbLoss diagLinearModel sqLoss ![1, 0] ![2, 1] ![0, 1] η binarySign)
          ![2, 1])‖ = 3 * η := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    simp only [Pi.sub_apply, diagLinearModel, hfgsm0, hfgsm1,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
    have h0 : |(2 : ℝ) * 1 - 2 * (1 + η)| = 2 * η := by
      have : (2 : ℝ) * 1 - 2 * (1 + η) = -(2 * η) := by ring
      rw [this, abs_neg, abs_of_pos (by positivity)]
    have h1 : |(1 : ℝ) * 0 - 1 * (-η)| = η := by
      have : (1 : ℝ) * 0 - 1 * (-η) = η := by ring
      rw [this, abs_of_pos hη]
    rw [h0, h1]
    ring
  have hfgsm_in :
      ‖WithLp.toLp 1 (![1, 0] -
        fgsmPerturbLoss diagLinearModel sqLoss ![1, 0] ![2, 1] ![0, 1] η binarySign)‖ =
        2 * η := by
    rw [fgsmPerturbLoss_def, l1Norm_sub_fgsmPerturb _ η isBinarySign_binarySign, abs_of_pos hη]
    norm_num
  have hrand_out :
      ‖WithLp.toLp 1 (diagLinearModel ![1, 0] ![2, 1] -
        diagLinearModel (randomPerturb ![1, 0] η ![0, 1]) ![2, 1])‖ = η := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    simp only [Pi.sub_apply, diagLinearModel, randomPerturb_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs]
    have h0 : |(2 : ℝ) * 1 - 2 * (1 + η * 0)| = 0 := by norm_num
    have h1 : |(1 : ℝ) * 0 - 1 * (0 + η * 1)| = η := by
      have : (1 : ℝ) * 0 - 1 * (0 + η * 1) = -η := by ring
      rw [this, abs_neg, abs_of_pos hη]
    rw [h0, h1, zero_add]
  have hrand_in : ‖WithLp.toLp 1 (![1, 0] - randomPerturb ![1, 0] η ![0, 1])‖ = η := by
    rw [l1Norm_sub_randomPerturb, abs_of_pos hη]
    have hξ_norm : ‖WithLp.toLp 1 (![0, 1] : Fin 2 → ℝ)‖ = 1 := by
      rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
      norm_num [PiLp.toLp_apply]
    rw [hξ_norm, mul_one]
  rw [expansionRatio_def, hfgsm_out, hfgsm_in, hrand_out, hrand_in]
  have hη_ne : η ≠ 0 := hη.ne'
  field_simp

/-- The expansion ratio of `diagLinearModel` converges to `3 / 2` (and does not diverge to `∞`)
as `η → 0⁺`. -/
theorem diagLinearModel_expansionRatio_tendsto :
    Tendsto
      (fun η : ℝ ↦
        expansionRatio diagLinearModel ![1, 0]
          (fgsmPerturbLoss diagLinearModel sqLoss ![1, 0] ![2, 1] ![0, 1] η binarySign)
          (randomPerturb ![1, 0] η ![0, 1]) ![2, 1])
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (3 / 2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  exact (diagLinearModel_expansionRatio_eq hη).symm

/-- By Fréchet differentiability of `diagLinearModel`, its expansion ratio along any nonzero
random direction with non-vanishing directional derivative does not diverge to `∞`. -/
theorem diagLinearModel_not_tendsto_atTop (x θ grad ξ : Fin 2 → ℝ) (hξ : ξ ≠ 0)
    (hθξ : diagLinearMapL1 θ (WithLp.toLp 1 ξ) ≠ 0) :
    ¬ Tendsto
      (fun η : ℝ ↦
        expansionRatio diagLinearModel x (fgsmPerturb x η binarySign grad)
          (randomPerturb x η ξ) θ)
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
  not_tendsto_atTop_expansionRatio_of_hasFDerivAt diagLinearModel x θ isBinarySign_binarySign
    grad ξ (by decide) hξ (diagLinearModel_hasFDerivAt x θ) hθξ

/-- Discontinuous threshold-gate (dropout-style) model on `Fin 2 → ℝ` scaling inputs by `θ` in
the half-space `0 < z 0`. -/
noncomputable def gateStepModel (z : Fin 2 → ℝ) (θ : ℝ) : Fin 2 → ℝ :=
  if 0 < z 0 then fun i ↦ θ * z i else z

/-- Definitional unfolding of `gateStepModel`. -/
theorem gateStepModel_def (z : Fin 2 → ℝ) (θ : ℝ) :
    gateStepModel z θ = if 0 < z 0 then fun i ↦ θ * z i else z :=
  rfl

/-- On the threshold-gate model `gateStepModel` with `x = ![0, 1]`, `θ = 2`, `grad = ![1, 1]`,
and `ξ = ![-1, 1]`, the jump discontinuity and random-direction Lipschitz hypotheses hold on
`η ∈ (0, 1)`. -/
theorem gateStepModel_jump_conds {η : ℝ} (hη : η ∈ Set.Ioo 0 1) :
    (1 ≤ ‖WithLp.toLp 1 (gateStepModel ![0, 1] 2 -
      gateStepModel (fgsmPerturb ![0, 1] η binarySign ![1, 1]) 2)‖) ∧
    (0 < ‖WithLp.toLp 1 (gateStepModel ![0, 1] 2 -
      gateStepModel (randomPerturb ![0, 1] η ![-1, 1]) 2)‖) ∧
    (‖WithLp.toLp 1 (gateStepModel ![0, 1] 2 -
      gateStepModel (randomPerturb ![0, 1] η ![-1, 1]) 2)‖ ≤
      1 * ‖WithLp.toLp 1 (![0, 1] - randomPerturb ![0, 1] η ![-1, 1])‖) := by
  have hη_pos : 0 < η := hη.1
  have hx_val : gateStepModel ![0, 1] 2 = ![0, 1] := by
    simp [gateStepModel]
  have hfgsm0 : fgsmPerturb ![0, 1] η binarySign ![1, 1] 0 = η := by
    rw [fgsmPerturb_apply]
    simp
  have hfgsm1 : fgsmPerturb ![0, 1] η binarySign ![1, 1] 1 = 1 + η := by
    rw [fgsmPerturb_apply]
    simp
  have hfgsm_val : gateStepModel (fgsmPerturb ![0, 1] η binarySign ![1, 1]) 2 =
      fun i ↦ 2 * fgsmPerturb ![0, 1] η binarySign ![1, 1] i := by
    unfold gateStepModel
    split_ifs with h
    · rfl
    · exact absurd (by rw [hfgsm0]; exact hη_pos) h
  have hrand0 : randomPerturb ![0, 1] η ![-1, 1] 0 = -η := by
    simp [randomPerturb_apply]
  have hrand_val : gateStepModel (randomPerturb ![0, 1] η ![-1, 1]) 2 =
      randomPerturb ![0, 1] η ![-1, 1] := by
    unfold gateStepModel
    split_ifs with h
    · exact absurd (by rw [hrand0] at h; exact h) (not_lt.mpr (neg_nonpos.mpr hη_pos.le))
    · rfl
  have hj : 1 ≤ ‖WithLp.toLp 1 (gateStepModel ![0, 1] 2 -
      gateStepModel (fgsmPerturb ![0, 1] η binarySign ![1, 1]) 2)‖ := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two, hx_val, hfgsm_val]
    simp only [Pi.sub_apply, hfgsm0, hfgsm1, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs]
    have h1_abs : |(1 : ℝ) - 2 * (1 + η)| = 1 + 2 * η := by
      have : (1 : ℝ) - 2 * (1 + η) = -(1 + 2 * η) := by ring
      rw [this, abs_neg, abs_of_pos (by positivity)]
    have h0_nonneg : 0 ≤ |(0 : ℝ) - 2 * η| := abs_nonneg _
    linarith
  have hrand_eq : ‖WithLp.toLp 1 (gateStepModel ![0, 1] 2 -
      gateStepModel (randomPerturb ![0, 1] η ![-1, 1]) 2)‖ =
      ‖WithLp.toLp 1 (![0, 1] - randomPerturb ![0, 1] η ![-1, 1])‖ := by
    rw [hx_val, hrand_val]
  have hr_pos : 0 < ‖WithLp.toLp 1 (![0, 1] - randomPerturb ![0, 1] η ![-1, 1])‖ := by
    rw [l1Norm_sub_randomPerturb_pos_iff]
    refine ⟨hη_pos.ne', ?_⟩
    intro h0
    have h := congrFun h0 0
    simp at h
  refine ⟨hj, hrand_eq ▸ hr_pos, ?_⟩
  rw [hrand_eq, one_mul]

/-- The expansion ratio of `gateStepModel` diverges to `∞` as `η → 0⁺`. -/
theorem gateStepModel_expansionRatio_tendsto_atTop :
    Tendsto
      (fun η : ℝ ↦
        expansionRatio gateStepModel ![0, 1]
          (fgsmPerturb ![0, 1] η binarySign ![1, 1])
          (randomPerturb ![0, 1] η ![-1, 1]) 2)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  refine tendsto_expansionRatio_atTop_of_jump gateStepModel ![0, 1] 2 isBinarySign_binarySign
    ![1, 1] ![-1, 1] (by decide) zero_lt_one zero_lt_one zero_lt_one ?_ ?_ ?_
  · intro η hη
    exact (gateStepModel_jump_conds hη).1
  · intro η hη
    exact (gateStepModel_jump_conds hη).2.1
  · intro η hη
    exact (gateStepModel_jump_conds hη).2.2

end Papers.arxiv_2304_06575
