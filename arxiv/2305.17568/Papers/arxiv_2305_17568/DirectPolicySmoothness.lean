module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghao Ying, Yunkai Zhang, Yuhao Ding,
   Alec Koppel, Javad Lavaei, "Scalable Primal-Dual Actor-Critic Method for Safe Multi-Agent RL
   with General Utilities", arXiv:2305.17568 (v1), https://arxiv.org/abs/2305.17568. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2305_17568.DualityAndProperties

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linter.Style
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Direct Policy Smoothness and Normalized Occupancy Erratum (`Proposition F.1`)

Formalization of Appendix F.1 (`Proposition F.1`) of Donghao Ying,
Yunkai Zhang, Yuhao Ding, Alec Koppel, and Javad Lavaei, *Scalable Primal-Dual Actor-Critic Method
for Safe Multi-Agent RL with General Utilities* (`arXiv:2305.17568v1`), covering Euclidean policy
distance, unnormalized and normalized direct policy gradients, an explicit 2-state, 2-action
counterexample refuting the $(1 - \gamma)^{-2}$ smoothness bound for the unnormalized occupancy
measure, the repaired unnormalized bound, and the exact normalized Proposition F.1 bound.

## Main declarations

* `Papers.arxiv_2305_17568.policyVecL2Norm`, `Papers.arxiv_2305_17568.directPolicyGrad`:
  Euclidean policy distance and unnormalized direct policy gradient.
* `Papers.arxiv_2305_17568.prop_smoothness_of_F_erratum_counterexample`: 2-state, 2-action
  counterexample showing that the unnormalized occupancy measure violates Proposition F.1 with
  the normalized $(1 - \gamma)^{-2}$ smoothness constant.
* `Papers.arxiv_2305_17568.prop_smoothness_of_F_repaired`,
  `Papers.arxiv_2305_17568.prop_smoothness_of_F_normalized`: repaired unnormalized
  Proposition F.1 and exact normalized Proposition F.1.

## Source correspondence

Corresponds to `arXiv:2305.17568v1`, Appendix F.1 (`app/appendix3.tex`, lines 21–48).

## Formalization Notes

- In `app/appendix3.tex`, the smoothness constant
  $\ell_F = (4\ell_{f,1}\gamma|\mathcal{A}| + \ell_{f,2}|\mathcal{A}|^{3/2}) / (1 - \gamma)^2$
  assumes the normalized occupancy measure $(1 - \gamma)\lambda^\pi$, whereas
  Eq. (1) (`file/2_preliminary.tex`) defines the unnormalized $\lambda^\pi$ of total mass
  $(1 - \gamma)^{-1}$. `prop_smoothness_of_F_erratum_counterexample` refutes the unnormalized
  claim with $\ell_F$, `prop_smoothness_of_F_repaired` proves the repaired unnormalized bound,
  and `prop_smoothness_of_F_normalized` recovers the exact paper constant for
  $(1 - \gamma)\lambda^\pi$.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2305_17568

section DirectParameterization

section Defs

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Euclidean $\ell_2$-distance between two stochastic policies $\pi_1, \pi_2 : S \to \Delta(A)$
viewed as vectors in $\mathbb{R}^{S \times A}$. -/
def policyVecL2Norm (π₁ π₂ : S → PMF A) : ℝ :=
  localOccL2Norm fun sa : S × A ↦ (π₁ sa.1 sa.2).toReal - (π₂ sa.1 sa.2).toReal

/-- Definitional unfolding of `policyVecL2Norm`. -/
theorem policyVecL2Norm_def (π₁ π₂ : S → PMF A) :
    policyVecL2Norm π₁ π₂ =
      localOccL2Norm fun sa : S × A ↦ (π₁ sa.1 sa.2).toReal - (π₂ sa.1 sa.2).toReal := (rfl)

/-- Nonnegativity of `policyVecL2Norm`. -/
theorem policyVecL2Norm_nonneg (π₁ π₂ : S → PMF A) : 0 ≤ policyVecL2Norm π₁ π₂ :=
  localOccL2Norm_nonneg _

/-- Symmetry of `policyVecL2Norm`. -/
theorem policyVecL2Norm_comm (π₁ π₂ : S → PMF A) :
    policyVecL2Norm π₁ π₂ = policyVecL2Norm π₂ π₁ := by
  simp only [policyVecL2Norm_def, localOccL2Norm_def]
  exact congr_arg Real.sqrt (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Exact direct policy gradient vector
$(\nabla_\pi f(\lambda^\pi))(s, a) = \rho_\pi(s)\,Q^\pi(\nabla_\lambda f(\lambda^\pi); s, a)$
for an unnormalized occupancy functional $f(\lambda^\pi)$. -/
def directPolicyGrad (P : S → A → PMF S) (ρ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (f : (S × A → ℝ) → ℝ) (π : S → PMF A) : S × A → ℝ :=
  fun sa ↦ ProbabilityTheory.stateOccupancy P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π sa.1 *
    ProbabilityTheory.randPolicyQValue P (Function.curry (eucGrad f
      (ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π)))
      hγ₀ hγ₁ π sa

/-- Definitional unfolding of `directPolicyGrad`. -/
theorem directPolicyGrad_def (P : S → A → PMF S) (ρ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (f : (S × A → ℝ) → ℝ) (π : S → PMF A) :
    directPolicyGrad P ρ hγ₀ hγ₁ f π = fun sa ↦
      ProbabilityTheory.stateOccupancy P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π sa.1 *
        ProbabilityTheory.randPolicyQValue P (Function.curry (eucGrad f
          (ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π)))
          hγ₀ hγ₁ π sa := (rfl)

/-- Pointwise evaluation formula for `directPolicyGrad`. -/
@[simp]
theorem directPolicyGrad_apply (P : S → A → PMF S) (ρ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (f : (S × A → ℝ) → ℝ) (π : S → PMF A) (sa : S × A) :
    directPolicyGrad P ρ hγ₀ hγ₁ f π sa =
      ProbabilityTheory.stateOccupancy P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π sa.1 *
        ProbabilityTheory.randPolicyQValue P (Function.curry (eucGrad f
          (ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π)))
          hγ₀ hγ₁ π sa := (rfl)

end Defs

section DirectHelpers

private theorem abs_curry_le_norm {S A : Type*} [Fintype S] [Fintype A]
    (v : S × A → ℝ) (s : S) (a : A) : |Function.curry v s a| ≤ ‖v‖ := by
  simpa only [Function.curry_apply, Real.norm_eq_abs] using norm_le_pi_norm v (s, a)

private theorem abs_sum_mul_le_localOccL2Norm {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    |∑ p : ι, u p * v p| ≤ localOccL2Norm u * localOccL2Norm v := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) u v
  rw [← localOccL2Norm_sq u, ← localOccL2Norm_sq v, ← sq_abs (∑ p, u p * v p), ← mul_pow] at h
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (localOccL2Norm_nonneg u) (localOccL2Norm_nonneg v)) h

private theorem localOccL2Norm_le_sum_abs {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    localOccL2Norm v ≤ ∑ p : ι, |v p| := by
  rw [localOccL2Norm_def]
  refine (Real.sqrt_le_sqrt ?_).trans_eq
    (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  simp_rw [← sq_abs (v _)]; exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _

private theorem localOccL2Norm_add_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    localOccL2Norm (u + v) ≤ localOccL2Norm u + localOccL2Norm v := by
  have hcs := (le_abs_self _).trans (abs_sum_mul_le_localOccL2Norm u v)
  have hexp : (localOccL2Norm (u + v)) ^ 2 =
      (localOccL2Norm u) ^ 2 + 2 * ∑ p : ι, u p * v p + (localOccL2Norm v) ^ 2 := by
    simp only [localOccL2Norm_sq, Pi.add_apply, add_sq', mul_assoc, Finset.sum_add_distrib,
      ← Finset.mul_sum]; ring
  nlinarith [localOccL2Norm_nonneg (u + v), localOccL2Norm_nonneg u, localOccL2Norm_nonneg v]

private theorem localOccL2Norm_smul {ι : Type*} [Fintype ι] (c : ℝ) (v : ι → ℝ) :
    localOccL2Norm (c • v) = |c| * localOccL2Norm v := by
  rw [localOccL2Norm_def, localOccL2Norm_def, ← Real.sqrt_sq_eq_abs,
    ← Real.sqrt_mul (sq_nonneg c), Finset.mul_sum]
  exact congr_arg Real.sqrt (Finset.sum_congr rfl fun _ _ ↦ by simp [mul_pow])

private theorem sum_abs_policy_sub_le_sqrt_card_mul {S A : Type*} [Fintype S] [Fintype A]
    (π₁ π₂ : S → PMF A) (s : S) :
    ∑ a : A, |(π₁ s a).toReal - (π₂ s a).toReal| ≤
      Real.sqrt (Fintype.card A) * policyVecL2Norm π₁ π₂ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset A)
    (fun a ↦ |(π₁ s a).toReal - (π₂ s a).toReal|) (fun _ ↦ (1 : ℝ))
  have h1 : ∑ a : A, |(π₁ s a).toReal - (π₂ s a).toReal| ^ 2 ≤ (policyVecL2Norm π₁ π₂) ^ 2 := by
    rw [policyVecL2Norm_def, localOccL2Norm_sq, Fintype.sum_prod_type]; simp_rw [sq_abs]
    exact Finset.single_le_sum
      (f := fun s' ↦ ∑ a : A, ((π₁ s' a).toReal - (π₂ s' a).toReal) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ s)
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hcs
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (Real.sqrt_nonneg _) (policyVecL2Norm_nonneg π₁ π₂)) (hcs.trans
      ((mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans_eq
        (by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring)))

private theorem abs_randPolicyQValue_sub_policy_le {S A : Type*} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {B_r C : ℝ} (hBr : 0 ≤ B_r) (hr : ∀ s a, |r s a| ≤ B_r) (π₁ π₂ : S → PMF A)
    (hπ : ∀ s, ∑ a : A, |(π₁ s a).toReal - (π₂ s a).toReal| ≤ C) (s : S) (a : A) :
    |ProbabilityTheory.randPolicyQValue P r hγ₀ hγ₁ π₁ (s, a) -
        ProbabilityTheory.randPolicyQValue P r hγ₀ hγ₁ π₂ (s, a)| ≤
      γ * B_r * C / (1 - γ) ^ 2 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  let μa : S → ℝ := fun s' ↦ (P s a s').toReal
  let ρ₁ := ProbabilityTheory.stateOccupancy P hγ₀ hγ₁ μa π₁
  rw [ProbabilityTheory.randPolicyQValue_eq_bellmanActionVal,
    ProbabilityTheory.randPolicyQValue_eq_bellmanActionVal,
    ProbabilityTheory.bellmanActionVal_def, ProbabilityTheory.bellmanActionVal_def,
    add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [abs_mul, abs_of_nonneg hγ₀,
    ProbabilityTheory.sum_mul_randPolicyValue_sub_eq P r hγ₀ hγ₁ μa π₁ π₂]
  have hrow : ∀ s'', |∑ a'' : A, ρ₁ s'' * ((π₁ s'' a'').toReal - (π₂ s'' a'').toReal) *
      ProbabilityTheory.randPolicyQValue P r hγ₀ hγ₁ π₂ (s'', a'')| ≤
      ρ₁ s'' * (B_r / (1 - γ) * C) := fun s'' ↦ by
    have hρ := ProbabilityTheory.stateOccupancy_nonneg P hγ₀ hγ₁
      (μ := μa) (fun _ ↦ ENNReal.toReal_nonneg) π₁ s''
    calc
      |∑ a'' : A, ρ₁ s'' * ((π₁ s'' a'').toReal - (π₂ s'' a'').toReal) *
          ProbabilityTheory.randPolicyQValue P r hγ₀ hγ₁ π₂ (s'', a'')|
        ≤ ∑ a'' : A, |ρ₁ s'' * ((π₁ s'' a'').toReal - (π₂ s'' a'').toReal) *
            ProbabilityTheory.randPolicyQValue P r hγ₀ hγ₁ π₂ (s'', a'')| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a'' : A, ρ₁ s'' * |(π₁ s'' a'').toReal - (π₂ s'' a'').toReal| *
            (B_r / (1 - γ)) := by
          refine Finset.sum_le_sum fun a'' _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hρ]
          exact mul_le_mul_of_nonneg_left
            (ProbabilityTheory.abs_randPolicyQValue_le P r hγ₀ hγ₁ π₂ hr s'' a'')
            (mul_nonneg hρ (abs_nonneg _))
      _ = ρ₁ s'' * (B_r / (1 - γ)) * ∑ a'' : A, |(π₁ s'' a'').toReal - (π₂ s'' a'').toReal| := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ρ₁ s'' * (B_r / (1 - γ) * C) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hπ s'') (div_nonneg hBr h1γ.le)) hρ
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun s'' _ ↦ hrow s'')) hγ₀).trans_eq ?_
  rw [← Finset.sum_mul, ProbabilityTheory.sum_stateOccupancy P hγ₀ hγ₁ μa π₁,
    show ∑ s', μa s' = 1 from PMF.sum_toReal_eq_one (P s a)]
  field_simp [h1γ.ne']

private def scaledDirectGrad {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S)
    (ρ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (c : ℝ) (f : (S × A → ℝ) → ℝ)
    (π : S → PMF A) : S × A → ℝ :=
  fun sa ↦ c * ProbabilityTheory.stateOccupancy P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π sa.1 *
    ProbabilityTheory.randPolicyQValue P (Function.curry (eucGrad f
      (c • ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π)))
      hγ₀ hγ₁ π sa

private theorem scaledDirectGrad_one {S A : Type*} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (ρ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (f : (S × A → ℝ) → ℝ) (π : S → PMF A) :
    scaledDirectGrad P ρ hγ₀ hγ₁ 1 f π = directPolicyGrad P ρ hγ₀ hγ₁ f π := by
  ext sa; simp [scaledDirectGrad, directPolicyGrad]

private theorem localOccL2Norm_state_mul_le {S A : Type*} [Fintype S] [Fintype A]
    (w : S → ℝ) (d : S → A → ℝ) {c D W : ℝ} (hc : 0 ≤ c) (hD : 0 ≤ D)
    (hW : ∑ s : S, |w s| ≤ W) (hd : ∀ s a, |d s a| ≤ D) :
    localOccL2Norm (fun sa : S × A ↦ c * w sa.1 * d sa.1 sa.2) ≤
      Real.sqrt (Fintype.card A) * c * D * W := by
  have hW0 : 0 ≤ W := (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans hW
  rw [localOccL2Norm_def]
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
  calc ∑ sa : S × A, (c * w sa.1 * d sa.1 sa.2) ^ 2
      = ∑ s : S, ∑ a : A, (c * |w s| * |d s a|) ^ 2 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [mul_pow, sq_abs]
    _ ≤ ∑ s : S, ∑ _a : A, (c * |w s| * D) ^ 2 := by
        refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦ ?_
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (hd s a) (mul_nonneg hc (abs_nonneg _))) 2
    _ = ((Fintype.card A : ℝ) * c ^ 2 * D ^ 2) * ∑ s : S, |w s| ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ((Fintype.card A : ℝ) * c ^ 2 * D ^ 2) * W ^ 2 :=
        mul_le_mul_of_nonneg_left ((Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _)
          |>.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hW 2))
          (by positivity)
    _ = (Real.sqrt (Fintype.card A) * c * D * W) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

private theorem localOccL2Norm_scaledDirectGrad_sub_le {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] (P : S → A → PMF S) (ρ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {c ℓf₁ ℓf₂ : ℝ} (hc : 0 ≤ c) (hℓ₁ : 0 ≤ ℓf₁) (hℓ₂ : 0 ≤ ℓf₂) (f : (S × A → ℝ) → ℝ)
    (π₁ π₂ : S → PMF A)
    (hf₁ : ∀ π ∈ ({π₁, π₂} : Set (S → PMF A)),
      ‖eucGrad f (c • ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π)‖
        ≤ ℓf₁)
    (hf₂ :
      ‖eucGrad f (c • ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π₁) -
          eucGrad f
            (c • ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π₂)‖ ≤
        ℓf₂ * localOccL2Norm
          (c • ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π₁ -
            c • ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π₂)) :
    localOccL2Norm (scaledDirectGrad P ρ hγ₀ hγ₁ c f π₁ - scaledDirectGrad P ρ hγ₀ hγ₁ c f π₂) ≤
      (4 * c * ℓf₁ * γ * (Fintype.card A : ℝ) / (1 - γ) ^ 3 +
        c ^ 2 * ℓf₂ * (Fintype.card A : ℝ) ^ ((3 : ℝ) / 2) / (1 - γ) ^ 4) *
        policyVecL2Norm π₁ π₂ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  let μρ : S → ℝ := fun s ↦ (ρ s).toReal
  let ρ₁ := ProbabilityTheory.stateOccupancy P hγ₀ hγ₁ μρ π₁
  let ρ₂ := ProbabilityTheory.stateOccupancy P hγ₀ hγ₁ μρ π₂
  let ν₁ := ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ μρ π₁
  let ν₂ := ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ μρ π₂
  let r₁ := Function.curry (eucGrad f (c • ν₁))
  let r₂ := Function.curry (eucGrad f (c • ν₂))
  let Q₁ := ProbabilityTheory.randPolicyQValue P r₁ hγ₀ hγ₁ π₁
  let Q₂ := ProbabilityTheory.randPolicyQValue P r₂ hγ₀ hγ₁ π₂
  let Q₁₂ := ProbabilityTheory.randPolicyQValue P r₂ hγ₀ hγ₁ π₁
  let Δ := policyVecL2Norm π₁ π₂
  have hΔ : 0 ≤ Δ := policyVecL2Norm_nonneg π₁ π₂
  have hr₁ : ∀ s a, |r₁ s a| ≤ ℓf₁ :=
    fun s a ↦ (abs_curry_le_norm _ s a).trans (hf₁ π₁ (Set.mem_insert π₁ _))
  have hr₂ : ∀ s a, |r₂ s a| ≤ ℓf₁ :=
    fun s a ↦ (abs_curry_le_norm _ s a).trans (hf₁ π₂ (Set.mem_insert_of_mem π₁ rfl))
  have hπ_row := sum_abs_policy_sub_le_sqrt_card_mul π₁ π₂
  have hsqA : Real.sqrt (Fintype.card A) ^ 2 = (Fintype.card A : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg _)
  let t₁ : S × A → ℝ := fun sa ↦ c * (ρ₁ sa.1 - ρ₂ sa.1) * Q₁ sa
  let t₂ : S × A → ℝ := fun sa ↦ c * ρ₂ sa.1 * (Q₁₂ sa - Q₂ sa)
  let t₃ : S × A → ℝ := fun sa ↦ c * ρ₂ sa.1 * (Q₁ sa - Q₁₂ sa)
  have hsplit : scaledDirectGrad P ρ hγ₀ hγ₁ c f π₁ - scaledDirectGrad P ρ hγ₀ hγ₁ c f π₂ =
      t₁ + (t₂ + t₃) := by
    ext sa; simp only [Pi.sub_apply, Pi.add_apply, scaledDirectGrad, t₁, t₂, t₃, ρ₁, ρ₂, Q₁, Q₂,
      Q₁₂]; ring
  have hμρ : ∑ s : S, μρ s = 1 := PMF.sum_toReal_eq_one ρ
  have hρ₂_sum : ∑ s : S, |ρ₂ s| ≤ (1 - γ)⁻¹ := by
    have hnn := ProbabilityTheory.stateOccupancy_nonneg P hγ₀ hγ₁
      (μ := μρ) (fun _ ↦ ENNReal.toReal_nonneg) π₂
    rw [Finset.sum_congr rfl fun s _ ↦ abs_of_nonneg (hnn s),
      ProbabilityTheory.sum_stateOccupancy P hγ₀ hγ₁ μρ π₂, hμρ, one_div]
  have hρ_l1 := ProbabilityTheory.sum_abs_stateOccupancy_sub_le P hγ₀ hγ₁
    (μ := μρ) (fun _ ↦ ENNReal.toReal_nonneg) hπ_row
  have hν_l1 := ProbabilityTheory.sum_abs_policyOccupancyFlow_sub_le P hγ₀ hγ₁
    (μ := μρ) (fun _ ↦ ENNReal.toReal_nonneg) hπ_row
  rw [hμρ, one_mul] at hρ_l1 hν_l1
  have ht₁ : localOccL2Norm t₁ ≤ (c * ℓf₁ * γ * (Fintype.card A : ℝ) / (1 - γ) ^ 3) * Δ := by
    refine (localOccL2Norm_state_mul_le (fun s ↦ ρ₁ s - ρ₂ s) (fun s a ↦ Q₁ (s, a)) hc
      (div_nonneg hℓ₁ h1γ.le) hρ_l1 (fun s a ↦
        ProbabilityTheory.abs_randPolicyQValue_le P r₁ hγ₀ hγ₁ π₁ hr₁ s a)).trans_eq ?_
    field_simp [h1γ.ne']; ring_nf; rw [hsqA]; ring
  have ht₂ : localOccL2Norm t₂ ≤ (c * ℓf₁ * γ * (Fintype.card A : ℝ) / (1 - γ) ^ 3) * Δ := by
    refine (localOccL2Norm_state_mul_le ρ₂ (fun s a ↦ Q₁₂ (s, a) - Q₂ (s, a)) hc (by positivity)
      hρ₂_sum (fun s a ↦ abs_randPolicyQValue_sub_policy_le P r₂ hγ₀ hγ₁ hℓ₁ hr₂
        π₁ π₂ hπ_row s a)).trans_eq ?_
    field_simp [h1γ.ne']; ring_nf; rw [hsqA]; ring
  have ht₃ : localOccL2Norm t₃ ≤ (c ^ 2 * ℓf₂ * (Fintype.card A : ℝ) / (1 - γ) ^ 4) * Δ := by
    have hν_l2 : localOccL2Norm (c • ν₁ - c • ν₂) ≤
        c * Real.sqrt (Fintype.card A) * Δ / (1 - γ) ^ 2 := by
      rw [show c • ν₁ - c • ν₂ = c • (ν₁ - ν₂) by ext sa; simp; ring, localOccL2Norm_smul,
        abs_of_nonneg hc]
      exact (mul_le_mul_of_nonneg_left ((localOccL2Norm_le_sum_abs _).trans hν_l1) hc).trans_eq
        (by ring)
    refine (localOccL2Norm_state_mul_le ρ₂ (fun s a ↦ Q₁ (s, a) - Q₁₂ (s, a)) hc
      (D := ℓf₂ * (c * Real.sqrt (Fintype.card A) * Δ / (1 - γ) ^ 2) / (1 - γ))
      (by positivity) hρ₂_sum fun s a ↦ ?_).trans_eq ?_
    · rw [show Q₁ (s, a) - Q₁₂ (s, a) =
          ProbabilityTheory.randPolicyQValue P (r₁ - r₂) hγ₀ hγ₁ π₁ (s, a) from
        (ProbabilityTheory.randPolicyQValue_sub P r₁ r₂ hγ₀ hγ₁ π₁ s a).symm]
      exact ProbabilityTheory.abs_randPolicyQValue_le P (r₁ - r₂) hγ₀ hγ₁ π₁ (fun s' a' ↦
        (abs_curry_le_norm (eucGrad f (c • ν₁) - eucGrad f (c • ν₂)) s' a').trans
          (hf₂.trans (mul_le_mul_of_nonneg_left hν_l2 hℓ₂))) s a
    · field_simp [h1γ.ne']; ring_nf; rw [hsqA]; ring
  have hAle : (Fintype.card A : ℝ) ≤ (Fintype.card A : ℝ) ^ ((3 : ℝ) / 2) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast Fintype.card_pos (α := A)) (by norm_num : (1 : ℝ) ≤ (3 : ℝ) / 2)
  have hcoeff : 2 * (c * ℓf₁ * γ * (Fintype.card A : ℝ) / (1 - γ) ^ 3) +
      c ^ 2 * ℓf₂ * (Fintype.card A : ℝ) / (1 - γ) ^ 4 ≤
      4 * c * ℓf₁ * γ * (Fintype.card A : ℝ) / (1 - γ) ^ 3 +
        c ^ 2 * ℓf₂ * (Fintype.card A : ℝ) ^ ((3 : ℝ) / 2) / (1 - γ) ^ 4 := by
    rw [show 4 * c * ℓf₁ * γ * (Fintype.card A : ℝ) / (1 - γ) ^ 3 =
      4 * (c * ℓf₁ * γ * (Fintype.card A : ℝ) / (1 - γ) ^ 3) by ring]
    have h0 : 0 ≤ c * ℓf₁ * γ * (Fintype.card A : ℝ) / (1 - γ) ^ 3 := by positivity
    exact add_le_add (by linarith) (by gcongr)
  rw [hsplit]
  exact ((localOccL2Norm_add_le t₁ (t₂ + t₃)).trans
    (add_le_add le_rfl (localOccL2Norm_add_le t₂ t₃))).trans
    (((add_le_add ht₁ (add_le_add ht₂ ht₃)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right hcoeff hΔ))

private def mixPolicyExt {S A : Type*} [Fintype A] (π₁ π₂ : S → PMF A) (t : ℝ) (s : S) :
    PMF A :=
  let u : ℝ := max 0 (min 1 t)
  PMF.ofFintype
    (fun a : A ↦ ENNReal.ofReal ((1 - u) * (π₁ s a).toReal + u * (π₂ s a).toReal)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ add_nonneg
      (mul_nonneg (sub_nonneg.mpr (max_le zero_le_one (min_le_left _ _))) ENNReal.toReal_nonneg)
      (mul_nonneg (le_max_left _ _) ENNReal.toReal_nonneg)]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
    rw [show (1 - u) + u = 1 by ring, ENNReal.ofReal_one]

private theorem mixPolicyExt_toReal {S A : Type*} [Fintype A] (π₁ π₂ : S → PMF A) (t : ℝ)
    (s : S) (a : A) :
    (mixPolicyExt π₁ π₂ t s a).toReal =
      (1 - max 0 (min 1 t)) * (π₁ s a).toReal + max 0 (min 1 t) * (π₂ s a).toReal :=
  ENNReal.toReal_ofReal (add_nonneg
    (mul_nonneg (sub_nonneg.mpr (max_le zero_le_one (min_le_left _ _))) ENNReal.toReal_nonneg)
    (mul_nonneg (le_max_left _ _) ENNReal.toReal_nonneg))

private theorem mixPolicyExt_zero {S A : Type*} [Fintype A] (π₁ π₂ : S → PMF A) :
    mixPolicyExt π₁ π₂ 0 = π₁ := by
  ext s a; rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    mixPolicyExt_toReal]; simp

private theorem mixPolicyExt_one {S A : Type*} [Fintype A] (π₁ π₂ : S → PMF A) :
    mixPolicyExt π₁ π₂ 1 = π₂ := by
  ext s a; rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    mixPolicyExt_toReal]; simp

private theorem continuous_policyOccupancyFlow_mixPolicyExt {S A : Type*} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (ρ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π₁ π₂ : S → PMF A) :
    Continuous fun t : ℝ ↦
      ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal)
        (mixPolicyExt π₁ π₂ t) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  let u : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  let flow := ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal)
  refine continuous_pi fun sa ↦ Metric.continuous_iff.mpr fun t₀ ε hε ↦ ?_
  let K : ℝ := 2 / (1 - γ) ^ 2 + 1
  have hK : 0 < K := by positivity
  obtain ⟨δ, hδ, hδ_u⟩ := Metric.continuous_iff.mp (by fun_prop : Continuous u) t₀ (ε / K)
    (div_pos hε hK)
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hπ : ∀ s, ∑ a : A, |(mixPolicyExt π₁ π₂ t s a).toReal -
      (mixPolicyExt π₁ π₂ t₀ s a).toReal| ≤ 2 * |u t - u t₀| := fun s ↦ by
    have hterm : ∀ a : A, |(mixPolicyExt π₁ π₂ t s a).toReal -
        (mixPolicyExt π₁ π₂ t₀ s a).toReal| ≤
        |u t - u t₀| * ((π₂ s a).toReal + (π₁ s a).toReal) := fun a ↦ by
      rw [mixPolicyExt_toReal, mixPolicyExt_toReal, show (1 - u t) * (π₁ s a).toReal +
          u t * (π₂ s a).toReal - ((1 - u t₀) * (π₁ s a).toReal + u t₀ * (π₂ s a).toReal) =
        (u t - u t₀) * ((π₂ s a).toReal - (π₁ s a).toReal) by dsimp only [u]; ring, abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]))
        (abs_nonneg _)
    exact (Finset.sum_le_sum fun a _ ↦ hterm a).trans_eq (by
      rw [← Finset.mul_sum, Finset.sum_add_distrib,
        PMF.sum_toReal_eq_one (π₁ s), PMF.sum_toReal_eq_one (π₂ s)]; ring)
  have hocc := ProbabilityTheory.sum_abs_policyOccupancyFlow_sub_le P hγ₀ hγ₁
    (μ := fun s ↦ (ρ s).toReal) (fun _ ↦ ENNReal.toReal_nonneg) hπ
  rw [PMF.sum_toReal_eq_one, one_mul] at hocc
  rw [Real.dist_eq]
  calc |flow (mixPolicyExt π₁ π₂ t) sa - flow (mixPolicyExt π₁ π₂ t₀) sa|
      ≤ ∑ p : S × A, |flow (mixPolicyExt π₁ π₂ t) p - flow (mixPolicyExt π₁ π₂ t₀) p| :=
        Finset.single_le_sum (f := fun p ↦ |flow (mixPolicyExt π₁ π₂ t) p -
          flow (mixPolicyExt π₁ π₂ t₀) p|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ sa)
    _ ≤ (2 / (1 - γ) ^ 2) * (ε / K) := by
        refine hocc.trans ?_
        rw [show 2 * |u t - u t₀| / (1 - γ) ^ 2 = (2 / (1 - γ) ^ 2) * |u t - u t₀| by ring]
        exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using (hδ_u t ht).le)
          (by positivity)
    _ < ε := (mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε hK)).trans_eq
        (mul_div_cancel₀ ε hK.ne')

private theorem hasDerivAt_comp_scaledFlow {S A : Type*} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (ρ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {c : ℝ}
    (f : (S × A → ℝ) → ℝ) (π₁ π₂ : S → PMF A) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hf_diff : DifferentiableAt ℝ f
      (c • ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal)
        (mixPolicyExt π₁ π₂ t))) :
    HasDerivAt
      (fun t' ↦ f (c • ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal)
        (mixPolicyExt π₁ π₂ t')))
      (∑ sa : S × A, scaledDirectGrad P ρ hγ₀ hγ₁ c f (mixPolicyExt π₁ π₂ t) sa *
        ((π₂ sa.1 sa.2).toReal - (π₁ sa.1 sa.2).toReal)) t := by
  classical
  let μρ : S → ℝ := fun s ↦ (ρ s).toReal
  let πt := mixPolicyExt π₁ π₂
  let flow := ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ μρ
  let dπ : S → A → ℝ →L[ℝ] ℝ :=
    fun s a ↦ ContinuousLinearMap.toSpanSingleton ℝ ((π₂ s a).toReal - (π₁ s a).toReal)
  have hdπ : ∀ s a, HasFDerivAt (fun t' : ℝ ↦ (πt t' s a).toReal) (dπ s a) t := fun s a ↦ by
    have hev : (fun t' : ℝ ↦ (πt t' s a).toReal) =ᶠ[𝓝 t]
        fun t' : ℝ ↦ (1 - t') * (π₁ s a).toReal + t' * (π₂ s a).toReal := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with t' ht'
      rw [mixPolicyExt_toReal, min_eq_right ht'.2.le, max_eq_right ht'.1.le]
    exact (((((hasDerivAt_id t).const_sub 1).mul_const (π₁ s a).toReal).add
      ((hasDerivAt_id t).mul_const (π₂ s a).toReal)).congr_deriv (by ring)
      |>.congr_of_eventuallyEq hev).hasFDerivAt
  have hcoord : ∀ sa : S × A,
      HasGradientAt (fun t' ↦ c * flow (πt t') sa)
        (c * gradient (fun t' ↦ flow (πt t') sa) t) t := fun sa ↦ by
    obtain ⟨d, hd⟩ := hasGradientAt_policyOccupancyFlow_coord P ρ hγ₀ hγ₁ πt t
      (fun s a ↦ (hdπ s a).differentiableAt) sa
    have hcf : HasGradientAt (fun t' ↦ c * flow (πt t') sa) (c * d) t := by
      rw [hasGradientAt_iff_hasFDerivAt, ← smul_eq_mul, map_smul]; exact hd.hasFDerivAt.const_smul c
    dsimp only [flow, μρ]; rwa [hd.gradient]
  have hcomp := (hasGradientAt_comp_eucGrad (lam := fun t' : ℝ ↦ c • flow (πt t'))
    hf_diff hcoord).hasDerivAt
  let g : S × A → ℝ := eucGrad f (c • flow (πt t))
  have hv_sum := gradient_policyValue_eq_sum_euc P (Function.curry g) ρ hγ₀ hγ₁ πt t
    (fun s a ↦ (hdπ s a).differentiableAt)
  have hv_raw : gradient (fun θ' ↦ ∑ sa : S × A, flow (πt θ') sa * g sa) t =
      ∑ s : S, ∑ a : A, (ProbabilityTheory.stateOccupancy P hγ₀ hγ₁ μρ (πt t) s *
        ProbabilityTheory.randPolicyQValue P (Function.curry g) hγ₀ hγ₁ (πt t) (s, a)) *
        ((π₂ s a).toReal - (π₁ s a).toReal) := by
    have hgrad := (ProbabilityTheory.hasFDerivAt_sum_policyOccupancyFlow_mul_reward P
      (Function.curry g) hγ₀ hγ₁ (μ := μρ) (fun _ ↦ ENNReal.toReal_nonneg) πt dπ
      t hdπ).hasDerivAt.hasGradientAt.gradient
    simpa only [Function.curry_apply, Prod.mk.eta, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, dπ, ContinuousLinearMap.toSpanSingleton_apply, one_mul,
      flow, starRingEnd_apply, star_trivial] using hgrad
  have hv_eq : ∑ sa : S × A, g sa * gradient (fun t' ↦ flow (πt t') sa) t =
      ∑ s : S, ∑ a : A, (ProbabilityTheory.stateOccupancy P hγ₀ hγ₁ μρ (πt t) s *
        ProbabilityTheory.randPolicyQValue P (Function.curry g) hγ₀ hγ₁ (πt t) (s, a)) *
        ((π₂ s a).toReal - (π₁ s a).toReal) := by
    have h1 : gradient (globalPolicyValue P (Function.curry g) ρ hγ₀ hγ₁ ∘ πt) t =
        gradient (fun θ' ↦ ∑ sa : S × A, flow (πt θ') sa * g sa) t := by
      congr 1; ext θ'; exact globalPolicyValue_def P (Function.curry g) ρ hγ₀ hγ₁ (πt θ')
    have hv := hv_sum.symm.trans (h1.trans hv_raw)
    simpa only [Function.curry_apply, Prod.mk.eta, smul_eq_mul] using hv
  refine hcomp.congr_deriv ?_
  change (starRingEnd ℝ) (∑ sa : S × A, g sa • (c * gradient (fun t' ↦ flow (πt t') sa) t)) = _
  simp only [starRingEnd_apply, star_trivial, smul_eq_mul]
  rw [Finset.sum_congr rfl (fun sa _ ↦ mul_left_comm (g sa) c _), ← Finset.mul_sum, hv_eq,
    Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by dsimp only [scaledDirectGrad, g]; ring

private theorem scaledDirectGrad_taylor_bound {S A : Type*} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (ρ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {c L : ℝ} (hL : 0 ≤ L)
    (f : (S × A → ℝ) → ℝ) (π₁ π₂ : S → PMF A)
    (hf_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ f
      (c • ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal)
        (mixPolicyExt π₁ π₂ t)))
    (hlip : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      localOccL2Norm (scaledDirectGrad P ρ hγ₀ hγ₁ c f (mixPolicyExt π₁ π₂ t) -
          scaledDirectGrad P ρ hγ₀ hγ₁ c f π₁) ≤ L * policyVecL2Norm (mixPolicyExt π₁ π₂ t) π₁) :
    |f (c • ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π₂) -
        f (c • ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π₁) -
        ∑ sa : S × A, scaledDirectGrad P ρ hγ₀ hγ₁ c f π₁ sa *
          ((π₂ sa.1 sa.2).toReal - (π₁ sa.1 sa.2).toReal)| ≤
      (L / 2) * (policyVecL2Norm π₁ π₂) ^ 2 := by
  let flow := ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal)
  let F : ℝ → ℝ := fun t ↦ f (c • flow (mixPolicyExt π₁ π₂ t))
  let g : ℝ → S × A → ℝ := fun t ↦ scaledDirectGrad P ρ hγ₀ hγ₁ c f (mixPolicyExt π₁ π₂ t)
  let dπ : S × A → ℝ := fun sa ↦ (π₂ sa.1 sa.2).toReal - (π₁ sa.1 sa.2).toReal
  let Δ := policyVecL2Norm π₁ π₂
  have hF_cont : ContinuousOn F (Set.Icc 0 1) := fun t ht ↦
    ((hf_diff t ht).continuousAt.comp_of_eq
      ((continuous_policyOccupancyFlow_mixPolicyExt P ρ hγ₀ hγ₁ π₁ π₂).const_smul
        c).continuousAt rfl).continuousWithinAt
  have hsgn : ∀ σ : ℝ, |σ| ≤ 1 →
      σ * (F 1 - F 0 - ∑ sa : S × A, g 0 sa * dπ sa) ≤ (L / 2) * Δ ^ 2 := fun σ hσ ↦ by
    let φ : ℝ → ℝ := fun t ↦
      σ * (F t - F 0 - t * ∑ sa : S × A, g 0 sa * dπ sa) - (L / 2) * t ^ 2 * Δ ^ 2
    let φ' : ℝ → ℝ := fun t ↦ σ * (∑ sa : S × A, (g t sa - g 0 sa) * dπ sa) - L * t * Δ ^ 2
    have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := ContinuousOn.sub (ContinuousOn.mul
      continuousOn_const ((hF_cont.sub continuousOn_const).sub
        (ContinuousOn.mul continuousOn_id continuousOn_const))) (by fun_prop)
    have hφ_deriv : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), HasDerivAt φ (φ' t) t := fun t ht ↦ by
      rw [interior_Icc] at ht
      have hquad : HasDerivAt (fun s : ℝ ↦ (L / 2) * s ^ 2 * Δ ^ 2)
          ((L / 2) * (2 * t) * Δ ^ 2) t :=
        ((by simpa using hasDerivAt_pow 2 t :
          HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t).const_mul (L / 2)).mul_const _
      refine ((((hasDerivAt_comp_scaledFlow P ρ hγ₀ hγ₁ f π₁ π₂ ht
        (hf_diff t (Set.Ioo_subset_Icc_self ht)) |>.sub_const (F 0)).sub
        ((hasDerivAt_id t).mul_const (∑ sa : S × A, g 0 sa * dπ sa))).const_mul σ).sub
        hquad).congr_deriv ?_
      simp only [φ', g, dπ, one_mul, ← Finset.sum_sub_distrib, ← sub_mul]; ring
    have hφ_nonpos : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), φ' t ≤ 0 := fun t ht ↦ by
      rw [interior_Icc] at ht
      have hmix : policyVecL2Norm (mixPolicyExt π₁ π₂ t) π₁ = t * Δ := by
        dsimp only [Δ]; rw [policyVecL2Norm_comm π₁ π₂, policyVecL2Norm_def, policyVecL2Norm_def,
          show (fun sa : S × A ↦ (mixPolicyExt π₁ π₂ t sa.1 sa.2).toReal -
              (π₁ sa.1 sa.2).toReal) = t • dπ by
            ext sa; rw [Pi.smul_apply, smul_eq_mul, mixPolicyExt_toReal, min_eq_right ht.2.le,
              max_eq_right ht.1.le]; dsimp only [dπ]; ring,
          localOccL2Norm_smul, abs_of_nonneg ht.1.le]
      have hglip : localOccL2Norm (g t - g 0) ≤ L * (t * Δ) := by
        simpa only [g, mixPolicyExt_zero, hmix] using hlip t (Set.Ioo_subset_Icc_self ht)
      have hcs : |∑ sa : S × A, (g t sa - g 0 sa) * dπ sa| ≤ L * t * Δ ^ 2 :=
        (abs_sum_mul_le_localOccL2Norm _ _).trans ((mul_le_mul hglip
          (show localOccL2Norm dπ ≤ Δ from (policyVecL2Norm_comm π₂ π₁).le)
          (localOccL2Norm_nonneg _)
          (mul_nonneg hL (mul_nonneg ht.1.le (policyVecL2Norm_nonneg _ _)))).trans_eq (by ring))
      have hbd := mul_le_mul hσ hcs (abs_nonneg _) zero_le_one
      rw [← abs_mul] at hbd; dsimp only [φ']
      linarith [le_abs_self (σ * ∑ sa : S × A, (g t sa - g 0 sa) * dπ sa)]
    have h10 := (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hφ_cont
      (fun t ht ↦ (hφ_deriv t ht).hasDerivWithinAt) hφ_nonpos)
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
    simp only [φ, sub_self, zero_mul, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, one_mul, one_pow] at h10; linarith
  have heq : f (c • flow π₂) - f (c • flow π₁) -
        ∑ sa : S × A, scaledDirectGrad P ρ hγ₀ hγ₁ c f π₁ sa * dπ sa =
      F 1 - F 0 - ∑ sa : S × A, g 0 sa * dπ sa := by
    simp only [F, g, dπ, mixPolicyExt_zero, mixPolicyExt_one]
  rw [heq, abs_le]
  exact ⟨by linarith [hsgn (-1) (by norm_num)], by linarith [hsgn 1 (by norm_num)]⟩

end DirectHelpers

section ErratumAndPropC1

private def ceTrans (s a : Fin 2) : PMF (Fin 2) :=
  if s = 0 ∧ a = 0 then PMF.pure 0 else PMF.pure 1

private def cePolicy (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (s : Fin 2) : PMF (Fin 2) :=
  PMF.ofFintype (fun a : Fin 2 ↦
    if s = 0 then (if a = 0 then ENNReal.ofReal t else ENNReal.ofReal (1 - t))
    else ENNReal.ofReal (1 / 2)) (by
    rw [Fin.sum_univ_two]; by_cases hs : s = 0
    · simp only [hs, ↓reduceIte, Fin.isValue, one_ne_zero]
      rw [← ENNReal.ofReal_add ht₀ (sub_nonneg.mpr ht₁), add_sub_cancel, ENNReal.ofReal_one]
    · simp only [hs, ↓reduceIte]; rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)

private theorem cePolicy_toReal (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (s a : Fin 2) :
    (cePolicy t ht₀ ht₁ s a).toReal =
      if s = 0 then (if a = 0 then t else 1 - t) else 1 / 2 := by
  change (if s = 0 then (if a = 0 then ENNReal.ofReal t else ENNReal.ofReal (1 - t))
    else ENNReal.ofReal (1 / 2)).toReal = _
  split_ifs <;> simp [ht₀, sub_nonneg.mpr ht₁]

private theorem ceStateOccupancy (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ProbabilityTheory.stateOccupancy ceTrans (by norm_num : (0 : ℝ) ≤ 19 / 20)
      (by norm_num : (19 / 20 : ℝ) < 1) (fun s : Fin 2 ↦ ((PMF.pure 0) s).toReal)
      (cePolicy t ht₀ ht₁) =
      fun s : Fin 2 ↦ if s = 0 then (1 - (19 / 20 : ℝ) * t)⁻¹
        else (1 - (19 / 20 : ℝ))⁻¹ - (1 - (19 / 20 : ℝ) * t)⁻¹ := by
  symm; apply ProbabilityTheory.stateOccupancy_unique; ext s'
  have hinv : (1 - (19 / 20 : ℝ) * t)⁻¹ * (1 - (19 / 20 : ℝ) * t) = 1 :=
    inv_mul_cancel₀ (by nlinarith)
  rw [ProbabilityTheory.occupancyAdjointOp_apply]
  fin_cases s' <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, PMF.pure_apply, ↓reduceIte,
      ENNReal.toReal_one, cePolicy_toReal, one_div, mul_ite, ite_mul, ceTrans,
      Finset.sum_ite_irrel, Fin.sum_univ_two, and_true, one_ne_zero, and_false, zero_ne_one,
      ENNReal.toReal_zero, mul_zero, ite_self, add_zero, zero_add, mul_one]
  · rw [show 1 + 19 / 20 * ((1 - 19 / 20 * t)⁻¹ * t) = (1 - 19 / 20 * t)⁻¹ *
      (1 - 19 / 20 * t) + 19 / 20 * ((1 - 19 / 20 * t)⁻¹ * t) by rw [hinv]]; ring
  · rw [show 19 / 20 * ((1 - 19 / 20 * t)⁻¹ * (1 - t) +
        (((1 - 19 / 20)⁻¹ - (1 - 19 / 20 * t)⁻¹) * 2⁻¹ +
         ((1 - 19 / 20)⁻¹ - (1 - 19 / 20 * t)⁻¹) * 2⁻¹)) =
      19 / 20 * (1 - 19 / 20)⁻¹ + ((1 - 19 / 20 * t)⁻¹ * (1 - 19 / 20 * t)) -
        (1 - 19 / 20 * t)⁻¹ by ring, hinv]; norm_num

private theorem ceRandPolicyValue (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ProbabilityTheory.randPolicyValue ceTrans
      (Function.curry (fun sa : Fin 2 × Fin 2 ↦ if sa.1 = 1 then (1 : ℝ) else 0))
      (by norm_num : (0 : ℝ) ≤ 19 / 20) (by norm_num : (19 / 20 : ℝ) < 1)
      (cePolicy t ht₀ ht₁) =
      fun s : Fin 2 ↦ if s = 0 then (1 - (19 / 20 : ℝ))⁻¹ - (1 - (19 / 20 : ℝ) * t)⁻¹
        else (1 - (19 / 20 : ℝ))⁻¹ := by
  symm; apply ProbabilityTheory.randPolicyValue_unique; ext s
  have hne : 1 - (19 / 20 : ℝ) * t ≠ 0 := by nlinarith
  have hne2 : (20 : ℝ) - t * 19 ≠ 0 := by linarith
  rw [ProbabilityTheory.randPolicyBellmanOp_apply]
  fin_cases s <;>
    simp [ProbabilityTheory.bellmanActionVal_def, Fin.sum_univ_two, ceTrans, cePolicy_toReal]
  · field_simp [hne, hne2]; ring
  · norm_num

/-- **Erratum counterexample for Proposition F.1** (`app/appendix3.tex:33`): for the
unnormalized occupancy measure $\lambda^\pi$ of total
mass $(1 - \gamma)^{-1}$, there exist a 2-state, 2-action MDP with $\gamma = 19 / 20$, a linear
utility $f$ with $\ell_{f,1} = 1$ and $\ell_{f,2} = 1 / 100$, and strictly positive policies
$\pi_1, \pi_2$ violating both the quadratic smoothness inequality and the gradient Lipschitz
inequality with the paper's constant
$\ell_F = (4 \ell_{f,1} \gamma |\mathcal{A}| + \ell_{f,2} |\mathcal{A}|^{3/2}) / (1 - \gamma)^2$.
-/
theorem prop_smoothness_of_F_erratum_counterexample :
    ∃ (P : Fin 2 → Fin 2 → PMF (Fin 2)) (ρ : PMF (Fin 2)) (γ : ℝ)
      (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (f : (Fin 2 × Fin 2 → ℝ) → ℝ)
      (ℓf₁ ℓf₂ : ℝ) (π₁ π₂ : Fin 2 → PMF (Fin 2)),
      γ = 19 / 20 ∧ ℓf₁ = 1 ∧ ℓf₂ = 1 / 100 ∧
      (∀ lam, DifferentiableAt ℝ f lam ∧ ‖eucGrad f lam‖ ≤ ℓf₁) ∧
      (∀ lam₁ lam₂, ‖eucGrad f lam₁ - eucGrad f lam₂‖ ≤ ℓf₂ * localOccL2Norm (lam₁ - lam₂)) ∧
      (∀ s a, 0 < (π₁ s a).toReal ∧ 0 < (π₂ s a).toReal) ∧
      let ℓ_F_paper := (4 * ℓf₁ * γ * (Fintype.card (Fin 2) : ℝ) +
          ℓf₂ * (Fintype.card (Fin 2) : ℝ) ^ ((3 : ℝ) / 2)) / (1 - γ) ^ 2
      (ℓ_F_paper / 2) * (policyVecL2Norm π₁ π₂) ^ 2 <
        |f (ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π₂) -
            f (ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π₁) -
            ∑ sa : Fin 2 × Fin 2,
              directPolicyGrad P ρ hγ₀ hγ₁ f π₁ sa *
                ((π₂ sa.1 sa.2).toReal - (π₁ sa.1 sa.2).toReal)| ∧
      ℓ_F_paper * policyVecL2Norm π₁ π₂ <
        localOccL2Norm
          (directPolicyGrad P ρ hγ₀ hγ₁ f π₂ - directPolicyGrad P ρ hγ₀ hγ₁ f π₁) := by
  let ρ : PMF (Fin 2) := PMF.pure 0
  let γ : ℝ := 19 / 20
  let r : Fin 2 × Fin 2 → ℝ := fun sa ↦ if sa.1 = 1 then 1 else 0
  let f : (Fin 2 × Fin 2 → ℝ) → ℝ := linearUtility r
  let π₁ := cePolicy (99 / 100) (by norm_num) (by norm_num)
  let π₂ := cePolicy (999 / 1000) (by norm_num) (by norm_num)
  refine ⟨ceTrans, ρ, γ, by norm_num, by norm_num, f, 1, 1 / 100, π₁, π₂, rfl, rfl, rfl,
    fun lam ↦ ⟨differentiable_linearUtility r lam, by
      rw [eucGrad_linearUtility, pi_norm_le_iff_of_nonneg zero_le_one]
      intro p; dsimp only [r]; split_ifs <;> norm_num⟩,
    fun _ _ ↦ by
      simp only [f, eucGrad_linearUtility, sub_self, norm_zero]
      exact mul_nonneg (by norm_num) (localOccL2Norm_nonneg _),
    fun s a ↦ by simp only [π₁, π₂, cePolicy_toReal]; split_ifs <;> norm_num, ?_⟩
  dsimp only
  have hrpow : (2 : ℝ) ^ ((3 : ℝ) / 2) < 3 := by
    have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 8 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((3 : ℝ) / 2)]
  have hℓ_lt : (4 * 1 * γ * (Fintype.card (Fin 2) : ℝ) +
      (1 / 100) * (Fintype.card (Fin 2) : ℝ) ^ ((3 : ℝ) / 2)) / (1 - γ) ^ 2 < 3052 := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    rw [show (1 - γ) ^ 2 = (1 / 400 : ℝ) by dsimp only [γ]; norm_num]; dsimp only [γ]; linarith
  have hΔsq : (policyVecL2Norm π₁ π₂) ^ 2 = 2 * ((999 / 1000 : ℝ) - 99 / 100) ^ 2 := by
    rw [policyVecL2Norm_def, localOccL2Norm_sq, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two]; simp only [π₁, π₂, cePolicy_toReal]; norm_num
  have hΔpos : 0 < policyVecL2Norm π₁ π₂ := by
    nlinarith [show 0 < (policyVecL2Norm π₁ π₂) ^ 2 by rw [hΔsq]; norm_num,
      policyVecL2Norm_nonneg π₁ π₂]
  have hval : ∀ (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1),
      f (ProbabilityTheory.policyOccupancyFlow ceTrans (by norm_num : (0 : ℝ) ≤ 19 / 20)
        (by norm_num : (19 / 20 : ℝ) < 1) (fun s ↦ (ρ s).toReal) (cePolicy t ht₀ ht₁)) =
        (1 - γ)⁻¹ - (1 - γ * t)⁻¹ :=
    fun t ht₀ ht₁ ↦ by
      dsimp only [f, ρ, γ]; rw [linearUtility_apply, Fintype.sum_prod_type]
      simp only [ProbabilityTheory.policyOccupancyFlow_apply, ceStateOccupancy t ht₀ ht₁,
        cePolicy_toReal, r, Fin.sum_univ_two]; norm_num; ring
  have hpair : ∀ (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1),
      ∑ sa : Fin 2 × Fin 2, directPolicyGrad ceTrans ρ (by norm_num : (0 : ℝ) ≤ 19 / 20)
          (by norm_num : (19 / 20 : ℝ) < 1) f (cePolicy t ht₀ ht₁) sa *
          ((π₂ sa.1 sa.2).toReal - (π₁ sa.1 sa.2).toReal) =
      -(γ / (1 - γ * t) ^ 2) * (999 / 1000 - 99 / 100) := fun t ht₀ ht₁ ↦ by
    dsimp only [f, ρ, γ, π₁, π₂]
    have hne : 1 - (19 / 20 : ℝ) * t ≠ 0 := by nlinarith
    have hne2 : (20 : ℝ) - t * 19 ≠ 0 := by linarith
    have hne3 : (400 : ℝ) - t * 760 + t ^ 2 * 361 ≠ 0 := by
      nlinarith [show (400 : ℝ) - t * 760 + t ^ 2 * 361 = (20 - t * 19) ^ 2 by ring]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [directPolicyGrad_apply, eucGrad_linearUtility, ceStateOccupancy t ht₀ ht₁,
      ProbabilityTheory.randPolicyQValue_eq_bellmanActionVal,
      ProbabilityTheory.bellmanActionVal_def, ceRandPolicyValue t ht₀ ht₁, cePolicy_toReal,
      ceTrans, r]
    norm_num; field_simp [hne, hne2, hne3]; ring_nf
    rw [show (400 : ℝ) - t * 760 + t ^ 2 * 361 = (20 - t * 19) ^ 2 by ring, ← inv_pow]
  refine ⟨?_, ?_⟩
  · have hv2 := hval (999 / 1000) (by norm_num) (by norm_num)
    have hv1 := hval (99 / 100) (by norm_num) (by norm_num)
    have hp1 := hpair (99 / 100) (by norm_num) (by norm_num)
    dsimp only [π₁, π₂]
    rw [hv2, hv1, hp1]
    calc _ ≤ (3052 / 2) * (policyVecL2Norm π₁ π₂) ^ 2 := by gcongr
      _ < 1 / 4 := by rw [hΔsq]; norm_num
      _ < _ := by dsimp only [γ]; norm_num
  · have hγ₀' : (0 : ℝ) ≤ 19 / 20 := by norm_num
    have hγ₁' : (19 / 20 : ℝ) < 1 := by norm_num
    have hcs := abs_sum_mul_le_localOccL2Norm
      (directPolicyGrad ceTrans ρ hγ₀' hγ₁' f π₂ -
        directPolicyGrad ceTrans ρ hγ₀' hγ₁' f π₁)
      (fun sa ↦ (π₂ sa.1 sa.2).toReal - (π₁ sa.1 sa.2).toReal)
    have hinner : ∑ sa : Fin 2 × Fin 2, (directPolicyGrad ceTrans ρ hγ₀' hγ₁' f
          π₂ sa - directPolicyGrad ceTrans ρ hγ₀' hγ₁' f π₁ sa) *
          ((π₂ sa.1 sa.2).toReal - (π₁ sa.1 sa.2).toReal) =
        (-(γ / (1 - γ * (999 / 1000)) ^ 2) - -(γ / (1 - γ * (99 / 100)) ^ 2)) *
          (999 / 1000 - 99 / 100) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]; dsimp only [π₁, π₂]
      rw [hpair (999 / 1000) (by norm_num) (by norm_num),
        hpair (99 / 100) (by norm_num) (by norm_num)]
    simp_rw [Pi.sub_apply] at hcs
    rw [← policyVecL2Norm_def, policyVecL2Norm_comm π₂ π₁, hinner] at hcs
    have hlt_mul := (mul_lt_mul_of_pos_right hℓ_lt (sq_pos_of_pos hΔpos)).trans
      (by rw [hΔsq]; dsimp only [γ]; norm_num : 3052 * (policyVecL2Norm π₁ π₂) ^ 2 <
        |(-(γ / (1 - γ * (999 / 1000)) ^ 2) - -(γ / (1 - γ * (99 / 100)) ^ 2)) *
          (999 / 1000 - 99 / 100)|)
    by_contra hbad; push Not at hbad
    have hbad2 := mul_le_mul_of_nonneg_right hbad hΔpos.le
    rw [mul_assoc, ← sq] at hbad2; exact absurd hlt_mul (not_lt.mpr (hcs.trans hbad2))

private theorem prop_smoothness_of_F_scaled {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (ρ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (f : (S × A → ℝ) → ℝ) (Sset : Set (S × A → ℝ)) {c ℓf₁ ℓf₂ L : ℝ}
    (hc : 0 ≤ c) (hℓ₁ : 0 ≤ ℓf₁) (hℓ₂ : 0 ≤ ℓf₂)
    (hL_eq : 4 * c * ℓf₁ * γ * (Fintype.card A : ℝ) / (1 - γ) ^ 3 +
      c ^ 2 * ℓf₂ * (Fintype.card A : ℝ) ^ ((3 : ℝ) / 2) / (1 - γ) ^ 4 = L)
    (hmem : ∀ π : S → PMF A,
      c • ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π ∈ Sset)
    (hf_diff : ∀ lam ∈ Sset, DifferentiableAt ℝ f lam)
    (hf_bd : ∀ lam ∈ Sset, ‖eucGrad f lam‖ ≤ ℓf₁)
    (hf_lip : ∀ lam₁ ∈ Sset, ∀ lam₂ ∈ Sset,
      ‖eucGrad f lam₁ - eucGrad f lam₂‖ ≤ ℓf₂ * localOccL2Norm (lam₁ - lam₂))
    (π₁ π₂ : S → PMF A) :
    localOccL2Norm
        (scaledDirectGrad P ρ hγ₀ hγ₁ c f π₁ - scaledDirectGrad P ρ hγ₀ hγ₁ c f π₂) ≤
        L * policyVecL2Norm π₁ π₂ ∧
      |f (c • ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π₂) -
          f (c • ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π₁) -
          ∑ sa : S × A, scaledDirectGrad P ρ hγ₀ hγ₁ c f π₁ sa *
            ((π₂ sa.1 sa.2).toReal - (π₁ sa.1 sa.2).toReal)| ≤
        (L / 2) * (policyVecL2Norm π₁ π₂) ^ 2 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hL : 0 ≤ L := hL_eq ▸ by positivity
  have hglip : ∀ πa πb : S → PMF A, localOccL2Norm
      (scaledDirectGrad P ρ hγ₀ hγ₁ c f πa - scaledDirectGrad P ρ hγ₀ hγ₁ c f πb) ≤
      L * policyVecL2Norm πa πb := fun πa πb ↦ by
    simpa only [hL_eq] using localOccL2Norm_scaledDirectGrad_sub_le P ρ hγ₀ hγ₁ hc hℓ₁ hℓ₂ f
      πa πb (fun π hπ ↦ by rcases hπ with h | h <;> rw [h] <;> exact hf_bd _ (hmem _))
      (hf_lip _ (hmem πa) _ (hmem πb))
  exact ⟨hglip π₁ π₂, scaledDirectGrad_taylor_bound P ρ hγ₀ hγ₁ hL f π₁ π₂
    (fun t _ ↦ hf_diff _ (hmem _)) (fun t _ ↦ hglip _ _)⟩

/-- **Repaired Proposition F.1 (unnormalized $\lambda^\pi$)**:
under bounded and $\ell_2$-to-$\ell_\infty$ Lipschitz Euclidean gradients of $f$ on the local
occupancy sub-simplex $\{ \lambda \ge 0 \mid \sum \lambda \le (1 - \gamma)^{-1} \}$, the
direct-parameterization value map $\pi \mapsto f(\lambda^\pi)$ satisfies both gradient
Lipschitzness and the quadratic Taylor smoothness inequality with
$\ell_{F,\mathrm{unnorm}} = 4\ell_{f,1}\gamma|\mathcal{A}|/(1-\gamma)^3 +
\ell_{f,2}|\mathcal{A}|^{3/2}/(1-\gamma)^4$. -/
theorem prop_smoothness_of_F_repaired {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (ρ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (f : (S × A → ℝ) → ℝ) {ℓf₁ ℓf₂ : ℝ} (hℓ₁ : 0 ≤ ℓf₁) (hℓ₂ : 0 ≤ ℓf₂)
    (hf_diff : ∀ lam ∈ localOccupancySubsimplex S A γ, DifferentiableAt ℝ f lam)
    (hf_bd : ∀ lam ∈ localOccupancySubsimplex S A γ, ‖eucGrad f lam‖ ≤ ℓf₁)
    (hf_lip : ∀ lam₁ ∈ localOccupancySubsimplex S A γ, ∀ lam₂ ∈ localOccupancySubsimplex S A γ,
      ‖eucGrad f lam₁ - eucGrad f lam₂‖ ≤ ℓf₂ * localOccL2Norm (lam₁ - lam₂))
    (π₁ π₂ : S → PMF A) :
    let ℓ_F_unnorm := 4 * ℓf₁ * γ * (Fintype.card A : ℝ) / (1 - γ) ^ 3 +
      ℓf₂ * (Fintype.card A : ℝ) ^ ((3 : ℝ) / 2) / (1 - γ) ^ 4
    localOccL2Norm (directPolicyGrad P ρ hγ₀ hγ₁ f π₁ - directPolicyGrad P ρ hγ₀ hγ₁ f π₂) ≤
        ℓ_F_unnorm * policyVecL2Norm π₁ π₂ ∧
      |f (ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π₂) -
          f (ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π₁) -
          ∑ sa : S × A, directPolicyGrad P ρ hγ₀ hγ₁ f π₁ sa *
            ((π₂ sa.1 sa.2).toReal - (π₁ sa.1 sa.2).toReal)| ≤
        (ℓ_F_unnorm / 2) * (policyVecL2Norm π₁ π₂) ^ 2 := by
  simpa only [one_smul, scaledDirectGrad_one] using prop_smoothness_of_F_scaled P ρ hγ₀ hγ₁ f
    (localOccupancySubsimplex S A γ) zero_le_one hℓ₁ hℓ₂ (by ring) (fun π ↦ by
      rw [one_smul, mem_localOccupancySubsimplex_iff,
        ProbabilityTheory.sum_policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π,
        PMF.sum_toReal_eq_one, one_div]
      exact ⟨(ProbabilityTheory.isBellmanOccupancyFlow_policyOccupancyFlow P hγ₀ hγ₁
        (fun _ ↦ ENNReal.toReal_nonneg) π).nonneg, le_rfl⟩)
    hf_diff hf_bd hf_lip π₁ π₂

/-- **Exact normalized Proposition F.1**: for the normalized
occupancy measure $(1 - \gamma)\lambda^\pi$ of total mass $1$, assuming bounded and
$\ell_2$-to-$\ell_\infty$ Lipschitz gradients on the normalized simplex
$\{\lambda \ge 0 \mid \sum \lambda \le 1\}$, both gradient Lipschitzness and the quadratic
Taylor bound hold with the paper's exact constant
$\ell_F = (4\ell_{f,1}\gamma|\mathcal{A}| + \ell_{f,2}|\mathcal{A}|^{3/2}) / (1 - \gamma)^2$. -/
theorem prop_smoothness_of_F_normalized {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (ρ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (f : (S × A → ℝ) → ℝ) {ℓf₁ ℓf₂ : ℝ} (hℓ₁ : 0 ≤ ℓf₁) (hℓ₂ : 0 ≤ ℓf₂)
    (hf_diff : ∀ lam : S × A → ℝ, (∀ p, 0 ≤ lam p) → ∑ p, lam p ≤ 1 → DifferentiableAt ℝ f lam)
    (hf_bd : ∀ lam : S × A → ℝ, (∀ p, 0 ≤ lam p) → ∑ p, lam p ≤ 1 → ‖eucGrad f lam‖ ≤ ℓf₁)
    (hf_lip : ∀ lam₁ lam₂ : S × A → ℝ,
      (∀ p, 0 ≤ lam₁ p) → ∑ p, lam₁ p ≤ 1 →
      (∀ p, 0 ≤ lam₂ p) → ∑ p, lam₂ p ≤ 1 →
      ‖eucGrad f lam₁ - eucGrad f lam₂‖ ≤ ℓf₂ * localOccL2Norm (lam₁ - lam₂))
    (π₁ π₂ : S → PMF A) :
    let ℓ_F_paper := (4 * ℓf₁ * γ * (Fintype.card A : ℝ) +
      ℓf₂ * (Fintype.card A : ℝ) ^ ((3 : ℝ) / 2)) / (1 - γ) ^ 2
    let gradNorm : (S → PMF A) → S × A → ℝ := fun π sa ↦
      (1 - γ) * ProbabilityTheory.stateOccupancy P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π sa.1 *
        ProbabilityTheory.randPolicyQValue P
          (Function.curry (eucGrad f
            ((1 - γ) • ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁
              (fun s ↦ (ρ s).toReal) π))) hγ₀ hγ₁ π sa
    localOccL2Norm (gradNorm π₁ - gradNorm π₂) ≤ ℓ_F_paper * policyVecL2Norm π₁ π₂ ∧
      |f ((1 - γ) • ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π₂) -
          f ((1 - γ) • ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁
            (fun s ↦ (ρ s).toReal) π₁) -
          ∑ sa : S × A, gradNorm π₁ sa * ((π₂ sa.1 sa.2).toReal - (π₁ sa.1 sa.2).toReal)| ≤
        (ℓ_F_paper / 2) * (policyVecL2Norm π₁ π₂) ^ 2 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  let Snorm : Set (S × A → ℝ) := {lam | (∀ p, 0 ≤ lam p) ∧ ∑ p, lam p ≤ 1}
  exact prop_smoothness_of_F_scaled P ρ hγ₀ hγ₁ f Snorm h1γ.le hℓ₁ hℓ₂ (by field_simp [h1γ.ne'])
    (fun π ↦ ⟨fun p ↦ mul_nonneg h1γ.le
        ((ProbabilityTheory.isBellmanOccupancyFlow_policyOccupancyFlow P hγ₀ hγ₁
          (fun _ ↦ ENNReal.toReal_nonneg) π).nonneg p), by
      simp_rw [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
        ProbabilityTheory.sum_policyOccupancyFlow P hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π,
        PMF.sum_toReal_eq_one, one_div, mul_inv_cancel₀ h1γ.ne', le_rfl]⟩)
    (fun _ h ↦ hf_diff _ h.1 h.2) (fun _ h ↦ hf_bd _ h.1 h.2)
    (fun _ h₁ _ h₂ ↦ hf_lip _ _ h₁.1 h₁.2 h₂.1 h₂.2) π₁ π₂

end ErratumAndPropC1

end DirectParameterization

attribute [nolint defsWithUnderscore] directPolicyGrad policyVecL2Norm

end Papers.arxiv_2305_17568
