module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuchen Li, Jiaxi Zhao, "Scaling Limits of
   the Wasserstein information matrix on Gaussian Mixture Models", arXiv:2309.12997 (v1),
   https://arxiv.org/abs/2309.12997. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2309_12997.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Scaling Wasserstein Gradient Flows and PDE Discretization Schemes

Formalizes Section 4 (`\label{gradient-flow}`, L844–1325, skipping commented sections) and
Section 5 (`\label{experiment}`, L1389–1438) of `arXiv:2309.12997v1`: Proposition 3
(`equ:gradient-flow-eq`), simplex energies (`equ:all-func`), 1D entropy flow (`equ:1Dheat-gf`),
Example 4 (`ȧ, ḃ`), 2D/periodic heat schemes (`equ:2Dheat-gf`, `equ:heat-1Dscheme`,
`heat-2Dscheme`), and extended GMM potential flow (`equ:ext-potential`: Neumann truncation vs.
`O(1 / K²)` Schur-repaired flow).

## Formalization notes
- Example 4 (L1058–1059): `(ȧ, ḃ)` coupling signs are `+ b exp(-b / 2)` and `+ a exp(a / 2)`.
- `\label{equ:ext-potential}` (L1320–1321): the displayed `μ` equation is `extPotentialNeumannFlow`;
  adding the `O(1 / K)` `(μ, μ)` Schur-complement correction replaces `V(μ_{k+1}) - V(μ_k)` by
  `extTrapezoidResidual` (`extPotentialRepairedFlow`).
-/

public section
noncomputable section
namespace Papers.arxiv_2309_12997
open Filter Set
open scoped Matrix Topology

/-! ### 1. Proposition 3: Scaling Wasserstein Gradient Flow and Time Reparameterization -/

/-- Inverse of `wassersteinLimitMatrix p`, given by `diag(√(p_i p_{i+1}))`. -/
def wassersteinLimitInvMatrix {n : ℕ} (p : Fin (n + 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ Real.sqrt (p i.castSucc * p i.succ)
lemma wassersteinLimitInvMatrix_def {n : ℕ} (p : Fin (n + 1) → ℝ) : wassersteinLimitInvMatrix p =
    Matrix.diagonal fun i ↦ Real.sqrt (p i.castSucc * p i.succ) := by rfl
@[simp, grind =] theorem wassersteinLimitInvMatrix_apply_self {n : ℕ} (p : Fin (n + 1) → ℝ)
    (i : Fin n) : wassersteinLimitInvMatrix p i i = Real.sqrt (p i.castSucc * p i.succ) := by
  simp [wassersteinLimitInvMatrix]
@[simp, grind =] theorem wassersteinLimitInvMatrix_apply_of_ne {n : ℕ} (p : Fin (n + 1) → ℝ)
    {i j : Fin n} (hij : i ≠ j) : wassersteinLimitInvMatrix p i j = 0 := by
  simp [wassersteinLimitInvMatrix, hij]

/-- Right-inverse identity `G_{W̃}(θ) G_{W̃}(θ)⁻¹ = I` for strictly positive weights. -/
theorem wassersteinLimitMatrix_mul_inv {n : ℕ} {p : Fin (n + 1) → ℝ} (hp : ∀ k, 0 < p k) :
    wassersteinLimitMatrix p * wassersteinLimitInvMatrix p = 1 := by
  rw [wassersteinLimitMatrix_def, wassersteinLimitInvMatrix_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i
  exact one_div_mul_cancel (Real.sqrt_pos.mpr (mul_pos (hp _) (hp _))).ne'

/-- Left-inverse identity `G_{W̃}(θ)⁻¹ G_{W̃}(θ) = I` for strictly positive weights. -/
theorem inv_mul_wassersteinLimitMatrix {n : ℕ} {p : Fin (n + 1) → ℝ} (hp : ∀ k, 0 < p k) :
    wassersteinLimitInvMatrix p * wassersteinLimitMatrix p = 1 := by
  rw [wassersteinLimitInvMatrix_def, wassersteinLimitMatrix_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i
  exact mul_one_div_cancel (Real.sqrt_pos.mpr (mul_pos (hp _) (hp _))).ne'

/-- Scaling Wasserstein gradient flow `-G_{W̃}(θ)⁻¹ ∇_θ F` in `θ`-coordinates. -/
def scalingThetaGradFlow {n : ℕ} (p : Fin (n + 1) → ℝ) (gradTheta : Fin n → ℝ) : Fin n → ℝ :=
  -(wassersteinLimitInvMatrix p *ᵥ gradTheta)
lemma scalingThetaGradFlow_def {n : ℕ} (p : Fin (n + 1) → ℝ) (gradTheta : Fin n → ℝ) :
    scalingThetaGradFlow p gradTheta = -(wassersteinLimitInvMatrix p *ᵥ gradTheta) := by rfl
@[simp, grind =] theorem scalingThetaGradFlow_apply {n : ℕ} (p : Fin (n + 1) → ℝ)
    (gradTheta : Fin n → ℝ) (i : Fin n) :
    scalingThetaGradFlow p gradTheta i = -Real.sqrt (p i.castSucc * p i.succ) * gradTheta i := by
  simp [scalingThetaGradFlow, wassersteinLimitInvMatrix_def, Matrix.mulVec_diagonal, neg_mul]

/-- Induced scaling Wasserstein gradient flow velocity on simplex weights (`equ:gradient-flow-eq`).
-/
def scalingWeightGradFlow {n : ℕ} (p : Fin (n + 1) → ℝ) (gradTheta : Fin n → ℝ)
    (k : Fin (n + 1)) : ℝ :=
  (if hk0 : 0 < k.val then
      -Real.sqrt (p k * p ⟨k.val - 1, by omega⟩) * gradTheta ⟨k.val - 1, by omega⟩ else 0) +
    (if hkn : k.val < n then
      Real.sqrt (p k * p ⟨k.val + 1, by omega⟩) * gradTheta ⟨k.val, hkn⟩ else 0)
@[simp, grind =] theorem scalingWeightGradFlow_apply {n : ℕ} (p : Fin (n + 1) → ℝ)
    (gradTheta : Fin n → ℝ) (k : Fin (n + 1)) : scalingWeightGradFlow p gradTheta k =
      (if hk0 : 0 < k.val then -Real.sqrt (p k * p ⟨k.val - 1, by omega⟩) *
          gradTheta ⟨k.val - 1, by omega⟩ else 0) + (if hkn : k.val < n then
          Real.sqrt (p k * p ⟨k.val + 1, by omega⟩) * gradTheta ⟨k.val, hkn⟩ else 0) := by rfl

private lemma scalingWeightGradFlow_eq_sub_thetaFlow {n : ℕ} (p : Fin (n + 1) → ℝ)
    (gradTheta : Fin n → ℝ) (k : Fin (n + 1)) : scalingWeightGradFlow p gradTheta k =
      (if hk0 : 0 < k.val then scalingThetaGradFlow p gradTheta ⟨k.val - 1, by omega⟩ else 0) -
        (if hkn : k.val < n then scalingThetaGradFlow p gradTheta ⟨k.val, hkn⟩ else 0) := by
  rw [scalingWeightGradFlow_apply, sub_eq_add_neg]; congr 1 <;> split_ifs <;> try rfl
  · rw [scalingThetaGradFlow_apply, show (⟨k.val - 1, by omega⟩ : Fin n).castSucc =
      ⟨k.val - 1, by omega⟩ from rfl, show (⟨k.val - 1, by omega⟩ : Fin n).succ = k from
      Fin.ext (by dsimp; omega), mul_comm (p k)]
  · rw [scalingThetaGradFlow_apply, show (⟨k.val, _⟩ : Fin n).castSucc = k from rfl,
      show (⟨k.val, _⟩ : Fin n).succ = ⟨k.val + 1, by omega⟩ from rfl]; ring
  · ring

/-- Proposition 3 (`equ:gradient-flow-eq`): `θ(t)` evolving by `scalingThetaGradFlow` induces
`scalingWeightGradFlow` on `weightsOfTheta (θ t)`. -/
theorem hasDerivAt_weightsOfTheta_scalingGradFlow {n : ℕ} {θ : ℝ → Fin n → ℝ}
    {gradTheta : Fin n → ℝ} {t₀ : ℝ}
    (hθ : ∀ i : Fin n, HasDerivAt (fun t ↦ θ t i)
      (scalingThetaGradFlow (weightsOfTheta (θ t₀)) gradTheta i) t₀) (k : Fin (n + 1)) :
    HasDerivAt (fun t ↦ weightsOfTheta (θ t) k)
      (scalingWeightGradFlow (weightsOfTheta (θ t₀)) gradTheta k) t₀ := by
  simp_rw [weightsOfTheta_apply, scalingWeightGradFlow_eq_sub_thetaFlow]
  refine HasDerivAt.sub ?_ ?_
  · by_cases hk0 : 0 < k.val <;> simp only [hk0, ↓reduceDIte]
    · simp_rw [show k.castSucc = (⟨k.val - 1, by omega⟩ : Fin n).castSucc.succ from
        Fin.ext (by dsimp; omega), thetaExt_succ_castSucc]; exact hθ _
    · simp_rw [show k.castSucc = 0 from Fin.ext (by dsimp; omega), thetaExt_zero]
      exact hasDerivAt_const t₀ 1
  · by_cases hkn : k.val < n <;> simp only [hkn, ↓reduceDIte]
    · simp_rw [show k.succ = (⟨k.val, hkn⟩ : Fin n).castSucc.succ from rfl, thetaExt_succ_castSucc]
      exact hθ _
    · simp_rw [show k.succ = Fin.last (n + 1) from Fin.ext (by dsimp; omega), thetaExt_last]
      exact hasDerivAt_const t₀ 0

/-- Conservation of total simplex mass: `∑_k scalingWeightGradFlow p gradTheta k = 0`. -/
theorem sum_scalingWeightGradFlow {n : ℕ} (p : Fin (n + 1) → ℝ) (gradTheta : Fin n → ℝ) :
    (∑ k : Fin (n + 1), scalingWeightGradFlow p gradTheta k) = 0 := by
  simp_rw [scalingWeightGradFlow_eq_sub_thetaFlow, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (n := n)]; simp

/-- Time reparameterization: `s ↦ θ (K * s)` solves the `K`-rescaled `θ`-gradient flow. -/
theorem hasDerivAt_timeRescaled_thetaGradFlow {n : ℕ} {θ : ℝ → Fin n → ℝ}
    {gradH : (Fin n → ℝ) → Fin n → ℝ} {K t : ℝ} (hθ : ∀ i : Fin n, HasDerivAt (fun s ↦ θ s i)
      (scalingThetaGradFlow (weightsOfTheta (θ (K * t))) (gradH (θ (K * t))) i) (K * t))
    (i : Fin n) : HasDerivAt (fun s ↦ θ (K * s) i)
      (K * scalingThetaGradFlow (weightsOfTheta (θ (K * t))) (gradH (θ (K * t))) i) t := by
  simpa only [Function.comp_def, mul_comm] using
    (hθ i).comp t (by simpa [mul_one] using (hasDerivAt_id t).const_mul K)

/-! ### 2. Simplex Internal, Potential, and Interaction Energies and Gradient Flows -/

/-- Discrete internal energy `𝒰(p) = ∑_k U(p_k)` (`equ:all-func`). -/
def simplexInternalEnergy {n : ℕ} (U : ℝ → ℝ) (p : Fin (n + 1) → ℝ) : ℝ := ∑ k, U (p k)
@[simp, grind =] theorem simplexInternalEnergy_apply {n : ℕ} (U : ℝ → ℝ) (p : Fin (n + 1) → ℝ) :
    simplexInternalEnergy U p = ∑ k : Fin (n + 1), U (p k) := by rfl

/-- Discrete potential energy `𝒱(p) = ∑_k V(μ_k) p_k` (`equ:all-func`). -/
def simplexPotentialEnergy {n : ℕ} (V : ℝ → ℝ) (μ p : Fin (n + 1) → ℝ) : ℝ := ∑ k, V (μ k) * p k
@[simp, grind =] theorem simplexPotentialEnergy_apply {n : ℕ} (V : ℝ → ℝ) (μ p : Fin (n + 1) → ℝ) :
    simplexPotentialEnergy V μ p = ∑ k : Fin (n + 1), V (μ k) * p k := by rfl

/-- Discrete interaction energy `𝒲(p) = (1 / 2) ∑_{k, j} W(μ_k - μ_j) p_k p_j` (`equ:all-func`). -/
def simplexInteractionEnergy {n : ℕ} (W : ℝ → ℝ) (μ p : Fin (n + 1) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k, ∑ j, W (μ k - μ j) * p k * p j
@[simp, grind =] theorem simplexInteractionEnergy_apply {n : ℕ} (W : ℝ → ℝ)
    (μ p : Fin (n + 1) → ℝ) : simplexInteractionEnergy W μ p =
      (1 / 2 : ℝ) * ∑ k : Fin (n + 1), ∑ j : Fin (n + 1), W (μ k - μ j) * p k * p j := by rfl

private lemma hasDerivAt_weightsOfTheta_update {n : ℕ} (θ : Fin n → ℝ) (i : Fin n)
    (k : Fin (n + 1)) : HasDerivAt (fun t ↦ weightsOfTheta (Function.update θ i t) k)
      ((if i.succ = k then 1 else 0) - (if i.castSucc = k then 1 else 0)) (θ i) := by
  simpa using hasDerivAt_sum_weightsOfTheta_mul θ (fun j : Fin (n + 1) ↦ if j = k then 1 else 0) i

/-- Coordinate `θ_i`-derivative of `simplexInternalEnergy`: `∂_{θ_i} 𝒰 = U'(p_{i+1}) - U'(p_i)`. -/
theorem hasDerivAt_simplexInternalEnergy_theta {n : ℕ} {U U' : ℝ → ℝ} (θ : Fin n → ℝ) (i : Fin n)
    (hU : ∀ k : Fin (n + 1), HasDerivAt U (U' (weightsOfTheta θ k)) (weightsOfTheta θ k)) :
    HasDerivAt (fun t ↦ simplexInternalEnergy U (weightsOfTheta (Function.update θ i t)))
      (U' (weightsOfTheta θ i.succ) - U' (weightsOfTheta θ i.castSucc)) (θ i) := by
  simp_rw [simplexInternalEnergy_apply]
  have hsum : HasDerivAt (fun t ↦ ∑ k : Fin (n + 1), U (weightsOfTheta (Function.update θ i t) k))
      (∑ k : Fin (n + 1), U' (weightsOfTheta θ k) *
        ((if i.succ = k then 1 else 0) - (if i.castSucc = k then 1 else 0))) (θ i) :=
    HasDerivAt.fun_sum fun k _ ↦ (show HasDerivAt U (U' (weightsOfTheta θ k))
      (weightsOfTheta (Function.update θ i (θ i)) k) by
        rw [Function.update_eq_self]; exact hU k).comp (θ i)
      (hasDerivAt_weightsOfTheta_update θ i k)
  convert hsum using 1; simp [mul_sub, Finset.sum_sub_distrib]

/-- Coordinate `θ_i`-derivative of `simplexPotentialEnergy`: `∂_{θ_i} 𝒱 = V(μ_{i+1}) - V(μ_i)`. -/
theorem hasDerivAt_simplexPotentialEnergy_theta {n : ℕ} (V : ℝ → ℝ) (μ : Fin (n + 1) → ℝ)
    (θ : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t ↦ simplexPotentialEnergy V μ (weightsOfTheta (Function.update θ i t)))
      (V (μ i.succ) - V (μ i.castSucc)) (θ i) := by
  simp_rw [simplexPotentialEnergy_apply, mul_comm (V _)]
  exact hasDerivAt_sum_weightsOfTheta_mul θ (fun k ↦ V (μ k)) i

/-- Coordinate `θ_i`-derivative of `simplexInteractionEnergy` for an even interaction kernel `W`. -/
theorem hasDerivAt_simplexInteractionEnergy_theta {n : ℕ} {W : ℝ → ℝ} (hW_even : ∀ x, W (-x) = W x)
    (μ : Fin (n + 1) → ℝ) (θ : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t ↦ simplexInteractionEnergy W μ (weightsOfTheta (Function.update θ i t)))
      ((∑ j : Fin (n + 1), W (μ i.succ - μ j) * weightsOfTheta θ j) -
        ∑ j : Fin (n + 1), W (μ i.castSucc - μ j) * weightsOfTheta θ j) (θ i) := by
  simp_rw [simplexInteractionEnergy_apply]
  let δ : Fin (n + 1) → ℝ := fun k ↦ (if i.succ = k then 1 else 0) - if i.castSucc = k then 1 else 0
  let p₀ := weightsOfTheta θ
  convert (HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ show HasDerivAt
      (fun t ↦ W (μ k - μ j) * weightsOfTheta (Function.update θ i t) k *
        weightsOfTheta (Function.update θ i t) j)
      (W (μ k - μ j) * δ k * p₀ j + W (μ k - μ j) * p₀ k * δ j) (θ i) by
        simpa only [Pi.mul_def, Function.update_eq_self, δ, p₀, mul_assoc] using
          ((hasDerivAt_weightsOfTheta_update θ i k).const_mul (W (μ k - μ j))).mul
            (hasDerivAt_weightsOfTheta_update θ i j)).const_mul (1 / 2 : ℝ) using 1
  have hswap : (∑ k, ∑ j, W (μ k - μ j) * p₀ k * δ j) = ∑ k, ∑ j, W (μ k - μ j) * δ k * p₀ j := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [← hW_even (μ k - μ j), neg_sub]; ring
  have hfac : (∑ k, ∑ j, W (μ k - μ j) * δ k * p₀ j) = ∑ k, δ k * ∑ j, W (μ k - μ j) * p₀ j :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [Finset.sum_add_distrib, hswap, hfac, ← two_mul]
  simp only [δ, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, p₀]; ring

private lemma scalingWeightGradFlow_diff {n : ℕ} (p f : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    scalingWeightGradFlow p (fun i ↦ f i.succ - f i.castSucc) k =
      (if hk0 : 0 < k.val then
          -Real.sqrt (p k * p ⟨k.val - 1, by omega⟩) * (f k - f ⟨k.val - 1, by omega⟩) else 0) +
        (if hkn : k.val < n then
          Real.sqrt (p k * p ⟨k.val + 1, by omega⟩) * (f ⟨k.val + 1, by omega⟩ - f k) else 0) := by
  rw [scalingWeightGradFlow_apply]; congr 1; split_ifs with hk0
  · rw [show (⟨k.val - 1, by omega⟩ : Fin n).castSucc = ⟨k.val - 1, by omega⟩ from rfl,
      show (⟨k.val - 1, by omega⟩ : Fin n).succ = k from Fin.ext (by dsimp; omega)]
  · rfl

/-- Explicit simplex internal-energy gradient flow RHS (`equ:all-func`). -/
theorem scalingWeightGradFlow_internalEnergy_eq {n : ℕ} (U' : ℝ → ℝ) (p : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) : scalingWeightGradFlow p (fun i ↦ U' (p i.succ) - U' (p i.castSucc)) k =
      (if hk0 : 0 < k.val then -Real.sqrt (p k * p ⟨k.val - 1, by omega⟩) *
          (U' (p k) - U' (p ⟨k.val - 1, by omega⟩)) else 0) + (if hkn : k.val < n then
          Real.sqrt (p k * p ⟨k.val + 1, by omega⟩) * (U' (p ⟨k.val + 1, by omega⟩) - U' (p k))
        else 0) := scalingWeightGradFlow_diff p (fun j ↦ U' (p j)) k

/-- Explicit simplex potential-energy gradient flow RHS (`equ:all-func`). -/
theorem scalingWeightGradFlow_potentialEnergy_eq {n : ℕ} (V : ℝ → ℝ) (μ p : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) : scalingWeightGradFlow p (fun i ↦ V (μ i.succ) - V (μ i.castSucc)) k =
      (if hk0 : 0 < k.val then -Real.sqrt (p k * p ⟨k.val - 1, by omega⟩) *
          (V (μ k) - V (μ ⟨k.val - 1, by omega⟩)) else 0) + (if hkn : k.val < n then
          Real.sqrt (p k * p ⟨k.val + 1, by omega⟩) * (V (μ ⟨k.val + 1, by omega⟩) - V (μ k))
        else 0) := scalingWeightGradFlow_diff p (fun j ↦ V (μ j)) k

/-- Explicit simplex interaction-energy gradient flow RHS (`equ:all-func`). -/
theorem scalingWeightGradFlow_interactionEnergy_eq {n : ℕ} (W : ℝ → ℝ) (μ p : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) : scalingWeightGradFlow p
        (fun i ↦ (∑ j, W (μ i.succ - μ j) * p j) - ∑ j, W (μ i.castSucc - μ j) * p j) k =
      (if hk0 : 0 < k.val then -Real.sqrt (p k * p ⟨k.val - 1, by omega⟩) *
          ((∑ j, W (μ k - μ j) * p j) - ∑ j, W (μ ⟨k.val - 1, by omega⟩ - μ j) * p j) else 0) +
        (if hkn : k.val < n then Real.sqrt (p k * p ⟨k.val + 1, by omega⟩) *
          ((∑ j, W (μ ⟨k.val + 1, by omega⟩ - μ j) * p j) - ∑ j, W (μ k - μ j) * p j) else 0) :=
  scalingWeightGradFlow_diff p (fun a ↦ ∑ j, W (μ a - μ j) * p j) k

/-! ### 3. 1D Entropy Gradient Flow, Dissipation, and Unique Uniform Equilibrium -/

/-- Discrete negative-entropy functional `H(p) = ∑_k p_k log p_k` on the probability simplex. -/
def simplexEntropy {n : ℕ} (p : Fin (n + 1) → ℝ) : ℝ := ∑ k, p k * Real.log (p k)
@[simp, grind =] theorem simplexEntropy_apply {n : ℕ} (p : Fin (n + 1) → ℝ) :
    simplexEntropy p = ∑ k : Fin (n + 1), p k * Real.log (p k) := by rfl

/-- Coordinate `θ_i`-derivative `∂_{θ_i} H(p(θ)) = log(p_{i+1} / p_i)` on admissible `θ`. -/
theorem hasDerivAt_simplexEntropy_theta {n : ℕ} {θ : Fin n → ℝ} (hθ : IsValidTheta θ)
    (i : Fin n) : HasDerivAt (fun t ↦ simplexEntropy (weightsOfTheta (Function.update θ i t)))
      (Real.log (weightsOfTheta θ i.succ / weightsOfTheta θ i.castSucc)) (θ i) := by
  have hp := forall_pos_weightsOfTheta_iff.mpr hθ
  simp_rw [simplexEntropy_apply, ← simplexInternalEnergy_apply (fun x ↦ x * Real.log x)]
  convert hasDerivAt_simplexInternalEnergy_theta (U := fun x ↦ x * Real.log x)
    (U' := fun x ↦ Real.log x + 1) θ i (fun k ↦ Real.hasDerivAt_mul_log (hp k).ne') using 1
  rw [Real.log_div (hp _).ne' (hp _).ne']; ring

/-- Right-hand side of the 1D parametric entropy gradient flow (`equ:1Dheat-gf`). -/
def entropyGradFlowRHS {n : ℕ} (p : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  scalingWeightGradFlow p (fun i ↦ Real.log (p i.succ / p i.castSucc)) k
lemma entropyGradFlowRHS_def {n : ℕ} (p : Fin (n + 1) → ℝ) :
    entropyGradFlowRHS p =
      scalingWeightGradFlow p (fun i ↦ Real.log (p i.succ / p i.castSucc)) := by rfl
@[simp, grind =] theorem entropyGradFlowRHS_apply {n : ℕ} (p : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) : entropyGradFlowRHS p k =
      (if hk0 : 0 < k.val then -Real.sqrt (p k * p ⟨k.val - 1, by omega⟩) *
          Real.log (p k / p ⟨k.val - 1, by omega⟩) else 0) +
        (if hkn : k.val < n then Real.sqrt (p k * p ⟨k.val + 1, by omega⟩) *
          Real.log (p ⟨k.val + 1, by omega⟩ / p k) else 0) := by
  rw [entropyGradFlowRHS, scalingWeightGradFlow_apply]; congr 1; split_ifs with hk0
  · rw [show (⟨k.val - 1, by omega⟩ : Fin n).castSucc = ⟨k.val - 1, by omega⟩ from rfl,
      show (⟨k.val - 1, by omega⟩ : Fin n).succ = k from Fin.ext (by dsimp; omega)]
  · rfl

/-- Instantaneous entropy dissipation identity along `scalingThetaGradFlow`. -/
theorem sum_scalingThetaGradFlow_mul_entropyGrad_eq {n : ℕ} (p : Fin (n + 1) → ℝ) :
    (∑ i : Fin n, scalingThetaGradFlow p (fun j ↦ Real.log (p j.succ / p j.castSucc)) i *
        Real.log (p i.succ / p i.castSucc)) = -∑ i : Fin n,
      Real.sqrt (p i.castSucc * p i.succ) * (Real.log (p i.succ / p i.castSucc)) ^ 2 := by
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [scalingThetaGradFlow_apply]; ring

/-- Nonpositivity of the entropy dissipation rate along `scalingThetaGradFlow`. -/
theorem sum_scalingThetaGradFlow_mul_entropyGrad_nonpos {n : ℕ} (p : Fin (n + 1) → ℝ) :
    (∑ i : Fin n, scalingThetaGradFlow p (fun j ↦ Real.log (p j.succ / p j.castSucc)) i *
        Real.log (p i.succ / p i.castSucc)) ≤ 0 := by
  rw [sum_scalingThetaGradFlow_mul_entropyGrad_eq]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))

/-- Unique uniform equilibrium of `entropyGradFlowRHS` on the open probability simplex. -/
theorem entropyGradFlowRHS_eq_zero_iff_uniform {n : ℕ} {p : Fin (n + 1) → ℝ}
    (hp : ∀ k, 0 < p k) (hsum : (∑ k, p k) = 1) :
    (∀ k, entropyGradFlowRHS p k = 0) ↔ ∀ k, p k = 1 / ((n : ℝ) + 1) := by
  refine ⟨fun hzero ↦ ?_, fun hunif k ↦ ?_⟩
  · have hflux : ∀ (m : ℕ) (hm : m < n), Real.sqrt (p ⟨m, by omega⟩ * p ⟨m + 1, by omega⟩) *
        Real.log (p ⟨m + 1, by omega⟩ / p ⟨m, by omega⟩) = 0 := fun m ↦ by
      induction m with
      | zero => intro hm; simpa [entropyGradFlowRHS_apply, hm] using hzero ⟨0, by omega⟩
      | succ m ih =>
        intro hm; have hm0 := hzero ⟨m + 1, by omega⟩
        simp only [entropyGradFlowRHS_apply, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel,
          hm, mul_comm (p ⟨m + 1, by omega⟩) (p ⟨m, by omega⟩)] at hm0
        linarith [ih (Nat.lt_of_succ_lt hm)]
    have hconst : ∀ k : Fin (n + 1), p k = p 0 := fun ⟨m, hm⟩ ↦ by
      induction m with | zero => rfl | succ m ih =>
        have hlog := (mul_eq_zero.mp (hflux m (Nat.lt_of_succ_lt_succ hm))).resolve_left
          (Real.sqrt_pos.mpr (mul_pos (hp _) (hp _))).ne'
        rw [(div_eq_one_iff_eq (hp _).ne').mp
          (Real.eq_one_of_pos_of_log_eq_zero (div_pos (hp _) (hp _)) hlog), ih (by omega)]
    have hsum' : ((n : ℝ) + 1) * p 0 = 1 := by
      simpa [hconst, Finset.sum_const, nsmul_eq_mul, Nat.cast_add] using hsum
    intro k; rw [hconst k, eq_div_iff (by positivity : ((n : ℝ) + 1) ≠ 0), mul_comm]; exact hsum'
  · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    simp only [entropyGradFlowRHS_apply, hunif, div_self hpos.ne', Real.log_one, mul_zero,
      dite_eq_ite, ite_self, add_zero]

/-! ### 4. Example 4: Three-Component Simplex Dynamics and Repaired Log-Ratio Evolution -/

/-- First component `ṗ₀ = √(p₀ p₁) log(p₁ / p₀)` of the 3-component entropy flow. -/
theorem entropyGradFlowRHS_fin3_zero (p : Fin 3 → ℝ) :
    entropyGradFlowRHS p 0 = Real.sqrt (p 0 * p 1) * Real.log (p 1 / p 0) := by
  simp [entropyGradFlowRHS_apply]

/-- Second component `ṗ₁ = -√(p₀ p₁) log(p₁ / p₀) + √(p₁ p₂) log(p₂ / p₁)` for `Fin 3`. -/
theorem entropyGradFlowRHS_fin3_one (p : Fin 3 → ℝ) : entropyGradFlowRHS p 1 =
    -Real.sqrt (p 0 * p 1) * Real.log (p 1 / p 0) + Real.sqrt (p 1 * p 2) * Real.log (p 2 / p 1) :=
  by simp [entropyGradFlowRHS_apply, mul_comm (p 1) (p 0)]

/-- Third component `ṗ₂ = -√(p₁ p₂) log(p₂ / p₁)` of the 3-component entropy flow. -/
theorem entropyGradFlowRHS_fin3_two (p : Fin 3 → ℝ) :
    entropyGradFlowRHS p 2 = -Real.sqrt (p 1 * p 2) * Real.log (p 2 / p 1) := by
  simp [entropyGradFlowRHS_apply, mul_comm (p 2) (p 1)]

/-- Density-dependent Markovian transition matrix `M_G(p)` for the 3-component entropy flow. -/
def entropyMarkovMatrix (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then Real.sqrt (p 0 / p 1) * Real.log (p 1 / p 0)
    else if i = 1 ∧ j = 0 then Real.sqrt (p 1 / p 0) * Real.log (p 0 / p 1)
    else if i = 1 ∧ j = 2 then Real.sqrt (p 1 / p 2) * Real.log (p 2 / p 1)
    else if i = 2 ∧ j = 1 then Real.sqrt (p 2 / p 1) * Real.log (p 1 / p 2)
    else 0

private lemma sqrt_div_mul_self {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.sqrt (x / y) * y = Real.sqrt (x * y) := by
  have hy0 := (Real.sqrt_pos.mpr hy).ne'
  calc Real.sqrt (x / y) * y = Real.sqrt x / Real.sqrt y * (Real.sqrt y * Real.sqrt y) := by
        rw [Real.sqrt_div hx.le, Real.mul_self_sqrt hy.le]
    _ = Real.sqrt (x * y) := by rw [Real.sqrt_mul hx.le]; field_simp

private lemma sqrt_mul_div_self {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.sqrt (x * y) / x = Real.sqrt (y / x) := by
  rw [mul_comm, ← sqrt_div_mul_self hy hx, mul_div_cancel_right₀ _ hx.ne']

/-- Matrix-vector representation `M_G(p) p = entropyGradFlowRHS p` for positive weights. -/
theorem entropyMarkovMatrix_mulVec_eq {p : Fin 3 → ℝ} (hp : ∀ k, 0 < p k) (k : Fin 3) :
    (entropyMarkovMatrix p *ᵥ p) k = entropyGradFlowRHS p k := by
  have hlog (a b : Fin 3) : Real.log (p a / p b) = -Real.log (p b / p a) := by
    rw [← Real.log_inv, inv_div]
  have hm0 : (entropyMarkovMatrix p *ᵥ p) 0 =
      Real.sqrt (p 0 / p 1) * Real.log (p 1 / p 0) * p 1 := by
    simp [entropyMarkovMatrix, Matrix.mulVec, dotProduct]
  have hm1 : (entropyMarkovMatrix p *ᵥ p) 1 =
      Real.sqrt (p 1 / p 0) * Real.log (p 0 / p 1) * p 0 +
        Real.sqrt (p 1 / p 2) * Real.log (p 2 / p 1) * p 2 := by
    simp [entropyMarkovMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hm2 : (entropyMarkovMatrix p *ᵥ p) 2 =
      Real.sqrt (p 2 / p 1) * Real.log (p 1 / p 2) * p 1 := by
    simp [entropyMarkovMatrix, Matrix.mulVec, dotProduct]
  fin_cases k
  · change (entropyMarkovMatrix p *ᵥ p) 0 = entropyGradFlowRHS p 0
    rw [hm0, entropyGradFlowRHS_fin3_zero, mul_right_comm, sqrt_div_mul_self (hp 0) (hp 1)]
  · change (entropyMarkovMatrix p *ᵥ p) 1 = entropyGradFlowRHS p 1
    rw [hm1, entropyGradFlowRHS_fin3_one, mul_right_comm, sqrt_div_mul_self (hp 1) (hp 0),
      mul_right_comm (Real.sqrt (p 1 / p 2)), sqrt_div_mul_self (hp 1) (hp 2),
      mul_comm (p 1) (p 0), hlog 0 1]; ring
  · change (entropyMarkovMatrix p *ᵥ p) 2 = entropyGradFlowRHS p 2
    rw [hm2, entropyGradFlowRHS_fin3_two, mul_right_comm, sqrt_div_mul_self (hp 2) (hp 1),
      mul_comm (p 2) (p 1), hlog 1 2]; ring

/-- First log-ratio coordinate `a(p) = log(p₀ / p₁)` in Example 4. -/
def entropyLogRatioA (p : Fin 3 → ℝ) : ℝ := Real.log (p 0 / p 1)
@[simp, grind =] theorem entropyLogRatioA_apply (p : Fin 3 → ℝ) :
    entropyLogRatioA p = Real.log (p 0 / p 1) := by rfl

/-- Second log-ratio coordinate `b(p) = log(p₁ / p₂)` in Example 4. -/
def entropyLogRatioB (p : Fin 3 → ℝ) : ℝ := Real.log (p 1 / p 2)
@[simp, grind =] theorem entropyLogRatioB_apply (p : Fin 3 → ℝ) :
    entropyLogRatioB p = Real.log (p 1 / p 2) := by rfl

/-- Log-ratio representation of the 3-component Markovian matrix `M_G` in `(a, b)` coordinates. -/
def entropyMarkovLogMatrix (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then -a * Real.exp (a / 2)
    else if i = 1 ∧ j = 0 then a * Real.exp (-a / 2)
    else if i = 1 ∧ j = 2 then -b * Real.exp (b / 2)
    else if i = 2 ∧ j = 1 then b * Real.exp (-b / 2)
    else 0

private lemma sqrt_div_eq_exp_half_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.sqrt (x / y) = Real.exp (Real.log (x / y) / 2) := by
  rw [← Real.exp_log (div_pos hx hy), Real.sqrt_eq_rpow, ← Real.exp_mul, Real.log_exp]; ring_nf

private lemma sqrt_mul_div_right {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.sqrt (x * y) / y = Real.exp (Real.log (x / y) / 2) := by
  rw [mul_comm, sqrt_mul_div_self hy hx, sqrt_div_eq_exp_half_log hx hy]

private lemma sqrt_mul_div_left {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.sqrt (x * y) / x = Real.exp (-Real.log (x / y) / 2) := by
  rw [sqrt_mul_div_self hx hy, sqrt_div_eq_exp_half_log hy hx,
    show Real.log (y / x) = -Real.log (x / y) by rw [← Real.log_inv, inv_div]]

/-- Equivalence between `entropyMarkovMatrix p` and `entropyMarkovLogMatrix` for `p > 0`. -/
theorem entropyMarkovMatrix_eq_logMatrix {p : Fin 3 → ℝ} (hp : ∀ k, 0 < p k) :
    entropyMarkovMatrix p = entropyMarkovLogMatrix (entropyLogRatioA p) (entropyLogRatioB p) := by
  have hlog (a b : Fin 3) : Real.log (p a / p b) = -Real.log (p b / p a) := by
    rw [← Real.log_inv, inv_div]
  ext i j; fin_cases i <;> fin_cases j
  · simp [entropyMarkovMatrix, entropyMarkovLogMatrix]
  · change entropyMarkovMatrix p 0 1 =
      entropyMarkovLogMatrix (entropyLogRatioA p) (entropyLogRatioB p) 0 1
    rw [show entropyMarkovMatrix p 0 1 = Real.sqrt (p 0 / p 1) * Real.log (p 1 / p 0) by
        simp [entropyMarkovMatrix],
      show entropyMarkovLogMatrix (entropyLogRatioA p) (entropyLogRatioB p) 0 1 =
        -Real.log (p 0 / p 1) * Real.exp (Real.log (p 0 / p 1) / 2) by
        simp [entropyMarkovLogMatrix, entropyLogRatioA, entropyLogRatioB],
      sqrt_div_eq_exp_half_log (hp 0) (hp 1), hlog 1 0]; ring
  · simp [entropyMarkovMatrix, entropyMarkovLogMatrix]
  · change entropyMarkovMatrix p 1 0 =
      entropyMarkovLogMatrix (entropyLogRatioA p) (entropyLogRatioB p) 1 0
    rw [show entropyMarkovMatrix p 1 0 = Real.sqrt (p 1 / p 0) * Real.log (p 0 / p 1) by
        simp [entropyMarkovMatrix],
      show entropyMarkovLogMatrix (entropyLogRatioA p) (entropyLogRatioB p) 1 0 =
        Real.log (p 0 / p 1) * Real.exp (-Real.log (p 0 / p 1) / 2) by
        simp [entropyMarkovLogMatrix, entropyLogRatioA, entropyLogRatioB],
      sqrt_div_eq_exp_half_log (hp 1) (hp 0), hlog 1 0]; ring
  · simp [entropyMarkovMatrix, entropyMarkovLogMatrix]
  · change entropyMarkovMatrix p 1 2 =
      entropyMarkovLogMatrix (entropyLogRatioA p) (entropyLogRatioB p) 1 2
    rw [show entropyMarkovMatrix p 1 2 = Real.sqrt (p 1 / p 2) * Real.log (p 2 / p 1) by
        simp [entropyMarkovMatrix],
      show entropyMarkovLogMatrix (entropyLogRatioA p) (entropyLogRatioB p) 1 2 =
        -Real.log (p 1 / p 2) * Real.exp (Real.log (p 1 / p 2) / 2) by
        simp [entropyMarkovLogMatrix, entropyLogRatioA, entropyLogRatioB],
      sqrt_div_eq_exp_half_log (hp 1) (hp 2), hlog 2 1]; ring
  · simp [entropyMarkovMatrix, entropyMarkovLogMatrix]
  · change entropyMarkovMatrix p 2 1 =
      entropyMarkovLogMatrix (entropyLogRatioA p) (entropyLogRatioB p) 2 1
    rw [show entropyMarkovMatrix p 2 1 = Real.sqrt (p 2 / p 1) * Real.log (p 1 / p 2) by
        simp [entropyMarkovMatrix],
      show entropyMarkovLogMatrix (entropyLogRatioA p) (entropyLogRatioB p) 2 1 =
        Real.log (p 1 / p 2) * Real.exp (-Real.log (p 1 / p 2) / 2) by
        simp [entropyMarkovLogMatrix, entropyLogRatioA, entropyLogRatioB],
      sqrt_div_eq_exp_half_log (hp 2) (hp 1), hlog 2 1]; ring
  · simp [entropyMarkovMatrix, entropyMarkovLogMatrix]

private lemma hasDerivAt_log_div_at {f g : ℝ → ℝ} {f' g' t : ℝ} (hf0 : 0 < f t) (hg0 : 0 < g t)
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ Real.log (f s / g s)) (f' / f t - g' / g t) t := by
  convert (hf.div hg hg0.ne').log (div_pos hf0 hg0).ne' using 1
  dsimp only [Pi.div_apply]; have := hf0.ne'; have := hg0.ne'; field_simp

/-- Repaired evolution equation for `a(t) = log(p₀(t) / p₁(t))` in Example 4:
`ȧ = -a (exp(a / 2) + exp(-a / 2)) + b exp(-b / 2)`. -/
theorem hasDerivAt_entropyLogRatioA {p : ℝ → Fin 3 → ℝ} {t : ℝ} (hp : ∀ k, 0 < p t k)
    (hderiv : ∀ k, HasDerivAt (fun s ↦ p s k) (entropyGradFlowRHS (p t) k) t) :
    HasDerivAt (fun s ↦ entropyLogRatioA (p s)) (-entropyLogRatioA (p t) *
        (Real.exp (entropyLogRatioA (p t) / 2) + Real.exp (-entropyLogRatioA (p t) / 2)) +
      entropyLogRatioB (p t) * Real.exp (-entropyLogRatioB (p t) / 2)) t := by
  simp_rw [entropyLogRatioA_apply]
  convert hasDerivAt_log_div_at (hp 0) (hp 1) (hderiv 0) (hderiv 1) using 1
  have hlog (a b : Fin 3) : Real.log (p t a / p t b) = -Real.log (p t b / p t a) := by
    rw [← Real.log_inv, inv_div]
  rw [entropyGradFlowRHS_fin3_zero, entropyGradFlowRHS_fin3_one, entropyLogRatioB_apply,
    hlog 1 0, hlog 2 1]
  linear_combination Real.log (p t 0 / p t 1) *
      (sqrt_mul_div_left (hp 0) (hp 1) + sqrt_mul_div_right (hp 0) (hp 1)) -
    Real.log (p t 1 / p t 2) * sqrt_mul_div_left (hp 1) (hp 2)

/-- Repaired evolution equation for `b(t) = log(p₁(t) / p₂(t))` in Example 4:
`ḃ = -b (exp(b / 2) + exp(-b / 2)) + a exp(a / 2)`. -/
theorem hasDerivAt_entropyLogRatioB {p : ℝ → Fin 3 → ℝ} {t : ℝ} (hp : ∀ k, 0 < p t k)
    (hderiv : ∀ k, HasDerivAt (fun s ↦ p s k) (entropyGradFlowRHS (p t) k) t) :
    HasDerivAt (fun s ↦ entropyLogRatioB (p s)) (-entropyLogRatioB (p t) *
        (Real.exp (entropyLogRatioB (p t) / 2) + Real.exp (-entropyLogRatioB (p t) / 2)) +
      entropyLogRatioA (p t) * Real.exp (entropyLogRatioA (p t) / 2)) t := by
  simp_rw [entropyLogRatioB_apply]
  convert hasDerivAt_log_div_at (hp 1) (hp 2) (hderiv 1) (hderiv 2) using 1
  have hlog (a b : Fin 3) : Real.log (p t a / p t b) = -Real.log (p t b / p t a) := by
    rw [← Real.log_inv, inv_div]
  rw [entropyGradFlowRHS_fin3_one, entropyGradFlowRHS_fin3_two, entropyLogRatioA_apply,
    hlog 1 0, hlog 2 1]
  linear_combination -Real.log (p t 0 / p t 1) * sqrt_mul_div_right (hp 0) (hp 1) +
    Real.log (p t 1 / p t 2) * (sqrt_mul_div_left (hp 1) (hp 2) + sqrt_mul_div_right (hp 1) (hp 2))

/-! ### 5. 2D Parametric Heat Flow and Periodic Heat Discretization Schemes -/

/-- Open-grid 2D parametric heat flow RHS (`equ:2Dheat-gf`). -/
def heatFlow2DOpen {m₁ m₂ : ℕ} (p : Fin (m₁ + 1) → Fin (m₂ + 1) → ℝ)
    (i : Fin (m₁ + 1)) (j : Fin (m₂ + 1)) : ℝ :=
  entropyGradFlowRHS (fun a ↦ p a j) i + entropyGradFlowRHS (fun b ↦ p i b) j
@[simp, grind =] theorem heatFlow2DOpen_apply {m₁ m₂ : ℕ} (p : Fin (m₁ + 1) → Fin (m₂ + 1) → ℝ)
    (i : Fin (m₁ + 1)) (j : Fin (m₂ + 1)) : heatFlow2DOpen p i j =
      entropyGradFlowRHS (fun a ↦ p a j) i + entropyGradFlowRHS (fun b ↦ p i b) j := by rfl

/-- Total mass conservation for `heatFlow2DOpen` on `Fin (m₁ + 1) × Fin (m₂ + 1)`. -/
theorem sum_heatFlow2DOpen {m₁ m₂ : ℕ} (p : Fin (m₁ + 1) → Fin (m₂ + 1) → ℝ) :
    (∑ i : Fin (m₁ + 1), ∑ j : Fin (m₂ + 1), heatFlow2DOpen p i j) = 0 := by
  simp_rw [heatFlow2DOpen_apply, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ entropyGradFlowRHS (fun a ↦ p a j) i)]
  simp_rw [entropyGradFlowRHS_def, sum_scalingWeightGradFlow, Finset.sum_const_zero, add_zero]

/-- Periodic 1D scaling-Wasserstein heat discretization scheme on `ZMod m` (`equ:heat-1Dscheme`). -/
def heatScheme1DPeriodic {m : ℕ} (Δx : ℝ) (p : ZMod m → ℝ) (i : ZMod m) : ℝ :=
  -(1 / Δx ^ 2) * (Real.sqrt (p (i - 1) * p i) * Real.log (p i / p (i - 1)) -
    Real.sqrt (p (i + 1) * p i) * Real.log (p (i + 1) / p i))
@[simp, grind =] theorem heatScheme1DPeriodic_apply {m : ℕ} (Δx : ℝ) (p : ZMod m → ℝ)
    (i : ZMod m) : heatScheme1DPeriodic Δx p i =
      -(1 / Δx ^ 2) * (Real.sqrt (p (i - 1) * p i) * Real.log (p i / p (i - 1)) -
        Real.sqrt (p (i + 1) * p i) * Real.log (p (i + 1) / p i)) := by rfl

/-- Discrete mass conservation for `heatScheme1DPeriodic` on `ZMod m`. -/
theorem sum_heatScheme1DPeriodic {m : ℕ} [NeZero m] (Δx : ℝ) (p : ZMod m → ℝ) :
    (∑ i : ZMod m, heatScheme1DPeriodic Δx p i) = 0 := by
  simp_rw [heatScheme1DPeriodic_apply, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [show (∑ i : ZMod m, Real.sqrt (p (i - 1) * p i) * Real.log (p i / p (i - 1))) =
      ∑ i : ZMod m, Real.sqrt (p (i + 1) * p i) * Real.log (p (i + 1) / p i) by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod m))]; exact Finset.sum_congr rfl fun i _ ↦ by
      change Real.sqrt (p (i + 1 - 1) * p (i + 1)) * Real.log (p (i + 1) / p (i + 1 - 1)) = _
      rw [add_sub_cancel_right, mul_comm (p i) (p (i + 1))], sub_self, mul_zero]

/-- Spatially constant equilibrium characterization of `heatScheme1DPeriodic`. -/
theorem heatScheme1DPeriodic_eq_zero_iff_const {m : ℕ} [NeZero m] {Δx : ℝ} (hΔx : Δx ≠ 0)
    {p : ZMod m → ℝ} (hp : ∀ i, 0 < p i) :
    (∀ i : ZMod m, heatScheme1DPeriodic Δx p i = 0) ↔ ∀ i : ZMod m, p i = p 0 := by
  refine ⟨fun hzero ↦ ?_, fun hconst i ↦ ?_⟩
  · let J : ZMod m → ℝ := fun i ↦ Real.sqrt (p i * p (i + 1)) * Real.log (p (i + 1) / p i)
    have hsum0 : -(1 / Δx ^ 2) * ∑ i, (J (i - 1) * Real.log (p i) - J i * Real.log (p i)) = 0 := by
      rw [Finset.mul_sum]; refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (Finset.sum_eq_zero
        (f := fun i ↦ heatScheme1DPeriodic Δx p i * Real.log (p i)) fun i _ ↦ by
          rw [hzero i, zero_mul])
      simp only [heatScheme1DPeriodic_apply, J, sub_add_cancel, mul_comm (p (i + 1)) (p i)]; ring
    have hshift : (∑ i : ZMod m, J (i - 1) * Real.log (p i)) =
        ∑ i : ZMod m, J i * Real.log (p (i + 1)) := by
      rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod m))]
      exact Finset.sum_congr rfl fun i _ ↦ by
        change J (i + 1 - 1) * Real.log (p (i + 1)) = _; rw [add_sub_cancel_right]
    rw [Finset.sum_sub_distrib, hshift, ← Finset.sum_sub_distrib] at hsum0
    have hdiss : (∑ i : ZMod m, Real.sqrt (p i * p (i + 1)) * (Real.log (p (i + 1) / p i)) ^ 2) =
        0 := by
      rw [← (mul_eq_zero.mp hsum0).resolve_left
        (neg_ne_zero.mpr (one_div_ne_zero (pow_ne_zero 2 hΔx)))]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [J, ← mul_sub, ← Real.log_div (hp (i + 1)).ne' (hp i).ne', sq]; ring
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)).mp hdiss
    have hstep : ∀ i : ZMod m, p (i + 1) = p i := fun i ↦ (div_eq_one_iff_eq (hp i).ne').mp <|
      Real.eq_one_of_pos_of_log_eq_zero (div_pos (hp _) (hp _)) <| sq_eq_zero_iff.mp <|
        (mul_eq_zero.mp (hterm0 i (Finset.mem_univ i))).resolve_left
          (Real.sqrt_pos.mpr (mul_pos (hp i) (hp (i + 1)))).ne'
    have hnat : ∀ k : ℕ, p (k : ZMod m) = p 0 := fun k ↦ by
      induction k with | zero => simp | succ k ih => rw [Nat.cast_add, Nat.cast_one, hstep, ih]
    exact fun i ↦ by rw [← ZMod.natCast_zmod_val i, hnat]
  · rw [heatScheme1DPeriodic_apply, hconst (i - 1), hconst (i + 1), hconst i,
      div_self (hp 0).ne', Real.log_one]; ring

/-- Periodic 2D scaling-Wasserstein heat discretization scheme (`heat-2Dscheme`). -/
def heatScheme2DPeriodic {m₁ m₂ : ℕ} (Δx : ℝ) (p : ZMod m₁ → ZMod m₂ → ℝ)
    (i : ZMod m₁) (j : ZMod m₂) : ℝ :=
  -(1 / Δx ^ 2) * ((Real.sqrt (p (i - 1) j * p i j) * Real.log (p i j / p (i - 1) j) -
      Real.sqrt (p (i + 1) j * p i j) * Real.log (p (i + 1) j / p i j)) +
    (Real.sqrt (p i (j - 1) * p i j) * Real.log (p i j / p i (j - 1)) -
      Real.sqrt (p i (j + 1) * p i j) * Real.log (p i (j + 1) / p i j)))

/-- Separability of `heatScheme2DPeriodic` into the sum of 1D schemes along `x` and `y`. -/
theorem heatScheme2DPeriodic_eq_add {m₁ m₂ : ℕ} (Δx : ℝ) (p : ZMod m₁ → ZMod m₂ → ℝ)
    (i : ZMod m₁) (j : ZMod m₂) : heatScheme2DPeriodic Δx p i j =
      heatScheme1DPeriodic Δx (fun a ↦ p a j) i + heatScheme1DPeriodic Δx (fun b ↦ p i b) j := by
  simp only [heatScheme2DPeriodic, heatScheme1DPeriodic]; ring

/-- Discrete 2D mass conservation for `heatScheme2DPeriodic` on `ZMod m₁ × ZMod m₂`. -/
theorem sum_heatScheme2DPeriodic {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (Δx : ℝ)
    (p : ZMod m₁ → ZMod m₂ → ℝ) :
    (∑ i : ZMod m₁, ∑ j : ZMod m₂, heatScheme2DPeriodic Δx p i j) = 0 := by
  simp_rw [heatScheme2DPeriodic_eq_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ heatScheme1DPeriodic Δx (fun a ↦ p a j) i)]
  simp_rw [sum_heatScheme1DPeriodic, Finset.sum_const_zero, add_zero]

/-! ### 6. Extended GMM Potential Flow: First-Order Neumann Truncation vs. Exact Schur Expansion -/

/-- Extended GMM potential functional `𝒱(θ, μ) = ∑_k V(μ_k) p_k(θ)` (`equ:ext-potential`). -/
def extPotentialEnergy {n : ℕ} (V : ℝ → ℝ) (θ : Fin n → ℝ) (μ : Fin (n + 1) → ℝ) : ℝ :=
  simplexPotentialEnergy V μ (weightsOfTheta θ)
@[simp, grind =] theorem extPotentialEnergy_apply {n : ℕ} (V : ℝ → ℝ) (θ : Fin n → ℝ)
    (μ : Fin (n + 1) → ℝ) :
    extPotentialEnergy V θ μ = ∑ k : Fin (n + 1), V (μ k) * weightsOfTheta θ k := by rfl

/-- Partial derivative `∂_{θ_i} 𝒱(θ, μ) = V(μ_{i+1}) - V(μ_i)`. -/
theorem hasDerivAt_extPotentialEnergy_theta {n : ℕ} (V : ℝ → ℝ) (θ : Fin n → ℝ)
    (μ : Fin (n + 1) → ℝ) (i : Fin n) :
    HasDerivAt (fun t ↦ extPotentialEnergy V (Function.update θ i t) μ)
      (V (μ i.succ) - V (μ i.castSucc)) (θ i) :=
  hasDerivAt_simplexPotentialEnergy_theta V μ θ i

/-- Partial derivative `∂_{μ_k} 𝒱(θ, μ) = p_k(θ) V'(μ_k)`. -/
theorem hasDerivAt_extPotentialEnergy_mu {n : ℕ} {V V' : ℝ → ℝ} (θ : Fin n → ℝ)
    (μ : Fin (n + 1) → ℝ) (k : Fin (n + 1)) (hV : HasDerivAt V (V' (μ k)) (μ k)) :
    HasDerivAt (fun t ↦ extPotentialEnergy V θ (Function.update μ k t))
      (weightsOfTheta θ k * V' (μ k)) (μ k) := by
  simp_rw [extPotentialEnergy_apply]
  have hsum : HasDerivAt (fun t ↦ ∑ j, V (Function.update μ k t j) * weightsOfTheta θ j)
      (∑ j, if j = k then V' (μ k) * weightsOfTheta θ j else 0) (μ k) :=
    HasDerivAt.fun_sum fun j _ ↦ by
      by_cases hjk : j = k <;> [subst hjk; skip] <;> simp [*, hV.mul_const, hasDerivAt_const]
  simpa [mul_comm] using hsum

/-- Bundled `(θ, μ)` Euclidean gradient vector of `extPotentialEnergy`. -/
def extPotentialGrad {n : ℕ} (V V' : ℝ → ℝ) (p μ : Fin (n + 1) → ℝ) : Fin n ⊕ Fin (n + 1) → ℝ :=
  Sum.elim (fun i ↦ V (μ i.succ) - V (μ i.castSucc)) (fun k ↦ p k * V' (μ k))

/-- Block-diagonal part `D = diag(K G_{W̃}(θ), diag(p))` of `extWassersteinApproxMatrix`. -/
def extDiagBlock {n : ℕ} (p : Fin (n + 1) → ℝ) (K : ℝ) :
    Matrix (Fin n ⊕ Fin (n + 1)) (Fin n ⊕ Fin (n + 1)) ℝ :=
  Matrix.fromBlocks (K • wassersteinLimitMatrix p) 0 0 (Matrix.diagonal p)

/-- Off-diagonal coupling part `E` of `extWassersteinApproxMatrix`. -/
def extOffDiagBlock {n : ℕ} (μ : Fin (n + 1) → ℝ) :
    Matrix (Fin n ⊕ Fin (n + 1)) (Fin n ⊕ Fin (n + 1)) ℝ :=
  Matrix.fromBlocks 0 (extThetaMuBlock μ) (extThetaMuBlock μ)ᵀ 0

/-- Decomposition `extWassersteinApproxMatrix p μ K = extDiagBlock p K + extOffDiagBlock μ`. -/
theorem extWassersteinApproxMatrix_eq_add {n : ℕ} (p μ : Fin (n + 1) → ℝ) (K : ℝ) :
    extWassersteinApproxMatrix p μ K = extDiagBlock p K + extOffDiagBlock μ := by
  simp [extWassersteinApproxMatrix_def, extDiagBlock, extOffDiagBlock, Matrix.fromBlocks_add]

/-- Inverse `D⁻¹ = diag(K⁻¹ G_{W̃}(θ)⁻¹, diag(p⁻¹))` of `extDiagBlock p K`. -/
def extDiagBlockInv {n : ℕ} (p : Fin (n + 1) → ℝ) (K : ℝ) :
    Matrix (Fin n ⊕ Fin (n + 1)) (Fin n ⊕ Fin (n + 1)) ℝ :=
  Matrix.fromBlocks (K⁻¹ • wassersteinLimitInvMatrix p) 0 0 (Matrix.diagonal fun k ↦ (p k)⁻¹)

/-- Right-inverse identity `extDiagBlock p K * extDiagBlockInv p K = 1` for `p > 0` and `K ≠ 0`. -/
theorem extDiagBlock_mul_inv {n : ℕ} {p : Fin (n + 1) → ℝ} {K : ℝ} (hp : ∀ k, 0 < p k)
    (hK : K ≠ 0) : extDiagBlock p K * extDiagBlockInv p K = 1 := by
  rw [extDiagBlock, extDiagBlockInv, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul,
    wassersteinLimitMatrix_mul_inv hp, smul_smul, inv_mul_cancel₀ hK, one_smul, smul_zero,
    Matrix.diagonal_mul_diagonal]
  rw [show (Matrix.diagonal fun k ↦ p k * (p k)⁻¹) = 1 by
    convert Matrix.diagonal_one with k; exact mul_inv_cancel₀ (hp k).ne', Matrix.fromBlocks_one]

/-- Trapezoidal quadrature residual `E_i` for `V` on `[μ_i, μ_{i+1}]`. -/
def extTrapezoidResidual {n : ℕ} (V V' : ℝ → ℝ) (μ : Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  (V (μ i.succ) - V (μ i.castSucc)) -
    ((μ i.succ - μ i.castSucc) / 2) * (V' (μ i.castSucc) + V' (μ i.succ))
@[simp, grind =] theorem extTrapezoidResidual_apply {n : ℕ} (V V' : ℝ → ℝ) (μ : Fin (n + 1) → ℝ)
    (i : Fin n) : extTrapezoidResidual V V' μ i = (V (μ i.succ) - V (μ i.castSucc)) -
      ((μ i.succ - μ i.castSucc) / 2) * (V' (μ i.castSucc) + V' (μ i.succ)) := by rfl

/-- First-order Neumann-truncated extended potential gradient flow `-(D⁻¹ - D⁻¹ E D⁻¹) ∇𝒱`. -/
def extPotentialNeumannFlow {n : ℕ} (V V' : ℝ → ℝ) (p μ : Fin (n + 1) → ℝ) (K : ℝ) :
    Fin n ⊕ Fin (n + 1) → ℝ :=
  -((extDiagBlockInv p K - extDiagBlockInv p K * extOffDiagBlock μ * extDiagBlockInv p K) *ᵥ
    extPotentialGrad V V' p μ)

private lemma extThetaMuBlock_mulVec_apply {n : ℕ} (μ v : Fin (n + 1) → ℝ) (i : Fin n) :
    (extThetaMuBlock μ *ᵥ v) i = ((μ i.succ - μ i.castSucc) / 2) * (v i.castSucc + v i.succ) := by
  have hne : i.castSucc ≠ i.succ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ {i.castSucc, i.succ})
    fun k _ hk ↦ by rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
                    simp [extThetaMuBlock_apply, hk.1, hk.2], Finset.sum_pair hne]
  simp only [extThetaMuBlock_apply, true_or, or_true, ↓reduceIte]; ring

private lemma inv_mul_transpose_extThetaMuBlock_mulVec_interior {n : ℕ} {p : Fin (n + 1) → ℝ}
    (hp : ∀ k, 0 < p k) (μ : Fin (n + 1) → ℝ) (w : Fin n → ℝ) {k : Fin (n + 1)} (hk0 : 0 < k.val)
    (hkn : k.val < n) :
    (p k)⁻¹ * ((extThetaMuBlock μ)ᵀ *ᵥ fun i ↦ Real.sqrt (p i.castSucc * p i.succ) * w i) k =
      Real.sqrt (p ⟨k.val + 1, by omega⟩ / p k) * ((μ ⟨k.val + 1, by omega⟩ - μ k) / 2) *
          w ⟨k.val, hkn⟩ +
        Real.sqrt (p ⟨k.val - 1, by omega⟩ / p k) * ((μ k - μ ⟨k.val - 1, by omega⟩) / 2) *
          w ⟨k.val - 1, by omega⟩ := by
  let i₁ : Fin n := ⟨k.val, hkn⟩; let i₀ : Fin n := ⟨k.val - 1, by omega⟩
  have hne : i₁ ≠ i₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₁, i₀] at this; omega
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ {i₁, i₀}) fun i _ hi ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have h1 : k ≠ i.castSucc := fun h ↦ hi.1 (Fin.ext (by
      have := congrArg Fin.val h; dsimp [i₁] at this ⊢; omega))
    have h2 : k ≠ i.succ := fun h ↦ hi.2 (Fin.ext (by
      have := congrArg Fin.val h; dsimp [i₀] at this ⊢; omega))
    simp [Matrix.transpose_apply, extThetaMuBlock_apply, h1, h2], Finset.sum_pair hne]
  simp only [Matrix.transpose_apply, extThetaMuBlock_apply, show i₁.castSucc = k from rfl,
    show i₁.succ = ⟨k.val + 1, by omega⟩ from rfl,
    show i₀.castSucc = ⟨k.val - 1, by omega⟩ from rfl,
    show i₀.succ = k from Fin.ext (by dsimp [i₀]; omega), true_or, or_true, ↓reduceIte]
  dsimp only [i₁, i₀]; rw [← sqrt_mul_div_self (hp k) (hp ⟨k.val + 1, by omega⟩),
    ← sqrt_mul_div_self (hp k) (hp ⟨k.val - 1, by omega⟩), mul_comm (p ⟨k.val - 1, by omega⟩) (p k)]
  ring

/-- First-order Neumann `θ`-velocity reproduces the `θ`-equation in `equ:ext-potential`. -/
theorem extPotentialNeumannFlow_theta {n : ℕ} (V V' : ℝ → ℝ) {p : Fin (n + 1) → ℝ}
    (hp : ∀ k, 0 < p k) (μ : Fin (n + 1) → ℝ) (K : ℝ) (i : Fin n) :
    extPotentialNeumannFlow V V' p μ K (Sum.inl i) =
      -(Real.sqrt (p i.castSucc * p i.succ) / K) * extTrapezoidResidual V V' μ i := by
  simp only [extPotentialNeumannFlow, Matrix.sub_mulVec, Pi.neg_apply, Pi.sub_apply,
    extDiagBlockInv, extOffDiagBlock, extPotentialGrad, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.fromBlocks_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl, Matrix.zero_mulVec]
  rw [← Matrix.mulVec_mulVec, show (Matrix.diagonal (fun k ↦ (p k)⁻¹) *ᵥ
      fun k ↦ p k * V' (μ k)) = fun k ↦ V' (μ k) by
    ext k; simp [Matrix.mulVec_diagonal, inv_mul_cancel_left₀ (hp k).ne'], ← Matrix.mulVec_mulVec]
  simp only [wassersteinLimitInvMatrix_def, Matrix.smul_mulVec, Pi.smul_apply,
    Matrix.mulVec_diagonal, smul_eq_mul, extThetaMuBlock_mulVec_apply, extTrapezoidResidual_apply]
  ring

/-- First-order Neumann interior `μ`-velocity reproduces the displayed `μ`-equation in
`equ:ext-potential` verbatim (`0 < k.val` and `k.val < n`). -/
theorem extPotentialNeumannFlow_mu_interior {n : ℕ} (V V' : ℝ → ℝ) {p : Fin (n + 1) → ℝ}
    (hp : ∀ k, 0 < p k) (μ : Fin (n + 1) → ℝ) (K : ℝ) {k : Fin (n + 1)} (hk0 : 0 < k.val)
    (hkn : k.val < n) : extPotentialNeumannFlow V V' p μ K (Sum.inr k) = -V' (μ k) + (1 / K) *
        (Real.sqrt (p ⟨k.val + 1, by omega⟩ / p k) * ((μ ⟨k.val + 1, by omega⟩ - μ k) / 2) *
            (V (μ ⟨k.val + 1, by omega⟩) - V (μ k)) +
          Real.sqrt (p ⟨k.val - 1, by omega⟩ / p k) * ((μ k - μ ⟨k.val - 1, by omega⟩) / 2) *
            (V (μ k) - V (μ ⟨k.val - 1, by omega⟩))) := by
  simp only [extPotentialNeumannFlow, Matrix.sub_mulVec, Pi.neg_apply, Pi.sub_apply,
    extDiagBlockInv, extOffDiagBlock, extPotentialGrad, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.fromBlocks_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inr, Matrix.zero_mulVec]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [wassersteinLimitInvMatrix_def, Matrix.mulVec_diagonal, inv_mul_cancel_left₀ (hp k).ne']
  rw [show ((K⁻¹ • Matrix.diagonal fun i : Fin n ↦ Real.sqrt (p i.castSucc * p i.succ)) *ᵥ
      fun i : Fin n ↦ V (μ i.succ) - V (μ i.castSucc)) = K⁻¹ • fun i : Fin n ↦
        Real.sqrt (p i.castSucc * p i.succ) * (V (μ i.succ) - V (μ i.castSucc)) by
    ext i; simp [Matrix.smul_mulVec, Matrix.mulVec_diagonal], Matrix.mulVec_smul, Pi.smul_apply,
    smul_eq_mul, show (p k)⁻¹ * (K⁻¹ * ((extThetaMuBlock μ)ᵀ *ᵥ fun i ↦
        Real.sqrt (p i.castSucc * p i.succ) * (V (μ i.succ) - V (μ i.castSucc))) k) =
      (1 / K) * ((p k)⁻¹ * ((extThetaMuBlock μ)ᵀ *ᵥ fun i ↦
        Real.sqrt (p i.castSucc * p i.succ) * (V (μ i.succ) - V (μ i.castSucc))) k) by ring,
    inv_mul_transpose_extThetaMuBlock_mulVec_interior hp μ _ hk0 hkn,
    show (⟨k.val, hkn⟩ : Fin n).succ = ⟨k.val + 1, by omega⟩ from rfl,
    show (⟨k.val, hkn⟩ : Fin n).castSucc = k from rfl,
    show (⟨k.val - 1, by omega⟩ : Fin n).succ = k from Fin.ext (by dsimp; omega),
    show (⟨k.val - 1, by omega⟩ : Fin n).castSucc = ⟨k.val - 1, by omega⟩ from rfl]; ring

/-- Exact solution of the extended GMM linear system for affine potentials `V(x) = a x + b`. -/
theorem extWassersteinApproxMatrix_mulVec_affine {n : ℕ} (p μ : Fin (n + 1) → ℝ) (K a b : ℝ) :
    extWassersteinApproxMatrix p μ K *ᵥ Sum.elim 0 (fun _ ↦ -a) =
      -extPotentialGrad (fun x ↦ a * x + b) (fun _ ↦ a) p μ := by
  ext x; cases x with
  | inl i =>
    simp only [extWassersteinApproxMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl,
      Sum.elim_comp_inr, Sum.elim_inl, Matrix.mulVec_zero, zero_add, Pi.neg_apply, extPotentialGrad,
      extThetaMuBlock_mulVec_apply]; ring
  | inr k => simp [extWassersteinApproxMatrix_def, Matrix.fromBlocks_mulVec, Matrix.mulVec_diagonal,
      extPotentialGrad]

/-- Repaired first-order asymptotic extended potential velocity (`equ:ext-potential`, repaired). -/
def extPotentialRepairedFlow {n : ℕ} (V V' : ℝ → ℝ) (p μ : Fin (n + 1) → ℝ) (K : ℝ) :
    Fin n ⊕ Fin (n + 1) → ℝ :=
  Sum.elim (fun i ↦ -(Real.sqrt (p i.castSucc * p i.succ) / K) * extTrapezoidResidual V V' μ i)
    (fun k ↦ -V' (μ k) + (1 / (K * p k)) * ((extThetaMuBlock μ)ᵀ *ᵥ fun i ↦
      Real.sqrt (p i.castSucc * p i.succ) * extTrapezoidResidual V V' μ i) k)

/-- Interior `μ`-component of `extPotentialRepairedFlow`, replacing `V(μ_{j+1}) - V(μ_j)` in
`equ:ext-potential` by `extTrapezoidResidual`. -/
theorem extPotentialRepairedFlow_mu_interior {n : ℕ} (V V' : ℝ → ℝ) {p : Fin (n + 1) → ℝ}
    (hp : ∀ k, 0 < p k) (μ : Fin (n + 1) → ℝ) (K : ℝ) {k : Fin (n + 1)} (hk0 : 0 < k.val)
    (hkn : k.val < n) : extPotentialRepairedFlow V V' p μ K (Sum.inr k) = -V' (μ k) + (1 / K) *
        (Real.sqrt (p ⟨k.val + 1, by omega⟩ / p k) * ((μ ⟨k.val + 1, by omega⟩ - μ k) / 2) *
            extTrapezoidResidual V V' μ ⟨k.val, hkn⟩ +
          Real.sqrt (p ⟨k.val - 1, by omega⟩ / p k) * ((μ k - μ ⟨k.val - 1, by omega⟩) / 2) *
            extTrapezoidResidual V V' μ ⟨k.val - 1, by omega⟩) := by
  simp only [extPotentialRepairedFlow, Sum.elim_inr]
  rw [show (1 / (K * p k)) * ((extThetaMuBlock μ)ᵀ *ᵥ fun i ↦
      Real.sqrt (p i.castSucc * p i.succ) * extTrapezoidResidual V V' μ i) k =
    (1 / K) * ((p k)⁻¹ * ((extThetaMuBlock μ)ᵀ *ᵥ fun i ↦
      Real.sqrt (p i.castSucc * p i.succ) * extTrapezoidResidual V V' μ i) k) by ring,
    inv_mul_transpose_extThetaMuBlock_mulVec_interior hp μ _ hk0 hkn]

/-- Linear-system residual of `extPotentialRepairedFlow`: zero on `μ` and `O(1 / K)` on `θ`. -/
theorem extWassersteinApproxMatrix_mulVec_repairedFlow_add_grad {n : ℕ} (V V' : ℝ → ℝ)
    {p : Fin (n + 1) → ℝ} (hp : ∀ k, 0 < p k) (μ : Fin (n + 1) → ℝ) {K : ℝ} (hK : K ≠ 0) :
    extWassersteinApproxMatrix p μ K *ᵥ extPotentialRepairedFlow V V' p μ K +
        extPotentialGrad V V' p μ = Sum.elim (fun i ↦ (1 / K) *
          ((extThetaMuBlock μ * Matrix.diagonal (fun k ↦ (p k)⁻¹) * (extThetaMuBlock μ)ᵀ *
            wassersteinLimitInvMatrix p) *ᵥ extTrapezoidResidual V V' μ) i) 0 := by
  ext x; cases x with
  | inl i =>
    simp only [Pi.add_apply, extWassersteinApproxMatrix_def, extPotentialRepairedFlow,
      extPotentialGrad, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Sum.elim_inl]
    have hsplit : (fun k ↦ -V' (μ k) + (1 / (K * p k)) * ((extThetaMuBlock μ)ᵀ *ᵥ fun j ↦
          Real.sqrt (p j.castSucc * p j.succ) * extTrapezoidResidual V V' μ j) k) =
        (fun k ↦ -V' (μ k)) + (1 / K) • (Matrix.diagonal (fun k ↦ (p k)⁻¹) *ᵥ
          ((extThetaMuBlock μ)ᵀ *ᵥ (wassersteinLimitInvMatrix p *ᵥ
            extTrapezoidResidual V V' μ))) := by
      ext k; rw [show (fun j ↦
          Real.sqrt (p j.castSucc * p j.succ) * extTrapezoidResidual V V' μ j) =
        wassersteinLimitInvMatrix p *ᵥ extTrapezoidResidual V V' μ by
          ext j; simp [wassersteinLimitInvMatrix_def, Matrix.mulVec_diagonal]]
      simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul]; ring
    have hA : ((K • wassersteinLimitMatrix p) *ᵥ fun j ↦
        -(Real.sqrt (p j.castSucc * p j.succ) / K) * extTrapezoidResidual V V' μ j) i =
        -extTrapezoidResidual V V' μ i := by
      simp only [wassersteinLimitMatrix_def, Matrix.smul_mulVec, Pi.smul_apply,
        Matrix.mulVec_diagonal, smul_eq_mul]
      have hs := (Real.sqrt_pos.mpr (mul_pos (hp i.castSucc) (hp i.succ))).ne'; field_simp
    rw [hsplit, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      extThetaMuBlock_mulVec_apply, hA, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, extTrapezoidResidual_apply, smul_eq_mul]; ring
  | inr k =>
    simp only [Pi.add_apply, extWassersteinApproxMatrix_def, extPotentialRepairedFlow,
      extPotentialGrad, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Sum.elim_inr, Pi.zero_apply, Matrix.mulVec_diagonal]
    rw [show (fun j ↦ -(Real.sqrt (p j.castSucc * p j.succ) / K) * extTrapezoidResidual V V' μ j) =
      (-(1 / K)) • fun j ↦ Real.sqrt (p j.castSucc * p j.succ) * extTrapezoidResidual V V' μ j by
        ext j; simp [smul_eq_mul]; ring, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have hp_ne := (hp k).ne'; field_simp; ring

/-- Unique solvability and `O(1 / K²)` accuracy of `extPotentialRepairedFlow` relative to the
exact block-matrix gradient flow `extWassersteinApproxMatrix p μ K *ᵥ v = -extPotentialGrad`. -/
theorem existsUnique_and_sub_extPotentialRepairedFlow_le {n : ℕ} (V V' : ℝ → ℝ)
    {p : Fin (n + 1) → ℝ} (hp : ∀ k, 0 < p k) (μ : Fin (n + 1) → ℝ) :
    ∃ K₀ > 0, ∃ C ≥ 0, ∀ K ≥ K₀,
      (∃! v, extWassersteinApproxMatrix p μ K *ᵥ v = -extPotentialGrad V V' p μ) ∧
        ∀ v, extWassersteinApproxMatrix p μ K *ᵥ v = -extPotentialGrad V V' p μ →
          ∀ x, |v x - extPotentialRepairedFlow V V' p μ K x| ≤ C / K ^ 2 := by
  let S : Matrix (Fin (n + 1)) (Fin n) ℝ := Matrix.diagonal (fun k ↦ (p k)⁻¹) * (extThetaMuBlock μ)ᵀ
  let M : Matrix (Fin n) (Fin n) ℝ := wassersteinLimitInvMatrix p * extThetaMuBlock μ * S
  let L : ℝ := ∑ i : Fin n, ∑ j : Fin n, |M i j|
  let Sn : ℝ := ∑ k : Fin (n + 1), ∑ j : Fin n, |S k j|; let L_S : ℝ := 1 + Sn
  let r : Fin n → ℝ := -(extThetaMuBlock μ * S * wassersteinLimitInvMatrix p) *ᵥ
    extTrapezoidResidual V V' μ
  let R : ℝ := ∑ i : Fin n, |(wassersteinLimitInvMatrix p *ᵥ r) i|
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hSn_nn : 0 ≤ Sn := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hmul_l1 : ∀ {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin n → ℝ),
      (∑ a, |(A *ᵥ u) a|) ≤ (∑ a, ∑ j, |A a j|) * ∑ j, |u j| := fun A u ↦ by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun b ↦ |u b|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)) (abs_nonneg _))
  refine ⟨2 * L + 1, by linarith, 2 * (1 + Sn) * R, by positivity, fun K hK ↦ ?_⟩
  have hK_pos : 0 < K := by linarith
  have hsys_bound : ∀ (δθ : Fin n → ℝ) (δμ : Fin (n + 1) → ℝ) (s : ℝ), 0 ≤ s →
      extWassersteinApproxMatrix p μ K *ᵥ Sum.elim δθ δμ = Sum.elim (s • r) 0 →
      ∀ x, |Sum.elim δθ δμ x| ≤ 2 * L_S * R * s / K := fun δθ δμ s hs hsys ↦ by
    have hμ : δμ = -(S *ᵥ δθ) := by
      ext k; have hk := congrFun hsys (Sum.inr k)
      simp only [extWassersteinApproxMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl,
        Sum.elim_comp_inr, Sum.elim_inr, Pi.add_apply, Pi.zero_apply, Matrix.mulVec_diagonal] at hk
      simp only [Pi.neg_apply, S, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
      have hp_ne := (hp k).ne'
      rw [show δμ k = (p k)⁻¹ * (p k * δμ k) by field_simp,
        show p k * δμ k = -((extThetaMuBlock μ)ᵀ *ᵥ δθ) k by linarith]; ring
    have hKθ : ∀ i, K * δθ i = (M *ᵥ δθ) i + s * (wassersteinLimitInvMatrix p *ᵥ r) i := fun i ↦ by
      have hi := congrFun hsys (Sum.inl i)
      simp only [extWassersteinApproxMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl,
        Sum.elim_comp_inr, Sum.elim_inl, Pi.add_apply, Pi.smul_apply, wassersteinLimitMatrix_def,
        Matrix.smul_mulVec, Matrix.mulVec_diagonal, smul_eq_mul, hμ, Matrix.mulVec_neg,
        Pi.neg_apply] at hi
      have hs_ne := (Real.sqrt_pos.mpr (mul_pos (hp i.castSucc) (hp i.succ))).ne'
      simp only [M, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, wassersteinLimitInvMatrix_def,
        Matrix.mulVec_diagonal]
      rw [show K * δθ i = Real.sqrt (p i.castSucc * p i.succ) *
          (K * (1 / Real.sqrt (p i.castSucc * p i.succ) * δθ i)) by field_simp,
        show K * (1 / Real.sqrt (p i.castSucc * p i.succ) * δθ i) =
          (extThetaMuBlock μ *ᵥ (S *ᵥ δθ)) i + s * r i by linarith]; ring
    have h1 : ∑ i : Fin n, |K * δθ i| ≤
        ∑ i : Fin n, |(M *ᵥ δθ) i| + ∑ i : Fin n, s * |(wassersteinLimitInvMatrix p *ᵥ r) i| :=
      (Finset.sum_le_sum (fun (i : Fin n) _ ↦ by
        rw [hKθ i]; refine (abs_add_le _ _).trans_eq ?_; rw [abs_mul, abs_of_nonneg hs] :
          ∀ i ∈ (Finset.univ : Finset (Fin n)),
            |K * δθ i| ≤ |(M *ᵥ δθ) i| + s * |(wassersteinLimitInvMatrix p *ᵥ r) i|)).trans_eq
        Finset.sum_add_distrib
    have h0 : K * ∑ i : Fin n, |δθ i| = ∑ i : Fin n, |K * δθ i| := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_pos hK_pos]
    have h2 := hmul_l1 M δθ; change (∑ a : Fin n, |(M *ᵥ δθ) a|) ≤ L * ∑ j : Fin n, |δθ j| at h2
    have h3 : ∑ i : Fin n, s * |(wassersteinLimitInvMatrix p *ᵥ r) i| = s * R := by
      rw [← Finset.mul_sum]
    have hsum_nn : 0 ≤ ∑ i : Fin n, |δθ i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hb : ∑ i : Fin n, |δθ i| ≤ 2 * s * R / K := (le_div_iff₀ hK_pos).mpr (by nlinarith)
    have hB_nn : 0 ≤ 2 * s * R / K := by positivity
    intro x; cases x with
    | inl i =>
      have hi : |δθ i| ≤ 1 * (2 * s * R / K) := by
        simpa using (Finset.single_le_sum (f := fun j ↦ |δθ j|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ i)).trans hb
      exact (hi.trans (mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ L_S by dsimp [L_S]; linarith)
        hB_nn)).trans_eq (by ring)
    | inr k =>
      simp only [Sum.elim_inr, hμ, Pi.neg_apply, abs_neg]
      have hk : |(S *ᵥ δθ) k| ≤ Sn * (2 * s * R / K) :=
        ((Finset.single_le_sum (f := fun a ↦ |(S *ᵥ δθ) a|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ k)).trans (hmul_l1 S δθ)).trans (mul_le_mul_of_nonneg_left hb hSn_nn)
      exact (hk.trans (mul_le_mul_of_nonneg_right (show Sn ≤ L_S by dsimp [L_S]; linarith)
        hB_nn)).trans_eq (by ring)
  have hinj : Function.Injective (extWassersteinApproxMatrix p μ K).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro u hu; ext x
    simpa [Sum.elim_comp_inl_inr] using abs_nonpos_iff.mp ((hsys_bound (u ∘ Sum.inl) (u ∘ Sum.inr)
      0 le_rfl (by simpa [Sum.elim_comp_inl_inr] using hu) x).trans (by simp))
  refine ⟨(LinearEquiv.ofBijective _ ⟨hinj,
    LinearMap.injective_iff_surjective.mp hinj⟩).bijective.existsUnique _, fun v hv x ↦ ?_⟩
  let δθ : Fin n → ℝ := fun i ↦ v (Sum.inl i) - extPotentialRepairedFlow V V' p μ K (Sum.inl i)
  let δμ : Fin (n + 1) → ℝ :=
    fun k ↦ v (Sum.inr k) - extPotentialRepairedFlow V V' p μ K (Sum.inr k)
  have hdiff : extWassersteinApproxMatrix p μ K *ᵥ Sum.elim δθ δμ = Sum.elim ((1 / K) • r) 0 := by
    rw [show Sum.elim δθ δμ = v - extPotentialRepairedFlow V V' p μ K by ext y; cases y <;> rfl,
      Matrix.mulVec_sub, hv]
    have hres := extWassersteinApproxMatrix_mulVec_repairedFlow_add_grad V V' hp μ hK_pos.ne'
    ext y; cases y with
    | inl i =>
      have hi := congrFun hres (Sum.inl i)
      simp only [Pi.add_apply, Sum.elim_inl, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
        smul_eq_mul, r, S, Matrix.neg_mulVec, ← Matrix.mul_assoc] at hi ⊢; linarith
    | inr k =>
      have hk := congrFun hres (Sum.inr k)
      simp only [Pi.add_apply, Sum.elim_inr, Pi.zero_apply, Pi.sub_apply, Pi.neg_apply] at hk ⊢
      linarith
  exact (show |Sum.elim δθ δμ x| ≤ _ from hsys_bound δθ δμ (1 / K) (by positivity) hdiff x).trans_eq
    (by dsimp [L_S]; ring) |>.trans_eq' (by cases x <;> rfl)

/-! ### 7. Unconditional Non-Degenerate Gradient-Flow Witness -/

/-- Unconditional non-degenerate 3-component (`n = 2`) witness for the extended GMM potential
gradient flow linear system with quadratic potential `V(x) = x² / 2`. -/
theorem exists_nondegenerate_extPotentialFlow :
    ∃ (θ : Fin 2 → ℝ) (μ : Fin 3 → ℝ) (K₀ : ℝ) (C : ℝ),
      IsValidTheta θ ∧ IsHomogeneousMeans μ 1 ∧ 0 < K₀ ∧ 0 ≤ C ∧
        ∀ K ≥ K₀,
          (∃! v, extWassersteinApproxMatrix (weightsOfTheta θ) μ K *ᵥ v =
            -extPotentialGrad (fun x ↦ x ^ 2 / 2) id (weightsOfTheta θ) μ) ∧
          ∀ v, extWassersteinApproxMatrix (weightsOfTheta θ) μ K *ᵥ v =
              -extPotentialGrad (fun x ↦ x ^ 2 / 2) id (weightsOfTheta θ) μ →
            ∀ x, |v x - extPotentialRepairedFlow (fun x ↦ x ^ 2 / 2) id
              (weightsOfTheta θ) μ K x| ≤ C / K ^ 2 := by
  obtain ⟨θ, μ, _, hθ, hhom, hp⟩ := exists_validTheta_and_isHomogeneousGMM
  obtain ⟨_, hμ⟩ := isHomogeneousGMM_iff.mp hhom
  obtain ⟨K₀, hK₀, C, hC, hall⟩ :=
    existsUnique_and_sub_extPotentialRepairedFlow_le (fun x : ℝ ↦ x ^ 2 / 2) id hp μ
  exact ⟨θ, μ, K₀, C, hθ, hμ, hK₀, hC, hall⟩

end Papers.arxiv_2309_12997
end
