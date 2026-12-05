module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Bharadwaj, Serkan Hoşten, "Complex
   Critical Points of Deep Linear Neural Networks", arXiv:2301.12651 (v1),
   https://arxiv.org/abs/2301.12651v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic

import Mathlib.Tactic

/-!
# Deep Linear Neural Network Architecture, Loss Functions, and Gradient System

This module formalizes the deep linear neural network architecture, loss functions, gradient
matrix equations, multivariate polynomial system, degree bounds, and concrete four-variable
example from Sections 1.2–2 of Bharadwaj–Hoşten (`arXiv:2301.12651v1`).

## Main declarations

* `WeightIdx`, `WeightTuple`, `weightEquiv`, `card_weightIdx`: weight-space indexing for depth
  `H` and layer widths `d : Fin (H + 2) → ℕ`.
* `layerProd`, `totalWeightMatrix`, `prefixProd`, `suffixProd`, `totalWeightDeriv`: layer product
  matrices `W_{H+1} ⋯ W_1`, `V_i`, `U_i`, composition laws, splitting identity
  `totalWeightMatrix W = suffixProd W i * W i * prefixProd W i`, and directional derivative.
* `unregLoss`, `literalRegLoss`, `quadraticRegLoss`, `gradLoss`: unregularized MSE loss, literal
  Frobenius loss (`eq:regLoss`), weighted quadratic regularized loss, gradient matrix
  (`eq:gradLoss`), and `unregLoss_eq_sum_euclideanNormSq` over `ℝ`.
* `hasFDerivAt_unregLoss`, `hasFDerivAt_quadraticRegLoss`, `hasFDerivAt_literalRegLoss`: Fréchet
  derivatives over any characteristic-zero nontrivially normed field.
* `gradLossBasePoly`, `gradLossPoly`, `eval_gradLossPoly`, `totalDegree_gradLossPoly_le`,
  `jacobiMatrixAt_gradLossPoly_zero_of_two_le`: gradient polynomials and degree bound `≤ 2 * H + 1`.
* `ex4_gradLoss_eq`, `ex4_gradLoss_zero`, `literalRegLoss_deriv_ne_gradLoss_counterexample`:
  verification of `ex:4variables` and counterexample for `eq:regLoss` vs `eq:gradLoss`.

## Source correspondence

* `main.tex`: Sections 1.2–2 (`eq:regLoss`, `eq:gradLoss`,
  `prop:Bezout`, `ex:4variables`), `arXiv:2301.12651v1`.

## Regularization Weight Convention

* Equation `eq:regLoss` in `main.tex` defines the regularized loss
  with `(1 / 2) * ∑ i, ‖Λ_i ∘ W_i‖_F^2`, whose partial derivative contains `(Λ_i ∘ Λ_i) ∘ W_i`
  (`hasFDerivAt_literalRegLoss`), whereas `eq:gradLoss` and `ex:4variables` (which has negative
  entries in `Λ_1, Λ_2`) use `Λ_i ∘ W_i`, the gradient of the weighted quadratic loss
  `quadraticRegLoss`. `literalRegLoss_deriv_ne_gradLoss_counterexample` witnesses this mismatch.
-/

@[expose] public section

namespace Papers.arxiv_2301_12651

open scoped Matrix

section WeightArchitecture

/-- Index type for scalar entries `(i, j, k)` across the `H + 1` weight matrices `W_i`. -/
abbrev WeightIdx {H : ℕ} (d : Fin (H + 2) → ℕ) : Type :=
  Σ i : Fin (H + 1), Fin (d i.succ) × Fin (d i.castSucc)

/-- Total number of scalar weight parameters `N = ∑ i, d_{i+1} * d_i`. -/
theorem card_weightIdx {H : ℕ} (d : Fin (H + 2) → ℕ) :
    Fintype.card (WeightIdx d) = ∑ i : Fin (H + 1), d i.succ * d i.castSucc := by
  simp [Fintype.card_sigma, Fintype.card_prod]

/-- Tuple of weight matrices `W_0, ..., W_H` for depth `H` and layer widths `d`. -/
abbrev WeightTuple (R : Type*) (H : ℕ) (d : Fin (H + 2) → ℕ) : Type _ :=
  ∀ i : Fin (H + 1), Matrix (Fin (d i.succ)) (Fin (d i.castSucc)) R

/-- Canonical equivalence between weight matrix tuples and flat vectors `WeightIdx d → R`. -/
def weightEquiv {R : Type*} {H : ℕ} {d : Fin (H + 2) → ℕ} :
    WeightTuple R H d ≃ (WeightIdx d → R) where
  toFun W e := W e.1 e.2.1 e.2.2
  invFun w i j k := w ⟨i, j, k⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem weightEquiv_apply {R : Type*} {H : ℕ} {d : Fin (H + 2) → ℕ}
    (W : WeightTuple R H d) (e : WeightIdx d) : weightEquiv W e = W e.1 e.2.1 e.2.2 := rfl

@[simp]
theorem weightEquiv_symm_apply {R : Type*} {H : ℕ} {d : Fin (H + 2) → ℕ}
    (w : WeightIdx d → R) (i : Fin (H + 1)) (j : Fin (d i.succ)) (k : Fin (d i.castSucc)) :
    weightEquiv.symm w i j k = w ⟨i, j, k⟩ := rfl

@[simp]
theorem weightEquiv_zero {R : Type*} [Zero R] {H : ℕ} {d : Fin (H + 2) → ℕ} :
    weightEquiv (0 : WeightTuple R H d) = 0 := rfl

@[simp]
theorem weightEquiv_symm_zero {R : Type*} [Zero R] {H : ℕ} {d : Fin (H + 2) → ℕ} :
    weightEquiv.symm (0 : WeightIdx d → R) = 0 := rfl

/-- Weight matrix `W_b` with row/column indices aligned to `⟨b + 1, _⟩` and `⟨b, _⟩`. -/
def layerMat {R : Type*} {H : ℕ} {d : Fin (H + 2) → ℕ}
    (W : WeightTuple R H d) (b : ℕ) (hb : b + 1 ≤ H + 1) :
    Matrix (Fin (d ⟨b + 1, Nat.lt_succ_of_le hb⟩))
      (Fin (d ⟨b, Nat.lt_succ_of_le (Nat.le_of_succ_le hb)⟩)) R :=
  Matrix.of fun j k ↦ W ⟨b, hb⟩ j k

@[simp]
theorem layerMat_apply {R : Type*} {H : ℕ} {d : Fin (H + 2) → ℕ}
    (W : WeightTuple R H d) (b : ℕ) (hb : b + 1 ≤ H + 1)
    (j : Fin (d ⟨b + 1, Nat.lt_succ_of_le hb⟩))
    (k : Fin (d ⟨b, Nat.lt_succ_of_le (Nat.le_of_succ_le hb)⟩)) :
    layerMat W b hb j k = W ⟨b, hb⟩ j k := rfl

/-- Ordered matrix product `W_{b-1} ⋯ W_a` from layer `a` to layer `b` (`a ≤ b ≤ H + 1`). -/
def layerProd {R : Type*} [Semiring R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (W : WeightTuple R H d) (a b : ℕ) (ha : a ≤ b) (hb : b ≤ H + 1) :
    Matrix (Fin (d ⟨b, Nat.lt_succ_of_le hb⟩))
      (Fin (d ⟨a, Nat.lt_succ_of_le (ha.trans hb)⟩)) R :=
  if h : a = b then
    Matrix.reindex (finCongr (congrArg d (Fin.ext h))) (Equiv.refl _)
      (1 : Matrix (Fin (d ⟨a, Nat.lt_succ_of_le (ha.trans hb)⟩)) _ R)
  else
    match b with
    | 0 => False.elim (h (Nat.le_zero.mp ha))
    | b' + 1 =>
      layerMat W b' hb *
        layerProd W a b' (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne ha h)) (Nat.le_of_succ_le hb)
termination_by b

/-- Empty layer product `layerProd W a a` equals the identity matrix. -/
@[simp]
theorem layerProd_self {R : Type*} [Semiring R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (W : WeightTuple R H d) (a : ℕ) (ha : a ≤ a) (hb : a ≤ H + 1) :
    layerProd W a a ha hb = 1 := by
  rw [layerProd, dite_eq_left rfl]
  ext i j
  simp [Matrix.one_apply]

/-- Right-recursive unfolding of `layerProd` at `b + 1`. -/
theorem layerProd_succ {R : Type*} [Semiring R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (W : WeightTuple R H d) {a b : ℕ} (ha : a ≤ b) (hb : b + 1 ≤ H + 1) :
    layerProd W a (b + 1) (Nat.le_succ_of_le ha) hb =
      layerMat W b hb * layerProd W a b ha (Nat.le_of_succ_le hb) := by
  rw [layerProd, dite_eq_right (by omega)]

/-- Single-layer product `layerProd W a (a + 1)` equals `layerMat W a ha`. -/
theorem layerProd_succ_self {R : Type*} [Semiring R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (W : WeightTuple R H d) {a : ℕ} (ha : a + 1 ≤ H + 1) :
    layerProd W a (a + 1) (Nat.le_succ a) ha = layerMat W a ha := by
  rw [layerProd_succ W le_rfl ha, layerProd_self, Matrix.mul_one]

/-- Associative composition law `layerProd W b c * layerProd W a b = layerProd W a c`. -/
theorem layerProd_mul_layerProd {R : Type*} [Semiring R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (W : WeightTuple R H d) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ H + 1) :
    layerProd W b c hbc hc * layerProd W a b hab (hbc.trans hc) =
      layerProd W a c (hab.trans hbc) hc := by
  induction c with
  | zero =>
    obtain rfl : b = 0 := Nat.le_zero.mp hbc
    obtain rfl : a = 0 := Nat.le_zero.mp hab
    rw [layerProd_self, Matrix.one_mul]
  | succ c' ih =>
    obtain rfl | hbc' := hbc.eq_or_lt
    · rw [layerProd_self, Matrix.one_mul]
    · have hle : b ≤ c' := Nat.le_of_lt_succ hbc'
      rw [layerProd_succ W hle hc, layerProd_succ W (hab.trans hle) hc, Matrix.mul_assoc,
        ih hle (Nat.le_of_succ_le hc)]

/-- Peeling one layer off on the right of `layerProd`. -/
theorem layerProd_succ_left {R : Type*} [Semiring R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (W : WeightTuple R H d) {a b : ℕ} (ha : a + 1 ≤ b) (hb : b ≤ H + 1) :
    layerProd W (a + 1) b ha hb * layerMat W a (ha.trans hb) =
      layerProd W a b (Nat.le_of_succ_le ha) hb := by
  rw [← layerProd_succ_self W (ha.trans hb), layerProd_mul_layerProd]

/-- Ring homomorphism compatibility for `layerProd`. -/
theorem map_layerProd {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    {H : ℕ} {d : Fin (H + 2) → ℕ} (W : WeightTuple R H d) (a b : ℕ) (ha : a ≤ b)
    (hb : b ≤ H + 1) :
    (layerProd W a b ha hb).map φ = layerProd (fun i ↦ (W i).map φ) a b ha hb := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.le_zero.mp ha
    rw [layerProd_self, layerProd_self]; ext i j
    rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  | succ b' ih =>
    obtain rfl | hab := ha.eq_or_lt
    · rw [layerProd_self, layerProd_self]; ext i j
      rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    · have hle : a ≤ b' := Nat.le_of_lt_succ hab
      rw [layerProd_succ W hle hb, Matrix.map_mul, ih hle (Nat.le_of_succ_le hb),
        layerProd_succ _ hle hb]
      rfl

/-- Any non-empty `layerProd` vanishes when all weight matrices are zero. -/
theorem layerProd_zero_eq_zero_of_lt {R : Type*} [Semiring R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    {a b : ℕ} (hab : a < b) (hb : b ≤ H + 1) :
    layerProd (0 : WeightTuple R H d) a b hab.le hb = 0 := by
  cases b with
  | zero => omega
  | succ b' =>
    rw [layerProd_succ _ (Nat.le_of_lt_succ hab) hb]
    have h0 : layerMat (0 : WeightTuple R H d) b' hb = 0 := by ext; simp [layerMat]
    rw [h0, Matrix.zero_mul]

/-- End-to-end linear map matrix `W_{H+1} ⋯ W_1` of the deep linear network. -/
def totalWeightMatrix {R : Type*} [Semiring R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (W : WeightTuple R H d) : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) R :=
  layerProd W 0 (H + 1) (Nat.zero_le _) le_rfl

theorem totalWeightMatrix_def {R : Type*} [Semiring R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (W : WeightTuple R H d) :
    totalWeightMatrix W = layerProd W 0 (H + 1) (Nat.zero_le _) le_rfl := rfl

theorem map_totalWeightMatrix {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    {H : ℕ} {d : Fin (H + 2) → ℕ} (W : WeightTuple R H d) :
    (totalWeightMatrix W).map φ = totalWeightMatrix (fun i ↦ (W i).map φ) :=
  map_layerProd φ W 0 (H + 1) (Nat.zero_le _) le_rfl

/-- Prefix product `V_i = W_{i-1} ⋯ W_1` preceding layer `i`. -/
def prefixProd {R : Type*} [Semiring R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (W : WeightTuple R H d) (i : Fin (H + 1)) :
    Matrix (Fin (d i.castSucc)) (Fin (d 0)) R :=
  layerProd W 0 i.1 (Nat.zero_le _) i.2.le

theorem prefixProd_def {R : Type*} [Semiring R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (W : WeightTuple R H d) (i : Fin (H + 1)) :
    prefixProd W i = layerProd W 0 i.1 (Nat.zero_le _) i.2.le := rfl

@[simp]
theorem prefixProd_zero {R : Type*} [Semiring R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (W : WeightTuple R H d) :
    prefixProd W 0 = (1 : Matrix (Fin (d 0)) (Fin (d 0)) R) :=
  layerProd_self W 0 le_rfl (Nat.zero_le _)

theorem prefixProd_succ {R : Type*} [Semiring R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (W : WeightTuple R H d) (i : Fin H) :
    prefixProd W i.succ = W i.castSucc * prefixProd W i.castSucc := by
  exact layerProd_succ W (Nat.zero_le i.1) (Nat.succ_lt_succ i.2).le

theorem map_prefixProd {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    {H : ℕ} {d : Fin (H + 2) → ℕ} (W : WeightTuple R H d) (i : Fin (H + 1)) :
    (prefixProd W i).map φ = prefixProd (fun j ↦ (W j).map φ) i :=
  map_layerProd φ W 0 i.1 (Nat.zero_le _) i.2.le

/-- Suffix product `U_i = W_{H+1} ⋯ W_{i+1}` following layer `i`. -/
def suffixProd {R : Type*} [Semiring R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (W : WeightTuple R H d) (i : Fin (H + 1)) :
    Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d i.succ)) R :=
  layerProd W (i.1 + 1) (H + 1) i.2 le_rfl

theorem suffixProd_def {R : Type*} [Semiring R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (W : WeightTuple R H d) (i : Fin (H + 1)) :
    suffixProd W i = layerProd W (i.1 + 1) (H + 1) i.2 le_rfl := rfl

@[simp]
theorem suffixProd_last {R : Type*} [Semiring R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (W : WeightTuple R H d) :
    suffixProd W (Fin.last H) =
      (1 : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d (Fin.last (H + 1)))) R) :=
  layerProd_self W (H + 1) le_rfl le_rfl

theorem suffixProd_castSucc {R : Type*} [Semiring R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (W : WeightTuple R H d) (i : Fin H) :
    suffixProd W i.castSucc = suffixProd W i.succ * W i.succ := by
  exact (layerProd_succ_left W i.succ.2 le_rfl).symm

theorem map_suffixProd {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    {H : ℕ} {d : Fin (H + 2) → ℕ} (W : WeightTuple R H d) (i : Fin (H + 1)) :
    (suffixProd W i).map φ = suffixProd (fun j ↦ (W j).map φ) i :=
  map_layerProd φ W (i.1 + 1) (H + 1) i.2 le_rfl

/-- Splitting identity `totalWeightMatrix W = suffixProd W i * W i * prefixProd W i`. -/
theorem totalWeightMatrix_eq_suffixProd_mul_prefixProd {R : Type*} [Semiring R]
    {H : ℕ} {d : Fin (H + 2) → ℕ} (W : WeightTuple R H d) (i : Fin (H + 1)) :
    totalWeightMatrix W = suffixProd W i * W i * prefixProd W i := by
  have h : totalWeightMatrix W =
      layerProd W (i.1 + 1) (H + 1) i.2 le_rfl *
        (layerMat W i.1 i.2 * layerProd W 0 i.1 (Nat.zero_le _) i.2.le) := by
    rw [totalWeightMatrix_def, ← layerProd_succ W (Nat.zero_le _) i.2,
      layerProd_mul_layerProd W (Nat.zero_le _) i.2 le_rfl]
  rw [Matrix.mul_assoc]
  exact h

/-- Entrywise expansion of `totalWeightMatrix` for `H = 1`. -/
theorem totalWeightMatrix_H_one_apply {R : Type*} [Semiring R] {d : Fin 3 → ℕ}
    (W : WeightTuple R 1 d) (j : Fin (d (Fin.last 2))) (k : Fin (d 0)) :
    totalWeightMatrix W j k = ∑ r : Fin (d 1), W 1 j r * W 0 r k := by
  rw [totalWeightMatrix_def, layerProd_succ W (Nat.zero_le _) le_rfl, layerProd_succ_self,
    Matrix.mul_apply]
  rfl

/-- Directional derivative of `totalWeightMatrix` at `W` along `V`:
`∑ i, suffixProd W i * V i * prefixProd W i`. -/
def totalWeightDeriv {R : Type*} [Semiring R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (W V : WeightTuple R H d) : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) R :=
  ∑ i : Fin (H + 1), suffixProd W i * V i * prefixProd W i

theorem totalWeightDeriv_def {R : Type*} [Semiring R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (W V : WeightTuple R H d) :
    totalWeightDeriv W V = ∑ i : Fin (H + 1), suffixProd W i * V i * prefixProd W i := rfl

private lemma totalWeightDeriv_smul {R : Type*} [CommSemiring R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (W : WeightTuple R H d) (c : R) (V : WeightTuple R H d) :
    totalWeightDeriv W (fun i ↦ c • V i) = c • totalWeightDeriv W V := by
  simp [totalWeightDeriv_def, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

private lemma totalWeightDeriv_sum {R ι : Type*} [CommSemiring R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (W : WeightTuple R H d) (s : Finset ι) (V : ι → WeightTuple R H d) :
    totalWeightDeriv W (fun i ↦ ∑ x ∈ s, V x i) = ∑ x ∈ s, totalWeightDeriv W (V x) := by
  simp only [totalWeightDeriv_def, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_comm

section LayerFDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

private noncomputable def layerProdFDeriv {H : ℕ} {d : Fin (H + 2) → ℕ}
    (w : WeightIdx d → 𝕜) (a b : ℕ) (ha : a ≤ b) (hb : b ≤ H + 1)
    (j : Fin (d ⟨b, Nat.lt_succ_of_le hb⟩))
    (k : Fin (d ⟨a, Nat.lt_succ_of_le (ha.trans hb)⟩)) : (WeightIdx d → 𝕜) →L[𝕜] 𝕜 :=
  if h : a = b then
    0
  else
    match b with
    | 0 => False.elim (h (Nat.le_zero.mp ha))
    | b' + 1 =>
      let hle : a ≤ b' := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne ha h)
      let hb' : b' ≤ H + 1 := Nat.le_of_succ_le hb
      ∑ r : Fin (d ⟨b', Nat.lt_succ_of_le hb'⟩),
        (layerProd (weightEquiv.symm w) a b' hle hb' r k •
            ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ ↦ 𝕜) ⟨⟨b', hb⟩, j, r⟩ +
          weightEquiv.symm w ⟨b', hb⟩ j r • layerProdFDeriv w a b' hle hb' r k)
termination_by b

private lemma layerProdFDeriv_zero_apply {H : ℕ} {d : Fin (H + 2) → ℕ}
    (w v : WeightIdx d → 𝕜) (b : ℕ) (hb : b ≤ H + 1)
    (j : Fin (d ⟨b, Nat.lt_succ_of_le hb⟩)) (k : Fin (d ⟨0, Nat.zero_lt_succ _⟩)) :
    layerProdFDeriv w 0 b (Nat.zero_le _) hb j k v =
      ∑ i : Fin (H + 1),
        if h : i.1 < b then
          (layerProd (weightEquiv.symm w) (i.1 + 1) b h hb *
            layerMat (weightEquiv.symm v) i.1 (Nat.lt_of_lt_of_le h hb) *
            layerProd (weightEquiv.symm w) 0 i.1 (Nat.zero_le _)
              (Nat.le_of_succ_le (Nat.lt_of_lt_of_le h hb))) j k
        else 0 := by
  induction b with
  | zero => rw [layerProdFDeriv, dite_eq_left rfl]; simp
  | succ b' ih =>
    have hb' : b' ≤ H + 1 := Nat.le_of_succ_le hb
    rw [layerProdFDeriv, dite_eq_right (by omega), sum_apply]
    have hstep :
        (∑ r : Fin (d ⟨b', Nat.lt_succ_of_le hb'⟩),
          (layerProd (weightEquiv.symm w) 0 b' (Nat.zero_le _) hb' r k •
              ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ ↦ 𝕜)
                (⟨⟨b', hb⟩, j, r⟩ : WeightIdx d) +
            weightEquiv.symm w ⟨b', hb⟩ j r • layerProdFDeriv w 0 b' (Nat.zero_le _) hb' r k) v) =
          (layerMat (weightEquiv.symm v) b' hb *
              layerProd (weightEquiv.symm w) 0 b' (Nat.zero_le _) (Nat.le_of_succ_le hb)) j k +
            ∑ i : Fin (H + 1),
              if h : i.1 < b' then
                (layerMat (weightEquiv.symm w) b' hb *
                  (layerProd (weightEquiv.symm w) (i.1 + 1) b' h hb' *
                    layerMat (weightEquiv.symm v) i.1 (Nat.lt_of_lt_of_le h hb') *
                    layerProd (weightEquiv.symm w) 0 i.1 (Nat.zero_le _)
                      (Nat.le_of_succ_le (Nat.lt_of_lt_of_le h hb')))) j k
              else 0 := by
      simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        weightEquiv_symm_apply, Finset.sum_add_distrib]
      congr 1
      · rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [layerMat_apply, weightEquiv_symm_apply, mul_comm]
      · simp_rw [ih hb', Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with hi
        · rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [layerMat_apply, weightEquiv_symm_apply]
        · simp
    rw [hstep]
    have hsplit :
        (∑ i : Fin (H + 1),
          if h : i.1 < b' + 1 then
            (layerProd (weightEquiv.symm w) (i.1 + 1) (b' + 1) h hb *
              layerMat (weightEquiv.symm v) i.1 (Nat.lt_of_lt_of_le h hb) *
              layerProd (weightEquiv.symm w) 0 i.1 (Nat.zero_le _)
                (Nat.le_of_succ_le (Nat.lt_of_lt_of_le h hb))) j k
          else 0) =
        (layerProd (weightEquiv.symm w) (b' + 1) (b' + 1) (Nat.lt_succ_self b') hb *
            layerMat (weightEquiv.symm v) b' hb *
            layerProd (weightEquiv.symm w) 0 b' (Nat.zero_le _) (Nat.le_of_succ_le hb)) j k +
          ∑ i : Fin (H + 1),
            if h : i.1 < b' then
              (layerProd (weightEquiv.symm w) (i.1 + 1) (b' + 1) (Nat.lt_succ_of_lt h) hb *
                layerMat (weightEquiv.symm v) i.1 (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt h) hb) *
                layerProd (weightEquiv.symm w) 0 i.1 (Nat.zero_le _)
                  (Nat.le_of_succ_le (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt h) hb))) j k
            else 0 := by
      have hterm : ∀ i : Fin (H + 1),
          (if h : i.1 < b' + 1 then
            (layerProd (weightEquiv.symm w) (i.1 + 1) (b' + 1) h hb *
              layerMat (weightEquiv.symm v) i.1 (Nat.lt_of_lt_of_le h hb) *
              layerProd (weightEquiv.symm w) 0 i.1 (Nat.zero_le _)
                (Nat.le_of_succ_le (Nat.lt_of_lt_of_le h hb))) j k
          else 0) =
          (if i = ⟨b', hb⟩ then
            (layerProd (weightEquiv.symm w) (b' + 1) (b' + 1) (Nat.lt_succ_self b') hb *
              layerMat (weightEquiv.symm v) b' hb *
              layerProd (weightEquiv.symm w) 0 b' (Nat.zero_le _) (Nat.le_of_succ_le hb)) j k
          else 0) +
          (if h : i.1 < b' then
            (layerProd (weightEquiv.symm w) (i.1 + 1) (b' + 1) (Nat.lt_succ_of_lt h) hb *
              layerMat (weightEquiv.symm v) i.1 (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt h) hb) *
              layerProd (weightEquiv.symm w) 0 i.1 (Nat.zero_le _)
                (Nat.le_of_succ_le (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt h) hb))) j k
          else 0) := by
        intro i
        by_cases hi_eq : i = ⟨b', hb⟩
        · subst hi_eq; simp
        · have hne : i.1 ≠ b' := fun h ↦ hi_eq (Fin.ext h)
          split_ifs with h1 h2 <;> simp_all <;> omega
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsplit]
    congr 1
    · rw [layerProd_self, Matrix.one_mul]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi'
      · rw [layerProd_succ _ hi' hb]
        simp only [Nat.succ_eq_add_one, Matrix.mul_assoc]
      · rfl

private lemma hasFDerivAt_layerProd {H : ℕ} {d : Fin (H + 2) → ℕ}
    (w : WeightIdx d → 𝕜) (a b : ℕ) (ha : a ≤ b) (hb : b ≤ H + 1)
    (j : Fin (d ⟨b, Nat.lt_succ_of_le hb⟩))
    (k : Fin (d ⟨a, Nat.lt_succ_of_le (ha.trans hb)⟩)) :
    HasFDerivAt (fun w' ↦ layerProd (weightEquiv.symm w') a b ha hb j k)
      (layerProdFDeriv w a b ha hb j k) w := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.le_zero.mp ha
    rw [layerProdFDeriv, dite_eq_left rfl]
    simpa [layerProd_self] using hasFDerivAt_const ((1 : Matrix _ _ 𝕜) j k) w
  | succ b' ih =>
    obtain rfl | hab := ha.eq_or_lt
    · rw [layerProdFDeriv, dite_eq_left rfl]
      simpa [layerProd_self] using hasFDerivAt_const ((1 : Matrix _ _ 𝕜) j k) w
    · have hle : a ≤ b' := Nat.le_of_lt_succ hab
      have hb' : b' ≤ H + 1 := Nat.le_of_succ_le hb
      rw [layerProdFDeriv, dite_eq_right (by omega)]
      have hfun : (fun w' ↦ layerProd (weightEquiv.symm w') a (b' + 1) ha hb j k) =
          fun w' ↦ ∑ r : Fin (d ⟨b', Nat.lt_succ_of_le hb'⟩),
            (w' (⟨⟨b', hb⟩, j, r⟩ : WeightIdx d) : 𝕜) *
              layerProd (weightEquiv.symm w') a b' hle hb' r k := by
        ext w'
        rw [layerProd_succ (R := 𝕜) (weightEquiv.symm w') hle hb, Matrix.mul_apply]
        rfl
      rw [hfun]
      refine HasFDerivAt.fun_sum fun r _ ↦ ?_
      have h1 := hasFDerivAt_apply (𝕜 := 𝕜) (⟨⟨b', hb⟩, j, r⟩ : WeightIdx d) w
      exact (h1.mul (ih hle hb' r k)).congr_fderiv (by ext v; simp [add_comm, mul_comm])

private lemma layerProdFDeriv_totalWeightMatrix_eq {H : ℕ} {d : Fin (H + 2) → ℕ}
    (w v : WeightIdx d → 𝕜) (j : Fin (d (Fin.last (H + 1)))) (k : Fin (d 0)) :
    layerProdFDeriv w 0 (H + 1) (Nat.zero_le _) le_rfl j k v =
      totalWeightDeriv (weightEquiv.symm w) (weightEquiv.symm v) j k := by
  rw [layerProdFDeriv_zero_apply w v (H + 1) le_rfl j k, totalWeightDeriv_def, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dite_eq_left i.2]
  rfl

private lemma totalWeightDeriv_eq_sum_single {H : ℕ} {d : Fin (H + 2) → ℕ}
    (w v : WeightIdx d → 𝕜) (j : Fin (d (Fin.last (H + 1)))) (k : Fin (d 0)) :
    totalWeightDeriv (weightEquiv.symm w) (weightEquiv.symm v) j k =
      ∑ e : WeightIdx d,
        totalWeightDeriv (weightEquiv.symm w) (weightEquiv.symm (Pi.single e (1 : 𝕜))) j k *
          v e := by
  classical
  have hv : weightEquiv.symm v = fun i ↦ ∑ e : WeightIdx d,
      (v e • weightEquiv.symm (Pi.single e (1 : 𝕜))) i := by
    ext i r s
    simp only [weightEquiv_symm_apply, Matrix.sum_apply]
    rw [Finset.sum_eq_single ⟨i, r, s⟩]
    · simp
    · intro e _ he; simp [Pi.single_eq_of_ne (Ne.symm he)]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hv, totalWeightDeriv_sum (V := fun e ↦ v e • weightEquiv.symm (Pi.single e (1 : 𝕜)))]
  simp_rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Pi.smul_def, totalWeightDeriv_smul (V := weightEquiv.symm (Pi.single e (1 : 𝕜))),
    Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- Fréchet derivative of each entry `(j, k)` of `totalWeightMatrix`. -/
theorem hasFDerivAt_totalWeightMatrix_entry {H : ℕ} {d : Fin (H + 2) → ℕ}
    (w : WeightIdx d → 𝕜) (j : Fin (d (Fin.last (H + 1)))) (k : Fin (d 0)) :
    HasFDerivAt (fun w' ↦ totalWeightMatrix (weightEquiv.symm w') j k)
      (∑ e : WeightIdx d,
        totalWeightDeriv (weightEquiv.symm w) (weightEquiv.symm (Pi.single e (1 : 𝕜))) j k •
          ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ ↦ 𝕜) e) w := by
  refine (hasFDerivAt_layerProd w 0 (H + 1) (Nat.zero_le _) le_rfl j k).congr_fderiv ?_
  ext v
  rw [layerProdFDeriv_totalWeightMatrix_eq, totalWeightDeriv_eq_sum_single]
  simp

end LayerFDeriv

end WeightArchitecture

section LossAndGradient

/-- Unregularized mean-squared-error loss `L(W) = (1/2) ∑_{j,k} (W X - Y)_{j,k}^2`. -/
def unregLoss {R : Type*} [Field R] {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) R)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R) (W : WeightTuple R H d) : R :=
  (1 / 2 : R) * ∑ j : Fin (d (Fin.last (H + 1))), ∑ k : Fin m,
    ((totalWeightMatrix W * X - Y) j k) ^ 2

theorem unregLoss_def {R : Type*} [Field R] {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) R)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R) (W : WeightTuple R H d) :
    unregLoss X Y W = (1 / 2 : R) * ∑ j : Fin (d (Fin.last (H + 1))), ∑ k : Fin m,
      ((totalWeightMatrix W * X - Y) j k) ^ 2 := rfl

/-- Over `ℝ`, `unregLoss` equals `(1/2) ∑_k ‖W x_k - y_k‖_2^2` in `EuclideanSpace ℝ`. -/
theorem unregLoss_eq_sum_euclideanNormSq {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) ℝ)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) ℝ) (W : WeightTuple ℝ H d) :
    unregLoss X Y W = (1 / 2 : ℝ) * ∑ k : Fin m,
      ‖WithLp.toLp 2 (fun j ↦ (totalWeightMatrix W * X) j k - Y j k)‖ ^ 2 := by
  rw [unregLoss_def, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

/-- Literal regularized loss (`eq:regLoss`): `L(W) + (1/2) ∑_{i,j,k} (Λ_i_{j,k} W_i_{j,k})^2`. -/
def literalRegLoss {R : Type*} [Field R] {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) R)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R) (Λ W : WeightTuple R H d) : R :=
  unregLoss X Y W + (1 / 2 : R) * ∑ i : Fin (H + 1),
    ∑ j : Fin (d i.succ), ∑ k : Fin (d i.castSucc), (Λ i j k * W i j k) ^ 2

theorem literalRegLoss_def {R : Type*} [Field R] {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) R)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R) (Λ W : WeightTuple R H d) :
    literalRegLoss X Y Λ W = unregLoss X Y W + (1 / 2 : R) * ∑ i : Fin (H + 1),
      ∑ j : Fin (d i.succ), ∑ k : Fin (d i.castSucc), (Λ i j k * W i j k) ^ 2 := rfl

/-- Weighted quadratic regularized loss `L(W) + (1/2) ∑_{i,j,k} Λ_i_{j,k} W_i_{j,k}^2`, whose
gradient equals `gradLoss` (`eq:gradLoss`). -/
def quadraticRegLoss {R : Type*} [Field R] {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) R)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R) (Λ W : WeightTuple R H d) : R :=
  unregLoss X Y W + (1 / 2 : R) * ∑ i : Fin (H + 1),
    ∑ j : Fin (d i.succ), ∑ k : Fin (d i.castSucc), Λ i j k * (W i j k) ^ 2

theorem quadraticRegLoss_def {R : Type*} [Field R] {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) R)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R) (Λ W : WeightTuple R H d) :
    quadraticRegLoss X Y Λ W = unregLoss X Y W + (1 / 2 : R) * ∑ i : Fin (H + 1),
      ∑ j : Fin (d i.succ), ∑ k : Fin (d i.castSucc), Λ i j k * (W i j k) ^ 2 := rfl

theorem literalRegLoss_eq_quadraticRegLoss {R : Type*} [Field R] {H m : ℕ}
    {d : Fin (H + 2) → ℕ} (X : Matrix (Fin (d 0)) (Fin m) R)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R) (Λ W : WeightTuple R H d) :
    literalRegLoss X Y Λ W = quadraticRegLoss X Y (fun i ↦ Λ i ⊙ Λ i) W := by
  rw [literalRegLoss_def, quadraticRegLoss_def]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.hadamard_apply]; ring

/-- Gradient matrix equation `eq:gradLoss` for layer `i`:
`U_iᵀ (W X Xᵀ - Y Xᵀ) V_iᵀ + Λ_i ⊙ W_i`. -/
def gradLoss {R : Type*} [CommRing R] {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) R)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R)
    (Λ W : WeightTuple R H d) (i : Fin (H + 1)) :
    Matrix (Fin (d i.succ)) (Fin (d i.castSucc)) R :=
  (suffixProd W i)ᵀ * (totalWeightMatrix W * X * Xᵀ - Y * Xᵀ) * (prefixProd W i)ᵀ +
    Λ i ⊙ W i

theorem gradLoss_def {R : Type*} [CommRing R] {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) R)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R)
    (Λ W : WeightTuple R H d) (i : Fin (H + 1)) :
    gradLoss X Y Λ W i =
      (suffixProd W i)ᵀ * (totalWeightMatrix W * X * Xᵀ - Y * Xᵀ) * (prefixProd W i)ᵀ +
        Λ i ⊙ W i := rfl

/-- Outer-product sum formulation of `gradLoss` matching `∑ k, x_k x_kᵀ` and `∑ k, y_k x_kᵀ`. -/
theorem gradLoss_eq_sum_outer {R : Type*} [CommRing R] {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) R)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R)
    (Λ W : WeightTuple R H d) (i : Fin (H + 1)) :
    gradLoss X Y Λ W i =
      (suffixProd W i)ᵀ *
        (totalWeightMatrix W * (∑ k : Fin m, Matrix.of fun a b ↦ X a k * X b k) -
          ∑ k : Fin m, Matrix.of fun a b ↦ Y a k * X b k) * (prefixProd W i)ᵀ +
        Λ i ⊙ W i := by
  rw [gradLoss_def]
  have hX : X * Xᵀ = ∑ k : Fin m, Matrix.of fun a b ↦ X a k * X b k := by
    ext a b; simp [Matrix.mul_apply, Matrix.sum_apply]
  have hY : Y * Xᵀ = ∑ k : Fin m, Matrix.of fun a b ↦ Y a k * X b k := by
    ext a b; simp [Matrix.mul_apply, Matrix.sum_apply]
  rw [Matrix.mul_assoc (totalWeightMatrix W), hX, hY]

/-- Ring homomorphism compatibility for `gradLoss`. -/
theorem map_gradLoss {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {H m : ℕ} {d : Fin (H + 2) → ℕ} (X : Matrix (Fin (d 0)) (Fin m) R)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R)
    (Λ W : WeightTuple R H d) (i : Fin (H + 1)) :
    (gradLoss X Y Λ W i).map φ =
      gradLoss (X.map φ) (Y.map φ) (fun k ↦ (Λ k).map φ) (fun k ↦ (W k).map φ) i := by
  ext j k
  rw [gradLoss_def, gradLoss_def, Matrix.map_apply, Matrix.add_apply, Matrix.add_apply,
    Matrix.hadamard_apply, Matrix.hadamard_apply]
  simp only [map_add, map_mul, Matrix.map_apply]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, map_sum, map_sub,
    map_mul, ← Matrix.map_apply (f := φ), map_suffixProd, map_totalWeightMatrix, map_prefixProd]

/-- When `1 ≤ H`, the origin `W = 0` is always a zero of `gradLoss`. -/
theorem gradLoss_zero_eq_zero_of_one_le {R : Type*} [CommRing R] {H m : ℕ} (hH : 1 ≤ H)
    {d : Fin (H + 2) → ℕ} (X : Matrix (Fin (d 0)) (Fin m) R)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R)
    (Λ : WeightTuple R H d) (i : Fin (H + 1)) :
    gradLoss X Y Λ (0 : WeightTuple R H d) i = 0 := by
  rw [gradLoss_def]
  have h0 : Λ i ⊙ (0 : WeightTuple R H d) i = 0 := by ext; simp
  rw [h0, add_zero]
  by_cases hi : i.1 = 0
  · have hlt : i.1 + 1 < H + 1 := by omega
    have hU : suffixProd (0 : WeightTuple R H d) i = 0 :=
      layerProd_zero_eq_zero_of_lt hlt le_rfl
    rw [hU, Matrix.transpose_zero, Matrix.zero_mul, Matrix.zero_mul]
  · have hpos : 0 < i.1 := Nat.pos_of_ne_zero hi
    have hP : prefixProd (0 : WeightTuple R H d) i = 0 :=
      layerProd_zero_eq_zero_of_lt hpos i.2.le
    rw [hP, Matrix.transpose_zero, Matrix.mul_zero]

section Differentiability

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

private lemma sum_mul_triple_eq {R p q r s : Type*} [CommSemiring R]
    [Fintype p] [Fintype q] [Fintype r] [Fintype s]
    (A : Matrix p q R) (B : Matrix q r R) (C : Matrix r s R) (D : Matrix p s R) :
    ∑ j : p, ∑ k : s, D j k * (A * B * C) j k =
      ∑ a : q, ∑ b : r, (Aᵀ * D * Cᵀ) a b * B a b := by
  have hL : (∑ j : p, ∑ k : s, D j k * (A * B * C) j k) =
      ∑ jk : p × s, ∑ ab : q × r, D jk.1 jk.2 * A jk.1 ab.1 * C ab.2 jk.2 * B ab.1 ab.2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hR : (∑ a : q, ∑ b : r, (Aᵀ * D * Cᵀ) a b * B a b) =
      ∑ ab : q × r, ∑ jk : p × s, D jk.1 jk.2 * A jk.1 ab.1 * C ab.2 jk.2 * B ab.1 ab.2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hL, hR, Finset.sum_comm]

private lemma unreg_directional_identity {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) 𝕜)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) 𝕜) (w v : WeightIdx d → 𝕜) :
    (1 / 2 : 𝕜) * ∑ j : Fin (d (Fin.last (H + 1))), ∑ k : Fin m,
      ((totalWeightMatrix (weightEquiv.symm w) * X - Y) j k *
          (∑ s : Fin (d 0), totalWeightDeriv (weightEquiv.symm w) (weightEquiv.symm v) j s *
            X s k) +
        (totalWeightMatrix (weightEquiv.symm w) * X - Y) j k *
          (∑ s : Fin (d 0), totalWeightDeriv (weightEquiv.symm w) (weightEquiv.symm v) j s *
            X s k)) =
      ∑ e : WeightIdx d, gradLoss X Y 0 (weightEquiv.symm w) e.1 e.2.1 e.2.2 * v e := by
  set W := weightEquiv.symm w
  set V := weightEquiv.symm v
  set R := totalWeightMatrix W * X - Y
  have hhalf : ∀ z : 𝕜, (1 / 2 : 𝕜) * (z + z) = z := fun z ↦ by
    calc (1 / 2 : 𝕜) * (z + z) = ((1 / 2 : 𝕜) * 2) * z := by ring
      _ = z := by rw [one_div_mul_cancel two_ne_zero, one_mul]
  have hhalf' : ∀ j k, (1 / 2 : 𝕜) *
      (R j k * (∑ s : Fin (d 0), totalWeightDeriv W V j s * X s k) +
       R j k * (∑ s : Fin (d 0), totalWeightDeriv W V j s * X s k)) =
      R j k * (∑ s : Fin (d 0), totalWeightDeriv W V j s * X s k) := fun j k ↦ hhalf _
  have hstep1 :
      (1 / 2 : 𝕜) * ∑ j : Fin (d (Fin.last (H + 1))), ∑ k : Fin m,
        (R j k * (∑ s : Fin (d 0), totalWeightDeriv W V j s * X s k) +
         R j k * (∑ s : Fin (d 0), totalWeightDeriv W V j s * X s k)) =
      ∑ j : Fin (d (Fin.last (H + 1))), ∑ k : Fin m,
        R j k * (totalWeightDeriv W V * X) j k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hhalf' j k, Matrix.mul_apply]
  rw [hstep1]
  simp_rw [totalWeightDeriv_def, Matrix.sum_mul, Matrix.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have hassoc : suffixProd W i * V i * prefixProd W i * X =
      suffixProd W i * V i * (prefixProd W i * X) :=
    Matrix.mul_assoc _ _ _
  rw [Finset.sum_comm, hassoc, sum_mul_triple_eq (suffixProd W i) (V i) (prefixProd W i * X) R]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp [gradLoss_def, R, Matrix.sub_mul, Matrix.transpose_mul, Matrix.mul_assoc, V]

/-- Fréchet derivative of the unregularized loss `unregLoss`. -/
theorem hasFDerivAt_unregLoss {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) 𝕜)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) 𝕜) (w : WeightIdx d → 𝕜) :
    HasFDerivAt (fun w' ↦ unregLoss X Y (weightEquiv.symm w'))
      (∑ e : WeightIdx d, gradLoss X Y 0 (weightEquiv.symm w) e.1 e.2.1 e.2.2 •
        ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ ↦ 𝕜) e) w := by
  have hfun : (fun w' ↦ unregLoss X Y (weightEquiv.symm w')) =
      fun w' ↦ (1 / 2 : 𝕜) * ∑ j : Fin (d (Fin.last (H + 1))), ∑ k : Fin m,
        ((∑ s : Fin (d 0), totalWeightMatrix (weightEquiv.symm w') j s * X s k - Y j k) *
          (∑ s : Fin (d 0), totalWeightMatrix (weightEquiv.symm w') j s * X s k - Y j k)) := by
    ext w'; rw [unregLoss_def]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Matrix.mul_apply, sq]
  rw [hfun]
  have hlin : ∀ (j : Fin (d (Fin.last (H + 1)))) (k : Fin m), HasFDerivAt
      (fun w' ↦ ∑ s : Fin (d 0), totalWeightMatrix (weightEquiv.symm w') j s * X s k - Y j k)
      (∑ s : Fin (d 0), X s k •
        (∑ e : WeightIdx d,
          totalWeightDeriv (weightEquiv.symm w) (weightEquiv.symm (Pi.single e (1 : 𝕜))) j s •
            ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ ↦ 𝕜) e)) w := by
    intro j k
    refine (HasFDerivAt.fun_sum fun s _ ↦ ?_).sub_const (Y j k)
    exact ((hasFDerivAt_totalWeightMatrix_entry w j s).mul_const (X s k)).congr_fderiv
      (by ext v; simp [mul_comm])
  have hmain : HasFDerivAt
      (fun w' ↦ (1 / 2 : 𝕜) * ∑ j : Fin (d (Fin.last (H + 1))), ∑ k : Fin m,
        ((∑ s : Fin (d 0), totalWeightMatrix (weightEquiv.symm w') j s * X s k - Y j k) *
          (∑ s : Fin (d 0), totalWeightMatrix (weightEquiv.symm w') j s * X s k - Y j k)))
      ((1 / 2 : 𝕜) • ∑ j : Fin (d (Fin.last (H + 1))), ∑ k : Fin m,
        ((∑ s : Fin (d 0), totalWeightMatrix (weightEquiv.symm w) j s * X s k - Y j k) •
          (∑ s : Fin (d 0), X s k •
            (∑ e : WeightIdx d,
              totalWeightDeriv (weightEquiv.symm w) (weightEquiv.symm (Pi.single e (1 : 𝕜))) j s •
                ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ ↦ 𝕜) e)) +
        (∑ s : Fin (d 0), totalWeightMatrix (weightEquiv.symm w) j s * X s k - Y j k) •
          (∑ s : Fin (d 0), X s k •
            (∑ e : WeightIdx d,
              totalWeightDeriv (weightEquiv.symm w) (weightEquiv.symm (Pi.single e (1 : 𝕜))) j s •
                ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ ↦ 𝕜) e)))) w :=
    (HasFDerivAt.fun_sum fun j _ ↦
      HasFDerivAt.fun_sum fun k _ ↦ (hlin j k).mul (hlin j k)).const_mul (1 / 2 : 𝕜)
  refine hmain.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  simp_rw [← totalWeightDeriv_eq_sum_single (𝕜 := 𝕜) w v, mul_comm (X _ _), ← Matrix.mul_apply,
    ← Matrix.sub_apply]
  exact unreg_directional_identity X Y w v

theorem fderiv_unregLoss_apply {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) 𝕜)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) 𝕜) (w v : WeightIdx d → 𝕜) :
    fderiv 𝕜 (fun w' ↦ unregLoss X Y (weightEquiv.symm w')) w v =
      ∑ e : WeightIdx d, gradLoss X Y 0 (weightEquiv.symm w) e.1 e.2.1 e.2.2 * v e := by
  rw [(hasFDerivAt_unregLoss X Y w).fderiv]; simp

/-- Fréchet derivative of `quadraticRegLoss`, matching `eq:gradLoss`. -/
theorem hasFDerivAt_quadraticRegLoss {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) 𝕜)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) 𝕜)
    (Λ : WeightTuple 𝕜 H d) (w : WeightIdx d → 𝕜) :
    HasFDerivAt (fun w' ↦ quadraticRegLoss X Y Λ (weightEquiv.symm w'))
      (∑ e : WeightIdx d, gradLoss X Y Λ (weightEquiv.symm w) e.1 e.2.1 e.2.2 •
        ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ ↦ 𝕜) e) w := by
  have hfun : (fun w' ↦ quadraticRegLoss X Y Λ (weightEquiv.symm w')) =
      fun w' ↦ unregLoss X Y (weightEquiv.symm w') +
        (1 / 2 : 𝕜) * ∑ e : WeightIdx d, Λ e.1 e.2.1 e.2.2 * (w' e * w' e) := by
    ext w'; rw [quadraticRegLoss_def, Fintype.sum_sigma]; congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by simp [sq]
  rw [hfun]
  have hsum : HasFDerivAt
      (fun w' : WeightIdx d → 𝕜 ↦ ∑ e : WeightIdx d, Λ e.1 e.2.1 e.2.2 * (w' e * w' e))
      (∑ e : WeightIdx d, Λ e.1 e.2.1 e.2.2 •
        (w e • ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ ↦ 𝕜) e +
          w e • ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ ↦ 𝕜) e)) w :=
    HasFDerivAt.fun_sum fun e _ ↦
      ((hasFDerivAt_apply e w).mul (hasFDerivAt_apply e w)).const_mul (Λ e.1 e.2.1 e.2.2)
  have hreg : HasFDerivAt
      (fun w' : WeightIdx d → 𝕜 ↦
        (1 / 2 : 𝕜) * ∑ e : WeightIdx d, Λ e.1 e.2.1 e.2.2 * (w' e * w' e))
      (∑ e : WeightIdx d, (Λ e.1 e.2.1 e.2.2 * w e) •
        ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ ↦ 𝕜) e) w := by
    refine (hsum.const_mul (1 / 2 : 𝕜)).congr_fderiv ?_
    ext v
    simp only [smul_apply, sum_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    calc (1 / 2 : 𝕜) * (Λ e.1 e.2.1 e.2.2 * (w e * v e + w e * v e))
        = ((1 / 2 : 𝕜) * 2) * (Λ e.1 e.2.1 e.2.2 * w e * v e) := by ring
      _ = Λ e.1 e.2.1 e.2.2 * w e * v e := by rw [one_div_mul_cancel two_ne_zero, one_mul]
  refine ((hasFDerivAt_unregLoss X Y w).add hreg).congr_fderiv ?_
  ext v
  simp [gradLoss_def, Matrix.hadamard_apply, add_mul, Finset.sum_add_distrib]

theorem hasFDerivAt_quadraticRegLoss_toLinearMap [CompleteSpace 𝕜]
    {H m : ℕ} {d : Fin (H + 2) → ℕ} (X : Matrix (Fin (d 0)) (Fin m) 𝕜)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) 𝕜)
    (Λ : WeightTuple 𝕜 H d) (w : WeightIdx d → 𝕜) :
    HasFDerivAt (fun w' ↦ quadraticRegLoss X Y Λ (weightEquiv.symm w'))
      (LinearMap.toContinuousLinearMap
        (∑ e : WeightIdx d, gradLoss X Y Λ (weightEquiv.symm w) e.1 e.2.1 e.2.2 •
          LinearMap.proj (R := 𝕜) (φ := fun _ : WeightIdx d ↦ 𝕜) e)) w :=
  (hasFDerivAt_quadraticRegLoss X Y Λ w).congr_fderiv (by ext v; simp)

theorem fderiv_quadraticRegLoss_apply {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) 𝕜)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) 𝕜)
    (Λ : WeightTuple 𝕜 H d) (w v : WeightIdx d → 𝕜) :
    fderiv 𝕜 (fun w' ↦ quadraticRegLoss X Y Λ (weightEquiv.symm w')) w v =
      ∑ e : WeightIdx d, gradLoss X Y Λ (weightEquiv.symm w) e.1 e.2.1 e.2.2 * v e := by
  rw [(hasFDerivAt_quadraticRegLoss X Y Λ w).fderiv]; simp

/-- Fréchet derivative of the literal `eq:regLoss` uses `(Λ_i ⊙ Λ_i) ⊙ W_i`. -/
theorem hasFDerivAt_literalRegLoss {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) 𝕜)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) 𝕜)
    (Λ : WeightTuple 𝕜 H d) (w : WeightIdx d → 𝕜) :
    HasFDerivAt (fun w' ↦ literalRegLoss X Y Λ (weightEquiv.symm w'))
      (∑ e : WeightIdx d,
        gradLoss X Y (fun i ↦ Λ i ⊙ Λ i) (weightEquiv.symm w) e.1 e.2.1 e.2.2 •
          ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ ↦ 𝕜) e) w := by
  have hfun : (fun w' ↦ literalRegLoss X Y Λ (weightEquiv.symm w')) =
      fun w' ↦ quadraticRegLoss X Y (fun i ↦ Λ i ⊙ Λ i) (weightEquiv.symm w') := by
    ext w'; exact literalRegLoss_eq_quadraticRegLoss X Y Λ (weightEquiv.symm w')
  rw [hfun]
  exact hasFDerivAt_quadraticRegLoss X Y (fun i ↦ Λ i ⊙ Λ i) w

theorem fderiv_literalRegLoss_apply {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) 𝕜)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) 𝕜)
    (Λ : WeightTuple 𝕜 H d) (w v : WeightIdx d → 𝕜) :
    fderiv 𝕜 (fun w' ↦ literalRegLoss X Y Λ (weightEquiv.symm w')) w v =
      ∑ e : WeightIdx d,
        gradLoss X Y (fun i ↦ Λ i ⊙ Λ i) (weightEquiv.symm w) e.1 e.2.1 e.2.2 * v e := by
  rw [(hasFDerivAt_literalRegLoss X Y Λ w).fderiv]; simp

end Differentiability

end LossAndGradient

section GradientPolynomials

/-- Universal weight tuple of indeterminates `MvPolynomial.X ⟨i, j, k⟩`. -/
noncomputable def weightVar (R : Type*) [CommSemiring R] {H : ℕ} (d : Fin (H + 2) → ℕ) :
    WeightTuple (MvPolynomial (WeightIdx d) R) H d :=
  fun i j k ↦ MvPolynomial.X ⟨i, j, k⟩

@[simp]
theorem weightVar_apply (R : Type*) [CommSemiring R] {H : ℕ} (d : Fin (H + 2) → ℕ)
    (i : Fin (H + 1)) (j : Fin (d i.succ)) (k : Fin (d i.castSucc)) :
    weightVar R d i j k = MvPolynomial.X ⟨i, j, k⟩ := rfl

/-- Unregularized polynomial part `F(W)` of the gradient equations, independent of `Λ`. -/
noncomputable def gradLossBasePoly {R : Type*} [CommRing R] {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) R)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R)
    (e : WeightIdx d) : MvPolynomial (WeightIdx d) R :=
  ((suffixProd (weightVar R d) e.1)ᵀ *
      (totalWeightMatrix (weightVar R d) * X.map (MvPolynomial.C (σ := WeightIdx d)) *
          (X.map (MvPolynomial.C (σ := WeightIdx d)))ᵀ -
        Y.map (MvPolynomial.C (σ := WeightIdx d)) *
          (X.map (MvPolynomial.C (σ := WeightIdx d)))ᵀ) *
      (prefixProd (weightVar R d) e.1)ᵀ)
    e.2.1 e.2.2

theorem gradLossBasePoly_def {R : Type*} [CommRing R] {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) R)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R) (e : WeightIdx d) :
    gradLossBasePoly X Y e =
      gradLoss (X.map (MvPolynomial.C (σ := WeightIdx d)))
        (Y.map (MvPolynomial.C (σ := WeightIdx d))) 0 (weightVar R d) e.1 e.2.1 e.2.2 := by
  simp [gradLossBasePoly, gradLoss_def]

/-- Full gradient polynomial `gradLossBasePoly X Y e + C (Λ e.1 e.2.1 e.2.2) * X e`. -/
noncomputable def gradLossPoly {R : Type*} [CommRing R] {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) R)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R)
    (Λ : WeightTuple R H d) (e : WeightIdx d) : MvPolynomial (WeightIdx d) R :=
  gradLossBasePoly X Y e + MvPolynomial.C (Λ e.1 e.2.1 e.2.2) * MvPolynomial.X e

theorem gradLossPoly_def {R : Type*} [CommRing R] {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) R)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R)
    (Λ : WeightTuple R H d) (e : WeightIdx d) :
    gradLossPoly X Y Λ e =
      gradLossBasePoly X Y e + MvPolynomial.C (Λ e.1 e.2.1 e.2.2) * MvPolynomial.X e := rfl

private lemma map_eval_weightVar {R : Type*} [CommSemiring R] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (w : WeightIdx d → R) :
    (fun i ↦ (weightVar R d i).map (MvPolynomial.eval w)) = weightEquiv.symm w := by
  ext i j k; simp

theorem eval_gradLossBasePoly {R : Type*} [CommRing R] {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) R)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R)
    (w : WeightIdx d → R) (e : WeightIdx d) :
    MvPolynomial.eval w (gradLossBasePoly X Y e) =
      gradLoss X Y 0 (weightEquiv.symm w) e.1 e.2.1 e.2.2 := by
  rw [gradLossBasePoly_def]
  have h := congr_fun (congr_fun (map_gradLoss (MvPolynomial.eval w)
    (X.map (MvPolynomial.C (σ := WeightIdx d))) (Y.map (MvPolynomial.C (σ := WeightIdx d)))
    0 (weightVar R d) e.1) e.2.1) e.2.2
  simp only [Matrix.map_apply] at h
  rw [h, map_eval_weightVar]
  congr 2 <;> ext i j <;> simp

theorem eval_gradLossPoly {R : Type*} [CommRing R] {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) R)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R)
    (Λ : WeightTuple R H d) (w : WeightIdx d → R) (e : WeightIdx d) :
    MvPolynomial.eval w (gradLossPoly X Y Λ e) =
      gradLoss X Y Λ (weightEquiv.symm w) e.1 e.2.1 e.2.2 := by
  rw [gradLossPoly_def, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    eval_gradLossBasePoly, gradLoss_def, gradLoss_def]
  simp

theorem eval_zero_gradLossPoly_of_one_le {R : Type*} [CommRing R] {H m : ℕ} (hH : 1 ≤ H)
    {d : Fin (H + 2) → ℕ} (X : Matrix (Fin (d 0)) (Fin m) R)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R)
    (Λ : WeightTuple R H d) (e : WeightIdx d) :
    MvPolynomial.eval 0 (gradLossPoly X Y Λ e) = 0 := by
  rw [eval_gradLossPoly, weightEquiv_symm_zero, gradLoss_zero_eq_zero_of_one_le hH]; rfl

theorem map_gradLossBasePoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {H m : ℕ} {d : Fin (H + 2) → ℕ} (X : Matrix (Fin (d 0)) (Fin m) R)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R) (e : WeightIdx d) :
    MvPolynomial.map φ (gradLossBasePoly X Y e) = gradLossBasePoly (X.map φ) (Y.map φ) e := by
  rw [gradLossBasePoly_def, gradLossBasePoly_def]
  have h := congr_fun (congr_fun (map_gradLoss (MvPolynomial.map φ)
    (X.map (MvPolynomial.C (σ := WeightIdx d))) (Y.map (MvPolynomial.C (σ := WeightIdx d)))
    0 (weightVar R d) e.1) e.2.1) e.2.2
  simp only [Matrix.map_apply] at h
  rw [h]
  congr 2 <;> ext i j <;> simp

theorem map_gradLossPoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {H m : ℕ} {d : Fin (H + 2) → ℕ} (X : Matrix (Fin (d 0)) (Fin m) R)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R)
    (Λ : WeightTuple R H d) (e : WeightIdx d) :
    MvPolynomial.map φ (gradLossPoly X Y Λ e) =
      gradLossPoly (X.map φ) (Y.map φ) (fun i ↦ (Λ i).map φ) e := by
  rw [gradLossPoly_def, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
    map_gradLossBasePoly, gradLossPoly_def]
  rfl

private lemma totalDegree_matrix_mul_le {R σ p q r : Type*} [CommSemiring R]
    [Fintype q] (A : Matrix p q (MvPolynomial σ R)) (B : Matrix q r (MvPolynomial σ R))
    {da db : ℕ} (hA : ∀ i j, (A i j).totalDegree ≤ da)
    (hB : ∀ i j, (B i j).totalDegree ≤ db) (i : p) (k : r) :
    ((A * B) i k).totalDegree ≤ da + db := by
  rw [Matrix.mul_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦ ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hA i j) (hB j k))

private lemma totalDegree_X_le_one {R σ : Type*} [CommSemiring R] (x : σ) :
    (MvPolynomial.X x : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans_eq (by simp)

theorem totalDegree_layerProd_weightVar_le {R : Type*} [CommSemiring R] {H : ℕ}
    {d : Fin (H + 2) → ℕ} (a b : ℕ) (ha : a ≤ b) (hb : b ≤ H + 1)
    (j : Fin (d ⟨b, Nat.lt_succ_of_le hb⟩))
    (k : Fin (d ⟨a, Nat.lt_succ_of_le (ha.trans hb)⟩)) :
    (layerProd (weightVar R d) a b ha hb j k).totalDegree ≤ b - a := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.le_zero.mp ha
    simp only [layerProd_self, Matrix.one_apply]
    split_ifs <;> simp
  | succ b' ih =>
    obtain rfl | hab := ha.eq_or_lt
    · simp only [layerProd_self, Matrix.one_apply]
      split_ifs <;> simp
    · have hle : a ≤ b' := Nat.le_of_lt_succ hab
      have hb' : b' ≤ H + 1 := Nat.le_of_succ_le hb
      rw [layerProd_succ _ hle hb]
      refine (totalDegree_matrix_mul_le _ _
        (fun j' r' ↦ totalDegree_X_le_one _) (fun r' k' ↦ ih hle hb' r' k') j k).trans ?_
      omega

theorem totalDegree_gradLossBasePoly_le {R : Type*} [CommRing R] {H m : ℕ}
    {d : Fin (H + 2) → ℕ} (X : Matrix (Fin (d 0)) (Fin m) R)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R) (e : WeightIdx d) :
    (gradLossBasePoly X Y e).totalDegree ≤ 2 * H + 1 := by
  rw [gradLossBasePoly]
  set Xc := X.map (MvPolynomial.C (σ := WeightIdx d))
  set Yc := Y.map (MvPolynomial.C (σ := WeightIdx d))
  have hCX : ∀ a b, (Xc a b).totalDegree ≤ 0 := fun _ _ ↦ by simp [Xc]
  have hCXt : ∀ a b, (Xcᵀ a b).totalDegree ≤ 0 := fun _ _ ↦ by simp [Xc]
  have hCY : ∀ a b, (Yc a b).totalDegree ≤ 0 := fun _ _ ↦ by simp [Yc]
  have hW : ∀ a b, (totalWeightMatrix (weightVar R d) a b).totalDegree ≤ H + 1 := fun a b ↦
    (totalDegree_layerProd_weightVar_le 0 (H + 1) (Nat.zero_le _) le_rfl a b).trans (by omega)
  have hWXX : ∀ a b, ((totalWeightMatrix (weightVar R d) * Xc * Xcᵀ) a b).totalDegree ≤ H + 1 :=
    fun a b ↦ totalDegree_matrix_mul_le _ _
      (fun r s ↦ totalDegree_matrix_mul_le _ _ hW hCX r s) hCXt a b
  have hMid : ∀ a b, ((totalWeightMatrix (weightVar R d) * Xc * Xcᵀ - Yc * Xcᵀ) a b).totalDegree ≤
      H + 1 := by
    intro a b
    rw [Matrix.sub_apply, sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (hWXX a b) ?_)
    rw [MvPolynomial.totalDegree_neg]
    exact (totalDegree_matrix_mul_le _ _ hCY hCXt a b).trans (Nat.zero_le _)
  have hi : e.1.1 ≤ H := Nat.le_of_lt_succ e.1.isLt
  have hU : ∀ a b, ((suffixProd (weightVar R d) e.1)ᵀ a b).totalDegree ≤ H - e.1.1 := fun a b ↦
    (totalDegree_layerProd_weightVar_le (e.1.1 + 1) (H + 1) e.1.2 le_rfl b a).trans (by omega)
  have hP : ∀ a b, ((prefixProd (weightVar R d) e.1)ᵀ a b).totalDegree ≤ e.1.1 := fun a b ↦
    (totalDegree_layerProd_weightVar_le 0 e.1.1 (Nat.zero_le _) e.1.2.le b a).trans (by omega)
  refine (totalDegree_matrix_mul_le _ _
    (fun r s ↦ totalDegree_matrix_mul_le _ _ hU hMid r s) hP e.2.1 e.2.2).trans ?_
  omega

/-- Each gradient polynomial `gradLossPoly X Y Λ e` has total degree at most `2 * H + 1`. -/
theorem totalDegree_gradLossPoly_le {R : Type*} [CommRing R] {H m : ℕ}
    {d : Fin (H + 2) → ℕ} (X : Matrix (Fin (d 0)) (Fin m) R)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R)
    (Λ : WeightTuple R H d) (e : WeightIdx d) :
    (gradLossPoly X Y Λ e).totalDegree ≤ 2 * H + 1 := by
  rw [gradLossPoly_def]
  refine (MvPolynomial.totalDegree_add _ _).trans
    (max_le (totalDegree_gradLossBasePoly_le X Y e) ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (totalDegree_X_le_one e).trans (by omega)

private lemma eval_zero_layerProd_weightVar {R : Type*} [CommRing R] {H : ℕ}
    {d : Fin (H + 2) → ℕ} {a b : ℕ} (hab : a < b) (hb : b ≤ H + 1)
    (j : Fin (d ⟨b, Nat.lt_succ_of_le hb⟩))
    (k : Fin (d ⟨a, Nat.lt_succ_of_le (hab.le.trans hb)⟩)) :
    MvPolynomial.eval 0 (layerProd (weightVar R d) a b hab.le hb j k) = 0 := by
  have hmap := congr_fun (congr_fun
    (map_layerProd (MvPolynomial.eval (0 : WeightIdx d → R)) (weightVar R d) a b hab.le hb) j) k
  simp only [Matrix.map_apply, map_eval_weightVar, weightEquiv_symm_zero,
    layerProd_zero_eq_zero_of_lt hab hb, Matrix.zero_apply] at hmap
  exact hmap

private lemma eval_zero_pderiv_mul_both {R σ : Type*} [CommRing R]
    {p q : MvPolynomial σ R} (hp : MvPolynomial.eval 0 p = 0) (hq : MvPolynomial.eval 0 q = 0)
    (x : σ) : MvPolynomial.eval 0 (MvPolynomial.pderiv x (p * q)) = 0 := by
  rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hp, hq, mul_zero, zero_mul, add_zero]

private lemma eval_zero_pderiv_mul_left {R σ : Type*} [CommRing R]
    {p q : MvPolynomial σ R} (hp : MvPolynomial.eval 0 p = 0)
    (hp' : ∀ x, MvPolynomial.eval 0 (MvPolynomial.pderiv x p) = 0) (x : σ) :
    MvPolynomial.eval 0 (MvPolynomial.pderiv x (p * q)) = 0 := by
  rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hp, hp' x, zero_mul, zero_mul, add_zero]

private lemma eval_zero_pderiv_mul_right {R σ : Type*} [CommRing R]
    {p q : MvPolynomial σ R} (hq : MvPolynomial.eval 0 q = 0)
    (hq' : ∀ x, MvPolynomial.eval 0 (MvPolynomial.pderiv x q) = 0) (x : σ) :
    MvPolynomial.eval 0 (MvPolynomial.pderiv x (p * q)) = 0 := by
  rw [mul_comm]; exact eval_zero_pderiv_mul_left hq hq' x

private lemma eval_zero_pderiv_layerProd_of_two_le {R : Type*} [CommRing R] {H : ℕ}
    {d : Fin (H + 2) → ℕ} {a b : ℕ} (hab : a + 2 ≤ b) (hb : b ≤ H + 1)
    (j : Fin (d ⟨b, Nat.lt_succ_of_le hb⟩))
    (k : Fin (d ⟨a, Nat.lt_succ_of_le ((Nat.le_of_add_right_le hab).trans hb)⟩))
    (x : WeightIdx d) :
    MvPolynomial.eval 0 (MvPolynomial.pderiv x (layerProd (weightVar R d) a b (by omega) hb j k)) =
      0 := by
  cases b with
  | zero => omega
  | succ b' =>
    rw [layerProd_succ _ (by omega) hb, Matrix.mul_apply, map_sum, map_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    refine eval_zero_pderiv_mul_both (by simp [layerMat, weightVar]) ?_ x
    exact eval_zero_layerProd_weightVar (by omega) (Nat.le_of_succ_le hb) r k

/-- For `2 ≤ H`, the Jacobian matrix of `gradLossPoly X Y Λ` at `0` is diagonal with entries
`Λ e.1 e.2.1 e.2.2`. -/
theorem jacobiMatrixAt_gradLossPoly_zero_of_two_le {R : Type*} [CommRing R] {H m : ℕ}
    (hH : 2 ≤ H) {d : Fin (H + 2) → ℕ} (X : Matrix (Fin (d 0)) (Fin m) R)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R) (Λ : WeightTuple R H d) :
    TauCeti.jacobiMatrixAt (gradLossPoly X Y Λ) 0 =
      Matrix.diagonal (fun e ↦ Λ e.1 e.2.1 e.2.2) := by
  classical
  ext e e'
  rw [TauCeti.jacobiMatrixAt_apply, gradLossPoly_def, map_add, map_add, MvPolynomial.pderiv_C_mul]
  have hi : e.1.1 ≤ H := Nat.le_of_lt_succ e.1.isLt
  have hbase : MvPolynomial.eval 0 (MvPolynomial.pderiv e' (gradLossBasePoly X Y e)) = 0 := by
    rw [gradLossBasePoly, Matrix.mul_apply, map_sum, map_sum]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul, map_sum, map_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases h0 : e.1.1 = 0
    · have hlt : e.1.1 + 1 < H + 1 := by omega
      have hU : MvPolynomial.eval 0 ((suffixProd (weightVar R d) e.1)ᵀ e.2.1 r) = 0 :=
        eval_zero_layerProd_weightVar hlt le_rfl r e.2.1
      have h2 : (e.1.1 + 1) + 2 ≤ H + 1 := by omega
      have hU' : ∀ x, MvPolynomial.eval 0
          (MvPolynomial.pderiv x ((suffixProd (weightVar R d) e.1)ᵀ e.2.1 r)) = 0 := fun x ↦
        eval_zero_pderiv_layerProd_of_two_le h2 le_rfl r e.2.1 x
      rw [mul_assoc]; exact eval_zero_pderiv_mul_left hU hU' e'
    · by_cases htop : e.1.1 = H
      · have hpos : 0 < e.1.1 := by omega
        have hP : MvPolynomial.eval 0 ((prefixProd (weightVar R d) e.1)ᵀ s e.2.2) = 0 :=
          eval_zero_layerProd_weightVar hpos e.1.2.le e.2.2 s
        have h2 : 0 + 2 ≤ e.1.1 := by omega
        have hP' : ∀ x, MvPolynomial.eval 0
            (MvPolynomial.pderiv x ((prefixProd (weightVar R d) e.1)ᵀ s e.2.2)) = 0 := fun x ↦
          eval_zero_pderiv_layerProd_of_two_le h2 e.1.2.le e.2.2 s x
        exact eval_zero_pderiv_mul_right hP hP' e'
      · have hlt : e.1.1 + 1 < H + 1 := by omega
        have hpos : 0 < e.1.1 := by omega
        have hU : MvPolynomial.eval 0 ((suffixProd (weightVar R d) e.1)ᵀ e.2.1 r) = 0 :=
          eval_zero_layerProd_weightVar hlt le_rfl r e.2.1
        have hP : MvPolynomial.eval 0 ((prefixProd (weightVar R d) e.1)ᵀ s e.2.2) = 0 :=
          eval_zero_layerProd_weightVar hpos e.1.2.le e.2.2 s
        rw [mul_assoc]
        exact eval_zero_pderiv_mul_both hU (by rw [map_mul, hP, mul_zero]) e'
  rw [hbase, zero_add, MvPolynomial.pderiv_X]
  by_cases hee : e = e'
  · subst hee; simp
  · simp [hee]

end GradientPolynomials

section ExamplesAndRegularizationConvention

private lemma prefixProd_H_one_one_apply {R : Type*} [Semiring R] {d : Fin 3 → ℕ}
    (W : WeightTuple R 1 d) (j : Fin (d (1 : Fin 2).castSucc)) (k : Fin (d 0)) :
    prefixProd W 1 j k = W 0 j k := by
  exact congr_fun (congr_fun (layerProd_succ_self W (a := 0) (by decide)) j) k

private lemma suffixProd_H_one_zero_apply {R : Type*} [Semiring R] {d : Fin 3 → ℕ}
    (W : WeightTuple R 1 d) (j : Fin (d (Fin.last 2))) (k : Fin (d (0 : Fin 2).succ)) :
    suffixProd W 0 j k = W 1 j k := by
  exact congr_fun (congr_fun (layerProd_succ_self W (a := 1) (by decide)) j) k

/-- Layer widths `d = ![2, 1, 2]` for the two-layer network in `ex:4variables`. -/
abbrev ex4Dims : Fin 3 → ℕ := ![2, 1, 2]

/-- Input matrix `X = [[1, 2], [3, 4]]` in `ex:4variables`. -/
def ex4X (R : Type*) [CommRing R] : Matrix (Fin (ex4Dims 0)) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i.1 = 0 then (if j.1 = 0 then 1 else 2) else (if j.1 = 0 then 3 else 4)

/-- Output matrix `Y = [[1, 3], [2, 4]]` in `ex:4variables`. -/
def ex4Y (R : Type*) [CommRing R] : Matrix (Fin (ex4Dims (Fin.last 2))) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i.1 = 0 then (if j.1 = 0 then 1 else 3) else (if j.1 = 0 then 2 else 4)

/-- Weight tuple `W_0 = [α₁ α₂]`, `W_1 = [β₁; β₂]` in `ex:4variables`. -/
def ex4Weights {R : Type*} (α₁ α₂ β₁ β₂ : R) : WeightTuple R 1 ex4Dims :=
  fun i ↦ Matrix.of fun j k ↦
    if i.1 = 0 then (if k.1 = 0 then α₁ else α₂) else (if j.1 = 0 then β₁ else β₂)

/-- Regularization tuple `Λ_0 = [4, -3]`, `Λ_1 = [-2; 5]` in `ex:4variables`. -/
def ex4Lambda (R : Type*) [CommRing R] : WeightTuple R 1 ex4Dims :=
  ex4Weights (4 : R) (-3) (-2) 5

private lemma fin_sum_one_of_eq {R : Type*} [AddCommMonoid R] {n : ℕ} (hn : n = 1) (f : Fin n → R) :
    ∑ i : Fin n, f i = f ⟨0, by omega⟩ := by
  subst hn; exact Fin.sum_univ_one f

private lemma fin_sum_two_of_eq {R : Type*} [AddCommMonoid R] {n : ℕ} (hn : n = 2) (f : Fin n → R) :
    ∑ i : Fin n, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hn; exact Fin.sum_univ_two f

/-- Explicit verification of the four polynomial equations in `ex:4variables`. -/
theorem ex4_gradLoss_eq {R : Type*} [CommRing R] (α₁ α₂ β₁ β₂ : R) :
    gradLoss (ex4X R) (ex4Y R) (ex4Lambda R) (ex4Weights α₁ α₂ β₁ β₂)
        0 ⟨0, by decide⟩ ⟨0, by decide⟩ =
        5 * α₁ * β₁ ^ 2 + 5 * α₁ * β₂ ^ 2 + 11 * α₂ * β₁ ^ 2 + 11 * α₂ * β₂ ^ 2 -
          7 * β₁ - 10 * β₂ + 4 * α₁ ∧
      gradLoss (ex4X R) (ex4Y R) (ex4Lambda R) (ex4Weights α₁ α₂ β₁ β₂)
          0 ⟨0, by decide⟩ ⟨1, by decide⟩ =
        11 * α₁ * β₁ ^ 2 + 11 * α₁ * β₂ ^ 2 + 25 * α₂ * β₁ ^ 2 + 25 * α₂ * β₂ ^ 2 -
          15 * β₁ - 22 * β₂ - 3 * α₂ ∧
      gradLoss (ex4X R) (ex4Y R) (ex4Lambda R) (ex4Weights α₁ α₂ β₁ β₂)
          1 ⟨0, by decide⟩ ⟨0, by decide⟩ =
        5 * α₁ ^ 2 * β₁ + 22 * α₁ * α₂ * β₁ + 25 * α₂ ^ 2 * β₁ -
          7 * α₁ - 15 * α₂ - 2 * β₁ ∧
      gradLoss (ex4X R) (ex4Y R) (ex4Lambda R) (ex4Weights α₁ α₂ β₁ β₂)
          1 ⟨1, by decide⟩ ⟨0, by decide⟩ =
        5 * α₁ ^ 2 * β₂ + 22 * α₁ * α₂ * β₂ + 25 * α₂ ^ 2 * β₂ -
          10 * α₁ - 22 * α₂ + 5 * β₂ := by
  simp only [gradLoss_def, Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.transpose_apply, Matrix.hadamard_apply, Matrix.one_apply, prefixProd_zero,
    prefixProd_H_one_one_apply, suffixProd_H_one_zero_apply, totalWeightMatrix_H_one_apply,
    fin_sum_one_of_eq (by decide : ex4Dims 1 = 1),
    fin_sum_two_of_eq (by decide : ex4Dims 0 = 2),
    fin_sum_two_of_eq (by decide : ex4Dims (Fin.last 2) = 2),
    Fin.sum_univ_two, ex4Lambda, ex4Weights, ex4X, ex4Y, Matrix.of_apply]
  have hsuff : ∀ (j k : Fin (ex4Dims (Fin.last 2))),
      suffixProd (ex4Weights α₁ α₂ β₁ β₂) 1 j k = if j = k then 1 else 0 := by
    intro j k
    change suffixProd (ex4Weights α₁ α₂ β₁ β₂) (Fin.last 1) j k = _
    rw [suffixProd_last, Matrix.one_apply]
  simp only [hsuff, Fin.val_zero, Fin.val_one, Fin.ext_iff, zero_ne_one, one_ne_zero, ↓reduceIte]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- The origin `α₁ = α₂ = β₁ = β₂ = 0` is a critical point in `ex:4variables`. -/
theorem ex4_gradLoss_zero (R : Type*) [CommRing R] :
    gradLoss (ex4X R) (ex4Y R) (ex4Lambda R) (ex4Weights (0 : R) 0 0 0) = 0 := by
  have h := ex4_gradLoss_eq (R := R) 0 0 0 0
  ext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k
  · simpa using h.1
  · simpa using h.2.1
  · simpa using h.2.2.1
  · simpa using h.2.2.2

/-- Regularization weight convention counterexample: at `H = 1, m = 1, d = ![1, 1, 1]`, `X = [[1]]`,
`Y = [[1]]`, `Λ_0 = [[2]]`, `Λ_1 = [[2]]`, and `W_0 = [[1]]`, `W_1 = [[0]]`, the partial
derivative of the literal `eq:regLoss` (`literalRegLoss`) wrt `W_0[0,0]` equals `4`, whereas
`gradLoss` (`eq:gradLoss`) evaluates to `2 ≠ 4`. -/
theorem literalRegLoss_deriv_ne_gradLoss_counterexample :
    let d : Fin 3 → ℕ := ![1, 1, 1]
    let X : Matrix (Fin (d 0)) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let Y : Matrix (Fin (d (Fin.last 2))) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let Λ : WeightTuple ℝ 1 d := fun _ ↦ Matrix.of fun _ _ ↦ 2
    let W : WeightTuple ℝ 1 d := fun i ↦ Matrix.of fun _ _ ↦ if i.1 = 0 then 1 else 0
    let e₀ : WeightIdx d := ⟨0, ⟨0, by decide⟩, ⟨0, by decide⟩⟩
    fderiv ℝ (fun w ↦ literalRegLoss X Y Λ (weightEquiv.symm w))
        (weightEquiv W) (Pi.single e₀ 1) = 4 ∧
      deriv (fun t : ℝ ↦ literalRegLoss X Y Λ
          (weightEquiv.symm (Function.update (weightEquiv W) e₀ t))) 1 = 4 ∧
        gradLoss X Y Λ W 0 ⟨0, by decide⟩ ⟨0, by decide⟩ = 2 ∧
          fderiv ℝ (fun w ↦ literalRegLoss X Y Λ (weightEquiv.symm w))
              (weightEquiv W) (Pi.single e₀ 1) ≠
            gradLoss X Y Λ W 0 ⟨0, by decide⟩ ⟨0, by decide⟩ := by
  intro d X Y Λ W e₀
  have hgrad : gradLoss X Y Λ W 0 ⟨0, by decide⟩ ⟨0, by decide⟩ = 2 := by
    simp only [gradLoss_def, Matrix.hadamard_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.sub_apply, Matrix.transpose_apply, totalWeightMatrix_H_one_apply,
      fin_sum_one_of_eq (by decide : d 0 = 1), fin_sum_one_of_eq (by decide : d 1 = 1),
      fin_sum_one_of_eq (by decide : d (Fin.last 2) = 1), Fin.sum_univ_one]
    have hU : suffixProd W 0 ⟨0, by decide⟩ ⟨0, by decide⟩ = 0 := by
      have h1 := congr_fun (congr_fun (layerProd_succ_self W (a := 1) (by decide))
        ⟨0, by decide⟩) ⟨0, by decide⟩
      simpa [suffixProd_def, W] using h1
    have hP : prefixProd W 0 ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 := by
      simp [prefixProd_def]
    rw [hU, hP]
    norm_num [W, Λ, X, Y]
  have hfderiv : fderiv ℝ (fun w ↦ literalRegLoss X Y Λ (weightEquiv.symm w))
      (weightEquiv W) (Pi.single e₀ 1) = 4 := by
    rw [fderiv_literalRegLoss_apply, weightEquiv.symm_apply_apply, Fintype.sum_sigma,
      Fin.sum_univ_two]
    have h1_zero : ∑ x : Fin (d (Fin.succ 1)), ∑ x_1 : Fin (d (Fin.castSucc 1)),
        gradLoss X Y (fun i ↦ Λ i ⊙ Λ i) W 1 x x_1 *
          (Pi.single e₀ (1 : ℝ) : WeightIdx d → ℝ) ⟨1, (x, x_1)⟩ = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun x_1 _ ↦ ?_
      have hne : (⟨1, (x, x_1)⟩ : WeightIdx d) ≠ e₀ := fun h ↦ by
        injection h with h1
        exact absurd h1 (by decide)
      simp [Pi.single_eq_of_ne hne]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, h1_zero, add_zero,
      fin_sum_one_of_eq (by decide : d (Fin.succ 0) = 1),
      fin_sum_one_of_eq (by decide : d (Fin.castSucc 0) = 1)]
    have h0 : gradLoss X Y (fun i ↦ Λ i ⊙ Λ i) W 0 ⟨0, by decide⟩ ⟨0, by decide⟩ = 4 := by
      simp only [gradLoss_def, Matrix.hadamard_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.sub_apply, Matrix.transpose_apply, totalWeightMatrix_H_one_apply,
        fin_sum_one_of_eq (by decide : d 0 = 1), fin_sum_one_of_eq (by decide : d 1 = 1),
        fin_sum_one_of_eq (by decide : d (Fin.last 2) = 1), Fin.sum_univ_one]
      have hU : suffixProd W 0 ⟨0, by decide⟩ ⟨0, by decide⟩ = 0 := by
        have h1 := congr_fun (congr_fun (layerProd_succ_self W (a := 1) (by decide))
          ⟨0, by decide⟩) ⟨0, by decide⟩
        simpa [suffixProd_def, W] using h1
      have hP : prefixProd W 0 ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 := by
        simp [prefixProd_def]
      rw [hU, hP]
      norm_num [W, Λ, X, Y]
    simp [h0, e₀]
  have hderiv : deriv (fun t : ℝ ↦ literalRegLoss X Y Λ
      (weightEquiv.symm (Function.update (weightEquiv W) e₀ t))) 1 = 4 := by
    let f : (WeightIdx d → ℝ) → ℝ := fun w' ↦ literalRegLoss X Y Λ (weightEquiv.symm w')
    let u : ℝ →L[ℝ] (WeightIdx d → ℝ) :=
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Pi.single e₀ (1 : ℝ))
    have hg : HasFDerivAt (fun t : ℝ ↦ Function.update (weightEquiv W) e₀ t) u (1 : ℝ) := by
      refine hasFDerivAt_pi'.mpr fun e ↦ ?_
      by_cases he : e = e₀
      · subst he
        have hid : HasFDerivAt (fun t : ℝ ↦ t) (ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) :=
          hasFDerivAt_id (1 : ℝ)
        refine hid.congr_fderiv ?_
        ext
        simp [u, e₀]
      · simp only [Function.update_of_ne he]
        have hconst : HasFDerivAt (fun _ : ℝ ↦ weightEquiv W e) (0 : ℝ →L[ℝ] ℝ) (1 : ℝ) :=
          hasFDerivAt_const (weightEquiv W e) (1 : ℝ)
        refine hconst.congr_fderiv ?_
        ext
        simp [u, Pi.single_eq_of_ne he]
    have hupd : Function.update (weightEquiv W) e₀ (1 : ℝ) = weightEquiv W := by
      ext e
      by_cases he : e = e₀
      · subst he; simp [W, e₀]
      · simp [he]
    have hfW : HasFDerivAt f
        (∑ e : WeightIdx d,
          gradLoss X Y (fun i ↦ Λ i ⊙ Λ i) (weightEquiv.symm (weightEquiv W)) e.1 e.2.1 e.2.2 •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) e) (weightEquiv W) :=
      hasFDerivAt_literalRegLoss X Y Λ (weightEquiv W)
    have hfW' : HasFDerivAt f
        (∑ e : WeightIdx d,
          gradLoss X Y (fun i ↦ Λ i ⊙ Λ i)
              (weightEquiv.symm (Function.update (weightEquiv W) e₀ 1)) e.1 e.2.1 e.2.2 •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : WeightIdx d ↦ ℝ) e :
              (WeightIdx d → ℝ) →L[ℝ] ℝ))
        (Function.update (weightEquiv W) e₀ 1) := by
      rw [hupd]
      exact hfW
    have hcomp : HasDerivAt (f ∘ (Function.update (weightEquiv W) e₀ : ℝ → WeightIdx d → ℝ))
        (((∑ e : WeightIdx d,
          gradLoss X Y (fun i ↦ Λ i ⊙ Λ i)
              (weightEquiv.symm (Function.update (weightEquiv W) e₀ 1)) e.1 e.2.1 e.2.2 •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : WeightIdx d ↦ ℝ) e :
              (WeightIdx d → ℝ) →L[ℝ] ℝ)) ∘SL u) 1) (1 : ℝ) :=
      (hfW'.comp (1 : ℝ) hg).hasDerivAt
    have hcomp' : HasDerivAt (fun t : ℝ ↦ f (Function.update (weightEquiv W) e₀ t))
        (((∑ e : WeightIdx d,
          gradLoss X Y (fun i ↦ Λ i ⊙ Λ i)
              (weightEquiv.symm (Function.update (weightEquiv W) e₀ 1)) e.1 e.2.1 e.2.2 •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : WeightIdx d ↦ ℝ) e :
              (WeightIdx d → ℝ) →L[ℝ] ℝ)) ∘SL u) 1) (1 : ℝ) := by
      simpa [Function.comp_def] using hcomp
    have hu1 : u 1 = Pi.single e₀ (1 : ℝ) := by simp [u]
    rw [hcomp'.deriv, ContinuousLinearMap.comp_apply, hupd, ← hfW.fderiv, hu1]
    exact hfderiv
  refine ⟨hfderiv, hderiv, hgrad, ?_⟩
  rw [hfderiv, hgrad]
  norm_num

/-- Universal negation of the literal derivative equality between `eq:regLoss` and
`eq:gradLoss`. -/
theorem not_forall_fderiv_literalRegLoss_eq_gradLoss :
    ¬ ∀ (H m : ℕ) (d : Fin (H + 2) → ℕ)
        (X : Matrix (Fin (d 0)) (Fin m) ℝ)
        (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) ℝ)
        (Λ W : WeightTuple ℝ H d) (e : WeightIdx d),
      fderiv ℝ (fun w ↦ literalRegLoss X Y Λ (weightEquiv.symm w))
        (weightEquiv W) (Pi.single e 1) = gradLoss X Y Λ W e.1 e.2.1 e.2.2 := by
  intro h
  have hc := literalRegLoss_deriv_ne_gradLoss_counterexample
  exact hc.2.2.2 (h 1 1 ![1, 1, 1] _ _ _ _ _)

end ExamplesAndRegularizationConvention

end Papers.arxiv_2301_12651
