module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Kruglik, Son Hoang Dau, Han Mao
   Kiah, Huaxiong Wang, "Two-Server Private Information Retrieval with Optimized Download Rate
   and Result Verification", arXiv:2301.11730 (v3), https://arxiv.org/abs/2301.11730v3. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.ComputationalIndistinguishability
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Foundations for Two-Server Verifiable PIR (`arXiv:2301.11730v3`)

This module formalizes the PIR capacity formulas (Section 1), linear secret-sharing
reconstruction algebra (Section 2.2), and the general two-server verifiable PIR model,
correctness, privacy, security experiments, negligible functions, information-theoretic
verifiability, and discrete logarithm advantage (Section 2.3) of
Kruglik–Dau–Kiah–Wang (`arXiv:2301.11730v3`).

## Main declarations

- `pirCapacity`, `tendsto_pirCapacity`: finite-database PIR capacity and asymptotic limit
  (Section 1, eqs. (1)–(2)).
- `vandermonde2`, `reconCoeffA`, `reconCoeffB`, `innerProd`, `shamirQuery`, `scaledShamirQuery`:
  2×2 Vandermonde inversion and Shamir secret-sharing query algebra (Section 2.2).
- `map_uniformFintype_equiv`, `map_uniform_shamirQuery`, `map_uniform_scaledShamirQuery`:
  uniform distribution preservation under bijections and Shamir query masking.
- `TwoServerVerifiablePIR`, `TwoServerVerifiablePIR.IsCorrect`,
  `TwoServerVerifiablePIR.IsPrivate`, `TwoServerVerifiablePIR.expPriV`,
  `TwoServerVerifiablePIR.expPubV`, `TwoServerVerifiablePIR.IsITVerifiable`:
  Definitions 1–4 and 6 of Section 2.3.
- `isNegligible_iff_paper`, `isNegligible_inv_sub_one_of_two_pow_lt`,
  `isNegligible_poly_mul`: Definition 5 bridge to `Computability.IsNegligible` and closure laws.
- `dlogExperiment`, `dlogAdvantage`, `dlogAdvantage_uniformGuess_eq`: Definition 8 discrete
  logarithm game and non-vacuity benchmark.

## Source correspondence

- `full_version.tex`, Sections 1 and 2 (`arXiv:2301.11730v3`),
  lines 162–281.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11730

open scoped BigOperators ENNReal

/-! ### Section 1: PIR Capacity Formulas -/

/-- Finite-database PIR capacity $C_m(t, k) = \frac{1 - t / k}{1 - (t / k)^m}$ for $t$-private
$k$-server PIR on $m$ files. -/
noncomputable def pirCapacity (m : ℕ) (t k : ℝ) : ℝ :=
  (1 - t / k) / (1 - (t / k) ^ m)

theorem pirCapacity_def (m : ℕ) (t k : ℝ) :
    pirCapacity m t k = (1 - t / k) / (1 - (t / k) ^ m) := by
  rfl

/-- Asymptotic PIR capacity $\lim_{m \to \infty} C_m(t, k) = 1 - t / k$ for $0 \le t < k$. -/
theorem tendsto_pirCapacity {t k : ℝ} (ht : 0 ≤ t) (htk : t < k) :
    Filter.Tendsto (fun m : ℕ ↦ pirCapacity m t k) Filter.atTop (nhds (1 - t / k)) := by
  have hk : 0 < k := lt_of_le_of_lt ht htk
  have hr0 : 0 ≤ t / k := div_nonneg ht hk.le
  have hr1 : t / k < 1 := (div_lt_one hk).2 htk
  have hpow : Filter.Tendsto (fun m : ℕ ↦ (t / k) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hden : Filter.Tendsto (fun m : ℕ ↦ 1 - (t / k) ^ m) Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hpow
  have hdiv : Filter.Tendsto (fun m : ℕ ↦ (1 - t / k) / (1 - (t / k) ^ m)) Filter.atTop
      (nhds ((1 - t / k) / (1 - 0))) :=
    (tendsto_const_nhds (x := 1 - t / k)).div hden (by norm_num : (1 : ℝ) - 0 ≠ 0)
  simpa [pirCapacity, sub_zero, div_one] using hdiv

/-! ### Section 2.2: Shamir Secret-Sharing and 2×2 Vandermonde Algebra -/

/-- The 2×2 Vandermonde evaluation matrix $\begin{bmatrix} 1 & u_1 \\ 1 & u_2 \end{bmatrix}$
over a commutative ring `R`. -/
def vandermonde2 {R : Type*} [One R] (u₁ u₂ : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun r c ↦
    if c = 0 then 1 else if r = 0 then u₁ else u₂

@[simp]
theorem vandermonde2_apply_zero_zero {R : Type*} [One R] (u₁ u₂ : R) :
    vandermonde2 u₁ u₂ 0 0 = 1 := by
  rfl

@[simp]
theorem vandermonde2_apply_zero_one {R : Type*} [One R] (u₁ u₂ : R) :
    vandermonde2 u₁ u₂ 0 1 = u₁ := by
  rfl

@[simp]
theorem vandermonde2_apply_one_zero {R : Type*} [One R] (u₁ u₂ : R) :
    vandermonde2 u₁ u₂ 1 0 = 1 := by
  rfl

@[simp]
theorem vandermonde2_apply_one_one {R : Type*} [One R] (u₁ u₂ : R) :
    vandermonde2 u₁ u₂ 1 1 = u₂ := by
  rfl

/-- Determinant of the 2×2 Vandermonde matrix: $\det \begin{bmatrix} 1 & u_1 \\ 1 & u_2
\end{bmatrix} = u_2 - u_1$. -/
@[simp]
theorem det_vandermonde2 {R : Type*} [CommRing R] (u₁ u₂ : R) :
    (vandermonde2 u₁ u₂).det = u₂ - u₁ := by
  simp [Matrix.det_fin_two, vandermonde2]

/-- First Lagrange reconstruction coefficient $a = \frac{u_2}{u_2 - u_1}$ from the top row of
$\begin{bmatrix} 1 & u_1 \\ 1 & u_2 \end{bmatrix}^{-1}$. -/
def reconCoeffA {K : Type*} [Field K] (u₁ u₂ : K) : K :=
  u₂ / (u₂ - u₁)

/-- Second Lagrange reconstruction coefficient $b = \frac{-u_1}{u_2 - u_1}$ from the top row of
$\begin{bmatrix} 1 & u_1 \\ 1 & u_2 \end{bmatrix}^{-1}$. -/
def reconCoeffB {K : Type*} [Field K] (u₁ u₂ : K) : K :=
  -u₁ / (u₂ - u₁)

theorem reconCoeffA_def {K : Type*} [Field K] (u₁ u₂ : K) :
    reconCoeffA u₁ u₂ = u₂ / (u₂ - u₁) := by
  rfl

theorem reconCoeffB_def {K : Type*} [Field K] (u₁ u₂ : K) :
    reconCoeffB u₁ u₂ = -u₁ / (u₂ - u₁) := by
  rfl

/-- Entry `(0, 0)` of `(vandermonde2 u₁ u₂)⁻¹` equals `reconCoeffA u₁ u₂`. -/
theorem inv_vandermonde2_apply_zero_zero {K : Type*} [Field K] (u₁ u₂ : K) :
    (vandermonde2 u₁ u₂)⁻¹ 0 0 = reconCoeffA u₁ u₂ := by
  rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_fin_two]
  simp [det_vandermonde2, reconCoeffA, div_eq_inv_mul]

/-- Entry `(0, 1)` of `(vandermonde2 u₁ u₂)⁻¹` equals `reconCoeffB u₁ u₂`. -/
theorem inv_vandermonde2_apply_zero_one {K : Type*} [Field K] (u₁ u₂ : K) :
    (vandermonde2 u₁ u₂)⁻¹ 0 1 = reconCoeffB u₁ u₂ := by
  rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_fin_two]
  simp [det_vandermonde2, reconCoeffB, div_eq_inv_mul]

/-- Entry `(1, 0)` of `(vandermonde2 u₁ u₂)⁻¹` equals `-(u₂ - u₁)⁻¹`. -/
theorem inv_vandermonde2_apply_one_zero {K : Type*} [Field K] (u₁ u₂ : K) :
    (vandermonde2 u₁ u₂)⁻¹ 1 0 = -(u₂ - u₁)⁻¹ := by
  rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_fin_two]
  simp [det_vandermonde2]

/-- Entry `(1, 1)` of `(vandermonde2 u₁ u₂)⁻¹` equals `(u₂ - u₁)⁻¹`. -/
theorem inv_vandermonde2_apply_one_one {K : Type*} [Field K] (u₁ u₂ : K) :
    (vandermonde2 u₁ u₂)⁻¹ 1 1 = (u₂ - u₁)⁻¹ := by
  rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_fin_two]
  simp [det_vandermonde2]

theorem reconCoeffA_add_reconCoeffB {K : Type*} [Field K] {u₁ u₂ : K} (h : u₁ ≠ u₂) :
    reconCoeffA u₁ u₂ + reconCoeffB u₁ u₂ = 1 := by
  have hsub : u₂ - u₁ ≠ 0 := sub_ne_zero.2 h.symm
  rw [reconCoeffA, reconCoeffB, ← add_div, ← sub_eq_add_neg, div_self hsub]

theorem reconCoeffA_mul_add_reconCoeffB_mul {K : Type*} [Field K] {u₁ u₂ : K} (h : u₁ ≠ u₂) :
    reconCoeffA u₁ u₂ * u₁ + reconCoeffB u₁ u₂ * u₂ = 0 := by
  have hsub : u₂ - u₁ ≠ 0 := sub_ne_zero.2 h.symm
  rw [reconCoeffA, reconCoeffB]
  field_simp [hsub]
  ring

theorem reconCoeffA_ne_zero {K : Type*} [Field K] {u₁ u₂ : K} (h : u₁ ≠ u₂) (hu₂ : u₂ ≠ 0) :
    reconCoeffA u₁ u₂ ≠ 0 :=
  div_ne_zero hu₂ (sub_ne_zero.2 h.symm)

theorem reconCoeffB_ne_zero {K : Type*} [Field K] {u₁ u₂ : K} (h : u₁ ≠ u₂) (hu₁ : u₁ ≠ 0) :
    reconCoeffB u₁ u₂ ≠ 0 :=
  div_ne_zero (neg_ne_zero.2 hu₁) (sub_ne_zero.2 h.symm)

theorem reconCoeffB_eq_one_sub_reconCoeffA {K : Type*} [Field K] {u₁ u₂ : K} (h : u₁ ≠ u₂) :
    reconCoeffB u₁ u₂ = 1 - reconCoeffA u₁ u₂ :=
  eq_sub_of_add_eq' (reconCoeffA_add_reconCoeffB h)

/-- Scalar inner product $\mathbf{q}^T \mathbf{x} = \sum_{k=1}^m q_k \cdot x_k$ between a base-field
query vector `q : Fin m → K` and a database `x : Fin m → F` over a `K`-algebra `F`. -/
def innerProd {K F : Type*} [Semiring K] [AddCommMonoid F] [Module K F] {m : ℕ}
    (q : Fin m → K) (x : Fin m → F) : F :=
  ∑ k : Fin m, q k • x k

theorem innerProd_def {K F : Type*} [Semiring K] [AddCommMonoid F] [Module K F] {m : ℕ}
    (q : Fin m → K) (x : Fin m → F) :
    innerProd q x = ∑ k : Fin m, q k • x k := by
  rfl

/-- Shamir linear secret-sharing query vector $\mathbf{f}(u) = \mathbf{e}_i + u \mathbf{r}$. -/
def shamirQuery {K : Type*} [Semiring K] {m : ℕ} (i : Fin m) (r : Fin m → K) (u : K) :
    Fin m → K :=
  fun k ↦ (if k = i then 1 else 0) + u * r k

/-- Scaled Shamir linear secret-sharing query vector
$\mathbf{f}_v(u) = v \mathbf{e}_i + u \mathbf{r}_v$. -/
def scaledShamirQuery {K : Type*} [Semiring K] {m : ℕ} (v : K) (i : Fin m)
    (r : Fin m → K) (u : K) : Fin m → K :=
  fun k ↦ (if k = i then v else 0) + u * r k

theorem shamirQuery_eq_scaledShamirQuery {K : Type*} [Semiring K] {m : ℕ}
    (i : Fin m) (r : Fin m → K) (u : K) :
    shamirQuery i r u = scaledShamirQuery 1 i r u := by
  rfl

@[simp]
theorem scaledShamirQuery_apply {K : Type*} [Semiring K] {m : ℕ} (v : K) (i : Fin m)
    (r : Fin m → K) (u : K) (k : Fin m) :
    scaledShamirQuery v i r u k = (if k = i then v else 0) + u * r k := by
  rfl

@[simp]
theorem shamirQuery_apply {K : Type*} [Semiring K] {m : ℕ} (i : Fin m)
    (r : Fin m → K) (u : K) (k : Fin m) :
    shamirQuery i r u k = (if k = i then 1 else 0) + u * r k := by
  rfl

/-- Inner product of a scaled Shamir query with database `x`:
$\mathbf{f}_v(u)^T \mathbf{x} = v \cdot x_i + u \cdot (\mathbf{r}^T \mathbf{x})$. -/
theorem innerProd_scaledShamirQuery {K F : Type*} [CommSemiring K] [AddCommMonoid F] [Module K F]
    {m : ℕ} (v : K) (i : Fin m) (r : Fin m → K) (u : K) (x : Fin m → F) :
    innerProd (scaledShamirQuery v i r u) x = v • x i + u • innerProd r x := by
  simp only [innerProd, scaledShamirQuery, add_smul, Finset.sum_add_distrib, Finset.smul_sum,
    mul_smul]
  congr 1
  simp [ite_smul]

/-- Inner product of a Shamir query with database `x`:
$\mathbf{f}(u)^T \mathbf{x} = x_i + u \cdot (\mathbf{r}^T \mathbf{x})$. -/
theorem innerProd_shamirQuery {K F : Type*} [CommSemiring K] [AddCommMonoid F] [Module K F]
    {m : ℕ} (i : Fin m) (r : Fin m → K) (u : K) (x : Fin m → F) :
    innerProd (shamirQuery i r u) x = x i + u • innerProd r x := by
  rw [shamirQuery_eq_scaledShamirQuery, innerProd_scaledShamirQuery, one_smul]

/-- Linear reconstruction identity: for distinct `u₁ ≠ u₂`,
$a \cdot \mathbf{f}_v(u_1)^T \mathbf{x} + b \cdot \mathbf{f}_v(u_2)^T \mathbf{x} = v \cdot x_i$. -/
theorem recon_scaledShamirQuery {K F : Type*} [Field K] [AddCommGroup F] [Module K F]
    {m : ℕ} {u₁ u₂ : K} (h : u₁ ≠ u₂) (v : K) (i : Fin m) (r : Fin m → K) (x : Fin m → F) :
    reconCoeffA u₁ u₂ • innerProd (scaledShamirQuery v i r u₁) x +
      reconCoeffB u₁ u₂ • innerProd (scaledShamirQuery v i r u₂) x = v • x i := by
  rw [innerProd_scaledShamirQuery, innerProd_scaledShamirQuery, smul_add, smul_add,
    smul_smul, smul_smul, smul_smul, smul_smul]
  calc
    (reconCoeffA u₁ u₂ * v) • x i + (reconCoeffA u₁ u₂ * u₁) • innerProd r x +
        ((reconCoeffB u₁ u₂ * v) • x i + (reconCoeffB u₁ u₂ * u₂) • innerProd r x)
      = ((reconCoeffA u₁ u₂ + reconCoeffB u₁ u₂) * v) • x i +
        (reconCoeffA u₁ u₂ * u₁ + reconCoeffB u₁ u₂ * u₂) • innerProd r x := by
          rw [add_mul, add_smul, add_smul]
          abel
    _ = v • x i := by
          rw [reconCoeffA_add_reconCoeffB h, reconCoeffA_mul_add_reconCoeffB_mul h,
            one_mul, zero_smul, add_zero]

/-- Linear reconstruction identity for unscaled Shamir queries:
$a \cdot \mathbf{f}(u_1)^T \mathbf{x} + b \cdot \mathbf{f}(u_2)^T \mathbf{x} = x_i$. -/
theorem recon_shamirQuery {K F : Type*} [Field K] [AddCommGroup F] [Module K F]
    {m : ℕ} {u₁ u₂ : K} (h : u₁ ≠ u₂) (i : Fin m) (r : Fin m → K) (x : Fin m → F) :
    reconCoeffA u₁ u₂ • innerProd (shamirQuery i r u₁) x +
      reconCoeffB u₁ u₂ • innerProd (shamirQuery i r u₂) x = x i := by
  simpa [shamirQuery_eq_scaledShamirQuery, one_smul] using recon_scaledShamirQuery h 1 i r x

/-- Full 2×2 matrix reconstruction identity (eq. (3) in Section 2.2):
$\begin{bmatrix} 1 & u_1 \\ 1 & u_2 \end{bmatrix}^{-1}
\begin{bmatrix} z_1 \\ z_2 \end{bmatrix} = \begin{bmatrix} v x_i \\ \mathbf{r}^T \mathbf{x}
\end{bmatrix}$ for $z_j = \mathbf{f}_v(u_j)^T \mathbf{x}$. -/
theorem vandermonde2_inv_mulVec_scaledShamir {K F : Type*} [Field K] [CommRing F] [Algebra K F]
    {m : ℕ} {u₁ u₂ : K} (h : u₁ ≠ u₂) (v : K) (i : Fin m) (r : Fin m → K) (x : Fin m → F) :
    ((vandermonde2 u₁ u₂)⁻¹.map (algebraMap K F)).mulVec
      ![innerProd (scaledShamirQuery v i r u₁) x,
        innerProd (scaledShamirQuery v i r u₂) x] =
    ![v • x i, innerProd r x] := by
  ext idx
  fin_cases idx
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
      inv_vandermonde2_apply_zero_zero u₁ u₂, inv_vandermonde2_apply_zero_one u₁ u₂,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact recon_scaledShamirQuery h v i r x
  · have hsub : u₂ - u₁ ≠ 0 := sub_ne_zero.2 h.symm
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      inv_vandermonde2_apply_one_zero u₁ u₂, inv_vandermonde2_apply_one_one u₁ u₂,
      innerProd_scaledShamirQuery, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    calc
      (-(u₂ - u₁)⁻¹) • (v • x i + u₁ • innerProd r x) +
          (u₂ - u₁)⁻¹ • (v • x i + u₂ • innerProd r x)
        = ((-(u₂ - u₁)⁻¹ * v + (u₂ - u₁)⁻¹ * v) • x i) +
          ((-(u₂ - u₁)⁻¹ * u₁ + (u₂ - u₁)⁻¹ * u₂) • innerProd r x) := by
            simp only [smul_add, smul_smul, add_smul]
            abel
      _ = innerProd r x := by
            have h1 : -(u₂ - u₁)⁻¹ * v + (u₂ - u₁)⁻¹ * v = 0 := by ring
            have h2 : -(u₂ - u₁)⁻¹ * u₁ + (u₂ - u₁)⁻¹ * u₂ = 1 := by
              rw [show -(u₂ - u₁)⁻¹ * u₁ + (u₂ - u₁)⁻¹ * u₂ = (u₂ - u₁)⁻¹ * (u₂ - u₁) by ring,
                inv_mul_cancel₀ hsub]
            rw [h1, h2, zero_smul, one_smul, zero_add]

/-! ### Uniform PMF Helpers and Shamir Query Masking -/

/-- Pushing forward a uniform distribution on a finite type along an equivalence yields the
uniform distribution on the codomain. -/
theorem map_uniformFintype_equiv {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformFintype α).map e = PMF.uniformFintype β := by
  ext y
  rw [PMF.map_apply, tsum_eq_single (e.symm y)]
  · simp [PMF.uniformFintype_apply, Fintype.card_congr e]
  · intro x hx
    have : y ≠ e x := fun hy ↦ hx (e.symm_apply_eq.2 hy).symm
    simp [this]

/-- Bijection `r ↦ v e_i + u r` on `Fin m → K` for nonzero `u : K`. -/
def scaledShamirEquiv {K : Type*} [Field K] {m : ℕ} (v : K) (i : Fin m)
    {u : K} (hu : u ≠ 0) : (Fin m → K) ≃ (Fin m → K) where
  toFun r := scaledShamirQuery v i r u
  invFun q k := u⁻¹ * (q k - if k = i then v else 0)
  left_inv r := by
    ext k
    simp [scaledShamirQuery, hu]
  right_inv q := by
    ext k
    simp [scaledShamirQuery, mul_inv_cancel_left₀ hu]

/-- Pushing forward uniform randomness `r` through `scaledShamirQuery v i · u` yields the
uniform distribution on `Fin m → K` whenever `u ≠ 0`, independently of `v` and `i`. -/
theorem map_uniform_scaledShamirQuery {K : Type*} [Field K] [Fintype K] {m : ℕ}
    (v : K) (i : Fin m) {u : K} (hu : u ≠ 0) :
    (PMF.uniformFintype (Fin m → K)).map (fun r ↦ scaledShamirQuery v i r u) =
      PMF.uniformFintype (Fin m → K) :=
  map_uniformFintype_equiv (scaledShamirEquiv v i hu)

/-- Pushing forward uniform randomness `r` through `shamirQuery i · u` yields the uniform
distribution on `Fin m → K` whenever `u ≠ 0`, independently of `i`. -/
theorem map_uniform_shamirQuery {K : Type*} [Field K] [Fintype K] {m : ℕ}
    (i : Fin m) {u : K} (hu : u ≠ 0) :
    (PMF.uniformFintype (Fin m → K)).map (fun r ↦ shamirQuery i r u) =
      PMF.uniformFintype (Fin m → K) :=
  map_uniform_scaledShamirQuery 1 i hu

/-- For a uniform distribution on a product `α × β`, mapping a fiberwise family of bijections
`a ↦ e a` preserves uniformity of the pair `(a, e a b)`. -/
theorem map_uniformFintype_fiberEquiv {α β γ : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ] (e : α → β ≃ γ) :
    (PMF.uniformFintype (α × β)).map (fun p ↦ (p.1, e p.1 p.2)) =
      PMF.uniformFintype (α × γ) := by
  let E : (α × β) ≃ (α × γ) :=
    { toFun := fun p ↦ (p.1, e p.1 p.2)
      invFun := fun q ↦ (q.1, (e q.1).symm q.2)
      left_inv := fun ⟨a, b⟩ ↦ by simp
      right_inv := fun ⟨a, c⟩ ↦ by simp }
  exact map_uniformFintype_equiv E

/-- Every probability mass `p a` is finite (`≠ ⊤`). -/
theorem pmf_apply_ne_top {α : Type*} (p : PMF α) (a : α) : p a ≠ ⊤ :=
  p.apply_ne_top a

/-- Monotonicity of `toReal` probability under `PMF.bind` on `Bool`: if `((f a) true).toReal ≤ c`
for all `a`, then `((p.bind f) true).toReal ≤ c`. -/
theorem toReal_bind_bool_le_const {α : Type*} (p : PMF α) (f : α → PMF Bool) {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ a, ((f a) true).toReal ≤ c) :
    ((p.bind f) true).toReal ≤ c := by
  have hle : (p.bind f) true ≤ ENNReal.ofReal c := by
    rw [PMF.bind_apply]
    calc
      ∑' a, p a * f a true ≤ ∑' a, p a * ENNReal.ofReal c := by
        refine tsum_le_tsum fun a ↦ ?_
        gcongr
        have hfa : f a true = ENNReal.ofReal ((f a true).toReal) :=
          (ENNReal.ofReal_toReal (pmf_apply_ne_top (f a) true)).symm
        rw [hfa]
        exact ENNReal.ofReal_le_ofReal (hf a)
      _ = (∑' a, p a) * ENNReal.ofReal c := ENNReal.tsum_mul_right
      _ = ENNReal.ofReal c := by rw [p.tsum_coe, one_mul]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hc)

/-- Pointwise dominance under `PMF.bind`: if `(f a true) ≤ (g a true)` for all `a`, then
`((p.bind f) true).toReal ≤ ((p.bind g) true).toReal`. -/
theorem toReal_bind_bool_le_bind {α : Type*} (p : PMF α) (f g : α → PMF Bool)
    (h : ∀ a, f a true ≤ g a true) :
    ((p.bind f) true).toReal ≤ ((p.bind g) true).toReal := by
  refine ENNReal.toReal_mono (pmf_apply_ne_top (p.bind g) true) ?_
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun a ↦ ?_
  gcongr
  exact h a

/-- A uniform `PMF` on a finite product `α × β` factors as `bind` of the two uniform marginals. -/
theorem uniformFintype_prod_eq_bind {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] :
    PMF.uniformFintype (α × β) =
      (PMF.uniformFintype α).bind fun a ↦
        (PMF.uniformFintype β).map fun b ↦ (a, b) := by
  ext ⟨a, b⟩
  rw [PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp [PMF.uniformFintype_apply, Fintype.card_prod, ENNReal.mul_inv]
    · intro b' hb'
      simp [hb'.symm]
  · intro a' ha'
    have h0 : ((PMF.uniformFintype β).map fun b' ↦ (a', b')) (a, b) = 0 := by
      rw [PMF.map_apply]
      simp [ha'.symm]
    simp [h0]

/-! ### Section 2.3: General Two-Server Verifiable PIR Model (Definitions 1–6) -/

/-- Definition 1 (PIR with results verification, Section 2.3): a two-server PIR scheme on a
database of `m` files over `F` consisting of randomized `queriesGen`, deterministic `answerGen`,
and deterministic `verify` returning `Option F` (`none` represents $\perp$). -/
structure TwoServerVerifiablePIR (F : Type*) (m : ℕ)
    (VK Query AuxA AuxV Answer : Type*) where
  /-- Randomized client query generation `(vk, σ₁, σ₂, aux_A, aux_V) ← QueriesGen(m, i)`. -/
  queriesGen : Fin m → PMF (VK × Query × Query × AuxA × AuxV)
  /-- Deterministic server answer generation `π_j ← AnswerGen(j, σ_j, x, aux_A)`. -/
  answerGen : Fin 2 → Query → (Fin m → F) → AuxA → Answer
  /-- Deterministic client verification `{x_i, ⊥} ← Verify(i, vk, π₁, π₂, aux_V)`. -/
  verify : Fin m → VK → Answer → Answer → AuxV → Option F

/-- Definition 2 (Correctness, Section 2.3): when both servers execute `answerGen` honestly,
`verify` always outputs `some (x i)`. -/
def TwoServerVerifiablePIR.IsCorrect {F VK Query AuxA AuxV Answer : Type*} {m : ℕ}
    (S : TwoServerVerifiablePIR F m VK Query AuxA AuxV Answer) : Prop :=
  ∀ (i : Fin m) (x : Fin m → F) (out : VK × Query × Query × AuxA × AuxV),
    out ∈ (S.queriesGen i).support →
    S.verify i out.1
      (S.answerGen 0 out.2.1 x out.2.2.2.1)
      (S.answerGen 1 out.2.2.1 x out.2.2.2.1)
      out.2.2.2.2 = some (x i)

theorem TwoServerVerifiablePIR.isCorrect_iff {F VK Query AuxA AuxV Answer : Type*} {m : ℕ}
    {S : TwoServerVerifiablePIR F m VK Query AuxA AuxV Answer} :
    S.IsCorrect ↔
      ∀ (i : Fin m) (x : Fin m → F) (out : VK × Query × Query × AuxA × AuxV),
        out ∈ (S.queriesGen i).support →
        S.verify i out.1
          (S.answerGen 0 out.2.1 x out.2.2.2.1)
          (S.answerGen 1 out.2.2.1 x out.2.2.2.1)
          out.2.2.2.2 = some (x i) :=
  Iff.rfl

/-- Marginal distribution of the query `σ_j` sent to server `j ∈ {0, 1}`. -/
noncomputable def TwoServerVerifiablePIR.queryMarginal {F VK Query AuxA AuxV Answer : Type*}
    {m : ℕ} (S : TwoServerVerifiablePIR F m VK Query AuxA AuxV Answer)
    (j : Fin 2) (i : Fin m) : PMF Query :=
  (S.queriesGen i).map fun out ↦ if j = 0 then out.2.1 else out.2.2.1

theorem TwoServerVerifiablePIR.queryMarginal_def {F VK Query AuxA AuxV Answer : Type*}
    {m : ℕ} (S : TwoServerVerifiablePIR F m VK Query AuxA AuxV Answer)
    (j : Fin 2) (i : Fin m) :
    S.queryMarginal j i = (S.queriesGen i).map fun out ↦ if j = 0 then out.2.1 else out.2.2.1 := by
  rfl

/-- Definition 3 (Privacy, Section 2.3): for every server `j ∈ {0, 1}` and all retrieval
indices `i, i'`, the marginal query distributions `σ_j` and `σ'_j` are identical. -/
def TwoServerVerifiablePIR.IsPrivate {F VK Query AuxA AuxV Answer : Type*} {m : ℕ}
    (S : TwoServerVerifiablePIR F m VK Query AuxA AuxV Answer) : Prop :=
  ∀ (i i' : Fin m) (j : Fin 2), S.queryMarginal j i = S.queryMarginal j i'

theorem TwoServerVerifiablePIR.isPrivate_iff {F VK Query AuxA AuxV Answer : Type*} {m : ℕ}
    {S : TwoServerVerifiablePIR F m VK Query AuxA AuxV Answer} :
    S.IsPrivate ↔ ∀ (i i' : Fin m) (j : Fin 2), S.queryMarginal j i = S.queryMarginal j i' :=
  Iff.rfl

/-- Randomized adversary in the privately verifiable security experiment
$\mathrm{EXP}_{\mathcal{A}, \Pi}^{\mathrm{PriV}}$: receives `(j, σ_j, x, i, aux_A)` and
outputs a distribution over crafted server answers. -/
abbrev PriVAdversary (F : Type*) (m : ℕ) (Query AuxA Answer : Type*) : Type _ :=
  Fin 2 → Query → (Fin m → F) → Fin m → AuxA → PMF Answer

/-- Randomized adversary in the publicly verifiable security experiment
$\mathrm{EXP}_{\mathcal{A}, \Pi}^{\mathrm{PubV}}$: additionally receives the public verification
key `vk`. -/
abbrev PubVAdversary (F : Type*) (m : ℕ) (VK Query AuxA Answer : Type*) : Type _ :=
  Fin 2 → Query → (Fin m → F) → Fin m → VK → AuxA → PMF Answer

/-- Helper predicate encoding the winning condition $y \notin \{x_i, \perp\}$ in Definition 4. -/
noncomputable def isForgedOutput {F : Type*} (target : F) (y : Option F) : Bool :=
  @decide (y ≠ none ∧ y ≠ some target) (Classical.propDecidable _)

@[simp]
theorem isForgedOutput_eq_true_iff {F : Type*} (target : F) (y : Option F) :
    isForgedOutput target y = true ↔ y ≠ none ∧ y ≠ some target := by
  simp [isForgedOutput]

theorem isForgedOutput_eq_true_iff_exists {F : Type*} (target : F) (y : Option F) :
    isForgedOutput target y = true ↔ ∃ y', y = some y' ∧ y' ≠ target := by
  rw [isForgedOutput_eq_true_iff]
  cases y with
  | none => simp
  | some y' => simp

/-- Definition 4 (Privately verifiable security experiment
$\mathrm{EXP}_{\mathcal{A}, \Pi}^{\mathrm{PriV}}(m, \mathbf{x}, i, j)$):
returns `true` (outcome `1`) iff the client outputs $y \notin \{x_i, \perp\}$. -/
noncomputable def TwoServerVerifiablePIR.expPriV {F VK Query AuxA AuxV Answer : Type*} {m : ℕ}
    (S : TwoServerVerifiablePIR F m VK Query AuxA AuxV Answer)
    (A : PriVAdversary F m Query AuxA Answer) (x : Fin m → F) (i : Fin m) (j : Fin 2) :
    PMF Bool :=
  (S.queriesGen i).bind fun out ↦
    let vk := out.1
    let σ₁ := out.2.1
    let σ₂ := out.2.2.1
    let auxA := out.2.2.2.1
    let auxV := out.2.2.2.2
    let σ_j := if j = 0 then σ₁ else σ₂
    let σ_h := if j = 0 then σ₂ else σ₁
    let π_h := S.answerGen (1 - j) σ_h x auxA
    (A j σ_j x i auxA).map fun π_hat ↦
      let y := if j = 0 then S.verify i vk π_hat π_h auxV else S.verify i vk π_h π_hat auxV
      isForgedOutput (x i) y

theorem TwoServerVerifiablePIR.expPriV_def {F VK Query AuxA AuxV Answer : Type*} {m : ℕ}
    (S : TwoServerVerifiablePIR F m VK Query AuxA AuxV Answer)
    (A : PriVAdversary F m Query AuxA Answer) (x : Fin m → F) (i : Fin m) (j : Fin 2) :
    S.expPriV A x i j =
      (S.queriesGen i).bind fun out ↦
        let σ_j := if j = 0 then out.2.1 else out.2.2.1
        let σ_h := if j = 0 then out.2.2.1 else out.2.1
        let π_h := S.answerGen (1 - j) σ_h x out.2.2.2.1
        (A j σ_j x i out.2.2.2.1).map fun π_hat ↦
          let y :=
            if j = 0 then S.verify i out.1 π_hat π_h out.2.2.2.2
            else S.verify i out.1 π_h π_hat out.2.2.2.2
          isForgedOutput (x i) y := by
  rfl

/-- Definition 4 (Publicly verifiable security experiment
$\mathrm{EXP}_{\mathcal{A}, \Pi}^{\mathrm{PubV}}(m, \mathbf{x}, i, j)$):
identical to `expPriV` except the adversary also receives `vk`. -/
noncomputable def TwoServerVerifiablePIR.expPubV {F VK Query AuxA AuxV Answer : Type*} {m : ℕ}
    (S : TwoServerVerifiablePIR F m VK Query AuxA AuxV Answer)
    (A : PubVAdversary F m VK Query AuxA Answer) (x : Fin m → F) (i : Fin m) (j : Fin 2) :
    PMF Bool :=
  (S.queriesGen i).bind fun out ↦
    let vk := out.1
    let σ₁ := out.2.1
    let σ₂ := out.2.2.1
    let auxA := out.2.2.2.1
    let auxV := out.2.2.2.2
    let σ_j := if j = 0 then σ₁ else σ₂
    let σ_h := if j = 0 then σ₂ else σ₁
    let π_h := S.answerGen (1 - j) σ_h x auxA
    (A j σ_j x i vk auxA).map fun π_hat ↦
      let y := if j = 0 then S.verify i vk π_hat π_h auxV else S.verify i vk π_h π_hat auxV
      isForgedOutput (x i) y

theorem TwoServerVerifiablePIR.expPubV_def {F VK Query AuxA AuxV Answer : Type*} {m : ℕ}
    (S : TwoServerVerifiablePIR F m VK Query AuxA AuxV Answer)
    (A : PubVAdversary F m VK Query AuxA Answer) (x : Fin m → F) (i : Fin m) (j : Fin 2) :
    S.expPubV A x i j =
      (S.queriesGen i).bind fun out ↦
        let σ_j := if j = 0 then out.2.1 else out.2.2.1
        let σ_h := if j = 0 then out.2.2.1 else out.2.1
        let π_h := S.answerGen (1 - j) σ_h x out.2.2.2.1
        (A j σ_j x i out.1 out.2.2.2.1).map fun π_hat ↦
          let y :=
            if j = 0 then S.verify i out.1 π_hat π_h out.2.2.2.2
            else S.verify i out.1 π_h π_hat out.2.2.2.2
          isForgedOutput (x i) y := by
  rfl

/-- Definition 6 (Information-theoretic `(1, ε)`-verifiability, Section 2.3): for every
unbounded randomized adversary `A`, database `x`, retrieval index `i`, and corrupted server
`j ∈ {0, 1}`, the winning probability in `expPriV` is at most `ε`. -/
def TwoServerVerifiablePIR.IsITVerifiable {F VK Query AuxA AuxV Answer : Type*} {m : ℕ}
    (S : TwoServerVerifiablePIR F m VK Query AuxA AuxV Answer) (ε : ℝ) : Prop :=
  ∀ (A : PriVAdversary F m Query AuxA Answer) (x : Fin m → F) (i : Fin m) (j : Fin 2),
    ((S.expPriV A x i j) true).toReal ≤ ε

theorem TwoServerVerifiablePIR.isITVerifiable_iff {F VK Query AuxA AuxV Answer : Type*} {m : ℕ}
    {S : TwoServerVerifiablePIR F m VK Query AuxA AuxV Answer} {ε : ℝ} :
    S.IsITVerifiable ε ↔
      ∀ (A : PriVAdversary F m Query AuxA Answer) (x : Fin m → F) (i : Fin m) (j : Fin 2),
        ((S.expPriV A x i j) true).toReal ≤ ε :=
  Iff.rfl

/-! ### Section 2.3: Negligible Functions (Definition 5) and Discrete Logarithm (Definition 8) -/

/-- Equivalence between `Computability.IsNegligible` and Definition 5 in Section 2.3 for
nonnegative functions `f : ℕ → ℝ`. -/
theorem isNegligible_iff_paper {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    Computability.IsNegligible f ↔
      ∀ c : ℝ, 0 < c → ∃ lam₀ : ℕ, ∀ lam : ℕ, lam₀ < lam → f lam < 1 / (lam : ℝ) ^ c := by
  rw [Computability.isNegligible_iff]
  constructor
  · intro h c hc
    obtain ⟨N, hN1, hN⟩ := h ⌈c⌉₊
    refine ⟨N, fun lam hlam ↦ ?_⟩
    have hlamN : N ≤ lam := hlam.le
    have h1 : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast le_trans hN1 hlamN
    have hlt := hN lam hlamN
    rw [abs_of_nonneg (hf lam)] at hlt
    have hpow : (lam : ℝ) ^ c ≤ (lam : ℝ) ^ (⌈c⌉₊ : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil c)
    have hpos : (0 : ℝ) < (lam : ℝ) ^ c := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one h1) c
    have hinv : (lam : ℝ) ^ (-(⌈c⌉₊ : ℤ)) ≤ 1 / (lam : ℝ) ^ c := by
      rw [zpow_neg, zpow_natCast, one_div]
      exact inv_anti₀ hpos hpow
    exact lt_of_lt_of_le hlt hinv
  · intro h c
    obtain ⟨lam₀, hlam₀⟩ := h (max (c : ℝ) 1) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    refine ⟨lam₀ + 1, by omega, fun n hn ↦ ?_⟩
    have hgt : lam₀ < n := by omega
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hlt := hlam₀ n hgt
    rw [abs_of_nonneg (hf n)]
    have hpow : (n : ℝ) ^ (c : ℕ) ≤ (n : ℝ) ^ (max (c : ℝ) 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h1 (le_max_left _ _)
    have hpos : (0 : ℝ) < (n : ℝ) ^ (c : ℕ) := pow_pos (lt_of_lt_of_le zero_lt_one h1) c
    have hinv : 1 / (n : ℝ) ^ (max (c : ℝ) 1) ≤ (n : ℝ) ^ (-(c : ℤ)) := by
      rw [zpow_neg, zpow_natCast, one_div]
      exact inv_anti₀ hpos hpow
    exact lt_of_lt_of_le hlt hinv

/-- For any family of primes (or integers) `p lam > 2 ^ lam`, the bound `1 / (p lam - 1)` is
negligible in the security parameter `lam`. -/
theorem isNegligible_inv_sub_one_of_two_pow_lt {p : ℕ → ℕ} (hp : ∀ lam, 2 ^ lam < p lam) :
    Computability.IsNegligible (fun lam ↦ (1 : ℝ) / ((p lam : ℝ) - 1)) := by
  have hle : ∀ lam, (0 : ℝ) ≤ (1 : ℝ) / ((p lam : ℝ) - 1) := fun lam ↦ by
    have h2 : 1 ≤ 2 ^ lam := Nat.one_le_two_pow
    have hlt : (1 : ℝ) < (p lam : ℝ) := by exact_mod_cast lt_of_le_of_lt h2 (hp lam)
    positivity
  rw [Computability.isNegligible_iff]
  intro c
  have htend :
      Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ c) / (2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    have h2 : (1 : ℝ) < 2 := by norm_num
    simpa [div_eq_mul_inv] using
      tendsto_pow_const_div_const_pow_of_one_lt c h2
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend 1 zero_lt_one
  refine ⟨max N 1, le_max_right _ _, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hN' : N ≤ n := le_trans (le_max_left _ _) hn
  have hdist := hN n hN'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  have h2pow : (2 : ℝ) ^ n ≤ (p n : ℝ) - 1 := by
    have hnat : 2 ^ n + 1 ≤ p n := hp n
    have hcast : (2 : ℝ) ^ n + 1 ≤ (p n : ℝ) := by exact_mod_cast hnat
    linarith
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hnc_lt : (n : ℝ) ^ c < (2 : ℝ) ^ n := (div_lt_one h2pos).1 hdist
  have hnc_pos : (0 : ℝ) < (n : ℝ) ^ c := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    positivity
  rw [abs_of_nonneg (hle n), zpow_neg, zpow_natCast, one_div]
  exact inv_strictAnti₀ hnc_pos (lt_of_lt_of_le hnc_lt h2pow)

/-- Multiplying a negligible function by a polynomial bound `C * n ^ d + C` preserves
negligibility. -/
theorem isNegligible_poly_mul {f : ℕ → ℝ} (hf : Computability.IsNegligible f) (C d : ℕ) :
    Computability.IsNegligible (fun n ↦ ((C * n ^ d + C : ℕ) : ℝ) * f n) := by
  rw [Computability.isNegligible_iff] at hf ⊢
  intro c
  obtain ⟨N, hN1, hN⟩ := hf (c + d + 1)
  refine ⟨max N (max (2 * C + 1) 1), le_trans (le_max_right _ _) (le_max_right _ _),
    fun n hn ↦ ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hnC : 2 * C + 1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpoly_le : ((C * n ^ d + C : ℕ) : ℝ) ≤ (n : ℝ) ^ (d + 1) := by
    have hnd : 1 ≤ n ^ d := one_le_pow₀ hn1
    have hnat : C * n ^ d + C ≤ n ^ (d + 1) := by
      calc
        C * n ^ d + C ≤ C * n ^ d + C * n ^ d :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_right C hnd) _
        _ = (2 * C) * n ^ d := by ring
        _ ≤ n * n ^ d := Nat.mul_le_mul_right _ (by omega)
        _ = n ^ (d + 1) := by rw [pow_succ']
    exact_mod_cast hnat
  have hfn := hN n hnN
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    ((C * n ^ d + C : ℕ) : ℝ) * |f n|
      ≤ (n : ℝ) ^ (d + 1) * |f n| :=
        mul_le_mul_of_nonneg_right hpoly_le (abs_nonneg _)
    _ < (n : ℝ) ^ (d + 1) * (n : ℝ) ^ (-((c + d + 1 : ℕ) : ℤ)) :=
        mul_lt_mul_of_pos_left hfn (pow_pos hnpos _)
    _ = (n : ℝ) ^ (-(c : ℤ)) := by
        rw [← zpow_natCast, ← zpow_add₀ hnpos.ne']
        congr 1
        omega

/-- Definition 8 (Discrete Logarithm experiment, Section 2.3): for a cyclic group `G` of prime
order `p` with generator `g`, sample $\alpha \leftarrow \mathbb{F}_p \setminus \{0\}$ uniformly
and check whether adversary `B` recovers $\alpha$ from $g^\alpha$. -/
noncomputable def dlogExperiment {G : Type*} [Group G] (p : ℕ) [Fact p.Prime]
    (g : G) (B : G → PMF (ZMod p)) : PMF Bool :=
  (PMF.uniformFintype (ZMod p)ˣ).bind fun α ↦
    (B (g ^ (α : ZMod p).val)).map fun α' ↦ decide (α' = (α : ZMod p))

theorem dlogExperiment_def {G : Type*} [Group G] (p : ℕ) [Fact p.Prime]
    (g : G) (B : G → PMF (ZMod p)) :
    dlogExperiment p g B =
      (PMF.uniformFintype (ZMod p)ˣ).bind fun α ↦
        (B (g ^ (α : ZMod p).val)).map fun α' ↦ decide (α' = (α : ZMod p)) := by
  rfl

/-- Definition 8 (Discrete Logarithm advantage $\mathrm{Adv}_{\mathcal{B}}^{\mathrm{DLog}}$):
probability that `B` finds $\alpha \in \mathbb{F}_p \setminus \{0\}$ given $g^\alpha$. -/
noncomputable def dlogAdvantage {G : Type*} [Group G] (p : ℕ) [Fact p.Prime]
    (g : G) (B : G → PMF (ZMod p)) : ℝ :=
  ((dlogExperiment p g B) true).toReal

theorem dlogAdvantage_def {G : Type*} [Group G] (p : ℕ) [Fact p.Prime]
    (g : G) (B : G → PMF (ZMod p)) :
    dlogAdvantage p g B = ((dlogExperiment p g B) true).toReal := by
  rfl

theorem dlogAdvantage_nonneg {G : Type*} [Group G] (p : ℕ) [Fact p.Prime]
    (g : G) (B : G → PMF (ZMod p)) :
    0 ≤ dlogAdvantage p g B :=
  ENNReal.toReal_nonneg

/-- Non-vacuity benchmark for `dlogAdvantage`: a random guesser uniform on `(ZMod p)ˣ` achieves
exact DLog advantage `1 / (p - 1)`. -/
theorem dlogAdvantage_uniformGuess_eq {G : Type*} [Group G] (p : ℕ) [Fact p.Prime] (g : G) :
    dlogAdvantage p g (fun _ ↦ (PMF.uniformFintype (ZMod p)ˣ).map Units.val) =
      (1 : ℝ) / ((p : ℝ) - 1) := by
  rw [dlogAdvantage, dlogExperiment]
  have hinner :
      ∀ α : (ZMod p)ˣ,
        (((PMF.uniformFintype (ZMod p)ˣ).map Units.val).map
          fun α' ↦ decide (α' = (α : ZMod p))) true =
        ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro α
    rw [PMF.map_comp, PMF.map_apply, tsum_eq_single α]
    · simp [PMF.uniformFintype_apply, ZMod.card_units_eq_totient,
        Nat.totient_prime (Fact.out : p.Prime)]
    · intro β hβ
      have hne : (β : ZMod p) ≠ (α : ZMod p) := fun h ↦ hβ (Units.ext h)
      simp [hne]
  rw [PMF.bind_apply]
  have hsum :
      (∑' α : (ZMod p)ˣ,
          (PMF.uniformFintype (ZMod p)ˣ) α *
            (((PMF.uniformFintype (ZMod p)ˣ).map Units.val).map
              fun α' ↦ decide (α' = (α : ZMod p))) true) =
        ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    simp_rw [hinner]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [hsum, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Nat.cast_sub (Fact.out : p.Prime).one_lt.le, Nat.cast_one, one_div]

end Papers.arxiv_2301_11730
