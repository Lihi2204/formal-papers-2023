module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Zentai, Mihail Plesa, Robin Frot, "A
   Multiparty Commutative Hashing Protocol based on the Discrete Logarithm Problem",
   arXiv:2311.17498, https://arxiv.org/abs/2311.17498. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.SecretSharing.Shamir
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
public import Papers.arxiv_2311_17498.ChaumVanHeijstPfitzmann
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.LinearAlgebra.Lagrange

/-!
# Threshold Multiparty Anonymization Protocol and Two-Party Multiplication (Section 7)

Formalization of Section 7 of Zentai, Plesa, and Frot,
*A Multiparty Commutative Hashing Protocol based on the Discrete Logarithm Problem*
(`arXiv:2311.17498`, `main.tex:383-442`).

## Main definitions

* `Papers.arxiv_2311_17498.MultiplyTranscript`, `multiplyProtocol`: the 6-step Two-Party
  Multiplication Protocol `Multiply(x, y)` (`main.tex:422-436`).
* `Papers.arxiv_2311_17498.thresholdLagrangeWeight`, `thresholdProtocolRun`: the Multiparty
  Threshold Anonymization Protocol (`main.tex:391-416`) over any `PrimeOrderGroupFamily`, reusing
  `Cslib.Crypto.Protocols.SecretSharing.Shamir`.

## Main results

* `Papers.arxiv_2311_17498.lagrangeWeightAtZero_eq_prod` and `shamir_reconstruct_eq_sum_prod`:
  explicit product formula `ℓᵢ = ∏_{j ≠ i} xⱼ / (xⱼ - xᵢ)` and Shamir reconstruction
  `s₀ = ∑ᵢ f(xᵢ) · ℓᵢ` (`main.tex:386-387`).
* `Papers.arxiv_2311_17498.lagrange_factor_eq_inv_one_sub`, `div_eq_prod_adjacent_quotients`,
  `div_eq_inv_prod_adjacent_quotients`: quotient and telescoping-product identities enabling the
  server to compute every `ℓᵢ` from adjacent quotients `x_{k+1} / x_k` (`main.tex:419-420`).
* `Papers.arxiv_2311_17498.multiplyProtocol_correct`, `multiplyProtocol_p1_view_uniform`,
  `multiplyProtocol_p2_view_uniform`, `multiplyProtocol_server_view_eq_of_mul_eq`: correctness and
  perfect information-theoretic view secrecy of `Multiply(x, y)` (`main.tex:422-436`).
* `Papers.arxiv_2311_17498.thresholdProtocolRun_honest`,
  `thresholdProtocolRun_subset_and_owner_independent`,
  `thresholdProtocol_unauthorized_privacy`, `thresholdProtocol_doublePlaintext_honest`,
  `thresholdProtocol_corruptedServer_test_iff`, `thresholdProtocol_randomMask_uniform`:
  correctness (`main.tex:412`), coalition and data-owner independence, unauthorized-coalition
  secrecy, doubled plaintext space (`main.tex:441`), and corrupted-server brute-force / group-key
  masking analysis (`main.tex:439`).
* `Papers.arxiv_2311_17498.thresholdProtocol_primitiveRoot_counterexample`: compiling
  counterexample showing that the product equation (`main.tex:412`) fails under literal
  Definition 7 primitive roots of order `2q = p - 1`, confirming why the order-`q` subgroup
  (or prime-order elliptic curve) is required.
-/

public section

namespace Papers.arxiv_2311_17498

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing Cslib.Probability
open scoped BigOperators

/-! ### Shamir Secret Sharing and Explicit Lagrange Weights (`main.tex:384-387`) -/

/-- Explicit product formula for `Shamir.Polynomial.lagrangeWeightAtZero` (`main.tex:387`):
`ℓᵢ = ∏_{j ≠ i} xⱼ / (xⱼ - xᵢ)`. -/
public theorem lagrangeWeightAtZero_eq_prod {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (x : ι → F) (i : ι) :
    Shamir.Polynomial.lagrangeWeightAtZero x i =
      ∏ j ∈ Finset.univ.erase i, x j / (x j - x i) := by
  have h1 : Shamir.Polynomial.lagrangeWeightAtZero x i =
      Shamir.Polynomial.reconstruct x (Pi.single i (1 : F)) := by
    rw [Shamir.Polynomial.reconstruct_single, one_mul]
  rw [h1]
  have h2 : Shamir.Polynomial.reconstruct x (Pi.single i (1 : F)) =
      (@Lagrange.interpolate _ _ _ (Classical.decEq ι) Finset.univ x
        (Pi.single i (1 : F))).constantCoeff := rfl
  rw [h2, @Lagrange.interpolate_apply _ _ _ (Classical.decEq ι), Polynomial.constantCoeff_apply,
    Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_evalRingHom, map_sum]
  rw [Finset.sum_eq_single i
    (fun j _ hji ↦ by
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Pi.single_eq_of_ne hji, zero_mul])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Pi.single_eq_same, one_mul]
  rw [@Lagrange.eval_basis _ _ _ (Classical.decEq ι)]
  have herase : @Finset.erase ι (Classical.decEq ι) Finset.univ i = Finset.univ.erase i := by
    congr 1
    exact Subsingleton.elim _ _
  rw [herase]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [zero_sub, ← neg_div_neg_eq, neg_neg, neg_sub]

/-- **Shamir secret-sharing reconstruction via explicit Lagrange weights (`main.tex:386-387`)**:
for any authorized subset `Q` (`params.threshold + 1 ≤ Q.card`),
`s₀ = ∑ i ∈ Q.attach, share params coeffs s₀ i.1 * ∏ j ∈ Q.attach.erase i, xⱼ / (xⱼ - xᵢ)`. -/
public theorem shamir_reconstruct_eq_sum_prod {F Party : Type*} [Field F] [Fintype Party]
    [DecidableEq Party] (params : Shamir.Params F Party) (coeffs : Shamir.Randomness params)
    (s₀ : F) {Q : Finset Party} (hQ : Shamir.authorized params Q) :
    s₀ = ∑ i : Q,
      Shamir.share params coeffs s₀ i.1 *
        ∏ j ∈ Finset.univ.erase i, params.point j.1 / (params.point j.1 - params.point i.1) := by
  have hrec := Shamir.reconstruct_share_eq_secret params coeffs s₀ hQ
  have hpoly : Shamir.reconstruct params Q (fun i : Q ↦ Shamir.share params coeffs s₀ i.1) =
      Shamir.Polynomial.reconstruct (fun i : Q ↦ params.point i.1)
        (fun i : Q ↦ Shamir.share params coeffs s₀ i.1) := rfl
  conv_lhs => rw [← hrec]
  rw [hpoly, Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lagrangeWeightAtZero_eq_prod]

/-! ### Lagrange Quotient and Telescoping Product Identities (`main.tex:419-420`) -/

/-- **Lagrange factor inversion identity (`main.tex:419`)**:
for nonzero `xᵢ ≠ xⱼ` in a field `F`, `xᵢ / (xᵢ - xⱼ) = (1 - xᵢ⁻¹ * xⱼ)⁻¹`. -/
public theorem lagrange_factor_eq_inv_one_sub {F : Type*} [Field F] {xi xj : F}
    (hxi : xi ≠ 0) (hne : xi ≠ xj) :
    xi / (xi - xj) = (1 - xi⁻¹ * xj)⁻¹ := by
  have hsub : xi - xj ≠ 0 := sub_ne_zero.mpr hne
  have hfac : 1 - xi⁻¹ * xj = (xi - xj) / xi := by
    field_simp [hxi]
  rw [hfac, inv_div]

/-- **Telescoping quotient product (`main.tex:420`)**:
for `i ≤ j` and nonzero `x k` for all `i ≤ k ≤ j`,
`x j / x i = ∏ k ∈ Finset.Ico i j, x (k + 1) / x k`. -/
public theorem div_eq_prod_adjacent_quotients {F : Type*} [Field F] (x : ℕ → F) {i j : ℕ}
    (hij : i ≤ j) (hnz : ∀ k, i ≤ k → k ≤ j → x k ≠ 0) :
    x j / x i = ∏ k ∈ Finset.Ico i j, x (k + 1) / x k := by
  induction j, hij using Nat.le_induction with
  | base =>
      simp [div_self (hnz i le_rfl le_rfl)]
  | succ m hm ih =>
      rw [Finset.prod_Ico_succ_top hm,
        ← ih (fun k hk1 hk2 ↦ hnz k hk1 (Nat.le_succ_of_le hk2))]
      have hxm : x m ≠ 0 := hnz m hm (Nat.le_succ m)
      have hxi : x i ≠ 0 := hnz i le_rfl (Nat.le_succ_of_le hm)
      field_simp [hxm, hxi]

/-- Companion telescoping quotient identity for `j ≤ i`:
`x j / x i = (∏ k ∈ Finset.Ico j i, x (k + 1) / x k)⁻¹`. -/
public theorem div_eq_inv_prod_adjacent_quotients {F : Type*} [Field F] (x : ℕ → F) {i j : ℕ}
    (hji : j ≤ i) (hnz : ∀ k, j ≤ k → k ≤ i → x k ≠ 0) :
    x j / x i = (∏ k ∈ Finset.Ico j i, x (k + 1) / x k)⁻¹ := by
  rw [← div_eq_prod_adjacent_quotients x hji hnz, inv_div]

/-- Computing each Lagrange factor `x_j / (x_j - x_i)` purely from adjacent quotients
`q k = x (k + 1) / x k` (`main.tex:405, 419-420`). -/
public theorem lagrange_factor_from_adjacent_quotients {F : Type*} [Field F] (x : ℕ → F)
    {i j : ℕ} (hne : x j ≠ x i) (hnz : ∀ k, min i j ≤ k → k ≤ max i j → x k ≠ 0) :
    x j / (x j - x i) =
      if j ≤ i then
        (1 - ∏ k ∈ Finset.Ico j i, x (k + 1) / x k)⁻¹
      else
        (1 - (∏ k ∈ Finset.Ico i j, x (k + 1) / x k)⁻¹)⁻¹ := by
  have hxj : x j ≠ 0 := hnz j (min_le_right i j) (le_max_right i j)
  rw [lagrange_factor_eq_inv_one_sub hxj hne, inv_mul_eq_div]
  split_ifs with hji
  · rw [div_eq_prod_adjacent_quotients x hji fun k hk1 hk2 ↦
      hnz k (by omega) (by omega)]
  · have hij : i ≤ j := by omega
    rw [div_eq_inv_prod_adjacent_quotients x hij fun k hk1 hk2 ↦
      hnz k (by omega) (by omega)]

/-! ### Two-Party Multiplication Protocol `Multiply(x, y)` (`main.tex:422-436`) -/

/-- Complete 6-step transcript of the Two-Party Multiplication Protocol `Multiply(x, y)`
(`main.tex:422-436`). -/
@[ext]
public structure MultiplyTranscript (F : Type*) where
  /-- Step 2 (`P₁ → P₂`): `r₁ * x`. -/
  m₁ : F
  /-- Step 2 (`P₂ → S`): `r₁ * x * r₂ * y`. -/
  m₂ : F
  /-- Step 3 (`S → P₁`): `rS * r₁ * x * r₂ * y`. -/
  m₃ : F
  /-- Step 4 (`P₁ → P₂`): `r₁⁻¹ * m₃ = rS * x * r₂ * y`. -/
  m₄ : F
  /-- Step 5 (`P₂ → S`): `r₂⁻¹ * m₄ = rS * x * y`. -/
  m₅ : F
  /-- Step 6 (`S` output): `rS⁻¹ * m₅ = x * y`. -/
  out : F

/-- Execute the 6-step `Multiply(x, y)` protocol (`main.tex:422-436`) over a field `F` with
nonzero blinding factors `r₁, r₂, rS : Fˣ`. -/
public def multiplyProtocol {F : Type*} [Field F] (x y : F) (r₁ r₂ rS : Fˣ) :
    MultiplyTranscript F :=
  let m₁ := (r₁ : F) * x
  let m₂ := m₁ * (r₂ : F) * y
  let m₃ := (rS : F) * m₂
  let m₄ := ((r₁⁻¹ : Fˣ) : F) * m₃
  let m₅ := ((r₂⁻¹ : Fˣ) : F) * m₄
  let out := ((rS⁻¹ : Fˣ) : F) * m₅
  ⟨m₁, m₂, m₃, m₄, m₅, out⟩

/-- **Correctness of `Multiply(x, y)` (`main.tex:428-433`)**: for any `x, y : F` and any nonzero
randomizers `r₁, r₂, rS : Fˣ`, the server's final output is `x * y`. -/
public theorem multiplyProtocol_correct {F : Type*} [Field F] (x y : F) (r₁ r₂ rS : Fˣ) :
    (multiplyProtocol x y r₁ r₂ rS).out = x * y := by
  simp only [multiplyProtocol, Units.val_inv_eq_inv_val]
  have h1 : (r₁ : F) ≠ 0 := r₁.ne_zero
  have h2 : (r₂ : F) ≠ 0 := r₂.ne_zero
  have hS : (rS : F) ≠ 0 := rS.ne_zero
  field_simp [h1, h2, hS]

/-- Intermediate message formulas of `Multiply(x, y)` (`main.tex:431-432`). -/
public theorem multiplyProtocol_m₄_eq {F : Type*} [Field F] (x y : F) (r₁ r₂ rS : Fˣ) :
    (multiplyProtocol x y r₁ r₂ rS).m₄ = (rS : F) * x * (r₂ : F) * y := by
  simp only [multiplyProtocol, Units.val_inv_eq_inv_val]
  have h1 : (r₁ : F) ≠ 0 := r₁.ne_zero
  field_simp [h1]

/-- Step 5 intermediate message formula (`main.tex:432`). -/
public theorem multiplyProtocol_m₅_eq {F : Type*} [Field F] (x y : F) (r₁ r₂ rS : Fˣ) :
    (multiplyProtocol x y r₁ r₂ rS).m₅ = (rS : F) * x * y := by
  simp only [multiplyProtocol, Units.val_inv_eq_inv_val]
  have h1 : (r₁ : F) ≠ 0 := r₁.ne_zero
  have h2 : (r₂ : F) ≠ 0 := r₂.ne_zero
  field_simp [h1, h2]

/-- **Perfect secrecy of `P₁`'s view in `Multiply(x, y)`**: for nonzero inputs `x, y : Fˣ` over a
finite field `F`, the incoming message `m₃` received by `P₁` under uniform `(r₁, r₂, rS) ∈ (Fˣ)³`
is uniformly distributed on `Fˣ` (and hence completely independent of `y`). -/
public theorem multiplyProtocol_p1_view_uniform {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (x y : Fˣ) :
    (PMF.uniformOfFintype (Fˣ × Fˣ × Fˣ)).map
      (fun r ↦ (r.2.2 * r.1 * x * r.2.1 * y : Fˣ)) = PMF.uniformOfFintype Fˣ := by
  rw [← PMF.uniformOfFintype_prod, ← PMF.uniformOfFintype_prod, PMF.map_bind]
  have hinner (r₁ r₂ : Fˣ) :
      (PMF.uniformOfFintype Fˣ).map (fun rS ↦ rS * r₁ * x * r₂ * y) =
        PMF.uniformOfFintype Fˣ := by
    have heq : (fun rS : Fˣ ↦ rS * r₁ * x * r₂ * y) =
        Equiv.mulRight (r₁ * x * r₂ * y) := by
      ext rS
      simp [mul_assoc]
    rw [heq]
    exact PMF.uniformOfFintype_map_equiv _
  have hmid (r₁ : Fˣ) :
      ((PMF.uniformOfFintype Fˣ).bind fun r₂ ↦
        (PMF.uniformOfFintype Fˣ).map fun rS ↦ (r₁, r₂, rS)).map
          (fun r : Fˣ × Fˣ × Fˣ ↦ r.2.2 * r.1 * x * r.2.1 * y) =
      PMF.uniformOfFintype Fˣ := by
    rw [PMF.map_bind]
    have hstep : (fun r₂ : Fˣ ↦
        ((PMF.uniformOfFintype Fˣ).map fun rS ↦ (r₁, r₂, rS)).map
          (fun r : Fˣ × Fˣ × Fˣ ↦ r.2.2 * r.1 * x * r.2.1 * y)) =
        fun _ ↦ PMF.uniformOfFintype Fˣ := by
      funext r₂
      rw [PMF.map_comp]
      exact hinner r₁ r₂
    rw [hstep, PMF.bind_const]
  have houter :
      (fun r₁ : Fˣ ↦
        (((PMF.uniformOfFintype Fˣ).bind fun r₂ ↦
          (PMF.uniformOfFintype Fˣ).map fun rS ↦ (r₂, rS)).map (Prod.mk r₁)).map
          (fun r : Fˣ × Fˣ × Fˣ ↦ r.2.2 * r.1 * x * r.2.1 * y)) =
      fun _ ↦ PMF.uniformOfFintype Fˣ := by
    funext r₁
    conv_rhs => rw [← hmid r₁]
    rw [PMF.map_comp, PMF.map_bind, PMF.map_bind]
    congr 1; funext r₂
    rw [PMF.map_comp, PMF.map_comp]
    rfl
  rw [houter, PMF.bind_const]

/-- **Perfect secrecy of `P₂`'s view in `Multiply(x, y)`**: for nonzero inputs `x, y : Fˣ` over a
finite field `F`, `P₂`'s incoming messages `(m₁, m₄) = (r₁ * x, rS * x * r₂ * y)` under uniform
`(r₁, r₂, rS) ∈ (Fˣ)³` are uniformly distributed on `Fˣ × Fˣ` (completely independent of `x`). -/
public theorem multiplyProtocol_p2_view_uniform {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (x y : Fˣ) :
    (PMF.uniformOfFintype (Fˣ × Fˣ × Fˣ)).map
      (fun r ↦ (r.1 * x, r.2.2 * x * r.2.1 * y)) = PMF.uniformOfFintype (Fˣ × Fˣ) := by
  -- Reparametrize `(r₁, r₂, rS) ↦ (r₁ * x, r₂, rS * (x * r₂ * y))`.
  let φ : (Fˣ × Fˣ × Fˣ) ≃ (Fˣ × Fˣ × Fˣ) :=
    { toFun := fun r ↦ (r.1 * x, r.2.1, r.2.2 * x * r.2.1 * y)
      invFun := fun s ↦ (s.1 * x⁻¹, s.2.1, s.2.2 * (x * s.2.1 * y)⁻¹)
      left_inv := fun ⟨r₁, r₂, rS⟩ ↦ by
        ext <;> simp [mul_assoc]
      right_inv := fun ⟨s₁, s₂, sS⟩ ↦ by
        ext <;> simp [mul_assoc] }
  have hcomp : (fun r : Fˣ × Fˣ × Fˣ ↦ (r.1 * x, r.2.2 * x * r.2.1 * y)) =
      (fun s : Fˣ × Fˣ × Fˣ ↦ (s.1, s.2.2)) ∘ φ := by
    funext ⟨r₁, r₂, rS⟩
    rfl
  rw [hcomp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv φ]
  let ψ : (Fˣ × Fˣ × Fˣ) ≃ ((Fˣ × Fˣ) × Fˣ) :=
    { toFun := fun s ↦ ((s.1, s.2.2), s.2.1)
      invFun := fun t ↦ (t.1.1, t.2, t.1.2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hproj : (fun s : Fˣ × Fˣ × Fˣ ↦ (s.1, s.2.2)) = Prod.fst ∘ ψ := rfl
  rw [hproj, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv ψ, PMF.uniformOfFintype_prod_map_fst]

/-- **Perfect secrecy of the server `S`'s view in `Multiply(x, y)`**: for any two nonzero input
pairs `(x, y)` and `(x', y')` with the same product `x * y = x' * y'`, the server's incoming
messages `(m₂, m₅) = (r₁ * r₂ * (x * y), rS * (x * y))` have the exact same distribution
(the server learns nothing about `x` and `y` beyond their product `x * y`). -/
public theorem multiplyProtocol_server_view_eq_of_mul_eq {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {x y x' y' : Fˣ} (hprod : x * y = x' * y') :
    (PMF.uniformOfFintype (Fˣ × Fˣ × Fˣ)).map
      (fun r ↦ (r.1 * x * r.2.1 * y, r.2.2 * x * y)) =
    (PMF.uniformOfFintype (Fˣ × Fˣ × Fˣ)).map
      (fun r ↦ (r.1 * x' * r.2.1 * y', r.2.2 * x' * y')) := by
  congr 1
  funext ⟨r₁, r₂, rS⟩
  ext
  · calc
      ((r₁ * x * r₂ * y : Fˣ) : F) = (r₁ : F) * (r₂ : F) * ((x * y : Fˣ) : F) := by
        simp; ring
      _ = (r₁ : F) * (r₂ : F) * ((x' * y' : Fˣ) : F) := by rw [hprod]
      _ = ((r₁ * x' * r₂ * y' : Fˣ) : F) := by simp; ring
  · calc
      ((rS * x * y : Fˣ) : F) = (rS : F) * ((x * y : Fˣ) : F) := by simp [mul_assoc]
      _ = (rS : F) * ((x' * y' : Fˣ) : F) := by rw [hprod]
      _ = ((rS * x' * y' : Fˣ) : F) := by simp [mul_assoc]

/-! ### Multiparty Threshold Anonymization Protocol (`main.tex:389-416, 439-441`) -/

/-- Lagrange interpolation weight `ℓᵢ` computed by the server for participant `i ∈ Q` in Step 5
of the Threshold Protocol (`main.tex:405`). -/
public noncomputable def thresholdLagrangeWeight {F Party : Type*} [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (Q : Finset Party) (i : Q) : F :=
  Shamir.Polynomial.lagrangeWeightAtZero (fun j : Q ↦ params.point j.1) i

/-- Execution of Steps 4–8 of the Multiparty Threshold Anonymization Protocol (`main.tex:391-416`)
over any `PrimeOrderGroupFamily` `F`: given Shamir sharings `(coeffsF, coeffsG)` of secrets
`(s₀, t₀)` over `ZMod (F.order d)`, a coalition `Q : Finset Party` with data owner `owner : Q`,
plaintext `m : ZMod (F.order d)`, and nonce vectors `sentNonces, recvNonces : Q → Nonce`,
the server checks nonce equality and outputs `some (∑ i : Q, hᵢ)` (or `none` on mismatch). -/
public noncomputable def thresholdProtocolRun {Party Nonce : Type*} [Fintype Party]
    [DecidableEq Party] [DecidableEq Nonce] (F : PrimeOrderGroupFamily) (d : F.Desc)
    (h : F.Carrier d) (params : Shamir.Params (ZMod (F.order d)) Party)
    (coeffsF coeffsG : Shamir.Randomness params) (s₀ t₀ : ZMod (F.order d))
    (Q : Finset Party) (owner : Q) (m : ZMod (F.order d))
    (sentNonces recvNonces : Q → Nonce) : Option (F.Carrier d) :=
  if ∀ i : Q, recvNonces i = sentNonces i then
    some (∑ i : Q,
      let ℓi := thresholdLagrangeWeight params Q i
      let fi := Shamir.share params coeffsF s₀ i.1
      let gi := Shamir.share params coeffsG t₀ i.1
      primeOrderHash F d h (if i = owner then m + fi * ℓi else fi * ℓi) (gi * ℓi))
  else
    none

/-- **Correctness of the Multiparty Threshold Anonymization Protocol (`main.tex:412`)**:
for any authorized coalition `Q` (`params.threshold + 1 ≤ Q.card`), any data owner `owner : Q`,
and matching nonces, the server's output equals `primeOrderHash F d h (m + s₀) t₀`
(written multiplicatively, `a ^ (m + s₀) * b ^ t₀`). -/
public theorem thresholdProtocolRun_honest {Party Nonce : Type*} [Fintype Party]
    [DecidableEq Party] [DecidableEq Nonce]
    (F : PrimeOrderGroupFamily) (d : F.Desc) (h : F.Carrier d)
    (params : Shamir.Params (ZMod (F.order d)) Party)
    (coeffsF coeffsG : Shamir.Randomness params) (s₀ t₀ : ZMod (F.order d))
    {Q : Finset Party} (hQ : Shamir.authorized params Q) (owner : Q) (m : ZMod (F.order d))
    (nonces : Q → Nonce) :
    thresholdProtocolRun F d h params coeffsF coeffsG s₀ t₀ Q owner m nonces nonces =
      some (primeOrderHash F d h (m + s₀) t₀) := by
  simp only [thresholdProtocolRun, implies_true, ↓reduceIte]
  congr 1
  have hsum_hash :
      (∑ i : Q,
        primeOrderHash F d h
          (if i = owner then m +
            Shamir.share params coeffsF s₀ i.1 * thresholdLagrangeWeight params Q i
            else Shamir.share params coeffsF s₀ i.1 * thresholdLagrangeWeight params Q i)
          (Shamir.share params coeffsG t₀ i.1 * thresholdLagrangeWeight params Q i)) =
      primeOrderHash F d h
        (∑ i : Q,
          if i = owner then m +
            Shamir.share params coeffsF s₀ i.1 * thresholdLagrangeWeight params Q i
          else Shamir.share params coeffsF s₀ i.1 * thresholdLagrangeWeight params Q i)
        (∑ i : Q, Shamir.share params coeffsG t₀ i.1 * thresholdLagrangeWeight params Q i) :=
    primeOrderHash_sum Finset.univ F d h _ _
  rw [hsum_hash]
  have hf_rec :
      ∑ i : Q, Shamir.share params coeffsF s₀ i.1 * thresholdLagrangeWeight params Q i = s₀ := by
    have h := shamir_reconstruct_eq_sum_prod params coeffsF s₀ hQ
    conv_rhs => rw [h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [thresholdLagrangeWeight, lagrangeWeightAtZero_eq_prod]
  have hg_rec :
      ∑ i : Q, Shamir.share params coeffsG t₀ i.1 * thresholdLagrangeWeight params Q i = t₀ := by
    have h := shamir_reconstruct_eq_sum_prod params coeffsG t₀ hQ
    conv_rhs => rw [h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [thresholdLagrangeWeight, lagrangeWeightAtZero_eq_prod]
  have hfirst :
      (∑ i : Q,
        if i = owner then m +
          Shamir.share params coeffsF s₀ i.1 * thresholdLagrangeWeight params Q i
        else Shamir.share params coeffsF s₀ i.1 * thresholdLagrangeWeight params Q i) =
      m + s₀ := by
    have hfun :
        (fun i : Q ↦
          if i = owner then m +
            Shamir.share params coeffsF s₀ i.1 * thresholdLagrangeWeight params Q i
          else Shamir.share params coeffsF s₀ i.1 * thresholdLagrangeWeight params Q i) =
        fun i : Q ↦ (if i = owner then m else 0) +
          Shamir.share params coeffsF s₀ i.1 * thresholdLagrangeWeight params Q i := by
      ext i
      by_cases hi : i = owner <;> simp [hi]
    rw [hfun, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hf_rec]
  rw [hfirst, hg_rec]

/-- **Subset and data-owner independence of the Threshold Protocol (`main.tex:384, 412`)**:
any two authorized subsets `Q₁, Q₂` and any two data owners `o₁ : Q₁`, `o₂ : Q₂` yield the
exact same anonymous hash value `h(m + s₀, t₀)`. -/
public theorem thresholdProtocolRun_subset_and_owner_independent
    {Party Nonce : Type*} [Fintype Party] [DecidableEq Party] [DecidableEq Nonce]
    (F : PrimeOrderGroupFamily) (d : F.Desc) (h : F.Carrier d)
    (params : Shamir.Params (ZMod (F.order d)) Party)
    (coeffsF coeffsG : Shamir.Randomness params) (s₀ t₀ : ZMod (F.order d))
    {Q₁ Q₂ : Finset Party} (hQ₁ : Shamir.authorized params Q₁) (hQ₂ : Shamir.authorized params Q₂)
    (o₁ : Q₁) (o₂ : Q₂) (m : ZMod (F.order d))
    (nonces₁ : Q₁ → Nonce) (nonces₂ : Q₂ → Nonce) :
    thresholdProtocolRun F d h params coeffsF coeffsG s₀ t₀ Q₁ o₁ m nonces₁ nonces₁ =
      thresholdProtocolRun F d h params coeffsF coeffsG s₀ t₀ Q₂ o₂ m nonces₂ nonces₂ := by
  rw [thresholdProtocolRun_honest F d h params coeffsF coeffsG s₀ t₀ hQ₁ o₁ m nonces₁,
    thresholdProtocolRun_honest F d h params coeffsF coeffsG s₀ t₀ hQ₂ o₂ m nonces₂]

/-- **Unauthorized-coalition secrecy of the Threshold Protocol (`main.tex:384-388`)**:
any coalition `I` of size at most `params.threshold` (`< k`) receives uniformly random Shamir
shares `(f(xᵢ), g(xᵢ))` completely independent of `(s₀, t₀)`, directly reusing
`Cslib.Crypto.Protocols.SecretSharing.Shamir.uniformOfFintype_map_restrict_share`. -/
public theorem thresholdProtocol_unauthorized_privacy {Party : Type*} [Fintype Party]
    [DecidableEq Party] (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : Shamir.Params (ZMod (F.order d)) Party)
    (I : Finset Party) (hI : I.card ≤ params.threshold) (s₀ t₀ : ZMod (F.order d)) :
    (PMF.uniformOfFintype (Shamir.Randomness params × Shamir.Randomness params)).map
      (fun c ↦
        ((fun i : I ↦ Shamir.share params c.1 s₀ i.1),
         (fun i : I ↦ Shamir.share params c.2 t₀ i.1))) =
    PMF.uniformOfFintype ((I → ZMod (F.order d)) × (I → ZMod (F.order d))) := by
  rw [← PMF.uniformOfFintype_prod, ← PMF.uniformOfFintype_prod, PMF.map_bind]
  have hF := Shamir.uniformOfFintype_map_restrict_share params I hI s₀
  have hG := Shamir.uniformOfFintype_map_restrict_share params I hI t₀
  calc
    (PMF.uniformOfFintype (Shamir.Randomness params)).bind (fun c₁ ↦
      ((PMF.uniformOfFintype (Shamir.Randomness params)).map (Prod.mk c₁)).map
        fun c ↦ ((fun i : I ↦ Shamir.share params c.1 s₀ i.1),
          (fun i : I ↦ Shamir.share params c.2 t₀ i.1)))
        = (PMF.uniformOfFintype (Shamir.Randomness params)).bind (fun c₁ ↦
            ((PMF.uniformOfFintype (Shamir.Randomness params)).map
              (fun c₂ (i : I) ↦ Shamir.share params c₂ t₀ i.1)).map
              (Prod.mk (fun i : I ↦ Shamir.share params c₁ s₀ i.1))) := by
          congr 1 with c₁
          rw [PMF.map_comp, PMF.map_comp]
          rfl
    _ = ((PMF.uniformOfFintype (Shamir.Randomness params)).map
          (fun c₁ (i : I) ↦ Shamir.share params c₁ s₀ i.1)).bind
          (fun σ₁ ↦ (PMF.uniformOfFintype (I → ZMod (F.order d))).map (Prod.mk σ₁)) := by
          rw [hG, PMF.bind_map]
          rfl
    _ = _ := by rw [hF]

/-- **Doubled plaintext space variant of the Threshold Protocol (`main.tex:441`)**:
when the data owner sends `h(m₁ + f(x₁) * ℓ₁, m₂ + g(x₁) * ℓ₁)` for `(m₁, m₂) ∈ (ZMod q)²`,
the honest server output equals `h(m₁ + s₀, m₂ + t₀)`. -/
public theorem thresholdProtocol_doublePlaintext_honest {Party : Type*} [Fintype Party]
    [DecidableEq Party] (F : PrimeOrderGroupFamily) (d : F.Desc) (h : F.Carrier d)
    (params : Shamir.Params (ZMod (F.order d)) Party)
    (coeffsF coeffsG : Shamir.Randomness params) (s₀ t₀ : ZMod (F.order d))
    {Q : Finset Party} (hQ : Shamir.authorized params Q) (owner : Q)
    (m₁ m₂ : ZMod (F.order d)) :
    (∑ i : Q,
      let ℓi := thresholdLagrangeWeight params Q i
      let fi := Shamir.share params coeffsF s₀ i.1
      let gi := Shamir.share params coeffsG t₀ i.1
      primeOrderHash F d h
        (if i = owner then m₁ + fi * ℓi else fi * ℓi)
        (if i = owner then m₂ + gi * ℓi else gi * ℓi)) =
      primeOrderHash F d h (m₁ + s₀) (m₂ + t₀) := by
  have hsum_hash :
      (∑ i : Q,
        primeOrderHash F d h
          (if i = owner then m₁ +
            Shamir.share params coeffsF s₀ i.1 * thresholdLagrangeWeight params Q i
            else Shamir.share params coeffsF s₀ i.1 * thresholdLagrangeWeight params Q i)
          (if i = owner then m₂ +
            Shamir.share params coeffsG t₀ i.1 * thresholdLagrangeWeight params Q i
            else Shamir.share params coeffsG t₀ i.1 * thresholdLagrangeWeight params Q i)) =
      primeOrderHash F d h
        (∑ i : Q,
          if i = owner then m₁ +
            Shamir.share params coeffsF s₀ i.1 * thresholdLagrangeWeight params Q i
          else Shamir.share params coeffsF s₀ i.1 * thresholdLagrangeWeight params Q i)
        (∑ i : Q,
          if i = owner then m₂ +
            Shamir.share params coeffsG t₀ i.1 * thresholdLagrangeWeight params Q i
          else Shamir.share params coeffsG t₀ i.1 * thresholdLagrangeWeight params Q i) :=
    primeOrderHash_sum Finset.univ F d h _ _
  rw [hsum_hash]
  have hrec (c : Shamir.Randomness params) (s m : ZMod (F.order d)) :
      (∑ i : Q,
        if i = owner then m + Shamir.share params c s i.1 * thresholdLagrangeWeight params Q i
        else Shamir.share params c s i.1 * thresholdLagrangeWeight params Q i) = m + s := by
    have hfun :
        (fun i : Q ↦
          if i = owner then m + Shamir.share params c s i.1 * thresholdLagrangeWeight params Q i
          else Shamir.share params c s i.1 * thresholdLagrangeWeight params Q i) =
        fun i : Q ↦ (if i = owner then m else 0) +
          Shamir.share params c s i.1 * thresholdLagrangeWeight params Q i := by
      ext i
      by_cases hi : i = owner <;> simp [hi]
    rw [hfun, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    congr 1
    have h := shamir_reconstruct_eq_sum_prod params c s hQ
    conv_rhs => rw [h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [thresholdLagrangeWeight, lagrangeWeightAtZero_eq_prod]
  rw [hrec coeffsF s₀ m₁, hrec coeffsG t₀ m₂]

/-- **Corrupted-server remark (`main.tex:439`)**: a corrupted server who knows `h(s₀, t₀)` can
test any candidate message `m'` against the output `y = h(m + s₀, t₀)` because
`y - h(s₀, t₀) = m' • g` holds if and only if `m' = m`. -/
public theorem thresholdProtocol_corruptedServer_test_iff (F : PrimeOrderGroupFamily) (d : F.Desc)
    (h : F.Carrier d) (s₀ t₀ m m' : ZMod (F.order d)) :
    primeOrderHash F d h (m + s₀) t₀ - primeOrderHash F d h s₀ t₀ = m' • F.generator d ↔
      m' = m := by
  rw [← F.pedersenCommit_sub, add_sub_cancel_right, sub_self]
  simp only [PrimeOrderGroupFamily.pedersenCommit, zero_smul, add_zero]
  exact ⟨fun heq ↦ (F.smul_generator_injective d heq).symm, fun heq ↦ by rw [heq]⟩

/-- **Group-key random masking mitigation (`main.tex:439`)**: multiplying a nonzero plaintext
`m ≠ 0` by a uniform nonzero shared secret `R : (ZMod (F.order d))ˣ` produces a uniformly
distributed nonzero scalar `(R : ZMod q) * m`, hiding `m` from a server that does not know `R`. -/
public theorem thresholdProtocol_randomMask_uniform (F : PrimeOrderGroupFamily) (d : F.Desc)
    (m : (ZMod (F.order d))ˣ) :
    (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map (fun R ↦ R * m) =
      PMF.uniformOfFintype (ZMod (F.order d))ˣ :=
  PMF.uniformOfFintype_map_equiv (Equiv.mulRight m)

/-- **Counterexample to the Section 7 product identity (`main.tex:412`) under literal Definition 7
primitive roots**: on `safePrimeParams7` (`p = 7, q = 3, a = 3, b = 5`) with `k = 2`, evaluation
points `x₁ = 1, x₂ = 2 ∈ ZMod 3`, constant Shamir polynomials `f(x) = 1` (`s₀ = 1`), `g(x) = 0`
(`t₀ = 0`), and `m = 0`, the Lagrange weights are `ℓ₁ = 2, ℓ₂ = 2 ∈ ZMod 3`, giving
`f(x₁) * ℓ₁ + f(x₂) * ℓ₂ = 2 + 2 = 1 = s₀` in `ZMod 3`, yet in `(ZMod 7)ˣ` the literal product
`h(m + f(x₁) * ℓ₁, g(x₁) * ℓ₁) * h(f(x₂) * ℓ₂, g(x₂) * ℓ₂) = 3² * 3² = 4 ≠ 3 =
  a^(m + s₀) * b^t₀`. -/
public theorem thresholdProtocol_primitiveRoot_counterexample :
    let ℓ₁ : ZMod 3 := 2 / (2 - 1)
    let ℓ₂ : ZMod 3 := 1 / (1 - 2)
    let s₀ : ZMod 3 := 1
    let t₀ : ZMod 3 := 0
    let m : ZMod 3 := 0
    (s₀ * ℓ₁ + s₀ * ℓ₂ = s₀) ∧
      cvhpHash safePrimeParams7 (m + s₀ * ℓ₁) (t₀ * ℓ₁) *
        cvhpHash safePrimeParams7 (s₀ * ℓ₂) (t₀ * ℓ₂) ≠
      cvhpHash safePrimeParams7 (m + s₀) t₀ := by
  have hℓ₁ : (2 : ZMod 3) / (2 - 1) = 2 := by
    rw [show (2 - 1 : ZMod 3) = 1 by decide, div_one]
  have hℓ₂ : (1 : ZMod 3) / (1 - 2) = 2 := by
    rw [show (1 - 2 : ZMod 3) = 2 by decide, one_div,
      inv_eq_of_mul_eq_one_right (by decide : (2 : ZMod 3) * 2 = 1)]
  dsimp only
  rw [hℓ₁, hℓ₂]
  decide

end Papers.arxiv_2311_17498
