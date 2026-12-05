module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Grierson, William J Buchanan, Craig
   Thomson, Baraq Ghaleb, Leandros Maglaras, Chris Eckl, "Scalable Multi-domain Trust
   Infrastructures for Segmented Networks", arXiv:2310.04898, https://arxiv.org/abs/2310.04898.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.SecretSharing.Shamir
public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Computational.PedersenCommitment
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Interpolation
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Lagrange

import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Threshold Secret Sharing, Feldman VSS, Pedersen VSS, and AVSS (Section 2.2 of arXiv:2310.04898)

Formalizes the threshold cryptographic primitives from Section 2.2
(`main.tex`, lines 99–127) of Grierson et al.,
*Scalable Multi-domain Trust Infrastructures for Segmented Networks* (`arXiv:2310.04898`):

1. **Shamir Secret Sharing** (`main.tex:104–108`): directly builds on `Cslib`'s
   `Cslib.Crypto.Protocols.SecretSharing.Shamir` and `CslibFrontier`'s `Shamir.Linear` /
   `Shamir.Interpolation` modules for `(t + 1, n)` secret reconstruction and information-theoretic
   privacy.
2. **Feldman Verifiable Secret Sharing (VSS)** (`main.tex:111–114`): polynomial commitments
   `c_i = a_i • g`, share verification completeness, soundness/uniqueness (`g ≠ 0`), secret
   reconstruction from verified shares, lack of hiding (`c_0 = s • g`), and a concrete
   counterexample (`feldman_literal_upper_bound_counterexample`) documenting the `t - 1` upper
   limit typo in `main.tex:113`.
3. **Pedersen Verifiable Secret Sharing (VSS)** (`main.tex:115–117`): hiding polynomial
   commitments `c_i = a_i • g + a'_i • h` (connected to `PrimeOrderGroupFamily.pedersenCommit`),
   completeness, unconditional hiding (`pedersenVSS_commit_uniform_hiding`), discrete-log binding
   extraction (`pedersenVSS_binding_extract_dlog`), and a concrete counterexample
   (`pedersenVSS_literal_commit_counterexample`) documenting the reused-coefficient commitment
   formula in `main.tex:117`.
4. **Asynchronous Verifiable Secret Sharing (AVSS)** (`main.tex:120–126`): bivariate polynomial
   sharing `f(x, y)` of degree `< k`, share/sub-share polynomial overlap consistency
   `a_j(x_ℓ) = b_ℓ(x_j)`, Lagrange recovery of share polynomials and secret `f(0, 0)`, and
   bivariate Pedersen commitment verification.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2310_04898

open Cslib.Crypto.Protocols.SecretSharing

/-! ### 1. Shamir Secret Sharing (`main.tex:104–108`) -/

section Shamir

variable {F Party : Type*} [Field F] [Fintype Party]

/-- Shamir `(t + 1, n)` secret recovery (`main.tex:108`): any authorized coalition of at least
`params.threshold + 1` parties recovers the secret `s` via Lagrange interpolation, directly
recalling `Cslib.Crypto.Protocols.SecretSharing.Shamir.reconstruct_share_eq_secret`. -/
theorem shamir_reconstruct_eq_secret (params : Shamir.Params F Party)
    (coeffs : Shamir.Randomness params) (secret : F) {s : Finset Party}
    (hs : Shamir.authorized params s) :
    Shamir.reconstruct params s (fun i : s => Shamir.share params coeffs secret i) = secret :=
  Shamir.reconstruct_share_eq_secret params coeffs secret hs

/-- Shamir perfect privacy (`main.tex:108`): any coalition of fewer than `t + 1` parties learns
nothing about the secret under a translation-invariant tail sampler, directly recalling
`Cslib.Crypto.Protocols.SecretSharing.Shamir.view_indist_of_tailSampler`. -/
theorem shamir_perfect_privacy (params : Shamir.Params F Party)
    (sampler : Shamir.TailSampler params) {s : Finset Party}
    (hs : ¬Shamir.authorized params s) (secret₀ secret₁ : F) :
    viewDistOf sampler.gen (Shamir.share params) s secret₀ =
      viewDistOf sampler.gen (Shamir.share params) s secret₁ :=
  Shamir.view_indist_of_tailSampler params sampler s hs secret₀ secret₁

/-- Under uniform tail coefficients over a finite field, any unauthorized coalition (`|I| ≤ t`)
observes uniformly distributed shares independent of the secret (`CslibFrontier`). -/
theorem shamir_unauthorized_marginal_uniform [Fintype F] [DecidableEq Party]
    (params : Shamir.Params F Party) (I : Finset Party) (hI : I.card ≤ params.threshold)
    (secret : F) :
    (Cslib.Probability.PMF.uniformOfFintype (Shamir.Randomness params)).map
        (fun coeffs (i : I) => Shamir.share params coeffs secret i) =
      Cslib.Probability.PMF.uniformOfFintype (I → F) :=
  Shamir.uniformOfFintype_map_restrict_share params I hI secret

/-- Unified coefficient vector `(s, z₁, ..., z_t)` of a degree-`≤ t` Shamir polynomial
`f(x) = s + z₁ x + ... + z_t x^t` (`main.tex:106`). -/
def sharingCoeff {α : Type*} {t : ℕ} (secret : α) (coeffs : Fin t → α) : Fin (t + 1) → α :=
  Fin.cases secret coeffs

/-- The `0`-th coefficient of `sharingCoeff secret coeffs` is `secret`. -/
@[simp] theorem sharingCoeff_zero {α : Type*} {t : ℕ} (secret : α) (coeffs : Fin t → α) :
    sharingCoeff secret coeffs 0 = secret := by
  rfl

/-- The `(i + 1)`-th coefficient of `sharingCoeff secret coeffs` is `coeffs i`. -/
@[simp] theorem sharingCoeff_succ {α : Type*} {t : ℕ} (secret : α) (coeffs : Fin t → α)
    (i : Fin t) :
    sharingCoeff secret coeffs i.succ = coeffs i := by
  rfl

/-- Evaluation of a Shamir sharing polynomial equals the explicit power sum over
`sharingCoeff secret coeffs`. -/
theorem shamir_share_eq_sum (params : Shamir.Params F Party)
    (coeffs : Shamir.Randomness params) (secret : F) (j : Party) :
    Shamir.share params coeffs secret j =
      ∑ i : Fin (params.threshold + 1),
        sharingCoeff secret coeffs i * params.point j ^ (i : ℕ) := by
  change (Shamir.Polynomial.sharingPolynomial secret
    (Shamir.Polynomial.tailPolynomial params.threshold coeffs)).eval (params.point j) = _
  rw [Shamir.Polynomial.sharingPolynomial_eval, Fin.sum_univ_succ]
  simp only [sharingCoeff_zero, Fin.val_zero, pow_zero, mul_one, sharingCoeff_succ,
    Fin.val_succ, pow_succ']
  congr 1
  have hdeg : (Shamir.Polynomial.tailPolynomial params.threshold coeffs).degree <
      params.threshold :=
    Shamir.Polynomial.tailPolynomial_degree_lt params.threshold coeffs
  have heval : (Shamir.Polynomial.tailPolynomial params.threshold coeffs).eval (params.point j) =
      ∑ i : Fin params.threshold, coeffs i * params.point j ^ (i : ℕ) := by
    by_cases h0 : Shamir.Polynomial.tailPolynomial params.threshold coeffs = 0
    · rw [h0, Polynomial.eval_zero]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      have hc : coeffs i = 0 := by
        rw [← Shamir.Polynomial.tailPolynomial_coeff params.threshold coeffs i, h0]
        simp
      rw [hc, zero_mul]
    · have hnat : (Shamir.Polynomial.tailPolynomial params.threshold coeffs).natDegree <
          params.threshold := by
        rw [Polynomial.degree_eq_natDegree h0] at hdeg
        exact_mod_cast hdeg
      rw [Polynomial.eval_eq_sum_range' hnat, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Shamir.Polynomial.tailPolynomial_coeff]
  rw [heval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end Shamir

/-! ### 2. Feldman Verifiable Secret Sharing (`main.tex:111–114`) -/

section FeldmanVSS

variable {q : ℕ} [Fact q.Prime] {Party G : Type*} [Fintype Party]
  [AddCommGroup G] [Module (ZMod q) G]

/-- Feldman polynomial commitment vector `c = (s • g, z₁ • g, ..., z_t • g)` (`main.tex:113`,
written additively in the `ZMod q`-module `G`). -/
def feldmanCommit {t : ℕ} (g : G) (secret : ZMod q) (coeffs : Fin t → ZMod q) :
    Fin (t + 1) → G :=
  fun i => sharingCoeff secret coeffs i • g

/-- The `0`-th Feldman commitment is `secret • g`. -/
@[simp] theorem feldmanCommit_zero {t : ℕ} (g : G) (secret : ZMod q) (coeffs : Fin t → ZMod q) :
    feldmanCommit g secret coeffs 0 = secret • g := by
  rfl

/-- The `(i + 1)`-th Feldman commitment is `coeffs i • g`. -/
@[simp] theorem feldmanCommit_succ {t : ℕ} (g : G) (secret : ZMod q) (coeffs : Fin t → ZMod q)
    (i : Fin t) :
    feldmanCommit g secret coeffs i.succ = coeffs i • g := by
  rfl

/-- Repaired Feldman share verification (`main.tex:113`, extending the upper bound from `t - 1`
to `t` and indexing the share by `j`): checks `∑_{i=0}^{t} x_j^i • c_i = μ_j • g`. -/
def feldmanVerify {t : ℕ} (g : G) (x : ZMod q) (c : Fin (t + 1) → G) (μ : ZMod q) : Prop :=
  ∑ i : Fin (t + 1), (x ^ (i : ℕ)) • c i = μ • g

/-- Characterization of Feldman share verification. -/
theorem feldmanVerify_iff {t : ℕ} (g : G) (x : ZMod q) (c : Fin (t + 1) → G) (μ : ZMod q) :
    feldmanVerify g x c μ ↔ ∑ i : Fin (t + 1), (x ^ (i : ℕ)) • c i = μ • g := by
  rfl

/-- Completeness of Feldman VSS (`main.tex:113`): every honest Shamir share verifies against the
dealer's polynomial commitment vector. -/
theorem feldman_verify_complete (params : Shamir.Params (ZMod q) Party) (g : G)
    (secret : ZMod q) (coeffs : Shamir.Randomness params) (j : Party) :
    feldmanVerify g (params.point j) (feldmanCommit g secret coeffs)
      (Shamir.share params coeffs secret j) := by
  rw [feldmanVerify_iff, shamir_share_eq_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [feldmanCommit, smul_smul, mul_comm]

/-- Soundness / share uniqueness of Feldman VSS: when `g ≠ 0`, any share `μ` passing Feldman
verification against `feldmanCommit g secret coeffs` equals the honest Shamir share. -/
theorem feldman_verify_sound (params : Shamir.Params (ZMod q) Party) (g : G) (hg : g ≠ 0)
    (secret : ZMod q) (coeffs : Shamir.Randomness params) (j : Party) (μ : ZMod q)
    (hver : feldmanVerify g (params.point j) (feldmanCommit g secret coeffs) μ) :
    μ = Shamir.share params coeffs secret j := by
  have hhon := feldman_verify_complete params g secret coeffs j
  rw [feldmanVerify_iff] at hver hhon
  have hsub : (μ - Shamir.share params coeffs secret j) • g = 0 := by
    rw [sub_smul, ← hver, ← hhon, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hg)

/-- Secret reconstruction from Feldman-verified shares (`main.tex:113`): any authorized coalition
whose received shares pass Feldman verification reconstructs the exact committed secret. -/
theorem feldman_reconstruct_of_verified (params : Shamir.Params (ZMod q) Party) (g : G)
    (hg : g ≠ 0) (secret : ZMod q) (coeffs : Shamir.Randomness params)
    {s : Finset Party} (hs : Shamir.authorized params s) (σ : s → ZMod q)
    (hver : ∀ i : s, feldmanVerify g (params.point i) (feldmanCommit g secret coeffs) (σ i)) :
    Shamir.reconstruct params s σ = secret := by
  have hσ : σ = fun i : s => Shamir.share params coeffs secret i := by
    funext i
    exact feldman_verify_sound params g hg secret coeffs i (σ i) (hver i)
  rw [hσ]
  exact Shamir.reconstruct_share_eq_secret params coeffs secret hs

/-- Lack of information-theoretic hiding in Feldman VSS (`main.tex:115`: "the Feldman scheme
doesn't completely hide the secret `s`, since `c_0 = g^s`"): distinct secrets yield distinct
`0`-th commitments whenever `g ≠ 0`. -/
theorem feldman_commit_zero_injective {t : ℕ} (g : G) (hg : g ≠ 0)
    (s₁ s₂ : ZMod q) (c₁ c₂ : Fin t → ZMod q)
    (heq : feldmanCommit g s₁ c₁ 0 = feldmanCommit g s₂ c₂ 0) :
    s₁ = s₂ := by
  simp only [feldmanCommit_zero] at heq
  have hsub : (s₁ - s₂) • g = 0 := by rw [sub_smul, heq, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hg)

/-- Concrete counterexample to the literal upper bound `t - 1` in `main.tex:113`
(`∏_{i=0}^{t-1} c_i^{j^i} = g^{μ_j}`): for `q = 5`, `t = 1`, `f(x) = 1 + 2 x`, and evaluation
point `x = 1`, the honest share is `μ = 3` whereas the truncated sum over `i < t` omits the
degree-`t` term and evaluates to `1 ≠ 3`. -/
theorem feldman_literal_upper_bound_counterexample :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let s : ZMod 5 := 1
    let coeffs : Fin 1 → ZMod 5 := fun _ => 2
    let c : Fin 2 → ZMod 5 := feldmanCommit (1 : ZMod 5) s coeffs
    let x : ZMod 5 := 1
    let μ : ZMod 5 := s + coeffs 0 * x
    (∑ i : Fin 1, (x ^ (i : ℕ)) • c i.castSucc) ≠ μ • (1 : ZMod 5) ∧
      feldmanVerify (1 : ZMod 5) x c μ := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  dsimp only
  refine ⟨?_, ?_⟩
  · simp only [feldmanCommit, sharingCoeff, Fin.sum_univ_one]
    decide
  · rw [feldmanVerify_iff]
    simp only [feldmanCommit, sharingCoeff]
    decide

end FeldmanVSS

/-! ### 3. Pedersen Verifiable Secret Sharing (`main.tex:115–117`) -/

section PedersenVSS

variable {q : ℕ} [Fact q.Prime] {Party G : Type*} [Fintype Party]
  [AddCommGroup G] [Module (ZMod q) G]

/-- Repaired Pedersen VSS polynomial commitment vector (`main.tex:117`, using the independent
blinding polynomial's coefficients `s', coeffs'` for `h` rather than reusing `s, coeffs`):
`c_i = a_i • g + a'_i • h`. -/
def pedersenVSSCommit {t : ℕ} (g h : G)
    (s s' : ZMod q) (coeffs coeffs' : Fin t → ZMod q) : Fin (t + 1) → G :=
  fun i => sharingCoeff s coeffs i • g + sharingCoeff s' coeffs' i • h

/-- Direct 1:1 bridge showing each coordinate of `pedersenVSSCommit` coincides with
`CslibFrontier`'s `PrimeOrderGroupFamily.pedersenCommit`. -/
theorem pedersenVSSCommit_eq_primeOrderGroupFamily (F : Cslib.Crypto.PrimeOrderGroupFamily)
    (d : F.Desc) {t : ℕ} (h : F.Carrier d)
    (s s' : ZMod (F.order d)) (coeffs coeffs' : Fin t → ZMod (F.order d)) (i : Fin (t + 1)) :
    let _ : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    pedersenVSSCommit (F.generator d) h s s' coeffs coeffs' i =
      F.pedersenCommit d h (sharingCoeff s coeffs i) (sharingCoeff s' coeffs' i) := by
  rfl

/-- Repaired Pedersen VSS share verification (`main.tex:117`, with full upper bound `i = 0..t`):
checks `∑_{i=0}^{t} x_j^i • c_i = μ_j • g + μ'_j • h`. -/
def pedersenVSSVerify {t : ℕ} (g h : G) (x : ZMod q)
    (c : Fin (t + 1) → G) (μ μ' : ZMod q) : Prop :=
  ∑ i : Fin (t + 1), (x ^ (i : ℕ)) • c i = μ • g + μ' • h

/-- Completeness of Pedersen VSS (`main.tex:117`): honest share pairs `(f(x_j), f'(x_j))` pass
verification against `pedersenVSSCommit`. -/
theorem pedersenVSS_verify_complete (params : Shamir.Params (ZMod q) Party) (g h : G)
    (s s' : ZMod q) (coeffs coeffs' : Shamir.Randomness params) (j : Party) :
    pedersenVSSVerify g h (params.point j)
      (pedersenVSSCommit g h s s' coeffs coeffs')
      (Shamir.share params coeffs s j) (Shamir.share params coeffs' s' j) := by
  dsimp only [pedersenVSSVerify, pedersenVSSCommit]
  rw [shamir_share_eq_sum params coeffs s j, shamir_share_eq_sum params coeffs' s' j,
    Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_add, smul_smul, smul_smul, mul_comm (params.point j ^ (i : ℕ)),
    mul_comm (params.point j ^ (i : ℕ))]

/-- Computational binding / discrete-log extraction for Pedersen VSS: under `h = α • g` (`g ≠ 0`),
any two verified share openings `(μ₁, μ'₁)` and `(μ₂, μ'₂)` with `μ₁ ≠ μ₂` against the same
commitment vector recover `α = (μ'₂ - μ'₁)⁻¹ * (μ₁ - μ₂)`. -/
theorem pedersenVSS_binding_extract_dlog {t : ℕ} (g : G) (hg : g ≠ 0) (α : ZMod q)
    (x : ZMod q) (c : Fin (t + 1) → G) (μ₁ μ'₁ μ₂ μ'₂ : ZMod q)
    (h₁ : pedersenVSSVerify g (α • g) x c μ₁ μ'₁)
    (h₂ : pedersenVSSVerify g (α • g) x c μ₂ μ'₂)
    (hne : μ₁ ≠ μ₂) :
    μ'₂ ≠ μ'₁ ∧ (μ'₂ - μ'₁)⁻¹ * (μ₁ - μ₂) = α := by
  dsimp only [pedersenVSSVerify] at h₁ h₂
  have heq : (μ₁ + μ'₁ * α) • g = (μ₂ + μ'₂ * α) • g := by
    calc (μ₁ + μ'₁ * α) • g = μ₁ • g + μ'₁ • (α • g) := by rw [add_smul, mul_smul]
      _ = ∑ i : Fin (t + 1), (x ^ (i : ℕ)) • c i := h₁.symm
      _ = μ₂ • g + μ'₂ • (α • g) := h₂
      _ = (μ₂ + μ'₂ * α) • g := by rw [add_smul, mul_smul]
  have hlin : μ₁ + μ'₁ * α = μ₂ + μ'₂ * α := by
    have hsub : ((μ₁ + μ'₁ * α) - (μ₂ + μ'₂ * α)) • g = 0 := by rw [sub_smul, heq, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hg)
  have hdiff : μ₁ - μ₂ = (μ'₂ - μ'₁) * α := by linear_combination hlin
  have hne' : μ'₂ ≠ μ'₁ := by
    intro heq'
    apply hne
    have h0 : μ₁ - μ₂ = 0 := by rw [hdiff, heq', sub_self, zero_mul]
    exact sub_eq_zero.mp h0
  refine ⟨hne', ?_⟩
  have hsub0 : μ'₂ - μ'₁ ≠ 0 := sub_ne_zero.mpr hne'
  rw [hdiff, inv_mul_cancel_left₀ hsub0]

/-- Unconditional (perfect) hiding of Pedersen VSS commitments (`main.tex:115–117`): when
`r ↦ r • h` is bijective on a finite group `G` (as for any non-identity generator `h` of a
prime-order cyclic group), sampling `(s', coeffs')` uniformly makes the commitment vector
`pedersenVSSCommit g h s s' coeffs coeffs'` uniformly distributed on `Fin (t + 1) → G` and
completely independent of the secret polynomial `(s, coeffs)`. -/
theorem pedersenVSS_commit_uniform_hiding [Fintype G] [Nonempty G] {t : ℕ}
    (g h : G) (hbij : Function.Bijective (fun r : ZMod q => r • h))
    (s : ZMod q) (coeffs : Fin t → ZMod q) :
    (Cslib.Probability.PMF.uniformOfFintype (ZMod q × (Fin t → ZMod q))).map
        (fun p => pedersenVSSCommit g h s p.1 coeffs p.2) =
      Cslib.Probability.PMF.uniformOfFintype (Fin (t + 1) → G) := by
  let eSplit : (ZMod q × (Fin t → ZMod q)) ≃ (Fin (t + 1) → ZMod q) :=
    { toFun := fun p => sharingCoeff p.1 p.2
      invFun := fun v => (v 0, fun i => v i.succ)
      left_inv := fun ⟨s', c'⟩ => by
        ext
        · rfl
        · rfl
      right_inv := fun v => by
        ext i
        refine Fin.cases rfl (fun _ => rfl) i }
  let eScalar : ZMod q ≃ G := Equiv.ofBijective (fun r : ZMod q => r • h) hbij
  let eVec : (Fin (t + 1) → ZMod q) ≃ (Fin (t + 1) → G) :=
    Equiv.piCongrRight fun _ => eScalar
  let eShift : (Fin (t + 1) → G) ≃ (Fin (t + 1) → G) :=
    Equiv.addLeft (fun i => sharingCoeff s coeffs i • g)
  let eTotal : (ZMod q × (Fin t → ZMod q)) ≃ (Fin (t + 1) → G) :=
    (eSplit.trans eVec).trans eShift
  have hfun : (fun p : ZMod q × (Fin t → ZMod q) => pedersenVSSCommit g h s p.1 coeffs p.2) =
      eTotal := by
    funext ⟨s', c'⟩
    ext i
    rfl
  rw [hfun]
  exact Cslib.Probability.PMF.uniformOfFintype_map_equiv eTotal

/-- Concrete counterexample to the literal commitment definition in `main.tex:117`
(`c = (g^s h^s, g^{z_1} h^{z_1}, ..., g^{z_t} h^{z_t})`): reusing the secret polynomial `f`'s
coefficients on `h` causes verification against honest shares `(f(j), f'(j))` to fail whenever
`f' ≠ f` (here `q = 5`, `g = 1`, `h = 2`, `f(x) = 1`, `f'(x) = 2`, `x = 1`). -/
theorem pedersenVSS_literal_commit_counterexample :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let g : ZMod 5 := 1
    let h : ZMod 5 := 2
    let s : ZMod 5 := 1
    let s' : ZMod 5 := 2
    let coeffs : Fin 1 → ZMod 5 := fun _ => 0
    let coeffs' : Fin 1 → ZMod 5 := fun _ => 0
    let cLiteral : Fin 2 → ZMod 5 := fun i =>
      sharingCoeff s coeffs i • g + sharingCoeff s coeffs i • h
    let x : ZMod 5 := 1
    ¬pedersenVSSVerify g h x cLiteral s s' ∧
      pedersenVSSVerify g h x (pedersenVSSCommit g h s s' coeffs coeffs') s s' := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  dsimp only [pedersenVSSVerify, pedersenVSSCommit, sharingCoeff]
  refine ⟨by decide, by decide⟩

end PedersenVSS

/-! ### 4. Asynchronous Verifiable Secret Sharing (AVSS, `main.tex:120–126`) -/

section AVSS

variable {F : Type*} [Field F]

/-- Evaluation of a degree-`< k` bivariate polynomial `f(x, y) = ∑_{u,v < k} f_{u,v} x^u y^v`
(`main.tex:122`). -/
def bivariateEval {k : ℕ} (f : Fin k → Fin k → F) (x y : F) : F :=
  ∑ u : Fin k, ∑ v : Fin k, f u v * x ^ (u : ℕ) * y ^ (v : ℕ)

/-- The univariate share polynomial `a_j(y) = f(x_j, y)` of degree `< k` sent to party `P_j`
(`main.tex:122`). -/
noncomputable def avssSharePoly {k : ℕ} (f : Fin k → Fin k → F) (xj : F) : Polynomial F :=
  ∑ v : Fin k, Polynomial.C (∑ u : Fin k, f u v * xj ^ (u : ℕ)) * Polynomial.X ^ (v : ℕ)

/-- The univariate sub-share polynomial `b_ℓ(x) = f(x, x_ℓ)` of degree `< k` sent to party `P_ℓ`
(`main.tex:122`). -/
noncomputable def avssSubSharePoly {k : ℕ} (f : Fin k → Fin k → F) (xl : F) : Polynomial F :=
  ∑ u : Fin k, Polynomial.C (∑ v : Fin k, f u v * xl ^ (v : ℕ)) * Polynomial.X ^ (u : ℕ)

/-- Evaluation of `avssSharePoly f xj` at `y` equals `bivariateEval f xj y`. -/
theorem avssSharePoly_eval {k : ℕ} (f : Fin k → Fin k → F) (xj y : F) :
    (avssSharePoly f xj).eval y = bivariateEval f xj y := by
  rw [avssSharePoly, bivariateEval, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
  exact Finset.sum_comm

/-- Evaluation of `avssSubSharePoly f xl` at `x` equals `bivariateEval f x xl`. -/
theorem avssSubSharePoly_eval {k : ℕ} (f : Fin k → Fin k → F) (xl x : F) :
    (avssSubSharePoly f xl).eval x = bivariateEval f x xl := by
  rw [avssSubSharePoly, bivariateEval, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ring

/-- Degree bound: `avssSharePoly f xj` has degree `< k`. -/
theorem avssSharePoly_degree_lt {k : ℕ} (f : Fin k → Fin k → F) (xj : F) :
    (avssSharePoly f xj).degree < k := by
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr fun v _ => ?_
  refine (Polynomial.degree_mul_le _ _).trans_lt ?_
  refine (add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le (v : ℕ))).trans_lt ?_
  rw [zero_add]
  exact Nat.cast_lt.mpr v.isLt

/-- Degree bound: `avssSubSharePoly f xl` has degree `< k`. -/
theorem avssSubSharePoly_degree_lt {k : ℕ} (f : Fin k → Fin k → F) (xl : F) :
    (avssSubSharePoly f xl).degree < k := by
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr fun u _ => ?_
  refine (Polynomial.degree_mul_le _ _).trans_lt ?_
  refine (add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le (u : ℕ))).trans_lt ?_
  rw [zero_add]
  exact Nat.cast_lt.mpr u.isLt

/-- AVSS overlap consistency (`main.tex:124`): the share polynomial `a_j(y) = f(x_j, y)` and
sub-share polynomial `b_ℓ(x) = f(x, x_ℓ)` agree at their overlap point `(x_j, x_ℓ)`. -/
theorem avss_overlap_consistency {k : ℕ} (f : Fin k → Fin k → F) (xj xl : F) :
    (avssSharePoly f xj).eval xl = (avssSubSharePoly f xl).eval xj := by
  rw [avssSharePoly_eval, avssSubSharePoly_eval]

/-- AVSS Lagrange interpolation of share polynomials (`main.tex:124`): given any `k` distinct
evaluation points `S` carrying valid overlap evaluations `b_ℓ(x_j)`, Lagrange interpolation
recovers the exact share polynomial `a_j(y) = f(x_j, y)`. -/
theorem avss_interpolate_sharePoly {Party : Type*} [DecidableEq Party] {k : ℕ}
    (f : Fin k → Fin k → F) (pt : Party → F) (hpt : Function.Injective pt)
    (S : Finset Party) (hS : k ≤ S.card) (j : Party) :
    Lagrange.interpolate S pt (fun l => (avssSubSharePoly f (pt l)).eval (pt j)) =
      avssSharePoly f (pt j) := by
  have heq : (fun l => (avssSubSharePoly f (pt l)).eval (pt j)) =
      fun l => (avssSharePoly f (pt j)).eval (pt l) := by
    funext l
    exact (avss_overlap_consistency f (pt j) (pt l)).symm
  rw [heq]
  have hdeg : (avssSharePoly f (pt j)).degree < S.card :=
    (avssSharePoly_degree_lt f (pt j)).trans_le (mod_cast hS)
  exact (Lagrange.eq_interpolate (s := S) (v := pt) hpt.injOn hdeg).symm

/-- AVSS secret reconstruction (`main.tex:122–124`): interpolating the constant terms
`a_j(0) = f(x_j, 0)` across any `k` distinct parties recovers `f(0, 0) = s`. -/
theorem avss_reconstruct_secret {Party : Type*} [DecidableEq Party] {k : ℕ} (hk : 0 < k)
    (f : Fin k → Fin k → F) (pt : Party → F) (hpt : Function.Injective pt)
    (S : Finset Party) (hS : k ≤ S.card) :
    (Lagrange.interpolate S pt (fun j => (avssSharePoly f (pt j)).eval 0)).eval 0 =
      f ⟨0, hk⟩ ⟨0, hk⟩ := by
  have hval : (fun j => (avssSharePoly f (pt j)).eval 0) =
      fun j => (avssSubSharePoly f 0).eval (pt j) := by
    funext j
    exact avss_overlap_consistency f (pt j) 0
  rw [hval]
  have hdeg : (avssSubSharePoly f 0).degree < S.card :=
    (avssSubSharePoly_degree_lt f 0).trans_le (mod_cast hS)
  rw [← Lagrange.eq_interpolate (s := S) (v := pt) hpt.injOn hdeg, avssSubSharePoly_eval,
    bivariateEval]
  rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin k)]
  · rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin k)]
    · simp
    · intro v _ hv
      have hv0 : (v : ℕ) ≠ 0 := fun h => hv (Fin.ext h)
      simp [zero_pow hv0]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro u _ hu
    have hu0 : (u : ℕ) ≠ 0 := fun h => hu (Fin.ext h)
    simp [zero_pow hu0]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Bivariate Pedersen commitment verification for AVSS (`main.tex:122`): committing entrywise to
`(f, f')` via `C u v = f u v • g + f' u v • h` verifies every evaluation `(f(x, y), f'(x, y))`. -/
theorem avss_bivariate_commit_verify {q k : ℕ} [Fact q.Prime] {G : Type*}
    [AddCommGroup G] [Module (ZMod q) G] (g h : G)
    (f f' : Fin k → Fin k → ZMod q) (x y : ZMod q) :
    ∑ u : Fin k, ∑ v : Fin k, (x ^ (u : ℕ) * y ^ (v : ℕ)) • (f u v • g + f' u v • h) =
      bivariateEval f x y • g + bivariateEval f' x y • h := by
  simp only [bivariateEval, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [smul_add, smul_smul, smul_smul]
  congr 2 <;> ring

end AVSS

end Papers.arxiv_2310_04898
