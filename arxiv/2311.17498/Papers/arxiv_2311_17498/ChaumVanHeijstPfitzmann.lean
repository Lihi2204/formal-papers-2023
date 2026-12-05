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

public import CslibFrontier.Crypto.Computational.DiscreteLog.GroupHash
public import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
public import CslibFrontier.Crypto.Computational.PedersenCommitment
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2311_17498.Preliminaries
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.UniformNat.Support
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement

/-!
# Chaum–van Heijst–Pfitzmann Hash, Multiparty Protocol, and Theorem 1 (Section 4)

Formalization of Section 4 of Zentai, Plesa, and Frot,
*A Multiparty Commutative Hashing Protocol based on the Discrete Logarithm Problem*
(`arXiv:2311.17498`, `main.tex:191-258`).

## Main definitions

* `Papers.arxiv_2311_17498.SafePrimeParams`, `cvhpHash`, `cvhpMultiHash`,
  `cvhpProtocolOutput`: literal Definition 7 (`main.tex:195-197`) over a safe prime `p = 2q + 1`
  with primitive roots `a, b` of `(ZMod p)ˣ`.
* `Papers.arxiv_2311_17498.primeOrderHash`, `primeOrderMultiHash`, `primeOrderProtocolRun`:
  the order-`q` subgroup (Schnorr group / general `PrimeOrderGroupFamily`) repair of the
  Chaum–van Heijst–Pfitzmann hash and multiparty commutative hashing protocol (`main.tex:207-222`).
* `Papers.arxiv_2311_17498.encodedPrimeOrderMultiHash`, `validMultiHashInput`,
  `sampleMultiInput`, `multiHashInverterToDL`: bit-string encoding and PPT discrete-logarithm
  reduction for Theorem 1 (`main.tex:226-256`).

## Main results

* `Papers.arxiv_2311_17498.cvhpHash_collision_extract`: authentic Chaum–van Heijst–Pfitzmann
  collision-to-discrete-logarithm extraction on literal Definition 7 (`main.tex:199`).
* `Papers.arxiv_2311_17498.not_cvhpMultiHash_eq_cvhpHash_sum` and
  `cvhpProtocol_dataOwner_dependent_counterexample`: compiling counterexamples showing that when
  `a, b` are primitive roots of `(ZMod p)ˣ` (order `2q = p - 1`), Equation (1) (`main.tex:234-238`)
  and data-owner independence (`main.tex:131, 144, 215-219`) fail by the factor `a ^ q = -1 ≠ 1`.
* `Papers.arxiv_2311_17498.primeOrderMultiHash_eq_hash_sum`, `primeOrderProtocolRun_honest`,
  `primeOrderProtocolRun_owner_independent`, `primeOrderProtocolRun_perm_independent`,
  `primeOrderProtocolRun_injective_message`, `primeOrderProtocol_party_share_uniform`: repaired
  Equation (1), protocol correctness, data-owner and permutation invariance, fixed-key message
  injectivity (`main.tex:257`), and per-party share secrecy (`main.tex:129-130`) over any
  `PrimeOrderGroupFamily` (including `Cslib.Crypto.schnorrGroups` for the order-`q` subgroup).
* `Papers.arxiv_2311_17498.primeOrderMultiHash_oneWayForOn` and
  `schnorrMultiHash_oneWayForOn`: Theorem 1 (`main.tex:226-228`) proved in full uniform strict
  PPT generality (`OneWayForOn`) via the paper's Equation (1) reduction with concrete bound
  `Pr[Invert] ≤ 2 * Pr[DL] + 4 / 2 ^ n`.
* `Papers.arxiv_2311_17498.primeOrderMultiHash_not_collisionResistantForOn`: Section 3 remark
  (`main.tex:189`) showing the commutative multiparty hash `H` for `k ≥ 2` is not
  collision-resistant.
-/

public section

namespace Papers.arxiv_2311_17498

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal BigOperators

/-! ### Literal Definition 7: Safe prime with primitive roots (`main.tex:195-197`) -/

/-- Parameters for the literal Chaum–van Heijst–Pfitzmann hash function (Definition 7,
`main.tex:195-197`): a safe prime `p = 2q + 1` (with both `p` and `q` prime) and two primitive
elements `a, b` of `(ZMod p)ˣ`. -/
@[ext]
public structure SafePrimeParams where
  /-- The safe prime modulus `p`. -/
  p : ℕ
  /-- The Sophie Germain prime `q = (p - 1) / 2`. -/
  q : ℕ
  /-- `p` is prime. -/
  p_prime : p.Prime
  /-- `q` is prime. -/
  q_prime : q.Prime
  /-- Safe-prime relation `p = 2 * q + 1`. -/
  safe_eq : p = 2 * q + 1
  /-- First primitive element `a ∈ (ZMod p)ˣ`. -/
  a : (ZMod p)ˣ
  /-- Second primitive element `b ∈ (ZMod p)ˣ`. -/
  b : (ZMod p)ˣ
  /-- `a` is a primitive root of `(ZMod p)ˣ` (multiplicative order `p - 1 = 2q`). -/
  a_prim : IsPrimitiveRoot a (p - 1)
  /-- `b` is a primitive root of `(ZMod p)ˣ` (multiplicative order `p - 1 = 2q`). -/
  b_prim : IsPrimitiveRoot b (p - 1)

namespace SafePrimeParams

/-- `p` is prime as a `Fact` for `ZMod` field instances. -/
public theorem fact_p_prime (P : SafePrimeParams) : Fact P.p.Prime := ⟨P.p_prime⟩

/-- `q` is prime as a `Fact` for `ZMod` field instances. -/
public theorem fact_q_prime (P : SafePrimeParams) : Fact P.q.Prime := ⟨P.q_prime⟩

/-- `p - 1 = 2 * q`. -/
public theorem p_sub_one (P : SafePrimeParams) : P.p - 1 = 2 * P.q := by
  have := P.safe_eq
  omega

/-- Every safe prime `p = 2q + 1` with `q` prime satisfies `5 ≤ p`. -/
public theorem five_le_p (P : SafePrimeParams) : 5 ≤ P.p := by
  have hq : 2 ≤ P.q := P.q_prime.two_le
  have := P.safe_eq
  omega

/-- In `(ZMod p)ˣ` for any safe prime `p = 2q + 1`, `-1 ≠ 1`. -/
public theorem neg_one_ne_one (P : SafePrimeParams) : (-1 : (ZMod P.p)ˣ) ≠ 1 := by
  intro h
  have hval : ((-1 : ZMod P.p)) = (1 : ZMod P.p) := congrArg Units.val h
  have htwo : (2 : ZMod P.p) = 0 := by
    calc
      (2 : ZMod P.p) = 1 + 1 := by norm_num
      _ = 1 + (-1) := by rw [hval]
      _ = 0 := add_neg_cancel 1
  have hdvd : P.p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 P.p).mp (by simpa using htwo)
  have h5 : 5 ≤ P.p := P.five_le_p
  exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)

/-- Any primitive root `g` of `(ZMod p)ˣ` (for safe prime `p = 2q + 1`) satisfies `g ^ q = -1`. -/
public theorem pow_q_eq_neg_one (P : SafePrimeParams) {g : (ZMod P.p)ˣ}
    (hg : IsPrimitiveRoot g (P.p - 1)) : g ^ P.q = -1 := by
  have : Fact P.p.Prime := ⟨P.p_prime⟩
  have hsq : (g ^ P.q) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, ← P.p_sub_one]
    exact hg.pow_eq_one
  have hsq_zmod : ((g ^ P.q : (ZMod P.p)ˣ) : ZMod P.p) ^ 2 = 1 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hsq
  rcases sq_eq_one_iff.mp hsq_zmod with h1 | hneg
  · exfalso
    have hunit1 : g ^ P.q = 1 := Units.ext h1
    have hdvd : P.p - 1 ∣ P.q := hg.dvd_of_pow_eq_one P.q hunit1
    rw [P.p_sub_one] at hdvd
    have hle : 2 * P.q ≤ P.q := Nat.le_of_dvd P.q_prime.pos hdvd
    have hq : 0 < P.q := P.q_prime.pos
    omega
  · exact Units.ext hneg

/-- Every element of `(ZMod p)ˣ` is a power `a ^ β` with `β < 2 * q`. -/
public theorem exists_pow_eq (P : SafePrimeParams) (u : (ZMod P.p)ˣ) :
    ∃ β < 2 * P.q, P.a ^ β = u := by
  have : Fact P.p.Prime := ⟨P.p_prime⟩
  have hord : orderOf P.a = 2 * P.q := by
    rw [← P.a_prim.eq_orderOf, P.p_sub_one]
  have hcard_units : Fintype.card (ZMod P.p)ˣ = 2 * P.q := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime P.p_prime, P.p_sub_one]
  have hcard_zpow : Nat.card (Subgroup.zpowers P.a) = Nat.card (ZMod P.p)ˣ := by
    rw [Nat.card_zpowers, hord, Nat.card_eq_fintype_card, hcard_units]
  have htop : Subgroup.zpowers P.a = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by simpa [Nat.card_eq_fintype_card] using hcard_zpow)
  have hmem : u ∈ Subgroup.zpowers P.a := by
    rw [htop]
    trivial
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hpos : 0 < (2 * P.q : ℤ) := by
    have := P.q_prime.pos
    omega
  let β : ℕ := (k % (2 * P.q : ℤ)).toNat
  have hβ_nonneg : 0 ≤ k % (2 * P.q : ℤ) := Int.emod_nonneg k hpos.ne'
  have hβ_lt_int : k % (2 * P.q : ℤ) < 2 * P.q := Int.emod_lt_of_pos k hpos
  have hβ_lt : β < 2 * P.q := by
    have : (β : ℤ) = k % (2 * P.q : ℤ) := Int.toNat_of_nonneg hβ_nonneg
    omega
  refine ⟨β, hβ_lt, ?_⟩
  rw [← hk, ← zpow_natCast]
  have hmod : (β : ℤ) = k % (2 * P.q : ℤ) := Int.toNat_of_nonneg hβ_nonneg
  rw [hmod]
  have hdiv : k = (2 * P.q : ℤ) * (k / (2 * P.q : ℤ)) + k % (2 * P.q : ℤ) :=
    (Int.mul_ediv_add_emod k (2 * P.q : ℤ)).symm
  conv_rhs => rw [hdiv]
  rw [zpow_add, zpow_mul,
    show (2 : ℤ) * (P.q : ℤ) = ((2 * P.q : ℕ) : ℤ) by push_cast; rfl,
    zpow_natCast, ← P.p_sub_one, P.a_prim.pow_eq_one, one_zpow, one_mul]

end SafePrimeParams

/-- Concrete non-vacuity witness for `SafePrimeParams`: `p = 7`, `q = 3`, `a = 3`, `b = 5`. -/
@[expose] public def safePrimeParams7 : SafePrimeParams where
  p := 7
  q := 3
  p_prime := by decide
  q_prime := by decide
  safe_eq := by decide
  a := ZMod.unitOfCoprime 3 (by decide)
  b := ZMod.unitOfCoprime 5 (by decide)
  a_prim := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by decide, fun l hl ↦ ?_⟩
    have hord : orderOf (ZMod.unitOfCoprime 3 (by decide) : (ZMod 7)ˣ) = 6 := by
      refine orderOf_eq_of_pow_and_pow_div_prime (by decide) fun r hr hdvd ↦ ?_
      have hge : 2 ≤ r := hr.two_le
      have hle : r ≤ 6 := Nat.le_of_dvd (by decide) hdvd
      interval_cases r <;>
        first | exact absurd hr (by decide) | exact absurd hdvd (by decide) | decide
    change 6 ∣ l
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hl
  b_prim := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by decide, fun l hl ↦ ?_⟩
    have hord : orderOf (ZMod.unitOfCoprime 5 (by decide) : (ZMod 7)ˣ) = 6 := by
      refine orderOf_eq_of_pow_and_pow_div_prime (by decide) fun r hr hdvd ↦ ?_
      have hge : 2 ≤ r := hr.two_le
      have hle : r ≤ 6 := Nat.le_of_dvd (by decide) hdvd
      interval_cases r <;>
        first | exact absurd hr (by decide) | exact absurd hdvd (by decide) | decide
    change 6 ∣ l
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hl

/-- Literal Chaum–van Heijst–Pfitzmann hash function (Definition 7, `main.tex:195-197`):
`h(x, y) = a ^ x.val * b ^ y.val` in `(ZMod p)ˣ` for `x, y ∈ ZMod q`. -/
@[expose] public def cvhpHash (P : SafePrimeParams) (x y : ZMod P.q) : (ZMod P.p)ˣ :=
  P.a ^ x.val * P.b ^ y.val

/-- Literal `k`-party product hash `H(x₁, …, xₖ, y₁, …, yₖ) = ∏ i, h(xᵢ, yᵢ)`
(`main.tex:227`). -/
public def cvhpMultiHash (P : SafePrimeParams) {k : ℕ} (x y : Fin k → ZMod P.q) : (ZMod P.p)ˣ :=
  ∏ i : Fin k, cvhpHash P (x i) (y i)

/-- `cvhpMultiHash` is invariant under independent permutations of `x` and `y`. -/
public theorem cvhpMultiHash_perm (P : SafePrimeParams) {k : ℕ}
    (x y : Fin k → ZMod P.q) (σ τ : Equiv.Perm (Fin k)) :
    cvhpMultiHash P (x ∘ σ) (y ∘ τ) = cvhpMultiHash P x y := by
  simp only [cvhpMultiHash, cvhpHash, Finset.prod_mul_distrib, Function.comp_apply]
  congr 1
  · exact Equiv.prod_comp σ (fun i ↦ P.a ^ (x i).val)
  · exact Equiv.prod_comp τ (fun i ↦ P.b ^ (y i).val)

/-- `cvhpMultiHash` is a commutative hash function in the sense of Definition 6
(`main.tex:185-187`). -/
public theorem cvhpMultiHash_comm (P : SafePrimeParams) {k : ℕ} :
    IsCommutativeHash
      (fun z : Fin k → ZMod P.q × ZMod P.q ↦
        cvhpMultiHash P (fun i ↦ (z i).1) (fun i ↦ (z i).2)) := by
  intro z σ
  exact cvhpMultiHash_perm P (fun i ↦ (z i).1) (fun i ↦ (z i).2) σ σ

/-- **Chaum–van Heijst–Pfitzmann (1992) collision-to-discrete-logarithm extraction**
(`main.tex:199`): from any collision `(x₁, y₁) ≠ (x₂, y₂)` in `ZMod q × ZMod q` with
`cvhpHash P x₁ y₁ = cvhpHash P x₂ y₂`, we have `y₁ ≠ y₂` and, setting
`u = ((y₂ - y₁)⁻¹ * (x₁ - x₂) : ZMod q).val`, either `P.a ^ u = P.b` or
`P.a ^ (u + P.q) = P.b`. -/
public theorem cvhpHash_collision_extract (P : SafePrimeParams)
    {x₁ y₁ x₂ y₂ : ZMod P.q}
    (hne : (x₁, y₁) ≠ (x₂, y₂))
    (hcoll : cvhpHash P x₁ y₁ = cvhpHash P x₂ y₂) :
    have : Fact P.q.Prime := ⟨P.q_prime⟩
    y₁ ≠ y₂ ∧
      let u := (((y₂ - y₁)⁻¹ * (x₁ - x₂) : ZMod P.q)).val
      (P.a ^ u = P.b ∨ P.a ^ (u + P.q) = P.b) := by
  have : Fact P.q.Prime := ⟨P.q_prime⟩
  have : NeZero P.q := ⟨P.q_prime.ne_zero⟩
  have hy_ne : y₁ ≠ y₂ := by
    intro hy
    subst hy
    have hmul : P.a ^ x₁.val = P.a ^ x₂.val := mul_right_cancel hcoll
    have hlt1 : x₁.val < P.p - 1 := by
      rw [P.p_sub_one]
      have := x₁.val_lt
      omega
    have hlt2 : x₂.val < P.p - 1 := by
      rw [P.p_sub_one]
      have := x₂.val_lt
      omega
    have hval_eq : x₁.val = x₂.val :=
      P.a_prim.pow_inj hlt1 hlt2 hmul
    exact hne (Prod.ext (ZMod.val_injective P.q hval_eq) rfl)
  refine ⟨hy_ne, ?_⟩
  obtain ⟨β, hβ_lt, hβ_eq⟩ := P.exists_pow_eq P.b
  have hpow : P.a ^ (x₁.val + β * y₁.val) = P.a ^ (x₂.val + β * y₂.val) := by
    simp only [pow_add, pow_mul, hβ_eq]
    exact hcoll
  have hmod : (x₁.val + β * y₁.val) ≡ (x₂.val + β * y₂.val) [MOD (P.p - 1)] := by
    rw [P.a_prim.eq_orderOf]
    exact pow_eq_pow_iff_modEq.mp hpow
  have hmod_q : (x₁.val + β * y₁.val) ≡ (x₂.val + β * y₂.val) [MOD P.q] := by
    rw [P.p_sub_one] at hmod
    exact hmod.of_dvd ⟨2, by ring⟩
  have hzmod : (x₁ : ZMod P.q) + (β : ZMod P.q) * y₁ = x₂ + (β : ZMod P.q) * y₂ := by
    have hcast : ((x₁.val + β * y₁.val : ℕ) : ZMod P.q) = ((x₂.val + β * y₂.val : ℕ) : ZMod P.q) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod_q
    simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using hcast
  have hβ_zmod : (β : ZMod P.q) = (y₂ - y₁)⁻¹ * (x₁ - x₂) := by
    have hsub : (y₂ - y₁) * (β : ZMod P.q) = x₁ - x₂ := by
      linear_combination -hzmod
    have hne0 : y₂ - y₁ ≠ 0 := sub_ne_zero.mpr hy_ne.symm
    calc
      (β : ZMod P.q) = (y₂ - y₁)⁻¹ * ((y₂ - y₁) * (β : ZMod P.q)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hne0, one_mul]
      _ = (y₂ - y₁)⁻¹ * (x₁ - x₂) := by rw [hsub]
  set u := (((y₂ - y₁)⁻¹ * (x₁ - x₂) : ZMod P.q)).val
  have hu_lt : u < P.q := ZMod.val_lt _
  have hβ_mod : β % P.q = u := by
    have := congrArg ZMod.val hβ_zmod
    simpa [ZMod.val_natCast, u] using this
  have hdiv : β / P.q < 2 := by
    have := Nat.div_lt_of_lt_mul (by omega : β < P.q * 2)
    exact this
  have hdecomp : β = P.q * (β / P.q) + β % P.q := (Nat.div_add_mod β P.q).symm
  rw [hβ_mod] at hdecomp
  have hcases : β / P.q = 0 ∨ β / P.q = 1 := by
    generalize β / P.q = qdiv at hdiv
    omega
  rcases hcases with h0 | h1
  · left
    rw [h0, mul_zero, zero_add] at hdecomp
    rw [← hdecomp, hβ_eq]
  · right
    rw [h1, mul_one, add_comm] at hdecomp
    rw [← hdecomp, hβ_eq]

/-- **Counterexample to Equation (1) (`main.tex:234-238`) under literal Definition 7**:
for EVERY safe prime `p = 2q + 1`, EVERY pair of primitive roots `a, b` of `(ZMod p)ˣ`, and
EVERY `k ≥ 2`, there exist `x, y : Fin k → ZMod q` such that
`cvhpMultiHash P x y ≠ cvhpHash P (∑ i, x i) (∑ i, y i)` (the two sides differ by `a ^ q = -1`). -/
public theorem not_cvhpMultiHash_eq_cvhpHash_sum (P : SafePrimeParams) {k : ℕ} (hk : 2 ≤ k) :
    ∃ x y : Fin k → ZMod P.q,
      cvhpMultiHash P x y ≠ cvhpHash P (∑ i, x i) (∑ i, y i) := by
  have : NeZero P.q := ⟨P.q_prime.ne_zero⟩
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    simp [i₀, i₁] at this
  let x : Fin k → ZMod P.q := fun i ↦ if i = i₀ then 1 else if i = i₁ then -1 else 0
  let y : Fin k → ZMod P.q := fun _ ↦ 0
  refine ⟨x, y, ?_⟩
  have hsum_x : ∑ i : Fin k, x i = 0 := by
    have hsplit : ∑ i : Fin k, x i = x i₀ + ∑ i ∈ Finset.univ.erase i₀, x i :=
      (Finset.add_sum_erase Finset.univ x (Finset.mem_univ i₀)).symm
    have hmem1 : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩
    have hrest : ∑ i ∈ Finset.univ.erase i₀, x i = x i₁ := by
      rw [Finset.sum_eq_single i₁]
      · intro j hj hne1
        have hne0 : j ≠ i₀ := (Finset.mem_erase.mp hj).1
        simp [x, hne0, hne1]
      · intro hnot
        exact absurd hmem1 hnot
    rw [hsplit, hrest]
    simp [x, hi₀₁.symm]
  have hsum_y : ∑ i : Fin k, y i = 0 := by simp [y]
  have hrhs : cvhpHash P (∑ i, x i) (∑ i, y i) = 1 := by
    rw [hsum_x, hsum_y]
    simp [cvhpHash]
  have hlhs : cvhpMultiHash P x y = -1 := by
    have hval1 : ((1 : ZMod P.q)).val = 1 := by
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt P.q_prime.one_lt]
    have hvalneg1 : ((-1 : ZMod P.q)).val = P.q - 1 := by
      have hcast : (((P.q - 1 : ℕ) : ZMod P.q)) = -1 := by
        rw [Nat.cast_sub P.q_prime.pos, ZMod.natCast_self, zero_sub, Nat.cast_one]
      rw [← hcast, ZMod.val_natCast_of_lt (by have := P.q_prime.pos; omega)]
    have hsplit : cvhpMultiHash P x y =
        cvhpHash P (x i₀) (y i₀) * ∏ i ∈ Finset.univ.erase i₀, cvhpHash P (x i) (y i) :=
      (Finset.mul_prod_erase Finset.univ (fun i ↦ cvhpHash P (x i) (y i))
        (Finset.mem_univ i₀)).symm
    have hmem1 : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩
    have hrest : ∏ i ∈ Finset.univ.erase i₀, cvhpHash P (x i) (y i) =
        cvhpHash P (x i₁) (y i₁) := by
      rw [Finset.prod_eq_single i₁]
      · intro j hj hne1
        have hne0 : j ≠ i₀ := (Finset.mem_erase.mp hj).1
        simp [x, y, cvhpHash, hne0, hne1]
      · intro hnot
        exact absurd hmem1 hnot
    rw [hsplit, hrest]
    simp only [x, y, ite_true, hi₀₁.symm, ite_false, cvhpHash, ZMod.val_zero, pow_zero, mul_one,
      hval1, hvalneg1]
    rw [← pow_add, show 1 + (P.q - 1) = P.q by have := P.q_prime.pos; omega]
    exact P.pow_q_eq_neg_one P.a_prim
  rw [hlhs, hrhs]
  exact P.neg_one_ne_one

/-- Honest multiparty protocol output under literal Definition 7 when participant `owner` is the
data owner holding message `m : ZMod P.q` (`main.tex:215-219`). -/
public def cvhpProtocolOutput (P : SafePrimeParams) {k : ℕ} (owner : Fin k)
    (x y : Fin k → ZMod P.q) (m : ZMod P.q) : (ZMod P.p)ˣ :=
  ∏ i : Fin k, cvhpHash P (if i = owner then x i + m else x i) (y i)

/-- **Counterexample to Section 4 data-owner independence under literal Definition 7**
(`main.tex:131, 144, 215-219`): on `safePrimeParams7` (`p = 7, q = 3, a = 3, b = 5`),
`x = ![2, 1]`, `y = ![0, 0]`, `m = 1`, participant `0` as data owner produces `3`, whereas
participant `1` as data owner produces `4 ≠ 3` in `(ZMod 7)ˣ`. -/
public theorem cvhpProtocol_dataOwner_dependent_counterexample :
    cvhpProtocolOutput safePrimeParams7 (0 : Fin 2) ![2, 1] ![0, 0] 1 ≠
      cvhpProtocolOutput safePrimeParams7 (1 : Fin 2) ![2, 1] ![0, 0] 1 := by
  decide

/-- **Fixed-key message injectivity under literal Definition 7** (Section 4 remark,
`main.tex:257`): fixing keys `(x, y)` and `owner`, distinct messages `m ≠ m'` in `ZMod q` never
produce the same protocol output. -/
public theorem cvhpProtocolOutput_injective_message (P : SafePrimeParams) {k : ℕ}
    (owner : Fin k) (x y : Fin k → ZMod P.q) :
    Function.Injective (cvhpProtocolOutput P owner x y) := by
  have : NeZero P.q := ⟨P.q_prime.ne_zero⟩
  intro m₁ m₂ heq
  have h1 : cvhpProtocolOutput P owner x y m₁ =
      cvhpHash P (x owner + m₁) (y owner) *
        ∏ i ∈ Finset.univ.erase owner, cvhpHash P (x i) (y i) := by
    rw [cvhpProtocolOutput, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ owner)]
    simp only [ite_true]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [(Finset.mem_erase.mp hi).1]
  have h2 : cvhpProtocolOutput P owner x y m₂ =
      cvhpHash P (x owner + m₂) (y owner) *
        ∏ i ∈ Finset.univ.erase owner, cvhpHash P (x i) (y i) := by
    rw [cvhpProtocolOutput, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ owner)]
    simp only [ite_true]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [(Finset.mem_erase.mp hi).1]
  rw [h1, h2] at heq
  have hhash : cvhpHash P (x owner + m₁) (y owner) = cvhpHash P (x owner + m₂) (y owner) :=
    mul_right_cancel heq
  have hpow : P.a ^ (x owner + m₁).val = P.a ^ (x owner + m₂).val :=
    mul_right_cancel hhash
  have hlt1 : (x owner + m₁).val < P.p - 1 := by
    rw [P.p_sub_one]; have := (x owner + m₁).val_lt; omega
  have hlt2 : (x owner + m₂).val < P.p - 1 := by
    rw [P.p_sub_one]; have := (x owner + m₂).val_lt; omega
  have hval : (x owner + m₁).val = (x owner + m₂).val := P.a_prim.pow_inj hlt1 hlt2 hpow
  have hsum : x owner + m₁ = x owner + m₂ := ZMod.val_injective P.q hval
  exact add_left_cancel hsum

/-! ### Order-`q` subgroup (Schnorr group) & general `PrimeOrderGroupFamily` protocol -/

/-- Constructing a `Cslib.Crypto.SchnorrGroup.Desc` for the order-`q` quadratic-residue subgroup
of `(ZMod p)ˣ` from a safe prime `p = 2q + 1` and a primitive root `a` (taking `g = (a ^ 2).val`,
which has prime order `q` when `q ≥ 3`). -/
public def schnorrDescOfSafePrime (P : SafePrimeParams) (hq : 3 ≤ P.q) :
    SchnorrGroup.Desc :=
  let g : ℕ := ((P.a ^ 2 : (ZMod P.p)ˣ) : ZMod P.p).val
  have : Fact P.p.Prime := ⟨P.p_prime⟩
  have hne0 : ((P.a ^ 2 : (ZMod P.p)ˣ) : ZMod P.p) ≠ 0 := Units.ne_zero _
  have hne1 : P.a ^ 2 ≠ 1 := by
    intro h1
    have hdvd := P.a_prim.dvd_of_pow_eq_one 2 h1
    rw [P.p_sub_one] at hdvd
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  have hg_lt : g < P.p := ZMod.val_lt _
  have hg_gt1 : 1 < g := by
    have hg_ne0 : g ≠ 0 := fun h0 ↦ hne0 (by
      rw [← ZMod.natCast_zmod_val ((P.a ^ 2 : (ZMod P.p)ˣ) : ZMod P.p)]
      change (g : ZMod P.p) = 0
      rw [h0, Nat.cast_zero])
    have hg_ne1 : g ≠ 1 := fun h1 ↦ hne1 (Units.ext (by
      rw [← ZMod.natCast_zmod_val ((P.a ^ 2 : (ZMod P.p)ˣ) : ZMod P.p)]
      change (g : ZMod P.p) = 1
      rw [h1, Nat.cast_one]))
    omega
  have hg_pow : g ^ P.q % P.p = 1 := by
    have hpow_u : (P.a ^ 2) ^ P.q = 1 := by
      rw [← pow_mul, ← P.p_sub_one]
      exact P.a_prim.pow_eq_one
    have hpow_z : ((g ^ P.q : ℕ) : ZMod P.p) = 1 := by
      rw [Nat.cast_pow]
      change (((P.a ^ 2 : (ZMod P.p)ˣ) : ZMod P.p).val : ZMod P.p) ^ P.q = 1
      rw [ZMod.natCast_zmod_val]
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hpow_u
    have hval := congrArg ZMod.val hpow_z
    rwa [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt P.p_prime.one_lt] at hval
  ⟨(P.p, P.q, g), ⟨P.p_prime, P.q_prime, hg_gt1, hg_lt, hg_pow⟩⟩

/-- Concrete non-vacuity witness for `schnorrDescOfSafePrime` on `p = 7, q = 3` (`g = 2`). -/
public def schnorrSafePrime7 : SchnorrGroup.Desc :=
  schnorrDescOfSafePrime safePrimeParams7 (by decide)

/-- Two-input Chaum–van Heijst–Pfitzmann hash function over any `PrimeOrderGroupFamily`
(identical to `Cslib.Crypto.PrimeOrderGroupFamily.pedersenCommit`: `x • g + y • h`). -/
public abbrev primeOrderHash (F : PrimeOrderGroupFamily) (d : F.Desc) (h : F.Carrier d)
    (x y : ZMod (F.order d)) : F.Carrier d :=
  F.pedersenCommit d h x y

/-- Summing `primeOrderHash` over any finite index set equals hashing the coordinatewise sums. -/
public theorem primeOrderHash_sum {ι : Type*} (s : Finset ι) (F : PrimeOrderGroupFamily)
    (d : F.Desc) (h : F.Carrier d) (x y : ι → ZMod (F.order d)) :
    ∑ i ∈ s, primeOrderHash F d h (x i) (y i) =
      primeOrderHash F d h (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  simp only [primeOrderHash, PrimeOrderGroupFamily.pedersenCommit,
    Finset.sum_add_distrib, Finset.sum_smul]

/-- `k`-party commutative hash over any `PrimeOrderGroupFamily`:
`H(x₁, …, xₖ, y₁, …, yₖ) = ∑ i, h(xᵢ, yᵢ)` (`main.tex:227`, written additively). -/
public def primeOrderMultiHash (F : PrimeOrderGroupFamily) (d : F.Desc) (h : F.Carrier d)
    {k : ℕ} (x y : Fin k → ZMod (F.order d)) : F.Carrier d :=
  ∑ i : Fin k, primeOrderHash F d h (x i) (y i)

/-- **Repaired Equation (1) (`main.tex:234-238`) over any `PrimeOrderGroupFamily`** (including
the order-`q` Schnorr subgroup of `(ZMod p)ˣ` and prime-order elliptic curves):
`∑ i, h(xᵢ, yᵢ) = h(∑ i, xᵢ, ∑ i, yᵢ)`. -/
public theorem primeOrderMultiHash_eq_hash_sum (F : PrimeOrderGroupFamily) (d : F.Desc)
    (h : F.Carrier d) {k : ℕ} (x y : Fin k → ZMod (F.order d)) :
    primeOrderMultiHash F d h x y = primeOrderHash F d h (∑ i, x i) (∑ i, y i) := by
  simp only [primeOrderMultiHash, primeOrderHash, PrimeOrderGroupFamily.pedersenCommit,
    Finset.sum_add_distrib, Finset.sum_smul]

/-- `primeOrderMultiHash` is invariant under independent permutations of `x` and `y`. -/
public theorem primeOrderMultiHash_perm (F : PrimeOrderGroupFamily) (d : F.Desc)
    (h : F.Carrier d) {k : ℕ} (x y : Fin k → ZMod (F.order d)) (σ τ : Equiv.Perm (Fin k)) :
    primeOrderMultiHash F d h (x ∘ σ) (y ∘ τ) = primeOrderMultiHash F d h x y := by
  rw [primeOrderMultiHash_eq_hash_sum, primeOrderMultiHash_eq_hash_sum]
  congr 1
  · exact Equiv.sum_comp σ x
  · exact Equiv.sum_comp τ y

/-- `primeOrderMultiHash` is a commutative hash function (Definition 6, `main.tex:185-187`). -/
public theorem primeOrderMultiHash_comm (F : PrimeOrderGroupFamily) (d : F.Desc)
    (h : F.Carrier d) {k : ℕ} :
    IsCommutativeHash
      (fun z : Fin k → ZMod (F.order d) × ZMod (F.order d) ↦
        primeOrderMultiHash F d h (fun i ↦ (z i).1) (fun i ↦ (z i).2)) := by
  intro z σ
  exact primeOrderMultiHash_perm F d h (fun i ↦ (z i).1) (fun i ↦ (z i).2) σ σ

/-- Execution of the 4-step Multiparty Commutative Hashing Protocol (`main.tex:207-222`) over
any `PrimeOrderGroupFamily`: the server sends nonces `sentNonces : Fin k → Nonce`, receives
`(hᵢ, recvNonces i)` from each participant `i` (where `owner` hashes `(x owner + m, y owner)` and
every other participant `i ≠ owner` hashes `(x i, y i)`), verifies that every nonce matches
`sentNonces`, and outputs `some (∑ i, hᵢ)` on match or `none` (error) otherwise. -/
public def primeOrderProtocolRun {Nonce : Type*} [DecidableEq Nonce]
    (F : PrimeOrderGroupFamily) (d : F.Desc) (h : F.Carrier d) {k : ℕ}
    (owner : Fin k) (x y : Fin k → ZMod (F.order d)) (m : ZMod (F.order d))
    (sentNonces recvNonces : Fin k → Nonce) : Option (F.Carrier d) :=
  if ∀ i, recvNonces i = sentNonces i then
    some (∑ i : Fin k, primeOrderHash F d h (if i = owner then x i + m else x i) (y i))
  else
    none

/-- **Protocol correctness (`main.tex:207-222`)**: when all participants echo their nonces, the
server outputs `some (h(m + ∑ i, x i, ∑ i, y i))`. -/
public theorem primeOrderProtocolRun_honest {Nonce : Type*} [DecidableEq Nonce]
    (F : PrimeOrderGroupFamily) (d : F.Desc) (h : F.Carrier d) {k : ℕ}
    (owner : Fin k) (x y : Fin k → ZMod (F.order d)) (m : ZMod (F.order d))
    (nonces : Fin k → Nonce) :
    primeOrderProtocolRun F d h owner x y m nonces nonces =
      some (primeOrderHash F d h (m + ∑ i, x i) (∑ i, y i)) := by
  simp only [primeOrderProtocolRun, implies_true, ↓reduceIte]
  congr 1
  rw [show (∑ i : Fin k, primeOrderHash F d h (if i = owner then x i + m else x i) (y i)) =
      primeOrderMultiHash F d h (fun i ↦ if i = owner then x i + m else x i) y from rfl,
    primeOrderMultiHash_eq_hash_sum]
  congr 1
  have hsum : (∑ i : Fin k, if i = owner then x i + m else x i) = m + ∑ i, x i := by
    have hfun : (fun i : Fin k ↦ if i = owner then x i + m else x i) =
        fun i ↦ x i + if i = owner then m else 0 := by
      ext i
      by_cases hi : i = owner <;> simp [hi]
    rw [hfun, Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq', add_comm]
  exact hsum

/-- **Data-owner independence (`main.tex:131, 144`)**: in any `PrimeOrderGroupFamily`, the
honest protocol output is identical regardless of which participant `owner` holds the plaintext
`m`. -/
public theorem primeOrderProtocolRun_owner_independent {Nonce : Type*} [DecidableEq Nonce]
    (F : PrimeOrderGroupFamily) (d : F.Desc) (h : F.Carrier d) {k : ℕ}
    (owner₁ owner₂ : Fin k) (x y : Fin k → ZMod (F.order d)) (m : ZMod (F.order d))
    (nonces : Fin k → Nonce) :
    primeOrderProtocolRun F d h owner₁ x y m nonces nonces =
      primeOrderProtocolRun F d h owner₂ x y m nonces nonces := by
  rw [primeOrderProtocolRun_honest, primeOrderProtocolRun_honest]

/-- **Participant-order (commutativity) independence (`main.tex:131, 144`)**: permuting the
participants' secret pairs `(xᵢ, yᵢ)` leaves the honest protocol output unchanged. -/
public theorem primeOrderProtocolRun_perm_independent {Nonce : Type*} [DecidableEq Nonce]
    (F : PrimeOrderGroupFamily) (d : F.Desc) (h : F.Carrier d) {k : ℕ}
    (owner₁ owner₂ : Fin k) (x y : Fin k → ZMod (F.order d)) (m : ZMod (F.order d))
    (σ : Equiv.Perm (Fin k)) (nonces : Fin k → Nonce) :
    primeOrderProtocolRun F d h owner₁ (x ∘ σ) (y ∘ σ) m nonces nonces =
      primeOrderProtocolRun F d h owner₂ x y m nonces nonces := by
  rw [primeOrderProtocolRun_honest, primeOrderProtocolRun_honest]
  simp only [Function.comp_apply, Equiv.sum_comp σ x, Equiv.sum_comp σ y]

/-- **Fixed-key message injectivity (Section 4 remark, `main.tex:257`)**: fixing keys `(x, y)`,
distinct messages `m₁ ≠ m₂` in `ZMod (F.order d)` produce distinct protocol hashes. -/
public theorem primeOrderProtocolRun_injective_message (F : PrimeOrderGroupFamily) (d : F.Desc)
    (h : F.Carrier d) {k : ℕ} (x y : Fin k → ZMod (F.order d)) :
    Function.Injective (fun m : ZMod (F.order d) ↦
      primeOrderHash F d h (m + ∑ i, x i) (∑ i, y i)) := by
  intro m₁ m₂ heq
  obtain ⟨α, hα⟩ := F.smul_generator_surjective d h
  dsimp only [primeOrderHash] at heq
  rw [← hα, F.pedersenCommit_smul_generator_eq_iff] at heq
  exact add_right_cancel (add_right_cancel heq)

/-- **Per-party share secrecy (`main.tex:129-130`)**: whenever `h ≠ 0`, a participant's
contribution `primeOrderHash F d h x y` under a uniform second key `y : ZMod (F.order d)` is
uniformly distributed on `F.Carrier d` and independent of `x` (and hence also hides `x₁ + m`
for the data owner). Direct recall of
`Cslib.Crypto.PrimeOrderGroupFamily.pedersenCommitLaw_eq_uniform_of_ne_zero`. -/
public theorem primeOrderProtocol_party_share_uniform (F : PrimeOrderGroupFamily) (d : F.Desc)
    {h : F.Carrier d} (hh : h ≠ 0) (x : ZMod (F.order d)) :
    (PMF.uniformOfFintype (ZMod (F.order d))).map (fun y ↦ primeOrderHash F d h x y) =
      (PMF.uniformOfFintype (ZMod (F.order d))).map (fun γ ↦ γ • F.generator d) :=
  F.pedersenCommitLaw_eq_uniform_of_ne_zero d hh x

/-- **Doubled plaintext space remark (`main.tex:441`)**: when the data owner sends
`h(m₁ + x₁, m₂ + y₁)` for `(m₁, m₂) ∈ (ZMod q)²`, two plaintexts collide under fixed keys if and
only if they collide directly under `primeOrderHash F d h`. -/
public theorem primeOrderProtocol_doublePlaintext_collision_iff (F : PrimeOrderGroupFamily)
    (d : F.Desc) (h : F.Carrier d) {k : ℕ} (x y : Fin k → ZMod (F.order d))
    (m₁ m₂ m₁' m₂' : ZMod (F.order d)) :
    primeOrderHash F d h (m₁ + ∑ i, x i) (m₂ + ∑ i, y i) =
      primeOrderHash F d h (m₁' + ∑ i, x i) (m₂' + ∑ i, y i) ↔
      primeOrderHash F d h m₁ m₂ = primeOrderHash F d h m₁' m₂' := by
  dsimp only [primeOrderHash]
  rw [F.pedersenCommit_add, F.pedersenCommit_add]
  exact add_left_inj _

/-! ### Theorem 1 (`main.tex:226-256`): Full uniform strict PPT one-wayness reduction -/

/-- Pad a little-endian bit string with trailing `false` bits to fixed width `w`. -/
public def padBits (w : ℕ) (bs : List Bool) : List Bool :=
  bs ++ List.replicate (w - bs.length) false

/-- If `bs.length ≤ w`, then `(padBits w bs).length = w`. -/
public theorem length_padBits {w : ℕ} {bs : List Bool} (h : bs.length ≤ w) :
    (padBits w bs).length = w := by
  simp only [padBits, List.length_append, List.length_replicate]
  omega

/-- Padding a little-endian bit string with trailing `false` bits preserves `ofBits`. -/
public theorem ofBits_padBits (w : ℕ) (bs : List Bool) :
    ofBits (padBits w bs) = ofBits bs := by
  rw [padBits, ofBits_append, ofBits_replicate_false, mul_zero, add_zero]

/-- Sum `count` contiguous `w`-bit little-endian chunks of `word` starting at chunk `start`. -/
public def sumChunks (word : List Bool) (w start : ℕ) : ℕ → ℕ
  | 0 => 0
  | count + 1 =>
      sumChunks word w start count +
        ofBits ((word.drop ((start + count) * w)).take w)

/-- For fixed `start` and `count`, `sumChunks` is computable in polynomial time whenever the chunk
width `w` is computable in polynomial time in unary. -/
public theorem computableInPolyTime_sumChunks {α : Type} {enc : α ↪ List Bool}
    {word : α → List Bool} {w : α → ℕ}
    (hword : ComputableInPolyTime word enc encBits)
    (hw : ComputableInPolyTime w enc encUnary) (start count : ℕ) :
    ComputableInPolyTime (fun a ↦ sumChunks (word a) (w a) start count) enc encNat := by
  induction count with
  | zero =>
      exact ComputableInPolyTime.const 0
  | succ c ih =>
      simp only [sumChunks]
      have hidx : ComputableInPolyTime (fun a ↦ (start + c) * w a) enc encUnary :=
        ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (start + c)) hw
      have hdrop : ComputableInPolyTime (fun a ↦ (word a).drop ((start + c) * w a)) enc encBits :=
        hword.bitsDropWithInput hidx
      have hchunk : ComputableInPolyTime
          (fun a ↦ ((word a).drop ((start + c) * w a)).take (w a)) enc encBits :=
        hdrop.bitsTakeWithInput hw
      have hnum : ComputableInPolyTime
          (fun a ↦ ofBits (((word a).drop ((start + c) * w a)).take (w a))) enc encNat := by
        have hcomp := ComputableInPolyTime.bitsBinaryValue.comp
          (ComputableInPolyTime.bitsReverse.comp hchunk)
        have heq :
            (fun a ↦ Cslib.BitString.binaryValue
              (((word a).drop ((start + c) * w a)).take (w a)).reverse) =
            fun a ↦ ofBits (((word a).drop ((start + c) * w a)).take (w a)) := by
          funext a
          rw [← ofBits_reverse, List.reverse_reverse]
        rwa [← heq]
      exact ComputableInPolyTime.binary_add' ih hnum

/-- Encode a `k`-tuple of `ZMod (F.order d)` scalars as `k` fixed-width chunks of width
`w = (encNat (F.order d)).length`. -/
public def encodeScalarVec (w : ℕ) {k : ℕ} (v : Fin k → ℕ) : List Bool :=
  ((List.finRange k).map fun i ↦ padBits w (v i).bits).flatten

/-- Length of `encodeScalarVec w v` when every entry's bit length is at most `w`. -/
public theorem length_encodeScalarVec {w k : ℕ} {v : Fin k → ℕ}
    (hlen : ∀ i, (v i).bits.length ≤ w) :
    (encodeScalarVec w v).length = k * w := by
  unfold encodeScalarVec
  rw [List.length_flatten, List.map_map]
  have hmap : (List.finRange k).map (List.length ∘ fun i ↦ padBits w (v i).bits) =
      List.replicate k w := by
    refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
    simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, List.getElem_replicate]
    exact length_padBits (hlen ⟨j, by simpa using hj₁⟩)
  rw [hmap, List.sum_replicate, smul_eq_mul]

/-- Extracting chunk `j` from a flattened list of `w`-bit blocks returns the `j`-th block. -/
private theorem take_drop_flatten_fixed {α : Type*} {w : ℕ} (L : List (List α))
    (hL : ∀ b ∈ L, b.length = w) {j : ℕ} (hj : j < L.length) :
    (L.flatten.drop (j * w)).take w = L[j] := by
  induction L generalizing j with
  | nil => simp at hj
  | cons b bs ih =>
      have hb : b.length = w := hL b (List.mem_cons_self ..)
      have hbs : ∀ c ∈ bs, c.length = w := fun c hc ↦ hL c (List.mem_cons_of_mem _ hc)
      cases j with
      | zero =>
          simp only [zero_mul, List.drop_zero, List.flatten_cons, List.getElem_cons_zero]
          exact List.take_left' hb
      | succ j' =>
          have hj' : j' < bs.length := by simpa using hj
          simp only [List.flatten_cons, List.getElem_cons_succ]
          rw [show (j' + 1) * w = b.length + j' * w by rw [hb]; ring,
            List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _),
            List.nil_append, Nat.add_sub_cancel_left]
          exact ih hbs hj'

/-- `sumChunks` on the first `k` chunks of `encodeScalarVec w v₁ ++ encodeScalarVec w v₂`
recovers `∑ i, v₁ i` whenever every entry has bit length at most `w`. -/
public theorem sumChunks_encodeScalarVec_append_left {w k : ℕ} {v₁ v₂ : Fin k → ℕ}
    (h₁ : ∀ i, (v₁ i).bits.length ≤ w) (h₂ : ∀ i, (v₂ i).bits.length ≤ w) :
    sumChunks (encodeScalarVec w v₁ ++ encodeScalarVec w v₂) w 0 k = ∑ i : Fin k, v₁ i := by
  let Lx := (List.finRange k).map fun i ↦ padBits w (v₁ i).bits
  let Ly := (List.finRange k).map fun i ↦ padBits w (v₂ i).bits
  let L := Lx ++ Ly
  have hflat : encodeScalarVec w v₁ ++ encodeScalarVec w v₂ = L.flatten := by
    simp [encodeScalarVec, L, Lx, Ly, List.flatten_append]
  have hLlen : ∀ b ∈ L, b.length = w := by
    intro b hb
    rcases List.mem_append.mp hb with h | h
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      exact length_padBits (h₁ i)
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      exact length_padBits (h₂ i)
  have haux : ∀ m (hm : m ≤ k),
      sumChunks L.flatten w 0 m = ∑ j : Fin m, v₁ ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ := by
    intro m hm
    induction m with
    | zero => simp [sumChunks]
    | succ m' ih =>
        rw [sumChunks, ih (Nat.le_of_succ_le hm), Fin.sum_univ_castSucc]
        congr 1
        have hlt : m' < L.length := by simp [L, Lx, Ly]; omega
        rw [zero_add, take_drop_flatten_fixed L hLlen hlt]
        have hltLx : m' < Lx.length := by simp [Lx]; omega
        rw [List.getElem_append_left hltLx]
        simp [Lx, ofBits_padBits, ofBits_bits]
  rw [hflat, haux k le_rfl]

/-- `sumChunks` on the second `k` chunks of `encodeScalarVec w v₁ ++ encodeScalarVec w v₂`
recovers `∑ i, v₂ i` whenever every entry has bit length at most `w`. -/
public theorem sumChunks_encodeScalarVec_append_right {w k : ℕ} {v₁ v₂ : Fin k → ℕ}
    (h₁ : ∀ i, (v₁ i).bits.length ≤ w) (h₂ : ∀ i, (v₂ i).bits.length ≤ w) :
    sumChunks (encodeScalarVec w v₁ ++ encodeScalarVec w v₂) w k k = ∑ i : Fin k, v₂ i := by
  let Lx := (List.finRange k).map fun i ↦ padBits w (v₁ i).bits
  let Ly := (List.finRange k).map fun i ↦ padBits w (v₂ i).bits
  let L := Lx ++ Ly
  have hflat : encodeScalarVec w v₁ ++ encodeScalarVec w v₂ = L.flatten := by
    simp [encodeScalarVec, L, Lx, Ly, List.flatten_append]
  have hLlen : ∀ b ∈ L, b.length = w := by
    intro b hb
    rcases List.mem_append.mp hb with h | h
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      exact length_padBits (h₁ i)
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      exact length_padBits (h₂ i)
  have haux : ∀ m (hm : m ≤ k),
      sumChunks L.flatten w k m = ∑ j : Fin m, v₂ ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ := by
    intro m hm
    induction m with
    | zero => simp [sumChunks]
    | succ m' ih =>
        rw [sumChunks, ih (Nat.le_of_succ_le hm), Fin.sum_univ_castSucc]
        congr 1
        have hlt : k + m' < L.length := by simp [L, Lx, Ly]; omega
        rw [take_drop_flatten_fixed L hLlen hlt]
        have hleLx : Lx.length ≤ k + m' := by simp [Lx]
        rw [List.getElem_append_right hleLx]
        have hsub : k + m' - Lx.length = m' := by simp [Lx]
        simp [Ly, hsub, ofBits_padBits, ofBits_bits]
  rw [hflat, haux k le_rfl]

/-- Encode a `k`-party input `(x, y)` for `primeOrderMultiHash` as `2 * k` fixed-width chunks
of width `(encNat (F.order d)).length`. -/
public def encodeMultiInput (F : PrimeOrderGroupFamily) (k : ℕ) (d : F.Desc)
    (x y : Fin k → ZMod (F.order d)) : List Bool :=
  let w := (encNat (F.order d)).length
  encodeScalarVec w (fun i ↦ (x i).val) ++ encodeScalarVec w (fun i ↦ (y i).val)

private theorem bits_length_val_le (F : PrimeOrderGroupFamily) (d : F.Desc)
    (x : ZMod (F.order d)) :
    x.val.bits.length ≤ (encNat (F.order d)).length := by
  simp only [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le_size (le_of_lt x.val_lt)

/-- `encodeMultiInput` has length `2 * k * (encNat (F.order d)).length`. -/
public theorem length_encodeMultiInput (F : PrimeOrderGroupFamily) (k : ℕ) (d : F.Desc)
    (x y : Fin k → ZMod (F.order d)) :
    (encodeMultiInput F k d x y).length = 2 * k * (encNat (F.order d)).length := by
  simp only [encodeMultiInput, List.length_append,
    length_encodeScalarVec (fun i ↦ bits_length_val_le F d (x i)),
    length_encodeScalarVec (fun i ↦ bits_length_val_le F d (y i))]
  ring

/-- `sumChunks` on the first `k` chunks of `encodeMultiInput` recovers `∑ i, (x i).val`. -/
public theorem sumChunks_left_encodeMultiInput (F : PrimeOrderGroupFamily) (k : ℕ) (d : F.Desc)
    (x y : Fin k → ZMod (F.order d)) :
    sumChunks (encodeMultiInput F k d x y) (encNat (F.order d)).length 0 k =
      ∑ i : Fin k, (x i).val :=
  sumChunks_encodeScalarVec_append_left
    (fun i ↦ bits_length_val_le F d (x i)) (fun i ↦ bits_length_val_le F d (y i))

/-- `sumChunks` on the second `k` chunks of `encodeMultiInput` recovers `∑ i, (y i).val`. -/
public theorem sumChunks_right_encodeMultiInput (F : PrimeOrderGroupFamily) (k : ℕ) (d : F.Desc)
    (x y : Fin k → ZMod (F.order d)) :
    sumChunks (encodeMultiInput F k d x y) (encNat (F.order d)).length k k =
      ∑ i : Fin k, (y i).val :=
  sumChunks_encodeScalarVec_append_right
    (fun i ↦ bits_length_val_le F d (x i)) (fun i ↦ bits_length_val_le F d (y i))

/-- Word-level `k`-party commutative hash over any `PrimeOrderGroupFamily` (`main.tex:227`):
splits `word` into `2 * k` chunks of width `(encNat (F.order pk.1)).length`, sums the two
`k`-element halves, and evaluates `F.encodePedersenCommit`. -/
public def encodedPrimeOrderMultiHash (F : PrimeOrderGroupFamily) (k : ℕ)
    (pk : F.Desc × List Bool) (word : List Bool) : List Bool :=
  let w := (encNat (F.order pk.1)).length
  F.encodePedersenCommit (pk.1, pk.2, sumChunks word w 0 k, sumChunks word w k k)

/-- Validity predicate for `encodedPrimeOrderMultiHash`: word length equals
`2 * k * (encNat (F.order pk.1)).length`. -/
public def validMultiHashInput (F : PrimeOrderGroupFamily) (k : ℕ) (_n : ℕ)
    (pk : F.Desc × List Bool) (word : List Bool) : Bool :=
  word.length == 2 * k * (encNat (F.order pk.1)).length

/-- On `encodeMultiInput F k d x y` under encoded second base `F.encode d h`,
`encodedPrimeOrderMultiHash` computes `F.encode d (primeOrderMultiHash F d h x y)`. -/
public theorem encodedPrimeOrderMultiHash_encodeMultiInput (F : PrimeOrderGroupFamily) (k : ℕ)
    (d : F.Desc) (h : F.Carrier d) (x y : Fin k → ZMod (F.order d)) :
    encodedPrimeOrderMultiHash F k (d, F.encode d h) (encodeMultiInput F k d x y) =
      F.encode d (primeOrderMultiHash F d h x y) := by
  simp only [encodedPrimeOrderMultiHash, sumChunks_left_encodeMultiInput,
    sumChunks_right_encodeMultiInput, PrimeOrderGroupFamily.encodePedersenCommit_encode,
    primeOrderMultiHash_eq_hash_sum, primeOrderHash]
  congr 2 <;> simp [Nat.cast_sum]

/-- The chunk width `(encNat (F.order d)).length` is computable in polynomial time in unary. -/
private theorem computableInPolyTime_orderWidth (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (fun d : F.Desc ↦ (encNat (F.order d)).length) F.encDesc encUnary := by
  have hbits : ComputableInPolyTime (fun d : F.Desc ↦ encNat (F.order d)) F.encDesc encBits :=
    F.computableInPolyTime_order.encoding_comp
  exact ComputableInPolyTime.length_bits.comp hbits

/-- `encodedPrimeOrderMultiHash F k` is computable in deterministic polynomial time. -/
public theorem computableInPolyTime_encodedPrimeOrderMultiHash (F : PrimeOrderGroupFamily)
    (k : ℕ) :
    ComputableInPolyTime
      (fun p : (F.Desc × List Bool) × List Bool ↦ encodedPrimeOrderMultiHash F k p.1 p.2)
      (encPair (encPair F.encDesc encBits) encBits) encBits := by
  let E := encPair (encPair F.encDesc encBits) encBits
  have hp := ComputableInPolyTime.id' (encIn := E)
  have hd : ComputableInPolyTime (fun p : (F.Desc × List Bool) × List Bool ↦ p.1.1) E F.encDesc :=
    hp.fst'.fst'
  have hh : ComputableInPolyTime (fun p : (F.Desc × List Bool) × List Bool ↦ p.1.2) E encBits :=
    hp.fst'.snd'
  have hword : ComputableInPolyTime (fun p : (F.Desc × List Bool) × List Bool ↦ p.2) E encBits :=
    hp.snd'
  have hw : ComputableInPolyTime
      (fun p : (F.Desc × List Bool) × List Bool ↦ (encNat (F.order p.1.1)).length) E encUnary :=
    (computableInPolyTime_orderWidth F).comp hd
  have hsx := computableInPolyTime_sumChunks hword hw 0 k
  have hsy := computableInPolyTime_sumChunks hword hw k k
  exact F.computableInPolyTime_encodePedersenCommit.comp (hd.prod (hh.prod (hsx.prod hsy)))

/-- Uniform input distribution on `(Fin k → ZMod q) × (Fin k → ZMod q)` encoded via
`encodeMultiInput`. -/
public noncomputable def sampleMultiInput (F : PrimeOrderGroupFamily) (k : ℕ) (_n : ℕ)
    (pk : F.Desc × List Bool) : PMF (List Bool) :=
  (PMF.uniformOfFintype ((Fin k → ZMod (F.order pk.1)) × (Fin k → ZMod (F.order pk.1)))).map
    fun p ↦ encodeMultiInput F k pk.1 p.1 p.2

/-- **PPT reduction from a `primeOrderMultiHash` inverter to the discrete-logarithm game**
(following the proof of Theorem 1, `main.tex:229-256`): sample `(r, s)` via `F.sampleExp`,
form the challenge `target = h(r, s) = H(r, 0, …, 0, s, 0, …, 0)`, invoke `adversary` on `target`,
collapse the returned `2k`-tuple to `(∑ xᵢ*, ∑ yᵢ*)`, and extract `α` via `extractNat`. -/
public noncomputable def multiHashInverterToDL (F : PrimeOrderGroupFamily) (k : ℕ)
    (adversary : InverterFor (F.Desc × List Bool))
    (n : ℕ) (pk : F.Desc × List Bool) : ProbComp (List Bool) := do
  let r ← F.sampleExp n pk.1
  let s ← F.sampleExp n pk.1
  let target := F.encodePedersenCommit (pk.1, pk.2, r, s)
  let preimage ← adversary n pk target
  let w := (encNat (F.order pk.1)).length
  let sumX := sumChunks preimage w 0 k
  let sumY := sumChunks preimage w k k
  return (PrimeOrderGroupFamily.extractNat (F.order pk.1) sumY r s sumX).bits

/-- `multiHashInverterToDL` is uniformly strict PPT whenever `adversary` is uniformly strict PPT. -/
public theorem isPPTOn_multiHashInverterToDL (F : PrimeOrderGroupFamily) (k : ℕ)
    {adversary : InverterFor (F.Desc × List Bool)}
    (hA : IsPPTOn (encPair encUnary (encPair (encPair F.encDesc encBits) encBits)) encBits
      (fun p ↦ adversary p.1 p.2.1 p.2.2)) :
    IsPPTOn (encPair encUnary (encPair F.encDesc encBits)) encBits
      (fun p ↦ multiHashInverterToDL F k adversary p.1 p.2) := by
  let E0 := encPair encUnary (encPair F.encDesc encBits)
  let E1 := encPair E0 encNat
  let E2 := encPair E1 encNat
  let E3 := encPair E2 encBits
  have hp0 := ComputableInPolyTime.id' (encIn := E0)
  have hr : IsPPTOn E0 encNat (fun p : ℕ × F.Desc × List Bool ↦ F.sampleExp p.1 p.2.1) :=
    F.isPPTOn_sampleExp hp0.fst' hp0.snd'.fst'
  have hp1 := ComputableInPolyTime.id' (encIn := E1)
  have hs : IsPPTOn E1 encNat
      (fun p : (ℕ × F.Desc × List Bool) × ℕ ↦ F.sampleExp p.1.1 p.1.2.1) :=
    F.isPPTOn_sampleExp hp1.fst'.fst' hp1.fst'.snd'.fst'
  have hp2 := ComputableInPolyTime.id' (encIn := E2)
  have htarget : ComputableInPolyTime
      (fun p : ((ℕ × F.Desc × List Bool) × ℕ) × ℕ ↦
        (p.1.1.1, (p.1.1.2, F.encodePedersenCommit (p.1.1.2.1, p.1.1.2.2, p.1.2, p.2))))
      E2 (encPair encUnary (encPair (encPair F.encDesc encBits) encBits)) := by
    have hd2 := hp2.fst'.fst'.snd'.fst'
    have hh2 := hp2.fst'.fst'.snd'.snd'
    have hr2 := hp2.fst'.snd'
    have hs2 := hp2.snd'
    exact hp2.fst'.fst'.fst'.prod
      (hp2.fst'.fst'.snd'.prod
        (F.computableInPolyTime_encodePedersenCommit.comp (hd2.prod (hh2.prod (hr2.prod hs2)))))
  have hinv : IsPPTOn E2 encBits
      (fun p : ((ℕ × F.Desc × List Bool) × ℕ) × ℕ ↦
        adversary p.1.1.1 p.1.1.2 (F.encodePedersenCommit (p.1.1.2.1, p.1.1.2.2, p.1.2, p.2))) :=
    hA.preprocess htarget
  have hp3 := ComputableInPolyTime.id' (encIn := E3)
  have hd3 := hp3.fst'.fst'.fst'.snd'.fst'
  have hw3 : ComputableInPolyTime
      (fun p : (((ℕ × F.Desc × List Bool) × ℕ) × ℕ) × List Bool ↦
        (encNat (F.order p.1.1.1.2.1)).length) E3 encUnary :=
    (computableInPolyTime_orderWidth F).comp hd3
  have hpre3 := hp3.snd'
  have hsumX := computableInPolyTime_sumChunks hpre3 hw3 0 k
  have hsumY := computableInPolyTime_sumChunks hpre3 hw3 k k
  have hr3 := hp3.fst'.fst'.snd'
  have hs3 := hp3.fst'.snd'
  have hextract : ComputableInPolyTime
      (fun p : (((ℕ × F.Desc × List Bool) × ℕ) × ℕ) × List Bool ↦
        (PrimeOrderGroupFamily.extractNat (F.order p.1.1.1.2.1)
          (sumChunks p.2 (encNat (F.order p.1.1.1.2.1)).length k k)
          p.1.1.2 p.1.2
          (sumChunks p.2 (encNat (F.order p.1.1.1.2.1)).length 0 k)).bits)
      E3 encBits :=
    (PrimeOrderGroupFamily.computableInPolyTime_extractNat hd3 hsumY hr3 hs3 hsumX).encoding_comp
  unfold multiHashInverterToDL
  exact hr.bind_with (hs.bind_with (hinv.bind_with hextract.isPPTOn))

/-- For `k ≥ 1`, summing a uniform `k`-tuple of elements of `ZMod q` gives a uniform element
of `ZMod q`. -/
public theorem uniformOfFintype_map_sum_fin {q k : ℕ} [NeZero q] (hk : 1 ≤ k) :
    (PMF.uniformOfFintype (Fin k → ZMod q)).map (fun x : Fin k → ZMod q ↦ ∑ i, x i) =
      PMF.uniformOfFintype (ZMod q) := by
  let φ : (Fin k → ZMod q) →+ ZMod q :=
    { toFun := fun x ↦ ∑ i, x i
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [Finset.sum_add_distrib] }
  have hsurj : Function.Surjective φ := by
    intro c
    let i₀ : Fin k := ⟨0, by omega⟩
    refine ⟨fun i ↦ if i = i₀ then c else 0, ?_⟩
    simp [φ]
  exact PMF.uniformOfFintype_map_addHom φ hsurj

/-- The probability that a uniform `y : ZMod q` differs from a fixed `y₀ : ZMod q` is at least
`1 / 2` whenever `q` is prime (so `2 ≤ q`). -/
private theorem half_le_uniform_ne_prob {q : ℕ} (hq : q.Prime) (y₀ : ZMod q) :
    have : NeZero q := ⟨hq.ne_zero⟩
    (2 : ℝ≥0∞)⁻¹ ≤
      ((PMF.uniformOfFintype (ZMod q)).map fun y ↦ decide (y ≠ y₀)) true := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hsum : ((PMF.uniformOfFintype (ZMod q)).map fun y ↦ decide (y ≠ y₀)) true +
      ((PMF.uniformOfFintype (ZMod q)).map fun y ↦ decide (y = y₀)) true = 1 := by
    have hcomp : ((PMF.uniformOfFintype (ZMod q)).map fun y ↦ decide (y = y₀)) true =
        ((PMF.uniformOfFintype (ZMod q)).map fun y ↦ decide (y ≠ y₀)) false := by
      simp only [PMF.map_apply]
      refine tsum_congr fun y ↦ ?_
      by_cases hy : y = y₀ <;> simp [hy]
    rw [hcomp]
    exact PMF.apply_true_add_apply_false _
  have heq : ((PMF.uniformOfFintype (ZMod q)).map fun y ↦ decide (y = y₀)) true =
      (q : ℝ≥0∞)⁻¹ := by
    rw [PMF.map_apply, tsum_eq_single y₀]
    · simp [PMF.uniformOfFintype_apply, ZMod.card]
    · intro y hy; simp [hy]
  have hle : (q : ℝ≥0∞)⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_le_inv.mpr (by exact_mod_cast hq.two_le)
  have hhalf : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := ENNReal.inv_two_add_inv_two
  rw [heq] at hsum
  have hfin : (q : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hq.ne_zero)
  calc
    (2 : ℝ≥0∞)⁻¹ = 1 - (2 : ℝ≥0∞)⁻¹ := by
      rw [← hhalf, ENNReal.add_sub_cancel_right (by simp)]
    _ ≤ 1 - (q : ℝ≥0∞)⁻¹ := tsub_le_tsub_left hle 1
    _ = ((PMF.uniformOfFintype (ZMod q)).map fun y ↦ decide (y ≠ y₀)) true := by
      rw [← hsum, ENNReal.add_sub_cancel_right hfin]

/-- Fixed-`(d, α)` exact reduction inequality (ideal uniform challenge `(x, y)`):
inverting `encodedPrimeOrderMultiHash` succeeds at most twice as often as the ideal-challenge
extractor succeeds in recovering `α`. -/
private theorem fixed_inversion_le_two_mul_idealDL (F : PrimeOrderGroupFamily) {k : ℕ}
    (hk : 1 ≤ k) (adversary : InverterFor (F.Desc × List Bool)) (n : ℕ) (d : F.Desc)
    (α : ZMod (F.order d)) :
    let pk := (d, F.encode d (α • F.generator d))
    let q := F.order d
    let w := (encNat q).length
    ((sampleMultiInput F k n pk).bind fun word ↦
      (ProbComp.eval (adversary n pk (encodedPrimeOrderMultiHash F k pk word))).map
        fun pre ↦ isPreimageFor (Digest := fun _ ↦ List Bool)
          (encodedPrimeOrderMultiHash F k) (validMultiHashInput F k)
          n pk (encodedPrimeOrderMultiHash F k pk word) pre) true ≤
    2 * ((PMF.uniformOfFintype (ZMod q)).bind fun x ↦
          (PMF.uniformOfFintype (ZMod q)).bind fun y ↦
            (ProbComp.eval
              (adversary n pk (F.encode d (F.pedersenCommit d (α • F.generator d) x y)))).map
              fun pre ↦ decide ((PrimeOrderGroupFamily.extractNat q
                (sumChunks pre w k k) x.val y.val (sumChunks pre w 0 k) : ZMod q) = α)) true := by
  intro pk q w
  set h := α • F.generator d
  -- Step 1: Collapse the uniform `(Fin k → ZMod q)²` input distribution to uniform `(x, y) ∈ (ZMod
  -- q)²`.
  have hcollapse :
      ((sampleMultiInput F k n pk).bind fun word ↦
        (ProbComp.eval (adversary n pk (encodedPrimeOrderMultiHash F k pk word))).map
          fun pre ↦ isPreimageFor (Digest := fun _ ↦ List Bool)
            (encodedPrimeOrderMultiHash F k) (validMultiHashInput F k)
            n pk (encodedPrimeOrderMultiHash F k pk word) pre) =
      (PMF.uniformOfFintype (ZMod q)).bind fun x ↦
        (PMF.uniformOfFintype (ZMod q)).bind fun y ↦
          (ProbComp.eval (adversary n pk (F.encode d (F.pedersenCommit d h x y)))).map
            fun pre ↦ isPreimageFor (Digest := fun _ ↦ List Bool)
              (encodedPrimeOrderMultiHash F k) (validMultiHashInput F k)
              n pk (F.encode d (F.pedersenCommit d h x y)) pre := by
    dsimp only [sampleMultiInput, pk]
    rw [PMF.bind_map, ← PMF.uniformOfFintype_prod, PMF.bind_bind]
    have hsum1 := uniformOfFintype_map_sum_fin (q := q) hk
    calc
      (PMF.uniformOfFintype (Fin k → ZMod q)).bind (fun vx ↦
        ((PMF.uniformOfFintype (Fin k → ZMod q)).map (Prod.mk vx)).bind fun p ↦
          (ProbComp.eval (adversary n (d, F.encode d h)
            (encodedPrimeOrderMultiHash F k (d, F.encode d h)
              (encodeMultiInput F k d p.1 p.2)))).map
            fun pre ↦ isPreimageFor (Digest := fun _ ↦ List Bool)
              (encodedPrimeOrderMultiHash F k) (validMultiHashInput F k)
              n (d, F.encode d h)
              (encodedPrimeOrderMultiHash F k (d, F.encode d h)
                (encodeMultiInput F k d p.1 p.2)) pre)
          = (PMF.uniformOfFintype (Fin k → ZMod q)).bind (fun vx ↦
              ((PMF.uniformOfFintype (Fin k → ZMod q)).map (fun vy ↦ ∑ i, vy i)).bind fun y ↦
                (ProbComp.eval (adversary n (d, F.encode d h)
                  (F.encode d (F.pedersenCommit d h (∑ i, vx i) y)))).map
                  fun pre ↦ isPreimageFor (Digest := fun _ ↦ List Bool)
                    (encodedPrimeOrderMultiHash F k) (validMultiHashInput F k)
                    n (d, F.encode d h)
                    (F.encode d (F.pedersenCommit d h (∑ i, vx i) y)) pre) := by
            congr 1 with vx
            rw [PMF.bind_map, PMF.bind_map]
            simp only [Function.comp_def, encodedPrimeOrderMultiHash_encodeMultiInput,
              primeOrderMultiHash_eq_hash_sum, primeOrderHash]
      _ = ((PMF.uniformOfFintype (Fin k → ZMod q)).map (fun vx ↦ ∑ i, vx i)).bind (fun x ↦
            (PMF.uniformOfFintype (ZMod q)).bind fun y ↦
              (ProbComp.eval (adversary n (d, F.encode d h)
                (F.encode d (F.pedersenCommit d h x y)))).map
                fun pre ↦ isPreimageFor (Digest := fun _ ↦ List Bool)
                  (encodedPrimeOrderMultiHash F k) (validMultiHashInput F k)
                  n (d, F.encode d h) (F.encode d (F.pedersenCommit d h x y)) pre) := by
            rw [PMF.bind_map, hsum1]
            rfl
      _ = _ := by rw [hsum1]
  rw [hcollapse]
  -- Step 2: Change variables `(z, y) ↦ (z - y * α, y)` on BOTH sides so the challenge is `z • g`,
  -- independent of `y`.
  have hchg (K : ZMod q → ZMod q → Game) :
      ((PMF.uniformOfFintype (ZMod q)).bind fun x ↦
        (PMF.uniformOfFintype (ZMod q)).bind fun y ↦ K x y) =
      (PMF.uniformOfFintype (ZMod q)).bind fun z ↦
        (PMF.uniformOfFintype (ZMod q)).bind fun y ↦ K (z - y * α) y := by
    rw [PMF.bind_comm]
    conv_rhs => rw [PMF.bind_comm]
    congr 1; funext y
    simpa only [← sub_eq_add_neg] using
      (PMF.uniformOfFintype_bind_add_right (-(y * α)) (fun x ↦ K x y)).symm
  conv_lhs => rw [hchg]
  conv_rhs => rw [hchg]
  -- Simplify `pedersenCommit d h (z - y * α) y = z • g`.
  have hped (z y : ZMod q) :
      F.pedersenCommit d h (z - y * α) y = z • F.generator d := by
    rw [PrimeOrderGroupFamily.pedersenCommit_smul_generator, sub_add_cancel]
  simp only [hped]
  -- Move the `y` draw inside the adversary output on both sides.
  have hlhs_comm :
      ((PMF.uniformOfFintype (ZMod q)).bind fun z ↦
        (PMF.uniformOfFintype (ZMod q)).bind fun _y ↦
          (ProbComp.eval (adversary n pk (F.encode d (z • F.generator d)))).map
            fun pre ↦ isPreimageFor (Digest := fun _ ↦ List Bool)
              (encodedPrimeOrderMultiHash F k) (validMultiHashInput F k)
              n pk (F.encode d (z • F.generator d)) pre) =
      (PMF.uniformOfFintype (ZMod q)).bind fun z ↦
        (ProbComp.eval (adversary n pk (F.encode d (z • F.generator d)))).map
          fun pre ↦ isPreimageFor (Digest := fun _ ↦ List Bool)
            (encodedPrimeOrderMultiHash F k) (validMultiHashInput F k)
            n pk (F.encode d (z • F.generator d)) pre := by
    congr 1; funext z
    exact PMF.bind_const (PMF.uniformOfFintype (ZMod q)) _
  have hrhs_comm :
      ((PMF.uniformOfFintype (ZMod q)).bind fun z ↦
        (PMF.uniformOfFintype (ZMod q)).bind fun y ↦
          (ProbComp.eval (adversary n pk (F.encode d (z • F.generator d)))).map
            fun pre ↦ decide ((PrimeOrderGroupFamily.extractNat q
              (sumChunks pre w k k) (z - y * α).val y.val (sumChunks pre w 0 k) : ZMod q) = α)) =
      (PMF.uniformOfFintype (ZMod q)).bind fun z ↦
        (ProbComp.eval (adversary n pk (F.encode d (z • F.generator d)))).bind fun pre ↦
          (PMF.uniformOfFintype (ZMod q)).map fun y ↦
            decide ((PrimeOrderGroupFamily.extractNat q
              (sumChunks pre w k k) (z - y * α).val y.val (sumChunks pre w 0 k) : ZMod q) = α) := by
    congr 1 with z
    simp only [PMF.map, Function.comp_def]
    rw [PMF.bind_comm]
  rw [hlhs_comm, hrhs_comm]
  -- Multiply by `2⁻¹` on both sides and compare pointwise on `(z, pre)`.
  have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2netop : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  rw [← ENNReal.inv_mul_le_iff h2ne0 h2netop]
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun z ↦ ?_
  rw [← mul_assoc, mul_comm (2 : ℝ≥0∞)⁻¹, mul_assoc]
  gcongr
  rw [PMF.map_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun pre ↦ ?_
  by_cases hwin :
      isPreimageFor (Digest := fun _ ↦ List Bool)
        (encodedPrimeOrderMultiHash F k) (validMultiHashInput F k)
        n pk (F.encode d (z • F.generator d)) pre = true
  · simp only [hwin, ite_true]
    rw [mul_comm (2 : ℝ≥0∞)⁻¹]
    gcongr
    have hpre_eq :
        F.pedersenCommit d h (sumChunks pre w 0 k : ZMod q) (sumChunks pre w k k : ZMod q) =
          z • F.generator d := by
      have hheq := (isPreimageFor_eq_true_iff.mp hwin).2
      simp only [encodedPrimeOrderMultiHash, pk, PrimeOrderGroupFamily.encodePedersenCommit_encode]
        at hheq
      exact F.encode_injective d hheq
    have hlin : (sumChunks pre w 0 k : ZMod q) + (sumChunks pre w k k : ZMod q) * α = z := by
      have h1 : F.pedersenCommit d h (sumChunks pre w 0 k : ZMod q) (sumChunks pre w k k : ZMod q) =
          F.pedersenCommit d h z 0 := by
        simpa [PrimeOrderGroupFamily.pedersenCommit] using hpre_eq
      simpa using (F.pedersenCommit_smul_generator_eq_iff d α _ _ z 0).mp h1
    refine (half_le_uniform_ne_prob (F.prime_order d) (sumChunks pre w k k : ZMod q)).trans ?_
    simp only [PMF.map_apply]
    refine tsum_le_tsum fun y ↦ ?_
    by_cases hy : y ≠ (sumChunks pre w k k : ZMod q)
    · have hne_symm : (sumChunks pre w k k : ZMod q) ≠ y := hy.symm
      have hextr :
          (PrimeOrderGroupFamily.extractNat q (sumChunks pre w k k) (z - y * α).val y.val
            (sumChunks pre w 0 k) : ZMod q) = α := by
        rw [PrimeOrderGroupFamily.extractNat_cast (q := q)
          (by simpa [ZMod.natCast_zmod_val] using hne_symm)]
        simp only [ZMod.natCast_zmod_val]
        have hdiff : ((z - y * α) - (sumChunks pre w 0 k : ZMod q)) =
            ((sumChunks pre w k k : ZMod q) - y) * α := by
          linear_combination -hlin
        rw [hdiff, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hne_symm), one_mul]
      simp [hy, hextr, q]
    · simp [hy]
  · simp [Bool.eq_false_iff.mpr hwin]

/-- **Concrete zero-extra-hypothesis bound for Theorem 1 (`main.tex:226-256`)** over any
`PrimeOrderGroupFamily`: for any `k ≥ 1` and any inverter `adversary`,
`Pr[Invert encodedPrimeOrderMultiHash F k] ≤
  2 * Pr[DL (multiHashInverterToDL F k adversary)] + 4 / 2 ^ n`. -/
public theorem succProbability_inversionGameFor_multiHash_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) {k : ℕ} (hk : 1 ≤ k)
    (adversary : InverterFor (F.Desc × List Bool)) (n : ℕ) :
    Game.succProbability
      (inversionGameFor (F.groupHashSetup setup) (sampleMultiInput F k)
        (encodedPrimeOrderMultiHash F k) (validMultiHashInput F k) adversary n) ≤
      2 * Game.succProbability
        (F.discreteLogGame setup (multiHashInverterToDL F k adversary) n) +
      4 / 2 ^ n := by
  let invG := inversionGameFor (F.groupHashSetup setup) (sampleMultiInput F k)
    (encodedPrimeOrderMultiHash F k) (validMultiHashInput F k) adversary n
  let dlG := F.discreteLogGame setup (multiHashInverterToDL F k adversary) n
  let idealDL : Game :=
    (setup n).bind fun d ↦
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α ↦
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x ↦
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun y ↦
            (ProbComp.eval (adversary n (d, F.encode d (α • F.generator d))
              (F.encode d (F.pedersenCommit d (α • F.generator d) x y)))).map
              fun pre ↦ decide ((PrimeOrderGroupFamily.extractNat (F.order d)
                (sumChunks pre (encNat (F.order d)).length k k)
                x.val y.val
                (sumChunks pre (encNat (F.order d)).length 0 k) : ZMod (F.order d)) = α)
  -- Part A: `succProbability invG ≤ 2 * succProbability idealDL`.
  have hpartA : Game.succProbability invG ≤ 2 * Game.succProbability idealDL := by
    have henn : invG true ≤ 2 * idealDL true := by
      dsimp only [invG, idealDL]
      rw [inversionGameFor_eq_bind]
      dsimp only [PrimeOrderGroupFamily.groupHashSetup,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
      simp only [PMF.bind_bind, PMF.pure_bind]
      rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun d ↦ ?_
      rw [← mul_assoc, mul_comm (2 : ℝ≥0∞), mul_assoc]
      gcongr
      rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun α ↦ ?_
      rw [← mul_assoc, mul_comm (2 : ℝ≥0∞), mul_assoc]
      gcongr
      simpa only [PMF.map, Function.comp_def] using
        fixed_inversion_le_two_mul_idealDL F hk adversary n d α
    have hto := ENNReal.toNNReal_mono
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (idealDL.apply_ne_top true)) henn
    simpa [Game.succProbability, ENNReal.toNNReal_mul, ENNReal.toNNReal_ofNat] using hto
  -- Part B: `Game.advantage dlG idealDL ≤ 2 / 2 ^ n` via `advantage_bind_sampleExp_pair_le`.
  have hpartB : Game.advantage dlG idealDL ≤ 2 / 2 ^ n := by
    have hdl_eq : dlG =
        (setup n).bind fun d ↦
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α ↦
            (ProbComp.eval (F.sampleExp n d)).bind fun r ↦
              (ProbComp.eval (F.sampleExp n d)).bind fun s ↦
                (ProbComp.eval (adversary n (d, F.encode d (α • F.generator d))
                  (F.encode d (F.pedersenCommit d (α • F.generator d)
                    (r : ZMod (F.order d)) (s : ZMod (F.order d)))))).map
                  fun pre ↦ decide ((PrimeOrderGroupFamily.extractNat (F.order d)
                    (sumChunks pre (encNat (F.order d)).length k k)
                    (r : ZMod (F.order d)).val (s : ZMod (F.order d)).val
                    (sumChunks pre (encNat (F.order d)).length 0 k) : ZMod (F.order d)) = α) := by
      dsimp only [dlG, PrimeOrderGroupFamily.discreteLogGame, multiHashInverterToDL,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
        PrimeOrderGroupFamily.encodePedersenCommit_encode, ofBits_bits, PMF.map, Function.comp_def]
      refine PMF.bind_congr_on_support (setup n) _ _ fun d _ ↦ ?_
      refine PMF.bind_congr_on_support _ _ _ fun α _ ↦ ?_
      refine PMF.bind_congr_on_support _ _ _ fun r hr ↦ ?_
      refine PMF.bind_congr_on_support _ _ _ fun s hs ↦ ?_
      have hrlt : r < F.order d :=
        ProbComp.lt_of_mem_support_sampleModNat (F.prime_order d).pos hr
      have hslt : s < F.order d :=
        ProbComp.lt_of_mem_support_sampleModNat (F.prime_order d).pos hs
      simp only [ZMod.val_natCast_of_lt hrlt, ZMod.val_natCast_of_lt hslt]
    rw [hdl_eq]
    refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d ↦ ?_
    refine Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod (F.order d))) _ _ fun α ↦ ?_
    exact F.advantage_bind_sampleExp_pair_le n d fun x y ↦
      (ProbComp.eval (adversary n (d, F.encode d (α • F.generator d))
        (F.encode d (F.pedersenCommit d (α • F.generator d) x y)))).map
        fun pre ↦ decide ((PrimeOrderGroupFamily.extractNat (F.order d)
          (sumChunks pre (encNat (F.order d)).length k k)
          x.val y.val
          (sumChunks pre (encNat (F.order d)).length 0 k) : ZMod (F.order d)) = α)
  -- Combine Parts A and B.
  have hideal_le : Game.succProbability idealDL ≤ Game.succProbability dlG + 2 / 2 ^ n := by
    have hdist : nndist (Game.succProbability dlG) (Game.succProbability idealDL) ≤ 2 / 2 ^ n :=
      hpartB
    rw [NNReal.nndist_eq, max_le_iff] at hdist
    exact tsub_le_iff_left.mp hdist.2
  calc
    Game.succProbability invG ≤ 2 * Game.succProbability idealDL := hpartA
    _ ≤ 2 * (Game.succProbability dlG + 2 / 2 ^ n) := by gcongr
    _ = 2 * Game.succProbability dlG + 4 / 2 ^ n := by
      rw [mul_add, ← mul_div_assoc]
      norm_num

/-- **Theorem 1 (`main.tex:226-228`) over any `PrimeOrderGroupFamily`**:
if the discrete logarithm problem is hard for `(F, setup)`, then for any number of participants
`k ≥ 1`, the `k`-party commutative hash `H(x₁, …, xₖ, y₁, …, yₖ) = ∑ i, h(xᵢ, yᵢ)` is a
uniform strict PPT one-way hash family (`OneWayForOn`). -/
public theorem primeOrderMultiHash_oneWayForOn {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup) {k : ℕ} (hk : 1 ≤ k) :
    OneWayForOn (encPair F.encDesc encBits) (F.groupHashSetup setup)
      (sampleMultiInput F k) (encodedPrimeOrderMultiHash F k) (validMultiHashInput F k) := by
  refine OneWayForOn.of_negligible (computableInPolyTime_encodedPrimeOrderMultiHash F k)
    fun adversary hA ↦ ?_
  have hdlNeg : Negligible fun n ↦
      Game.succProbability (F.discreteLogGame setup (multiHashInverterToDL F k adversary) n) :=
    hDL _ (isPPTOn_multiHashInverterToDL F k hA)
  have htwoDL : Negligible fun n ↦
      2 * Game.succProbability
        (F.discreteLogGame setup (multiHashInverterToDL F k adversary) n) := by
    simpa [two_mul] using hdlNeg.add_fun hdlNeg
  have hgeom : Negligible fun n : ℕ ↦ (4 : ℝ≥0) / 2 ^ n := by
    have hbase : Negligible fun n : ℕ ↦ (1 / 2 : ℝ≥0) ^ n :=
      negligible_geometric (by norm_num : (1 / 2 : ℝ≥0) < 1)
    have h4 := hbase.polynomiallyBounded_mul (p := fun _ ↦ 4) (by fun_prop)
    refine h4.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    simp [div_eq_mul_inv, inv_pow]
  exact negligible_of_le (htwoDL.add_fun hgeom)
    (fun n ↦ succProbability_inversionGameFor_multiHash_le F setup hk adversary n)

/-- **Theorem 1 specialized to Schnorr safe-prime subgroups (`Cslib.Crypto.schnorrGroups`)**:
the order-`q` subgroup repair of Section 4 (`main.tex:226-228`) is one-way under the
discrete-logarithm assumption in `Cslib.Crypto.schnorrGroups`. -/
public theorem schnorrMultiHash_oneWayForOn
    {setup : ℕ → PMF schnorrGroups.Desc} (hDL : schnorrGroups.DiscreteLog setup)
    {k : ℕ} (hk : 1 ≤ k) :
    OneWayForOn (encPair schnorrGroups.encDesc encBits) (schnorrGroups.groupHashSetup setup)
      (sampleMultiInput schnorrGroups k) (encodedPrimeOrderMultiHash schnorrGroups k)
      (validMultiHashInput schnorrGroups k) :=
  primeOrderMultiHash_oneWayForOn hDL hk

/-- **Section 3 remark applied to the multiparty hash (`main.tex:189`)**: for `k ≥ 2`, the
commutative multiparty hash `encodedPrimeOrderMultiHash F k` is NOT collision-resistant:
swapping coordinates `(1, 0, …, 0)` and `(0, 1, 0, …, 0)` is a deterministic polynomial-time
collision finder that succeeds with probability `1`. -/
public theorem primeOrderMultiHash_not_collisionResistantForOn (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) {k : ℕ} (hk : 2 ≤ k) :
    ¬ CollisionResistantForOn (Param := F.Desc × List Bool) (Digest := fun _ ↦ List Bool)
        (encPair F.encDesc encBits) (F.groupHashSetup setup)
        (encodedPrimeOrderMultiHash F k) (validMultiHashInput F k) := by
  let block0 (w : ℕ) : List Bool := List.replicate w false
  let block1 (w : ℕ) : List Bool := true :: List.replicate (w - 1) false
  let m₁ (w : ℕ) : List Bool :=
    block1 w ++ block0 w ++ List.replicate ((2 * k - 2) * w) false
  let m₂ (w : ℕ) : List Bool :=
    block0 w ++ block1 w ++ List.replicate ((2 * k - 2) * w) false
  let pairGen : ℕ × (F.Desc × List Bool) → List Bool × List Bool := fun p ↦
    let w := (encNat (F.order p.2.1)).length
    (m₁ w, m₂ w)
  have hpoly : ComputableInPolyTime pairGen
      (encPair encUnary (encPair F.encDesc encBits)) (encPair encBits encBits) := by
    let E := encPair encUnary (encPair F.encDesc encBits)
    have hp := ComputableInPolyTime.id' (encIn := E)
    have hw : ComputableInPolyTime
        (fun p : ℕ × F.Desc × List Bool ↦ (encNat (F.order p.2.1)).length) E encUnary :=
      (computableInPolyTime_orderWidth F).comp hp.snd'.fst'
    have hrep0 : ComputableInPolyTime
        (fun p : ℕ × F.Desc × List Bool ↦ List.replicate (encNat (F.order p.2.1)).length false)
        E encBits :=
      (ComputableInPolyTime.bitsReplicate false).comp hw
    have hw1 : ComputableInPolyTime
        (fun p : ℕ × F.Desc × List Bool ↦ (encNat (F.order p.2.1)).length - 1) E encUnary :=
      ComputableInPolyTime.unary_sub' hw (ComputableInPolyTime.const 1)
    have hrep1 : ComputableInPolyTime
        (fun p : ℕ × F.Desc × List Bool ↦
          true :: List.replicate ((encNat (F.order p.2.1)).length - 1) false) E encBits :=
      ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true])
        ((ComputableInPolyTime.bitsReplicate false).comp hw1)
    have hrest : ComputableInPolyTime
        (fun p : ℕ × F.Desc × List Bool ↦
          List.replicate ((2 * k - 2) * (encNat (F.order p.2.1)).length) false) E encBits :=
      (ComputableInPolyTime.bitsReplicate false).comp
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (2 * k - 2)) hw)
    exact (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend hrep1 hrep0) hrest).prod
      (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend hrep0 hrep1) hrest)
  refine not_collisionResistantForOn_of_polyTime_collision pairGen hpoly fun n pk hpk ↦ ?_
  set d := pk.1
  set w := (encNat (F.order d)).length
  have hw_pos : 1 ≤ w := by
    have hpos : 0 < F.order d := (F.prime_order d).pos
    simp only [w, encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_pos.mpr hpos
  have hlen1 : (m₁ w).length = 2 * k * w := by
    simp only [m₁, block0, block1, List.length_append, List.length_cons, List.length_replicate]
    have h1 : w - 1 + 1 = w := by omega
    have h2 : 2 + (2 * k - 2) = 2 * k := by omega
    calc
      w - 1 + 1 + w + (2 * k - 2) * w = (2 + (2 * k - 2)) * w := by rw [h1]; ring
      _ = 2 * k * w := by rw [h2]
  have hlen2 : (m₂ w).length = 2 * k * w := by
    simp only [m₂, block0, block1, List.length_append, List.length_cons, List.length_replicate]
    have h1 : w - 1 + 1 = w := by omega
    have h2 : 2 + (2 * k - 2) = 2 * k := by omega
    calc
      w + (w - 1 + 1) + (2 * k - 2) * w = (2 + (2 * k - 2)) * w := by rw [h1]; ring
      _ = 2 * k * w := by rw [h2]
  have hne : m₁ w ≠ m₂ w := by
    intro heq
    have h0 := congrArg List.head? heq
    cases hw' : w with
    | zero => omega
    | succ w' =>
        simp only [m₁, m₂, block0, block1, hw', List.replicate_succ, List.cons_append,
          List.head?_cons, Option.some.injEq, Bool.true_eq_false] at h0
  -- Evaluate `sumChunks` on `m₁ w` and `m₂ w` via `encodeMultiInput`.
  let x₁ : Fin k → ZMod (F.order d) := fun i ↦ if i.val = 0 then 1 else 0
  let x₂ : Fin k → ZMod (F.order d) := fun i ↦ if i.val = 1 then 1 else 0
  let y₀ : Fin k → ZMod (F.order d) := fun _ ↦ 0
  have hbits1 : (1 : ZMod (F.order d)).val.bits = [true] := by
    have hval1 : (1 : ZMod (F.order d)).val = 1 := by
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (F.prime_order d).one_lt]
    rw [hval1]
    decide
  have hpad0 : padBits w [] = block0 w := by simp [padBits, block0]
  have hpad1 : padBits w [true] = block1 w := by simp [padBits, block1]
  have hflat_rep (m : ℕ) :
      (List.replicate m (block0 w)).flatten = List.replicate (m * w) false := by
    induction m with
    | zero => simp
    | succ r ih =>
        rw [List.replicate_succ, List.flatten_cons, ih]
        dsimp only [block0]
        rw [← List.replicate_add]
        congr 1; ring
  have hy_enc : encodeScalarVec w (fun i ↦ (y₀ i).val) = List.replicate (k * w) false := by
    unfold encodeScalarVec
    have hmap : ((List.finRange k).map fun i ↦ padBits w (y₀ i).val.bits) =
        List.replicate k (block0 w) := by
      refine List.ext_getElem (by simp) fun j _ _ ↦ by simp [y₀, hpad0]
    rw [hmap, hflat_rep]
  have hrep_comb : (k - 2) * w + k * w = (2 * k - 2) * w := by
    have hk2 : (k - 2) + k = 2 * k - 2 := by omega
    rw [← add_mul, hk2]
  have hm1_eq : m₁ w = encodeMultiInput F k d x₁ y₀ := by
    have hx_enc : encodeScalarVec w (fun i ↦ (x₁ i).val) =
        block1 w ++ block0 w ++ List.replicate ((k - 2) * w) false := by
      unfold encodeScalarVec
      have hmap : ((List.finRange k).map fun i ↦ padBits w (x₁ i).val.bits) =
          block1 w :: block0 w :: List.replicate (k - 2) (block0 w) := by
        refine List.ext_getElem (by simp; omega) fun j hj₁ hj₂ ↦ ?_
        simp only [List.getElem_map, List.getElem_finRange]
        match j with
        | 0 => simp [x₁, hbits1, hpad1]
        | 1 => simp [x₁, hpad0]
        | j' + 2 => simp [x₁, hpad0]
      rw [hmap, List.flatten_cons, List.flatten_cons, hflat_rep, List.append_assoc]
    dsimp only [m₁, encodeMultiInput]
    rw [hx_enc, hy_enc]
    conv_rhs => rw [List.append_assoc, ← List.replicate_add, hrep_comb]
  have hm2_eq : m₂ w = encodeMultiInput F k d x₂ y₀ := by
    have hx_enc : encodeScalarVec w (fun i ↦ (x₂ i).val) =
        block0 w ++ block1 w ++ List.replicate ((k - 2) * w) false := by
      unfold encodeScalarVec
      have hmap : ((List.finRange k).map fun i ↦ padBits w (x₂ i).val.bits) =
          block0 w :: block1 w :: List.replicate (k - 2) (block0 w) := by
        refine List.ext_getElem (by simp; omega) fun j hj₁ hj₂ ↦ ?_
        simp only [List.getElem_map, List.getElem_finRange]
        match j with
        | 0 => simp [x₂, hpad0]
        | 1 => simp [x₂, hbits1, hpad1]
        | j' + 2 => simp [x₂, hpad0]
      rw [hmap, List.flatten_cons, List.flatten_cons, hflat_rep, List.append_assoc]
    dsimp only [m₂, encodeMultiInput]
    rw [hx_enc, hy_enc]
    conv_rhs => rw [List.append_assoc, ← List.replicate_add, hrep_comb]
  have hsum_eq : ∑ i : Fin k, (x₁ i).val = ∑ i : Fin k, (x₂ i).val := by
    let σ := Equiv.swap (⟨0, by omega⟩ : Fin k) (⟨1, by omega⟩ : Fin k)
    have hx_perm : ∀ i : Fin k, (x₁ (σ i)).val = (x₂ i).val := by
      intro i
      by_cases h0 : i = ⟨0, by omega⟩
      · subst h0; simp [x₁, x₂, σ]
      · by_cases h1 : i = ⟨1, by omega⟩
        · subst h1; simp [x₁, x₂, σ]
        · have hσ : σ i = i := Equiv.swap_apply_of_ne_of_ne h0 h1
          have hv0 : i.val ≠ 0 := fun hv ↦ h0 (Fin.ext hv)
          have hv1 : i.val ≠ 1 := fun hv ↦ h1 (Fin.ext hv)
          simp [x₁, x₂, hσ, hv0, hv1]
    calc
      ∑ i : Fin k, (x₁ i).val = ∑ i : Fin k, (x₁ (σ i)).val := (Equiv.sum_comp σ _).symm
      _ = ∑ i : Fin k, (x₂ i).val := Finset.sum_congr rfl fun i _ ↦ hx_perm i
  refine ⟨?_, ?_, hne, ?_⟩
  · change (m₁ w).length == 2 * k * w
    simp [hlen1]
  · change (m₂ w).length == 2 * k * w
    simp [hlen2]
  · change encodedPrimeOrderMultiHash F k pk (m₁ w) = encodedPrimeOrderMultiHash F k pk (m₂ w)
    rw [hm1_eq, hm2_eq]
    dsimp only [encodedPrimeOrderMultiHash]
    change F.encodePedersenCommit
        (d, pk.2, sumChunks (encodeMultiInput F k d x₁ y₀) (encNat (F.order d)).length 0 k,
          sumChunks (encodeMultiInput F k d x₁ y₀) (encNat (F.order d)).length k k) =
      F.encodePedersenCommit
        (d, pk.2, sumChunks (encodeMultiInput F k d x₂ y₀) (encNat (F.order d)).length 0 k,
          sumChunks (encodeMultiInput F k d x₂ y₀) (encNat (F.order d)).length k k)
    rw [sumChunks_left_encodeMultiInput, sumChunks_right_encodeMultiInput,
      sumChunks_left_encodeMultiInput, sumChunks_right_encodeMultiInput, hsum_eq]

end Papers.arxiv_2311_17498
