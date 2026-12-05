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

public import CslibFrontier.Crypto.Computational.DiscreteLog.CyclicGroupFamily
public import Papers.arxiv_2311_17498.ChaumVanHeijstPfitzmann
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Languages.Probabilistic.UniformNat.Support
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement

/-!
# Literal Safe-Prime Primitive-Root One-Wayness (Theorem 1 under Definition 7)

Formalization of Theorem 1 (`main.tex:226-228`) directly under the
literal parameters of Definition 7 (`main.tex:195-197`), where `p = 2q + 1` is a safe prime and
`a, b` are primitive elements of `(ZMod p)ˣ` (order `2q = p - 1`).

As shown in `ChaumVanHeijstPfitzmann.lean`, Equation (1) (`main.tex:234-238`) fails by the factor
`a ^ q = -1 ≠ 1` for primitive roots of order `2q`. Nevertheless, Theorem 1 itself remains true
under literal Definition 7: this module constructs the `CyclicGroupFamily` `safePrimeCyclicGroups`
of full safe-prime multiplicative groups `(ZMod p)ˣ` of order `2q` and proves `OneWayForOn` for
the literal `k`-party Chaum–van Heijst–Pfitzmann hash `H(x₁, …, xₖ, y₁, …, yₖ) = ∏ i, a^xᵢ b^yᵢ`
directly from `CyclicDiscreteLog safePrimeCyclicGroups setup` without using Equation (1).

## Main definitions

* `Papers.arxiv_2311_17498.SafePrimeGroup.Valid`, `SafePrimeGroup.Desc`,
  `safePrimeCyclicGroups`: the `CyclicGroupFamily` of safe-prime multiplicative groups `(ZMod p)ˣ`
  with primitive root generators.
* `Papers.arxiv_2311_17498.safePrimePrimitiveHashSetup`: draws `d ← setup n` and a uniform
  primitive root `b` of `(ZMod d.modulus)ˣ`, matching literal Definition 7.
* `Papers.arxiv_2311_17498.encodedSafePrimeMultiHash`, `sampleSafePrimeMultiInput`,
  `safePrimeInverterToDL`: word-level literal `k`-party CvHP hash and uniform strict PPT
  discrete-logarithm extractor.

## Main results

* `Papers.arxiv_2311_17498.safePrimeMultiHash_oneWayForOn`: Theorem 1 (`main.tex:226-228`)
  under literal Definition 7 (safe prime `p = 2q + 1`, primitive roots `a, b` of `(ZMod p)ˣ`,
  `k ≥ 1`).
-/

public section

namespace Papers.arxiv_2311_17498

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal BigOperators

namespace SafePrimeGroup

/-- Prime modulus `p` of a raw safe-prime group triple `(p, q, a)`. -/
public abbrev rawModulus (d : ℕ × ℕ × ℕ) : ℕ := d.1

/-- Sophie Germain prime `q = (p - 1) / 2` of a raw safe-prime group triple `(p, q, a)`. -/
public abbrev rawOrderQ (d : ℕ × ℕ × ℕ) : ℕ := d.2.1

/-- Primitive-root generator residue `a` of a raw safe-prime group triple `(p, q, a)`. -/
public abbrev rawGeneratorResidue (d : ℕ × ℕ × ℕ) : ℕ := d.2.2

/-- Validity of public safe-prime group parameters `(p, q, a)`: `p` and `q` are prime,
`p = 2q + 1`, `1 < a < p`, and `a` is a primitive root of `(ZMod p)ˣ` (order `p - 1 = 2q`). -/
public structure Valid (d : ℕ × ℕ × ℕ) : Prop where
  /-- `p` is prime. -/
  prime_modulus : (rawModulus d).Prime
  /-- `q` is prime. -/
  prime_q : (rawOrderQ d).Prime
  /-- Safe-prime relation `p = 2 * q + 1`. -/
  safe_eq : rawModulus d = 2 * rawOrderQ d + 1
  /-- Generator residue exceeds `1`. -/
  one_lt_generator : 1 < rawGeneratorResidue d
  /-- Generator residue is reduced modulo `p`. -/
  generator_lt : rawGeneratorResidue d < rawModulus d
  /-- `a` is a primitive root of `(ZMod p)ˣ`. -/
  generator_prim :
    IsPrimitiveRoot
      (ZMod.unitOfCoprime (rawGeneratorResidue d)
        (Nat.coprime_comm.mp ((prime_modulus.coprime_iff_not_dvd).mpr
          (Nat.not_dvd_of_pos_of_lt (by omega) generator_lt))))
      (rawModulus d - 1)

/-- Public safe-prime group parameters `(p, q, a)` with validity proofs. -/
public abbrev Desc : Type := { d : ℕ × ℕ × ℕ // Valid d }

/-- The safe prime modulus `p`. -/
public abbrev Desc.modulus (d : Desc) : ℕ := rawModulus d.val

/-- The Sophie Germain prime `q = (p - 1) / 2`. -/
public abbrev Desc.orderQ (d : Desc) : ℕ := rawOrderQ d.val

/-- The generator residue `a`. -/
public abbrev Desc.generatorResidue (d : Desc) : ℕ := rawGeneratorResidue d.val

/-- The full group order `2 * q = p - 1`. -/
public abbrev Desc.order (d : Desc) : ℕ := 2 * d.orderQ

/-- `d.modulus - 1 = d.order`. -/
public theorem Desc.modulus_sub_one (d : Desc) : d.modulus - 1 = d.order := by
  have := d.2.safe_eq
  dsimp only [Desc.modulus, Desc.order, Desc.orderQ, rawModulus, rawOrderQ] at this ⊢
  omega

/-- The generator as a unit in `(ZMod d.modulus)ˣ`. -/
public def generatorUnit (d : Desc) : (ZMod d.modulus)ˣ :=
  ZMod.unitOfCoprime d.generatorResidue
    (Nat.coprime_comm.mp ((d.2.prime_modulus.coprime_iff_not_dvd).mpr
      (Nat.not_dvd_of_pos_of_lt
        (by
          have := d.2.one_lt_generator
          dsimp only [Desc.generatorResidue, rawGeneratorResidue] at this ⊢
          omega)
        d.2.generator_lt)))

/-- The generator unit is a primitive root of order `2 * q`. -/
public theorem generatorUnit_prim (d : Desc) : IsPrimitiveRoot (generatorUnit d) d.order := by
  rw [← d.modulus_sub_one]
  exact d.2.generator_prim

/-- The multiplicative group `(ZMod p)ˣ`, written additively. -/
public abbrev Carrier (d : Desc) : Type := Additive (ZMod d.modulus)ˣ

local instance instFactModulusPrime (d : Desc) : Fact d.modulus.Prime := ⟨d.2.prime_modulus⟩

local instance instFactOrderQPrime (d : Desc) : Fact d.orderQ.Prime := ⟨d.2.prime_q⟩

local instance instNeZeroOrder (d : Desc) : NeZero d.order :=
  ⟨Nat.mul_ne_zero two_ne_zero d.2.prime_q.ne_zero⟩

/-- Every element of `(ZMod p)ˣ` satisfies `u ^ (2 * q) = 1`. -/
public theorem pow_order (d : Desc) (u : (ZMod d.modulus)ˣ) : u ^ d.order = 1 := by
  have hcard : Fintype.card (ZMod d.modulus)ˣ = d.order := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime d.2.prime_modulus, d.modulus_sub_one]
  rw [← hcard]
  exact pow_card_eq_one

/-- `ZMod (2 * q)`-module structure on `Carrier d = Additive (ZMod p)ˣ`. -/
public abbrev zmodModule (d : Desc) : Module (ZMod d.order) (Carrier d) :=
  AddCommMonoid.zmodModule fun x ↦ Additive.toMul.injective (by
    rw [toMul_nsmul, pow_order, toMul_zero])

/-- Local `Module (ZMod d.order)` instance on `Carrier d` inside `SafePrimeGroup`. -/
local instance instZModModule (d : Desc) : Module (ZMod d.order) (Carrier d) := zmodModule d

/-- The additive generator of `Carrier d`. -/
public def generator (d : Desc) : Carrier d :=
  Additive.ofMul (generatorUnit d)

/-- `Carrier d` has cardinality `2 * q`. -/
public theorem card_carrier (d : Desc) : Nat.card (Carrier d) = d.order := by
  change Nat.card (ZMod d.modulus)ˣ = 2 * d.orderQ
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime d.2.prime_modulus, d.modulus_sub_one]

/-- `α ↦ α • generator d` is injective on `ZMod (2 * q)`. -/
public theorem smul_generator_injective (d : Desc) :
    Function.Injective fun α : ZMod d.order ↦ α • generator d := by
  intro α β h
  dsimp only at h
  have hmul : (generatorUnit d) ^ α.val = (generatorUnit d) ^ β.val := by
    have h' := congrArg Additive.toMul h
    rw [← ZMod.natCast_zmod_val α, ← ZMod.natCast_zmod_val β,
      Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at h'
    simpa only [toMul_nsmul, generator, toMul_ofMul] using h'
  exact ZMod.val_injective d.order ((generatorUnit_prim d).pow_inj α.val_lt β.val_lt hmul)

/-- Encode a unit in `(ZMod p)ˣ` as the binary digits of its residue modulo `p`. -/
public def encode (d : Desc) (x : Carrier d) : List Bool :=
  (((Additive.toMul x : (ZMod d.modulus)ˣ) : ZMod d.modulus).val).bits

/-- Encoding is injective. -/
public theorem encode_injective (d : Desc) : Function.Injective (encode d) := fun _ _ h ↦
  Additive.toMul.injective (Units.ext (ZMod.val_injective _ (encNat.injective h)))

/-- Encoded group multiplication modulo `p`. -/
public def add : Desc × List Bool × List Bool → List Bool
  | (d, x, y) => (ofBits x * ofBits y % d.modulus).bits

/-- `add` implements group addition on encoded elements. -/
public theorem add_encode (d : Desc) (x y : Carrier d) :
    add (d, encode d x, encode d y) = encode d (x + y) := by
  simp only [add, encode, ofBits_bits, toMul_add, Units.val_mul, ZMod.val_mul]

/-- Encoded exponentiation modulo `p`. -/
public def smul : Desc × ℕ × List Bool → List Bool
  | (d, a, x) => (ofBits x ^ a % d.modulus).bits

/-- `smul` implements scalar multiplication on encoded elements. -/
public theorem smul_encode (d : Desc) (a : ℕ) (x : Carrier d) :
    smul (d, a, encode d x) = encode d ((a : ZMod d.order) • x) := by
  rw [Nat.cast_smul_eq_nsmul]
  simp only [smul, encode, ofBits_bits, toMul_nsmul, Units.val_pow_eq_pow_val]
  rw [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]

/-- Encoded generator equals the binary digits of `d.generatorResidue`. -/
public theorem encode_generator (d : Desc) :
    encode d (generator d) = d.generatorResidue.bits := by
  change (((generatorUnit d : (ZMod d.modulus)ˣ) : ZMod d.modulus).val).bits = _
  rw [generatorUnit, ZMod.coe_unitOfCoprime, ZMod.val_natCast,
    Nat.mod_eq_of_lt d.2.generator_lt]

/-- Encode `Desc` as the binary triple `(p, q, a)`. -/
public def encDesc : Desc ↪ List Bool :=
  (Function.Embedding.subtype _).trans (encPair encNat (encPair encNat encNat))

private theorem computableInPolyTime_val :
    ComputableInPolyTime (Subtype.val : Desc → ℕ × ℕ × ℕ) encDesc
      (encPair encNat (encPair encNat encNat)) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

/-- `Desc.orderQ` is computable in polynomial time. -/
public theorem computableInPolyTime_orderQ :
    ComputableInPolyTime Desc.orderQ encDesc encNat := by
  have := computableInPolyTime_val
  unfold Desc.orderQ rawOrderQ
  fun_prop

/-- `Desc.order = 2 * q` is computable in polynomial time. -/
public theorem computableInPolyTime_order :
    ComputableInPolyTime Desc.order encDesc encNat := by
  have := computableInPolyTime_orderQ
  unfold Desc.order
  exact ComputableInPolyTime.binary_mul' (.const 2) this

/-- Encoded generator is computable in polynomial time. -/
public theorem computableInPolyTime_generator :
    ComputableInPolyTime (fun d ↦ encode d (generator d)) encDesc encBits := by
  have := computableInPolyTime_val
  simp only [encode_generator, Desc.generatorResidue, rawGeneratorResidue]
  fun_prop

/-- Encoded multiplication modulo `p` is computable in polynomial time. -/
public theorem computableInPolyTime_add :
    ComputableInPolyTime add (encPair encDesc (encPair encBits encBits)) encBits := by
  change ComputableInPolyTime (fun p ↦ add p) _ _
  have := computableInPolyTime_val
  simpa only [add, Desc.modulus, rawModulus, encNat_apply, Function.comp_def] using
    (ComputableInPolyTime.binary_mod' (input := encPair encDesc (encPair encBits encBits))
      (left := fun p ↦ ofBits p.2.1 * ofBits p.2.2) (right := fun p ↦ p.1.1.1)
      (by fun_prop) (by fun_prop)).encoding_comp

/-- Encoded exponentiation modulo `p` is computable in polynomial time. -/
public theorem computableInPolyTime_smul :
    ComputableInPolyTime smul (encPair encDesc (encPair encNat encBits)) encBits := by
  have hval := computableInPolyTime_val
  have hpow : ComputableInPolyTime
      (fun input : Desc × ℕ × List Bool ↦ ofBits input.2.2 ^ input.2.1 % input.1.1.1)
      (encPair encDesc (encPair encNat encBits)) encNat :=
    ComputableInPolyTime.binary_powMod (by fun_prop) (by fun_prop) (by fun_prop)
      fun input ↦ input.1.2.prime_modulus.pos
  unfold smul Desc.modulus rawModulus
  fun_prop

/-- Concrete non-vacuity witness for `SafePrimeGroup.Desc`: `(7, 3, 3)`. -/
public def desc7 : Desc :=
  ⟨(7, 3, 3), ⟨by decide, by decide, by decide, by decide, by decide,
    by dsimp only [rawModulus, rawGeneratorResidue]; exact safePrimeParams7.a_prim⟩⟩

end SafePrimeGroup

/-- Safe-prime multiplicative groups `(ZMod p)ˣ` (order `2q = p - 1`) with primitive-root
generators as a `Cslib.Crypto.CyclicGroupFamily`. -/
public abbrev safePrimeCyclicGroups : CyclicGroupFamily where
  Desc := SafePrimeGroup.Desc
  encDesc := SafePrimeGroup.encDesc
  order := SafePrimeGroup.Desc.order
  order_ne_zero d := Nat.mul_ne_zero two_ne_zero d.2.prime_q.ne_zero
  Carrier := SafePrimeGroup.Carrier
  addCommGroup := fun _ ↦ inferInstance
  module := SafePrimeGroup.zmodModule
  generator := SafePrimeGroup.generator
  card_carrier := SafePrimeGroup.card_carrier
  smul_generator_injective := SafePrimeGroup.smul_generator_injective
  encode := SafePrimeGroup.encode
  encode_injective := SafePrimeGroup.encode_injective
  add := SafePrimeGroup.add
  add_encode := SafePrimeGroup.add_encode
  smul := SafePrimeGroup.smul
  smul_encode := SafePrimeGroup.smul_encode
  computableInPolyTime_order := SafePrimeGroup.computableInPolyTime_order
  computableInPolyTime_generator := SafePrimeGroup.computableInPolyTime_generator
  computableInPolyTime_add := SafePrimeGroup.computableInPolyTime_add
  computableInPolyTime_smul := SafePrimeGroup.computableInPolyTime_smul

/-- Local `Module (ZMod d.order)` instance on `SafePrimeGroup.Carrier d`. -/
local instance instSafePrimeZModModule (d : SafePrimeGroup.Desc) :
    Module (ZMod d.order) (SafePrimeGroup.Carrier d) :=
  SafePrimeGroup.zmodModule d

/-! ### Literal Definition 7 setup (uniform primitive root `b`) and word-level hash -/

/-- The subset of exponents `β : ZMod (2 * q)` for which `a ^ β` is a primitive root of
`(ZMod p)ˣ` (equivalently `Nat.Coprime β.val (2 * q)`). -/
public abbrev PrimitiveRootExponents (d : SafePrimeGroup.Desc) : Type :=
  { β : ZMod d.order // IsPrimitiveRoot ((SafePrimeGroup.generatorUnit d) ^ β.val) d.order }

private noncomputable instance instFintypePrimitiveRootExponents (d : SafePrimeGroup.Desc) :
    Fintype (PrimitiveRootExponents d) := by
  classical
  have : NeZero d.order := ⟨Nat.mul_ne_zero two_ne_zero d.2.prime_q.ne_zero⟩
  unfold PrimitiveRootExponents
  infer_instance

private instance instNonemptyPrimitiveRootExponents (d : SafePrimeGroup.Desc) :
    Nonempty (PrimitiveRootExponents d) := by
  have : NeZero d.order := ⟨Nat.mul_ne_zero two_ne_zero d.2.prime_q.ne_zero⟩
  have h1lt : 1 < d.order := by
    have := d.2.prime_q.two_le
    dsimp only [SafePrimeGroup.Desc.order, SafePrimeGroup.Desc.orderQ,
      SafePrimeGroup.rawOrderQ] at this ⊢
    omega
  refine ⟨⟨1, ?_⟩⟩
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h1lt, pow_one]
  exact SafePrimeGroup.generatorUnit_prim d

/-- At least `1 / 3` of all elements of `ZMod (2 * q)` give primitive roots of `(ZMod p)ˣ`, for
every prime `q` (`q = 2` gives `2 / 4 = 1 / 2`, and odd primes `q ≥ 3` give
`(q - 1) / (2q) ≥ 1 / 3`). -/
private theorem order_le_three_mul_card_primitiveRootExponents (d : SafePrimeGroup.Desc) :
    d.order ≤ 3 * Fintype.card (PrimitiveRootExponents d) := by
  have : NeZero d.order := ⟨Nat.mul_ne_zero two_ne_zero d.2.prime_q.ne_zero⟩
  have hiff (β : ZMod d.order) :
      IsPrimitiveRoot ((SafePrimeGroup.generatorUnit d) ^ β.val) d.order ↔
        Nat.Coprime β.val d.order :=
    (SafePrimeGroup.generatorUnit_prim d).pow_iff_coprime (Nat.pos_of_ne_zero (NeZero.ne _)) β.val
  have hcard : Fintype.card (PrimitiveRootExponents d) = d.order.totient := by
    classical
    have h1 : Fintype.card (PrimitiveRootExponents d) =
        Fintype.card { β : ZMod d.order // Nat.Coprime β.val d.order } :=
      Fintype.card_congr (Equiv.subtypeEquivRight hiff)
    have h2 : Fintype.card { β : ZMod d.order // Nat.Coprime β.val d.order } =
        Fintype.card (ZMod d.order)ˣ := by
      refine Fintype.card_congr ?_
      refine
        { toFun := fun ⟨β, hβ⟩ ↦ ZMod.unitOfCoprime β.val hβ
          invFun := fun u ↦ ⟨(u : ZMod d.order), ZMod.val_coe_unit_coprime u⟩
          left_inv := fun ⟨β, hβ⟩ ↦ Subtype.ext (by simp [ZMod.coe_unitOfCoprime])
          right_inv := fun u ↦ Units.ext (by simp [ZMod.coe_unitOfCoprime]) }
    rw [h1, h2, ZMod.card_units_eq_totient]
  rw [hcard]
  have hqp : d.orderQ.Prime := d.2.prime_q
  change 2 * d.orderQ ≤ 3 * (2 * d.orderQ).totient
  rcases eq_or_lt_of_le hqp.two_le with hq2 | hq3
  · rw [← hq2]
    decide
  · have hcop : Nat.Coprime 2 d.orderQ :=
      (Nat.Prime.coprime_iff_not_dvd hqp).mpr (by
        intro hdvd
        have hle := Nat.le_of_dvd (by decide) hdvd
        omega) |>.symm
    rw [Nat.totient_mul hcop, Nat.totient_two, one_mul, Nat.totient_prime hqp]
    omega

/-- Setup distribution matching literal Definition 7 (`main.tex:195-197`): draw safe-prime
parameters `d ← setup n` and a uniform primitive root `b` of `(ZMod d.modulus)ˣ`, returning
`(d, encode d b)`. -/
public noncomputable def safePrimePrimitiveHashSetup
    (setup : ℕ → PMF SafePrimeGroup.Desc) (n : ℕ) :
    PMF (SafePrimeGroup.Desc × List Bool) := do
  let d ← setup n
  let β ← PMF.uniformOfFintype (PrimitiveRootExponents d)
  return (d, safePrimeCyclicGroups.encode d (β.1 • safePrimeCyclicGroups.generator d))

/-- Encode a `k`-party input `(x, y) ∈ (Fin k → ZMod q)²` as `2 * k` fixed-width chunks of width
`(encNat d.orderQ).length`. -/
public def encodeSafePrimeMultiInput (k : ℕ) (d : SafePrimeGroup.Desc)
    (x y : Fin k → ZMod d.orderQ) : List Bool :=
  let w := (encNat d.orderQ).length
  encodeScalarVec w (fun i ↦ (x i).val) ++ encodeScalarVec w (fun i ↦ (y i).val)

private theorem bits_length_val_le_q (d : SafePrimeGroup.Desc) (x : ZMod d.orderQ) :
    have : NeZero d.orderQ := ⟨d.2.prime_q.ne_zero⟩
    x.val.bits.length ≤ (encNat d.orderQ).length := by
  have : NeZero d.orderQ := ⟨d.2.prime_q.ne_zero⟩
  simp only [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le_size (le_of_lt x.val_lt)

/-- Word-level literal Definition 7 `k`-party hash (`main.tex:227`):
splits `word` into `2 * k` chunks of width `(encNat d.orderQ).length`, computes the integer sums
`X = ∑ xᵢ` and `Y = ∑ yᵢ`, and evaluates `a ^ X * b ^ Y mod p`. -/
public def encodedSafePrimeMultiHash (k : ℕ)
    (pk : SafePrimeGroup.Desc × List Bool) (word : List Bool) : List Bool :=
  let w := (encNat pk.1.orderQ).length
  safePrimeCyclicGroups.add
    (pk.1,
      safePrimeCyclicGroups.smul (pk.1, sumChunks word w 0 k,
        safePrimeCyclicGroups.encode pk.1 (safePrimeCyclicGroups.generator pk.1)),
      safePrimeCyclicGroups.smul (pk.1, sumChunks word w k k, pk.2))

/-- Validity predicate for `encodedSafePrimeMultiHash`: word length equals
`2 * k * (encNat d.orderQ).length`. -/
public def validSafePrimeMultiInput (k : ℕ) (_n : ℕ)
    (pk : SafePrimeGroup.Desc × List Bool) (word : List Bool) : Bool :=
  word.length == 2 * k * (encNat pk.1.orderQ).length

/-- Uniform input distribution on `(Fin k → ZMod q)²` encoded via `encodeSafePrimeMultiInput`. -/
public noncomputable def sampleSafePrimeMultiInput (k : ℕ) (_n : ℕ)
    (pk : SafePrimeGroup.Desc × List Bool) : PMF (List Bool) :=
  have : NeZero pk.1.orderQ := ⟨pk.1.2.prime_q.ne_zero⟩
  (PMF.uniformOfFintype ((Fin k → ZMod pk.1.orderQ) × (Fin k → ZMod pk.1.orderQ))).map
    fun p ↦ encodeSafePrimeMultiInput k pk.1 p.1 p.2

private theorem sumChunks_left_encodeSafePrimeMultiInput (k : ℕ) (d : SafePrimeGroup.Desc)
    (x y : Fin k → ZMod d.orderQ) :
    sumChunks (encodeSafePrimeMultiInput k d x y) (encNat d.orderQ).length 0 k =
      ∑ i : Fin k, (x i).val :=
  sumChunks_encodeScalarVec_append_left
    (fun i ↦ bits_length_val_le_q d (x i)) (fun i ↦ bits_length_val_le_q d (y i))

private theorem sumChunks_right_encodeSafePrimeMultiInput (k : ℕ) (d : SafePrimeGroup.Desc)
    (x y : Fin k → ZMod d.orderQ) :
    sumChunks (encodeSafePrimeMultiInput k d x y) (encNat d.orderQ).length k k =
      ∑ i : Fin k, (y i).val :=
  sumChunks_encodeScalarVec_append_right
    (fun i ↦ bits_length_val_le_q d (x i)) (fun i ↦ bits_length_val_le_q d (y i))

/-- On an encoded `(x, y)` under `b = β • g`, `encodedSafePrimeMultiHash` computes the exact
literal CvHP product `a ^ (∑ (x i).val) * b ^ (∑ (y i).val)` in `(ZMod p)ˣ`. -/
public theorem encodedSafePrimeMultiHash_encode (k : ℕ) (d : SafePrimeGroup.Desc)
    (b : SafePrimeGroup.Carrier d) (x y : Fin k → ZMod d.orderQ) :
    encodedSafePrimeMultiHash k (d, safePrimeCyclicGroups.encode d b)
      (encodeSafePrimeMultiInput k d x y) =
      safePrimeCyclicGroups.encode d
        (((∑ i : Fin k, (x i).val : ℕ) : ZMod d.order) • safePrimeCyclicGroups.generator d +
          ((∑ i : Fin k, (y i).val : ℕ) : ZMod d.order) • b) := by
  simp only [encodedSafePrimeMultiHash, sumChunks_left_encodeSafePrimeMultiInput,
    sumChunks_right_encodeSafePrimeMultiInput, SafePrimeGroup.smul_encode,
    SafePrimeGroup.add_encode]

private theorem computableInPolyTime_orderQWidth :
    ComputableInPolyTime (fun d : SafePrimeGroup.Desc ↦ (encNat d.orderQ).length)
      safePrimeCyclicGroups.encDesc encUnary :=
  ComputableInPolyTime.length_bits.comp SafePrimeGroup.computableInPolyTime_orderQ.encoding_comp

/-- `encodedSafePrimeMultiHash k` is computable in deterministic polynomial time. -/
public theorem computableInPolyTime_encodedSafePrimeMultiHash (k : ℕ) :
    ComputableInPolyTime
      (fun p : (SafePrimeGroup.Desc × List Bool) × List Bool ↦
        encodedSafePrimeMultiHash k p.1 p.2)
      (encPair (encPair safePrimeCyclicGroups.encDesc encBits) encBits) encBits := by
  let E := encPair (encPair safePrimeCyclicGroups.encDesc encBits) encBits
  have hp := ComputableInPolyTime.id' (encIn := E)
  have hd := hp.fst'.fst'
  have hb := hp.fst'.snd'
  have hword := hp.snd'
  have hw := computableInPolyTime_orderQWidth.comp hd
  have hsx := computableInPolyTime_sumChunks hword hw 0 k
  have hsy := computableInPolyTime_sumChunks hword hw k k
  have hgen := safePrimeCyclicGroups.computableInPolyTime_generator.comp hd
  have hsmul1 := safePrimeCyclicGroups.computableInPolyTime_smul.comp
    (hd.prod (hsx.prod hgen))
  have hsmul2 := safePrimeCyclicGroups.computableInPolyTime_smul.comp
    (hd.prod (hsy.prod hb))
  exact safePrimeCyclicGroups.computableInPolyTime_add.comp (hd.prod (hsmul1.prod hsmul2))

/-! ### PPT sampler of `m` modular draws mod `q`, extractor, and Theorem 1 -/

/-- Sample `m` independent natural numbers modulo `q` via `ProbComp.sampleModNat (n + |q|) q` and
return their sum (as a natural number) and the sum modulo `q`. -/
private noncomputable def sampleSumModQ (n : ℕ) (d : SafePrimeGroup.Desc) : ℕ → ProbComp ℕ
  | 0 => pure 0
  | m + 1 => do
      let acc ← sampleSumModQ n d m
      let x ← ProbComp.sampleModNat (n + (encNat d.orderQ).length) d.orderQ
      return acc + x

private theorem isPPTOn_sampleSumModQ {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → SafePrimeGroup.Desc}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn safePrimeCyclicGroups.encDesc) (m : ℕ) :
    IsPPTOn encIn encNat (fun a ↦ sampleSumModQ (n a) (d a) m) := by
  induction m with
  | zero =>
      exact (ComputableInPolyTime.const 0).isPPTOn
  | succ m' ih =>
      unfold sampleSumModQ
      let E1 := encPair encIn encNat
      have hp1 := ComputableInPolyTime.id' (encIn := E1)
      have hwidth : ComputableInPolyTime
          (fun p : γ × ℕ ↦ n p.1 + (encNat (d p.1).orderQ).length) E1 encUnary :=
        ComputableInPolyTime.unary_add' (hn.comp hp1.fst')
          (computableInPolyTime_orderQWidth.comp (hd.comp hp1.fst'))
      have hmod : ComputableInPolyTime (fun p : γ × ℕ ↦ (d p.1).orderQ) E1 encNat :=
        SafePrimeGroup.computableInPolyTime_orderQ.comp (hd.comp hp1.fst')
      have hx : IsPPTOn E1 encNat
          (fun p : γ × ℕ ↦ ProbComp.sampleModNat (n p.1 + (encNat (d p.1).orderQ).length)
            (d p.1).orderQ) :=
        isPPTOn_sampleModNat hwidth hmod
      let E2 := encPair E1 encNat
      have hp2 := ComputableInPolyTime.id' (encIn := E2)
      have hadd : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ ↦ p.1.2 + p.2) E2 encNat :=
        ComputableInPolyTime.binary_add' hp2.fst'.snd' hp2.snd'
      exact ih.bind_with (hx.bind_with hadd.isPPTOn)

/-- Replacing `sampleSumModQ n d m` by the sum of `m` exact uniform draws on `ZMod d.orderQ`
(read as canonical naturals `x.val`) changes any Boolean game by at most `m / 2 ^ n`. -/
private theorem advantage_bind_sampleSumModQ_le (n : ℕ) (d : SafePrimeGroup.Desc) (m : ℕ)
    (K : ℕ → Game) :
    have : NeZero d.orderQ := ⟨d.2.prime_q.ne_zero⟩
    Game.advantage
      ((ProbComp.eval (sampleSumModQ n d m)).bind K)
      ((PMF.uniformOfFintype (Fin m → ZMod d.orderQ)).bind fun v ↦
        K (∑ i : Fin m, (v i).val)) ≤
      (m : ℝ≥0) / 2 ^ n := by
  have : NeZero d.orderQ := ⟨d.2.prime_q.ne_zero⟩
  induction m generalizing K with
  | zero =>
      simp only [sampleSumModQ, ProbComp.eval_pure, PMF.pure_bind, Finset.univ_eq_empty,
        Finset.sum_empty, PMF.bind_const, Game.advantage_self, Nat.cast_zero, zero_div, le_refl]
  | succ m' ih =>
      have hone (acc : ℕ) :
          Game.advantage
            ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat d.orderQ).length) d.orderQ)).bind
              fun x ↦ K (acc + x))
            ((PMF.uniformOfFintype (ZMod d.orderQ)).bind fun x ↦ K (acc + x.val)) ≤
            (1 : ℝ≥0) / 2 ^ n := by
        have hclose := closeTo_uniform_sampleModNat (n + (encNat d.orderQ).length) d.orderQ
        have hqlt : (d.orderQ : ℝ≥0∞) ≤ 2 ^ (encNat d.orderQ).length := by
          have hlt : d.orderQ < 2 ^ d.orderQ.size := Nat.lt_size_self d.orderQ
          simp only [encNat_apply, Nat.size_eq_bits_len]
          exact_mod_cast le_of_lt hlt
        have hbound : (d.orderQ : ℝ≥0∞) / 2 ^ (n + (encNat d.orderQ).length) ≤
            ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
          rw [pow_add, ENNReal.div_eq_inv_mul,
            ENNReal.mul_inv (Or.inl (pow_ne_zero _ two_ne_zero))
              (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))]
          have h1 : ((2 : ℝ≥0∞) ^ (encNat d.orderQ).length)⁻¹ * (d.orderQ : ℝ≥0∞) ≤ 1 := by
            rw [← ENNReal.div_eq_inv_mul]
            exact ENNReal.div_le_of_le_mul (by simpa using hqlt)
          calc
            ((2 : ℝ≥0∞) ^ n)⁻¹ * ((2 : ℝ≥0∞) ^ (encNat d.orderQ).length)⁻¹ * d.orderQ
                = ((2 : ℝ≥0∞) ^ n)⁻¹ * (((2 : ℝ≥0∞) ^ (encNat d.orderQ).length)⁻¹ * d.orderQ) := by
              ring
            _ ≤ ((2 : ℝ≥0∞) ^ n)⁻¹ * 1 := by gcongr
            _ = ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
              simp [one_div, ENNReal.coe_inv (pow_ne_zero n two_ne_zero)]
        have hclose' : CloseTo (PMF.uniformOfFintype (ZMod d.orderQ))
            ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat d.orderQ).length) d.orderQ)).map
              (Nat.cast : ℕ → ZMod d.orderQ))
            (1 / 2 ^ n : ℝ≥0) := hclose.mono hbound
        have hadv := Game.advantage_bind_le_of_closeTo hclose'.symm
          (fun x : ZMod d.orderQ ↦ K (acc + x.val))
        have heq_bind :
            (((ProbComp.eval (ProbComp.sampleModNat (n + (encNat d.orderQ).length) d.orderQ)).map
              (Nat.cast : ℕ → ZMod d.orderQ)).bind fun x ↦ K (acc + x.val)) =
            (ProbComp.eval (ProbComp.sampleModNat (n + (encNat d.orderQ).length) d.orderQ)).bind
              fun x ↦ K (acc + x) := by
          rw [PMF.bind_map]
          refine PMF.bind_congr_on_support _ _ _ fun x hx ↦ ?_
          have hlt := ProbComp.lt_of_mem_support_sampleModNat d.2.prime_q.pos hx
          simp [ZMod.val_natCast_of_lt hlt]
        simpa only [heq_bind] using hadv
      -- Split `Fin (m' + 1) → ZMod q` into `(Fin m' → ZMod q) × ZMod q`.
      have hsplit :
          ((PMF.uniformOfFintype (Fin (m' + 1) → ZMod d.orderQ)).bind fun v ↦
            K (∑ i : Fin (m' + 1), (v i).val)) =
          (PMF.uniformOfFintype (Fin m' → ZMod d.orderQ)).bind fun v ↦
            (PMF.uniformOfFintype (ZMod d.orderQ)).bind fun x ↦
              K ((∑ i : Fin m', (v i).val) + x.val) := by
        have hstep :
            ((PMF.uniformOfFintype ((Fin m' → ZMod d.orderQ) × ZMod d.orderQ)).bind fun p ↦
              K ((∑ i : Fin m', (p.1 i).val) + p.2.val)) =
            (PMF.uniformOfFintype (Fin m' → ZMod d.orderQ)).bind fun v ↦
              (PMF.uniformOfFintype (ZMod d.orderQ)).bind fun x ↦
                K ((∑ i : Fin m', (v i).val) + x.val) := by
          rw [← PMF.uniformOfFintype_prod, PMF.bind_bind]
          simp only [PMF.bind_map]
          rfl
        rw [← hstep]
        let e : ((Fin m' → ZMod d.orderQ) × ZMod d.orderQ) ≃
            (Fin (m' + 1) → ZMod d.orderQ) :=
          { toFun := fun p ↦ Fin.snoc p.1 p.2
            invFun := fun v ↦ (Fin.init v, v (Fin.last m'))
            left_inv := fun ⟨v, x⟩ ↦ Prod.ext
              (funext fun i ↦ by simp [Fin.init, Fin.snoc_castSucc])
              (by simp [Fin.snoc_last])
            right_inv := fun v ↦ Fin.snoc_init_self v }
        refine (PMF.uniformOfFintype_bind_bijective e.bijective fun p ↦ ?_).symm
        congr 1
        rw [Fin.sum_univ_castSucc]
        simp [e, Fin.snoc_castSucc, Fin.snoc_last]
      have hstep_lhs :
          ((ProbComp.eval (sampleSumModQ n d (m' + 1))).bind K) =
          (ProbComp.eval (sampleSumModQ n d m')).bind fun acc ↦
            (ProbComp.eval (ProbComp.sampleModNat (n + (encNat d.orderQ).length) d.orderQ)).bind
              fun x ↦ K (acc + x) := by
        simp only [sampleSumModQ, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
          PMF.pure_bind]
      dsimp only
      rw [hstep_lhs, hsplit]
      refine (Game.advantage_triangle _
        ((ProbComp.eval (sampleSumModQ n d m')).bind fun acc ↦
          (PMF.uniformOfFintype (ZMod d.orderQ)).bind fun x ↦ K (acc + x.val)) _).trans ?_
      have h1 := Game.advantage_bind_le_nnreal (ProbComp.eval (sampleSumModQ n d m')) _ _ hone
      have h2 := ih (fun acc ↦ (PMF.uniformOfFintype (ZMod d.orderQ)).bind fun x ↦ K (acc + x.val))
      calc
        _ ≤ (1 : ℝ≥0) / 2 ^ n + (m' : ℝ≥0) / 2 ^ n := add_le_add h1 h2
        _ = ((m' + 1 : ℕ) : ℝ≥0) / 2 ^ n := by
          rw [← add_div, Nat.cast_add, Nat.cast_one, add_comm]

/-- **PPT reduction from a literal Definition 7 `k`-party CvHP inverter to `CyclicDiscreteLog` on
`safePrimeCyclicGroups`**: sample `k` values for `x` and `k` values for `y` mod `q`, form
`target = a ^ X * b ^ Y mod p`, call `adversary`, compute `u = extractNat q Y* X Y X*`, and
output `u` if `a ^ u ≡ b (mod p)` else `u + q`. -/
public noncomputable def safePrimeInverterToDL (k : ℕ)
    (adversary : InverterFor (SafePrimeGroup.Desc × List Bool))
    (n : ℕ) (pk : SafePrimeGroup.Desc × List Bool) : ProbComp (List Bool) := do
  let sumX ← sampleSumModQ n pk.1 k
  let sumY ← sampleSumModQ n pk.1 k
  let target :=
    safePrimeCyclicGroups.add
      (pk.1,
        safePrimeCyclicGroups.smul (pk.1, sumX,
          safePrimeCyclicGroups.encode pk.1 (safePrimeCyclicGroups.generator pk.1)),
        safePrimeCyclicGroups.smul (pk.1, sumY, pk.2))
  let preimage ← adversary n pk target
  let w := (encNat pk.1.orderQ).length
  let sumX' := sumChunks preimage w 0 k
  let sumY' := sumChunks preimage w k k
  let u := PrimeOrderGroupFamily.extractNat pk.1.orderQ sumY' sumX sumY sumX'
  let check :=
    decide (safePrimeCyclicGroups.smul (pk.1, u,
      safePrimeCyclicGroups.encode pk.1 (safePrimeCyclicGroups.generator pk.1)) = pk.2)
  return (if check then u else u + pk.1.orderQ).bits

/-- `safePrimeInverterToDL` is uniformly strict PPT whenever `adversary` is uniformly strict PPT. -/
public theorem isPPTOn_safePrimeInverterToDL (k : ℕ)
    {adversary : InverterFor (SafePrimeGroup.Desc × List Bool)}
    (hA : IsPPTOn
      (encPair encUnary (encPair (encPair safePrimeCyclicGroups.encDesc encBits) encBits))
      encBits (fun p ↦ adversary p.1 p.2.1 p.2.2)) :
    IsPPTOn (encPair encUnary (encPair safePrimeCyclicGroups.encDesc encBits)) encBits
      (fun p ↦ safePrimeInverterToDL k adversary p.1 p.2) := by
  let E0 := encPair encUnary (encPair safePrimeCyclicGroups.encDesc encBits)
  let E1 := encPair E0 encNat
  let E2 := encPair E1 encNat
  let E3 := encPair E2 encBits
  have hp0 := ComputableInPolyTime.id' (encIn := E0)
  have hX : IsPPTOn E0 encNat
      (fun p : ℕ × SafePrimeGroup.Desc × List Bool ↦ sampleSumModQ p.1 p.2.1 k) :=
    isPPTOn_sampleSumModQ hp0.fst' hp0.snd'.fst' k
  have hp1 := ComputableInPolyTime.id' (encIn := E1)
  have hY : IsPPTOn E1 encNat
      (fun p : (ℕ × SafePrimeGroup.Desc × List Bool) × ℕ ↦ sampleSumModQ p.1.1 p.1.2.1 k) :=
    isPPTOn_sampleSumModQ hp1.fst'.fst' hp1.fst'.snd'.fst' k
  have hp2 := ComputableInPolyTime.id' (encIn := E2)
  have hd2 := hp2.fst'.fst'.snd'.fst'
  have hb2 := hp2.fst'.fst'.snd'.snd'
  have hX2 := hp2.fst'.snd'
  have hY2 := hp2.snd'
  have hgen2 := safePrimeCyclicGroups.computableInPolyTime_generator.comp hd2
  have hsm1 := safePrimeCyclicGroups.computableInPolyTime_smul.comp (hd2.prod (hX2.prod hgen2))
  have hsm2 := safePrimeCyclicGroups.computableInPolyTime_smul.comp (hd2.prod (hY2.prod hb2))
  have ht2 := safePrimeCyclicGroups.computableInPolyTime_add.comp (hd2.prod (hsm1.prod hsm2))
  have hinv : IsPPTOn E2 encBits
      (fun p : ((ℕ × SafePrimeGroup.Desc × List Bool) × ℕ) × ℕ ↦
        adversary p.1.1.1 p.1.1.2
          (safePrimeCyclicGroups.add
            (p.1.1.2.1,
              safePrimeCyclicGroups.smul (p.1.1.2.1, p.1.2,
                safePrimeCyclicGroups.encode p.1.1.2.1 (safePrimeCyclicGroups.generator p.1.1.2.1)),
              safePrimeCyclicGroups.smul (p.1.1.2.1, p.2, p.1.1.2.2)))) :=
    hA.preprocess (hp2.fst'.fst'.fst'.prod (hp2.fst'.fst'.snd'.prod ht2))
  have hp3 := ComputableInPolyTime.id' (encIn := E3)
  have hd3 := hp3.fst'.fst'.fst'.snd'.fst'
  have hb3 := hp3.fst'.fst'.fst'.snd'.snd'
  have hX3 := hp3.fst'.fst'.snd'
  have hY3 := hp3.fst'.snd'
  have hpre3 := hp3.snd'
  have hq3 := SafePrimeGroup.computableInPolyTime_orderQ.comp hd3
  have hw3 := computableInPolyTime_orderQWidth.comp hd3
  have hsumX' := computableInPolyTime_sumChunks hpre3 hw3 0 k
  have hsumY' := computableInPolyTime_sumChunks hpre3 hw3 k k
  have hdiff {x y : (((ℕ × SafePrimeGroup.Desc × List Bool) × ℕ) × ℕ) × List Bool → ℕ}
      (hx : ComputableInPolyTime x E3 encNat) (hy : ComputableInPolyTime y E3 encNat) :
      ComputableInPolyTime
        (fun a ↦ (x a % (a.1.1.1.2.1).orderQ + (a.1.1.1.2.1).orderQ -
          y a % (a.1.1.1.2.1).orderQ) % (a.1.1.1.2.1).orderQ) E3 encNat :=
    .binary_mod' (.binary_sub' (.binary_add' (.binary_mod' hx hq3) hq3) (.binary_mod' hy hq3)) hq3
  have hu : ComputableInPolyTime
      (fun a : (((ℕ × SafePrimeGroup.Desc × List Bool) × ℕ) × ℕ) × List Bool ↦
        PrimeOrderGroupFamily.extractNat a.1.1.1.2.1.orderQ
          (sumChunks a.2 (encNat a.1.1.1.2.1.orderQ).length k k)
          a.1.1.2 a.1.2
          (sumChunks a.2 (encNat a.1.1.1.2.1.orderQ).length 0 k)) E3 encNat := by
    unfold PrimeOrderGroupFamily.extractNat
    exact .binary_mod' (.binary_mul'
      (.binary_powMod (hdiff hsumY' hY3) (.binary_sub' hq3 (.const 2)) hq3
        fun a ↦ a.1.1.1.2.1.2.prime_q.pos)
      (hdiff hX3 hsumX')) hq3
  have hgen3 := safePrimeCyclicGroups.computableInPolyTime_generator.comp hd3
  have hpowu := safePrimeCyclicGroups.computableInPolyTime_smul.comp (hd3.prod (hu.prod hgen3))
  have hchk : ComputableInPolyTime
      (fun a : (((ℕ × SafePrimeGroup.Desc × List Bool) × ℕ) × ℕ) × List Bool ↦
        decide (safePrimeCyclicGroups.smul (a.1.1.1.2.1,
          PrimeOrderGroupFamily.extractNat a.1.1.1.2.1.orderQ
            (sumChunks a.2 (encNat a.1.1.1.2.1.orderQ).length k k)
            a.1.1.2 a.1.2
            (sumChunks a.2 (encNat a.1.1.1.2.1.orderQ).length 0 k),
          safePrimeCyclicGroups.encode a.1.1.1.2.1 (safePrimeCyclicGroups.generator a.1.1.1.2.1)) =
          a.1.1.1.2.2)) E3 encBool :=
    ComputableInPolyTime.decide_eq' hpowu hb3
  have huq := ComputableInPolyTime.binary_add' hu hq3
  have hout : ComputableInPolyTime
      (fun a : (((ℕ × SafePrimeGroup.Desc × List Bool) × ℕ) × ℕ) × List Bool ↦
        (if decide (safePrimeCyclicGroups.smul (a.1.1.1.2.1,
            PrimeOrderGroupFamily.extractNat a.1.1.1.2.1.orderQ
              (sumChunks a.2 (encNat a.1.1.1.2.1.orderQ).length k k)
              a.1.1.2 a.1.2
              (sumChunks a.2 (encNat a.1.1.1.2.1.orderQ).length 0 k),
            safePrimeCyclicGroups.encode a.1.1.1.2.1
              (safePrimeCyclicGroups.generator a.1.1.1.2.1)) =
            a.1.1.1.2.2)
          then PrimeOrderGroupFamily.extractNat a.1.1.1.2.1.orderQ
              (sumChunks a.2 (encNat a.1.1.1.2.1.orderQ).length k k)
              a.1.1.2 a.1.2
              (sumChunks a.2 (encNat a.1.1.1.2.1.orderQ).length 0 k)
          else PrimeOrderGroupFamily.extractNat a.1.1.1.2.1.orderQ
              (sumChunks a.2 (encNat a.1.1.1.2.1.orderQ).length k k)
              a.1.1.2 a.1.2
              (sumChunks a.2 (encNat a.1.1.1.2.1.orderQ).length 0 k) + a.1.1.1.2.1.orderQ).bits)
      E3 encBits :=
    (hchk.ite' hu huq).encoding_comp
  unfold safePrimeInverterToDL
  exact hX.bind_with (hY.bind_with (hinv.bind_with hout.isPPTOn))

/-- Deterministic extraction lemma modulo `2 * q`: if `X + Y * β = X' + Y' * β` in `ZMod (2 * q)`
and `(Y' : ZMod q) ≠ (Y : ZMod q)`, then letting `u = extractNat q Y' X Y X'`, checking
`u • g = β • g` selects the exact discrete logarithm `β` in `ZMod (2 * q)`. -/
private theorem safePrime_extract_eq_beta (d : SafePrimeGroup.Desc) (β : ZMod d.order)
    {X Y X' Y' : ℕ}
    (hlin : ((X : ℕ) : ZMod d.order) + ((Y : ℕ) : ZMod d.order) * β =
      ((X' : ℕ) : ZMod d.order) + ((Y' : ℕ) : ZMod d.order) * β)
    (hne : (Y' : ZMod d.orderQ) ≠ (Y : ZMod d.orderQ)) :
    let u := PrimeOrderGroupFamily.extractNat d.orderQ Y' X Y X'
    (((if decide (safePrimeCyclicGroups.smul (d, u,
        safePrimeCyclicGroups.encode d (safePrimeCyclicGroups.generator d)) =
        safePrimeCyclicGroups.encode d (β • safePrimeCyclicGroups.generator d))
      then u else u + d.orderQ : ℕ) : ZMod d.order)) = β := by
  have : Fact d.orderQ.Prime := ⟨d.2.prime_q⟩
  have : NeZero d.order := ⟨Nat.mul_ne_zero two_ne_zero d.2.prime_q.ne_zero⟩
  intro u
  -- Project `hlin` from `ZMod (2 * q)` to `ZMod q`.
  have hlin_q : (X : ZMod d.orderQ) + (Y : ZMod d.orderQ) * (β.val : ZMod d.orderQ) =
      (X' : ZMod d.orderQ) + (Y' : ZMod d.orderQ) * (β.val : ZMod d.orderQ) := by
    have hdvd : d.orderQ ∣ d.order := ⟨2, by dsimp [SafePrimeGroup.Desc.order]; ring⟩
    have hcast := congrArg (ZMod.castHom hdvd (ZMod d.orderQ)) hlin
    have hβc : ZMod.castHom hdvd (ZMod d.orderQ) β = (β.val : ZMod d.orderQ) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val β]
      simp
    simpa only [map_add, map_mul, map_natCast, hβc] using hcast
  have hu_q : (u : ZMod d.orderQ) = (β.val : ZMod d.orderQ) := by
    rw [PrimeOrderGroupFamily.extractNat_cast (q := d.orderQ) hne]
    have hsub : ((X : ZMod d.orderQ) - (X' : ZMod d.orderQ)) =
        ((Y' : ZMod d.orderQ) - (Y : ZMod d.orderQ)) * (β.val : ZMod d.orderQ) := by
      linear_combination hlin_q
    rw [hsub, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_mul]
  have hu_lt : u < d.orderQ := Nat.mod_lt _ d.2.prime_q.pos
  have hmod : β.val % d.orderQ = u := by
    have hval := congrArg ZMod.val hu_q
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hu_lt] at hval
    exact hval.symm
  have hβ_lt : β.val < 2 * d.orderQ := β.val_lt
  have hdiv : β.val / d.orderQ = 0 ∨ β.val / d.orderQ = 1 := by
    have hlt : β.val / d.orderQ < 2 :=
      Nat.div_lt_of_lt_mul (by omega : β.val < d.orderQ * 2)
    cases hq : β.val / d.orderQ with
    | zero => left; rfl
    | succ m =>
        right
        have : m = 0 := by omega
        subst this
        rfl
  have hdecomp : β.val = d.orderQ * (β.val / d.orderQ) + u := by
    rw [← hmod]
    exact (Nat.div_add_mod β.val d.orderQ).symm
  have hcases : (u : ZMod d.order) = β ∨ ((u + d.orderQ : ℕ) : ZMod d.order) = β := by
    rcases hdiv with h0 | h1
    · left
      rw [h0, mul_zero, zero_add] at hdecomp
      rw [← hdecomp, ZMod.natCast_zmod_val]
    · right
      rw [h1, mul_one, add_comm] at hdecomp
      rw [← hdecomp, ZMod.natCast_zmod_val]
  by_cases hchk : SafePrimeGroup.smul (d, u,
      SafePrimeGroup.encode d (SafePrimeGroup.generator d)) =
      SafePrimeGroup.encode d (β • SafePrimeGroup.generator d)
  · simp only [hchk, decide_true, ↓reduceIte]
    rw [SafePrimeGroup.smul_encode] at hchk
    exact SafePrimeGroup.smul_generator_injective d
      (SafePrimeGroup.encode_injective d hchk)
  · simp only [hchk, decide_false, Bool.false_eq_true, ↓reduceIte]
    rcases hcases with hu_eq | huq_eq
    · exfalso
      apply hchk
      rw [SafePrimeGroup.smul_encode, hu_eq]
    · exact huq_eq

/-- For fixed `(d, β)` and `k ≥ 1`, the probability that `adversary` (given `H(x, y)`) outputs a
word whose `sumY'` agrees with `∑ yᵢ` modulo `q` is at most `2 / q = 4 / (2 * q)`. -/
private theorem safePrime_bad_event_le (k : ℕ) (hk : 1 ≤ k) (d : SafePrimeGroup.Desc)
    (β : ZMod d.order) (adversary : InverterFor (SafePrimeGroup.Desc × List Bool)) (n : ℕ) :
    have : NeZero d.orderQ := ⟨d.2.prime_q.ne_zero⟩
    let pk := (d, safePrimeCyclicGroups.encode d (β • safePrimeCyclicGroups.generator d))
    let w := (encNat d.orderQ).length
    ((PMF.uniformOfFintype ((Fin k → ZMod d.orderQ) × (Fin k → ZMod d.orderQ))).bind fun p ↦
      let target := encodedSafePrimeMultiHash k pk (encodeSafePrimeMultiInput k d p.1 p.2)
      (ProbComp.eval (adversary n pk target)).map fun pre ↦
        decide ((sumChunks pre w k k : ZMod d.orderQ) = ∑ i : Fin k, p.2 i)) true ≤
      4 * (d.order : ℝ≥0∞)⁻¹ := by
  have : NeZero d.order := ⟨Nat.mul_ne_zero two_ne_zero d.2.prime_q.ne_zero⟩
  intro hneQ pk w
  set g := SafePrimeGroup.generator d
  let Hval (p : (Fin k → ZMod d.orderQ) × (Fin k → ZMod d.orderQ)) : ZMod d.order :=
    ((∑ i : Fin k, (p.1 i).val : ℕ) : ZMod d.order) +
      ((∑ i : Fin k, (p.2 i).val : ℕ) : ZMod d.order) * β
  have htarget (p : (Fin k → ZMod d.orderQ) × (Fin k → ZMod d.orderQ)) :
      encodedSafePrimeMultiHash k pk (encodeSafePrimeMultiInput k d p.1 p.2) =
        SafePrimeGroup.encode d (Hval p • g) := by
    rw [encodedSafePrimeMultiHash_encode]
    congr 1
    simp only [Hval, g, smul_smul, ← add_smul]
  -- Bound the fiber probability `Pr[Hval p = z ∧ ∑ p.2 = y₀] ≤ (q ^ 2)⁻¹` for every `z, y₀`.
  have hfiber (z : ZMod d.order) (y₀ : ZMod d.orderQ) :
      ((PMF.uniformOfFintype ((Fin k → ZMod d.orderQ) × (Fin k → ZMod d.orderQ))).map
        fun p ↦ decide (Hval p = z ∧ ∑ i : Fin k, p.2 i = y₀)) true ≤
        ((d.orderQ : ℝ≥0∞) ^ 2)⁻¹ := by
    have hdvd : d.orderQ ∣ d.order := ⟨2, by dsimp [SafePrimeGroup.Desc.order]; ring⟩
    let zq : ZMod d.orderQ := ZMod.castHom hdvd (ZMod d.orderQ) z
    let βq : ZMod d.orderQ := ZMod.castHom hdvd (ZMod d.orderQ) β
    let x₀ : ZMod d.orderQ := zq - y₀ * βq
    have himp (p : (Fin k → ZMod d.orderQ) × (Fin k → ZMod d.orderQ)) :
        Hval p = z ∧ ∑ i : Fin k, p.2 i = y₀ →
        (∑ i : Fin k, p.1 i = x₀ ∧ ∑ i : Fin k, p.2 i = y₀) := by
      rintro ⟨hH, hy⟩
      refine ⟨?_, hy⟩
      have hproj := congrArg (ZMod.castHom hdvd (ZMod d.orderQ)) hH
      have hcast_sum (v : Fin k → ZMod d.orderQ) :
          ZMod.castHom hdvd (ZMod d.orderQ) ((∑ i : Fin k, (v i).val : ℕ) : ZMod d.order) =
            ∑ i : Fin k, v i := by
        simp [Nat.cast_sum]
      simp only [Hval, map_add, map_mul, hcast_sum, hy] at hproj
      change (∑ i, p.1 i) + y₀ * βq = zq at hproj
      linear_combination hproj
    have hle_sum :
        ((PMF.uniformOfFintype ((Fin k → ZMod d.orderQ) × (Fin k → ZMod d.orderQ))).map
          fun p ↦ decide (Hval p = z ∧ ∑ i : Fin k, p.2 i = y₀)) true ≤
        ((PMF.uniformOfFintype ((Fin k → ZMod d.orderQ) × (Fin k → ZMod d.orderQ))).map
          fun p ↦ decide (∑ i : Fin k, p.1 i = x₀ ∧ ∑ i : Fin k, p.2 i = y₀)) true := by
      simp only [PMF.map_apply]
      refine tsum_le_tsum fun p ↦ ?_
      by_cases h1 : Hval p = z ∧ ∑ i : Fin k, p.2 i = y₀
      · simp [h1, himp p h1]
      · simp [h1]
    refine hle_sum.trans_eq ?_
    have hprod :
        ((PMF.uniformOfFintype ((Fin k → ZMod d.orderQ) × (Fin k → ZMod d.orderQ))).map
          fun p ↦ (∑ i : Fin k, p.1 i, ∑ i : Fin k, p.2 i)) =
        PMF.uniformOfFintype (ZMod d.orderQ × ZMod d.orderQ) := by
      rw [← PMF.uniformOfFintype_prod, ← PMF.uniformOfFintype_prod, PMF.map_bind]
      have hsum1 := uniformOfFintype_map_sum_fin (q := d.orderQ) hk
      calc
        (PMF.uniformOfFintype (Fin k → ZMod d.orderQ)).bind (fun vx ↦
          ((PMF.uniformOfFintype (Fin k → ZMod d.orderQ)).map (Prod.mk vx)).map
            fun p ↦ (∑ i, p.1 i, ∑ i, p.2 i))
            = (PMF.uniformOfFintype (Fin k → ZMod d.orderQ)).bind (fun vx ↦
                ((PMF.uniformOfFintype (Fin k → ZMod d.orderQ)).map (fun vy ↦ ∑ i, vy i)).map
                  (Prod.mk (∑ i, vx i))) := by
              refine congrArg (PMF.bind _) (funext fun vx ↦ ?_)
              rw [PMF.map_comp, PMF.map_comp]
              rfl
        _ = (PMF.uniformOfFintype (Fin k → ZMod d.orderQ)).bind (fun vx ↦
              (PMF.uniformOfFintype (ZMod d.orderQ)).map (Prod.mk (∑ i, vx i))) := by
              simp only [hsum1]
        _ = ((PMF.uniformOfFintype (Fin k → ZMod d.orderQ)).map (fun vx ↦ ∑ i, vx i)).bind
              (fun x ↦ (PMF.uniformOfFintype (ZMod d.orderQ)).map (Prod.mk x)) := by
              rw [PMF.bind_map]
              rfl
        _ = _ := by rw [hsum1]
    have hrew :
        ((PMF.uniformOfFintype ((Fin k → ZMod d.orderQ) × (Fin k → ZMod d.orderQ))).map
          fun p ↦ decide (∑ i : Fin k, p.1 i = x₀ ∧ ∑ i : Fin k, p.2 i = y₀)) =
        ((PMF.uniformOfFintype ((Fin k → ZMod d.orderQ) × (Fin k → ZMod d.orderQ))).map
          fun p ↦ (∑ i : Fin k, p.1 i, ∑ i : Fin k, p.2 i)).map
          fun q ↦ decide (q = (x₀, y₀)) := by
      rw [PMF.map_comp]
      refine congrArg (fun f ↦ PMF.map f _) (funext fun p ↦ ?_)
      simp [Prod.ext_iff]
    rw [hrew, hprod, PMF.map_apply, tsum_eq_single (x₀, y₀)]
    · simp [PMF.uniformOfFintype_apply, ZMod.card, sq]
    · intro q hq; simp [hq]
  -- Partition the outer expectation over `z : ZMod d.order` (`Hval p = z`).
  simp only [htarget, PMF.bind_apply, PMF.map_apply]
  have hpart :
      (∑' p : (Fin k → ZMod d.orderQ) × (Fin k → ZMod d.orderQ),
        PMF.uniformOfFintype ((Fin k → ZMod d.orderQ) × (Fin k → ZMod d.orderQ)) p *
          ∑' pre, ProbComp.eval (adversary n pk (safePrimeCyclicGroups.encode d (Hval p • g))) pre *
            if true = decide ((sumChunks pre w k k : ZMod d.orderQ) = ∑ i, p.2 i) then 1 else 0) =
      ∑ z : ZMod d.order,
        ∑' pre, ProbComp.eval (adversary n pk (safePrimeCyclicGroups.encode d (z • g))) pre *
          ((PMF.uniformOfFintype ((Fin k → ZMod d.orderQ) × (Fin k → ZMod d.orderQ))).map
            fun p ↦ decide (Hval p = z ∧
              ∑ i : Fin k, p.2 i = (sumChunks pre w k k : ZMod d.orderQ)))
            true := by
    have hinner (z : ZMod d.order) :
        (∑' pre, ProbComp.eval (adversary n pk (safePrimeCyclicGroups.encode d (z • g))) pre *
          ((PMF.uniformOfFintype ((Fin k → ZMod d.orderQ) × (Fin k → ZMod d.orderQ))).map
            fun p ↦ decide (Hval p = z ∧
              ∑ i : Fin k, p.2 i = (sumChunks pre w k k : ZMod d.orderQ)))
            true) =
        ∑' p, PMF.uniformOfFintype ((Fin k → ZMod d.orderQ) × (Fin k → ZMod d.orderQ)) p *
          (if Hval p = z then
            ∑' pre,
              ProbComp.eval (adversary n pk (safePrimeCyclicGroups.encode d (Hval p • g))) pre *
              if true = decide ((sumChunks pre w k k : ZMod d.orderQ) = ∑ i, p.2 i) then 1 else 0
          else 0) := by
      simp only [PMF.map_apply]
      conv_lhs =>
        arg 1; ext pre
        rw [← ENNReal.tsum_mul_left]
      rw [tsum_comm]
      refine tsum_congr fun p ↦ ?_
      by_cases hHz : Hval p = z
      · simp only [hHz, ite_true, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun pre ↦ ?_
        by_cases hy : (sumChunks pre w k k : ZMod d.orderQ) = ∑ i, p.2 i
        · simp [hy, mul_comm]
        · have hy' : ∑ i, p.2 i ≠ (sumChunks pre w k k : ZMod d.orderQ) := Ne.symm hy
          simp [hy, hy']
      · simp [hHz]
    simp_rw [hinner]
    rw [← Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
    refine tsum_congr fun p ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_ite_eq Finset.univ (Hval p)]
    simp only [Finset.mem_univ, ↓reduceIte]
  simp only [mul_ite, mul_one, mul_zero] at hpart
  refine le_of_eq_of_le
    ((tsum_congr fun p ↦ congrArg _ (tsum_congr fun pre ↦ by split_ifs <;> rfl)).trans hpart) ?_
  calc
    ∑ z : ZMod d.order,
        ∑' pre, ProbComp.eval (adversary n pk (safePrimeCyclicGroups.encode d (z • g))) pre *
          ((PMF.uniformOfFintype ((Fin k → ZMod d.orderQ) × (Fin k → ZMod d.orderQ))).map
            fun p ↦ decide (Hval p = z ∧
              ∑ i : Fin k, p.2 i = (sumChunks pre w k k : ZMod d.orderQ)))
            true
        ≤ ∑ z : ZMod d.order,
            ∑' pre, ProbComp.eval (adversary n pk (safePrimeCyclicGroups.encode d (z • g))) pre *
              ((d.orderQ : ℝ≥0∞) ^ 2)⁻¹ := by
          refine Finset.sum_le_sum fun z _ ↦ tsum_le_tsum fun pre ↦ ?_
          have hfib := hfiber z (sumChunks pre w k k : ZMod d.orderQ)
          gcongr
    _ = ∑ _z : ZMod d.order, ((d.orderQ : ℝ≥0∞) ^ 2)⁻¹ := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ = (d.order : ℝ≥0∞) * ((d.orderQ : ℝ≥0∞) ^ 2)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    _ = 4 * (d.order : ℝ≥0∞)⁻¹ := by
          have hq0 : (d.orderQ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr d.2.prime_q.ne_zero
          have hqtop : (d.orderQ : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
          have hord : (d.order : ℝ≥0∞) = 2 * (d.orderQ : ℝ≥0∞) := by
            dsimp [SafePrimeGroup.Desc.order]
            push_cast
            rfl
          rw [hord, sq, ENNReal.mul_inv (Or.inl hq0) (Or.inl hqtop),
            ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
          calc
            2 * (d.orderQ : ℝ≥0∞) * ((d.orderQ : ℝ≥0∞)⁻¹ * (d.orderQ : ℝ≥0∞)⁻¹)
                = 2 * ((d.orderQ : ℝ≥0∞) * (d.orderQ : ℝ≥0∞)⁻¹) * (d.orderQ : ℝ≥0∞)⁻¹ := by ring
            _ = 2 * 1 * (d.orderQ : ℝ≥0∞)⁻¹ := by rw [ENNReal.mul_inv_cancel hq0 hqtop]
            _ = 4 * (2 : ℝ≥0∞)⁻¹ * (d.orderQ : ℝ≥0∞)⁻¹ := by
                  congr 1
                  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_assoc,
                    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
            _ = 4 * ((2 : ℝ≥0∞)⁻¹ * (d.orderQ : ℝ≥0∞)⁻¹) := by ring

/-- **Theorem 1 under literal Definition 7 (`main.tex:226-228`)**:
if the discrete logarithm problem is hard in safe-prime multiplicative groups `(ZMod p)ˣ`
(`CyclicDiscreteLog safePrimeCyclicGroups setup`), then for any number of participants `k ≥ 1`,
the literal Chaum–van Heijst–Pfitzmann `k`-party hash `H(x₁, …, xₖ, y₁, …, yₖ) = ∏ i, a^xᵢ b^yᵢ`
(with primitive roots `a, b` of `(ZMod p)ˣ` drawn from `safePrimePrimitiveHashSetup`) is a
uniform strict PPT one-way hash family (`OneWayForOn`). -/
public theorem safePrimeMultiHash_oneWayForOn
    {setup : ℕ → PMF SafePrimeGroup.Desc}
    (hDL : CyclicDiscreteLog safePrimeCyclicGroups setup) {k : ℕ} (hk : 1 ≤ k) :
    OneWayForOn (encPair safePrimeCyclicGroups.encDesc encBits)
      (safePrimePrimitiveHashSetup setup) (sampleSafePrimeMultiInput k)
      (encodedSafePrimeMultiHash k) (validSafePrimeMultiInput k) := by
  refine OneWayForOn.of_negligible (computableInPolyTime_encodedSafePrimeMultiHash k)
    fun adversary hA ↦ ?_
  have hdlNeg : Negligible fun n ↦
      Game.succProbability
        (cyclicDiscreteLogGame safePrimeCyclicGroups setup (safePrimeInverterToDL k adversary) n) :=
    hDL _ (isPPTOn_safePrimeInverterToDL k hA)
  have hinvOrd : Negligible fun n ↦
      (∑' d : SafePrimeGroup.Desc, setup n d * (safePrimeCyclicGroups.order d : ℝ≥0∞)⁻¹).toNNReal :=
    hDL.tsum_inv_order_negligible
  have hgeom : Negligible fun n : ℕ ↦ ((2 * k : ℕ) : ℝ≥0) / 2 ^ n := by
    have hbase : Negligible fun n : ℕ ↦ (1 / 2 : ℝ≥0) ^ n :=
      negligible_geometric (by norm_num : (1 / 2 : ℝ≥0) < 1)
    have hmul := hbase.polynomiallyBounded_mul (p := fun _ ↦ 2 * k) (by fun_prop)
    refine hmul.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    simp [div_eq_mul_inv, inv_pow]
  have hsumNeg : Negligible fun n ↦
      3 * (Game.succProbability
            (cyclicDiscreteLogGame safePrimeCyclicGroups setup
              (safePrimeInverterToDL k adversary) n) +
          4 * (∑' d : SafePrimeGroup.Desc,
            setup n d * (safePrimeCyclicGroups.order d : ℝ≥0∞)⁻¹).toNNReal +
          ((2 * k : ℕ) : ℝ≥0) / 2 ^ n) := by
    have h4 : Negligible fun n ↦
        4 * (∑' d : SafePrimeGroup.Desc,
          setup n d * (safePrimeCyclicGroups.order d : ℝ≥0∞)⁻¹).toNNReal := by
      have := hinvOrd.polynomiallyBounded_mul (p := fun _ ↦ 4) (by fun_prop)
      simpa using this
    have hinner := (hdlNeg.add_fun h4).add_fun hgeom
    have h3 := hinner.polynomiallyBounded_mul (p := fun _ ↦ 3) (by fun_prop)
    simpa using h3
  refine negligible_of_le hsumNeg fun n ↦ ?_
  let invG := inversionGameFor (safePrimePrimitiveHashSetup setup) (sampleSafePrimeMultiInput k)
    (encodedSafePrimeMultiHash k) (validSafePrimeMultiInput k) adversary n
  let dlG := cyclicDiscreteLogGame safePrimeCyclicGroups setup
    (safePrimeInverterToDL k adversary) n
  let idealDL : Game :=
    (setup n).bind fun d ↦
      have : NeZero d.order := ⟨Nat.mul_ne_zero two_ne_zero d.2.prime_q.ne_zero⟩
      have : NeZero d.orderQ := ⟨d.2.prime_q.ne_zero⟩
      (PMF.uniformOfFintype (ZMod d.order)).bind fun β ↦
        (PMF.uniformOfFintype ((Fin k → ZMod d.orderQ) × (Fin k → ZMod d.orderQ))).bind fun p ↦
          let pk := (d, safePrimeCyclicGroups.encode d (β • safePrimeCyclicGroups.generator d))
          let sumX := ∑ i : Fin k, (p.1 i).val
          let sumY := ∑ i : Fin k, (p.2 i).val
          let target := encodedSafePrimeMultiHash k pk (encodeSafePrimeMultiInput k d p.1 p.2)
          (ProbComp.eval (adversary n pk target)).map fun pre ↦
            let w := (encNat d.orderQ).length
            let u := PrimeOrderGroupFamily.extractNat d.orderQ
              (sumChunks pre w k k) sumX sumY (sumChunks pre w 0 k)
            let check := decide (safePrimeCyclicGroups.smul (d, u,
              safePrimeCyclicGroups.encode d (safePrimeCyclicGroups.generator d)) = pk.2)
            decide (((if check then u else u + d.orderQ : ℕ) : ZMod d.order) = β)
  -- Step 1: Bound `invG true ≤ 3 * (idealDL true + 4 * ∑' d, setup n d * (d.order)⁻¹)`.
  have hstep1 : invG true ≤
      3 * (idealDL true +
        4 * ∑' d : SafePrimeGroup.Desc, setup n d * (safePrimeCyclicGroups.order d : ℝ≥0∞)⁻¹) := by
    dsimp only [invG, idealDL]
    rw [inversionGameFor_eq_bind]
    dsimp only [safePrimePrimitiveHashSetup, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    simp only [PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left, ← tsum_add,
      ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun d ↦ ?_
    have : NeZero d.order := ⟨Nat.mul_ne_zero two_ne_zero d.2.prime_q.ne_zero⟩
    have : NeZero d.orderQ := ⟨d.2.prime_q.ne_zero⟩
    have hfac (A : ℝ≥0∞) :
        3 * (setup n d * A + 4 * (setup n d * (d.order : ℝ≥0∞)⁻¹)) =
          setup n d * (3 * (A + 4 * (d.order : ℝ≥0∞)⁻¹)) := by ring
    rw [hfac]
    gcongr
    -- Replace uniform over `PrimitiveRootExponents d` by `3 *` uniform over `ZMod d.order`.
    rw [PMF.bind_apply, PMF.bind_apply]
    let gfun (β : ZMod d.order) : ℝ≥0∞ :=
      ((sampleSafePrimeMultiInput k n (d,
        SafePrimeGroup.encode d (β • SafePrimeGroup.generator d))).bind
        fun x ↦ (ProbComp.eval (adversary n (d,
          SafePrimeGroup.encode d (β • SafePrimeGroup.generator d))
          (encodedSafePrimeMultiHash k (d,
            SafePrimeGroup.encode d (β • SafePrimeGroup.generator d)) x))).bind
          fun x' ↦ PMF.pure (isPreimageFor (Digest := fun _ ↦ List Bool)
            (encodedSafePrimeMultiHash k) (validSafePrimeMultiInput k) n
            (d, SafePrimeGroup.encode d (β • SafePrimeGroup.generator d))
            (encodedSafePrimeMultiHash k (d,
              SafePrimeGroup.encode d (β • SafePrimeGroup.generator d)) x) x')) true
    refine le_trans (b := 3 * ∑' β : ZMod d.order,
        PMF.uniformOfFintype (ZMod d.order) β * gfun β) ?_ ?_
    · have hcard_pos : (0 : ℕ) < Fintype.card (PrimitiveRootExponents d) := Fintype.card_pos
      have hcard_le := order_le_three_mul_card_primitiveRootExponents d
      have hinv_le : (Fintype.card (PrimitiveRootExponents d) : ℝ≥0∞)⁻¹ ≤
          3 * (Fintype.card (ZMod d.order) : ℝ≥0∞)⁻¹ := by
        rw [ZMod.card]
        have h1 : (d.order : ℝ≥0∞) ≤ 3 * (Fintype.card (PrimitiveRootExponents d) : ℝ≥0∞) := by
          exact_mod_cast hcard_le
        have hc0 : (Fintype.card (PrimitiveRootExponents d) : ℝ≥0∞) ≠ 0 :=
          Nat.cast_ne_zero.mpr hcard_pos.ne'
        have hctop : (Fintype.card (PrimitiveRootExponents d) : ℝ≥0∞) ≠ ⊤ :=
          ENNReal.natCast_ne_top _
        have ho0 : (d.order : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
        have hotop : (d.order : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        calc
          (Fintype.card (PrimitiveRootExponents d) : ℝ≥0∞)⁻¹
              = (Fintype.card (PrimitiveRootExponents d) : ℝ≥0∞)⁻¹ *
                  ((d.order : ℝ≥0∞) * (d.order : ℝ≥0∞)⁻¹) := by
                rw [ENNReal.mul_inv_cancel ho0 hotop, mul_one]
          _ ≤ (Fintype.card (PrimitiveRootExponents d) : ℝ≥0∞)⁻¹ *
                (3 * (Fintype.card (PrimitiveRootExponents d) : ℝ≥0∞) * (d.order : ℝ≥0∞)⁻¹) := by
                gcongr
          _ = 3 * ((Fintype.card (PrimitiveRootExponents d) : ℝ≥0∞)⁻¹ *
                (Fintype.card (PrimitiveRootExponents d) : ℝ≥0∞)) * (d.order : ℝ≥0∞)⁻¹ := by ring
          _ = 3 * (d.order : ℝ≥0∞)⁻¹ := by
                rw [ENNReal.inv_mul_cancel hc0 hctop, mul_one]
      change ∑' β : PrimitiveRootExponents d,
        PMF.uniformOfFintype (PrimitiveRootExponents d) β * gfun β.1 ≤
        3 * ∑' β : ZMod d.order, PMF.uniformOfFintype (ZMod d.order) β * gfun β
      simp only [PMF.uniformOfFintype_apply, ENNReal.tsum_mul_left]
      rw [← mul_assoc]
      refine mul_le_mul' hinv_le ?_
      rw [tsum_fintype, tsum_fintype]
      classical
      calc
        ∑ β : PrimitiveRootExponents d, gfun β.1
            = ∑ β ∈ Finset.univ.image Subtype.val, gfun β := by
              rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
        _ ≤ ∑ β : ZMod d.order, gfun β :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ bot_le)
    · gcongr
      have hpush (f : ZMod d.order → ℝ≥0∞) :
          (∑' β : ZMod d.order, PMF.uniformOfFintype (ZMod d.order) β * f β) +
              4 * (d.order : ℝ≥0∞)⁻¹ =
            ∑' β : ZMod d.order,
              PMF.uniformOfFintype (ZMod d.order) β * (f β + 4 * (d.order : ℝ≥0∞)⁻¹) := by
        simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      rw [hpush]
      refine tsum_le_tsum fun β ↦ ?_
      gcongr
      -- Pointwise at fixed `(d, β)`: `Inv ≤ idealDL + badEvent ≤ idealDL + 4 / d.order`.
      refine (?_ : _ ≤
        _ + _).trans (add_le_add le_rfl (safePrime_bad_event_le k hk d β adversary n))
      simp only [gfun, sampleSafePrimeMultiInput, PMF.bind_map, Function.comp_def, PMF.bind_apply,
        PMF.map_apply]
      rw [← tsum_add]
      refine tsum_le_tsum fun p ↦ ?_
      rw [← mul_add]
      gcongr
      rw [← tsum_add]
      refine tsum_le_tsum fun pre ↦ ?_
      by_cases hwin : isPreimageFor (Digest := fun _ ↦ List Bool)
          (encodedSafePrimeMultiHash k) (validSafePrimeMultiInput k) n
          (d, SafePrimeGroup.encode d (β • SafePrimeGroup.generator d))
          (encodedSafePrimeMultiHash k
            (d, SafePrimeGroup.encode d (β • SafePrimeGroup.generator d))
            (encodeSafePrimeMultiInput k d p.1 p.2)) pre = true
      · simp only [PMF.pure_apply, hwin, ↓reduceIte, mul_one]
        by_cases hbad : (sumChunks pre (encNat d.orderQ).length k k : ZMod d.orderQ) =
          ∑ i : Fin k, p.2 i
        · simp only [hbad, decide_true, ↓reduceIte, le_add_self]
        · have hpre_eq := (isPreimageFor_eq_true_iff.mp hwin).2
          rw [encodedSafePrimeMultiHash_encode] at hpre_eq
          simp only [encodedSafePrimeMultiHash, SafePrimeGroup.smul_encode,
            SafePrimeGroup.add_encode] at hpre_eq
          have hinj := SafePrimeGroup.encode_injective d hpre_eq
          have hlin : ((∑ i : Fin k, (p.1 i).val : ℕ) : ZMod d.order) +
              ((∑ i : Fin k, (p.2 i).val : ℕ) : ZMod d.order) * β =
              ((sumChunks pre (encNat d.orderQ).length 0 k : ℕ) : ZMod d.order) +
              ((sumChunks pre (encNat d.orderQ).length k k : ℕ) : ZMod d.order) * β := by
            have hinj' :
                (((∑ i : Fin k, (p.1 i).val : ℕ) : ZMod d.order) +
                  ((∑ i : Fin k, (p.2 i).val : ℕ) : ZMod d.order) * β) •
                    SafePrimeGroup.generator d =
                (((sumChunks pre (encNat d.orderQ).length 0 k : ℕ) : ZMod d.order) +
                  ((sumChunks pre (encNat d.orderQ).length k k : ℕ) : ZMod d.order) * β) •
                    SafePrimeGroup.generator d := by
              simpa only [add_smul, mul_smul] using hinj.symm
            exact SafePrimeGroup.smul_generator_injective d hinj'
          have hne_q : (sumChunks pre (encNat d.orderQ).length k k : ZMod d.orderQ) ≠
              ((∑ i : Fin k, (p.2 i).val : ℕ) : ZMod d.orderQ) := by
            simpa [Nat.cast_sum, ZMod.natCast_zmod_val] using hbad
          have hextr := safePrime_extract_eq_beta d β hlin hne_q
          dsimp only at hextr
          simp only [hextr, decide_true, ↓reduceIte, le_self_add]
      · simp [PMF.pure_apply, Bool.eq_false_iff.mpr hwin]
  -- Step 2: Bound `Game.advantage dlG idealDL ≤ (2 * k) / 2 ^ n` via
  -- `advantage_bind_sampleSumModQ_le`.
  have hstep2 : Game.advantage dlG idealDL ≤ ((2 * k : ℕ) : ℝ≥0) / 2 ^ n := by
    have hdl_eq : dlG =
        (setup n).bind fun d ↦
          have : NeZero d.order := ⟨Nat.mul_ne_zero two_ne_zero d.2.prime_q.ne_zero⟩
          (PMF.uniformOfFintype (ZMod d.order)).bind fun β ↦
            (ProbComp.eval (sampleSumModQ n d k)).bind fun sumX ↦
              (ProbComp.eval (sampleSumModQ n d k)).bind fun sumY ↦
                let pk := (d,
                  safePrimeCyclicGroups.encode d (β • safePrimeCyclicGroups.generator d))
                let target := safePrimeCyclicGroups.add
                  (d,
                    safePrimeCyclicGroups.smul (d, sumX,
                      safePrimeCyclicGroups.encode d (safePrimeCyclicGroups.generator d)),
                    safePrimeCyclicGroups.smul (d, sumY, pk.2))
                (ProbComp.eval (adversary n pk target)).map fun pre ↦
                  let w := (encNat d.orderQ).length
                  let u := PrimeOrderGroupFamily.extractNat d.orderQ
                    (sumChunks pre w k k) sumX sumY (sumChunks pre w 0 k)
                  let check := decide (safePrimeCyclicGroups.smul (d, u,
                    safePrimeCyclicGroups.encode d (safePrimeCyclicGroups.generator d)) = pk.2)
                  decide (((if check then u else u + d.orderQ : ℕ) : ZMod d.order) = β) := by
      dsimp only [dlG]
      rw [cyclicDiscreteLogGame_eq_bind]
      dsimp only [safePrimeInverterToDL, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
        ofBits_bits, PMF.map, Function.comp_def]
    have hideal_eq : idealDL =
        (setup n).bind fun d ↦
          have : NeZero d.order := ⟨Nat.mul_ne_zero two_ne_zero d.2.prime_q.ne_zero⟩
          have : NeZero d.orderQ := ⟨d.2.prime_q.ne_zero⟩
          (PMF.uniformOfFintype (ZMod d.order)).bind fun β ↦
            (PMF.uniformOfFintype (Fin k → ZMod d.orderQ)).bind fun vx ↦
              (PMF.uniformOfFintype (Fin k → ZMod d.orderQ)).bind fun vy ↦
                let pk := (d,
                  safePrimeCyclicGroups.encode d (β • safePrimeCyclicGroups.generator d))
                let sumX := ∑ i : Fin k, (vx i).val
                let sumY := ∑ i : Fin k, (vy i).val
                let target := safePrimeCyclicGroups.add
                  (d,
                    safePrimeCyclicGroups.smul (d, sumX,
                      safePrimeCyclicGroups.encode d (safePrimeCyclicGroups.generator d)),
                    safePrimeCyclicGroups.smul (d, sumY, pk.2))
                (ProbComp.eval (adversary n pk target)).map fun pre ↦
                  let w := (encNat d.orderQ).length
                  let u := PrimeOrderGroupFamily.extractNat d.orderQ
                    (sumChunks pre w k k) sumX sumY (sumChunks pre w 0 k)
                  let check := decide (safePrimeCyclicGroups.smul (d, u,
                    safePrimeCyclicGroups.encode d (safePrimeCyclicGroups.generator d)) = pk.2)
                  decide (((if check then u else u + d.orderQ : ℕ) : ZMod d.order) = β) := by
      dsimp only [idealDL]
      refine PMF.bind_congr_on_support (setup n) _ _ fun d _ ↦ ?_
      have : NeZero d.order := ⟨Nat.mul_ne_zero two_ne_zero d.2.prime_q.ne_zero⟩
      have : NeZero d.orderQ := ⟨d.2.prime_q.ne_zero⟩
      refine PMF.bind_congr_on_support _ _ _ fun β _ ↦ ?_
      rw [← PMF.uniformOfFintype_prod, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun vx ↦ ?_)
      rw [PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun vy ↦ ?_)
      dsimp only [Function.comp_def]
      congr 1
      simp only [encodedSafePrimeMultiHash, sumChunks_left_encodeSafePrimeMultiInput,
        sumChunks_right_encodeSafePrimeMultiInput]
    rw [hdl_eq, hideal_eq]
    refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d ↦ ?_
    have : NeZero d.order := ⟨Nat.mul_ne_zero two_ne_zero d.2.prime_q.ne_zero⟩
    have : NeZero d.orderQ := ⟨d.2.prime_q.ne_zero⟩
    refine Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod d.order)) _ _ fun β ↦ ?_
    let K (sumX sumY : ℕ) : Game :=
      let pk := (d, safePrimeCyclicGroups.encode d (β • safePrimeCyclicGroups.generator d))
      let target := safePrimeCyclicGroups.add
        (d,
          safePrimeCyclicGroups.smul (d, sumX,
            safePrimeCyclicGroups.encode d (safePrimeCyclicGroups.generator d)),
          safePrimeCyclicGroups.smul (d, sumY, pk.2))
      (ProbComp.eval (adversary n pk target)).map fun pre ↦
        let w := (encNat d.orderQ).length
        let u := PrimeOrderGroupFamily.extractNat d.orderQ
          (sumChunks pre w k k) sumX sumY (sumChunks pre w 0 k)
        let check := decide (safePrimeCyclicGroups.smul (d, u,
          safePrimeCyclicGroups.encode d (safePrimeCyclicGroups.generator d)) = pk.2)
        decide (((if check then u else u + d.orderQ : ℕ) : ZMod d.order) = β)
    refine (Game.advantage_triangle _
      ((PMF.uniformOfFintype (Fin k → ZMod d.orderQ)).bind fun vx ↦
        (ProbComp.eval (sampleSumModQ n d k)).bind fun sumY ↦
          K (∑ i : Fin k, (vx i).val) sumY) _).trans ?_
    have h1 := advantage_bind_sampleSumModQ_le n d k (fun sumX ↦
      (ProbComp.eval (sampleSumModQ n d k)).bind fun sumY ↦ K sumX sumY)
    have h2 := Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (Fin k → ZMod d.orderQ)) _ _
      (fun vx ↦ advantage_bind_sampleSumModQ_le n d k (K (∑ i : Fin k, (vx i).val)))
    calc
      _ ≤ (k : ℝ≥0) / 2 ^ n + (k : ℝ≥0) / 2 ^ n := add_le_add h1 h2
      _ = ((2 * k : ℕ) : ℝ≥0) / 2 ^ n := by
        rw [← add_div, Nat.cast_mul, Nat.cast_ofNat, two_mul]
  -- Combine Steps 1 and 2 in `ℝ≥0`.
  have htsum_ne_top :
      (∑' d : SafePrimeGroup.Desc, setup n d * (safePrimeCyclicGroups.order d : ℝ≥0∞)⁻¹) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc
      ∑' d : SafePrimeGroup.Desc, setup n d * (safePrimeCyclicGroups.order d : ℝ≥0∞)⁻¹
          ≤ ∑' d : SafePrimeGroup.Desc, setup n d * 1 := by
            refine tsum_le_tsum fun d ↦ ?_
            have h1 : (1 : ℝ≥0∞) ≤ (safePrimeCyclicGroups.order d : ℝ≥0∞) := by
              have hpos : 1 ≤ safePrimeCyclicGroups.order d :=
                Nat.pos_of_ne_zero (safePrimeCyclicGroups.order_ne_zero d)
              exact_mod_cast hpos
            have hinv : (safePrimeCyclicGroups.order d : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr h1
            gcongr
      _ = 1 := by simp [PMF.tsum_coe]
  have hstep1_nn : Game.succProbability invG ≤
      3 * (Game.succProbability idealDL +
        4 * (∑' d : SafePrimeGroup.Desc,
          setup n d * (safePrimeCyclicGroups.order d : ℝ≥0∞)⁻¹).toNNReal) := by
    have hfin : (3 : ℝ≥0∞) * (idealDL true +
        4 * ∑' d : SafePrimeGroup.Desc, setup n d * (safePrimeCyclicGroups.order d : ℝ≥0∞)⁻¹) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top
        (ENNReal.add_ne_top.mpr ⟨idealDL.apply_ne_top true,
          ENNReal.mul_ne_top ENNReal.ofNat_ne_top htsum_ne_top⟩)
    have hto := ENNReal.toNNReal_mono hfin hstep1
    rw [ENNReal.toNNReal_mul,
      ENNReal.toNNReal_add (idealDL.apply_ne_top true)
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top htsum_ne_top),
      ENNReal.toNNReal_mul, ENNReal.toNNReal_ofNat, ENNReal.toNNReal_ofNat] at hto
    exact hto
  have hideal_le : Game.succProbability idealDL ≤
      Game.succProbability dlG + ((2 * k : ℕ) : ℝ≥0) / 2 ^ n := by
    have hdist : nndist (Game.succProbability dlG) (Game.succProbability idealDL) ≤
        ((2 * k : ℕ) : ℝ≥0) / 2 ^ n := hstep2
    rw [NNReal.nndist_eq, max_le_iff] at hdist
    exact tsub_le_iff_left.mp hdist.2
  calc
    Game.succProbability invG
        ≤ 3 * (Game.succProbability idealDL +
            4 * (∑' d : SafePrimeGroup.Desc,
              setup n d * (safePrimeCyclicGroups.order d : ℝ≥0∞)⁻¹).toNNReal) := hstep1_nn
    _ ≤ 3 * ((Game.succProbability dlG + ((2 * k : ℕ) : ℝ≥0) / 2 ^ n) +
          4 * (∑' d : SafePrimeGroup.Desc,
            setup n d * (safePrimeCyclicGroups.order d : ℝ≥0∞)⁻¹).toNNReal) := by gcongr
    _ = 3 * (Game.succProbability dlG +
          4 * (∑' d : SafePrimeGroup.Desc,
            setup n d * (safePrimeCyclicGroups.order d : ℝ≥0∞)⁻¹).toNNReal +
          ((2 * k : ℕ) : ℝ≥0) / 2 ^ n) := by ring

end Papers.arxiv_2311_17498
