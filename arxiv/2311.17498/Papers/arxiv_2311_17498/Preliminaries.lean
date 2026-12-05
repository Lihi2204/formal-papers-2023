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

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.CollisionResistantToOneWay
public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Crypto.Computational.DiscreteLog.CyclicGroupFamily
public import CslibFrontier.Crypto.Computational.OneWay
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Preliminaries and Commutative Hashing (Sections 2–3)

Formalization of Sections 2 and 3 of Zentai, Plesa, and Frot,
*A Multiparty Commutative Hashing Protocol based on the Discrete Logarithm Problem*
(`arXiv:2311.17498`, `main.tex:147-190`).

## Main definitions

* `Papers.arxiv_2311_17498.Negligible` / `IsNegligibleReal`: negligible functions
  (Definition 1, `main.tex:150-152`), recalling `Cslib.Crypto.Negligible` and proving equivalence
  with the literal real-valued inverse-polynomial decay bound on `ℕ → ℝ≥0`.
* `Papers.arxiv_2311_17498.HashFunction`: deterministic polynomial-time fixed-output-length
  keyed hash function (Definition 2, `main.tex:154-156`).
* `Papers.arxiv_2311_17498.OneWay`, `OneWayOn`, `InverterFor`, `inversionGameFor`,
  `OneWayForOn`: one-way functions and setup-parameterized one-way hash families
  (Definition 3, `main.tex:158-164`).
* `Papers.arxiv_2311_17498.CollisionResistant`, `CollisionResistantOn`,
  `CollisionResistantForOn`, `HashFamily`: collision-resistant hash families
  (Definition 4, `main.tex:166-168`).
* `Papers.arxiv_2311_17498.IsDiscreteLog`, `PrimeOrderDiscreteLog`,
  `cyclicDiscreteLogGame`, `CyclicDiscreteLog`: discrete logarithm relation and uniform PPT
  discrete-logarithm hardness over prime-order and general cyclic group families
  (Definition 5, `main.tex:172-174`).
* `Papers.arxiv_2311_17498.IsCommutativeHash`: permutation-invariant (commutative) hash
  functions (Definition 6, `main.tex:185-187`).

## Main results

* `Papers.arxiv_2311_17498.negligible_iff_isNegligibleReal`: equivalence of
  `Cslib.Crypto.Negligible` and the paper's `∀ c, ∃ n₀, ∀ n ≥ n₀, ε n < n ^ (-c)` definition.
* `Papers.arxiv_2311_17498.isCommutativeHash_exists_collision` and
  `not_collisionResistantForOn_of_polyTime_collision`: any commutative hash function on `≥ 2`
  inputs over a nontrivial domain admits explicit collisions and cannot be collision-resistant
  (Section 3 remark, `main.tex:189`).
* `Papers.arxiv_2311_17498.CyclicDiscreteLog.expected_inv_order_negligible` and
  `CyclicDiscreteLog.tsum_inv_order_negligible`: discrete-logarithm hardness automatically forces
  the expected reciprocal group order `𝔼[1 / |G|]` to be negligible.
-/

public section

namespace Papers.arxiv_2311_17498

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Definition 1: Negligible functions (`main.tex:150-152`) -/

/-- Canonical negligible-function predicate from `Cslib.Crypto.Negligible` (Definition 1,
`main.tex:150-152`, for nonnegative probability/advantage functions `ℕ → ℝ≥0`). -/
public abbrev Negligible := Cslib.Crypto.Negligible

/-- Literal real-valued negligible-function condition of Definition 1 (`main.tex:150-152`):
for every `c : ℕ`, there exists `n₀ : ℕ` such that for all `n ≥ n₀`, `ε n < n ^ (-c)`. -/
public abbrev IsNegligibleReal (ε : ℕ → ℝ) : Prop :=
  ∀ c : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ε n < (n : ℝ) ^ (-(c : ℤ))

/-- For any nonnegative function `ε : ℕ → ℝ≥0`, `Cslib.Crypto.Negligible ε` is equivalent to the
paper's literal inverse-polynomial bound `IsNegligibleReal` (Definition 1, `main.tex:150-152`). -/
public theorem negligible_iff_isNegligibleReal (ε : ℕ → ℝ≥0) :
    Negligible ε ↔ IsNegligibleReal (fun n ↦ (ε n : ℝ)) := by
  rw [Negligible, Cslib.Crypto.negligible_iff]
  constructor
  · intro h c
    obtain ⟨m, hm⟩ := h c 1 one_pos
    refine ⟨max m 1, fun n hn ↦ ?_⟩
    have hm' : m ≤ n := le_trans (le_max_left m 1) hn
    have h1 : (1 : ℕ) ≤ n := le_trans (le_max_right m 1) hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)
    have hpowpos : (0 : ℝ) < (n : ℝ) ^ c := pow_pos hnpos c
    have hmul : (n : ℝ) ^ c * (ε n : ℝ) < 1 := by
      exact_mod_cast hm n hm'
    rw [zpow_neg, zpow_natCast, inv_eq_one_div, lt_div_iff₀ hpowpos, mul_comm]
    exact hmul
  · intro h k δ hδ
    obtain ⟨n₀, hn₀⟩ := h (k + 1)
    obtain ⟨M, hM⟩ := exists_nat_gt ((δ : ℝ)⁻¹)
    refine ⟨max (max n₀ M) 1, fun n hn ↦ ?_⟩
    have hn₀' : n₀ ≤ n := le_trans (le_trans (le_max_left n₀ M) (le_max_left _ 1)) hn
    have hM' : M ≤ n := le_trans (le_trans (le_max_right n₀ M) (le_max_left _ 1)) hn
    have h1 : 1 ≤ n := le_trans (le_max_right _ 1) hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)
    have hδpos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
    have hlt : (ε n : ℝ) < (n : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := hn₀ n hn₀'
    have hpowpos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hnpos k
    have hstep1 : (n : ℝ) ^ k * (ε n : ℝ) < (n : ℝ)⁻¹ := by
      calc
        (n : ℝ) ^ k * (ε n : ℝ)
            < (n : ℝ) ^ k * (n : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) :=
          mul_lt_mul_of_pos_left hlt hpowpos
        _ = (n : ℝ) ^ k * (((n : ℝ) ^ k * (n : ℝ))⁻¹) := by
          rw [zpow_neg, zpow_natCast, pow_succ]
        _ = (n : ℝ)⁻¹ := by
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hpowpos.ne', one_mul]
    have hstep2 : (n : ℝ)⁻¹ < (δ : ℝ) := by
      rw [inv_lt_comm₀ hnpos hδpos]
      exact lt_of_lt_of_le hM (Nat.cast_le.mpr hM')
    exact_mod_cast lt_trans hstep1 hstep2

/-! ### Definition 2: Hash functions (`main.tex:154-156`) -/

/-- A keyed deterministic polynomial-time hash function with arbitrary input length and fixed
output length equal to the key length (Definition 2, `main.tex:154-156`). -/
public structure HashFunction (h : List Bool → List Bool → List Bool) : Prop where
  /-- Deterministic polynomial-time evaluation on `(key, message)`. -/
  polyTime : ComputableInPolyTime (fun p : List Bool × List Bool ↦ h p.1 p.2)
    (encPair encBits encBits) encBits
  /-- Fixed output length determined by the key length (security parameter). -/
  length_eq : ∀ k msg, (h k msg).length = k.length

/-- Every `Cslib.Crypto.HashFamily` is a `HashFunction`. -/
public theorem HashFamily.toHashFunction {H : List Bool → List Bool → List Bool}
    (hH : Cslib.Crypto.HashFamily H) : HashFunction H :=
  ⟨hH.polyTime, hH.length_eq⟩

/-! ### Definition 3: One-way functions and one-way hash families (`main.tex:158-164`) -/

/-- Canonical strong one-way function predicate from `Cslib.Crypto.OneWay` (Definition 3,
`main.tex:158-164`). -/
public abbrev OneWay := Cslib.Crypto.OneWay

/-- Canonical domain-restricted one-way function predicate from `Cslib.Crypto.OneWayOn`
(Definition 3, `main.tex:158-164`). -/
public abbrev OneWayOn := Cslib.Crypto.OneWayOn

/-- A setup-parameterized inverter receives the unary security parameter `n`, the public system
parameter `d : Param`, and an encoded digest `y : List Bool`, and outputs a candidate preimage
word. -/
public abbrev InverterFor (Param : Type) :=
  ℕ → Param → List Bool → ProbComp (List Bool)

/-- Test whether `x'` is a valid preimage of `target` under `H d` at security parameter `n`. -/
public def isPreimageFor {Param : Type} {Digest : Param → Type} [∀ d, DecidableEq (Digest d)]
    (H : (d : Param) → List Bool → Digest d)
    (valid : ℕ → Param → List Bool → Bool)
    (n : ℕ) (d : Param) (target : Digest d) (x' : List Bool) : Bool :=
  valid n d x' && decide (H d x' = target)

/-- Characterization of `isPreimageFor H valid n d target x' = true`. -/
public theorem isPreimageFor_eq_true_iff {Param : Type} {Digest : Param → Type}
    [∀ d, DecidableEq (Digest d)] {H : (d : Param) → List Bool → Digest d}
    {valid : ℕ → Param → List Bool → Bool} {n : ℕ} {d : Param} {target : Digest d}
    {x' : List Bool} :
    isPreimageFor H valid n d target x' = true ↔
      valid n d x' = true ∧ H d x' = target := by
  simp only [isPreimageFor, Bool.and_eq_true, decide_eq_true_eq]

/-- Setup-parameterized inversion experiment at security parameter `n` (Definition 3,
`main.tex:158-164`): draw public parameters `d ← setup n`, sample a challenge input
`x ← sampleInput n d`, run `adversary n d (H d x)`, and accept when the returned word is a
valid preimage of `H d x`. -/
public noncomputable def inversionGameFor {Param : Type}
    (setup : ℕ → PMF Param)
    (sampleInput : ℕ → Param → PMF (List Bool))
    (H : Param → List Bool → List Bool)
    (valid : ℕ → Param → List Bool → Bool)
    (adversary : InverterFor Param) (n : ℕ) : Game := do
  let d ← setup n
  let x ← sampleInput n d
  let x' ← ProbComp.eval (adversary n d (H d x))
  return isPreimageFor (Digest := fun _ ↦ List Bool) H valid n d (H d x) x'

/-- Expansion of `inversionGameFor` into explicit `PMF.bind` / `PMF.pure` stages. -/
public theorem inversionGameFor_eq_bind {Param : Type}
    (setup : ℕ → PMF Param)
    (sampleInput : ℕ → Param → PMF (List Bool))
    (H : Param → List Bool → List Bool)
    (valid : ℕ → Param → List Bool → Bool)
    (adversary : InverterFor Param) (n : ℕ) :
    inversionGameFor setup sampleInput H valid adversary n =
      (setup n).bind fun d ↦
        (sampleInput n d).bind fun x ↦
          (ProbComp.eval (adversary n d (H d x))).bind fun x' ↦
            PMF.pure (isPreimageFor (Digest := fun _ ↦ List Bool) H valid n d (H d x) x') := by
  dsimp only [inversionGameFor, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]

/-- Setup-parameterized one-wayness of a hash family `H` on valid inputs sampled from
`sampleInput` (Definition 3, `main.tex:158-164`): `H` is computable in deterministic polynomial
time, and every uniform strict PPT inverter succeeds in `inversionGameFor` with negligible
probability. -/
public structure OneWayForOn {Param : Type}
    (encParam : Param ↪ List Bool)
    (setup : ℕ → PMF Param)
    (sampleInput : ℕ → Param → PMF (List Bool))
    (H : Param → List Bool → List Bool)
    (valid : ℕ → Param → List Bool → Bool) : Prop where
  /-- Easy to compute: `(d, x) ↦ H d x` is computable in deterministic polynomial time. -/
  polyTime : ComputableInPolyTime (fun p : Param × List Bool ↦ H p.1 p.2)
    (encPair encParam encBits) encBits
  /-- Hard to invert: every uniform strict PPT inverter has negligible inversion probability. -/
  secure : Game.Indistinguishable
    (inversionGameFor setup sampleInput H valid)
    (fun _ _ ↦ PMF.pure false)
    (fun adversary ↦
      IsPPTOn (encPair encUnary (encPair encParam encBits)) encBits
        (fun p ↦ adversary p.1 p.2.1 p.2.2))

/-- Extract negligible inversion probability from `OneWayForOn`. -/
public theorem OneWayForOn.negligible {Param : Type} {encParam : Param ↪ List Bool}
    {setup : ℕ → PMF Param} {sampleInput : ℕ → Param → PMF (List Bool)}
    {H : Param → List Bool → List Bool} {valid : ℕ → Param → List Bool → Bool}
    (h : OneWayForOn encParam setup sampleInput H valid)
    (adversary : InverterFor Param)
    (hPPT : IsPPTOn (encPair encUnary (encPair encParam encBits)) encBits
      (fun p ↦ adversary p.1 p.2.1 p.2.2)) :
    Negligible (fun n ↦
      Game.succProbability (inversionGameFor setup sampleInput H valid adversary n)) :=
  Game.Indistinguishable.negligible_succProbability h.secure adversary hPPT

/-- Establish `OneWayForOn` from polynomial-time evaluation and negligible inversion probability
for every uniform strict PPT inverter. -/
public theorem OneWayForOn.of_negligible {Param : Type} {encParam : Param ↪ List Bool}
    {setup : ℕ → PMF Param} {sampleInput : ℕ → Param → PMF (List Bool)}
    {H : Param → List Bool → List Bool} {valid : ℕ → Param → List Bool → Bool}
    (hpoly : ComputableInPolyTime (fun p : Param × List Bool ↦ H p.1 p.2)
      (encPair encParam encBits) encBits)
    (hsec : ∀ adversary : InverterFor Param,
      IsPPTOn (encPair encUnary (encPair encParam encBits)) encBits
        (fun p ↦ adversary p.1 p.2.1 p.2.2) →
      Negligible (fun n ↦
        Game.succProbability (inversionGameFor setup sampleInput H valid adversary n))) :
    OneWayForOn encParam setup sampleInput H valid :=
  ⟨hpoly, Game.Indistinguishable.of_negligible_succProbability hsec⟩

/-! ### Definition 4: Collision-resistant hash functions (`main.tex:166-168`) -/

/-- Canonical unrestricted keyed collision resistance (`Cslib.Crypto.CollisionResistant`,
Definition 4, `main.tex:166-168`). -/
public abbrev CollisionResistant := Cslib.Crypto.CollisionResistant

/-- Canonical domain-restricted keyed collision resistance (`Cslib.Crypto.CollisionResistantOn`,
Definition 4, `main.tex:166-168`). -/
public abbrev CollisionResistantOn := Cslib.Crypto.CollisionResistantOn

/-- Canonical setup-parameterized collision resistance (`Cslib.Crypto.CollisionResistantForOn`,
Definition 4, `main.tex:166-168`). -/
public abbrev CollisionResistantForOn {Param : Type} {Digest : Param → Type}
    [∀ d, DecidableEq (Digest d)] (encParam : Param ↪ List Bool) (setup : ℕ → PMF Param)
    (H : (d : Param) → List Bool → Digest d) (valid : ℕ → Param → List Bool → Bool) : Prop :=
  Cslib.Crypto.CollisionResistantForOn encParam setup H valid

/-- Canonical keyed collision-resistant hash family (`Cslib.Crypto.HashFamily`,
Definitions 2 and 4, `main.tex:154-168`). -/
public abbrev HashFamily := Cslib.Crypto.HashFamily

/-- Upstream recall (`Cslib.Crypto.HashFamily.oneWay_keyDigest`): every collision-resistant
hash family yields a one-way function (`main.tex:253`). -/
public theorem hashFamily_oneWay_keyDigest {H : List Bool → List Bool → List Bool}
    (hH : HashFamily H) : OneWay (CollisionResistantToOneWay.keyDigest H) :=
  hH.oneWay_keyDigest

/-! ### Definition 5: Discrete Logarithm Problem (`main.tex:172-174`) -/

/-- Algebraic discrete-logarithm relation in a multiplicative monoid/group (Definition 5,
`main.tex:172-174`): `x : ℕ` is a discrete logarithm of `b` to base `a` when `a ^ x = b`. -/
public abbrev IsDiscreteLog {G : Type*} [Monoid G] (a b : G) (x : ℕ) : Prop :=
  a ^ x = b

/-- Canonical uniform PPT discrete-logarithm assumption over a prime-order group family
(`Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog`, Definition 5, `main.tex:172-174`). -/
public abbrev PrimeOrderDiscreteLog := Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog

/-- Discrete-logarithm experiment over an arbitrary finite `CyclicGroupFamily` (not necessarily
of prime order, covering `(ZMod p)ˣ` of order `2q = p - 1` in Definition 7): draw group
parameters `d ← setup n` and a uniform exponent `α : ZMod (F.order d)`, give the adversary
`(d, encode d (α • generator d))`, and accept when the binary output equals `α` modulo
`F.order d`. -/
public noncomputable def cyclicDiscreteLogGame (F : CyclicGroupFamily)
    (setup : ℕ → PMF F.Desc)
    (adversary : ℕ → F.Desc × List Bool → ProbComp (List Bool)) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.uniformOfFintype (ZMod (F.order d))
  let guess ← ProbComp.eval (adversary n (d, F.encode d (α • F.generator d)))
  return decide ((ofBits guess : ZMod (F.order d)) = α)

/-- Expansion of `cyclicDiscreteLogGame` into explicit `PMF.bind` / `PMF.pure` stages. -/
public theorem cyclicDiscreteLogGame_eq_bind (F : CyclicGroupFamily)
    (setup : ℕ → PMF F.Desc)
    (adversary : ℕ → F.Desc × List Bool → ProbComp (List Bool)) (n : ℕ) :
    cyclicDiscreteLogGame F setup adversary n =
      (setup n).bind fun d ↦
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α ↦
          (ProbComp.eval (adversary n (d, F.encode d (α • F.generator d)))).bind fun guess ↦
            PMF.pure (decide ((ofBits guess : ZMod (F.order d)) = α)) := by
  dsimp only [cyclicDiscreteLogGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]

/-- Uniform strict PPT discrete-logarithm assumption over a `CyclicGroupFamily`
(Definition 5, `main.tex:172-174`). -/
public abbrev CyclicDiscreteLog (F : CyclicGroupFamily) (setup : ℕ → PMF F.Desc) : Prop :=
  ∀ adversary : ℕ → F.Desc × List Bool → ProbComp (List Bool),
    IsPPTOn (encPair encUnary (encPair F.encDesc encBits)) encBits
      (fun input ↦ adversary input.1 input.2) →
    Negligible fun n ↦ Game.succProbability (cyclicDiscreteLogGame F setup adversary n)

/-- On a `PrimeOrderGroupFamily`, `cyclicDiscreteLogGame` agrees with `F.discreteLogGame`. -/
public theorem cyclicDiscreteLogGame_toCyclicGroupFamily (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc)
    (adversary : ℕ → F.Desc × List Bool → ProbComp (List Bool)) (n : ℕ) :
    cyclicDiscreteLogGame F.toCyclicGroupFamily setup adversary n =
      F.discreteLogGame setup adversary n := by
  rfl

/-- On a `PrimeOrderGroupFamily`, `CyclicDiscreteLog` agrees with `PrimeOrderDiscreteLog`. -/
public theorem cyclicDiscreteLog_toCyclicGroupFamily_iff (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) :
    CyclicDiscreteLog F.toCyclicGroupFamily setup ↔ F.DiscreteLog setup := by
  rfl

/-- Under `CyclicDiscreteLog F setup`, the trivial PPT adversary that always guesses `0` succeeds
with probability `𝔼_{d ← setup n}[1 / F.order d]`, so that expectation is automatically
negligible. -/
public theorem CyclicDiscreteLog.expected_inv_order_negligible {F : CyclicGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : CyclicDiscreteLog F setup) :
    Negligible fun n ↦
      ((setup n).bind fun d ↦
        (PMF.uniformOfFintype (ZMod (F.order d))).map fun α ↦ decide ((0 : ZMod (F.order d)) = α))
      true |>.toNNReal := by
  let zeroAdv : ℕ → F.Desc × List Bool → ProbComp (List Bool) := fun _ _ ↦ pure []
  have hPPT : IsPPTOn (encPair encUnary (encPair F.encDesc encBits)) encBits
      (fun input ↦ zeroAdv input.1 input.2) :=
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  have hneg := hDL zeroAdv hPPT
  refine hneg.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
  dsimp only [Game.succProbability, cyclicDiscreteLogGame, zeroAdv,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  have hnil : ofBits [] = 0 := rfl
  simp only [ProbComp.eval_pure, PMF.pure_bind, hnil, Nat.cast_zero, PMF.map, Function.comp_def]

/-- Evaluating the uniform probability of hitting `0 : ZMod q` yields `(q : ℝ≥0∞)⁻¹`. -/
public theorem uniform_zmod_eq_zero_prob (q : ℕ) [NeZero q] :
    ((PMF.uniformOfFintype (ZMod q)).map fun α ↦ decide ((0 : ZMod q) = α)) true =
      (q : ℝ≥0∞)⁻¹ := by
  rw [PMF.map_apply]
  rw [tsum_eq_single (0 : ZMod q)]
  · simp [PMF.uniformOfFintype_apply, ZMod.card]
  · intro x hx
    simp [hx.symm]

/-- Under `CyclicDiscreteLog F setup`, the expected reciprocal group order
`∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹` is negligible. -/
public theorem CyclicDiscreteLog.tsum_inv_order_negligible {F : CyclicGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : CyclicDiscreteLog F setup) :
    Negligible fun n ↦
      (∑' d : F.Desc, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  refine (hDL.expected_inv_order_negligible).congr' (Filter.Eventually.of_forall fun n ↦ ?_)
  dsimp only
  congr 1
  rw [PMF.bind_apply]
  refine tsum_congr fun d ↦ ?_
  rw [uniform_zmod_eq_zero_prob (F.order d)]

/-! ### Definition 6: Commutative hashes and non-collision-resistance (`main.tex:185-189`) -/

/-- A function `h : (Fin n → X) → Y` is a commutative hash function if its value is invariant
under every permutation `σ : Equiv.Perm (Fin n)` of its `n` inputs
(Definition 6, `main.tex:185-187`; note `Y` may itself be a product `Fin n → Z` or a single
digest type). -/
public abbrev IsCommutativeHash {X Y : Type*} {n : ℕ} (h : (Fin n → X) → Y) : Prop :=
  ∀ (x : Fin n → X) (σ : Equiv.Perm (Fin n)), h (x ∘ σ) = h x

/-- **Algebraic non-collision-resistance of commutative hashes** (Section 3 remark,
`main.tex:189`): for `n ≥ 2` over any nontrivial input type `X`, every commutative hash function
admits two distinct inputs (related by swapping the first two coordinates) with the same hash
value. (Note: distinctness requires the swapped coordinates to differ, so `Nontrivial X` and
`2 ≤ n` are the exact sharp hypotheses.) -/
public theorem isCommutativeHash_exists_collision {X Y : Type*} {n : ℕ}
    (hn : 2 ≤ n) [Nontrivial X] {h : (Fin n → X) → Y} (hcomm : IsCommutativeHash h) :
    ∃ x₁ x₂ : Fin n → X, x₁ ≠ x₂ ∧ h x₁ = h x₂ := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let x₁ : Fin n → X := fun i ↦ if i = i₀ then a else b
  let σ : Equiv.Perm (Fin n) := Equiv.swap i₀ i₁
  refine ⟨x₁, x₁ ∘ σ, ?_, (hcomm x₁ σ).symm⟩
  intro heq
  have h0 : x₁ i₀ = (x₁ ∘ σ) i₀ := congrFun heq i₀
  have hi₀₁ : i₁ ≠ i₀ := by
    intro h'
    have := congrArg Fin.val h'
    simp [i₀, i₁] at this
  simp only [Function.comp_apply, σ, Equiv.swap_apply_left, x₁, ite_true, hi₀₁, ite_false] at h0
  exact hab h0

/-- **Computational non-collision-resistance via a deterministic poly-time colliding pair**
(Section 3 remark, `main.tex:189`): if a deterministic polynomial-time algorithm outputs, for
every public parameter `d` in the support of `setup n`, two distinct valid inputs with equal
digest (as occurs for any commutative hash function with an efficiently constructible
non-symmetric valid input), then `H` is not `CollisionResistantForOn`. -/
public theorem not_collisionResistantForOn_of_polyTime_collision
    {Param : Type} {Digest : Param → Type} [∀ d, DecidableEq (Digest d)]
    {encParam : Param ↪ List Bool} {setup : ℕ → PMF Param}
    {H : (d : Param) → List Bool → Digest d}
    {valid : ℕ → Param → List Bool → Bool}
    (pairGen : ℕ × Param → List Bool × List Bool)
    (hpoly : ComputableInPolyTime pairGen (encPair encUnary encParam) (encPair encBits encBits))
    (hcoll : ∀ n, ∀ d ∈ (setup n).support,
      valid n d (pairGen (n, d)).1 = true ∧
      valid n d (pairGen (n, d)).2 = true ∧
      (pairGen (n, d)).1 ≠ (pairGen (n, d)).2 ∧
      H d (pairGen (n, d)).1 = H d (pairGen (n, d)).2) :
    ¬ CollisionResistantForOn encParam setup H valid := by
  let adv : CollisionFinderFor Param := fun n d ↦ pure (pairGen (n, d))
  refine not_collisionResistantForOn_of_le_succProbability one_ne_zero adv hpoly.isPPTOn fun n ↦ ?_
  have htrue : collisionGameFor setup H valid adv n true = 1 := by
    dsimp only [collisionGameFor, Game.withSetup, collisionExperiment, adv]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    have hcongr :
        ((setup n).bind fun d ↦
          PMF.pure (isCollisionFor H valid n d (pairGen (n, d)).1 (pairGen (n, d)).2)) =
        (setup n).bind fun _ ↦ PMF.pure true := by
      refine PMF.bind_congr_on_support (setup n) _ _ fun d hd ↦ ?_
      rw [isCollisionFor_eq_true_iff.mpr (hcoll n d hd)]
    rw [hcongr, PMF.bind_const, PMF.pure_apply_self]
  rw [Game.succProbability, htrue, ENNReal.toNNReal_one]

end Papers.arxiv_2311_17498
