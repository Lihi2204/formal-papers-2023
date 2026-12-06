module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srinivasan Arunachalam, Joao F. Doriguello,
   Rahul Jain, "A note on the partition bound for one-way classical communication complexity",
   arXiv:2302.10431v1, https://arxiv.org/abs/2302.10431v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for the One-Way Partition Bound

This module defines the objects of Section 2 of `arXiv:2302.10431v1` (`main.tex:184-218`), together
with their generalization to arbitrary multi-output relations `R : X → Y → Z → Prop`:

* Partial two-party functions `f : X → Y → Option Z` and general relations
  `R : X → Y → Z → Prop` (`R ⊆ X × Y × Z`) on finite input/output alphabets.
* One-way deterministic and public-coin randomized communication protocols (both with arbitrary
  finite message alphabets `Fin M` of logarithmic cost `log₂ M` and with fixed-length bitstrings
  `Cslib.BitString c` of integer bit cost `c`), together with their worst-case error and
  communication complexities (`oneWayCommComplexity`, `oneWayBitComplexity`, and their `*Rel`
  counterparts).
* One-way zero-communication protocols with abort (`DetZeroCommProtocol`), uniform non-abort
  efficiency `HasUniformEfficiency`, conditional error (`condErrorProb`, `condErrorProbRel`), and
  optimal efficiency (`oneWayEfficiency`, `oneWayEfficiencyRel`).
* The primal and dual linear programs (`PrimalSolution`, `DualSolution`) defining the one-way
  `ε`-partition bound (`oneWayPartitionBound`, `oneWayPartitionBoundRel`) and its dual optimum
  (`oneWayPartitionDual`, `oneWayPartitionDualRel`).
-/

public section

namespace Papers.arxiv_2302_10431

open Cslib Cslib.Probability

/-! ### One-way communication protocols -/

/-- A deterministic one-way communication protocol between Alice (holding `x : X`) and Bob
(holding `y : Y`) in which Alice sends a message from a finite alphabet `Fin M` and Bob outputs an
element of `Z`. -/
@[ext]
structure DetOneWayProtocol (X Y Z : Type*) (M : ℕ) where
  /-- Alice's message function into `Fin M`. -/
  send : X → Fin M
  /-- Bob's output function upon receiving Alice's message and his input `y`. -/
  output : Fin M → Y → Z

namespace DetOneWayProtocol

variable {X Y Z : Type*} {M : ℕ}

/-- The output of a deterministic one-way protocol on inputs `x` and `y`. -/
@[expose] def run (p : DetOneWayProtocol X Y Z M) (x : X) (y : Y) : Z :=
  p.output (p.send x) y

@[simp] theorem run_mk (s : X → Fin M) (o : Fin M → Y → Z) (x : X) (y : Y) :
    (DetOneWayProtocol.mk s o).run x y = o (s x) y := rfl

/-- Equivalence between `DetOneWayProtocol X Y Z M` and its pair of component functions. -/
def toProdEquiv (X Y Z : Type*) (M : ℕ) :
    DetOneWayProtocol X Y Z M ≃ (X → Fin M) × (Fin M → Y → Z) where
  toFun p := (p.send, p.output)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFinite [Finite X] [Finite Y] [Finite Z] : Finite (DetOneWayProtocol X Y Z M) :=
  Finite.of_equiv _ (toProdEquiv X Y Z M).symm

end DetOneWayProtocol

/-- A public-coin one-way communication protocol with message alphabet `Fin M`, represented as a
discrete probability distribution over deterministic one-way protocols. -/
abbrev PublicCoinOneWay (X Y Z : Type*) (M : ℕ) : Type _ :=
  PMF (DetOneWayProtocol X Y Z M)

/-- The error probability `Pr[P(x, y) ≠ z]` of a public-coin one-way protocol `μ` on `(x, y)`
against target output `z`. -/
noncomputable def oneWayErrorProb {X Y Z : Type*} {M : ℕ} (μ : PublicCoinOneWay X Y Z M)
    (x : X) (y : Y) (z : Z) : ℝ :=
  (μ.toOuterMeasure {p | p.run x y ≠ z}).toReal

/-- Formula for `oneWayErrorProb` in terms of `PMF.toOuterMeasure`. -/
theorem oneWayErrorProb_eq {X Y Z : Type*} {M : ℕ} (μ : PublicCoinOneWay X Y Z M)
    (x : X) (y : Y) (z : Z) :
    oneWayErrorProb μ x y z = (μ.toOuterMeasure {p | p.run x y ≠ z}).toReal := by rfl

/-- A public-coin one-way protocol `μ` solves partial function `f : X → Y → Option Z` with
worst-case error at most `ε` on the domain `f⁻¹` where `f` is defined. -/
def OneWaySolves {X Y Z : Type*} {M : ℕ} (μ : PublicCoinOneWay X Y Z M) (ε : ℝ)
    (f : X → Y → Option Z) : Prop :=
  ∀ x y z, f x y = some z → oneWayErrorProb μ x y z ≤ ε

/-- Characterization of `OneWaySolves`. -/
theorem oneWaySolves_iff {X Y Z : Type*} {M : ℕ} {μ : PublicCoinOneWay X Y Z M} {ε : ℝ}
    {f : X → Y → Option Z} :
    OneWaySolves μ ε f ↔ ∀ x y z, f x y = some z → oneWayErrorProb μ x y z ≤ ε := by rfl

/-- The minimum positive message-alphabet size `M` of a public-coin one-way protocol solving `f`
with worst-case error at most `ε`. -/
noncomputable def oneWayMinMessages {X Y Z : Type*} (ε : ℝ) (f : X → Y → Option Z) : ℕ :=
  sInf {M : ℕ | 0 < M ∧ ∃ μ : PublicCoinOneWay X Y Z M, OneWaySolves μ ε f}

/-- The one-way public-coin randomized communication complexity `R^1_ε(f)`, measured as `log₂ M`
for the minimum message-alphabet size `M` achieving worst-case error at most `ε`. -/
noncomputable def oneWayCommComplexity {X Y Z : Type*} (ε : ℝ) (f : X → Y → Option Z) : ℝ :=
  Real.logb 2 (oneWayMinMessages ε f : ℝ)

/-- Formula for `oneWayCommComplexity` as `log₂` of `oneWayMinMessages`. -/
theorem oneWayCommComplexity_eq_logb {X Y Z : Type*} (ε : ℝ) (f : X → Y → Option Z) :
    oneWayCommComplexity ε f = Real.logb 2 (oneWayMinMessages ε f : ℝ) := by rfl

/-! ### Fixed-length bitstring one-way protocols -/

/-- A deterministic one-way communication protocol in which Alice sends a fixed-length bitstring
of `c` bits (`Cslib.BitString c`) and Bob outputs an element of `Z`. -/
@[ext]
structure DetOneWayBitProtocol (X Y Z : Type*) (c : ℕ) where
  /-- Alice's `c`-bit message function. -/
  send : X → BitString c
  /-- Bob's output function upon receiving Alice's `c`-bit message and his input `y`. -/
  output : BitString c → Y → Z

namespace DetOneWayBitProtocol

variable {X Y Z : Type*} {c : ℕ}

/-- The output of a deterministic one-way bitstring protocol on inputs `x` and `y`. -/
@[expose] def run (p : DetOneWayBitProtocol X Y Z c) (x : X) (y : Y) : Z :=
  p.output (p.send x) y

/-- Equivalence between `c`-bit one-way protocols and `2^c`-message one-way protocols. -/
noncomputable def equivMsg (X Y Z : Type*) (c : ℕ) :
    DetOneWayBitProtocol X Y Z c ≃ DetOneWayProtocol X Y Z (2 ^ c) :=
  let e : BitString c ≃ Fin (2 ^ c) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])
  { toFun p := ⟨fun x => e (p.send x), fun m y => p.output (e.symm m) y⟩
    invFun p := ⟨fun x => e.symm (p.send x), fun m y => p.output (e m) y⟩
    left_inv p := by
      apply DetOneWayBitProtocol.ext
      · funext x
        exact e.symm_apply_apply (p.send x)
      · funext m y
        exact congrArg (fun m' => p.output m' y) (e.symm_apply_apply m)
    right_inv p := by
      apply DetOneWayProtocol.ext
      · funext x
        exact e.apply_symm_apply (p.send x)
      · funext m y
        exact congrArg (fun m' => p.output m' y) (e.apply_symm_apply m) }

@[simp] theorem run_equivMsg (p : DetOneWayBitProtocol X Y Z c) (x : X) (y : Y) :
    (equivMsg X Y Z c p).run x y = p.run x y := by
  cases p
  simp [equivMsg, DetOneWayProtocol.run, DetOneWayBitProtocol.run]

@[simp] theorem run_equivMsg_symm (p : DetOneWayProtocol X Y Z (2 ^ c)) (x : X) (y : Y) :
    ((equivMsg X Y Z c).symm p).run x y = p.run x y := by
  cases p
  simp [equivMsg, DetOneWayProtocol.run, DetOneWayBitProtocol.run]

instance instFinite [Finite X] [Finite Y] [Finite Z] : Finite (DetOneWayBitProtocol X Y Z c) :=
  Finite.of_equiv _ (equivMsg X Y Z c).symm

end DetOneWayBitProtocol

/-- A public-coin one-way bitstring protocol with communication length `c` bits. -/
abbrev PublicCoinOneWayBit (X Y Z : Type*) (c : ℕ) : Type _ :=
  PMF (DetOneWayBitProtocol X Y Z c)

/-- The error probability `Pr[P(x, y) ≠ z]` of a `c`-bit public-coin one-way protocol. -/
noncomputable def oneWayBitErrorProb {X Y Z : Type*} {c : ℕ} (μ : PublicCoinOneWayBit X Y Z c)
    (x : X) (y : Y) (z : Z) : ℝ :=
  (μ.toOuterMeasure {p | p.run x y ≠ z}).toReal

/-- A `c`-bit public-coin one-way protocol solves `f` with worst-case error at most `ε`. -/
def OneWayBitSolves {X Y Z : Type*} {c : ℕ} (μ : PublicCoinOneWayBit X Y Z c) (ε : ℝ)
    (f : X → Y → Option Z) : Prop :=
  ∀ x y z, f x y = some z → oneWayBitErrorProb μ x y z ≤ ε

/-- The integer bit-length one-way public-coin communication complexity: the minimum `c : ℕ`
such that some `c`-bit public-coin one-way protocol solves `f` with worst-case error at most `ε`.
-/
noncomputable def oneWayBitComplexity {X Y Z : Type*} (ε : ℝ) (f : X → Y → Option Z) : ℕ :=
  sInf {c : ℕ | ∃ μ : PublicCoinOneWayBit X Y Z c, OneWayBitSolves μ ε f}

/-! ### Basic properties of one-way protocols -/

section OneWayBasic

variable {X Y Z : Type*}

theorem oneWayErrorProb_nonneg {M : ℕ} (μ : PublicCoinOneWay X Y Z M) (x : X) (y : Y) (z : Z) :
    0 ≤ oneWayErrorProb μ x y z :=
  ENNReal.toReal_nonneg

theorem oneWayErrorProb_le_one {M : ℕ} (μ : PublicCoinOneWay X Y Z M) (x : X) (y : Y) (z : Z) :
    oneWayErrorProb μ x y z ≤ 1 :=
  Cslib.Probability.PMF.toOuterMeasure_toReal_le_one μ _

/-- Embedding a `Fin M` protocol into a larger message alphabet `Fin N` (`M ≤ N`) preserves
the worst-case error bound. -/
theorem exists_oneWaySolves_of_le {M N : ℕ} (hMN : M ≤ N) {ε : ℝ} {f : X → Y → Option Z}
    (hM : 0 < M) (μ : PublicCoinOneWay X Y Z M) (hμ : OneWaySolves μ ε f) :
    ∃ ν : PublicCoinOneWay X Y Z N, OneWaySolves ν ε f := by
  let embed : DetOneWayProtocol X Y Z M → DetOneWayProtocol X Y Z N := fun p =>
    { send := fun x => Fin.castLE hMN (p.send x)
      output := fun m y =>
        if h : m.val < M then p.output ⟨m.val, h⟩ y else p.output ⟨0, hM⟩ y }
  refine ⟨μ.map embed, fun x y z hxyz => ?_⟩
  have hrun : ∀ p : DetOneWayProtocol X Y Z M, (embed p).run x y = p.run x y := fun p => by
    simp [embed, DetOneWayProtocol.run, (p.send x).isLt]
  have hpre : embed ⁻¹' {q | q.run x y ≠ z} = {p | p.run x y ≠ z} := by
    ext p
    simp [hrun p]
  have herr : oneWayErrorProb (μ.map embed) x y z = oneWayErrorProb μ x y z := by
    rw [oneWayErrorProb, oneWayErrorProb, PMF.toOuterMeasure_map_apply, hpre]
  rw [herr]
  exact hμ x y z hxyz

/-- Existence of a `c`-bit protocol solving `f` with error `ε` is equivalent to existence of a
`2 ^ c`-message protocol solving `f` with error `ε`. -/
theorem exists_oneWayBitSolves_iff {c : ℕ} {ε : ℝ} {f : X → Y → Option Z} :
    (∃ μ : PublicCoinOneWayBit X Y Z c, OneWayBitSolves μ ε f) ↔
      ∃ ν : PublicCoinOneWay X Y Z (2 ^ c), OneWaySolves ν ε f := by
  constructor
  · rintro ⟨μ, hμ⟩
    refine ⟨μ.map (DetOneWayBitProtocol.equivMsg X Y Z c), fun x y z hxyz => ?_⟩
    rw [oneWayErrorProb, PMF.toOuterMeasure_map_apply]
    have hpre : (DetOneWayBitProtocol.equivMsg X Y Z c) ⁻¹' {q | q.run x y ≠ z} =
        {p | p.run x y ≠ z} := by
      ext p
      simp
    rw [hpre]
    exact hμ x y z hxyz
  · rintro ⟨ν, hν⟩
    refine ⟨ν.map (DetOneWayBitProtocol.equivMsg X Y Z c).symm, fun x y z hxyz => ?_⟩
    rw [oneWayBitErrorProb, PMF.toOuterMeasure_map_apply]
    have hpre : (DetOneWayBitProtocol.equivMsg X Y Z c).symm ⁻¹' {q | q.run x y ≠ z} =
        {p | p.run x y ≠ z} := by
      ext p
      simp
    rw [hpre]
    exact hν x y z hxyz

/-- On finite input/output types with nonempty `Z`, the trivial protocol where Alice sends her
entire input solves `f` with zero error using `|X|` messages. -/
theorem exists_oneWaySolves_card [Fintype X] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Option Z) :
    ∃ μ : PublicCoinOneWay X Y Z (Fintype.card X), OneWaySolves μ ε f := by
  classical
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let z₀ : Z := Classical.arbitrary Z
  let p : DetOneWayProtocol X Y Z (Fintype.card X) :=
    { send := fun x => e x
      output := fun m y => (f (e.symm m) y).getD z₀ }
  refine ⟨PMF.pure p, fun x y z hxyz => ?_⟩
  have hrun : p.run x y = z := by
    simp [p, DetOneWayProtocol.run, hxyz]
  have h0 : oneWayErrorProb (PMF.pure p) x y z = 0 := by
    rw [oneWayErrorProb, PMF.toOuterMeasure_pure_apply]
    simp [hrun]
  linarith

/-- On finite nonempty types with `0 ≤ ε`, the feasible message-count set is nonempty, so
`oneWayMinMessages ε f` is positive and attained. -/
theorem oneWayMinMessages_spec [Finite X] [Nonempty X] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Option Z) :
    0 < oneWayMinMessages ε f ∧
      ∃ μ : PublicCoinOneWay X Y Z (oneWayMinMessages ε f), OneWaySolves μ ε f := by
  let := Fintype.ofFinite X
  have hne : {M : ℕ | 0 < M ∧ ∃ μ : PublicCoinOneWay X Y Z M, OneWaySolves μ ε f}.Nonempty :=
    ⟨Fintype.card X, Fintype.card_pos, exists_oneWaySolves_card hε f⟩
  exact Nat.sInf_mem hne

/-- Any feasible positive message count upper-bounds `oneWayMinMessages ε f`. -/
theorem oneWayMinMessages_le {M : ℕ} (hM : 0 < M) {ε : ℝ} {f : X → Y → Option Z}
    (μ : PublicCoinOneWay X Y Z M) (hμ : OneWaySolves μ ε f) :
    oneWayMinMessages ε f ≤ M :=
  Nat.sInf_le ⟨hM, μ, hμ⟩

/-- Exact relationship between bit-length complexity and message-count complexity:
`oneWayBitComplexity ε f = Nat.clog 2 (oneWayMinMessages ε f)`. -/
theorem oneWayBitComplexity_eq_clog [Finite X] [Nonempty X] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Option Z) :
    oneWayBitComplexity ε f = Nat.clog 2 (oneWayMinMessages ε f) := by
  obtain ⟨hpos, μ₀, hμ₀⟩ := oneWayMinMessages_spec hε f
  apply le_antisymm
  · apply Nat.sInf_le
    rw [Set.mem_ofPred_eq, exists_oneWayBitSolves_iff]
    exact exists_oneWaySolves_of_le (Nat.le_pow_clog (by decide) _) hpos μ₀ hμ₀
  · have hne : {c : ℕ | ∃ μ : PublicCoinOneWayBit X Y Z c, OneWayBitSolves μ ε f}.Nonempty := by
      refine ⟨Nat.clog 2 (oneWayMinMessages ε f), ?_⟩
      rw [Set.mem_ofPred_eq, exists_oneWayBitSolves_iff]
      exact exists_oneWaySolves_of_le (Nat.le_pow_clog (by decide) _) hpos μ₀ hμ₀
    obtain ⟨μ, hμ⟩ := Nat.sInf_mem hne
    obtain ⟨ν, hν⟩ := exists_oneWayBitSolves_iff.mp ⟨μ, hμ⟩
    have hle : oneWayMinMessages ε f ≤ 2 ^ oneWayBitComplexity ε f :=
      oneWayMinMessages_le (by positivity) ν hν
    exact (Nat.clog_le_iff_le_pow (by decide)).mpr hle

/-- Real-valued ceiling identity linking `oneWayBitComplexity` and `oneWayCommComplexity`:
`oneWayBitComplexity ε f = ⌈oneWayCommComplexity ε f⌉` as integers. -/
theorem oneWayBitComplexity_eq_ceil_comm [Finite X] [Nonempty X] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Option Z) :
    (oneWayBitComplexity ε f : ℤ) = ⌈oneWayCommComplexity ε f⌉ := by
  rw [oneWayBitComplexity_eq_clog hε f, oneWayCommComplexity]
  set M := oneWayMinMessages ε f
  have hMpos : 0 < M := (oneWayMinMessages_spec hε f).1
  have hMreal : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  have h2pos : (1 : ℝ) < 2 := by norm_num
  have hle : Real.logb 2 (M : ℝ) ≤ (Nat.clog 2 M : ℤ) := by
    rw [Real.logb_le_iff_le_rpow h2pos hMreal]
    norm_cast
    exact Nat.le_pow_clog (by decide) M
  symm
  rw [Int.ceil_eq_iff]
  refine ⟨?_, hle⟩
  by_cases h0 : Nat.clog 2 M = 0
  · rw [h0]
    have hM1 : M ≤ 1 := by
      have := (Nat.clog_le_iff_le_pow (b := 2) (by decide) (x := M) (y := 0)).mp (by omega)
      simpa using this
    have hMeq : M = 1 := by omega
    simp [hMeq]
  · have h1 : 1 ≤ Nat.clog 2 M := Nat.one_le_iff_ne_zero.mpr h0
    have hlt : 2 ^ (Nat.clog 2 M - 1) < M := by
      by_contra hge
      push Not at hge
      have := (Nat.clog_le_iff_le_pow (b := 2) (by decide)).mpr hge
      omega
    have hsub : ((Nat.clog 2 M : ℤ) - 1 : ℝ) = ((Nat.clog 2 M - 1 : ℕ) : ℝ) := by
      rw [Int.cast_natCast, Nat.cast_sub h1, Nat.cast_one]
    rw [hsub, Real.lt_logb_iff_rpow_lt h2pos hMreal]
    exact_mod_cast hlt

end OneWayBasic

/-! ### One-way zero-communication protocols with abort -/

/-- A deterministic one-way zero-communication protocol with abort: Alice decides whether not to
abort (`accept x = true` represents `⊢`, `false` represents `⊥`) and Bob independently outputs
`output y : Z`. -/
@[ext]
structure DetZeroCommProtocol (X Y Z : Type*) where
  /-- Alice's non-abort indicator (`true` = do not abort, `false` = abort). -/
  accept : X → Bool
  /-- Bob's output function on his input `y`. -/
  output : Y → Z

namespace DetZeroCommProtocol

variable {X Y Z : Type*}

/-- Equivalence between `DetZeroCommProtocol X Y Z` and `(X → Bool) × (Y → Z)`. -/
def toProdEquiv (X Y Z : Type*) :
    DetZeroCommProtocol X Y Z ≃ (X → Bool) × (Y → Z) where
  toFun p := (p.accept, p.output)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFinite [Finite X] [Finite Y] [Finite Z] : Finite (DetZeroCommProtocol X Y Z) :=
  Finite.of_equiv _ (toProdEquiv X Y Z).symm

end DetZeroCommProtocol

/-- A public-coin one-way zero-communication protocol with abort, represented as a discrete
probability distribution over deterministic zero-communication protocols. -/
abbrev PublicCoinZeroComm (X Y Z : Type*) : Type _ :=
  PMF (DetZeroCommProtocol X Y Z)

/-- The non-abort probability `Pr[P^⊥(x, y) ≠ ⊥] = Pr[z_a(x, R) ≠ ⊥]` on Alice's input `x`. -/
noncomputable def nonAbortProb {X Y Z : Type*} (μ : PublicCoinZeroComm X Y Z) (x : X) : ℝ :=
  (μ.toOuterMeasure {p | p.accept x = true}).toReal

/-- Formula for `nonAbortProb` in terms of `PMF.toOuterMeasure`. -/
theorem nonAbortProb_eq {X Y Z : Type*} (μ : PublicCoinZeroComm X Y Z) (x : X) :
    nonAbortProb μ x = (μ.toOuterMeasure {p | p.accept x = true}).toReal := by rfl

/-- A public-coin zero-communication protocol has uniform positive non-abort efficiency `η`
when `Pr[P^⊥(x, y) ≠ ⊥] = η > 0` for every input `x : X`. -/
structure HasUniformEfficiency {X Y Z : Type*} (μ : PublicCoinZeroComm X Y Z) (η : ℝ) : Prop where
  /-- The uniform non-abort probability is strictly positive. -/
  pos : 0 < η
  /-- Every input `x : X` has the same non-abort probability `η`. -/
  eq : ∀ x : X, nonAbortProb μ x = η

/-- The conditional error probability `Pr[P^⊥(x, y) ≠ z | P^⊥(x, y) ≠ ⊥]` of a zero-communication
protocol `μ` on `(x, y)` against target output `z`. -/
noncomputable def condErrorProb {X Y Z : Type*} (μ : PublicCoinZeroComm X Y Z)
    (x : X) (y : Y) (z : Z) : ℝ :=
  (μ.toOuterMeasure {p | p.accept x = true ∧ p.output y ≠ z}).toReal / nonAbortProb μ x

/-- Formula for `condErrorProb` as conditional outer measure ratio. -/
theorem condErrorProb_eq {X Y Z : Type*} (μ : PublicCoinZeroComm X Y Z)
    (x : X) (y : Y) (z : Z) :
    condErrorProb μ x y z =
      (μ.toOuterMeasure {p | p.accept x = true ∧ p.output y ≠ z}).toReal / nonAbortProb μ x := by
  rfl

/-- A public-coin zero-communication protocol solves `f` with conditional worst-case error at
most `ε` on `f⁻¹`. -/
def ZeroCommSolves {X Y Z : Type*} (μ : PublicCoinZeroComm X Y Z) (ε : ℝ)
    (f : X → Y → Option Z) : Prop :=
  ∀ x y z, f x y = some z → condErrorProb μ x y z ≤ ε

/-- Characterization of `ZeroCommSolves`. -/
theorem zeroCommSolves_iff {X Y Z : Type*} {μ : PublicCoinZeroComm X Y Z} {ε : ℝ}
    {f : X → Y → Option Z} :
    ZeroCommSolves μ ε f ↔ ∀ x y z, f x y = some z → condErrorProb μ x y z ≤ ε := by rfl

/-- The one-way zero-communication efficiency `eff^1_ε(f)`: the supremum (proved attained in
`Efficiency.lean`) of uniform non-abort probabilities `η` over all public-coin zero-communication
protocols solving `f` with worst-case conditional error at most `ε`. -/
noncomputable def oneWayEfficiency {X Y Z : Type*} (ε : ℝ) (f : X → Y → Option Z) : ℝ :=
  sSup {η : ℝ | ∃ μ : PublicCoinZeroComm X Y Z, HasUniformEfficiency μ η ∧ ZeroCommSolves μ ε f}

/-- Formula for `oneWayEfficiency` as a supremum. -/
theorem oneWayEfficiency_eq_sSup {X Y Z : Type*} (ε : ℝ) (f : X → Y → Option Z) :
    oneWayEfficiency ε f =
      sSup {η : ℝ | ∃ μ : PublicCoinZeroComm X Y Z,
        HasUniformEfficiency μ η ∧ ZeroCommSolves μ ε f} := by rfl

theorem nonAbortProb_nonneg {X Y Z : Type*} (μ : PublicCoinZeroComm X Y Z) (x : X) :
    0 ≤ nonAbortProb μ x :=
  ENNReal.toReal_nonneg

theorem nonAbortProb_le_one {X Y Z : Type*} (μ : PublicCoinZeroComm X Y Z) (x : X) :
    nonAbortProb μ x ≤ 1 :=
  Cslib.Probability.PMF.toOuterMeasure_toReal_le_one μ _

theorem HasUniformEfficiency.le_one {X Y Z : Type*} [Nonempty X]
    {μ : PublicCoinZeroComm X Y Z} {η : ℝ} (h : HasUniformEfficiency μ η) : η ≤ 1 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rw [← h.eq x₀]
  exact nonAbortProb_le_one μ x₀

/-! ### Primal and dual linear programs for the one-way partition bound -/

/-- A primal variable assignment `(w_A, w_{A, y, z})` for the one-way partition bound linear
program (`main.tex:199-205`). -/
@[ext]
structure PrimalSolution (X Y Z : Type*) where
  /-- Weight `w_A` assigned to each subset `A ⊆ X`. -/
  wSet : Finset X → ℝ
  /-- Weight `w_{A, y, z}` assigned to `(A, y, z)`. -/
  wOut : Finset X → Y → Z → ℝ

namespace PrimalSolution

variable {X Y Z : Type*}

/-- Primal objective `∑_{A ⊆ X} w_A`. -/
def obj [Fintype X] (s : PrimalSolution X Y Z) : ℝ :=
  ∑ A : Finset X, s.wSet A

/-- Formula for `PrimalSolution.obj` as a sum over subsets of `X`. -/
theorem obj_eq [Fintype X] (s : PrimalSolution X Y Z) :
    s.obj = ∑ A : Finset X, s.wSet A := by rfl

/-- Primal feasibility constraints (`main.tex:201-205`):
1. `∑_{A : x ∈ A} w_A = 1` for all `x ∈ X`,
2. `∑_{z ∈ Z} w_{A, y, z} = w_A` for all `A ⊆ X`, `y ∈ Y`,
3. `∑_{A : x ∈ A} w_{A, y, z} ≥ 1 - ε` for all `(x, y) ∈ f⁻¹` with `f(x, y) = z`,
4. `w_A ≥ 0` and `w_{A, y, z} ≥ 0`. -/
structure IsFeasible [Fintype X] [Fintype Z] (s : PrimalSolution X Y Z) (ε : ℝ)
    (f : X → Y → Option Z) : Prop where
  /-- Every `x ∈ X` has total covering weight `1`. -/
  cover : ∀ x : X, (let := Classical.decEq X; ∑ A : Finset X with x ∈ A, s.wSet A) = 1
  /-- For every `A ⊆ X` and `y ∈ Y`, the output weights sum to `w_A`. -/
  marginal : ∀ (A : Finset X) (y : Y), ∑ z : Z, s.wOut A y z = s.wSet A
  /-- For every `(x, y) ∈ f⁻¹` with `f(x, y) = z`, the correct weight is at least `1 - ε`. -/
  correct : ∀ (x : X) (y : Y) (z : Z), f x y = some z →
    1 - ε ≤ (let := Classical.decEq X; ∑ A : Finset X with x ∈ A, s.wOut A y z)
  /-- Subset weights are nonnegative. -/
  wSet_nonneg : ∀ A : Finset X, 0 ≤ s.wSet A
  /-- Output weights are nonnegative. -/
  wOut_nonneg : ∀ (A : Finset X) (y : Y) (z : Z), 0 ≤ s.wOut A y z

/-- Every feasible primal solution has objective at least `1` when `X` is nonempty. -/
theorem one_le_obj [Fintype X] [Fintype Z] [Nonempty X] {s : PrimalSolution X Y Z} {ε : ℝ}
    {f : X → Y → Option Z} (hs : s.IsFeasible ε f) : 1 ≤ s.obj := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have h1 : ∑ A : Finset X with x₀ ∈ A, s.wSet A = 1 := by
    convert hs.cover x₀
  calc (1 : ℝ) = ∑ A : Finset X with x₀ ∈ A, s.wSet A := h1.symm
    _ ≤ ∑ A : Finset X, s.wSet A :=
      Finset.sum_le_univ_sum_of_nonneg hs.wSet_nonneg
    _ = s.obj := rfl

/-- The singleton primal solution assigning weight `1` to every singleton `{x}` and `0` to all
other subsets. It is feasible for every `ε ≥ 0` and has objective `|X|`. -/
noncomputable def singleton [Nonempty Z] (f : X → Y → Option Z) : PrimalSolution X Y Z :=
  let := Classical.decEq X
  let := Classical.decEq Z
  let z₀ : Z := Classical.arbitrary Z
  { wSet := fun A => if A.card = 1 then 1 else 0
    wOut := fun A y z =>
      if h : A.card = 1 then
        let x := (Finset.card_eq_one.mp h).choose
        if (f x y).getD z₀ = z then 1 else 0
      else 0 }

theorem singleton_isFeasible [Fintype X] [Fintype Z] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Option Z) :
    (singleton f).IsFeasible ε f := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have hsum : (∑ A : Finset X with x ∈ A, (singleton f).wSet A) =
        (singleton f).wSet {x} := by
      refine Finset.sum_eq_single ({x} : Finset X) ?_ ?_
      · intro A hA hAne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
        by_cases hcard : A.card = 1
        · obtain ⟨x', rfl⟩ := Finset.card_eq_one.mp hcard
          rw [Finset.mem_singleton] at hA
          subst hA
          exact absurd rfl hAne
        · simp [singleton, hcard]
      · intro hx
        simp at hx
    rw [hsum]
    simp [singleton]
  · intro A y
    simp only [singleton]
    split_ifs with hcard
    · simp
    · simp
  · intro x y z hxyz
    have hsum : (∑ A : Finset X with x ∈ A, (singleton f).wOut A y z) =
        (singleton f).wOut {x} y z := by
      refine Finset.sum_eq_single ({x} : Finset X) ?_ ?_
      · intro A hA hAne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
        by_cases hcard : A.card = 1
        · obtain ⟨x', rfl⟩ := Finset.card_eq_one.mp hcard
          rw [Finset.mem_singleton] at hA
          subst hA
          exact absurd rfl hAne
        · simp [singleton, hcard]
      · intro hx
        simp at hx
    rw [hsum]
    have hcard : ({x} : Finset X).card = 1 := Finset.card_singleton x
    have hchoose : (Finset.card_eq_one.mp hcard).choose = x := by
      have hspec := (Finset.card_eq_one.mp hcard).choose_spec
      exact Finset.singleton_injective hspec.symm
    have hval : (singleton f).wOut {x} y z = 1 := by
      simp only [singleton, hcard, ↓reduceDIte, hchoose, hxyz, Option.getD_some, ↓reduceIte]
    linarith
  · intro A
    simp only [singleton]
    split_ifs <;> norm_num
  · intro A y z
    simp only [singleton]
    split_ifs <;> norm_num

end PrimalSolution

/-- The one-way `ε`-partition bound `prt^1_ε(f)`: the infimum (proved attained in `Duality.lean`)
of the primal LP objective over all feasible primal solutions (`main.tex:194-206`). -/
noncomputable def oneWayPartitionBound {X Y Z : Type*} [Fintype X] [Fintype Z]
    (ε : ℝ) (f : X → Y → Option Z) : ℝ :=
  sInf (PrimalSolution.obj '' {s : PrimalSolution X Y Z | s.IsFeasible ε f})

/-- Formula for `oneWayPartitionBound` as an infimum over feasible primal objectives. -/
theorem oneWayPartitionBound_eq_sInf {X Y Z : Type*} [Fintype X] [Fintype Z]
    (ε : ℝ) (f : X → Y → Option Z) :
    oneWayPartitionBound ε f =
      sInf (PrimalSolution.obj '' {s : PrimalSolution X Y Z | s.IsFeasible ε f}) := by rfl

/-- A dual variable assignment `(μ_{x, y}, λ_{A, y}, λ_x)` for the dual of the one-way partition
bound linear program (`main.tex:208-215`). -/
@[ext]
structure DualSolution (X Y Z : Type*) where
  /-- Dual variable `μ_{x, y} ≥ 0`. -/
  mu : X → Y → ℝ
  /-- Dual variable `λ_{A, y} ≥ 0`. -/
  lamSet : Finset X → Y → ℝ
  /-- Dual variable `λ_x ∈ ℝ`. -/
  lamX : X → ℝ

namespace DualSolution

variable {X Y Z : Type*}

/-- Dual objective `∑_{(x, y) ∈ f⁻¹} (1 - ε) μ_{x, y} - ∑_{x ∈ X} λ_x` (`main.tex:211`). -/
def obj [Fintype X] [Fintype Y] (d : DualSolution X Y Z) (ε : ℝ) (f : X → Y → Option Z) : ℝ :=
  (∑ p : X × Y with (f p.1 p.2).isSome, (1 - ε) * d.mu p.1 p.2) - ∑ x : X, d.lamX x

/-- Formula for `DualSolution.obj`. -/
theorem obj_eq [Fintype X] [Fintype Y] (d : DualSolution X Y Z) (ε : ℝ) (f : X → Y → Option Z) :
    d.obj ε f =
      (∑ p : X × Y with (f p.1 p.2).isSome, (1 - ε) * d.mu p.1 p.2) - ∑ x : X, d.lamX x := by rfl

/-- Dual feasibility constraints (`main.tex:212-214`):
1. `∑_{x ∈ A : f(x, y) = z} μ_{x, y} ≤ λ_{A, y}` for all `A ⊆ X`, `(y, z) ∈ Y × Z`,
2. `∑_{y ∈ Y} λ_{A, y} ≤ 1 + ∑_{x ∈ A} λ_x` for all `A ⊆ X`,
3. `μ_{x, y} ≥ 0` and `λ_{A, y} ≥ 0`. -/
structure IsFeasible [Fintype Y] (d : DualSolution X Y Z) (f : X → Y → Option Z) : Prop where
  /-- Fiber constraint `∑_{x ∈ A : f(x, y) = z} μ_{x, y} ≤ λ_{A, y}`. -/
  fiber_le : ∀ (A : Finset X) (y : Y) (z : Z),
    (let := Classical.decEq Z; ∑ x ∈ A with f x y = some z, d.mu x y) ≤ d.lamSet A y
  /-- Subset constraint `∑_{y ∈ Y} λ_{A, y} ≤ 1 + ∑_{x ∈ A} λ_x`. -/
  sum_lamSet_le : ∀ A : Finset X, (∑ y : Y, d.lamSet A y) ≤ 1 + ∑ x ∈ A, d.lamX x
  /-- Nonnegativity of `μ_{x, y}`. -/
  mu_nonneg : ∀ (x : X) (y : Y), 0 ≤ d.mu x y
  /-- Nonnegativity of `λ_{A, y}`. -/
  lamSet_nonneg : ∀ (A : Finset X) (y : Y), 0 ≤ d.lamSet A y

/-- The all-zero dual solution, which is always dual-feasible with objective `0`. -/
def zero : DualSolution X Y Z where
  mu _ _ := 0
  lamSet _ _ := 0
  lamX _ := 0

theorem zero_isFeasible [Fintype Y] (f : X → Y → Option Z) :
    (zero (X := X) (Y := Y) (Z := Z)).IsFeasible f := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [zero]

end DualSolution

/-- The optimal value of the dual linear program for the one-way `ε`-partition bound
(`main.tex:208-215`). -/
noncomputable def oneWayPartitionDual {X Y Z : Type*} [Fintype X] [Fintype Y]
    (ε : ℝ) (f : X → Y → Option Z) : ℝ :=
  sSup ((fun d : DualSolution X Y Z => d.obj ε f) '' {d | d.IsFeasible f})

/-- Formula for `oneWayPartitionDual` as a supremum over feasible dual objectives. -/
theorem oneWayPartitionDual_eq_sSup {X Y Z : Type*} [Fintype X] [Fintype Y]
    (ε : ℝ) (f : X → Y → Option Z) :
    oneWayPartitionDual ε f =
      sSup ((fun d : DualSolution X Y Z => d.obj ε f) '' {d | d.IsFeasible f}) := by rfl

/-! ### General multi-output relation formulation -/

section Relations

/-- The error probability `Pr[(x, y, P(x, y)) ∉ R]` of a public-coin one-way protocol `μ` on
`(x, y)` against relation `R : X → Y → Z → Prop`. -/
noncomputable def oneWayRelErrorProb {X Y Z : Type*} {M : ℕ} (μ : PublicCoinOneWay X Y Z M)
    (R : X → Y → Z → Prop) (x : X) (y : Y) : ℝ :=
  (μ.toOuterMeasure {p | ¬ R x y (p.run x y)}).toReal

/-- Formula for `oneWayRelErrorProb` in terms of `PMF.toOuterMeasure`. -/
theorem oneWayRelErrorProb_eq {X Y Z : Type*} {M : ℕ} (μ : PublicCoinOneWay X Y Z M)
    (R : X → Y → Z → Prop) (x : X) (y : Y) :
    oneWayRelErrorProb μ R x y = (μ.toOuterMeasure {p | ¬ R x y (p.run x y)}).toReal := by rfl

theorem oneWayRelErrorProb_opt {X Y Z : Type*} {M : ℕ} (μ : PublicCoinOneWay X Y Z M)
    {f : X → Y → Option Z} {x : X} {y : Y} {z : Z} (h : f x y = some z) :
    oneWayRelErrorProb μ (fun x y z => f x y = some z) x y = oneWayErrorProb μ x y z := by
  simp only [oneWayRelErrorProb, oneWayErrorProb, h, Option.some.injEq]
  congr 2
  ext p
  exact not_congr eq_comm

/-- A public-coin one-way protocol `μ` solves relation `R : X → Y → Z → Prop` with worst-case
error at most `ε` on the domain `R⁻¹ = {(x, y) | ∃ z, R x y z}`. -/
def OneWaySolvesRel {X Y Z : Type*} {M : ℕ} (μ : PublicCoinOneWay X Y Z M) (ε : ℝ)
    (R : X → Y → Z → Prop) : Prop :=
  ∀ x y, (∃ z : Z, R x y z) → oneWayRelErrorProb μ R x y ≤ ε

/-- Characterization of `OneWaySolvesRel`. -/
theorem oneWaySolvesRel_iff {X Y Z : Type*} {M : ℕ} {μ : PublicCoinOneWay X Y Z M} {ε : ℝ}
    {R : X → Y → Z → Prop} :
    OneWaySolvesRel μ ε R ↔ ∀ x y, (∃ z : Z, R x y z) → oneWayRelErrorProb μ R x y ≤ ε := by rfl

theorem oneWaySolves_iff_rel {X Y Z : Type*} {M : ℕ} {μ : PublicCoinOneWay X Y Z M} {ε : ℝ}
    {f : X → Y → Option Z} :
    OneWaySolves μ ε f ↔ OneWaySolvesRel μ ε (fun x y z => f x y = some z) := by
  constructor
  · rintro h x y ⟨z, hz⟩
    rw [oneWayRelErrorProb_opt μ hz]
    exact h x y z hz
  · intro h x y z hz
    rw [← oneWayRelErrorProb_opt μ hz]
    exact h x y ⟨z, hz⟩

/-- The minimum positive message-alphabet size `M` of a public-coin one-way protocol solving
relation `R` with worst-case error at most `ε`. -/
noncomputable def oneWayMinMessagesRel {X Y Z : Type*} (ε : ℝ) (R : X → Y → Z → Prop) : ℕ :=
  sInf {M : ℕ | 0 < M ∧ ∃ μ : PublicCoinOneWay X Y Z M, OneWaySolvesRel μ ε R}

theorem oneWayMinMessages_eq_rel {X Y Z : Type*} (ε : ℝ) (f : X → Y → Option Z) :
    oneWayMinMessages ε f = oneWayMinMessagesRel ε (fun x y z => f x y = some z) := by
  simp only [oneWayMinMessages, oneWayMinMessagesRel, oneWaySolves_iff_rel]

/-- The one-way public-coin randomized communication complexity `R^1_ε(R)`, measured as `log₂ M`
for the minimum message-alphabet size `M` achieving worst-case error at most `ε`. -/
noncomputable def oneWayCommComplexityRel {X Y Z : Type*} (ε : ℝ)
    (R : X → Y → Z → Prop) : ℝ :=
  Real.logb 2 (oneWayMinMessagesRel ε R : ℝ)

/-- Formula for `oneWayCommComplexityRel` as `log₂` of `oneWayMinMessagesRel`. -/
theorem oneWayCommComplexityRel_eq_logb {X Y Z : Type*} (ε : ℝ) (R : X → Y → Z → Prop) :
    oneWayCommComplexityRel ε R = Real.logb 2 (oneWayMinMessagesRel ε R : ℝ) := by rfl

theorem oneWayCommComplexity_eq_rel {X Y Z : Type*} (ε : ℝ) (f : X → Y → Option Z) :
    oneWayCommComplexity ε f = oneWayCommComplexityRel ε (fun x y z => f x y = some z) := by
  rw [oneWayCommComplexity_eq_logb, oneWayCommComplexityRel_eq_logb, oneWayMinMessages_eq_rel]

/-- The error probability `Pr[(x, y, P(x, y)) ∉ R]` of a `c`-bit public-coin one-way protocol. -/
noncomputable def oneWayBitRelErrorProb {X Y Z : Type*} {c : ℕ}
    (μ : PublicCoinOneWayBit X Y Z c) (R : X → Y → Z → Prop) (x : X) (y : Y) : ℝ :=
  (μ.toOuterMeasure {p | ¬ R x y (p.run x y)}).toReal

theorem oneWayBitRelErrorProb_opt {X Y Z : Type*} {c : ℕ} (μ : PublicCoinOneWayBit X Y Z c)
    {f : X → Y → Option Z} {x : X} {y : Y} {z : Z} (h : f x y = some z) :
    oneWayBitRelErrorProb μ (fun x y z => f x y = some z) x y =
      oneWayBitErrorProb μ x y z := by
  simp only [oneWayBitRelErrorProb, oneWayBitErrorProb, h, Option.some.injEq]
  congr 2
  ext p
  exact not_congr eq_comm

/-- A `c`-bit public-coin one-way protocol solves relation `R` with worst-case error `≤ ε`. -/
def OneWayBitSolvesRel {X Y Z : Type*} {c : ℕ} (μ : PublicCoinOneWayBit X Y Z c) (ε : ℝ)
    (R : X → Y → Z → Prop) : Prop :=
  ∀ x y, (∃ z : Z, R x y z) → oneWayBitRelErrorProb μ R x y ≤ ε

theorem oneWayBitSolves_iff_rel {X Y Z : Type*} {c : ℕ} {μ : PublicCoinOneWayBit X Y Z c}
    {ε : ℝ} {f : X → Y → Option Z} :
    OneWayBitSolves μ ε f ↔ OneWayBitSolvesRel μ ε (fun x y z => f x y = some z) := by
  constructor
  · rintro h x y ⟨z, hz⟩
    rw [oneWayBitRelErrorProb_opt μ hz]
    exact h x y z hz
  · intro h x y z hz
    rw [← oneWayBitRelErrorProb_opt μ hz]
    exact h x y ⟨z, hz⟩

/-- The integer bit-length one-way public-coin communication complexity for relation `R`. -/
noncomputable def oneWayBitComplexityRel {X Y Z : Type*} (ε : ℝ) (R : X → Y → Z → Prop) : ℕ :=
  sInf {c : ℕ | ∃ μ : PublicCoinOneWayBit X Y Z c, OneWayBitSolvesRel μ ε R}

theorem oneWayBitComplexity_eq_rel {X Y Z : Type*} (ε : ℝ) (f : X → Y → Option Z) :
    oneWayBitComplexity ε f = oneWayBitComplexityRel ε (fun x y z => f x y = some z) := by
  simp only [oneWayBitComplexity, oneWayBitComplexityRel, oneWayBitSolves_iff_rel]

section OneWayRelBasic

variable {X Y Z : Type*}

/-- Embedding a `Fin M` protocol into a larger message alphabet `Fin N` (`M ≤ N`) preserves
the worst-case error bound for relations. -/
theorem exists_oneWaySolvesRel_of_le {M N : ℕ} (hMN : M ≤ N) {ε : ℝ}
    {R : X → Y → Z → Prop} (hM : 0 < M) (μ : PublicCoinOneWay X Y Z M)
    (hμ : OneWaySolvesRel μ ε R) :
    ∃ ν : PublicCoinOneWay X Y Z N, OneWaySolvesRel ν ε R := by
  let embed : DetOneWayProtocol X Y Z M → DetOneWayProtocol X Y Z N := fun p =>
    { send := fun x => Fin.castLE hMN (p.send x)
      output := fun m y =>
        if h : m.val < M then p.output ⟨m.val, h⟩ y else p.output ⟨0, hM⟩ y }
  refine ⟨μ.map embed, fun x y hxy => ?_⟩
  have hrun : ∀ p : DetOneWayProtocol X Y Z M, (embed p).run x y = p.run x y := fun p => by
    simp [embed, DetOneWayProtocol.run, (p.send x).isLt]
  have hpre : embed ⁻¹' {q | ¬ R x y (q.run x y)} = {p | ¬ R x y (p.run x y)} := by
    ext p
    simp [hrun p]
  have herr : oneWayRelErrorProb (μ.map embed) R x y = oneWayRelErrorProb μ R x y := by
    rw [oneWayRelErrorProb, oneWayRelErrorProb, PMF.toOuterMeasure_map_apply, hpre]
  rw [herr]
  exact hμ x y hxy

/-- Existence of a `c`-bit protocol solving `R` with error `ε` is equivalent to existence of a
`2 ^ c`-message protocol solving `R` with error `ε`. -/
theorem exists_oneWayBitSolvesRel_iff {c : ℕ} {ε : ℝ} {R : X → Y → Z → Prop} :
    (∃ μ : PublicCoinOneWayBit X Y Z c, OneWayBitSolvesRel μ ε R) ↔
      ∃ ν : PublicCoinOneWay X Y Z (2 ^ c), OneWaySolvesRel ν ε R := by
  constructor
  · rintro ⟨μ, hμ⟩
    refine ⟨μ.map (DetOneWayBitProtocol.equivMsg X Y Z c), fun x y hxy => ?_⟩
    rw [oneWayRelErrorProb, PMF.toOuterMeasure_map_apply]
    have hpre : (DetOneWayBitProtocol.equivMsg X Y Z c) ⁻¹' {q | ¬ R x y (q.run x y)} =
        {p | ¬ R x y (p.run x y)} := by
      ext p
      simp
    rw [hpre]
    exact hμ x y hxy
  · rintro ⟨ν, hν⟩
    refine ⟨ν.map (DetOneWayBitProtocol.equivMsg X Y Z c).symm, fun x y hxy => ?_⟩
    rw [oneWayBitRelErrorProb, PMF.toOuterMeasure_map_apply]
    have hpre :
        (DetOneWayBitProtocol.equivMsg X Y Z c).symm ⁻¹' {q | ¬ R x y (q.run x y)} =
          {p | ¬ R x y (p.run x y)} := by
      ext p
      simp
    rw [hpre]
    exact hν x y hxy

/-- On finite input/output types with nonempty `Z`, the trivial protocol where Alice sends her
entire input solves `R` with zero error using `|X|` messages. -/
theorem exists_oneWaySolvesRel_card [Fintype X] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (R : X → Y → Z → Prop) :
    ∃ μ : PublicCoinOneWay X Y Z (Fintype.card X), OneWaySolvesRel μ ε R := by
  classical
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let z₀ : Z := Classical.arbitrary Z
  let p : DetOneWayProtocol X Y Z (Fintype.card X) :=
    { send := fun x => e x
      output := fun m y =>
        let x := e.symm m
        if hex : ∃ z : Z, R x y z then Classical.choose hex else z₀ }
  refine ⟨PMF.pure p, fun x y hex => ?_⟩
  have hrun : R x y (p.run x y) := by
    have h : p.run x y = Classical.choose hex := by
      simp [p, DetOneWayProtocol.run, hex]
    rw [h]
    exact Classical.choose_spec hex
  have h0 : oneWayRelErrorProb (PMF.pure p) R x y = 0 := by
    rw [oneWayRelErrorProb, PMF.toOuterMeasure_pure_apply]
    simp [hrun]
  linarith

/-- On finite nonempty types with `0 ≤ ε`, `oneWayMinMessagesRel ε R` is positive and
attained. -/
theorem oneWayMinMessagesRel_spec [Finite X] [Nonempty X] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (R : X → Y → Z → Prop) :
    0 < oneWayMinMessagesRel ε R ∧
      ∃ μ : PublicCoinOneWay X Y Z (oneWayMinMessagesRel ε R), OneWaySolvesRel μ ε R := by
  let := Fintype.ofFinite X
  have hne :
      {M : ℕ | 0 < M ∧ ∃ μ : PublicCoinOneWay X Y Z M, OneWaySolvesRel μ ε R}.Nonempty :=
    ⟨Fintype.card X, Fintype.card_pos, exists_oneWaySolvesRel_card hε R⟩
  exact Nat.sInf_mem hne

/-- Any feasible positive message count upper-bounds `oneWayMinMessagesRel ε R`. -/
theorem oneWayMinMessagesRel_le {M : ℕ} (hM : 0 < M) {ε : ℝ} {R : X → Y → Z → Prop}
    (μ : PublicCoinOneWay X Y Z M) (hμ : OneWaySolvesRel μ ε R) :
    oneWayMinMessagesRel ε R ≤ M :=
  Nat.sInf_le ⟨hM, μ, hμ⟩

/-- Exact relationship between bit-length complexity and message-count complexity for relations:
`oneWayBitComplexityRel ε R = Nat.clog 2 (oneWayMinMessagesRel ε R)`. -/
theorem oneWayBitComplexityRel_eq_clog [Finite X] [Nonempty X] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (R : X → Y → Z → Prop) :
    oneWayBitComplexityRel ε R = Nat.clog 2 (oneWayMinMessagesRel ε R) := by
  obtain ⟨hpos, μ₀, hμ₀⟩ := oneWayMinMessagesRel_spec hε R
  apply le_antisymm
  · apply Nat.sInf_le
    rw [Set.mem_ofPred_eq, exists_oneWayBitSolvesRel_iff]
    exact exists_oneWaySolvesRel_of_le (Nat.le_pow_clog (by decide) _) hpos μ₀ hμ₀
  · have hne :
        {c : ℕ | ∃ μ : PublicCoinOneWayBit X Y Z c, OneWayBitSolvesRel μ ε R}.Nonempty := by
      refine ⟨Nat.clog 2 (oneWayMinMessagesRel ε R), ?_⟩
      rw [Set.mem_ofPred_eq, exists_oneWayBitSolvesRel_iff]
      exact exists_oneWaySolvesRel_of_le (Nat.le_pow_clog (by decide) _) hpos μ₀ hμ₀
    obtain ⟨μ, hμ⟩ := Nat.sInf_mem hne
    obtain ⟨ν, hν⟩ := exists_oneWayBitSolvesRel_iff.mp ⟨μ, hμ⟩
    have hle : oneWayMinMessagesRel ε R ≤ 2 ^ oneWayBitComplexityRel ε R :=
      oneWayMinMessagesRel_le (by positivity) ν hν
    exact (Nat.clog_le_iff_le_pow (by decide)).mpr hle

/-- Real-valued ceiling identity linking `oneWayBitComplexityRel` and
`oneWayCommComplexityRel`: `oneWayBitComplexityRel ε R = ⌈oneWayCommComplexityRel ε R⌉`. -/
theorem oneWayBitComplexityRel_eq_ceil_comm [Finite X] [Nonempty X] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (R : X → Y → Z → Prop) :
    (oneWayBitComplexityRel ε R : ℤ) = ⌈oneWayCommComplexityRel ε R⌉ := by
  rw [oneWayBitComplexityRel_eq_clog hε R, oneWayCommComplexityRel]
  set M := oneWayMinMessagesRel ε R
  have hMpos : 0 < M := (oneWayMinMessagesRel_spec hε R).1
  have hMreal : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  have h2pos : (1 : ℝ) < 2 := by norm_num
  have hle : Real.logb 2 (M : ℝ) ≤ (Nat.clog 2 M : ℤ) := by
    rw [Real.logb_le_iff_le_rpow h2pos hMreal]
    norm_cast
    exact Nat.le_pow_clog (by decide) M
  symm
  rw [Int.ceil_eq_iff]
  refine ⟨?_, hle⟩
  by_cases h0 : Nat.clog 2 M = 0
  · rw [h0]
    have hM1 : M ≤ 1 := by
      have := (Nat.clog_le_iff_le_pow (b := 2) (by decide) (x := M) (y := 0)).mp (by omega)
      simpa using this
    have hMeq : M = 1 := by omega
    simp [hMeq]
  · have h1 : 1 ≤ Nat.clog 2 M := Nat.one_le_iff_ne_zero.mpr h0
    have hlt : 2 ^ (Nat.clog 2 M - 1) < M := by
      by_contra hge
      push Not at hge
      have := (Nat.clog_le_iff_le_pow (b := 2) (by decide)).mpr hge
      omega
    have hsub : ((Nat.clog 2 M : ℤ) - 1 : ℝ) = ((Nat.clog 2 M - 1 : ℕ) : ℝ) := by
      rw [Int.cast_natCast, Nat.cast_sub h1, Nat.cast_one]
    rw [hsub, Real.lt_logb_iff_rpow_lt h2pos hMreal]
    exact_mod_cast hlt

end OneWayRelBasic

/-- The conditional error probability `Pr[(x, y, P^⊥(x, y)) ∉ R | P^⊥(x, y) ≠ ⊥]` of a
zero-communication protocol `μ` on `(x, y)` against relation `R`. -/
noncomputable def condErrorProbRel {X Y Z : Type*} (μ : PublicCoinZeroComm X Y Z)
    (R : X → Y → Z → Prop) (x : X) (y : Y) : ℝ :=
  (μ.toOuterMeasure {p | p.accept x = true ∧ ¬ R x y (p.output y)}).toReal / nonAbortProb μ x

/-- Formula for `condErrorProbRel` as conditional outer measure ratio. -/
theorem condErrorProbRel_eq {X Y Z : Type*} (μ : PublicCoinZeroComm X Y Z)
    (R : X → Y → Z → Prop) (x : X) (y : Y) :
    condErrorProbRel μ R x y =
      (μ.toOuterMeasure {p | p.accept x = true ∧ ¬ R x y (p.output y)}).toReal /
        nonAbortProb μ x := by rfl

theorem condErrorProbRel_opt {X Y Z : Type*} (μ : PublicCoinZeroComm X Y Z)
    {f : X → Y → Option Z} {x : X} {y : Y} {z : Z} (h : f x y = some z) :
    condErrorProbRel μ (fun x y z => f x y = some z) x y = condErrorProb μ x y z := by
  simp only [condErrorProbRel, condErrorProb, h, Option.some.injEq]
  congr 3
  ext p
  exact and_congr_right fun _ => not_congr eq_comm

/-- A public-coin zero-communication protocol solves relation `R` with conditional worst-case
error at most `ε` on `R⁻¹ = {(x, y) | ∃ z, R x y z}`. -/
def ZeroCommSolvesRel {X Y Z : Type*} (μ : PublicCoinZeroComm X Y Z) (ε : ℝ)
    (R : X → Y → Z → Prop) : Prop :=
  ∀ x y, (∃ z : Z, R x y z) → condErrorProbRel μ R x y ≤ ε

/-- Characterization of `ZeroCommSolvesRel`. -/
theorem zeroCommSolvesRel_iff {X Y Z : Type*} {μ : PublicCoinZeroComm X Y Z} {ε : ℝ}
    {R : X → Y → Z → Prop} :
    ZeroCommSolvesRel μ ε R ↔
      ∀ x y, (∃ z : Z, R x y z) → condErrorProbRel μ R x y ≤ ε := by rfl

theorem zeroCommSolves_iff_rel {X Y Z : Type*} {μ : PublicCoinZeroComm X Y Z} {ε : ℝ}
    {f : X → Y → Option Z} :
    ZeroCommSolves μ ε f ↔ ZeroCommSolvesRel μ ε (fun x y z => f x y = some z) := by
  constructor
  · rintro h x y ⟨z, hz⟩
    rw [condErrorProbRel_opt μ hz]
    exact h x y z hz
  · intro h x y z hz
    rw [← condErrorProbRel_opt μ hz]
    exact h x y ⟨z, hz⟩

/-- The one-way zero-communication efficiency `eff^1_ε(R)` for relation `R`. -/
noncomputable def oneWayEfficiencyRel {X Y Z : Type*} (ε : ℝ)
    (R : X → Y → Z → Prop) : ℝ :=
  sSup {η : ℝ | ∃ μ : PublicCoinZeroComm X Y Z,
    HasUniformEfficiency μ η ∧ ZeroCommSolvesRel μ ε R}

/-- Formula for `oneWayEfficiencyRel` as a supremum. -/
theorem oneWayEfficiencyRel_eq_sSup {X Y Z : Type*} (ε : ℝ) (R : X → Y → Z → Prop) :
    oneWayEfficiencyRel ε R =
      sSup {η : ℝ | ∃ μ : PublicCoinZeroComm X Y Z,
        HasUniformEfficiency μ η ∧ ZeroCommSolvesRel μ ε R} := by rfl

theorem oneWayEfficiency_eq_rel {X Y Z : Type*} (ε : ℝ) (f : X → Y → Option Z) :
    oneWayEfficiency ε f = oneWayEfficiencyRel ε (fun x y z => f x y = some z) := by
  simp only [oneWayEfficiency, oneWayEfficiencyRel, zeroCommSolves_iff_rel]

namespace PrimalSolution

variable {X Y Z : Type*}

/-- Primal feasibility constraints for a general relation `R : X → Y → Z → Prop`:
1. `∑_{A : x ∈ A} w_A = 1` for all `x ∈ X`,
2. `∑_{z ∈ Z} w_{A, y, z} = w_A` for all `A ⊆ X`, `y ∈ Y`,
3. `∑_{A : x ∈ A} ∑_{z : R x y z} w_{A, y, z} ≥ 1 - ε` for all `(x, y) ∈ R⁻¹`,
4. `w_A ≥ 0` and `w_{A, y, z} ≥ 0`. -/
structure IsFeasibleRel [Fintype X] [Fintype Z] (s : PrimalSolution X Y Z) (ε : ℝ)
    (R : X → Y → Z → Prop) : Prop where
  /-- Every `x ∈ X` has total covering weight `1`. -/
  cover : ∀ x : X, (let := Classical.decEq X; ∑ A : Finset X with x ∈ A, s.wSet A) = 1
  /-- For every `A ⊆ X` and `y ∈ Y`, the output weights sum to `w_A`. -/
  marginal : ∀ (A : Finset X) (y : Y), ∑ z : Z, s.wOut A y z = s.wSet A
  /-- For every `(x, y) ∈ R⁻¹`, the total weight on valid outputs is at least `1 - ε`. -/
  correct : ∀ (x : X) (y : Y), (∃ z : Z, R x y z) →
    1 - ε ≤
      (let := Classical.decEq X
       let := Classical.decPred (R x y)
       ∑ A : Finset X with x ∈ A, ∑ z : Z with R x y z, s.wOut A y z)
  /-- Subset weights are nonnegative. -/
  wSet_nonneg : ∀ A : Finset X, 0 ≤ s.wSet A
  /-- Output weights are nonnegative. -/
  wOut_nonneg : ∀ (A : Finset X) (y : Y) (z : Z), 0 ≤ s.wOut A y z

theorem isFeasible_iff_rel [Fintype X] [Fintype Z] {s : PrimalSolution X Y Z} {ε : ℝ}
    {f : X → Y → Option Z} :
    s.IsFeasible ε f ↔ s.IsFeasibleRel ε (fun x y z => f x y = some z) := by
  classical
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, ?_, h4, h5⟩
    rintro x y ⟨z, hz⟩
    refine (h3 x y z hz).trans_eq ?_
    dsimp only
    refine Finset.sum_congr (by ext A; simp) fun A _ => ?_
    rw [Finset.sum_eq_single z]
    · intro z' hz' hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hz, Option.some.injEq] at hz'
      exact absurd hz'.symm hne
    · intro hnot
      simp [hz] at hnot
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, ?_, h4, h5⟩
    intro x y z hz
    refine (h3 x y ⟨z, hz⟩).trans_eq ?_
    dsimp only
    refine Finset.sum_congr (by ext A; simp) fun A _ => ?_
    rw [Finset.sum_eq_single z]
    · intro z' hz' hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hz, Option.some.injEq] at hz'
      exact absurd hz'.symm hne
    · intro hnot
      simp [hz] at hnot

/-- Every primal solution feasible for `R` has objective at least `1` when `X` is nonempty. -/
theorem one_le_obj_rel [Fintype X] [Fintype Z] [Nonempty X] {s : PrimalSolution X Y Z} {ε : ℝ}
    {R : X → Y → Z → Prop} (hs : s.IsFeasibleRel ε R) : 1 ≤ s.obj := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have h1 : ∑ A : Finset X with x₀ ∈ A, s.wSet A = 1 := by
    convert hs.cover x₀
  calc (1 : ℝ) = ∑ A : Finset X with x₀ ∈ A, s.wSet A := h1.symm
    _ ≤ ∑ A : Finset X, s.wSet A := Finset.sum_le_univ_sum_of_nonneg hs.wSet_nonneg
    _ = s.obj := rfl

/-- The singleton primal solution for a general relation `R`, assigning weight `1` to every
singleton `{x}` (and outputting a valid `z` with `R x y z` when one exists). -/
noncomputable def singletonRel [Nonempty Z] (R : X → Y → Z → Prop) : PrimalSolution X Y Z :=
  let := Classical.decEq X
  let := Classical.decEq Z
  let := Classical.propDecidable
  let z₀ : Z := Classical.arbitrary Z
  { wSet := fun A => if A.card = 1 then 1 else 0
    wOut := fun A y z =>
      if h : A.card = 1 then
        let x := (Finset.card_eq_one.mp h).choose
        let zOut := if hex : ∃ z' : Z, R x y z' then Classical.choose hex else z₀
        if z = zOut then 1 else 0
      else 0 }

theorem singletonRel_isFeasibleRel [Fintype X] [Fintype Z] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (R : X → Y → Z → Prop) :
    (singletonRel R).IsFeasibleRel ε R := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have hsum : (∑ A : Finset X with x ∈ A, (singletonRel R).wSet A) =
        (singletonRel R).wSet {x} := by
      refine Finset.sum_eq_single ({x} : Finset X) ?_ ?_
      · intro A hA hAne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
        by_cases hcard : A.card = 1
        · obtain ⟨x', rfl⟩ := Finset.card_eq_one.mp hcard
          rw [Finset.mem_singleton] at hA
          subst hA
          exact absurd rfl hAne
        · simp [singletonRel, hcard]
      · intro hx; simp at hx
    rw [hsum]
    simp [singletonRel]
  · intro A y
    simp only [singletonRel]
    split_ifs <;> simp
  · intro x y hex
    have hsum :
        (∑ A : Finset X with x ∈ A, ∑ z : Z with R x y z, (singletonRel R).wOut A y z) =
          ∑ z : Z with R x y z, (singletonRel R).wOut {x} y z := by
      refine Finset.sum_eq_single ({x} : Finset X) ?_ ?_
      · intro A hA hAne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
        by_cases hcard : A.card = 1
        · obtain ⟨x', rfl⟩ := Finset.card_eq_one.mp hcard
          rw [Finset.mem_singleton] at hA
          subst hA
          exact absurd rfl hAne
        · simp [singletonRel, hcard]
      · intro hx; simp at hx
    have hcard : ({x} : Finset X).card = 1 := Finset.card_singleton x
    have hchoose : (Finset.card_eq_one.mp hcard).choose = x := by
      have hspec := (Finset.card_eq_one.mp hcard).choose_spec
      exact Finset.singleton_injective hspec.symm
    let zStar : Z := Classical.choose hex
    have hzStar : R x y zStar := Classical.choose_spec hex
    have hval : (singletonRel R).wOut {x} y zStar = 1 := by
      dsimp only [singletonRel]
      rw [dite_eq_left hcard, hchoose, dite_eq_left hex, ite_eq_left rfl]
    have hge1 : 1 ≤ ∑ z : Z with R x y z, (singletonRel R).wOut {x} y z := by
      have hmem : zStar ∈ Finset.univ.filter (fun z : Z => R x y z) := by
        simp [hzStar]
      have hnonneg : ∀ z ∈ Finset.univ.filter (fun z : Z => R x y z),
          0 ≤ (singletonRel R).wOut {x} y z := fun z _ => by
        simp only [singletonRel]; split_ifs <;> norm_num
      calc (1 : ℝ) = (singletonRel R).wOut {x} y zStar := hval.symm
        _ ≤ ∑ z ∈ Finset.univ.filter (fun z : Z => R x y z), (singletonRel R).wOut {x} y z :=
          Finset.single_le_sum hnonneg hmem
    have hgoal : 1 - ε ≤
        ∑ A : Finset X with x ∈ A, ∑ z : Z with R x y z, (singletonRel R).wOut A y z := by
      rw [hsum]
      linarith
    convert hgoal
  · intro A
    simp only [singletonRel]
    split_ifs <;> norm_num
  · intro A y z
    simp only [singletonRel]
    split_ifs <;> norm_num

end PrimalSolution

/-- The one-way `ε`-partition bound `prt^1_ε(R)` for a general relation `R`. -/
noncomputable def oneWayPartitionBoundRel {X Y Z : Type*} [Fintype X] [Fintype Z]
    (ε : ℝ) (R : X → Y → Z → Prop) : ℝ :=
  sInf (PrimalSolution.obj '' {s : PrimalSolution X Y Z | s.IsFeasibleRel ε R})

/-- Formula for `oneWayPartitionBoundRel` as an infimum over feasible primal objectives. -/
theorem oneWayPartitionBoundRel_eq_sInf {X Y Z : Type*} [Fintype X] [Fintype Z]
    (ε : ℝ) (R : X → Y → Z → Prop) :
    oneWayPartitionBoundRel ε R =
      sInf (PrimalSolution.obj '' {s : PrimalSolution X Y Z | s.IsFeasibleRel ε R}) := by rfl

theorem oneWayPartitionBound_eq_rel {X Y Z : Type*} [Fintype X] [Fintype Z]
    (ε : ℝ) (f : X → Y → Option Z) :
    oneWayPartitionBound ε f = oneWayPartitionBoundRel ε (fun x y z => f x y = some z) := by
  simp only [oneWayPartitionBound, oneWayPartitionBoundRel, PrimalSolution.isFeasible_iff_rel]

namespace DualSolution

variable {X Y Z : Type*}

/-- Dual objective `∑_{(x, y) ∈ R⁻¹} (1 - ε) μ_{x, y} - ∑_{x ∈ X} λ_x` for relation `R`. -/
noncomputable def objRel [Fintype X] [Fintype Y] (d : DualSolution X Y Z) (ε : ℝ)
    (R : X → Y → Z → Prop) : ℝ :=
  let := Classical.decPred (fun p : X × Y => ∃ z : Z, R p.1 p.2 z)
  (∑ p : X × Y with ∃ z : Z, R p.1 p.2 z, (1 - ε) * d.mu p.1 p.2) - ∑ x : X, d.lamX x

/-- Formula for `DualSolution.objRel`. -/
theorem objRel_eq [Fintype X] [Fintype Y] (d : DualSolution X Y Z) (ε : ℝ)
    (R : X → Y → Z → Prop) :
    d.objRel ε R =
      (let := Classical.decPred (fun p : X × Y => ∃ z : Z, R p.1 p.2 z)
       ∑ p : X × Y with ∃ z : Z, R p.1 p.2 z, (1 - ε) * d.mu p.1 p.2) -
        ∑ x : X, d.lamX x := by rfl

theorem obj_eq_rel [Fintype X] [Fintype Y] (d : DualSolution X Y Z) (ε : ℝ)
    (f : X → Y → Option Z) :
    d.obj ε f = d.objRel ε (fun x y z => f x y = some z) := by
  classical
  rw [d.obj_eq, d.objRel_eq]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  simp [Option.isSome_iff_exists]

/-- Dual feasibility constraints for a general relation `R : X → Y → Z → Prop`:
1. `∑_{x ∈ A : R x y z} μ_{x, y} ≤ λ_{A, y}` for all `A ⊆ X`, `(y, z) ∈ Y × Z`,
2. `∑_{y ∈ Y} λ_{A, y} ≤ 1 + ∑_{x ∈ A} λ_x` for all `A ⊆ X`,
3. `μ_{x, y} ≥ 0` and `λ_{A, y} ≥ 0`. -/
structure IsFeasibleRel [Fintype Y] (d : DualSolution X Y Z) (R : X → Y → Z → Prop) : Prop where
  /-- Fiber constraint `∑_{x ∈ A : R x y z} μ_{x, y} ≤ λ_{A, y}`. -/
  fiber_le : ∀ (A : Finset X) (y : Y) (z : Z),
    (let := Classical.decPred (fun x : X => R x y z)
     ∑ x ∈ A with R x y z, d.mu x y) ≤ d.lamSet A y
  /-- Subset constraint `∑_{y ∈ Y} λ_{A, y} ≤ 1 + ∑_{x ∈ A} λ_x`. -/
  sum_lamSet_le : ∀ A : Finset X, (∑ y : Y, d.lamSet A y) ≤ 1 + ∑ x ∈ A, d.lamX x
  /-- Nonnegativity of `μ_{x, y}`. -/
  mu_nonneg : ∀ (x : X) (y : Y), 0 ≤ d.mu x y
  /-- Nonnegativity of `λ_{A, y}`. -/
  lamSet_nonneg : ∀ (A : Finset X) (y : Y), 0 ≤ d.lamSet A y

theorem isFeasible_iff_rel [Fintype Y] {d : DualSolution X Y Z} {f : X → Y → Option Z} :
    d.IsFeasible f ↔ d.IsFeasibleRel (fun x y z => f x y = some z) := by
  classical
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun A y z => ?_, h2, h3, h4⟩
    refine le_trans (le_of_eq ?_) (h1 A y z)
    refine Finset.sum_congr (by ext x; simp) fun _ _ => rfl
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun A y z => ?_, h2, h3, h4⟩
    refine le_trans (le_of_eq ?_) (h1 A y z)
    refine Finset.sum_congr (by ext x; simp) fun _ _ => rfl

theorem zero_isFeasibleRel [Fintype Y] (R : X → Y → Z → Prop) :
    (zero (X := X) (Y := Y) (Z := Z)).IsFeasibleRel R := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [zero]

end DualSolution

/-- The optimal value of the dual linear program for the one-way `ε`-partition bound of `R`. -/
noncomputable def oneWayPartitionDualRel {X Y Z : Type*} [Fintype X] [Fintype Y]
    (ε : ℝ) (R : X → Y → Z → Prop) : ℝ :=
  sSup ((fun d : DualSolution X Y Z => d.objRel ε R) '' {d | d.IsFeasibleRel R})

/-- Formula for `oneWayPartitionDualRel` as a supremum over feasible dual objectives. -/
theorem oneWayPartitionDualRel_eq_sSup {X Y Z : Type*} [Fintype X] [Fintype Y]
    (ε : ℝ) (R : X → Y → Z → Prop) :
    oneWayPartitionDualRel ε R =
      sSup ((fun d : DualSolution X Y Z => d.objRel ε R) '' {d | d.IsFeasibleRel R}) := by rfl

theorem oneWayPartitionDual_eq_rel {X Y Z : Type*} [Fintype X] [Fintype Y]
    (ε : ℝ) (f : X → Y → Option Z) :
    oneWayPartitionDual ε f = oneWayPartitionDualRel ε (fun x y z => f x y = some z) := by
  simp only [oneWayPartitionDual, oneWayPartitionDualRel, DualSolution.isFeasible_iff_rel,
    DualSolution.obj_eq_rel]

end Relations

end Papers.arxiv_2302_10431
