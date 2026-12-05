module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyong Li, "Symmetric Exponential Time
   Requires Near-Maximum Circuit Size: Simplified, Truly Uniform", arXiv:2310.17762,
   https://arxiv.org/abs/2310.17762. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_17762/README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.Oracle
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Time.SigmaTwo
public import CslibFrontier.Computability.Complexity.Classes.ZPP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import Mathlib.Order.Filter.AtTopBot.Basic
import Cslib.Computability.Circuit.Boolean.Lupanov
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for arXiv:2310.17762

Formalizes the complexity classes, circuit-size classes, Range Avoidance search problem,
and single-valued function classes from Zeyong Li, *Symmetric Exponential Time Requires
Near-Maximum Circuit Size: Simplified, Truly Uniform* (`arXiv:2310.17762`, Section 2 and
Section 1.1), built on the canonical circuit and complexity carriers of `Cslib` and
`CslibFrontier`.

## Main definitions

* `EventuallySIZE`, `IoSIZE`, `BigOSIZE`, `IoBigOSIZE`: asymptotic and infinitely-often
  Boolean circuit size classes on `Cslib.Circuits.Boolean`.
* `oracleGateCost`, `oracleCircuitSize`, `SIZEOracle`, `EventuallySIZEOracle`,
  `IoSIZEOracle`: relativized oracle-circuit size classes on
  `Cslib.Circuits.Boolean.oracleSignature`.
* `CircuitInst`, `OracleCircuitInst`, `IsNonImage`, `IsOracleNonImage`, `avoidSearch`,
  `avoidOracleSearch`: the Range Avoidance (`Avoid`) problem and its relativized version.
* `IsS2Verifier`, `S2TIME`, `S2P`, `S2E`, `S2POracle`, `S2EOracle`, `Sigma2E`,
  `Sigma2EOracle`, `Pi2E`, `Pi2EOracle`, `ZPPWithOracle`, `ZPEWithOracle`, `ZPENP`,
  `ZPENPOracle`: symmetric, alternating, and zero-error probabilistic time classes.
* `SingleValuedFSigma2P`, `SingleValuedFS2P`, `SingleValuedFSigma2POracle`,
  `SingleValuedFS2POracle`, `SingleValuedFZPPWithOracle`, `SingleValuedFZPPNP`:
  single-valued search algorithms.

## Main results

* `mem_bigOSIZE_two_pow_div`, `mem_ioBigOSIZE_two_pow_div`: formalization note showing
  that under the literal big-`O` wording of Section 2, every language lies in
  `O(2 ^ n / n)` by Lupanov's theorem, whereas exact gate bounds `IoSIZE (2 ^ n / n)`
  match Section 4.3 and `Cslib.Circuits.Boolean.SIZE`.
* `exists_isNonImage`, `exists_isOracleNonImage`: totality of Range Avoidance.
* `SIZEOracle_empty_eq_SIZE`, `IoSIZEOracle_empty_eq_IoSIZE`,
  `S2EOracle_subset_Sigma2EOracle_inter_Pi2EOracle`: relativization bridges and
  inclusions.
-/

public section

namespace Papers.arxiv_2310_17762

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing.MultiTapeTM Filter

/-! ### Circuit Size Classes and Relativized Oracle Circuits -/

/-- Languages computable by De Morgan circuits of size at most `s n` for all sufficiently
large input lengths `n` (constant-free asymptotic version of Section 2, Definition 1). -/
@[expose] def EventuallySIZE (s : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∀ᶠ n in atTop, complexity interpretation (single (L.slice n)) ≤ s n}

/-- Languages computable by De Morgan circuits of size at most `s n` for infinitely many
input lengths `n` (constant-free `i.o.-SIZE[s(n)]`, Section 2, Definition 2 and
Section 4.3). -/
@[expose] def IoSIZE (s : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∃ᶠ n in atTop, complexity interpretation (single (L.slice n)) ≤ s n}

/-- Literal big-`O` reading of Section 2, Definition 1: circuits of size `O(s n)` for all
sufficiently large `n`. -/
@[expose] def BigOSIZE (s : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∃ c : ℕ, ∀ᶠ n in atTop, complexity interpretation (single (L.slice n)) ≤ c * s n + c}

/-- Literal big-`O` reading of Section 2, Definition 2: circuits of size `O(s n)` for
infinitely many `n`. -/
@[expose] def IoBigOSIZE (s : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∃ c : ℕ, ∃ᶠ n in atTop, complexity interpretation (single (L.slice n)) ≤ c * s n + c}

/-- Every language in `Cslib.Circuits.Boolean.SIZE s` lies in `EventuallySIZE s`. -/
theorem SIZE_subset_eventuallySIZE (s : ℕ → ℕ) : SIZE s ⊆ EventuallySIZE s :=
  fun _ hL => Eventually.of_forall hL

/-- Every language in `EventuallySIZE s` lies in `IoSIZE s`. -/
theorem eventuallySIZE_subset_ioSIZE (s : ℕ → ℕ) : EventuallySIZE s ⊆ IoSIZE s :=
  fun _ hL => hL.frequently

/-- `EventuallySIZE` is monotone in the size bound. -/
theorem eventuallySIZE_mono {s₁ s₂ : ℕ → ℕ} (h : ∀ n, s₁ n ≤ s₂ n) :
    EventuallySIZE s₁ ⊆ EventuallySIZE s₂ :=
  fun _ hL => hL.mono fun n hn => hn.trans (h n)

/-- `IoSIZE` is monotone in the size bound. -/
theorem ioSIZE_mono {s₁ s₂ : ℕ → ℕ} (h : ∀ n, s₁ n ≤ s₂ n) :
    IoSIZE s₁ ⊆ IoSIZE s₂ :=
  fun _ hL => hL.mono fun n hn => hn.trans (h n)

/-- Formalization note on the literal big-`O` wording of Section 2 (Definitions 1–2,
`ECCC_4_4_2024.tex:393-399`): by Lupanov's upper bound, every Boolean language is
computable by circuits of size at most `2 * (2 ^ n / n) + 2` for all sufficiently large
`n`, so every language belongs to `BigOSIZE (fun n => 2 ^ n / n)`. -/
theorem mem_bigOSIZE_two_pow_div (L : Language Bool) :
    L ∈ BigOSIZE (fun n => 2 ^ n / n) := by
  obtain ⟨m, hm⟩ := Lupanov.complexity_le (1 / 2) (by positivity)
  refine ⟨2, eventually_atTop.mpr ⟨max m 2, fun n hn => ?_⟩⟩
  have hm' : m ≤ n := le_of_max_le_left hn
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcomp : (complexity interpretation (single (L.slice n)) : ℝ) ≤
      (1 + 1 / 2 : ℝ) * (2 : ℝ) ^ n / (n : ℝ) := hm n hm' (L.slice n)
  have hdiv : (2 : ℝ) ^ n / (n : ℝ) ≤ (2 ^ n / n : ℕ) + 1 := by
    have hmod : 2 ^ n < n * (2 ^ n / n + 1) := by
      have := Nat.lt_mul_div_succ (2 ^ n) (by omega : 0 < n)
      linarith
    have hmodR : ((2 : ℝ) ^ n) < (n : ℝ) * (((2 ^ n / n : ℕ) : ℝ) + 1) := by
      exact_mod_cast hmod
    exact ((div_lt_iff₀ hn0).mpr (by linarith)).le
  have hmul : (1 + 1 / 2 : ℝ) * (2 : ℝ) ^ n / (n : ℝ) =
      (3 / 2 : ℝ) * ((2 : ℝ) ^ n / (n : ℝ)) := by ring
  have hbound : (complexity interpretation (single (L.slice n)) : ℝ) ≤
      (2 * (2 ^ n / n) + 2 : ℕ) := by
    push_cast
    linarith [hcomp, hdiv, hmul]
  exact_mod_cast hbound

/-- Consequence of `mem_bigOSIZE_two_pow_div`: under the literal big-`O` wording, every
language belongs to `IoBigOSIZE (fun n => 2 ^ n / n)`. -/
theorem mem_ioBigOSIZE_two_pow_div (L : Language Bool) :
    L ∈ IoBigOSIZE (fun n => 2 ^ n / n) := by
  obtain ⟨c, hc⟩ := mem_bigOSIZE_two_pow_div L
  exact ⟨c, hc.frequently⟩

/-- Wire-weighted gate cost for oracle circuits: each De Morgan gate costs `1`, and each
arity-`q` oracle gate costs `max 1 q` (charging for its `q` query inputs). -/
@[expose] def oracleGateCost : OracleOp → ℕ
  | .base _ => 1
  | .query q => max 1 q

/-- Cost of a base De Morgan gate under `oracleGateCost` is `1`. -/
@[simp] theorem oracleGateCost_base (op : Boolean.Op) : oracleGateCost (.base op) = 1 := rfl

/-- Cost of an arity-`q` oracle query gate under `oracleGateCost` is `max 1 q`. -/
@[simp] theorem oracleGateCost_query (q : ℕ) : oracleGateCost (.query q) = max 1 q := rfl

/-- Wire-weighted size of an oracle circuit over `Cslib.Circuits.Boolean.oracleSignature`. -/
@[expose] def oracleCircuitSize {n m : ℕ} (C : Circuit oracleSignature n m) : ℕ :=
  C.program.cost oracleGateCost

/-- `oracleCircuitSize` expressed as the sum of gate costs over all lines of the circuit. -/
theorem oracleCircuitSize_eq_sum {n m : ℕ} (C : Circuit oracleSignature n m) :
    oracleCircuitSize C = ∑ k : Fin C.size, oracleGateCost (C.program.lines k).op := by
  rw [oracleCircuitSize, Program.cost_eq_sum]

/-- `oracleCircuitSize` of a plain De Morgan circuit embedded via `toOracle` equals its
De Morgan gate count `C.size`. -/
@[simp] theorem oracleCircuitSize_mapOp_toOracle {n m : ℕ} (C : Circuit signature n m) :
    oracleCircuitSize (C.mapOp toOracle) = C.size := by
  change (C.program.mapOp toOracle).cost oracleGateCost = C.size
  rw [Program.cost_mapOp]
  have h1 : oracleGateCost ∘ ⇑toOracle = fun _ => 1 := funext fun _ => rfl
  rw [h1, Program.cost_const, Nat.one_mul]

/-- The gate count of an oracle circuit is at most its wire-weighted size. -/
theorem size_le_oracleCircuitSize {n m : ℕ} (C : Circuit oracleSignature n m) :
    C.size ≤ oracleCircuitSize C := by
  rw [oracleCircuitSize, Program.cost_eq_sum]
  calc C.size = ∑ _k : Fin C.size, 1 := by simp
    _ ≤ ∑ k : Fin C.size, oracleGateCost (C.program.lines k).op := by
      refine Finset.sum_le_sum fun k _ => ?_
      cases (C.program.lines k).op with
      | base _ => exact le_rfl
      | query q => exact le_max_left 1 q

/-- Every gate in an oracle circuit has fan-in at most `max 2 (oracleCircuitSize C)`. -/
theorem fanInAtMost_oracleCircuitSize {n m : ℕ} (C : Circuit oracleSignature n m) :
    C.FanInAtMost (max 2 (oracleCircuitSize C)) := by
  rw [Circuit.FanInAtMost, Program.fanInAtMost_iff]
  intro k
  have hle : oracleGateCost (C.program.lines k).op ≤ oracleCircuitSize C := by
    rw [oracleCircuitSize, Program.cost_eq_sum]
    exact Finset.single_le_sum (f := fun j : Fin C.size => oracleGateCost (C.program.lines j).op)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  cases hop : (C.program.lines k).op with
  | base op =>
    have har : oracleSignature.Arity (.base op) ≤ 2 := by
      cases op <;> simp [OracleOp.arity]
    exact har.trans (le_max_left _ _)
  | query q =>
    rw [hop] at hle
    exact (le_max_right 1 q).trans (hle.trans (le_max_right _ _))

/-- Relativized exact circuit size class `SIZE^A[s(n)]`: at every length `n`, an
`A`-oracle circuit of wire-weighted size at most `s n` computes `L.slice n`. -/
@[expose] def SIZEOracle (A : Language Bool) (s : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∀ n, ∃ C : Circuit oracleSignature n 1,
    oracleCircuitSize C ≤ s n ∧ C.Computes (oracleInterpretation A) (single (L.slice n))}

/-- Relativized asymptotic circuit size class: `A`-oracle circuits of wire-weighted size
at most `s n` for all sufficiently large `n`. -/
@[expose] def EventuallySIZEOracle (A : Language Bool) (s : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∀ᶠ n in atTop, ∃ C : Circuit oracleSignature n 1,
    oracleCircuitSize C ≤ s n ∧ C.Computes (oracleInterpretation A) (single (L.slice n))}

/-- Relativized infinitely-often circuit size class `i.o.-SIZE^A[s(n)]`: `A`-oracle
circuits of wire-weighted size at most `s n` for infinitely many `n`. -/
@[expose] def IoSIZEOracle (A : Language Bool) (s : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∃ᶠ n in atTop, ∃ C : Circuit oracleSignature n 1,
    oracleCircuitSize C ≤ s n ∧ C.Computes (oracleInterpretation A) (single (L.slice n))}

/-- Explicit membership characterization of `IoSIZEOracle A s`. -/
theorem mem_ioSIZEOracle_iff {A : Language Bool} {s : ℕ → ℕ} {L : Language Bool} :
    L ∈ IoSIZEOracle A s ↔
      ∀ N, ∃ n ≥ N, ∃ C : Circuit oracleSignature n 1,
        oracleCircuitSize C ≤ s n ∧ C.Computes (oracleInterpretation A) (single (L.slice n)) := by
  rw [IoSIZEOracle, Set.mem_ofPred_eq, Filter.frequently_atTop]

/-- `SIZEOracle A` is monotone in the size bound. -/
theorem sizeOracle_mono (A : Language Bool) {s₁ s₂ : ℕ → ℕ} (h : ∀ n, s₁ n ≤ s₂ n) :
    SIZEOracle A s₁ ⊆ SIZEOracle A s₂ :=
  fun _ hL n => let ⟨C, hs, hC⟩ := hL n; ⟨C, hs.trans (h n), hC⟩

/-- `IoSIZEOracle A` is monotone in the size bound. -/
theorem ioSIZEOracle_mono (A : Language Bool) {s₁ s₂ : ℕ → ℕ} (h : ∀ n, s₁ n ≤ s₂ n) :
    IoSIZEOracle A s₁ ⊆ IoSIZEOracle A s₂ :=
  fun _ hL => hL.mono fun n ⟨C, hs, hC⟩ => ⟨C, hs.trans (h n), hC⟩

/-- Plain De Morgan circuits embed into `A`-oracle circuits without increasing size. -/
theorem SIZE_subset_SIZEOracle (A : Language Bool) (s : ℕ → ℕ) :
    SIZE s ⊆ SIZEOracle A s := by
  intro L hL n
  obtain ⟨C, hC, hsz⟩ :=
    exists_computes_size_eq_complexity (I := interpretation) (f := single (L.slice n))
  refine ⟨C.mapOp toOracle, ?_, hC.mapOp⟩
  rw [oracleCircuitSize_mapOp_toOracle, hsz]
  exact hL n

/-- Unrelativized `IoSIZE s` lies in `IoSIZEOracle A s` for every oracle `A`. -/
theorem ioSIZE_subset_ioSIZEOracle (A : Language Bool) (s : ℕ → ℕ) :
    IoSIZE s ⊆ IoSIZEOracle A s := by
  intro L hL
  refine hL.mono fun n hn => ?_
  obtain ⟨C, hC, hsz⟩ :=
    exists_computes_size_eq_complexity (I := interpretation) (f := single (L.slice n))
  exact ⟨C.mapOp toOracle, by rw [oracleCircuitSize_mapOp_toOracle, hsz]; exact hn, hC.mapOp⟩

/-- Every empty-oracle circuit can be inlined to a plain De Morgan circuit of no larger
size by replacing each oracle gate with `const false`. -/
theorem exists_deMorgan_of_oracle_empty {n m : ℕ} (C : Circuit oracleSignature n m) :
    ∃ D : Circuit signature n m, D.size ≤ oracleCircuitSize C ∧
      D.eval interpretation = C.eval (oracleInterpretation (0 : Language Bool)) := by
  let zeroCirc : ∀ q, Circuit signature q 1 :=
    fun q => Circuit.oneGate (.const false) Fin.elim0
  refine ⟨inlineOracle C zeroCirc, ?_, ?_⟩
  · rw [size_inlineOracle, oracleCircuitSize, Program.cost_eq_sum, Program.cost_eq_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    cases (C.program.lines k).op with
    | base _ => exact le_rfl
    | query q =>
      change (zeroCirc q).size ≤ max 1 q
      simp [zeroCirc]
  · refine eval_inlineOracle C (A := (0 : Language Bool)) fun q x => ?_
    ext j
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    simp [zeroCirc, single, Language.slice_zero, interpretation]

/-- Relative to the empty oracle, `SIZEOracle 0 s` coincides with `SIZE s`. -/
theorem SIZEOracle_empty_eq_SIZE (s : ℕ → ℕ) :
    SIZEOracle (0 : Language Bool) s = SIZE s := by
  refine Set.Subset.antisymm (fun L hL n => ?_) (SIZE_subset_SIZEOracle 0 s)
  obtain ⟨C, hs, hC⟩ := hL n
  obtain ⟨D, hDs, hDeval⟩ := exists_deMorgan_of_oracle_empty C
  exact (complexity_le_of_computes D (by simpa [Circuit.Computes, hDeval] using hC)).trans
    (hDs.trans hs)

/-- Relative to the empty oracle, `IoSIZEOracle 0 s` coincides with `IoSIZE s`. -/
theorem ioSIZEOracle_empty_eq_ioSIZE (s : ℕ → ℕ) :
    IoSIZEOracle (0 : Language Bool) s = IoSIZE s := by
  refine Set.Subset.antisymm (fun L hL => hL.mono fun n ⟨C, hs, hC⟩ => ?_)
    (ioSIZE_subset_ioSIZEOracle 0 s)
  obtain ⟨D, hDs, hDeval⟩ := exists_deMorgan_of_oracle_empty C
  exact (complexity_le_of_computes D (by simpa [Circuit.Computes, hDeval] using hC)).trans
    (hDs.trans hs)

/-! ### Circuit Instances, Encodings, and Range Avoidance (`Avoid`) -/

/-- A multi-output De Morgan circuit paired with its input and output arities. -/
abbrev CircuitInst : Type := Σ p : ℕ × ℕ, Circuit signature p.1 p.2

/-- A multi-output oracle circuit paired with its input and output arities. -/
abbrev OracleCircuitInst : Type := Σ p : ℕ × ℕ, Circuit oracleSignature p.1 p.2

/-- Raw code of an oracle circuit: its gate list and output wire indices. -/
abbrev OracleCircuitCode : Type := List (OracleOp × List ℕ) × List ℕ

/-- Encoding of `OracleOp`: base De Morgan operations via `encOp`, query arity in unary. -/
@[expose] def encOracleOp : OracleOp ↪ List Bool :=
  ⟨fun op => encSum encOp encUnary (match op with | .base b => .inl b | .query q => .inr q),
    fun a b hab => by
      have h := encSum encOp encUnary |>.injective hab
      cases a <;> cases b <;> simp_all⟩

/-- Encoding of an oracle gate `(op, wires)`. -/
abbrev encOracleGate : OracleOp × List ℕ ↪ List Bool := Circuit.encGate encOracleOp

/-- Encoding of a raw oracle circuit code `(gates, outputs)`. -/
abbrev encOracleCode : OracleCircuitCode ↪ List Bool := Circuit.encCode encOracleOp

/-- Encoding of a multi-output De Morgan circuit: input and output arities in unary, then
its serialized circuit code `encCode`. -/
@[expose] def encCircuitInst : CircuitInst ↪ List Bool :=
  ⟨fun c => encPair (encPair encUnary encUnary) encCode (c.1, c.2.code), fun a b hab => by
    have hp := (encPair (encPair encUnary encUnary) encCode).injective hab
    rcases a with ⟨⟨na, ma⟩, ca⟩
    rcases b with ⟨⟨nb, mb⟩, cb⟩
    simp only [Prod.mk.injEq] at hp
    rcases hp with ⟨⟨rfl, rfl⟩, hcode⟩
    exact Sigma.ext rfl (heq_of_eq (Circuit.code_injective hcode))⟩

/-- Encoding of a multi-output oracle circuit: input and output arities in unary, then its
serialized oracle circuit code `encOracleCode`. -/
@[expose] def encOracleCircuitInst : OracleCircuitInst ↪ List Bool :=
  ⟨fun c => encPair (encPair encUnary encUnary) encOracleCode (c.1, c.2.code), fun a b hab => by
    have hp := (encPair (encPair encUnary encUnary) encOracleCode).injective hab
    rcases a with ⟨⟨na, ma⟩, ca⟩
    rcases b with ⟨⟨nb, mb⟩, cb⟩
    simp only [Prod.mk.injEq] at hp
    rcases hp with ⟨⟨rfl, rfl⟩, hcode⟩
    exact Sigma.ext rfl (heq_of_eq (Circuit.code_injective hcode))⟩

/-- Embed a plain `CircuitInst` into an `OracleCircuitInst` via `toOracle`. -/
@[expose] def CircuitInst.toOracleInst (c : CircuitInst) : OracleCircuitInst :=
  ⟨c.1, c.2.mapOp toOracle⟩

/-- Encoded representation of `c.toOracleInst`. -/
theorem encOracleCircuitInst_toOracleInst (c : CircuitInst) :
    encOracleCircuitInst c.toOracleInst =
      encPair (encPair encUnary encUnary) encOracleCode (c.1, (c.2.mapOp toOracle).code) :=
  rfl

/-- `y` is a non-image of the De Morgan circuit `C : {0,1}^n → {0,1}^m`. -/
@[expose] def IsNonImage {n m : ℕ} (C : Circuit signature n m) (y : List Bool) : Prop :=
  y.length = m ∧ ∀ x : Fin n → Bool, List.ofFn (C.eval interpretation x) ≠ y

/-- `y` is a non-image of the `A`-oracle circuit `C : {0,1}^n → {0,1}^m`. -/
@[expose] def IsOracleNonImage (A : Language Bool) {n m : ℕ} (C : Circuit oracleSignature n m)
    (y : List Bool) : Prop :=
  y.length = m ∧ ∀ x : Fin n → Bool, List.ofFn (C.eval (oracleInterpretation A) x) ≠ y

/-- Embedding a De Morgan circuit into the oracle basis preserves non-images for every
oracle `A`. -/
theorem isOracleNonImage_mapOp_toOracle (A : Language Bool) {n m : ℕ}
    (C : Circuit signature n m) (y : List Bool) :
    IsOracleNonImage A (C.mapOp toOracle) y ↔ IsNonImage C y := by
  have hev : ∀ x, (C.mapOp toOracle).eval (oracleInterpretation A) x = C.eval interpretation x :=
    fun x => C.eval_mapOp (I := interpretation) (J := oracleInterpretation A) x
  simp only [IsOracleNonImage, IsNonImage, hev]

/-- The Range Avoidance search problem `Avoid` on expanding De Morgan circuits (Section 2,
Definition 3, `ECCC_4_4_2024.tex:403-405`). -/
@[expose] def avoidSearch (c : CircuitInst) (y : List Bool) : Prop :=
  c.1.1 < c.1.2 → IsNonImage c.2 y

/-- The relativized Range Avoidance search problem `Avoid^A` on expanding `A`-oracle
circuits. -/
@[expose] def avoidOracleSearch (A : Language Bool) (c : OracleCircuitInst) (y : List Bool) :
    Prop :=
  c.1.1 < c.1.2 → IsOracleNonImage A c.2 y

/-- Every function `(Fin n → Bool) → (Fin m → Bool)` with `n < m` misses at least one
`m`-bit string (pigeonhole principle). -/
theorem exists_not_mem_range_of_lt {n m : ℕ} (hnm : n < m)
    (f : (Fin n → Bool) → (Fin m → Bool)) :
    ∃ y : Fin m → Bool, ∀ x : Fin n → Bool, f x ≠ y := by
  by_contra h
  push Not at h
  have hsurj : Function.Surjective f := h
  have hle : Fintype.card (Fin m → Bool) ≤ Fintype.card (Fin n → Bool) :=
    Fintype.card_le_of_surjective f hsurj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
  have hlt : 2 ^ n < 2 ^ m := Nat.pow_lt_pow_right (by decide) hnm
  omega

/-- Totality of Range Avoidance for expanding De Morgan circuits. -/
theorem exists_isNonImage {n m : ℕ} (hnm : n < m) (C : Circuit signature n m) :
    ∃ y : List Bool, IsNonImage C y := by
  obtain ⟨y, hy⟩ := exists_not_mem_range_of_lt hnm (C.eval interpretation)
  refine ⟨List.ofFn y, List.length_ofFn, fun x hx => hy x ?_⟩
  exact List.ofFn_injective hx

/-- Totality of relativized Range Avoidance for expanding `A`-oracle circuits. -/
theorem exists_isOracleNonImage (A : Language Bool) {n m : ℕ} (hnm : n < m)
    (C : Circuit oracleSignature n m) :
    ∃ y : List Bool, IsOracleNonImage A C y := by
  obtain ⟨y, hy⟩ := exists_not_mem_range_of_lt hnm (C.eval (oracleInterpretation A))
  refine ⟨List.ofFn y, List.length_ofFn, fun x hx => hy x ?_⟩
  exact List.ofFn_injective hx

/-! ### Symmetric, Alternating, and Zero-Error Complexity Classes -/

section Classes

variable {α : Type}

/-- Symmetric-alternation verifier condition for `S_2TIME[T(n)]` (Section 2, Definition 4,
`ECCC_4_4_2024.tex:410-417`): irrefutable YES witness `π₁` when `a ∈ L`, and irrefutable
NO witness `π₂` when `a ∉ L`, both of length `T (enc a).length`. -/
@[expose] def IsS2Verifier (enc : α ↪ List Bool) (T : ℕ → ℕ)
    (V : α × (List Bool × List Bool) → Bool) (L : Set α) : Prop :=
  ∀ a,
    (a ∈ L → ∃ π₁ : List Bool, π₁.length = T (enc a).length ∧
      ∀ π₂ : List Bool, π₂.length = T (enc a).length → V (a, (π₁, π₂)) = true) ∧
    (a ∉ L → ∃ π₂ : List Bool, π₂.length = T (enc a).length ∧
      ∀ π₁ : List Bool, π₁.length = T (enc a).length → V (a, (π₁, π₂)) = false)

/-- Symmetric time class `S_2TIME[T(n)]` (Section 2, Definition 4): languages with a
verifier `V(a, π₁, π₂)` running in time `O(T(n))` on witnesses of length `T(n)` (charged
with input length `(encPair enc (encPair encBits encBits) x).length + T (enc x.1).length`
for arbitrary witness inputs). -/
@[expose] def S2TIME (enc : α ↪ List Bool) (T : ℕ → ℕ) : Set (Set α) :=
  {L | ∃ (V : α × (List Bool × List Bool) → Bool) (S : α × (List Bool × List Bool) → ℕ),
    ComputableInO V (encPair enc (encPair encBits encBits)) encBool
      (fun x => (encPair enc (encPair encBits encBits) x).length + T (enc x.1).length) S ∧
      IsS2Verifier enc T V L}

/-- Relativized symmetric polynomial time `S_2P^A`. -/
@[expose] def S2POracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (p : Polynomial ℕ) (V : α × (List Bool × List Bool) → Bool),
    ComputableInPolyTimeWithOracle A V (encPair enc (encPair encBits encBits)) encBool ∧
      IsS2Verifier enc (fun n => p.eval n) V L}

/-- Unrelativized symmetric polynomial time `S_2P`. -/
@[expose] def S2P (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (p : Polynomial ℕ) (V : α × (List Bool × List Bool) → Bool),
    ComputableInPolyTime V (encPair enc (encPair encBits encBits)) encBool ∧
      IsS2Verifier enc (fun n => p.eval n) V L}

/-- Relativized symmetric exponential time `S_2E^A`: witnesses of length `2 ^ (k * n)` and
an `A`-oracle verifier running in time polynomial in `|(a, (π₁, π₂))|` (hence `2 ^ O(n)`
on valid witnesses). -/
@[expose] def S2EOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (k : ℕ) (V : α × (List Bool × List Bool) → Bool),
    ComputableInPolyTimeWithOracle A V (encPair enc (encPair encBits encBits)) encBool ∧
      IsS2Verifier enc (fun n => 2 ^ (k * n)) V L}

/-- Unrelativized symmetric exponential time `S_2E`. -/
@[expose] def S2E (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (k : ℕ) (V : α × (List Bool × List Bool) → Bool),
    ComputableInPolyTime V (encPair enc (encPair encBits encBits)) encBool ∧
      IsS2Verifier enc (fun n => 2 ^ (k * n)) V L}

/-- Relativized two-quantifier alternating exponential time `Σ_2E^A`. -/
@[expose] def Sigma2EOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (k : ℕ) (V : α × (List Bool × List Bool) → Bool),
    ComputableInPolyTimeWithOracle A V (encPair enc (encPair encBits encBits)) encBool ∧
      ∀ a, a ∈ L ↔
        ∃ u : List Bool, u.length = 2 ^ (k * (enc a).length) ∧
          ∀ v : List Bool, v.length = 2 ^ (k * (enc a).length) → V (a, (u, v)) = true}

/-- Unrelativized two-quantifier alternating exponential time `Σ_2E`. -/
@[expose] def Sigma2E (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (k : ℕ) (V : α × (List Bool × List Bool) → Bool),
    ComputableInPolyTime V (encPair enc (encPair encBits encBits)) encBool ∧
      ∀ a, a ∈ L ↔
        ∃ u : List Bool, u.length = 2 ^ (k * (enc a).length) ∧
          ∀ v : List Bool, v.length = 2 ^ (k * (enc a).length) → V (a, (u, v)) = true}

/-- Relativized co-two-quantifier alternating exponential time `Π_2E^A`. -/
@[expose] def Pi2EOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | Lᶜ ∈ Sigma2EOracle A enc}

/-- Unrelativized `Π_2E`. -/
@[expose] def Pi2E (enc : α ↪ List Bool) : Set (Set α) :=
  {L | Lᶜ ∈ Sigma2E enc}

/-- Zero-error probabilistic decision condition with random-string length `T (enc a).length`:
every returned Boolean answer is exact, and at least half of all random strings return an
answer. -/
@[expose] def DecidesWithZeroErrorAt (enc : α ↪ List Bool) (T : ℕ → ℕ)
    (V : α × List Bool → Option Bool) (L : Set α) : Prop :=
  ∀ a,
    (∀ r : Fin (T (enc a).length) → Bool, ∀ b, V (a, List.ofFn r) = some b →
      (b = true ↔ a ∈ L)) ∧
    2 ^ T (enc a).length ≤
      2 * acceptCount (fun x => (V x).isSome) a (T (enc a).length)

/-- Relativized `ZPP^O`: zero-error probabilistic polynomial time with oracle `O`. -/
@[expose] def ZPPWithOracle (O : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (p : Polynomial ℕ) (V : α × List Bool → Option Bool),
    ComputableInPolyTimeWithOracle O V (encPair enc encBits) (encOption encBool) ∧
      DecidesWithZeroError enc p V L}

/-- Relativized `ZPE^O`: zero-error probabilistic exponential time with oracle `O`
(`2 ^ (k * n)` random bits and verifier running in time polynomial in `|(a, r)|`, hence
`2 ^ O(n)` with oracle `O`). -/
@[expose] def ZPEWithOracle (O : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (k : ℕ) (V : α × List Bool → Option Bool),
    ComputableInPolyTimeWithOracle O V (encPair enc encBits) (encOption encBool) ∧
      DecidesWithZeroErrorAt enc (fun n => 2 ^ (k * n)) V L}

/-- `ZPE^NP`: zero-error probabilistic exponential time with an `NP` oracle. -/
@[expose] def ZPENP (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ O ∈ NP encBits, ZPEWithOracle O enc

/-- Relativized `ZPE^{NP^A}`: zero-error probabilistic exponential time with an `NP^A`
oracle. -/
@[expose] def ZPENPOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ O ∈ NPWithOracle A encBits, ZPEWithOracle O enc

/-- Relative to the empty oracle, `S2POracle ∅` equals `S2P`. -/
theorem S2POracle_empty_eq_S2P (enc : α ↪ List Bool) :
    S2POracle ∅ enc = S2P enc := by
  ext L
  refine ⟨fun ⟨p, V, hV, hS⟩ => ⟨p, V, hV.computableInPolyTime empty_mem_P, hS⟩,
    fun ⟨p, V, hV, hS⟩ => ⟨p, V, hV.computableInPolyTimeWithOracle ∅, hS⟩⟩

/-- Relative to the empty oracle, `S2EOracle ∅` equals `S2E`. -/
theorem S2EOracle_empty_eq_S2E (enc : α ↪ List Bool) :
    S2EOracle ∅ enc = S2E enc := by
  ext L
  refine ⟨fun ⟨k, V, hV, hS⟩ => ⟨k, V, hV.computableInPolyTime empty_mem_P, hS⟩,
    fun ⟨k, V, hV, hS⟩ => ⟨k, V, hV.computableInPolyTimeWithOracle ∅, hS⟩⟩

/-- Relative to the empty oracle, `Sigma2EOracle ∅` equals `Sigma2E`. -/
theorem Sigma2EOracle_empty_eq_Sigma2E (enc : α ↪ List Bool) :
    Sigma2EOracle ∅ enc = Sigma2E enc := by
  ext L
  refine ⟨fun ⟨k, V, hV, hS⟩ => ⟨k, V, hV.computableInPolyTime empty_mem_P, hS⟩,
    fun ⟨k, V, hV, hS⟩ => ⟨k, V, hV.computableInPolyTimeWithOracle ∅, hS⟩⟩

/-- Relative to the empty oracle, `Pi2EOracle ∅` equals `Pi2E`. -/
theorem Pi2EOracle_empty_eq_Pi2E (enc : α ↪ List Bool) :
    Pi2EOracle ∅ enc = Pi2E enc := by
  ext L
  simp only [Pi2EOracle, Pi2E, Set.mem_ofPred_eq, Sigma2EOracle_empty_eq_Sigma2E]

/-- Relative to the empty oracle, `ZPPWithOracle ∅` equals `Cslib.Complexity.ZPP`. -/
theorem ZPPWithOracle_empty_eq_ZPP (enc : α ↪ List Bool) :
    ZPPWithOracle ∅ enc = ZPP enc := by
  ext L
  refine ⟨fun ⟨p, V, hV, hZ⟩ => ⟨p, V, hV.computableInPolyTime empty_mem_P, hZ⟩,
    fun ⟨p, V, hV, hZ⟩ => ⟨p, V, hV.computableInPolyTimeWithOracle ∅, hZ⟩⟩

/-- Relative to the empty oracle, `ZPENPOracle ∅` equals `ZPENP`. -/
theorem ZPENPOracle_empty_eq_ZPENP (enc : α ↪ List Bool) :
    ZPENPOracle ∅ enc = ZPENP enc := by
  simp only [ZPENPOracle, ZPENP, NPWithOracle_eq_NP empty_mem_P]

/-- `S_2E^A` is closed under complement (swap `π₁` and `π₂` and negate `V`). -/
theorem compl_mem_S2EOracle {A : Set (List Bool)} {enc : α ↪ List Bool} {L : Set α}
    (hL : L ∈ S2EOracle A enc) : Lᶜ ∈ S2EOracle A enc := by
  obtain ⟨k, V, hV, hS⟩ := hL
  have hswap : ComputableInPolyTime
      (fun x : α × (List Bool × List Bool) => (x.1, (x.2.2, x.2.1)))
      (encPair enc (encPair encBits encBits)) (encPair enc (encPair encBits encBits)) := by
    fun_prop
  refine ⟨k, fun x => !V (x.1, (x.2.2, x.2.1)),
    (hV.preprocess hswap).map ComputableInPolyTime.bool_not, fun a => ?_⟩
  constructor
  · intro ha
    obtain ⟨π₂, hlen, hπ₂⟩ := (hS a).2 ha
    exact ⟨π₂, hlen, fun π₁ hπ₁ => by simp [hπ₂ π₁ hπ₁]⟩
  · intro ha
    have ha' : a ∈ L := not_not.mp ha
    obtain ⟨π₁, hlen, hπ₁⟩ := (hS a).1 ha'
    exact ⟨π₁, hlen, fun π₂ hπ₂ => by simp [hπ₁ π₂ hπ₂]⟩

/-- Every language in `S_2E^A` lies in `Σ_2E^A`. -/
theorem S2EOracle_subset_Sigma2EOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    S2EOracle A enc ⊆ Sigma2EOracle A enc := by
  rintro L ⟨k, V, hV, hS⟩
  refine ⟨k, V, hV, fun a => ⟨fun ha => (hS a).1 ha, fun ⟨u, hu, hvu⟩ => ?_⟩⟩
  by_contra ha
  obtain ⟨v, hv, huv⟩ := (hS a).2 ha
  have h1 := hvu v hv
  have h2 := huv u hu
  rw [h1] at h2
  exact Bool.noConfusion h2

/-- Every language in `S_2E^A` lies in `Σ_2E^A ∩ Π_2E^A`. -/
theorem S2EOracle_subset_Sigma2EOracle_inter_Pi2EOracle (A : Set (List Bool))
    (enc : α ↪ List Bool) :
    S2EOracle A enc ⊆ Sigma2EOracle A enc ∩ Pi2EOracle A enc :=
  fun _ hL =>
    ⟨S2EOracle_subset_Sigma2EOracle A enc hL,
      S2EOracle_subset_Sigma2EOracle A enc (compl_mem_S2EOracle hL)⟩

/-- Every language in `S_2E` lies in `Σ_2E ∩ Π_2E`. -/
theorem S2E_subset_Sigma2E_inter_Pi2E (enc : α ↪ List Bool) :
    S2E enc ⊆ Sigma2E enc ∩ Pi2E enc := by
  rw [← S2EOracle_empty_eq_S2E, ← Sigma2EOracle_empty_eq_Sigma2E, ← Pi2EOracle_empty_eq_Pi2E]
  exact S2EOracle_subset_Sigma2EOracle_inter_Pi2EOracle ∅ enc

/-! ### Single-Valued Search Algorithms (`FΣ_2P`, `FS_2P`, `FZPP^NP`) -/

/-- Output predicate of a single-valued `FΣ_2P` algorithm (Section 2, Definition 5,
`ECCC_4_4_2024.tex:421-430`). -/
@[expose] def FSigma2POutputs (enc : α ↪ List Bool) (ℓ : Polynomial ℕ)
    (V : α × (List Bool × List Bool) → Option (List Bool)) (a : α) (y : List Bool) : Prop :=
  (∃ π₁ : List Bool, π₁.length = ℓ.eval (enc a).length ∧
    ∀ π₂ : List Bool, π₂.length = ℓ.eval (enc a).length → V (a, (π₁, π₂)) = some y) ∧
  (∀ π₁ : List Bool, π₁.length = ℓ.eval (enc a).length →
    ∃ π₂ : List Bool, π₂.length = ℓ.eval (enc a).length ∧
      (V (a, (π₁, π₂)) = some y ∨ V (a, (π₁, π₂)) = none))

/-- Single-valuedness of `FSigma2POutputs`: at most one output string `y` satisfies the
condition on any input `a`. -/
theorem FSigma2POutputs.unique {enc : α ↪ List Bool} {ℓ : Polynomial ℕ}
    {V : α × (List Bool × List Bool) → Option (List Bool)} {a : α} {y₁ y₂ : List Bool}
    (h₁ : FSigma2POutputs enc ℓ V a y₁) (h₂ : FSigma2POutputs enc ℓ V a y₂) :
    y₁ = y₂ := by
  obtain ⟨π₁, hπ₁, hall⟩ := h₁.1
  obtain ⟨π₂, hπ₂, hor⟩ := h₂.2 π₁ hπ₁
  have hv := hall π₂ hπ₂
  rw [hv] at hor
  rcases hor with heq | hnone
  · exact Option.some.inj heq
  · exact nomatch hnone

/-- A relativized single-valued `FΣ_2P^A` algorithm solving a search problem `R`. -/
@[expose] def SingleValuedFSigma2POracle (A : Set (List Bool)) (enc : α ↪ List Bool)
    (R : α → List Bool → Prop) : Prop :=
  ∃ (ℓ : Polynomial ℕ) (V : α × (List Bool × List Bool) → Option (List Bool)),
    ComputableInPolyTimeWithOracle A V (encPair enc (encPair encBits encBits)) (encOption encBits) ∧
      ∀ a, ∃ y, FSigma2POutputs enc ℓ V a y ∧ R a y

/-- An unrelativized single-valued `FΣ_2P` algorithm solving a search problem `R`. -/
@[expose] def SingleValuedFSigma2P (enc : α ↪ List Bool) (R : α → List Bool → Prop) : Prop :=
  ∃ (ℓ : Polynomial ℕ) (V : α × (List Bool × List Bool) → Option (List Bool)),
    ComputableInPolyTime V (encPair enc (encPair encBits encBits)) (encOption encBits) ∧
      ∀ a, ∃ y, FSigma2POutputs enc ℓ V a y ∧ R a y

/-- Output predicate of a single-valued `FS_2P` algorithm (Section 2, Definition 6,
`ECCC_4_4_2024.tex:431-439`). -/
@[expose] def FS2POutputs (enc : α ↪ List Bool) (ℓ : Polynomial ℕ)
    (V : α × (List Bool × List Bool) → List Bool) (a : α) (y : List Bool) : Prop :=
  (∃ π₁ : List Bool, π₁.length = ℓ.eval (enc a).length ∧
    ∀ π₂ : List Bool, π₂.length = ℓ.eval (enc a).length → V (a, (π₁, π₂)) = y) ∧
  (∃ π₂ : List Bool, π₂.length = ℓ.eval (enc a).length ∧
    ∀ π₁ : List Bool, π₁.length = ℓ.eval (enc a).length → V (a, (π₁, π₂)) = y)

/-- Single-valuedness of `FS2POutputs`: at most one output string `y` satisfies the
symmetric witness condition on any input `a`. -/
theorem FS2POutputs.unique {enc : α ↪ List Bool} {ℓ : Polynomial ℕ}
    {V : α × (List Bool × List Bool) → List Bool} {a : α} {y₁ y₂ : List Bool}
    (h₁ : FS2POutputs enc ℓ V a y₁) (h₂ : FS2POutputs enc ℓ V a y₂) :
    y₁ = y₂ := by
  obtain ⟨π₁, hπ₁, hall₁⟩ := h₁.1
  obtain ⟨π₂, hπ₂, hall₂⟩ := h₂.2
  exact (hall₁ π₂ hπ₂).symm.trans (hall₂ π₁ hπ₁)

/-- A relativized single-valued `FS_2P^A` algorithm solving a search problem `R`. -/
@[expose] def SingleValuedFS2POracle (A : Set (List Bool)) (enc : α ↪ List Bool)
    (R : α → List Bool → Prop) : Prop :=
  ∃ (ℓ : Polynomial ℕ) (V : α × (List Bool × List Bool) → List Bool),
    ComputableInPolyTimeWithOracle A V (encPair enc (encPair encBits encBits)) encBits ∧
      ∀ a, ∃ y, FS2POutputs enc ℓ V a y ∧ R a y

/-- An unrelativized single-valued `FS_2P` algorithm solving a search problem `R`. -/
@[expose] def SingleValuedFS2P (enc : α ↪ List Bool) (R : α → List Bool → Prop) : Prop :=
  ∃ (ℓ : Polynomial ℕ) (V : α × (List Bool × List Bool) → List Bool),
    ComputableInPolyTime V (encPair enc (encPair encBits encBits)) encBits ∧
      ∀ a, ∃ y, FS2POutputs enc ℓ V a y ∧ R a y

/-- Every single-valued `FS_2P^A` algorithm gives a single-valued `FΣ_2P^A` algorithm. -/
theorem SingleValuedFS2POracle.toFSigma2POracle {A : Set (List Bool)} {enc : α ↪ List Bool}
    {R : α → List Bool → Prop} (h : SingleValuedFS2POracle A enc R) :
    SingleValuedFSigma2POracle A enc R := by
  obtain ⟨ℓ, V, hV, hspec⟩ := h
  refine ⟨ℓ, fun x => some (V x), hV.map (ComputableInPolyTime.optionSome encBits), fun a => ?_⟩
  obtain ⟨y, ⟨⟨π₁, hπ₁, hall₁⟩, ⟨π₂, hπ₂, hall₂⟩⟩, hR⟩ := hspec a
  exact ⟨y, ⟨⟨π₁, hπ₁, fun q hq => by simp [hall₁ q hq]⟩,
    fun p hp => ⟨π₂, hπ₂, Or.inl (by simp [hall₂ p hp])⟩⟩, hR⟩

/-- Relative to the empty oracle, `SingleValuedFSigma2POracle ∅` coincides with
`SingleValuedFSigma2P`. -/
theorem singleValuedFSigma2POracle_empty_iff {enc : α ↪ List Bool}
    {R : α → List Bool → Prop} :
    SingleValuedFSigma2POracle ∅ enc R ↔ SingleValuedFSigma2P enc R :=
  ⟨fun ⟨ℓ, V, hV, h⟩ => ⟨ℓ, V, hV.computableInPolyTime empty_mem_P, h⟩,
    fun ⟨ℓ, V, hV, h⟩ => ⟨ℓ, V, hV.computableInPolyTimeWithOracle ∅, h⟩⟩

/-- Relative to the empty oracle, `SingleValuedFS2POracle ∅` coincides with
`SingleValuedFS2P`. -/
theorem singleValuedFS2POracle_empty_iff {enc : α ↪ List Bool} {R : α → List Bool → Prop} :
    SingleValuedFS2POracle ∅ enc R ↔ SingleValuedFS2P enc R :=
  ⟨fun ⟨ℓ, V, hV, h⟩ => ⟨ℓ, V, hV.computableInPolyTime empty_mem_P, h⟩,
    fun ⟨ℓ, V, hV, h⟩ => ⟨ℓ, V, hV.computableInPolyTimeWithOracle ∅, h⟩⟩

/-- Output predicate of a single-valued (zero-error pseudodeterministic) `FZPP` algorithm
(Section 1.1.3, Theorem 5, `ECCC_4_4_2024.tex:105-107`): every non-`none` output equals
the canonical string `y`, and the algorithm succeeds with probability at least `2 / 3`. -/
@[expose] def FZPPOutputs (enc : α ↪ List Bool) (p : Polynomial ℕ)
    (V : α × List Bool → Option (List Bool)) (a : α) (y : List Bool) : Prop :=
  (∀ r : Fin (p.eval (enc a).length) → Bool, ∀ z, V (a, List.ofFn r) = some z → z = y) ∧
  2 * 2 ^ p.eval (enc a).length ≤
    3 * acceptCount (fun x => (V x).isSome) a (p.eval (enc a).length)

/-- Single-valuedness of `FZPPOutputs`: at most one string `y` can be output with
probability at least `2 / 3`. -/
theorem FZPPOutputs.unique {enc : α ↪ List Bool} {p : Polynomial ℕ}
    {V : α × List Bool → Option (List Bool)} {a : α} {y₁ y₂ : List Bool}
    (h₁ : FZPPOutputs enc p V a y₁) (h₂ : FZPPOutputs enc p V a y₂) :
    y₁ = y₂ := by
  have hpos : 0 < acceptCount (fun x => (V x).isSome) a (p.eval (enc a).length) := by
    have hpow : 0 < 2 ^ p.eval (enc a).length := Nat.two_pow_pos _
    linarith [h₁.2]
  obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hr
  obtain ⟨z, hz⟩ := hr
  exact (h₁.1 r z hz).symm.trans (h₂.1 r z hz)

/-- A single-valued `FZPP^O` algorithm solving a search problem `R`. -/
@[expose] def SingleValuedFZPPWithOracle (O : Set (List Bool)) (enc : α ↪ List Bool)
    (R : α → List Bool → Prop) : Prop :=
  ∃ (p : Polynomial ℕ) (V : α × List Bool → Option (List Bool)),
    ComputableInPolyTimeWithOracle O V (encPair enc encBits) (encOption encBits) ∧
      ∀ a, ∃ y, FZPPOutputs enc p V a y ∧ R a y

/-- A single-valued `FZPP^{NP}` algorithm solving a search problem `R`. -/
@[expose] def SingleValuedFZPPNP (enc : α ↪ List Bool) (R : α → List Bool → Prop) : Prop :=
  ∃ O ∈ NP encBits, SingleValuedFZPPWithOracle O enc R

/-- A relativized single-valued `FZPP^{NP^A}` algorithm solving a search problem `R`. -/
@[expose] def SingleValuedFZPPNPOracle (A : Set (List Bool)) (enc : α ↪ List Bool)
    (R : α → List Bool → Prop) : Prop :=
  ∃ O ∈ NPWithOracle A encBits, SingleValuedFZPPWithOracle O enc R

end Classes

end Papers.arxiv_2310_17762
