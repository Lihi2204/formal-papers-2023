module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Crépeau, John Stuart,
   "Zero-Knowledge MIPs using Homomorphic Commitment Schemes", arXiv:2304.09784,
   https://arxiv.org/abs/2304.09784. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2304_09784.CoupledGame
public import Papers.arxiv_2304_09784.QuantumZK
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Prover Zero-Knowledge Protocol for 3-SAT

Formalization of Section 5 of Claude Crépeau and John Stuart,
*Zero-Knowledge MIPs using Homomorphic Commitment Schemes* (`arXiv:2304.09784`), covering cyclic
3-CNF permutations (Definition 4, `main.tex:580-582`), the protocol over an arbitrary finite field
$\mathbb{F}_Q$ (Tables 3–4), perfect completeness (Proposition 6, `main.tex:687-711`), quantum
soundness (Proposition 7, `main.tex:713-765`), and perfect zero knowledge against malicious quantum
verifiers in both query orders (Proposition 8, `main.tex:767-886`).

## Main definitions

* `Papers.arxiv_2304_09784.ThreeCNF`, `Papers.arxiv_2304_09784.IsSatisfyingAssignment`,
  `Papers.arxiv_2304_09784.IsThreeCNFSatisfiable`, `Papers.arxiv_2304_09784.IsClauseWitness`:
  exact-width-3 CNF formulas over `Cslib.Logic.PL.Literal`, linked to `Cslib.Complexity.ThreeSAT`.
* `Papers.arxiv_2304_09784.CyclicCNFPerm`, `Papers.arxiv_2304_09784.applyCyclicPerm`,
  `Papers.arxiv_2304_09784.applyCyclicPermWitness`: cyclic CNF permutations $CP$ (Definition 4,
  `main.tex:580-582`).
* `Papers.arxiv_2304_09784.ThreeSATBobOutput`, `Papers.arxiv_2304_09784.threeSATP1`,
  `Papers.arxiv_2304_09784.threeSATP2`, `Papers.arxiv_2304_09784.threeSATVerify`,
  `Papers.arxiv_2304_09784.threeSATGame`: the two-prover 3-SAT protocol and game $G^{3SAT}$.
* `Papers.arxiv_2304_09784.threeSATHonestViewCase1`,
  `Papers.arxiv_2304_09784.threeSATSimViewCase1`,
  `Papers.arxiv_2304_09784.threeSATHonestViewCase2`,
  `Papers.arxiv_2304_09784.threeSATSimViewCase2`:
  honest and witness-independent simulated quantum verifier views for both query orders.

## Main results

* `Papers.arxiv_2304_09784.isThreeCNFSatisfiable_iff_mem_ThreeSAT`: equivalence with
  `Cslib.Complexity.ThreeSAT`.
* `Papers.arxiv_2304_09784.card_cyclicCNFPerm`,
  `Papers.arxiv_2304_09784.isThreeCNFSatisfiable_applyCyclicPerm_iff`: $|CP| = 3^m$ and
  satisfiability invariance under cyclic CNF permutations.
* `Papers.arxiv_2304_09784.threeSAT_honest_accepts`,
  `Papers.arxiv_2304_09784.threeSAT_perfect_completeness`,
  `Papers.arxiv_2304_09784.threeSAT_perfect_completeness_quantum`: Proposition 6 (`main.tex:687`).
* `Papers.arxiv_2304_09784.threeSATGame_isProjective`,
  `Papers.arxiv_2304_09784.threeSATCoupled_quantumValue_le`,
  `Papers.arxiv_2304_09784.threeSAT_quantum_soundness`,
  `Papers.arxiv_2304_09784.threeSAT_quantum_soundness_exp`: Proposition 7 (`main.tex:713`).
* `Papers.arxiv_2304_09784.threeSAT_perfect_zk_case1` and
  `Papers.arxiv_2304_09784.threeSAT_perfect_zk_case2`: Proposition 8 (`main.tex:767`) in both
  verifier query orders.
-/

public section

namespace Papers.arxiv_2304_09784

open Cslib.Logic.PL Cslib.PCP Cslib.Quantum Finset
open scoped BigOperators

/-! ### 3-CNF formulas, cyclic CNF permutations (`main.tex:580-582`), and bridge to `ThreeSAT` -/

/-- A 3-CNF formula with `m` clauses of exact size 3 over `n` Boolean variables (`main.tex:569`),
using `Cslib.Logic.PL.Literal (Fin n)` where `(j, true)` is `x_j` and `(j, false)` is `¬x_j`. -/
abbrev ThreeCNF (n m : ℕ) := Fin m → ZMod 3 → Literal (Fin n)

/-- An assignment `s' : Fin n → Bool` satisfies `φ : ThreeCNF n m` if every clause contains at
least one literal evaluating to `true`. -/
@[expose] def IsSatisfyingAssignment {n m : ℕ} (φ : ThreeCNF n m) (s' : Fin n → Bool) : Prop :=
  ∀ i : Fin m, ∃ r : ZMod 3, Literal.eval s' (φ i r) = true

/-- Satisfiability of a 3-CNF formula `φ`. -/
@[expose] def IsThreeCNFSatisfiable {n m : ℕ} (φ : ThreeCNF n m) : Prop :=
  ∃ s' : Fin n → Bool, IsSatisfyingAssignment φ s'

/-- A clause-position witness `e : Fin m → ZMod 3` (`main.tex:576, 652`) specifies the position of
a satisfied literal in every clause of `φ` under assignment `s'`. -/
@[expose] def IsClauseWitness {n m : ℕ} (φ : ThreeCNF n m) (s' : Fin n → Bool)
    (e : Fin m → ZMod 3) : Prop :=
  ∀ i : Fin m, Literal.eval s' (φ i (e i)) = true

/-- Every satisfying assignment admits a clause-position witness `e : Fin m → ZMod 3`. -/
theorem exists_clauseWitness_of_satisfying {n m : ℕ} {φ : ThreeCNF n m} {s' : Fin n → Bool}
    (hs : IsSatisfyingAssignment φ s') : ∃ e : Fin m → ZMod 3, IsClauseWitness φ s' e :=
  ⟨fun i => (hs i).choose, fun i => (hs i).choose_spec⟩

/-- Embed a `ThreeCNF n m` into `Cslib.Logic.PL.CNF (Fin n)`. -/
def ThreeCNF.toCNF {n m : ℕ} (φ : ThreeCNF n m) : CNF (Fin n) :=
  List.ofFn fun i : Fin m => List.ofFn fun r : Fin 3 => φ i r

/-- Embed a `ThreeCNF n m` into `Cslib.Logic.PL.CNF ℕ` via `Fin.val`. -/
def ThreeCNF.toNatCNF {n m : ℕ} (φ : ThreeCNF n m) : CNF ℕ :=
  φ.toCNF.relabel Fin.val

/-- Equivalence between `IsThreeCNFSatisfiable φ` and `Cslib.Logic.PL.CNF.Satisfiable φ.toCNF`. -/
theorem isThreeCNFSatisfiable_iff_cslib_satisfiable {n m : ℕ} (φ : ThreeCNF n m) :
    IsThreeCNFSatisfiable φ ↔ φ.toCNF.Satisfiable := by
  constructor
  · rintro ⟨s', hs'⟩
    refine ⟨s', ?_⟩
    rw [CNF.eval_eq_true_iff]
    intro c hc
    simp only [ThreeCNF.toCNF, List.mem_ofFn] at hc
    obtain ⟨i, rfl⟩ := hc
    rw [Clause.eval_eq_true_iff]
    obtain ⟨r, hr⟩ := hs' i
    exact ⟨φ i r, List.mem_ofFn.mpr ⟨r, rfl⟩, by simpa [Literal.eval] using hr⟩
  · rintro ⟨s', hs'⟩
    refine ⟨s', fun i => ?_⟩
    rw [CNF.eval_eq_true_iff] at hs'
    have hc := hs' (List.ofFn fun r : Fin 3 => φ i r) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    rw [Clause.eval_eq_true_iff] at hc
    obtain ⟨l, hl, heval⟩ := hc
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hl
    exact ⟨r, by simpa [Literal.eval] using heval⟩

/-- Equivalence between `IsThreeCNFSatisfiable φ` and membership of `φ.toNatCNF` in
`Cslib.Complexity.ThreeSAT`. -/
theorem isThreeCNFSatisfiable_iff_mem_ThreeSAT {n m : ℕ} (φ : ThreeCNF n m) :
    IsThreeCNFSatisfiable φ ↔ φ.toNatCNF ∈ Cslib.Complexity.ThreeSAT := by
  rw [isThreeCNFSatisfiable_iff_cslib_satisfiable]
  have hlen : ∀ c ∈ φ.toNatCNF, c.length ≤ 3 := by
    intro c hc
    simp only [ThreeCNF.toNatCNF, ThreeCNF.toCNF, CNF.relabel, List.mem_map, List.mem_ofFn] at hc
    obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hc
    simp [Clause.relabel]
  have hrel : φ.toNatCNF.Satisfiable ↔ φ.toCNF.Satisfiable :=
    CNF.satisfiable_relabel Fin.val_injective φ.toCNF
  constructor
  · intro hsat
    exact ⟨hlen, hrel.mpr hsat⟩
  · intro hmem
    exact hrel.mp hmem.2

/-- **Definition 4 (`main.tex:580-582`)**: the set $CP$ of cyclic CNF permutations on an $m$-clause
3-CNF formula, consisting of $m$ independent cyclic shifts in $\mathbb{Z}/3\mathbb{Z}$. -/
abbrev CyclicCNFPerm (m : ℕ) := Fin m → ZMod 3

/-- The cardinality of the set of cyclic CNF permutations is $|CP| = 3^m$ (`main.tex:732, 800`). -/
theorem card_cyclicCNFPerm (m : ℕ) : Fintype.card (CyclicCNFPerm m) = 3 ^ m := by
  simp

/-- Apply a cyclic CNF permutation $\Pi \in CP$ to a 3-CNF formula $\phi$, shifting the literals
in clause $i$ cyclically by $\Pi_i$ (`main.tex:581, 587`). -/
@[expose] def applyCyclicPerm {n m : ℕ} (π : CyclicCNFPerm m) (φ : ThreeCNF n m) :
    ThreeCNF n m :=
  fun i r => φ i (r - π i)

/-- Adjust a clause-position witness $e$ under a cyclic CNF permutation $\Pi$:
$\Pi(e)_i = e_i + \Pi_i \pmod{3}$ (`main.tex:590`). -/
@[expose] def applyCyclicPermWitness {m : ℕ} (π : CyclicCNFPerm m) (e : Fin m → ZMod 3) :
    Fin m → ZMod 3 :=
  fun i => e i + π i

/-- Looking up position $\Pi(e)_i$ in clause $i$ of $\Pi(\phi)$ recovers literal $e_i$ of $\phi$. -/
@[simp]
theorem applyCyclicPerm_applyCyclicPermWitness {n m : ℕ} (π : CyclicCNFPerm m)
    (φ : ThreeCNF n m) (e : Fin m → ZMod 3) (i : Fin m) :
    applyCyclicPerm π φ i (applyCyclicPermWitness π e i) = φ i (e i) := by
  simp [applyCyclicPerm, applyCyclicPermWitness]

/-- Cyclic CNF permutations preserve clause-position witnesses. -/
theorem isClauseWitness_applyCyclicPerm {n m : ℕ} {φ : ThreeCNF n m} {s' : Fin n → Bool}
    {e : Fin m → ZMod 3} (he : IsClauseWitness φ s' e) (π : CyclicCNFPerm m) :
    IsClauseWitness (applyCyclicPerm π φ) s' (applyCyclicPermWitness π e) := by
  intro i
  rw [applyCyclicPerm_applyCyclicPermWitness]
  exact he i

/-- Cyclic CNF permutations preserve satisfiability (`main.tex:590`). -/
theorem isThreeCNFSatisfiable_applyCyclicPerm_iff {n m : ℕ} (π : CyclicCNFPerm m)
    (φ : ThreeCNF n m) :
    IsThreeCNFSatisfiable (applyCyclicPerm π φ) ↔ IsThreeCNFSatisfiable φ := by
  constructor
  · rintro ⟨s', hs'⟩
    refine ⟨s', fun i => ?_⟩
    obtain ⟨r, hr⟩ := hs' i
    exact ⟨r - π i, hr⟩
  · rintro ⟨s', hs'⟩
    refine ⟨s', fun i => ?_⟩
    obtain ⟨r, hr⟩ := hs' i
    refine ⟨r + π i, ?_⟩
    simpa [applyCyclicPerm] using hr

/-! ### 3-SAT ZKP protocol definitions (`main.tex`, Tables 3–4) -/

/-- Embed a Boolean bit into any ring/field as `0` or `1` (`main.tex:618`). -/
@[expose] def bitToField {F : Type*} [Zero F] [One F] (b : Bool) : F :=
  if b then 1 else 0

/-- Key bit-consistency identity for a positive literal: `p = s'_j` in every ring `F`. -/
theorem bitToField_literal_eval_pos {F : Type*} [Ring F] {n : ℕ}
    (s' : Fin n → Bool) (j : Fin n) :
    bitToField (F := F) (Literal.eval s' (j, true)) = bitToField (s' j) := by
  cases h : s' j <;> simp [bitToField, Literal.eval, h]

/-- Key bit-consistency identity for a negated literal: `p + s'_j = 1` in every ring `F`. -/
theorem bitToField_literal_eval_neg {F : Type*} [Ring F] {n : ℕ}
    (s' : Fin n → Bool) (j : Fin n) :
    bitToField (F := F) (Literal.eval s' (j, false)) + bitToField (s' j) = 1 := by
  cases h : s' j <;> simp [bitToField, Literal.eval, h]

/-- The vector $p \in \mathbb{F}_Q^{3m}$ of evaluated bits of the permuted formula $\Pi(\phi)$
under assignment $s'$ (`main.tex`, Table 3, `main.tex:800`). -/
@[expose] def threeSATPermBits {n m : ℕ} {F : Type*} [Zero F] [One F]
    (φ : ThreeCNF n m) (π : CyclicCNFPerm m) (s' : Fin n → Bool) :
    Fin m × ZMod 3 → F :=
  fun ir => bitToField (Literal.eval s' (applyCyclicPerm π φ ir.1 ir.2))

/-- Bob's (P2's) output space in the 3-SAT ZKP (`main.tex:663-668, 721-722`):
for `chall = false` (`0`), P2 outputs `(Π, δ)`; for `chall = true` (`1`), P2 outputs `(f, γ)`. -/
inductive ThreeSATBobOutput (m : ℕ) (F : Type*) where
  /-- Response to challenge `0`: cyclic permutation `π ∈ CP` and consistency keys `δ ∈ F^{3m}`. -/
  | resp0 (π : CyclicCNFPerm m) (δ : Fin m × ZMod 3 → F) : ThreeSATBobOutput m F
  /-- Response to challenge `1`: literal positions `f ∈ {0,1,2}^m` and opening keys `γ ∈ F^m`. -/
  | resp1 (f : Fin m → ZMod 3) (γ : Fin m → F) : ThreeSATBobOutput m F
  deriving DecidableEq

/-- Equivalence between `ThreeSATBobOutput m F` and the disjoint sum of its two response types. -/
def threeSATBobOutputEquiv {m : ℕ} {F : Type*} :
    ThreeSATBobOutput m F ≃
      ((CyclicCNFPerm m × (Fin m × ZMod 3 → F)) ⊕ ((Fin m → ZMod 3) × (Fin m → F))) where
  toFun
    | .resp0 π δ => Sum.inl (π, δ)
    | .resp1 f γ => Sum.inr (f, γ)
  invFun
    | Sum.inl (π, δ) => .resp0 π δ
    | Sum.inr (f, γ) => .resp1 f γ
  left_inv b := by cases b <;> rfl
  right_inv s := by rcases s with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

instance instFintypeThreeSATBobOutput (m : ℕ) (F : Type*) [Fintype F] :
    Fintype (ThreeSATBobOutput m F) :=
  Fintype.ofEquiv _ (threeSATBobOutputEquiv (m := m) (F := F)).symm

instance instNonemptyThreeSATBobOutput (m : ℕ) (F : Type*) [Zero F] :
    Nonempty (ThreeSATBobOutput m F) :=
  ⟨.resp1 (fun _ => 0) (fun _ => 0)⟩

/-- Shared classical randomness of the two honest provers in the 3-SAT ZKP (`main.tex:652`):
`(Π, c', c) ∈ CP × F^n × F^{3m}`. -/
abbrev ThreeSATRandomness (n m : ℕ) (F : Type*) :=
  CyclicCNFPerm m × (Fin n → F) × (Fin m × ZMod 3 → F)

/-- Honest P1's commitment message `(w', w) = (a · s' + c', a · p + c)`
(`main.tex`, Table 4, Step 2). -/
@[expose] def threeSATP1 {n m : ℕ} {F : Type*} [Ring F]
    (φ : ThreeCNF n m) (s' : Fin n → Bool) (ω : ThreeSATRandomness n m F) (a : F) :
    (Fin n → F) × (Fin m × ZMod 3 → F) :=
  (fun j => a * bitToField (s' j) + ω.2.1 j,
   fun ir => a * threeSATPermBits φ ω.1 s' ir + ω.2.2 ir)

/-- Honest P2's response (`main.tex`, Table 4, Step 4):
on `chall = false`, sends `π` and `δ_i = c_i + c'_j` (if `x_j` negated) or `c_i - c'_j` (if not
negated); on `chall = true`, sends `(π(e), γ)` with `γ_i = c_{i, π(e)_i}`. -/
@[expose] def threeSATP2 {n m : ℕ} {F : Type*} [Ring F]
    (φ : ThreeCNF n m) (e : Fin m → ZMod 3) (ω : ThreeSATRandomness n m F) (chall : Bool) :
    ThreeSATBobOutput m F :=
  match chall with
  | false =>
    .resp0 ω.1 (fun ir =>
      let l := applyCyclicPerm ω.1 φ ir.1 ir.2
      if l.2 then ω.2.2 ir - ω.2.1 l.1 else ω.2.2 ir + ω.2.1 l.1)
  | true =>
    let f := applyCyclicPermWitness ω.1 e
    .resp1 f (fun i => ω.2.2 (i, f i))

/-- Verification predicate of the 3-SAT ZKP (`main.tex`, Table 4, Step 5; `main.tex:723-729`). -/
@[expose] def threeSATVerify {n m : ℕ} {F : Type*} [Ring F]
    (φ : ThreeCNF n m) (a : F) (chall : Bool)
    (w : (Fin n → F) × (Fin m × ZMod 3 → F)) (b : ThreeSATBobOutput m F) : Prop :=
  match chall, b with
  | false, .resp0 π δ =>
    ∀ ir : Fin m × ZMod 3,
      let l := applyCyclicPerm π φ ir.1 ir.2
      if l.2 then w.2 ir - w.1 l.1 = δ ir else w.2 ir + w.1 l.1 = a + δ ir
  | true, .resp1 f γ =>
    ∀ i : Fin m, w.2 (i, f i) = a + γ i
  | _, _ => False

instance instDecidableThreeSATVerify {n m : ℕ} {F : Type*} [Ring F] [DecidableEq F]
    (φ : ThreeCNF n m) (a : F) (chall : Bool)
    (w : (Fin n → F) × (Fin m × ZMod 3 → F)) (b : ThreeSATBobOutput m F) :
    Decidable (threeSATVerify φ a chall w b) := by
  unfold threeSATVerify
  cases chall <;> cases b <;> infer_instance

/-- The two-prover game $G^{3SAT}$ over a finite field `F` (`main.tex:718-729`). -/
@[expose] noncomputable def threeSATGame {n m : ℕ} {F : Type*} [Field F] [Fintype F]
    (φ : ThreeCNF n m) :
    TwoProverGame F Bool ((Fin n → F) × (Fin m × ZMod 3 → F)) (ThreeSATBobOutput m F) :=
  uniformGame (threeSATVerify φ)

/-! ### Proposition 6 (`main.tex:687-711`): Perfect Completeness -/

/-- **Proposition 6 (`main.tex:687-711`)**: given any satisfying assignment `s'` and clause witness
`e` for `φ`, honest provers pass verification for every shared randomness `ω` and every query pair
`(a, chall)` over any field `F`. -/
theorem threeSAT_honest_accepts {n m : ℕ} {F : Type*} [Ring F]
    {φ : ThreeCNF n m} {s' : Fin n → Bool} {e : Fin m → ZMod 3}
    (he : IsClauseWitness φ s' e) (ω : ThreeSATRandomness n m F) (a : F) (chall : Bool) :
    threeSATVerify φ a chall (threeSATP1 φ s' ω a) (threeSATP2 φ e ω chall) := by
  cases chall with
  | false =>
    intro ir
    dsimp only [threeSATVerify, threeSATP1, threeSATP2, threeSATPermBits]
    rcases hl : applyCyclicPerm ω.1 φ ir.1 ir.2 with ⟨j, pol⟩
    cases pol with
    | true =>
      simp only [↓reduceIte]
      have hp := bitToField_literal_eval_pos (F := F) s' j
      rw [hp]
      abel
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hp := bitToField_literal_eval_neg (F := F) s' j
      have hlin : a * bitToField (Literal.eval s' (j, false)) + ω.2.2 ir +
          (a * bitToField (s' j) + ω.2.1 j) =
          a * (bitToField (Literal.eval s' (j, false)) + bitToField (s' j)) +
            (ω.2.2 ir + ω.2.1 j) := by
        rw [mul_add]; abel
      rw [hlin, hp, mul_one]
  | true =>
    intro i
    simp only [threeSATP1, threeSATPermBits, applyCyclicPerm_applyCyclicPermWitness, he i,
      bitToField, ↓reduceIte, mul_one]

/-- **Proposition 6 (classical game value)**: whenever `φ` is satisfiable, the classical value of
$G^{3SAT}$ is `1`. -/
theorem threeSAT_perfect_completeness {n m : ℕ} {F : Type*} [Field F] [Fintype F]
    {φ : ThreeCNF n m} (hsat : IsThreeCNFSatisfiable φ) :
    (threeSATGame (F := F) φ).value = 1 := by
  classical
  obtain ⟨s', hs'⟩ := hsat
  obtain ⟨e, he⟩ := exists_clauseWitness_of_satisfying hs'
  let ω₀ : ThreeSATRandomness n m F := (fun _ => 0, fun _ => 0, fun _ => 0)
  have hwin : (threeSATGame (F := F) φ).winProb (threeSATP1 φ s' ω₀) (threeSATP2 φ e ω₀) = 1 := by
    rw [uniform_winProb_eq (threeSATGame φ) rfl]
    have hacc : ∀ (a : F) (chall : Bool),
        (threeSATGame (F := F) φ).accepts a chall
          (threeSATP1 φ s' ω₀ a) (threeSATP2 φ e ω₀ chall) :=
      fun a chall => threeSAT_honest_accepts he ω₀ a chall
    simp only [hacc, ↓reduceIte, Finset.sum_const, card_univ, nsmul_eq_mul, mul_one]
    have hF : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
    have hB : (0 : ℝ) < Fintype.card Bool := Nat.cast_pos.mpr Fintype.card_pos
    field_simp [hF.ne', hB.ne']
  have hle := (threeSATGame (F := F) φ).winProb_le_value (threeSATP1 φ s' ω₀) (threeSATP2 φ e ω₀)
  have hge := (threeSATGame (F := F) φ).value_le_one
  linarith

/-- **Proposition 6 (quantum game value)**: whenever `φ` is satisfiable, the entangled value of
$G^{3SAT}$ is `1`. -/
theorem threeSAT_perfect_completeness_quantum {n m : ℕ} {F : Type*} [Field F] [Fintype F]
    {φ : ThreeCNF n m} (hsat : IsThreeCNFSatisfiable φ) :
    (threeSATGame (F := F) φ).quantumValue = 1 := by
  have h1 : (1 : ℝ) ≤ (threeSATGame (F := F) φ).quantumValue := by
    rw [← threeSAT_perfect_completeness (F := F) hsat]
    exact (threeSATGame (F := F) φ).value_le_quantumValue
  exact le_antisymm (threeSATGame (F := F) φ).quantumValue_le_one h1

/-! ### Proposition 7 (`main.tex:713-765`): Quantum Soundness -/

/-- $G^{3SAT}$ is $3^m$-projective (`main.tex:732`): fixing `(a, chall, w', w)`, every choice of
`π ∈ CP` (for `chall = 0`) or `f ∈ {0, 1, 2}^m` (for `chall = 1`) uniquely determines `δ` or `γ`. -/
theorem threeSATGame_isProjective {n m : ℕ} {F : Type*} [Field F] [Fintype F]
    (φ : ThreeCNF n m) :
    IsProjectiveGame (threeSATGame (F := F) φ) (3 ^ m) := by
  classical
  refine isProjectiveGame_of_card_filter_le (threeSATGame (F := F) φ) fun a chall w => ?_
  cases chall with
  | false =>
    let g : CyclicCNFPerm m → ThreeSATBobOutput m F := fun π =>
      .resp0 π (fun ir =>
        let l := applyCyclicPerm π φ ir.1 ir.2
        if l.2 then w.2 ir - w.1 l.1 else w.2 ir + w.1 l.1 - a)
    have hsub : (univ.filter fun b : ThreeSATBobOutput m F =>
        (threeSATGame (F := F) φ).accepts a false w b) ⊆ univ.image g := by
      intro b hb
      rw [Finset.mem_filter] at hb
      cases b with
      | resp0 π δ =>
        refine Finset.mem_image.mpr ⟨π, Finset.mem_univ π, ?_⟩
        simp only [g]
        congr 1
        funext ir
        have hir := hb.2 ir
        dsimp only at hir ⊢
        cases hpol : (applyCyclicPerm π φ ir.1 ir.2).2
        · simp only [hpol, Bool.false_eq_true, ↓reduceIte] at hir ⊢
          rw [hir]; ring
        · simp only [hpol, ↓reduceIte] at hir ⊢
          exact hir
      | resp1 _ _ =>
        exact False.elim hb.2
    calc
      (univ.filter fun b => (threeSATGame (F := F) φ).accepts a false w b).card
        ≤ (univ.image g).card := Finset.card_le_card hsub
      _ ≤ (univ : Finset (CyclicCNFPerm m)).card := Finset.card_image_le
      _ = 3 ^ m := by simp
  | true =>
    let g : (Fin m → ZMod 3) → ThreeSATBobOutput m F := fun f =>
      .resp1 f (fun i => w.2 (i, f i) - a)
    have hsub : (univ.filter fun b : ThreeSATBobOutput m F =>
        (threeSATGame (F := F) φ).accepts a true w b) ⊆ univ.image g := by
      intro b hb
      rw [Finset.mem_filter] at hb
      cases b with
      | resp0 _ _ =>
        exact False.elim hb.2
      | resp1 f γ =>
        refine Finset.mem_image.mpr ⟨f, Finset.mem_univ f, ?_⟩
        simp only [g]
        congr 1
        funext i
        have hi := hb.2 i
        rw [hi]; ring
    calc
      (univ.filter fun b => (threeSATGame (F := F) φ).accepts a true w b).card
        ≤ (univ.image g).card := Finset.card_le_card hsub
      _ ≤ (univ : Finset (Fin m → ZMod 3)).card := Finset.card_image_le
      _ = 3 ^ m := by simp

/-- Conflicting-clause lemma (`main.tex:734`): if `φ` is unsatisfiable, then for any cyclic
permutation `π ∈ CP` and any clause-position selection `f : Fin m → ZMod 3`, there exist a
variable `j : Fin n` and two clauses `i, i' : Fin m` such that `x_j` appears negated at
`(i, f i)` and unnegated at `(i', f i')` in `π(φ)`. -/
theorem exists_conflicting_clauses_of_unsat {n m : ℕ} {φ : ThreeCNF n m}
    (hunsat : ¬ IsThreeCNFSatisfiable φ) (π : CyclicCNFPerm m) (f : Fin m → ZMod 3) :
    ∃ (j : Fin n) (i i' : Fin m),
      applyCyclicPerm π φ i (f i) = (j, false) ∧
      applyCyclicPerm π φ i' (f i') = (j, true) := by
  classical
  let s' : Fin n → Bool := fun j =>
    decide (∃ i' : Fin m, applyCyclicPerm π φ i' (f i') = (j, true))
  have hunsat_perm : ¬ IsThreeCNFSatisfiable (applyCyclicPerm π φ) := by
    rwa [isThreeCNFSatisfiable_applyCyclicPerm_iff]
  have hnot_sat : ¬ IsSatisfyingAssignment (applyCyclicPerm π φ) s' :=
    fun h => hunsat_perm ⟨s', h⟩
  unfold IsSatisfyingAssignment at hnot_sat
  push Not at hnot_sat
  obtain ⟨i, hi⟩ := hnot_sat
  have hfi : Literal.eval s' (applyCyclicPerm π φ i (f i)) ≠ true := hi (f i)
  rcases hlit : applyCyclicPerm π φ i (f i) with ⟨j, pol⟩
  cases pol with
  | true =>
    have hsj : s' j = true := by
      simp only [s', decide_eq_true_eq]
      exact ⟨i, hlit⟩
    rw [hlit, Literal.eval_mk, hsj] at hfi
    exact absurd rfl hfi
  | false =>
    rw [hlit, Literal.eval_mk] at hfi
    have hsj : s' j = true := by
      cases hval : s' j
      · rw [hval] at hfi; exact absurd rfl hfi
      · rfl
    simp only [s', decide_eq_true_eq] at hsj
    obtain ⟨i', hi'⟩ := hsj
    exact ⟨j, i, i', hlit, hi'⟩

private noncomputable def threeSATExtractPair {n m : ℕ} {F : Type*} [Field F]
    {φ : ThreeCNF n m} (hunsat : ¬ IsThreeCNFSatisfiable φ)
    (b₀ b₁ : ThreeSATBobOutput m F) : F :=
  match b₀, b₁ with
  | .resp0 π δ, .resp1 f γ =>
    let hconf := exists_conflicting_clauses_of_unsat hunsat π f
    let i : Fin m := hconf.choose_spec.choose
    let i' : Fin m := hconf.choose_spec.choose_spec.choose
    δ (i, f i) + δ (i', f i') - γ i - γ i'
  | _, _ => 0

/-- Bob's local challenge-extraction function in $G^{3SAT}_{\mathrm{coup}}$ (`main.tex:755`):
given an unsatisfiable formula `φ`, combines Bob's answers `(π, δ)` and `(f, γ)` at a conflicting
pair of clauses `(i, i')` to recover Alice's challenge
`a = δ_{i, f_i} + δ_{i', f_{i'}} - γ_i - γ_{i'}`. -/
noncomputable def threeSATExtractChallenge {n m : ℕ} {F : Type*} [Field F]
    {φ : ThreeCNF n m} (hunsat : ¬ IsThreeCNFSatisfiable φ)
    (yy' : DistinctPair Bool) (bb' : ThreeSATBobOutput m F × ThreeSATBobOutput m F) : F :=
  if yy'.fst = false then threeSATExtractPair hunsat bb'.1 bb'.2
  else threeSATExtractPair hunsat bb'.2 bb'.1

/-- Algebraic extraction lemma (`main.tex:742-756`): for an unsatisfiable 3-CNF `φ`, any winning
transcript of $G^{3SAT}_{\mathrm{coup}}$ satisfies
`threeSATExtractChallenge hunsat yy' bb' = a`. -/
theorem threeSATCoupled_extract_challenge {n m : ℕ} {F : Type*} [Field F] [Fintype F]
    {φ : ThreeCNF n m} (hunsat : ¬ IsThreeCNFSatisfiable φ)
    (a : F) (yy' : DistinctPair Bool)
    (w : (Fin n → F) × (Fin m × ZMod 3 → F)) (bb' : ThreeSATBobOutput m F × ThreeSATBobOutput m F)
    (hwin : (coupledGame (threeSATGame (F := F) φ)).accepts a yy' w bb') :
    threeSATExtractChallenge hunsat yy' bb' = a := by
  have hcore (b₀ b₁ : ThreeSATBobOutput m F)
      (h0 : threeSATVerify φ a false w b₀) (h1 : threeSATVerify φ a true w b₁) :
      threeSATExtractPair hunsat b₀ b₁ = a := by
    cases b₀ with
    | resp1 _ _ => exact False.elim h0
    | resp0 π δ =>
      cases b₁ with
      | resp0 _ _ => exact False.elim h1
      | resp1 f γ =>
        simp only [threeSATExtractPair]
        let hconf := exists_conflicting_clauses_of_unsat hunsat π f
        let j : Fin n := hconf.choose
        let i : Fin m := hconf.choose_spec.choose
        let i' : Fin m := hconf.choose_spec.choose_spec.choose
        have hspec : applyCyclicPerm π φ i (f i) = (j, false) ∧
            applyCyclicPerm π φ i' (f i') = (j, true) :=
          hconf.choose_spec.choose_spec.choose_spec
        have heq_neg : w.2 (i, f i) + w.1 j = a + δ (i, f i) := by
          have := h0 (i, f i)
          dsimp only at this
          rw [hspec.1] at this
          simpa using this
        have heq_pos : w.2 (i', f i') - w.1 j = δ (i', f i') := by
          have := h0 (i', f i')
          dsimp only at this
          rw [hspec.2] at this
          simpa using this
        have hg_i : w.2 (i, f i) = a + γ i := h1 i
        have hg_i' : w.2 (i', f i') = a + γ i' := h1 i'
        have hsum : w.2 (i, f i) + w.2 (i', f i') = a + δ (i, f i) + δ (i', f i') := by
          calc
            w.2 (i, f i) + w.2 (i', f i')
              = (w.2 (i, f i) + w.1 j) + (w.2 (i', f i') - w.1 j) := by ring
            _ = (a + δ (i, f i)) + δ (i', f i') := by rw [heq_neg, heq_pos]
            _ = a + δ (i, f i) + δ (i', f i') := by ring
        rw [hg_i, hg_i'] at hsum
        calc
          δ (i, f i) + δ (i', f i') - γ i - γ i'
            = (a + δ (i, f i) + δ (i', f i')) - (a + γ i + γ i') := by ring
          _ = ((a + γ i) + (a + γ i')) - (a + γ i + γ i') := by rw [← hsum]
          _ = a := by ring
  rcases hwin with ⟨hw1, hw2⟩
  unfold threeSATExtractChallenge
  cases hf : yy'.fst <;> cases hs : yy'.snd
  · exact absurd (hf.trans hs.symm) yy'.ne
  · simp only [↓reduceIte]
    rw [hf] at hw1; rw [hs] at hw2
    exact hcore bb'.1 bb'.2 hw1 hw2
  · simp only [Bool.true_eq_false, ↓reduceIte]
    rw [hf] at hw1; rw [hs] at hw2
    exact hcore bb'.2 bb'.1 hw2 hw1
  · exact absurd (hf.trans hs.symm) yy'.ne

/-- Coupled-game quantum soundness bound $\omega^*(G^{3SAT}_{\mathrm{coup}}) \le 1 / |F|$
(`main.tex:758`). -/
theorem threeSATCoupled_quantumValue_le {n m : ℕ} {F : Type*} [Field F] [Fintype F]
    {φ : ThreeCNF n m} (hunsat : ¬ IsThreeCNFSatisfiable φ) :
    (coupledGame (threeSATGame (F := F) φ)).quantumValue ≤ (Fintype.card F : ℝ)⁻¹ :=
  quantumValue_le_inv_card_of_bob_determines_alice
    (coupledGame (threeSATGame (F := F) φ)) rfl (threeSATExtractChallenge hunsat)
    (fun a yy' w bb' hwin => threeSATCoupled_extract_challenge hunsat a yy' w bb' hwin)

/-- **Proposition 7 (`main.tex:713-760`)**: when the 3-CNF formula `φ` is unsatisfiable, the
quantum winning probability of $G^{3SAT}$ over any finite field `F` of size $Q = |F|$ satisfies
$$\omega^*(G^{3SAT}) \le \frac{1}{2} + \left(\frac{64 \cdot 3^m}{|F|}\right)^{1/3}.$$ -/
theorem threeSAT_quantum_soundness {n m : ℕ} {F : Type*} [Field F] [Fintype F]
    {φ : ThreeCNF n m} (hunsat : ¬ IsThreeCNFSatisfiable φ) :
    (threeSATGame (F := F) φ).quantumValue ≤
      (1 : ℝ) / 2 + ((64 * (3 : ℝ) ^ m) / (Fintype.card F : ℝ)) ^ ((1 : ℝ) / 3) := by
  have hFpos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hbd := quantumValue_le_of_coupled_le (threeSATGame (F := F) φ) rfl
    (S := 3 ^ m) (by positivity) (threeSATGame_isProjective φ)
    (ε := (Fintype.card F : ℝ)⁻¹) (by positivity) (threeSATCoupled_quantumValue_le hunsat)
  simpa [Fintype.card_bool, div_eq_mul_inv] using hbd

/-- **Proposition 7, exponential soundness specialization (`main.tex:763`)**: if in addition
$|F| \ge 64 \cdot 3^m \cdot 2^{3 k}$, then the single-round quantum soundness error is at most
$\frac{1}{2} + 2^{-k}$. -/
theorem threeSAT_quantum_soundness_exp {n m k : ℕ} {F : Type*} [Field F] [Fintype F]
    {φ : ThreeCNF n m} (hunsat : ¬ IsThreeCNFSatisfiable φ)
    (hQlarge : 64 * 3 ^ m * 2 ^ (3 * k) ≤ Fintype.card F) :
    (threeSATGame (F := F) φ).quantumValue ≤ (1 : ℝ) / 2 + (2 : ℝ) ^ (-(k : ℤ)) := by
  have hFpos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hbase := threeSAT_quantum_soundness (F := F) hunsat
  have hFcast : (64 : ℝ) * (3 : ℝ) ^ m * ((2 : ℝ) ^ k) ^ 3 ≤ (Fintype.card F : ℝ) := by
    have hnat : ((64 * 3 ^ m * 2 ^ (3 * k) : ℕ) : ℝ) ≤ (Fintype.card F : ℝ) := by
      exact_mod_cast hQlarge
    have heq : ((64 * 3 ^ m * 2 ^ (3 * k) : ℕ) : ℝ) =
        64 * (3 : ℝ) ^ m * ((2 : ℝ) ^ k) ^ 3 := by
      push_cast
      rw [mul_comm 3 k, pow_mul]
    linarith
  have hfrac : (64 * (3 : ℝ) ^ m) / (Fintype.card F : ℝ) ≤ ((2 : ℝ) ^ (-(k : ℤ))) ^ 3 := by
    rw [div_le_iff₀ hFpos]
    have hinv : ((2 : ℝ) ^ (-(k : ℤ))) ^ 3 * ((2 : ℝ) ^ k) ^ 3 = 1 := by
      rw [← mul_pow, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity), one_pow]
    calc
      64 * (3 : ℝ) ^ m
        = (64 * (3 : ℝ) ^ m * ((2 : ℝ) ^ k) ^ 3) * ((2 : ℝ) ^ (-(k : ℤ))) ^ 3 := by
          rw [mul_assoc, mul_comm (((2 : ℝ) ^ k) ^ 3), hinv, mul_one]
      _ ≤ (Fintype.card F : ℝ) * ((2 : ℝ) ^ (-(k : ℤ))) ^ 3 :=
          mul_le_mul_of_nonneg_right hFcast (by positivity)
      _ = ((2 : ℝ) ^ (-(k : ℤ))) ^ 3 * (Fintype.card F : ℝ) := mul_comm _ _
  have hrpow : ((64 * (3 : ℝ) ^ m) / (Fintype.card F : ℝ)) ^ ((1 : ℝ) / 3) ≤
      (2 : ℝ) ^ (-(k : ℤ)) := by
    have hcancel : (((2 : ℝ) ^ (-(k : ℤ))) ^ 3) ^ ((1 : ℝ) / 3) = (2 : ℝ) ^ (-(k : ℤ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [← hcancel]
    exact Real.rpow_le_rpow (by positivity) hfrac (by norm_num)
  linarith

/-! ### Proposition 8 (`main.tex:767-886`): Perfect Zero Knowledge -/

section ThreeSATZK

variable {n m : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Case 1 (P1 queried first, then P2): honest-prover final view $\sigma_4$
(`main.tex:810-812`). -/
noncomputable def threeSATHonestViewCase1 {ι₀ ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [Fintype κ₁] [Fintype κ₂]
    (φ : ThreeCNF n m) (s' : Fin n → Bool) (e : Fin m → ZMod 3)
    (V : MaliciousQuantumVerifier F ((Fin n → F) × (Fin m × ZMod 3 → F))
      Bool (ThreeSATBobOutput m F) ι₀ ι₁ ι₂ κ₁ κ₂)
    (ρV : Matrix ι₀ ι₀ ℂ) :=
  twoRoundHonestView (Ω := ThreeSATRandomness n m F) V ρV
    (fun ω a => threeSATP1 φ s' ω a) (fun ω _ chall => threeSATP2 φ e ω chall)

/-- `threeSATHonestViewCase1` maps every density matrix to a valid density matrix. -/
theorem isDensityMatrix_threeSATHonestViewCase1 {ι₀ ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [Fintype κ₁] [Fintype κ₂]
    (φ : ThreeCNF n m) (s' : Fin n → Bool) (e : Fin m → ZMod 3)
    (V : MaliciousQuantumVerifier F ((Fin n → F) × (Fin m × ZMod 3 → F))
      Bool (ThreeSATBobOutput m F) ι₀ ι₁ ι₂ κ₁ κ₂)
    {ρV : Matrix ι₀ ι₀ ℂ} (hρV : IsDensityMatrix ρV) :
    IsDensityMatrix (threeSATHonestViewCase1 φ s' e V ρV) :=
  isDensityMatrix_twoRoundHonestView V hρV _ _

/-- Case 1 (P1 queried first, then P2): witness-independent black-box simulated view
$\tilde{\sigma}_4$ (`main.tex:851-881`). Uses only `φ` and query access to `V`, never `s'` or
`e`. -/
noncomputable def threeSATSimViewCase1 {ι₀ ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [Fintype κ₁] [Fintype κ₂]
    (φ : ThreeCNF n m)
    (V : MaliciousQuantumVerifier F ((Fin n → F) × (Fin m × ZMod 3 → F))
      Bool (ThreeSATBobOutput m F) ι₀ ι₁ ι₂ κ₁ κ₂)
    (ρV : Matrix ι₀ ι₀ ℂ) :=
  twoRoundSimView
    (Ω₁ := fun _ => (Fin n → F) × (Fin m × ZMod 3 → F))
    (Ω₂ := fun _ => Fin m → ZMod 3)
    V ρV
    (fun _ w => w)
    (fun a chall w u =>
      match chall with
      | false =>
        .resp0 u (fun ir =>
          let l := applyCyclicPerm u φ ir.1 ir.2
          if l.2 then w.2 ir - w.1 l.1 else w.2 ir + w.1 l.1 - a)
      | true =>
        .resp1 u (fun i => w.2 (i, u i) - a))

/-- **Proposition 8, Case 1 (`main.tex:767-883`)**: for any satisfying assignment `s'` with clause
witness `e`, any adaptive malicious quantum verifier `V` querying P1 before P2, and any auxiliary
quantum state `ρV`, the honest final view equals the witness-independent simulated view
identically: $\sigma_4 = \tilde{\sigma}_4$. -/
theorem threeSAT_perfect_zk_case1 {ι₀ ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [Fintype κ₁] [Fintype κ₂]
    {φ : ThreeCNF n m} {s' : Fin n → Bool} {e : Fin m → ZMod 3}
    (he : IsClauseWitness φ s' e)
    (V : MaliciousQuantumVerifier F ((Fin n → F) × (Fin m × ZMod 3 → F))
      Bool (ThreeSATBobOutput m F) ι₀ ι₁ ι₂ κ₁ κ₂)
    (ρV : Matrix ι₀ ι₀ ℂ) :
    threeSATHonestViewCase1 φ s' e V ρV = threeSATSimViewCase1 φ V ρV := by
  let eqv (a : F) (chall : Bool) :
      ThreeSATRandomness n m F ≃
        ((Fin n → F) × (Fin m × ZMod 3 → F)) × (Fin m → ZMod 3) :=
    match chall with
    | false =>
      { toFun := fun ω => (threeSATP1 φ s' ω a, ω.1)
        invFun := fun wu =>
          (wu.2, fun j => wu.1.1 j - a * bitToField (s' j),
                 fun ir => wu.1.2 ir - a * threeSATPermBits φ wu.2 s' ir)
        left_inv := fun ⟨π, c', c⟩ => by
          refine Prod.ext rfl (Prod.ext ?_ ?_)
          · funext j; simp only [threeSATP1]; ring
          · funext ir; simp only [threeSATP1]; ring
        right_inv := fun ⟨⟨w', w⟩, u⟩ => by
          refine Prod.ext (Prod.ext ?_ ?_) rfl
          · funext j; simp only [threeSATP1]; ring
          · funext ir; simp only [threeSATP1]; ring }
    | true =>
      { toFun := fun ω => (threeSATP1 φ s' ω a, applyCyclicPermWitness ω.1 e)
        invFun := fun wu =>
          let π : CyclicCNFPerm m := fun i => wu.2 i - e i
          (π, fun j => wu.1.1 j - a * bitToField (s' j),
              fun ir => wu.1.2 ir - a * threeSATPermBits φ π s' ir)
        left_inv := fun ⟨π, c', c⟩ => by
          have hπ : (fun i => applyCyclicPermWitness π e i - e i) = π := by
            funext i; simp [applyCyclicPermWitness]
          refine Prod.ext hπ (Prod.ext ?_ ?_)
          · funext j; simp only [threeSATP1]; ring
          · funext ir; dsimp only; rw [hπ]; simp only [threeSATP1]; ring
        right_inv := fun ⟨⟨w', w⟩, u⟩ => by
          have hu : applyCyclicPermWitness (fun i => u i - e i) e = u := by
            funext i; simp [applyCyclicPermWitness]
          refine Prod.ext (Prod.ext ?_ ?_) hu
          · funext j; simp only [threeSATP1]; ring
          · funext ir; simp only [threeSATP1]; ring }
  refine twoRoundHonestView_eq_simView_of_equiv
    (fun _ => (Fin n → F) × (Fin m × ZMod 3 → F))
    (fun _ => Fin m → ZMod 3) V ρV _ _ _ _ eqv ?_ ?_
  · intro a chall ω
    cases chall <;> rfl
  · intro a chall ω
    cases chall with
    | false =>
      simp only [threeSATP2, eqv, Equiv.coe_fn_mk, threeSATP1, threeSATPermBits]
      congr 1
      funext ir
      rcases hl : applyCyclicPerm ω.1 φ ir.1 ir.2 with ⟨j, pol⟩
      cases pol with
      | true =>
        simp only [↓reduceIte]
        rw [bitToField_literal_eval_pos (F := F) s' j]
        ring
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hneg := bitToField_literal_eval_neg (F := F) s' j
        have hlin : (a * bitToField (Literal.eval s' (j, false)) + ω.2.2 ir) +
            (a * bitToField (s' j) + ω.2.1 j) - a =
            a * (bitToField (Literal.eval s' (j, false)) + bitToField (s' j)) +
              ω.2.2 ir + ω.2.1 j - a := by ring
        rw [hlin, hneg]
        ring
    | true =>
      simp only [threeSATP2, eqv, Equiv.coe_fn_mk, threeSATP1, threeSATPermBits,
        applyCyclicPerm_applyCyclicPermWitness, bitToField]
      congr 1
      funext i
      rw [he i]
      simp

/-- Case 2 (P2 queried first, then P1): honest-prover final view (`main.tex:777, 884`). -/
noncomputable def threeSATHonestViewCase2 {ι₀ ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [Fintype κ₁] [Fintype κ₂]
    (φ : ThreeCNF n m) (s' : Fin n → Bool) (e : Fin m → ZMod 3)
    (V : MaliciousQuantumVerifier Bool (ThreeSATBobOutput m F)
      F ((Fin n → F) × (Fin m × ZMod 3 → F)) ι₀ ι₁ ι₂ κ₁ κ₂)
    (ρV : Matrix ι₀ ι₀ ℂ) :=
  twoRoundHonestView (Ω := ThreeSATRandomness n m F) V ρV
    (fun ω chall => threeSATP2 φ e ω chall) (fun ω _ a => threeSATP1 φ s' ω a)

/-- `threeSATHonestViewCase2` maps every density matrix to a valid density matrix. -/
theorem isDensityMatrix_threeSATHonestViewCase2 {ι₀ ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [Fintype κ₁] [Fintype κ₂]
    (φ : ThreeCNF n m) (s' : Fin n → Bool) (e : Fin m → ZMod 3)
    (V : MaliciousQuantumVerifier Bool (ThreeSATBobOutput m F)
      F ((Fin n → F) × (Fin m × ZMod 3 → F)) ι₀ ι₁ ι₂ κ₁ κ₂)
    {ρV : Matrix ι₀ ι₀ ℂ} (hρV : IsDensityMatrix ρV) :
    IsDensityMatrix (threeSATHonestViewCase2 φ s' e V ρV) :=
  isDensityMatrix_twoRoundHonestView V hρV _ _

end ThreeSATZK

/-- Case 2 simulator round-1 randomness type for 3-SAT, parametrized by `chall : Bool`. -/
abbrev ThreeSATSimCase2Ω₁ (m : ℕ) (F : Type*) : Bool → Type _
  | false => CyclicCNFPerm m × (Fin m × ZMod 3 → F)
  | true => (Fin m → ZMod 3) × (Fin m → F)

/-- Case 2 simulator round-2 randomness type for 3-SAT, parametrized by `chall : Bool`. -/
abbrev ThreeSATSimCase2Ω₂ (n m : ℕ) (F : Type*) : Bool → Type _
  | false => Fin n → F
  | true => (Fin n → F) × (Fin m → F × F)

instance instFintypeThreeSATSimCase2Ω₁ (m : ℕ) (F : Type*) [Fintype F] (chall : Bool) :
    Fintype (ThreeSATSimCase2Ω₁ m F chall) := by
  cases chall
  · exact inferInstanceAs (Fintype (CyclicCNFPerm m × (Fin m × ZMod 3 → F)))
  · exact inferInstanceAs (Fintype ((Fin m → ZMod 3) × (Fin m → F)))

instance instNonemptyThreeSATSimCase2Ω₁ (m : ℕ) (F : Type*) [Zero F] (chall : Bool) :
    Nonempty (ThreeSATSimCase2Ω₁ m F chall) := by
  cases chall
  · exact ⟨(fun _ => 0, fun _ => 0)⟩
  · exact ⟨(fun _ => 0, fun _ => 0)⟩

instance instFintypeThreeSATSimCase2Ω₂ (n m : ℕ) (F : Type*) [Fintype F] (chall : Bool) :
    Fintype (ThreeSATSimCase2Ω₂ n m F chall) := by
  cases chall
  · exact inferInstanceAs (Fintype (Fin n → F))
  · exact inferInstanceAs (Fintype ((Fin n → F) × (Fin m → F × F)))

instance instNonemptyThreeSATSimCase2Ω₂ (n m : ℕ) (F : Type*) [Zero F] (chall : Bool) :
    Nonempty (ThreeSATSimCase2Ω₂ n m F chall) := by
  cases chall
  · exact ⟨fun _ => 0⟩
  · exact ⟨(fun _ => 0, fun _ => (0, 0))⟩

section ThreeSATZK

variable {n m : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Case 2 (P2 queried first, then P1): witness-independent black-box simulated view
(`main.tex:777, 884`). On `chall = 0`, samples uniform `(π, δ)` and after learning `a` samples
uniform `w' ∈ F^n` and sets `w_i = δ_i + w'_j` (unnegated) or `a + δ_i - w'_j` (negated); on
`chall = 1`, samples uniform `(f, γ)` and after learning `a` samples uniform `w' ∈ F^n` and
uniform `w_{i, r}` at the two positions `r ≠ f_i` while setting `w_{i, f_i} = a + γ_i`. -/
noncomputable def threeSATSimViewCase2 {ι₀ ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [Fintype κ₁] [Fintype κ₂]
    (φ : ThreeCNF n m)
    (V : MaliciousQuantumVerifier Bool (ThreeSATBobOutput m F)
      F ((Fin n → F) × (Fin m × ZMod 3 → F)) ι₀ ι₁ ι₂ κ₁ κ₂)
    (ρV : Matrix ι₀ ι₀ ℂ) :=
  twoRoundSimView (ThreeSATSimCase2Ω₁ m F) (ThreeSATSimCase2Ω₂ n m F) V ρV
    (fun chall ω₁ =>
      match chall, ω₁ with
      | false, (π, δ) => .resp0 π δ
      | true, (f, γ) => .resp1 f γ)
    (fun chall a ω₁ ω₂ =>
      match chall, ω₁, ω₂ with
      | false, (π, δ), w' =>
        (w', fun ir =>
          let l := applyCyclicPerm π φ ir.1 ir.2
          if l.2 then δ ir + w' l.1 else a + δ ir - w' l.1)
      | true, (f, γ), (w', u) =>
        (w', fun ir =>
          if ir.2 = f ir.1 then a + γ ir.1
          else if ir.2 = f ir.1 + 1 then (u ir.1).1
          else (u ir.1).2))

/-- Helper: in `ZMod 3`, every element `r` is one of `x`, `x + 1`, or `x + 2`. -/
private theorem zmod3_cases (x r : ZMod 3) : r = x ∨ r = x + 1 ∨ r = x + 2 := by
  have h : r - x = 0 ∨ r - x = 1 ∨ r - x = 2 := by
    generalize r - x = d
    fin_cases d
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases h with h0 | h1 | h2
  · exact Or.inl (sub_eq_zero.mp h0)
  · exact Or.inr (Or.inl (eq_add_of_sub_eq' h1))
  · exact Or.inr (Or.inr (eq_add_of_sub_eq' h2))

/-- **Proposition 8, Case 2 (`main.tex:777, 884`)**: for any satisfying assignment `s'` with clause
witness `e`, any adaptive malicious quantum verifier `V` querying P2 before P1, and any auxiliary
quantum state `ρV`, the honest final view equals the witness-independent simulated view
identically. -/
theorem threeSAT_perfect_zk_case2 {ι₀ ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [Fintype κ₁] [Fintype κ₂]
    {φ : ThreeCNF n m} {s' : Fin n → Bool} {e : Fin m → ZMod 3}
    (he : IsClauseWitness φ s' e)
    (V : MaliciousQuantumVerifier Bool (ThreeSATBobOutput m F)
      F ((Fin n → F) × (Fin m × ZMod 3 → F)) ι₀ ι₁ ι₂ κ₁ κ₂)
    (ρV : Matrix ι₀ ι₀ ℂ) :
    threeSATHonestViewCase2 φ s' e V ρV = threeSATSimViewCase2 φ V ρV := by
  let eqv (chall : Bool) (a : F) :
      ThreeSATRandomness n m F ≃
        ThreeSATSimCase2Ω₁ m F chall × ThreeSATSimCase2Ω₂ n m F chall :=
    match chall with
    | false =>
      { toFun := fun ω =>
          let δ : Fin m × ZMod 3 → F := fun ir =>
            let l := applyCyclicPerm ω.1 φ ir.1 ir.2
            if l.2 then ω.2.2 ir - ω.2.1 l.1 else ω.2.2 ir + ω.2.1 l.1
          let w' : Fin n → F := fun j => a * bitToField (s' j) + ω.2.1 j
          ((ω.1, δ), w')
        invFun := fun ⟨(π, δ), w'⟩ =>
          let c' : Fin n → F := fun j => w' j - a * bitToField (s' j)
          let c : Fin m × ZMod 3 → F := fun ir =>
            let l := applyCyclicPerm π φ ir.1 ir.2
            if l.2 then δ ir + c' l.1 else δ ir - c' l.1
          (π, c', c)
        left_inv := fun ⟨π, c', c⟩ => by
          refine Prod.ext rfl (Prod.ext ?_ ?_)
          · funext j; dsimp only; ring
          · funext ir
            dsimp only
            cases (applyCyclicPerm π φ ir.1 ir.2).2 <;> simp
        right_inv := fun ⟨(π, δ), w'⟩ => by
          refine Prod.ext (Prod.ext rfl ?_) ?_
          · funext ir
            dsimp only
            cases (applyCyclicPerm π φ ir.1 ir.2).2 <;> simp
          · funext j; dsimp only; ring }
    | true =>
      { toFun := fun ω =>
          let f := applyCyclicPermWitness ω.1 e
          let γ : Fin m → F := fun i => ω.2.2 (i, f i)
          let w := threeSATP1 φ s' ω a
          let u : Fin m → F × F := fun i => (w.2 (i, f i + 1), w.2 (i, f i + 2))
          ((f, γ), (w.1, u))
        invFun := fun ⟨(f, γ), (w', u)⟩ =>
          let π : CyclicCNFPerm m := fun i => f i - e i
          let c' : Fin n → F := fun j => w' j - a * bitToField (s' j)
          let w : Fin m × ZMod 3 → F := fun ir =>
            if ir.2 = f ir.1 then a + γ ir.1
            else if ir.2 = f ir.1 + 1 then (u ir.1).1
            else (u ir.1).2
          let c : Fin m × ZMod 3 → F := fun ir => w ir - a * threeSATPermBits φ π s' ir
          (π, c', c)
        left_inv := fun ⟨π, c', c⟩ => by
          have hπ : (fun i => applyCyclicPermWitness π e i - e i) = π := by
            funext i; simp [applyCyclicPermWitness]
          refine Prod.ext hπ (Prod.ext ?_ ?_)
          · funext j; simp only [threeSATP1]; ring
          · funext ⟨i, r⟩
            dsimp only
            rw [hπ]
            rcases zmod3_cases (applyCyclicPermWitness π e i) r with hr | hr | hr
            · subst hr
              simp only [↓reduceIte, threeSATPermBits, applyCyclicPerm_applyCyclicPermWitness,
                he i, bitToField]
              ring
            · subst hr
              have hne : applyCyclicPermWitness π e i + 1 ≠ applyCyclicPermWitness π e i := by
                intro h; have h1 : (1 : ZMod 3) = 0 := by linear_combination h
                exact absurd h1 (by decide)
              simp only [hne, ↓reduceIte, threeSATP1]
              ring
            · subst hr
              have hne0 : applyCyclicPermWitness π e i + 2 ≠ applyCyclicPermWitness π e i := by
                intro h; have h2 : (2 : ZMod 3) = 0 := by linear_combination h
                exact absurd h2 (by decide)
              have hne1 : applyCyclicPermWitness π e i + 2 ≠ applyCyclicPermWitness π e i + 1 := by
                intro h; have h1 : (1 : ZMod 3) = 0 := by linear_combination h
                exact absurd h1 (by decide)
              simp only [hne0, hne1, ↓reduceIte, threeSATP1]
              ring
        right_inv := fun ⟨(f, γ), (w', u)⟩ => by
          have hf : applyCyclicPermWitness (fun i => f i - e i) e = f := by
            funext i; simp [applyCyclicPermWitness]
          refine Prod.ext (Prod.ext hf ?_) (Prod.ext ?_ ?_)
          · funext i
            dsimp only
            rw [hf]
            simp only [↓reduceIte, threeSATPermBits]
            have hlit : applyCyclicPerm (fun i => f i - e i) φ i (f i) = φ i (e i) := by
              simp [applyCyclicPerm]
            rw [hlit, he i, bitToField]
            simp
          · funext j; simp only [threeSATP1]; ring
          · funext i
            dsimp only
            rw [hf]
            have hne1 : f i + 1 ≠ f i := by
              intro h; have h1 : (1 : ZMod 3) = 0 := by linear_combination h
              exact absurd h1 (by decide)
            have hne20 : f i + 2 ≠ f i := by
              intro h; have h2 : (2 : ZMod 3) = 0 := by linear_combination h
              exact absurd h2 (by decide)
            have hne21 : f i + 2 ≠ f i + 1 := by
              intro h; have h1 : (1 : ZMod 3) = 0 := by linear_combination h
              exact absurd h1 (by decide)
            refine Prod.ext ?_ ?_
            · simp only [threeSATP1, hne1, ↓reduceIte]; ring
            · simp only [threeSATP1, hne20, hne21, ↓reduceIte]; ring }
  refine twoRoundHonestView_eq_simView_of_equiv
    (ThreeSATSimCase2Ω₁ m F) (ThreeSATSimCase2Ω₂ n m F) V ρV _ _ _ _ eqv ?_ ?_
  · intro chall a ω
    cases chall <;> rfl
  · intro chall a ω
    cases chall with
    | false =>
      refine Prod.ext rfl ?_
      funext ir
      change (threeSATP1 φ s' ω a).2 ir =
        let l := applyCyclicPerm ω.1 φ ir.1 ir.2
        if l.2 then
          (if l.2 then ω.2.2 ir - ω.2.1 l.1 else ω.2.2 ir + ω.2.1 l.1) +
            (a * bitToField (s' l.1) + ω.2.1 l.1)
        else
          a + (if l.2 then ω.2.2 ir - ω.2.1 l.1 else ω.2.2 ir + ω.2.1 l.1) -
            (a * bitToField (s' l.1) + ω.2.1 l.1)
      dsimp only [threeSATP1, threeSATPermBits]
      rcases hl : applyCyclicPerm ω.1 φ ir.1 ir.2 with ⟨j, pol⟩
      cases pol with
      | true =>
        simp only [↓reduceIte]
        rw [bitToField_literal_eval_pos (F := F) s' j]
        ring
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hneg := bitToField_literal_eval_neg (F := F) s' j
        have hlin : a + (ω.2.2 ir + ω.2.1 j) - (a * bitToField (s' j) + ω.2.1 j) =
            a * (1 - bitToField (s' j)) + ω.2.2 ir := by ring
        have hsub : (1 : F) - bitToField (s' j) = bitToField (Literal.eval s' (j, false)) :=
          (eq_sub_of_add_eq hneg).symm
        rw [hlin, hsub]
    | true =>
      refine Prod.ext rfl ?_
      funext ⟨i, r⟩
      let f := applyCyclicPermWitness ω.1 e
      change (threeSATP1 φ s' ω a).2 (i, r) =
        if r = f i then a + ω.2.2 (i, f i)
        else if r = f i + 1 then (threeSATP1 φ s' ω a).2 (i, f i + 1)
        else (threeSATP1 φ s' ω a).2 (i, f i + 2)
      rcases zmod3_cases (f i) r with hr | hr | hr
      · subst hr
        simp only [↓reduceIte, threeSATP1, threeSATPermBits, f,
          applyCyclicPerm_applyCyclicPermWitness, he i, bitToField, mul_one]
      · subst hr
        have hne : f i + 1 ≠ f i := by
          intro h; have h1 : (1 : ZMod 3) = 0 := by linear_combination h
          exact absurd h1 (by decide)
        simp only [hne, ↓reduceIte]
      · subst hr
        have hne0 : f i + 2 ≠ f i := by
          intro h; have h2 : (2 : ZMod 3) = 0 := by linear_combination h
          exact absurd h2 (by decide)
        have hne1 : f i + 2 ≠ f i + 1 := by
          intro h; have h1 : (1 : ZMod 3) = 0 := by linear_combination h
          exact absurd h1 (by decide)
        simp only [hne0, hne1, ↓reduceIte]

end ThreeSATZK

end Papers.arxiv_2304_09784
