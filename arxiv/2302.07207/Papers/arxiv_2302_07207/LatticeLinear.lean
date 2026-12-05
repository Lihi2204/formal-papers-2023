module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Tanmay Gupta, Sandeep S Kulkarni,
   "Tolerance to Asynchrony in Algorithms for Multiplication and Modulo", arXiv:2302.07207,
   https://arxiv.org/abs/2302.07207. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import CslibFrontier.Computability.Distributed.SelfStabilization.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.WithBot
public import Mathlib.Order.Lattice

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bitstrings, Lattice Linearity, Snap-Stabilization, and Asynchronous DAG Convergence

This module formalizes the foundational framework of Section 2
and Section 3 of *Tolerance to Asynchrony in Algorithms for
Multiplication and Modulo* (`arXiv:2302.07207`, compiled title: *Multiplication and Modulo are
Lattice Linear*):

- MSB-first binary strings (`List Bool`), numeric evaluation `bitVal`, fixed-width encoding
  `natToBitString`, 1-indexed slicing `bitSlice`, `bitAppend`, `bitShiftRight`, and `bitShiftLeft`
  (`main.tex:120-126`).
- The product `<`-lattice on global states (`\label{definition:<-lattice}`, `main.tex:171-177`),
  reusing Mathlib's `Pi.instLattice` (`lt_lattice_iff`, `inf_lattice_apply`, `sup_lattice_apply`).
- Forbidden local states (`\label{definition:forbidden-node}`, `main.tex:193`), lattice-linear
  predicates and problems (`\label{definition:ll-problem}`, `main.tex:199-208`), persistence of
  forbidden states under asynchronous stale reads (`main.tex:212-232`), meet-closure of
  lattice-linear predicates, and the unique-optimal-state supremum theorem (`main.tex:210, 1057`).
- Snap-stabilization (`main.tex:243-245`) and a generic DAG fixpoint stabilization theorem proving
  both worst-case adversarial `Cslib.Distributed.SelfStabilization.SelfStabilizing` and fair
  asynchronous convergence under arbitrary stale reads (`main.tex:150-158`).
-/

public section

namespace Papers.arxiv_2302_07207

open Cslib Cslib.Distributed.SelfStabilization

/-! ## MSB-First Binary Strings (`main.tex:120-126`) -/

/-- Value of a single bit (`false ↦ 0`, `true ↦ 1`). -/
@[expose] def bitNat (b : Bool) : ℕ :=
  if b then 1 else 0

@[simp]
theorem bitNat_false : bitNat false = 0 := rfl

@[simp]
theorem bitNat_true : bitNat true = 1 := rfl

theorem bitNat_lt_two (b : Bool) : bitNat b < 2 := by
  cases b <;> decide

/-- Numeric value of an MSB-first binary string (`[] ↦ 0`, `[b₁, …, bₖ] ↦ ∑ bᵢ 2^(k - i)`). -/
@[expose] def bitVal (bs : List Bool) : ℕ :=
  bs.foldl (fun acc b ↦ 2 * acc + bitNat b) 0

@[simp]
theorem bitVal_nil : bitVal [] = 0 := rfl

@[simp]
theorem bitVal_singleton (b : Bool) : bitVal [b] = bitNat b := by
  simp [bitVal]

theorem foldl_bitVal_eq (acc : ℕ) (bs : List Bool) :
    bs.foldl (fun a b ↦ 2 * a + bitNat b) acc = acc * 2 ^ bs.length + bitVal bs := by
  induction bs generalizing acc with
  | nil => simp [bitVal]
  | cons b tl ih =>
    simp only [List.foldl_cons, List.length_cons, bitVal]
    rw [ih (2 * acc + bitNat b), ih (2 * 0 + bitNat b)]
    simp only [Nat.mul_zero, Nat.zero_add, pow_succ]
    ring

theorem bitVal_cons (b : Bool) (bs : List Bool) :
    bitVal (b :: bs) = bitNat b * 2 ^ bs.length + bitVal bs := by
  simp only [bitVal, List.foldl_cons, Nat.mul_zero, Nat.zero_add]
  exact foldl_bitVal_eq (bitNat b) bs

theorem bitVal_append (xs ys : List Bool) :
    bitVal (xs ++ ys) = bitVal xs * 2 ^ ys.length + bitVal ys := by
  simp only [bitVal, List.foldl_append]
  exact foldl_bitVal_eq (xs.foldl (fun a b ↦ 2 * a + bitNat b) 0) ys

theorem bitVal_append_singleton (xs : List Bool) (b : Bool) :
    bitVal (xs ++ [b]) = 2 * bitVal xs + bitNat b := by
  rw [bitVal_append, List.length_singleton, pow_one, bitVal_singleton, Nat.mul_comm]

theorem bitVal_lt_two_pow (bs : List Bool) : bitVal bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp
  | cons b tl ih =>
    rw [bitVal_cons, List.length_cons, pow_succ]
    have hb : bitNat b ≤ 1 := by cases b <;> decide
    nlinarith

/-- Fixed-width MSB-first binary representation of `n % 2 ^ len` with length `len`. -/
@[expose] def natToBitString : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, n => natToBitString k (n / 2) ++ [decide (n % 2 = 1)]

@[simp]
theorem natToBitString_zero (n : ℕ) : natToBitString 0 n = [] := rfl

@[simp]
theorem natToBitString_succ (k n : ℕ) :
    natToBitString (k + 1) n = natToBitString k (n / 2) ++ [decide (n % 2 = 1)] := rfl

@[simp]
theorem length_natToBitString (len n : ℕ) : (natToBitString len n).length = len := by
  induction len generalizing n with
  | zero => rfl
  | succ k ih => simp [ih]

theorem bitVal_natToBitString (len n : ℕ) : bitVal (natToBitString len n) = n % 2 ^ len := by
  induction len generalizing n with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [natToBitString_succ, bitVal_append_singleton, ih]
    have hbit : bitNat (decide (n % 2 = 1)) = n % 2 := by
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    rw [hbit, pow_succ', Nat.mod_mul]
    omega

theorem bitVal_natToBitString_of_lt {len n : ℕ} (hn : n < 2 ^ len) :
    bitVal (natToBitString len n) = n := by
  rw [bitVal_natToBitString, Nat.mod_eq_of_lt hn]

theorem natToBitString_bitVal (bs : List Bool) : natToBitString bs.length (bitVal bs) = bs := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    rw [List.length_append, List.length_singleton, natToBitString_succ, bitVal_append_singleton]
    have hb : bitNat b < 2 := bitNat_lt_two b
    have hdiv : (2 * bitVal xs + bitNat b) / 2 = bitVal xs := by omega
    have hmod : decide ((2 * bitVal xs + bitNat b) % 2 = 1) = b := by
      cases b <;> simp [bitNat]
    rw [hdiv, hmod, ih]

/-- 1-indexed inclusive bitstring slice `n[i:j]` (`main.tex:120`). -/
@[expose] def bitSlice (bs : List Bool) (i j : ℕ) : List Bool :=
  (bs.drop (i - 1)).take (j + 1 - i)

/-- Appends a single bit to the right end of a bitstring (`append(a, b)`, `main.tex:126`). -/
@[expose] def bitAppend (bs : List Bool) (b : Bool) : List Bool :=
  bs ++ [b]

/-- Deletes the rightmost `k` bits of a bitstring (`a >> k`, `main.tex:126`). -/
@[expose] def bitShiftRight (bs : List Bool) (k : ℕ) : List Bool :=
  bs.take (bs.length - k)

/-- Appends `k` zero bits to the right end of a bitstring (`a << k`, `main.tex:126`). -/
@[expose] def bitShiftLeft (bs : List Bool) (k : ℕ) : List Bool :=
  bs ++ List.replicate k false

theorem bitVal_bitAppend (bs : List Bool) (b : Bool) :
    bitVal (bitAppend bs b) = 2 * bitVal bs + bitNat b :=
  bitVal_append_singleton bs b

theorem bitVal_replicate_false (k : ℕ) : bitVal (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, bitVal_cons, bitNat_false, Nat.zero_mul, Nat.zero_add, ih]

theorem bitVal_bitShiftLeft (bs : List Bool) (k : ℕ) :
    bitVal (bitShiftLeft bs k) = bitVal bs * 2 ^ k := by
  rw [bitShiftLeft, bitVal_append, List.length_replicate, bitVal_replicate_false, Nat.add_zero]

theorem bitVal_bitShiftRight (bs : List Bool) (k : ℕ) :
    bitVal (bitShiftRight bs k) = bitVal bs / 2 ^ k := by
  have hsplit : bs = bs.take (bs.length - k) ++ bs.drop (bs.length - k) :=
    (List.take_append_drop (bs.length - k) bs).symm
  by_cases hk : k ≤ bs.length
  · have hdlen : (bs.drop (bs.length - k)).length = k := by
      simp [List.length_drop]; omega
    conv_rhs => rw [hsplit, bitVal_append, hdlen]
    have hlt : bitVal (bs.drop (bs.length - k)) < 2 ^ k := by
      simpa [hdlen] using bitVal_lt_two_pow (bs.drop (bs.length - k))
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero]
    rfl
  · have hsub : bs.length - k = 0 := by omega
    rw [bitShiftRight, hsub, List.take_zero, bitVal_nil]
    have hlt : bitVal bs < 2 ^ k :=
      lt_of_lt_of_le (bitVal_lt_two_pow bs) (Nat.pow_le_pow_right (by decide) (by omega))
    exact (Nat.div_eq_of_lt hlt).symm

theorem bitSlice_first_half (bs : List Bool) (k : ℕ) :
    bitSlice bs 1 k = bs.take k := by
  simp [bitSlice]

theorem bitSlice_second_half {bs : List Bool} {k : ℕ} (hlen : bs.length = 2 * k) :
    bitSlice bs (k + 1) (2 * k) = bs.drop k := by
  simp only [bitSlice, Nat.add_sub_cancel]
  have hsub : 2 * k + 1 - (k + 1) = k := by omega
  rw [hsub, List.take_of_length_le]
  simp [List.length_drop, hlen]
  omega

theorem bitSlice_append_split {bs : List Bool} {k : ℕ} (hlen : bs.length = 2 * k) :
    bitSlice bs 1 k ++ bitSlice bs (k + 1) (2 * k) = bs := by
  rw [bitSlice_first_half, bitSlice_second_half hlen, List.take_append_drop]

theorem bitVal_split_halves {bs : List Bool} {k : ℕ} (hlen : bs.length = 2 * k) :
    bitVal bs = bitVal (bitSlice bs 1 k) * 2 ^ k + bitVal (bitSlice bs (k + 1) (2 * k)) := by
  conv_lhs => rw [← bitSlice_append_split hlen]
  rw [bitVal_append, bitSlice_second_half hlen, List.length_drop, hlen]
  have hsub : 2 * k - k = k := by omega
  rw [hsub]

/-- `bitSlice bs (r * w + 1) ((r + 1) * w)` extracts the `r`-th `w`-bit chunk of `bs`. -/
theorem bitSlice_chunk (bs : List Bool) (r w : ℕ) :
    bitSlice bs (r * w + 1) ((r + 1) * w) = (bs.drop (r * w)).take w := by
  simp only [bitSlice, Nat.add_sub_cancel]
  congr 1
  have h : (r + 1) * w + 1 - (r * w + 1) = w := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  exact h

theorem bitSlice_merge_adjacent {bs : List Bool} {a b c : ℕ}
    (hab : 1 ≤ a) (hbc : a ≤ b + 1) (hcd : b ≤ c) :
    bitSlice bs a b ++ bitSlice bs (b + 1) c = bitSlice bs a c := by
  simp only [bitSlice]
  have h1 : b + 1 - 1 = (a - 1) + (b + 1 - a) := by omega
  have h2 : c + 1 - a = (b + 1 - a) + (c + 1 - (b + 1)) := by omega
  rw [h1, h2, ← List.drop_drop, List.take_add]

theorem length_bitSlice {bs : List Bool} {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b + 1) (hb : b ≤ bs.length) :
    (bitSlice bs a b).length = b + 1 - a := by
  simp only [bitSlice, List.length_take, List.length_drop]
  omega

/-! ## `<`-Lattice, Forbidden States, and Lattice Linearity (`main.tex:159-232`) -/

/-- Definition 1 (`\label{definition:<-lattice}`, `main.tex:171-175`):
the strict partial order on global states `s : ∀ i, α i` induced by local total orders `<_l`
agrees with Mathlib's product lattice `Pi.instLattice`. -/
theorem lt_lattice_iff {ι : Type*} {α : ι → Type*} [∀ i, LinearOrder (α i)]
    (s s' : ∀ i, α i) :
    s < s' ↔ (∀ i, s i ≤ s' i) ∧ ∃ i, s i < s' i :=
  Pi.lt_def

/-- Componentwise meet in the `<`-lattice (`main.tex:177`). -/
theorem inf_lattice_apply {ι : Type*} {α : ι → Type*} [∀ i, LinearOrder (α i)]
    (s₁ s₂ : ∀ i, α i) (i : ι) :
    (s₁ ⊓ s₂) i = min (s₁ i) (s₂ i) :=
  rfl

/-- Componentwise join in the `<`-lattice (`main.tex:177`). -/
theorem sup_lattice_apply {ι : Type*} {α : ι → Type*} [∀ i, LinearOrder (α i)]
    (s₁ s₂ : ∀ i, α i) (i : ι) :
    (s₁ ⊔ s₂) i = max (s₁ i) (s₂ i) :=
  rfl

/-- Definition 2 (`\label{definition:forbidden-node}`, `main.tex:193`, citing Garg 2020):
node `i` is forbidden in global state `s` with respect to predicate `P` iff `¬ P s` and every
strictly larger global state `s' > s` agreeing with `s` at `i` also falsifies `P`. -/
def Forbidden {ι : Type*} {α : ι → Type*} [∀ i, PartialOrder (α i)]
    (i : ι) (s : ∀ j, α j) (P : (∀ j, α j) → Prop) : Prop :=
  ¬ P s ∧ ∀ s', s < s' → s' i = s i → ¬ P s'

/-- Characterization of `Forbidden` using `≤`. -/
theorem forbidden_iff_forall_le {ι : Type*} {α : ι → Type*} [∀ i, PartialOrder (α i)]
    {i : ι} {s : ∀ j, α j} {P : (∀ j, α j) → Prop} :
    Forbidden i s P ↔ ∀ s', s ≤ s' → s' i = s i → ¬ P s' := by
  constructor
  · rintro ⟨hns, hgt⟩ s' hle heq
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hns
    · exact hgt s' hlt heq
  · intro h
    exact ⟨h s le_rfl rfl, fun s' hlt heq ↦ h s' (le_of_lt hlt) heq⟩

/-- Section 2.5 (`main.tex:212-232`): persistence of `Forbidden` under asynchronous stale reads.
If node `i` observes an earlier snapshot `s' ≤ s` with `s' i = s i` in which it is forbidden, then
node `i` remains forbidden in the actual current state `s`. -/
theorem forbidden_of_le_of_eq {ι : Type*} {α : ι → Type*} [∀ i, PartialOrder (α i)]
    {i : ι} {s' s : ∀ j, α j} {P : (∀ j, α j) → Prop}
    (hle : s' ≤ s) (heq : s' i = s i) (hforb : Forbidden i s' P) :
    Forbidden i s P := by
  rw [forbidden_iff_forall_le] at hforb ⊢
  intro s'' hs'' heq''
  exact hforb s'' (le_trans hle hs'') (heq''.trans heq.symm)

/-- Definition 3 (`\label{definition:ll-problem}`, `main.tex:199-208`):
a predicate `P` is lattice linear with respect to the `<`-lattice on `∀ i, α i` iff every state
falsifying `P` has at least one forbidden node. -/
def IsLatticeLinearPred {ι : Type*} {α : ι → Type*} [∀ i, LinearOrder (α i)]
    (P : (∀ j, α j) → Prop) : Prop :=
  ∀ s, ¬ P s → ∃ i, Forbidden i s P

/-- Problem-level lattice linearity (`\label{definition:ll-problem}`, `main.tex:199-208`):
there exists a family of local total orders inducing a `<`-lattice with respect to which `P` is
lattice linear. -/
def IsLatticeLinearProblem {ι : Type*} {α : ι → Type*}
    (P : (∀ j, α j) → Prop) : Prop :=
  ∃ (ord : ∀ i, LinearOrder (α i)), @IsLatticeLinearPred ι α ord P

/-- Characterization of `IsLatticeLinearProblem`. -/
theorem isLatticeLinearProblem_iff {ι : Type*} {α : ι → Type*} {P : (∀ j, α j) → Prop} :
    IsLatticeLinearProblem P ↔
      ∃ (ord : ∀ i, LinearOrder (α i)), @IsLatticeLinearPred ι α ord P :=
  Iff.rfl

/-- Necessary condition (Garg 2020): every lattice-linear predicate is closed under componentwise
meet `⊓` in the `<`-lattice. -/
theorem meet_closed_of_isLatticeLinearPred {ι : Type*} {α : ι → Type*} [∀ i, LinearOrder (α i)]
    {P : (∀ j, α j) → Prop} (hll : IsLatticeLinearPred P)
    {s₁ s₂ : ∀ j, α j} (h₁ : P s₁) (h₂ : P s₂) :
    P (s₁ ⊓ s₂) := by
  by_contra hnot
  obtain ⟨i, hforb⟩ := hll (s₁ ⊓ s₂) hnot
  rw [forbidden_iff_forall_le] at hforb
  rcases le_total (s₁ i) (s₂ i) with hle | hle
  · exact hforb s₁ inf_le_left (min_eq_left hle).symm h₁
  · exact hforb s₂ inf_le_right (min_eq_right hle).symm h₂

/-- Embedding into `WithTop α` that sends a designated value `topVal` to `⊤` and preserves all
other elements. -/
@[expose] def moveToTopEmbed {α : Type*} [DecidableEq α] (topVal : α) (a : α) : WithTop α :=
  if a = topVal then ⊤ else (a : WithTop α)

private theorem moveToTopEmbed_injective {α : Type*} [DecidableEq α] (topVal : α) :
    Function.Injective (moveToTopEmbed topVal) := by
  intro a b hab
  simp only [moveToTopEmbed] at hab
  split_ifs at hab with ha hb hb
  · exact ha.trans hb.symm
  · exact (WithTop.top_ne_coe hab).elim
  · exact (WithTop.coe_ne_top hab).elim
  · exact WithTop.coe_injective hab

/-- Moves a designated target value `topVal : α` to the unique top of a `LinearOrder α`,
preserving the order on all other elements (`main.tex:210, 1057`). -/
@[instance_reducible]
def linearOrderMoveToTop {α : Type*} (base : LinearOrder α) (topVal : α) : LinearOrder α :=
  let _ : LinearOrder α := base
  LinearOrder.lift' (moveToTopEmbed topVal) (moveToTopEmbed_injective topVal)

/-- Under `linearOrderMoveToTop base topVal`, `topVal` is the maximum element. -/
theorem le_topVal_moveToTop {α : Type*} (base : LinearOrder α) (topVal a : α) :
    @LE.le α (linearOrderMoveToTop base topVal).toLE a topVal := by
  let _ : LinearOrder α := base
  change moveToTopEmbed topVal a ≤ moveToTopEmbed topVal topVal
  simp [moveToTopEmbed]

/-- Unique-optimal-state characterization (`main.tex:210, 1057`):
if `P` holds iff `s = sStar`, then under the per-node `<`-lattice
`fun i ↦ linearOrderMoveToTop (base i) (sStar i)`, `sStar` is the supremum of the state space,
`Forbidden i s P ↔ s i ≠ sStar i`, and `P` is lattice linear. -/
theorem isLatticeLinearPred_of_unique_optimal {ι : Type*} {α : ι → Type*}
    (base : ∀ i, LinearOrder (α i)) {P : (∀ j, α j) → Prop} (sStar : ∀ j, α j)
    (huniq : ∀ s, P s ↔ s = sStar) :
    let ord : ∀ i, LinearOrder (α i) := fun i ↦ linearOrderMoveToTop (base i) (sStar i)
    (∀ (s : ∀ j, α j) (i : ι), @LE.le (α i) (ord i).toLE (s i) (sStar i)) ∧
      (∀ i s, @Forbidden ι α (fun i ↦ (ord i).toPartialOrder) i s P ↔ s i ≠ sStar i) ∧
      @IsLatticeLinearPred ι α ord P := by
  let ord : ∀ i, LinearOrder (α i) := fun i ↦ linearOrderMoveToTop (base i) (sStar i)
  have htop : ∀ (s : ∀ j, α j) (i : ι), @LE.le (α i) (ord i).toLE (s i) (sStar i) :=
    fun s i ↦ le_topVal_moveToTop (base i) (sStar i) (s i)
  have hforb : ∀ i s,
      @Forbidden ι α (fun i ↦ (ord i).toPartialOrder) i s P ↔ s i ≠ sStar i := by
    intro i s
    rw [@forbidden_iff_forall_le ι α (fun i ↦ (ord i).toPartialOrder)]
    constructor
    · intro hf heq
      exact hf sStar (htop s) heq.symm ((huniq sStar).2 rfl)
    · intro hne s' _ heq hp
      rw [huniq] at hp
      subst hp
      exact hne heq.symm
  refine ⟨htop, hforb, fun s hns ↦ ?_⟩
  have hne : s ≠ sStar := fun h ↦ hns ((huniq s).2 h)
  have hex : ∃ i, s i ≠ sStar i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  exact ⟨i, (hforb i s).2 hi⟩

/-- A predicate with a unique optimal state defines a lattice-linear problem. -/
theorem isLatticeLinearProblem_of_unique_optimal {ι : Type*} {α : ι → Type*}
    (base : ∀ i, LinearOrder (α i)) {P : (∀ j, α j) → Prop} (sStar : ∀ j, α j)
    (huniq : ∀ s, P s ↔ s = sStar) :
    IsLatticeLinearProblem P :=
  ⟨fun i ↦ linearOrderMoveToTop (base i) (sStar i),
    (isLatticeLinearPred_of_unique_optimal base sStar huniq).2.2⟩

/-! ## Snap-Stabilization and Generic DAG Stabilization (`main.tex:150-158, 243-245`) -/

/-- Definition 4 (`main.tex:243-245`, citing Bui et al. 1999):
an LTS is *snap-stabilizing* with respect to a trace-step specification `StepSpec` and target set
`Legitimate` iff from every arbitrary initial state `s₀`, every infinite execution obeys `StepSpec`
at every step and converges to (and remains in) `Legitimate`. -/
structure IsSnapStabilizing {State Label : Type*}
    (lts : LTS State Label) (StepSpec : State → Label → State → Prop)
    (Legitimate : Set State) : Prop where
  /-- Every transition of the algorithm obeys the specification. -/
  step_follows_spec : ∀ ⦃s μ s'⦄, lts.Tr s μ s' → StepSpec s μ s'
  /-- Starting from any arbitrary state, an infinite execution exists and stays within the
  self-stabilizing specification. -/
  self_stabilizing : SelfStabilizing lts Legitimate

/-- Every infinite execution of a snap-stabilizing LTS starting from any arbitrary state obeys
`StepSpec` at every step and reaches `Legitimate` in finitely many steps. -/
theorem IsSnapStabilizing.omegaExecution_spec_and_converges {State Label : Type*}
    {lts : LTS State Label} {StepSpec : State → Label → State → Prop} {Legitimate : Set State}
    (h : IsSnapStabilizing lts StepSpec Legitimate)
    {ss : ωSequence State} {μs : ωSequence Label}
    (hexec : lts.OmegaExecution ss μs) :
    (∀ k, StepSpec (ss k) (μs k) (ss (k + 1))) ∧ ∃ k₀, ∀ k ≥ k₀, ss k ∈ Legitimate :=
  ⟨fun k ↦ h.step_follows_spec (hexec k), h.self_stabilizing.eventually_legitimate hexec⟩

/-- A finite DAG of node-local guarded fixpoint update rules over coordinates `V`.
Each variable `v : V` has a DAG depth `depth v ≤ maxDepth`; its guard `enabled v` depends only on
`s v` and strictly lower-depth coordinates, its update `nextVal v` depends only on strictly
lower-depth coordinates, executing `v` disables `v`, and when all lower-depth coordinates hold
their target values, `v` is enabled iff `s v ≠ target v` with `nextVal v = target v`. -/
structure DagFixpointSystem (V : Type*) (Val : V → Type*) where
  /-- Maximum DAG depth across all coordinates. -/
  maxDepth : ℕ
  /-- Acyclic depth assigned to each coordinate. -/
  depth : V → ℕ
  /-- Every coordinate has depth at most `maxDepth`. -/
  depth_le : ∀ v, depth v ≤ maxDepth
  /-- Local guard determining whether coordinate `v` is enabled to update in state `s`. -/
  enabled : V → (∀ u, Val u) → Prop
  /-- New value written to coordinate `v` when it executes in state `s`. -/
  nextVal : (v : V) → (∀ u, Val u) → Val v
  /-- Unique optimal fixpoint state. -/
  target : ∀ u, Val u
  /-- `enabled v` depends only on `v` itself and coordinates of strictly smaller depth. -/
  enabled_depends_lt : ∀ v s₁ s₂,
    s₁ v = s₂ v → (∀ u, depth u < depth v → s₁ u = s₂ u) → (enabled v s₁ ↔ enabled v s₂)
  /-- `nextVal v` depends only on coordinates of strictly smaller depth. -/
  nextVal_depends_lt : ∀ v s₁ s₂,
    (∀ u, depth u < depth v → s₁ u = s₂ u) → nextVal v s₁ = nextVal v s₂
  /-- Executing an enabled coordinate `v` immediately disables `v`. -/
  not_enabled_after_update : ∀ [DecidableEq V] (v : V) (s : ∀ u, Val u),
    enabled v s → ¬ enabled v (Function.update s v (nextVal v s))
  /-- Once all lower-depth dependencies hold their target values, `v` is enabled iff it disagrees
  with `target v`. -/
  enabled_at_deps_target : ∀ v s,
    (∀ u, depth u < depth v → s u = target u) → (enabled v s ↔ s v ≠ target v)
  /-- Once all lower-depth dependencies hold their target values, `nextVal v` equals `target v`. -/
  nextVal_at_deps_target : ∀ v s,
    (∀ u, depth u < depth v → s u = target u) → nextVal v s = target v

namespace DagFixpointSystem

variable {V : Type*} {Val : V → Type*} (sys : DagFixpointSystem V Val)

/-- A global state has no enabled coordinate iff it equals `sys.target`. -/
theorem all_not_enabled_iff_eq_target (s : ∀ u, Val u) :
    (∀ v, ¬ sys.enabled v s) ↔ s = sys.target := by
  constructor
  · intro hnone
    have hdepth : ∀ d, ∀ v, sys.depth v ≤ d → s v = sys.target v := by
      intro d
      induction d with
      | zero =>
        intro v hv
        have hdeps : ∀ u, sys.depth u < sys.depth v → s u = sys.target u := fun u hu ↦ by omega
        have he := sys.enabled_at_deps_target v s hdeps
        by_contra hne
        exact hnone v (he.2 hne)
      | succ d ih =>
        intro v hv
        have hdeps : ∀ u, sys.depth u < sys.depth v → s u = sys.target u :=
          fun u hu ↦ ih u (by omega)
        have he := sys.enabled_at_deps_target v s hdeps
        by_contra hne
        exact hnone v (he.2 hne)
    exact funext fun v ↦ hdepth sys.maxDepth v (sys.depth_le v)
  · rintro rfl v
    have hdeps : ∀ u, sys.depth u < sys.depth v → sys.target u = sys.target u := fun _ _ ↦ rfl
    rw [sys.enabled_at_deps_target v sys.target hdeps]
    exact not_not.2 rfl

/-- Central-daemon LTS for `sys`: `some v` updates an enabled coordinate `v`, while `none` is an
idle stutter available only in the legitimate target state `sys.target`. -/
def toLTS [DecidableEq V] : LTS (∀ u, Val u) (Option V) where
  Tr s μ s' :=
    match μ with
    | some v => sys.enabled v s ∧ s' = Function.update s v (sys.nextVal v s)
    | none => s = sys.target ∧ s' = s

/-- Weighted natural-number potential proving worst-case termination of `sys.toLTS` without
fairness. Each enabled coordinate `v` contributes `(|V| + 1) ^ (maxDepth - depth v)`. -/
noncomputable def potential [Fintype V] (s : ∀ u, Val u) : ℕ := by
  classical
  exact ∑ v : V,
    if sys.enabled v s then (Fintype.card V + 1) ^ (sys.maxDepth - sys.depth v) else 0

private theorem potential_lt_of_step [Fintype V] [DecidableEq V]
    {s : ∀ u, Val u} {v : V} (hen : sys.enabled v s) :
    sys.potential (Function.update s v (sys.nextVal v s)) < sys.potential s := by
  classical
  set s' := Function.update s v (sys.nextVal v s)
  set B := Fintype.card V + 1
  set D := sys.maxDepth
  have hB_pos : 0 < B := Nat.succ_pos _
  have hdv : sys.depth v ≤ D := sys.depth_le v
  let f (st : ∀ u, Val u) (u : V) : ℕ := if sys.enabled u st then B ^ (D - sys.depth u) else 0
  change (∑ u : V, f s' u) < (∑ u : V, f s u)
  let S_le : Finset V := Finset.univ.filter fun u ↦ sys.depth u ≤ sys.depth v
  let S_gt : Finset V := Finset.univ.filter fun u ↦ sys.depth v < sys.depth u
  have hpart : ∀ st, (∑ u : V, f st u) = (∑ u ∈ S_le, f st u) + (∑ u ∈ S_gt, f st u) := by
    intro st
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u ↦ sys.depth u ≤ sys.depth v)]
    congr 1
    apply Finset.sum_congr
    · ext u; simp [S_gt]
    · intro _ _; rfl
  rw [hpart s', hpart s]
  have hv_mem : v ∈ S_le := by simp [S_le]
  have hle_eq : ∀ u ∈ S_le.erase v, f s' u = f s u := by
    intro u hu
    have hne : u ≠ v := (Finset.mem_erase.1 hu).1
    have hdu : sys.depth u ≤ sys.depth v := (Finset.mem_filter.1 (Finset.mem_erase.1 hu).2).2
    have heq_u : s' u = s u := Function.update_of_ne hne _ _
    have hdeps : ∀ w, sys.depth w < sys.depth u → s' w = s w := fun w hw ↦ by
      have hwne : w ≠ v := fun h ↦ by subst h; omega
      exact Function.update_of_ne hwne _ _
    have hiff : sys.enabled u s' ↔ sys.enabled u s := sys.enabled_depends_lt u s' s heq_u hdeps
    simp only [f, hiff]
  have hsum_le_s' : ∑ u ∈ S_le, f s' u = ∑ u ∈ S_le.erase v, f s u := by
    rw [← Finset.add_sum_erase S_le (f s') hv_mem]
    have hfv' : f s' v = 0 := by
      simp [f, s', sys.not_enabled_after_update v s hen]
    rw [hfv', Nat.zero_add]
    exact Finset.sum_congr rfl hle_eq
  have hsum_le_s : ∑ u ∈ S_le, f s u = B ^ (D - sys.depth v) + ∑ u ∈ S_le.erase v, f s u := by
    rw [← Finset.add_sum_erase S_le (f s) hv_mem]
    simp [f, hen]
  have hgt_bound : ∑ u ∈ S_gt, f s' u < B ^ (D - sys.depth v) := by
    by_cases hgt_empty : S_gt = ∅
    · rw [hgt_empty, Finset.sum_empty]
      exact pow_pos hB_pos _
    · obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.2 hgt_empty
      have hdv_lt_D : sys.depth v < D :=
        lt_of_lt_of_le (Finset.mem_filter.1 hw).2 (sys.depth_le w)
      have hpow_split : B ^ (D - sys.depth v) = B * B ^ (D - sys.depth v - 1) := by
        have hsub : D - sys.depth v = (D - sys.depth v - 1) + 1 := by omega
        conv_lhs => rw [hsub]
        rw [pow_succ']
      have hterm : ∀ u ∈ S_gt, f s' u ≤ B ^ (D - sys.depth v - 1) := by
        intro u hu
        have hdu : sys.depth v < sys.depth u := (Finset.mem_filter.1 hu).2
        simp only [f]
        split_ifs
        · exact Nat.pow_le_pow_right hB_pos (by omega)
        · exact Nat.zero_le _
      have hcard : S_gt.card < B := by
        have hsub : S_gt.card ≤ Fintype.card V := Finset.card_le_univ S_gt
        omega
      calc
        ∑ u ∈ S_gt, f s' u ≤ ∑ _u ∈ S_gt, B ^ (D - sys.depth v - 1) := Finset.sum_le_sum hterm
        _ = S_gt.card * B ^ (D - sys.depth v - 1) := by simp
        _ < B * B ^ (D - sys.depth v - 1) :=
          Nat.mul_lt_mul_of_pos_right hcard (pow_pos hB_pos _)
        _ = B ^ (D - sys.depth v) := hpow_split.symm
  rw [hsum_le_s', hsum_le_s]
  omega

/-- Every finite `DagFixpointSystem` is worst-case self-stabilizing in the sense of Dijkstra
(`Cslib.Distributed.SelfStabilization.SelfStabilizing`), with zero fairness assumptions. -/
theorem selfStabilizing_toLTS [Finite V] [DecidableEq V] :
    SelfStabilizing sys.toLTS {sys.target} where
  closed := by
    rintro s hs μ s' htr
    rw [Set.mem_singleton_iff] at hs ⊢
    subst hs
    cases μ with
    | none => exact htr.2
    | some v =>
      have hno := (sys.all_not_enabled_iff_eq_target sys.target).2 rfl v
      exact (hno htr.1).elim
  no_terminal := by
    intro s hterm
    by_cases hs : s = sys.target
    · exact hterm none s ⟨hs, rfl⟩
    · have hex : ∃ v, sys.enabled v s := by
        by_contra hno
        push Not at hno
        exact hs ((sys.all_not_enabled_iff_eq_target s).1 hno)
      obtain ⟨v, hv⟩ := hex
      exact hterm (some v) (Function.update s v (sys.nextVal v s)) ⟨hv, rfl⟩
  converges := by
    let _ : Fintype V := Fintype.ofFinite V
    refine Subrelation.wf (r := InvImage (· < ·) sys.potential) ?_ (InvImage.wf _ wellFounded_lt)
    rintro s' s ⟨hnot, μ, htr⟩
    cases μ with
    | none => exact (hnot htr.1).elim
    | some v =>
      rcases htr with ⟨hen, rfl⟩
      exact sys.potential_lt_of_step hen

/-- Every finite `DagFixpointSystem` is snap-stabilizing (`main.tex:243-245`): from any arbitrary
initial state, every step follows the guarded rule relation and converges to `{sys.target}`. -/
theorem isSnapStabilizing_toLTS [Finite V] [DecidableEq V] :
    IsSnapStabilizing sys.toLTS sys.toLTS.Tr {sys.target} where
  step_follows_spec _ _ _ htr := htr
  self_stabilizing := sys.selfStabilizing_toLTS

/-- Asynchronous stale-read execution model (`main.tex:150-158`): at each step `t`, the scheduled
coordinate `v = sched t` reads a snapshot `snap t` whose value at `v` is current (`ss t v`) and
whose value at every other coordinate `u` comes from some earlier state `ss τ u` (`τ ≤ t`).
If `v` is enabled in `snap t`, `v` updates to `nextVal v (snap t)`; otherwise `ss` stays unchanged.
All coordinates `u ≠ v` remain unchanged. -/
def IsAsyncExecution [DecidableEq V]
    (ss : ℕ → ∀ u, Val u) (sched : ℕ → V) (snap : ℕ → ∀ u, Val u) : Prop :=
  ∀ t,
    (snap t (sched t) = ss t (sched t)) ∧
    (∀ u, ∃ τ ≤ t, snap t u = ss τ u) ∧
    (sys.enabled (sched t) (snap t) →
      ss (t + 1) = Function.update (ss t) (sched t) (sys.nextVal (sched t) (snap t))) ∧
    (¬ sys.enabled (sched t) (snap t) → ss (t + 1) = ss t)

/-- Fairness of a schedule: every coordinate is scheduled infinitely often. -/
def IsFairSchedule (sched : ℕ → V) : Prop :=
  ∀ v T, ∃ t ≥ T, sched t = v

/-- Eventual freshness of asynchronous reads: for every timestamp `T`, there is `T' ≥ T` after
which every read reflects values from at or after `T`. -/
def IsEventuallyFresh (ss : ℕ → ∀ u, Val u) (snap : ℕ → ∀ u, Val u) : Prop :=
  ∀ T, ∃ T' ≥ T, ∀ t ≥ T', ∀ u, ∃ τ, T ≤ τ ∧ τ ≤ t ∧ snap t u = ss τ u

/-- Asynchronous convergence under arbitrary stale reads (`main.tex:150-158, 212-232`):
starting from any arbitrary initial state `ss 0`, every fair, eventually-fresh asynchronous
execution of a finite `DagFixpointSystem` converges permanently to `sys.target`. -/
theorem async_converges [Finite V] [DecidableEq V]
    {ss : ℕ → ∀ u, Val u} {sched : ℕ → V} {snap : ℕ → ∀ u, Val u}
    (hexec : sys.IsAsyncExecution ss sched snap)
    (hfair : IsFairSchedule sched)
    (hfresh : IsEventuallyFresh ss snap) :
    ∃ T, ∀ t ≥ T, ss t = sys.target := by
  let _ : Fintype V := Fintype.ofFinite V
  have hlevel : ∀ d, ∃ T, ∀ t ≥ T, ∀ v, sys.depth v ≤ d → ss t v = sys.target v := by
    intro d
    induction d with
    | zero =>
      have hv_stab : ∀ v : V, sys.depth v = 0 → ∃ Tv, ∀ t ≥ Tv, ss t v = sys.target v := by
        intro v hv
        obtain ⟨t₀, _, hsched⟩ := hfair v 0
        refine ⟨t₀ + 1, ?_⟩
        intro t ht
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
        induction k with
        | zero =>
          simp only [Nat.add_zero]
          have hstep := hexec t₀
          have hdeps : ∀ u, sys.depth u < sys.depth v → snap t₀ u = sys.target u := fun u hu ↦ by
            omega
          rw [hsched] at hstep
          rcases hstep with ⟨hself, _, hupd_pos, hupd_neg⟩
          have hen_iff := sys.enabled_at_deps_target v (snap t₀) hdeps
          have hnxt := sys.nextVal_at_deps_target v (snap t₀) hdeps
          by_cases hval : ss t₀ v = sys.target v
          · have hnot : ¬ sys.enabled v (snap t₀) := by rw [hen_iff, hself]; exact not_not.2 hval
            rw [hupd_neg hnot, hval]
          · have hen : sys.enabled v (snap t₀) := by rw [hen_iff, hself]; exact hval
            rw [hupd_pos hen, Function.update_self, hnxt]
        | succ k ih =>
          have hcur : ss (t₀ + 1 + k) v = sys.target v := ih (by omega)
          have hstep := hexec (t₀ + 1 + k)
          by_cases heq : sched (t₀ + 1 + k) = v
          · have hdeps : ∀ u, sys.depth u < sys.depth v → snap (t₀ + 1 + k) u = sys.target u :=
              fun u hu ↦ by omega
            rw [heq] at hstep
            rcases hstep with ⟨hself, _, _, hupd_neg⟩
            have hnot : ¬ sys.enabled v (snap (t₀ + 1 + k)) := by
              rw [sys.enabled_at_deps_target v _ hdeps, hself, hcur]; exact not_not.2 rfl
            change ss (t₀ + 1 + k + 1) v = sys.target v
            rw [hupd_neg hnot, hcur]
          · rcases hstep with ⟨_, _, hupd_pos, hupd_neg⟩
            change ss (t₀ + 1 + k + 1) v = sys.target v
            by_cases hen : sys.enabled (sched (t₀ + 1 + k)) (snap (t₀ + 1 + k))
            · rw [hupd_pos hen, Function.update_of_ne (Ne.symm heq), hcur]
            · rw [hupd_neg hen, hcur]
      classical
      let f : V → ℕ := fun v ↦
        if h : sys.depth v = 0 then (hv_stab v h).choose else 0
      refine ⟨Finset.univ.sup f, fun t ht v hv ↦ ?_⟩
      have hv0 : sys.depth v = 0 := Nat.le_zero.1 hv
      have hle : f v ≤ Finset.univ.sup f := Finset.le_sup (f := f) (Finset.mem_univ v)
      have hfv : f v = (hv_stab v hv0).choose := by simp [f, hv0]
      exact (hv_stab v hv0).choose_spec t (by omega)
    | succ d ih =>
      obtain ⟨Td, hTd⟩ := ih
      obtain ⟨T', hT'ge, hT'⟩ := hfresh Td
      have hsnap_lt : ∀ t ≥ T', ∀ u, sys.depth u ≤ d → snap t u = sys.target u := by
        intro t ht u hu
        obtain ⟨τ, hτge, _, hsnap⟩ := hT' t ht u
        rw [hsnap]
        exact hTd τ hτge u hu
      have hv_stab : ∀ v : V, sys.depth v = d + 1 → ∃ Tv, ∀ t ≥ Tv, ss t v = sys.target v := by
        intro v hv
        obtain ⟨t₀, ht₀ge, hsched⟩ := hfair v T'
        refine ⟨t₀ + 1, ?_⟩
        intro t ht
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
        induction k with
        | zero =>
          simp only [Nat.add_zero]
          have hstep := hexec t₀
          have hdeps : ∀ u, sys.depth u < sys.depth v → snap t₀ u = sys.target u :=
            fun u hu ↦ hsnap_lt t₀ ht₀ge u (by omega)
          rw [hsched] at hstep
          rcases hstep with ⟨hself, _, hupd_pos, hupd_neg⟩
          have hen_iff := sys.enabled_at_deps_target v (snap t₀) hdeps
          have hnxt := sys.nextVal_at_deps_target v (snap t₀) hdeps
          by_cases hval : ss t₀ v = sys.target v
          · have hnot : ¬ sys.enabled v (snap t₀) := by rw [hen_iff, hself]; exact not_not.2 hval
            rw [hupd_neg hnot, hval]
          · have hen : sys.enabled v (snap t₀) := by rw [hen_iff, hself]; exact hval
            rw [hupd_pos hen, Function.update_self, hnxt]
        | succ k ihk =>
          have hcur : ss (t₀ + 1 + k) v = sys.target v := ihk (by omega)
          have hstep := hexec (t₀ + 1 + k)
          by_cases heq : sched (t₀ + 1 + k) = v
          · have hdeps : ∀ u, sys.depth u < sys.depth v → snap (t₀ + 1 + k) u = sys.target u :=
              fun u hu ↦ hsnap_lt (t₀ + 1 + k) (by omega) u (by omega)
            rw [heq] at hstep
            rcases hstep with ⟨hself, _, _, hupd_neg⟩
            have hnot : ¬ sys.enabled v (snap (t₀ + 1 + k)) := by
              rw [sys.enabled_at_deps_target v _ hdeps, hself, hcur]; exact not_not.2 rfl
            change ss (t₀ + 1 + k + 1) v = sys.target v
            rw [hupd_neg hnot, hcur]
          · rcases hstep with ⟨_, _, hupd_pos, hupd_neg⟩
            change ss (t₀ + 1 + k + 1) v = sys.target v
            by_cases hen : sys.enabled (sched (t₀ + 1 + k)) (snap (t₀ + 1 + k))
            · rw [hupd_pos hen, Function.update_of_ne (Ne.symm heq), hcur]
            · rw [hupd_neg hen, hcur]
      classical
      let f : V → ℕ := fun v ↦
        if h : sys.depth v = d + 1 then (hv_stab v h).choose else Td
      refine ⟨max Td (Finset.univ.sup f), fun t ht v hv ↦ ?_⟩
      by_cases hle : sys.depth v ≤ d
      · exact hTd t (le_trans (le_max_left _ _) ht) v hle
      · have hveq : sys.depth v = d + 1 := by omega
        have hsup : f v ≤ Finset.univ.sup f := Finset.le_sup (f := f) (Finset.mem_univ v)
        have hfv : f v = (hv_stab v hveq).choose := by simp [f, hveq]
        have htge : (hv_stab v hveq).choose ≤ t := by
          have := le_trans hsup (le_max_right Td _)
          omega
        exact (hv_stab v hveq).choose_spec t htge
  obtain ⟨T, hT⟩ := hlevel sys.maxDepth
  exact ⟨T, fun t ht ↦ funext fun v ↦ hT t ht v (sys.depth_le v)⟩

end DagFixpointSystem

end Papers.arxiv_2302_07207
