module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksei Udovenko, "DenseQMC: an efficient
   bit-slice implementation of the Quine-McCluskey algorithm", arXiv:2302.10083,
   https://arxiv.org/abs/2302.10083. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Composition
public import Papers.arxiv_2302_10083.ClassicQMC
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Boolean Circuit Implementation of Quine-McCluskey (Algorithm 2, Theorem 1, Lemma 1)

Formalizes the first part of Section 4.1 (`main.tex:586-689`) of `arXiv:2302.10083` over the
canonical De Morgan Boolean circuit carrier
`Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature`:

* Exact gate counting (`countOp`, `orGateCount`, `notGateCount`, `andGateCount`, `constGateCount`).
* Elementary 2-gate `Merge` and 3-gate `Reduce` circuits on `TernaryTriple n`.
* **Algorithm 2** (, `qmcBoolCircuit`) and **Theorem 1** (`main.tex:611-619`),
  computing all prime implicants of any `f : Cslib.BooleanFunction n` using exactly `3^(n-1) · n`
  OR gates, `3^(n-1) · n` NOT gates, `3^n · n` AND gates, and `0` constant gates.
* **Lemma 1** (`main.tex:662-689`): public counterexamples to the literal `⋀`-formula and to the
  iteration-`w` index in item (2), together with the repaired characterization (`mergeAllSpec`,
  `reduceAllSpec`) linking Algorithm 1 and Algorithm 2.

## Main definitions

* `countOp`, `orGateCount`, `notGateCount`, `andGateCount`, `constGateCount`: exact gate counters.
* `TernaryTriple`, `mergeTripleCircuit`, `reduceTripleCircuit`: elementary triple circuits.
* `qmcBoolCircuit`, `qmcBoolPrefixCircuit`: Boolean circuit for Algorithm 2.
* `mergeAllSpec`, `reduceAllSpec`, `reduceAllLiteralAnd`: Lemma 1 specifications.

## Main results

* `theorem1_qmc_boolean_circuit`: **Theorem 1** (`main.tex:611-613`).
* `lemma1_literal_and_counterexample`, `lemma1_literal_and_empty_counterexample`,
  `lemma1_iter_w_index_counterexample`: counterexamples to the literal Lemma 1 wording.
* `lemma1_mergeAll_equiv`, `lemma1_reduceAll_equiv`: repaired **Lemma 1** (`main.tex:662-686`).
-/

public section

namespace Papers.arxiv_2302_10083

open Cslib.Circuits

/-! ### Gate counting for De Morgan Boolean circuits -/

/-- Count occurrences of a specific De Morgan gate `op` in a straight-line Boolean program. -/
@[expose]
def countOp {n g : ℕ} (op : Boolean.Op) (p : Program Boolean.signature n g) : ℕ :=
  p.foldl (fun acc line ↦ acc + if line.op = op then 1 else 0) 0

/-- Number of OR gates in a Boolean circuit. -/
@[expose]
def orGateCount {n o : ℕ} (c : Circuit Boolean.signature n o) : ℕ :=
  countOp .or c.program

/-- Number of NOT gates in a Boolean circuit. -/
@[expose]
def notGateCount {n o : ℕ} (c : Circuit Boolean.signature n o) : ℕ :=
  countOp .not c.program

/-- Number of AND gates in a Boolean circuit. -/
@[expose]
def andGateCount {n o : ℕ} (c : Circuit Boolean.signature n o) : ℕ :=
  countOp .and c.program

/-- Number of constant gates in a Boolean circuit. -/
@[expose]
def constGateCount {n o : ℕ} (c : Circuit Boolean.signature n o) : ℕ :=
  countOp (.const false) c.program + countOp (.const true) c.program

theorem orGateCount_eq_countOp {n o : ℕ} (c : Circuit Boolean.signature n o) :
    orGateCount c = countOp .or c.program := rfl

theorem notGateCount_eq_countOp {n o : ℕ} (c : Circuit Boolean.signature n o) :
    notGateCount c = countOp .not c.program := rfl

theorem andGateCount_eq_countOp {n o : ℕ} (c : Circuit Boolean.signature n o) :
    andGateCount c = countOp .and c.program := rfl

theorem constGateCount_eq_countOp {n o : ℕ} (c : Circuit Boolean.signature n o) :
    constGateCount c = countOp (.const false) c.program + countOp (.const true) c.program := rfl

@[simp]
theorem countOp_empty {n : ℕ} (op : Boolean.Op) :
    countOp op (Program.empty : Program Boolean.signature n 0) = 0 := rfl

@[simp]
theorem countOp_gate {n g : ℕ} (op : Boolean.Op)
    (p : Program Boolean.signature n g) (line : Line Boolean.signature n g) :
    countOp op (p.gate line) = countOp op p + if line.op = op then 1 else 0 := rfl

theorem countOp_append {n k g₁ g₂ : ℕ} (op : Boolean.Op)
    (p : Program Boolean.signature n g₁) (feed : Fin k → Wire n g₁)
    (q : Program Boolean.signature k g₂) :
    countOp op (p.append feed q) = countOp op p + countOp op q := by
  induction q with
  | empty => exact (Nat.add_zero _).symm
  | gate q line ih =>
    change countOp op (p.append feed q) +
        (if (line.mapWires (Program.appendedWire feed)).op = op then 1 else 0) =
      countOp op p + (countOp op q + if line.op = op then 1 else 0)
    rw [Line.mapWires_op, ih]
    exact Nat.add_assoc _ _ _

theorem countOp_comp {n m p : ℕ} (op : Boolean.Op)
    (d : Circuit Boolean.signature m p) (c : Circuit Boolean.signature n m) :
    countOp op (d.comp c).program = countOp op c.program + countOp op d.program :=
  countOp_append op c.program c.outputs d.program

@[simp]
theorem countOp_id {n : ℕ} (op : Boolean.Op) :
    countOp op (Circuit.id Boolean.signature n).program = 0 := rfl

/-- Sequential composition of a list of endomorphism circuits on `Fin m → Bool`. -/
@[expose]
def composeCircuits {m : ℕ} :
    List (Circuit Boolean.signature m m) → Circuit Boolean.signature m m
  | [] => Circuit.id Boolean.signature m
  | c :: cs => (composeCircuits cs).comp c

theorem eval_composeCircuits {m : ℕ} (cs : List (Circuit Boolean.signature m m))
    (x : Fin m → Bool) :
    (composeCircuits cs).eval Boolean.interpretation x =
      cs.foldl (fun state c ↦ c.eval Boolean.interpretation state) x := by
  induction cs generalizing x with
  | nil =>
    funext k
    simp [composeCircuits, Circuit.id, Circuit.eval_wiring]
  | cons c cs ih =>
    simp only [composeCircuits, Circuit.eval_comp, List.foldl_cons, ih]

theorem countOp_composeCircuits {m : ℕ} (op : Boolean.Op)
    (cs : List (Circuit Boolean.signature m m)) :
    countOp op (composeCircuits cs).program =
      (cs.map fun c ↦ countOp op c.program).sum := by
  induction cs with
  | nil => simp [composeCircuits]
  | cons c cs ih =>
    simp only [composeCircuits, countOp_comp, List.map_cons, List.sum_cons, ih]

theorem eval_composeCircuits_append {m : ℕ} (cs₁ cs₂ : List (Circuit Boolean.signature m m))
    (x : Fin m → Bool) :
    (composeCircuits (cs₁ ++ cs₂)).eval Boolean.interpretation x =
      (composeCircuits cs₂).eval Boolean.interpretation
        ((composeCircuits cs₁).eval Boolean.interpretation x) := by
  rw [eval_composeCircuits, List.foldl_append, ← eval_composeCircuits, ← eval_composeCircuits]

theorem eval_composeCircuits_nil {m : ℕ} (x : Fin m → Bool) :
    (composeCircuits ([] : List (Circuit Boolean.signature m m))).eval Boolean.interpretation x =
      x := by
  rw [eval_composeCircuits]; rfl

theorem eval_composeCircuits_cons {m : ℕ} (c : Circuit Boolean.signature m m)
    (cs : List (Circuit Boolean.signature m m)) (x : Fin m → Bool) :
    (composeCircuits (c :: cs)).eval Boolean.interpretation x =
      (composeCircuits cs).eval Boolean.interpretation (c.eval Boolean.interpretation x) := by
  rw [eval_composeCircuits, List.foldl_cons, ← eval_composeCircuits]

theorem eval_composeCircuits_singleton {m : ℕ} (c : Circuit Boolean.signature m m)
    (x : Fin m → Bool) :
    (composeCircuits [c]).eval Boolean.interpretation x = c.eval Boolean.interpretation x := by
  rw [eval_composeCircuits_cons, eval_composeCircuits_nil]

/-! ### Ternary triples and elementary Merge / Reduce circuits -/

/-- A triple `(s, t, u)` in `Σ^n` sharing all coordinates except `coord`, where `s coord = 0`,
`t coord = 1`, and `u coord = *` (`main.tex:616, 636`). -/
@[ext]
structure TernaryTriple (n : ℕ) where
  /-- The coordinate where the three minterms take values `0, 1, *`. -/
  coord : Fin n
  /-- The `0`-valued minterm `s` of the triple. -/
  base : Minterm n
  /-- Proof that `base` has `0` at coordinate `coord`. -/
  base_coord : base coord = .zero
  deriving DecidableEq

namespace TernaryTriple

/-- The `0`-entry minterm `s` of the triple. -/
@[expose]
def zeroTerm {n : ℕ} (t : TernaryTriple n) : Minterm n := t.base

/-- The `1`-entry minterm `t` of the triple. -/
@[expose]
def oneTerm {n : ℕ} (t : TernaryTriple n) : Minterm n :=
  Function.update t.base t.coord .one

/-- The `*`-entry minterm `u` of the triple. -/
@[expose]
def starTerm {n : ℕ} (t : TernaryTriple n) : Minterm n :=
  Function.update t.base t.coord .star

/-- Base-3 index of the `0`-entry minterm. -/
@[expose]
def idxZero {n : ℕ} (t : TernaryTriple n) : Fin (3 ^ n) := rho n t.zeroTerm

/-- Base-3 index of the `1`-entry minterm. -/
@[expose]
def idxOne {n : ℕ} (t : TernaryTriple n) : Fin (3 ^ n) := rho n t.oneTerm

/-- Base-3 index of the `*`-entry minterm. -/
@[expose]
def idxStar {n : ℕ} (t : TernaryTriple n) : Fin (3 ^ n) := rho n t.starTerm

theorem idxZero_ne_idxOne {n : ℕ} (t : TernaryTriple n) : t.idxZero ≠ t.idxOne := by
  intro h
  have h1 := (rho n).injective h
  have h2 := congrFun h1 t.coord
  simp [zeroTerm, oneTerm, t.base_coord] at h2

theorem idxZero_ne_idxStar {n : ℕ} (t : TernaryTriple n) : t.idxZero ≠ t.idxStar := by
  intro h
  have h1 := (rho n).injective h
  have h2 := congrFun h1 t.coord
  simp [zeroTerm, starTerm, t.base_coord] at h2

theorem idxOne_ne_idxStar {n : ℕ} (t : TernaryTriple n) : t.idxOne ≠ t.idxStar := by
  intro h
  have h1 := (rho n).injective h
  have h2 := congrFun h1 t.coord
  simp [oneTerm, starTerm] at h2

theorem compatibleAt {n : ℕ} (t : TernaryTriple n) :
    Minterm.CompatibleAt t.coord t.zeroTerm t.oneTerm :=
  ⟨t.base_coord, by simp [oneTerm],
    fun j hj ↦ by simp [zeroTerm, oneTerm, Function.update_of_ne hj]⟩

theorem combineAt_eq {n : ℕ} (t : TernaryTriple n) :
    Minterm.combineAt t.coord t.zeroTerm = t.starTerm := rfl

theorem weight_starTerm {n : ℕ} (t : TernaryTriple n) :
    t.starTerm.weight = t.base.weight + 1 :=
  Minterm.weight_update_star t.base (by rw [t.base_coord]; decide)

theorem weight_oneTerm {n : ℕ} (t : TernaryTriple n) :
    t.oneTerm.weight = t.base.weight :=
  t.compatibleAt.weight_eq.symm

@[simp] theorem zeroTerm_coord {n : ℕ} (t : TernaryTriple n) : t.zeroTerm t.coord = .zero :=
  t.base_coord

@[simp] theorem oneTerm_coord {n : ℕ} (t : TernaryTriple n) : t.oneTerm t.coord = .one :=
  Function.update_self ..

@[simp] theorem starTerm_coord {n : ℕ} (t : TernaryTriple n) : t.starTerm t.coord = .star :=
  Function.update_self ..

theorem zeroTerm_apply {n : ℕ} (t : TernaryTriple n) (j : Fin n) : t.zeroTerm j = t.base j := rfl

theorem oneTerm_of_ne {n : ℕ} (t : TernaryTriple n) {j : Fin n} (hj : j ≠ t.coord) :
    t.oneTerm j = t.base j := Function.update_of_ne hj ..

theorem starTerm_of_ne {n : ℕ} (t : TernaryTriple n) {j : Fin n} (hj : j ≠ t.coord) :
    t.starTerm j = t.base j := Function.update_of_ne hj ..

theorem update_starTerm_zero {n : ℕ} (t : TernaryTriple n) :
    Function.update t.starTerm t.coord .zero = t.zeroTerm := by
  funext j
  by_cases hj : j = t.coord
  · subst hj; simp [zeroTerm, t.base_coord]
  · simp [starTerm, zeroTerm, Function.update_of_ne hj]

theorem update_starTerm_one {n : ℕ} (t : TernaryTriple n) :
    Function.update t.starTerm t.coord .one = t.oneTerm := Function.update_idem ..

theorem update_oneTerm_star {n : ℕ} (t : TernaryTriple n) :
    Function.update t.oneTerm t.coord .star = t.starTerm := Function.update_idem ..

theorem idxZero_eq_rho {n : ℕ} (t : TernaryTriple n) : t.idxZero = rho n t.zeroTerm := rfl
theorem idxOne_eq_rho {n : ℕ} (t : TernaryTriple n) : t.idxOne = rho n t.oneTerm := rfl
theorem idxStar_eq_rho {n : ℕ} (t : TernaryTriple n) : t.idxStar = rho n t.starTerm := rfl

end TernaryTriple

/-- Functional state update for applying `Merge` to a single triple `t` (`main.tex:602-603`). -/
@[expose]
def applyMerge {n : ℕ} (t : TernaryTriple n) (S : Fin (3 ^ n) → Bool) : Fin (3 ^ n) → Bool :=
  Function.update S t.idxStar (S t.idxStar || (S t.idxZero && S t.idxOne))

@[simp]
theorem applyMerge_idxStar {n : ℕ} (t : TernaryTriple n) (S : Fin (3 ^ n) → Bool) :
    applyMerge t S t.idxStar = (S t.idxStar || (S t.idxZero && S t.idxOne)) :=
  Function.update_self ..

theorem applyMerge_of_ne {n : ℕ} (t : TernaryTriple n) (S : Fin (3 ^ n) → Bool)
    {k : Fin (3 ^ n)} (hk : k ≠ t.idxStar) : applyMerge t S k = S k :=
  Function.update_of_ne hk ..

/-- Functional state update for applying `Reduce` to a single triple `t` (`main.tex:604-606`). -/
@[expose]
def applyReduce {n : ℕ} (t : TernaryTriple n) (S : Fin (3 ^ n) → Bool) : Fin (3 ^ n) → Bool :=
  Function.update
    (Function.update S t.idxZero (S t.idxZero && !S t.idxStar))
    t.idxOne (S t.idxOne && !S t.idxStar)

@[simp]
theorem applyReduce_idxOne {n : ℕ} (t : TernaryTriple n) (S : Fin (3 ^ n) → Bool) :
    applyReduce t S t.idxOne = (S t.idxOne && !S t.idxStar) :=
  Function.update_self ..

@[simp]
theorem applyReduce_idxZero {n : ℕ} (t : TernaryTriple n) (S : Fin (3 ^ n) → Bool) :
    applyReduce t S t.idxZero = (S t.idxZero && !S t.idxStar) := by
  unfold applyReduce
  rw [Function.update_of_ne t.idxZero_ne_idxOne, Function.update_self]

theorem applyReduce_of_ne {n : ℕ} (t : TernaryTriple n) (S : Fin (3 ^ n) → Bool)
    {k : Fin (3 ^ n)} (h0 : k ≠ t.idxZero) (h1 : k ≠ t.idxOne) : applyReduce t S k = S k := by
  unfold applyReduce
  rw [Function.update_of_ne h1, Function.update_of_ne h0]

/-- Boolean circuit implementing `Merge` on a single triple `t`: uses 1 AND gate, 1 OR gate,
0 NOT gates, and 0 constant gates (`main.tex:602-603`). -/
@[expose]
def mergeTripleCircuit {n : ℕ} (t : TernaryTriple n) :
    Circuit Boolean.signature (3 ^ n) (3 ^ n) where
  size := 2
  program :=
    let g0 : Line Boolean.signature (3 ^ n) 0 :=
      ⟨.and, ![Wire.input t.idxZero, Wire.input t.idxOne]⟩
    let g1 : Line Boolean.signature (3 ^ n) 1 :=
      ⟨.or, ![Wire.input t.idxStar, Wire.gate 0]⟩
    (Program.empty.gate g0).gate g1
  outputs := fun k ↦ if k = t.idxStar then Wire.gate 1 else Wire.input k

/-- Boolean circuit implementing `Reduce` on a single triple `t`: uses 1 NOT gate (shared by
both outputs), 2 AND gates, 0 OR gates, and 0 constant gates (`main.tex:604-606`). -/
@[expose]
def reduceTripleCircuit {n : ℕ} (t : TernaryTriple n) :
    Circuit Boolean.signature (3 ^ n) (3 ^ n) where
  size := 3
  program :=
    let g0 : Line Boolean.signature (3 ^ n) 0 :=
      ⟨.not, ![Wire.input t.idxStar]⟩
    let g1 : Line Boolean.signature (3 ^ n) 1 :=
      ⟨.and, ![Wire.input t.idxZero, Wire.gate 0]⟩
    let g2 : Line Boolean.signature (3 ^ n) 2 :=
      ⟨.and, ![Wire.input t.idxOne, Wire.gate 0]⟩
    ((Program.empty.gate g0).gate g1).gate g2
  outputs := fun k ↦
    if k = t.idxZero then Wire.gate 1
    else if k = t.idxOne then Wire.gate 2
    else Wire.input k

theorem eval_mergeTripleCircuit {n : ℕ} (t : TernaryTriple n) (S : Fin (3 ^ n) → Bool) :
    (mergeTripleCircuit t).eval Boolean.interpretation S = applyMerge t S := by
  funext k
  unfold mergeTripleCircuit applyMerge
  by_cases hk : k = t.idxStar
  · subst hk
    simp only [Circuit.eval, Program.trace, Function.comp_apply, ↓reduceIte, Function.update_self]
    rfl
  · simp [Circuit.eval, Program.trace, hk]

theorem eval_reduceTripleCircuit {n : ℕ} (t : TernaryTriple n) (S : Fin (3 ^ n) → Bool) :
    (reduceTripleCircuit t).eval Boolean.interpretation S = applyReduce t S := by
  funext k
  unfold reduceTripleCircuit applyReduce
  by_cases hk1 : k = t.idxOne
  · subst hk1
    have hne : t.idxOne ≠ t.idxZero := t.idxZero_ne_idxOne.symm
    simp only [Circuit.eval, Program.trace, Function.comp_apply, hne, ↓reduceIte,
      Function.update_self]
    rfl
  · by_cases hk0 : k = t.idxZero
    · subst hk0
      simp only [Circuit.eval, Program.trace, Function.comp_apply, ↓reduceIte,
        Function.update_of_ne hk1, Function.update_self]
      rfl
    · simp [Circuit.eval, Program.trace, hk0, hk1]

@[simp]
theorem countOp_mergeTripleCircuit {n : ℕ} (t : TernaryTriple n) (op : Boolean.Op) :
    countOp op (mergeTripleCircuit t).program =
      (if Boolean.Op.and = op then 1 else 0) + (if Boolean.Op.or = op then 1 else 0) := by
  simp [mergeTripleCircuit, countOp]

@[simp]
theorem countOp_reduceTripleCircuit {n : ℕ} (t : TernaryTriple n) (op : Boolean.Op) :
    countOp op (reduceTripleCircuit t).program =
      (if Boolean.Op.not = op then 1 else 0) + (if Boolean.Op.and = op then 1 else 0) +
        (if Boolean.Op.and = op then 1 else 0) := by
  simp [reduceTripleCircuit, countOp]

/-! ### Enumerating all `3^(n-1) · n` ternary triples -/

/-- All triples in `Σ^n` varying along coordinate `i` (length `3^(n-1)`). -/
@[expose]
def coordTriples (n : ℕ) (i : Fin n) : List (TernaryTriple n) :=
  (List.finRange (3 ^ n)).filterMap fun k ↦
    if h : (rho n).symm k i = .zero then some ⟨i, (rho n).symm k, h⟩ else none

/-- All triples in `Σ^n` across all coordinates `i ∈ Fin n` (length `3^(n-1) · n`). -/
@[expose]
def allTriples (n : ℕ) : List (TernaryTriple n) :=
  (List.finRange n).flatMap (coordTriples n)

theorem mem_coordTriples {n : ℕ} {i : Fin n} {t : TernaryTriple n} :
    t ∈ coordTriples n i ↔ t.coord = i := by
  unfold coordTriples
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨k, _, hk⟩
    by_cases h0 : (rho n).symm k i = .zero
    · simp only [h0, ↓reduceDIte, Option.some.injEq] at hk
      rw [← hk]
    · simp only [h0, ↓reduceDIte] at hk
      cases hk
  · intro hcoord
    refine ⟨rho n t.base, List.mem_finRange _, ?_⟩
    have hbase : (rho n).symm (rho n t.base) = t.base := Equiv.symm_apply_apply _ _
    have h0 : (rho n).symm (rho n t.base) i = .zero := by
      rw [hbase, ← hcoord]
      exact t.base_coord
    simp only [h0, ↓reduceDIte, Option.some.injEq]
    cases t with
    | mk coord base base_coord =>
      cases hcoord
      simp only [hbase]

theorem nodup_coordTriples (n : ℕ) (i : Fin n) : (coordTriples n i).Nodup := by
  unfold coordTriples
  refine List.Nodup.filterMap ?_ (List.nodup_finRange (3 ^ n))
  intro k₁ k₂ t h1 h2
  rw [Option.mem_def] at h1 h2
  by_cases hz1 : (rho n).symm k₁ i = .zero
  · by_cases hz2 : (rho n).symm k₂ i = .zero
    · simp only [hz1, ↓reduceDIte, Option.some.injEq] at h1
      simp only [hz2, ↓reduceDIte, Option.some.injEq] at h2
      have hbase : (rho n).symm k₁ = (rho n).symm k₂ :=
        (congrArg TernaryTriple.base h1).trans (congrArg TernaryTriple.base h2).symm
      exact (rho n).symm.injective hbase
    · simp only [hz2, ↓reduceDIte] at h2
      cases h2
  · simp only [hz1, ↓reduceDIte] at h1
    cases h1

theorem length_coordTriples (n : ℕ) (i : Fin n) :
    (coordTriples n i).length = 3 ^ (n - 1) := by
  have hcard : (coordTriples n i).toFinset.card = (coordTriples n i).length :=
    List.toFinset_card_of_nodup (nodup_coordTriples n i)
  rw [← hcard, ← Fintype.card_coe]
  have hbij : Fintype.card (coordTriples n i).toFinset =
      Fintype.card ({ j : Fin n // j ≠ i } → Symbol) := by
    refine Fintype.card_of_bijective
      (f := fun t : (coordTriples n i).toFinset ↦
        fun j : { j : Fin n // j ≠ i } ↦ t.val.base j.val) ⟨?_, ?_⟩
    · intro t₁ t₂ h
      apply Subtype.ext
      have hc1 : t₁.val.coord = i := mem_coordTriples.mp (List.mem_toFinset.mp t₁.property)
      have hc2 : t₂.val.coord = i := mem_coordTriples.mp (List.mem_toFinset.mp t₂.property)
      apply TernaryTriple.ext (hc1.trans hc2.symm)
      funext j
      by_cases hji : j = i
      · subst hji
        have h1 := t₁.val.base_coord
        have h2 := t₂.val.base_coord
        rw [hc1] at h1
        rw [hc2] at h2
        exact h1.trans h2.symm
      · exact congrFun h ⟨j, hji⟩
    · intro g
      let s : Minterm n := fun j ↦ if h : j = i then .zero else g ⟨j, h⟩
      have hs0 : s i = .zero := by simp [s]
      let t : TernaryTriple n := ⟨i, s, hs0⟩
      refine ⟨⟨t, List.mem_toFinset.mpr (mem_coordTriples.mpr rfl)⟩, ?_⟩
      funext j
      simp [t, s, j.property]
  have hsub_card : Fintype.card { j : Fin n // j ≠ i } = n - 1 := by
    rw [Fintype.card_subtype]
    have heq : (Finset.univ.filter fun j : Fin n ↦ j ≠ i) = Finset.univ.erase i := by
      ext j
      simp [Finset.mem_erase]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [hbij, Fintype.card_fun, Symbol.card, hsub_card]

theorem mem_allTriples {n : ℕ} (t : TernaryTriple n) : t ∈ allTriples n := by
  unfold allTriples
  rw [List.mem_flatMap]
  exact ⟨t.coord, List.mem_finRange _, mem_coordTriples.mpr rfl⟩

theorem length_allTriples (n : ℕ) : (allTriples n).length = 3 ^ (n - 1) * n := by
  unfold allTriples
  rw [List.length_flatMap]
  have hmap : (List.finRange n).map (fun i ↦ (coordTriples n i).length) =
      List.replicate n (3 ^ (n - 1)) := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp [length_coordTriples]
  rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]

/-! ### Algorithm 2 and Theorem 1 (`main.tex:611-651`) -/

/-- Triples in `Σ^n` whose `*`-term has exactly `w` wildcards (`main.tex:634, 642`). -/
@[expose]
def weightTriples (n w : ℕ) : List (TernaryTriple n) :=
  (allTriples n).filter fun t ↦ decide (t.starTerm.weight = w)

/-- First inner loop of Algorithm 2 at wildcard level `w` (all `Merge` gates for weight `w`). -/
def weightMergeCircuit (n w : ℕ) : Circuit Boolean.signature (3 ^ n) (3 ^ n) :=
  composeCircuits ((weightTriples n w).map mergeTripleCircuit)

/-- Second inner loop of Algorithm 2 at wildcard level `w` (all `Reduce` gates for weight `w`). -/
def weightReduceCircuit (n w : ℕ) : Circuit Boolean.signature (3 ^ n) (3 ^ n) :=
  composeCircuits ((weightTriples n w).map reduceTripleCircuit)

/-- One outer iteration `w` of Algorithm 2: Merge at weight `w` followed by Reduce at weight `w`. -/
def weightLayerCircuit (n w : ℕ) : Circuit Boolean.signature (3 ^ n) (3 ^ n) :=
  (weightReduceCircuit n w).comp (weightMergeCircuit n w)

/-- Prefix of Algorithm 2 after completing outer iterations `1, ..., k`. -/
def qmcBoolPrefixCircuit (n k : ℕ) : Circuit Boolean.signature (3 ^ n) (3 ^ n) :=
  composeCircuits (((List.range k).map (· + 1)).map (weightLayerCircuit n))

/-- **Algorithm 2** (, `main.tex:621-651`): the Boolean circuit mapping
`{0, 1}^{3^n}` to itself by processing weights `w = 1, ..., n` in order. -/
def qmcBoolCircuit (n : ℕ) : Circuit Boolean.signature (3 ^ n) (3 ^ n) :=
  qmcBoolPrefixCircuit n n

/-- `qmcBoolCircuit n` is the `n`-iteration prefix of Algorithm 2. -/
theorem qmcBoolCircuit_eq_prefix (n : ℕ) : qmcBoolCircuit n = qmcBoolPrefixCircuit n n := by rfl

/-- Evaluating `weightLayerCircuit n w` applies `weightMergeCircuit` then `weightReduceCircuit`. -/
theorem eval_weightLayerCircuit {n w : ℕ} (I : Fin (3 ^ n) → Bool) :
    (weightLayerCircuit n w).eval Boolean.interpretation I =
      (weightReduceCircuit n w).eval Boolean.interpretation
        ((weightMergeCircuit n w).eval Boolean.interpretation I) := by
  exact Circuit.eval_comp ..

/-- Evaluating `qmcBoolPrefixCircuit n 0` is the identity on `{0, 1}^{3^n}`. -/
theorem eval_qmcBoolPrefixCircuit_zero {n : ℕ} (I : Fin (3 ^ n) → Bool) :
    (qmcBoolPrefixCircuit n 0).eval Boolean.interpretation I = I := by
  funext k
  simp [qmcBoolPrefixCircuit, composeCircuits, Circuit.id, Circuit.eval_wiring]

/-- State of Algorithm 2 at iteration `w` (`1 ≤ w ≤ n`) right after the first inner loop (before
the second inner loop), and at `w = 0` equal to the initial input `I`. -/
@[expose]
def qmcBoolStateBeforeReduce {n : ℕ} (I : Fin (3 ^ n) → Bool) (w : ℕ) : Fin (3 ^ n) → Bool :=
  match w with
  | 0 => I
  | k + 1 =>
      (weightMergeCircuit n (k + 1)).eval Boolean.interpretation
        ((qmcBoolPrefixCircuit n k).eval Boolean.interpretation I)

/-- State of Algorithm 2 right after completing outer iteration `w` (`0 ≤ w ≤ n`). -/
@[expose]
def qmcBoolStateAfterReduce {n : ℕ} (I : Fin (3 ^ n) → Bool) (w : ℕ) : Fin (3 ^ n) → Bool :=
  (qmcBoolPrefixCircuit n w).eval Boolean.interpretation I

private theorem sum_length_weightTriples (n : ℕ) :
    (((List.range n).map (· + 1)).map fun w ↦ (weightTriples n w).length).sum =
      3 ^ (n - 1) * n := by
  have hpart : ∀ (l : List (TernaryTriple n)),
      (∀ t ∈ l, 1 ≤ t.starTerm.weight ∧ t.starTerm.weight ≤ n) →
      (((List.range n).map (· + 1)).map fun w ↦
        (l.filter fun t ↦ decide (t.starTerm.weight = w)).length).sum = l.length := by
    intro l hl
    induction l with
    | nil =>
      have hmap : ((List.range n).map (· + 1)).map
          (fun w ↦ (([] : List (TernaryTriple n)).filter
            fun t ↦ decide (t.starTerm.weight = w)).length) = List.replicate n 0 := by
        apply List.ext_getElem <;> simp
      rw [hmap, List.sum_replicate, smul_eq_mul, mul_zero, List.length_nil]
    | cons t ts ih =>
      have ht := hl t (by simp)
      have hts : ∀ t' ∈ ts, 1 ≤ t'.starTerm.weight ∧ t'.starTerm.weight ≤ n :=
        fun t' ht' ↦ hl t' (by simp [ht'])
      have hstep : ∀ ws : List ℕ, ws.Nodup → t.starTerm.weight ∈ ws →
          (ws.map fun w ↦ ((t :: ts).filter fun x ↦ decide (x.starTerm.weight = w)).length).sum =
            (ws.map fun w ↦ (ts.filter fun x ↦ decide (x.starTerm.weight = w)).length).sum + 1 := by
        intro ws hnd hmem
        induction ws with
        | nil => simp at hmem
        | cons w ws ihw =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.sum_cons]
          by_cases htw : t.starTerm.weight = w
          · have hnot : t.starTerm.weight ∉ ws := htw ▸ hnd.1
            have hhead : ((t :: ts).filter fun x ↦ decide (x.starTerm.weight = w)).length =
                (ts.filter fun x ↦ decide (x.starTerm.weight = w)).length + 1 := by
              simp [htw]
            have hrest : (ws.map fun w' ↦
                ((t :: ts).filter fun x ↦ decide (x.starTerm.weight = w')).length) =
                (ws.map fun w' ↦
                  (ts.filter fun x ↦ decide (x.starTerm.weight = w')).length) := by
              refine List.map_congr_left fun w' hw' ↦ ?_
              have hne : t.starTerm.weight ≠ w' := fun heq ↦ hnot (heq ▸ hw')
              simp [hne]
            rw [hhead, hrest]
            omega
          · have hmem' : t.starTerm.weight ∈ ws := by
              simp only [List.mem_cons] at hmem
              exact hmem.resolve_left htw
            have hhead : ((t :: ts).filter fun x ↦ decide (x.starTerm.weight = w)).length =
                (ts.filter fun x ↦ decide (x.starTerm.weight = w)).length := by
              simp [htw]
            rw [hhead, ihw hnd.2 hmem']
            omega
      have hnd : ((List.range n).map (· + 1)).Nodup :=
        List.Nodup.map (fun _ _ h ↦ Nat.succ.inj h) List.nodup_range
      have hmem : t.starTerm.weight ∈ (List.range n).map (· + 1) := by
        rw [List.mem_map]
        exact ⟨t.starTerm.weight - 1, List.mem_range.mpr (by omega), by omega⟩
      rw [hstep _ hnd hmem, ih hts, List.length_cons]
  rw [← length_allTriples n]
  exact hpart (allTriples n) fun t _ ↦ by
    have hw := t.weight_starTerm
    have hle := Minterm.weight_le t.starTerm
    omega

private theorem countOp_qmcBoolCircuit (n : ℕ) (op : Boolean.Op) :
    countOp op (qmcBoolCircuit n).program =
      ((if Boolean.Op.and = op then 3 else 0) +
       (if Boolean.Op.or = op then 1 else 0) +
       (if Boolean.Op.not = op then 1 else 0)) * (3 ^ (n - 1) * n) := by
  unfold qmcBoolCircuit qmcBoolPrefixCircuit
  rw [countOp_composeCircuits]
  have hlayer (w : ℕ) :
      countOp op (weightLayerCircuit n w).program =
        ((if Boolean.Op.and = op then 3 else 0) +
         (if Boolean.Op.or = op then 1 else 0) +
         (if Boolean.Op.not = op then 1 else 0)) * (weightTriples n w).length := by
    unfold weightLayerCircuit weightMergeCircuit weightReduceCircuit
    rw [countOp_comp, countOp_composeCircuits, countOp_composeCircuits]
    have hM : (((weightTriples n w).map mergeTripleCircuit).map
        fun c ↦ countOp op c.program).sum =
        ((if Boolean.Op.and = op then 1 else 0) + (if Boolean.Op.or = op then 1 else 0)) *
          (weightTriples n w).length := by
      rw [List.map_map]
      have : (weightTriples n w).map (fun t ↦ countOp op (mergeTripleCircuit t).program) =
          List.replicate (weightTriples n w).length
            ((if Boolean.Op.and = op then 1 else 0) + (if Boolean.Op.or = op then 1 else 0)) := by
        apply List.ext_getElem <;> simp
      rw [Function.comp_def, this, List.sum_replicate, smul_eq_mul, mul_comm]
    have hR : (((weightTriples n w).map reduceTripleCircuit).map
        fun c ↦ countOp op c.program).sum =
        ((if Boolean.Op.not = op then 1 else 0) + (if Boolean.Op.and = op then 1 else 0) +
          (if Boolean.Op.and = op then 1 else 0)) * (weightTriples n w).length := by
      rw [List.map_map]
      have : (weightTriples n w).map (fun t ↦ countOp op (reduceTripleCircuit t).program) =
          List.replicate (weightTriples n w).length
            ((if Boolean.Op.not = op then 1 else 0) + (if Boolean.Op.and = op then 1 else 0) +
              (if Boolean.Op.and = op then 1 else 0)) := by
        apply List.ext_getElem <;> simp
      rw [Function.comp_def, this, List.sum_replicate, smul_eq_mul, mul_comm]
    rw [hM, hR]
    cases op <;> simp
    ring
  rw [List.map_map]
  have hmul : ∀ (c : ℕ) (ls : List ℕ), (ls.map (fun x ↦ c * x)).sum = c * ls.sum := by
    intro c ls
    induction ls with
    | nil => simp
    | cons x xs ih => simp [ih, Nat.mul_add]
  have hsum : (((List.range n).map (· + 1)).map
      (fun w ↦ countOp op (weightLayerCircuit n w).program)).sum =
      ((if Boolean.Op.and = op then 3 else 0) +
       (if Boolean.Op.or = op then 1 else 0) +
       (if Boolean.Op.not = op then 1 else 0)) *
      (((List.range n).map (· + 1)).map fun w ↦ (weightTriples n w).length).sum := by
    let c := (if Boolean.Op.and = op then 3 else 0) +
      (if Boolean.Op.or = op then 1 else 0) + (if Boolean.Op.not = op then 1 else 0)
    have h1 : (((List.range n).map (· + 1)).map
        fun w ↦ countOp op (weightLayerCircuit n w).program) =
        (((List.range n).map (· + 1)).map fun w ↦ (weightTriples n w).length).map
          (fun x ↦ c * x) := by
      have h2 : (((List.range n).map (· + 1)).map
          fun w ↦ (weightTriples n w).length).map (fun x ↦ c * x) =
          ((List.range n).map (· + 1)).map fun w ↦ c * (weightTriples n w).length :=
        List.map_map
      rw [h2]
      exact List.map_congr_left fun w _ ↦ hlayer w
    rw [h1, hmul]
  rw [Function.comp_def, hsum, sum_length_weightTriples]

/-- Exact OR gate count of `qmcBoolCircuit n`: `3^(n-1) · n` (Theorem 1, `main.tex:612`). -/
theorem qmcBoolCircuit_or_count (n : ℕ) : orGateCount (qmcBoolCircuit n) = 3 ^ (n - 1) * n := by
  simp [orGateCount, countOp_qmcBoolCircuit]

/-- Exact NOT gate count of `qmcBoolCircuit n`: `3^(n-1) · n` (Theorem 1, `main.tex:612`). -/
theorem qmcBoolCircuit_not_count (n : ℕ) : notGateCount (qmcBoolCircuit n) = 3 ^ (n - 1) * n := by
  simp [notGateCount, countOp_qmcBoolCircuit]

/-- Exact AND gate count of `qmcBoolCircuit n`: `3^n · n` (Theorem 1, `main.tex:612`). -/
theorem qmcBoolCircuit_and_count (n : ℕ) : andGateCount (qmcBoolCircuit n) = 3 ^ n * n := by
  rw [andGateCount, countOp_qmcBoolCircuit]
  cases n with
  | zero => simp
  | succ k =>
    simp only [↓reduceIte, reduceCtorEq, add_zero, Nat.add_sub_cancel]
    rw [pow_succ']
    ring

/-- `qmcBoolCircuit n` uses zero constant gates. -/
theorem qmcBoolCircuit_const_count (n : ℕ) : constGateCount (qmcBoolCircuit n) = 0 := by
  simp [constGateCount, countOp_qmcBoolCircuit]

/-! ### Correctness of Algorithm 2 -/

private theorem foldl_mergeTriple_eval {n w : ℕ} (ts : List (TernaryTriple n))
    (hts : ∀ t ∈ ts, t.starTerm.weight = w) (S : Fin (3 ^ n) → Bool) (u : Minterm n) :
    (ts.foldl (fun st t ↦ applyMerge t st) S) (rho n u) =
      (S (rho n u) ||
        decide (∃ t ∈ ts, t.starTerm = u ∧ S t.idxZero = true ∧ S t.idxOne = true)) := by
  induction ts generalizing S with
  | nil => simp
  | cons t ts ih =>
    have ht_w : t.starTerm.weight = w := hts t (by simp)
    have hts_w : ∀ t' ∈ ts, t'.starTerm.weight = w := fun t' h ↦ hts t' (by simp [h])
    simp only [List.foldl_cons]
    rw [ih hts_w (applyMerge t S)]
    have hdisj (t' : TernaryTriple n) (ht' : t' ∈ ts) :
        applyMerge t S t'.idxZero = S t'.idxZero ∧ applyMerge t S t'.idxOne = S t'.idxOne := by
      have hw' : t'.starTerm.weight = w := hts_w t' ht'
      have hne0 : t'.idxZero ≠ t.idxStar := by
        intro heq
        have hs := (rho n).injective heq
        have hw0 : t'.base.weight = w := by
          have := congrArg Minterm.weight hs
          simpa [TernaryTriple.zeroTerm, ht_w] using this
        have := t'.weight_starTerm
        omega
      have hne1 : t'.idxOne ≠ t.idxStar := by
        intro heq
        have hs := (rho n).injective heq
        have hw1 : t'.oneTerm.weight = w := by
          have := congrArg Minterm.weight hs
          simpa [ht_w] using this
        have := t'.weight_oneTerm
        have := t'.weight_starTerm
        omega
      exact ⟨by simp [applyMerge, Function.update_of_ne hne0],
        by simp [applyMerge, Function.update_of_ne hne1]⟩
    have hex_eq :
        decide (∃ t' ∈ ts, t'.starTerm = u ∧
          applyMerge t S t'.idxZero = true ∧ applyMerge t S t'.idxOne = true) =
        decide (∃ t' ∈ ts, t'.starTerm = u ∧ S t'.idxZero = true ∧ S t'.idxOne = true) := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨t', ht', hu, h0, h1⟩
        exact ⟨t', ht', hu, (hdisj t' ht').1 ▸ h0, (hdisj t' ht').2 ▸ h1⟩
      · rintro ⟨t', ht', hu, h0, h1⟩
        exact ⟨t', ht', hu, (hdisj t' ht').1.symm ▸ h0, (hdisj t' ht').2.symm ▸ h1⟩
    rw [hex_eq]
    apply Bool.eq_iff_iff.mpr
    by_cases hu : rho n u = t.idxStar
    · have hustar : t.starTerm = u := ((rho n).injective hu).symm
      rw [applyMerge, hu, Function.update_self]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons]
      constructor
      · rintro ((hS | ⟨h0, h1⟩) | ⟨t', ht', htu, h0, h1⟩)
        · exact Or.inl hS
        · exact Or.inr ⟨t, Or.inl rfl, hustar, h0, h1⟩
        · exact Or.inr ⟨t', Or.inr ht', htu, h0, h1⟩
      · rintro (hS | ⟨t', rfl | ht', htu, h0, h1⟩)
        · exact Or.inl (Or.inl hS)
        · exact Or.inl (Or.inr ⟨h0, h1⟩)
        · exact Or.inr ⟨t', ht', htu, h0, h1⟩
    · have hne : t.starTerm ≠ u := fun h ↦ hu (by rw [← h]; rfl)
      rw [applyMerge, Function.update_of_ne hu]
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
      constructor
      · rintro (hS | ⟨t', ht', htu, h0, h1⟩)
        · exact Or.inl hS
        · exact Or.inr ⟨t', Or.inr ht', htu, h0, h1⟩
      · rintro (hS | ⟨t', rfl | ht', htu, h0, h1⟩)
        · exact Or.inl hS
        · exact absurd htu hne
        · exact Or.inr ⟨t', ht', htu, h0, h1⟩

private theorem foldl_reduceTriple_eval {n w : ℕ} (ts : List (TernaryTriple n))
    (hts : ∀ t ∈ ts, t.starTerm.weight = w) (S : Fin (3 ^ n) → Bool) (u : Minterm n) :
    (ts.foldl (fun st t ↦ applyReduce t st) S) (rho n u) =
      (S (rho n u) &&
        !decide (∃ t ∈ ts, (t.zeroTerm = u ∨ t.oneTerm = u) ∧ S t.idxStar = true)) := by
  induction ts generalizing S with
  | nil => simp
  | cons t ts ih =>
    have ht_w : t.starTerm.weight = w := hts t (by simp)
    have hts_w : ∀ t' ∈ ts, t'.starTerm.weight = w := fun t' h ↦ hts t' (by simp [h])
    simp only [List.foldl_cons]
    rw [ih hts_w (applyReduce t S)]
    have hstar_unchanged (t' : TernaryTriple n) (ht' : t' ∈ ts) :
        applyReduce t S t'.idxStar = S t'.idxStar := by
      have hw' : t'.starTerm.weight = w := hts_w t' ht'
      have hne0 : t'.idxStar ≠ t.idxZero := by
        intro heq
        have hs := (rho n).injective heq
        have hw0 : t.base.weight = w := by
          have := congrArg Minterm.weight hs
          simpa [TernaryTriple.zeroTerm, hw'] using this.symm
        have := t.weight_starTerm
        omega
      have hne1 : t'.idxStar ≠ t.idxOne := by
        intro heq
        have hs := (rho n).injective heq
        have hw1 : t.oneTerm.weight = w := by
          have := congrArg Minterm.weight hs
          simpa [hw'] using this.symm
        have := t.weight_oneTerm
        have := t.weight_starTerm
        omega
      simp [applyReduce, Function.update_of_ne hne1, Function.update_of_ne hne0]
    have hex_eq :
        decide (∃ t' ∈ ts, (t'.zeroTerm = u ∨ t'.oneTerm = u) ∧
          applyReduce t S t'.idxStar = true) =
        decide (∃ t' ∈ ts, (t'.zeroTerm = u ∨ t'.oneTerm = u) ∧ S t'.idxStar = true) := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨t', ht', hu, hs⟩
        exact ⟨t', ht', hu, hstar_unchanged t' ht' ▸ hs⟩
      · rintro ⟨t', ht', hu, hs⟩
        exact ⟨t', ht', hu, (hstar_unchanged t' ht').symm ▸ hs⟩
    rw [hex_eq]
    apply Bool.eq_iff_iff.mpr
    by_cases hu1 : rho n u = t.idxOne
    · have huone : t.oneTerm = u := ((rho n).injective hu1).symm
      rw [applyReduce, hu1, Function.update_self]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and,
        List.mem_cons]
      constructor
      · rintro ⟨⟨hS, hnot⟩, hall⟩
        refine ⟨hS, fun t' ht' hmatch ↦ ?_⟩
        rcases ht' with rfl | ht'
        · rw [hnot]; decide
        · exact hall t' ht' hmatch
      · rintro ⟨hS, hall⟩
        refine ⟨⟨hS, ?_⟩, fun t' ht' hmatch ↦ hall t' (Or.inr ht') hmatch⟩
        have h := hall t (Or.inl rfl) (Or.inr huone)
        cases hs : S t.idxStar <;> simp_all
    · by_cases hu0 : rho n u = t.idxZero
      · have huzero : t.zeroTerm = u := ((rho n).injective hu0).symm
        rw [applyReduce, Function.update_of_ne hu1, hu0, Function.update_self]
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_exists,
          not_and, List.mem_cons]
        constructor
        · rintro ⟨⟨hS, hnot⟩, hall⟩
          refine ⟨hS, fun t' ht' hmatch ↦ ?_⟩
          rcases ht' with rfl | ht'
          · rw [hnot]; decide
          · exact hall t' ht' hmatch
        · rintro ⟨hS, hall⟩
          refine ⟨⟨hS, ?_⟩, fun t' ht' hmatch ↦ hall t' (Or.inr ht') hmatch⟩
          have h := hall t (Or.inl rfl) (Or.inl huzero)
          cases hs : S t.idxStar <;> simp_all
      · have hne0 : t.zeroTerm ≠ u := fun h ↦ hu0 (by rw [← h]; rfl)
        have hne1 : t.oneTerm ≠ u := fun h ↦ hu1 (by rw [← h]; rfl)
        rw [applyReduce, Function.update_of_ne hu1, Function.update_of_ne hu0]
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_exists,
          not_and, List.mem_cons]
        constructor
        · rintro ⟨hS, hall⟩
          refine ⟨hS, fun t' ht' hmatch ↦ ?_⟩
          rcases ht' with rfl | ht'
          · rcases hmatch with h0 | h1
            · exact absurd h0 hne0
            · exact absurd h1 hne1
          · exact hall t' ht' hmatch
        · rintro ⟨hS, hall⟩
          exact ⟨hS, fun t' ht' hmatch ↦ hall t' (Or.inr ht') hmatch⟩

/-- Closed-form evaluation of `weightMergeCircuit n w` on any state `S`. -/
theorem eval_weightMergeCircuit {n w : ℕ} (S : Fin (3 ^ n) → Bool) (u : Minterm n) :
    (weightMergeCircuit n w).eval Boolean.interpretation S (rho n u) =
      (S (rho n u) ||
        decide (u.weight = w ∧ ∃ i : Fin n, u i = .star ∧
          S (rho n (Function.update u i .zero)) = true ∧
          S (rho n (Function.update u i .one)) = true)) := by
  unfold weightMergeCircuit
  rw [eval_composeCircuits]
  have hfold : ((weightTriples n w).map mergeTripleCircuit).foldl
      (fun st c ↦ c.eval Boolean.interpretation st) S =
      (weightTriples n w).foldl (fun st t ↦ applyMerge t st) S := by
    rw [List.foldl_map]
    have hf : (fun (st : Fin (3 ^ n) → Bool) (t : TernaryTriple n) ↦
        (mergeTripleCircuit t).eval Boolean.interpretation st) =
        (fun st t ↦ applyMerge t st) := by
      funext st t
      exact eval_mergeTripleCircuit t st
    rw [hf]
  rw [hfold]
  rw [foldl_mergeTriple_eval (weightTriples n w)
    (fun t ht ↦ by
      simp only [weightTriples, List.mem_filter, decide_eq_true_eq] at ht
      exact ht.2)]
  congr 1
  apply decide_eq_decide.mpr
  simp only [weightTriples, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨t, ⟨_, htw⟩, rfl, h0, h1⟩
    refine ⟨htw, t.coord, by simp [TernaryTriple.starTerm], ?_, ?_⟩
    · have hzu : Function.update t.starTerm t.coord .zero = t.zeroTerm := by
        funext j
        by_cases hj : j = t.coord
        · subst hj; simp [TernaryTriple.zeroTerm, t.base_coord]
        · simp [TernaryTriple.starTerm, TernaryTriple.zeroTerm, Function.update_of_ne hj]
      simpa [TernaryTriple.idxZero, hzu] using h0
    · have hou : Function.update t.starTerm t.coord .one = t.oneTerm := by
        funext j
        by_cases hj : j = t.coord
        · subst hj; simp [TernaryTriple.oneTerm]
        · simp [TernaryTriple.starTerm, TernaryTriple.oneTerm, Function.update_of_ne hj]
      simpa [TernaryTriple.idxOne, hou] using h1
  · rintro ⟨huw, i, hui, h0, h1⟩
    let t : TernaryTriple n := ⟨i, Function.update u i .zero, by simp⟩
    have hstar : t.starTerm = u := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [t, TernaryTriple.starTerm, hui]
      · simp [t, TernaryTriple.starTerm, Function.update_of_ne hj]
    have hone : t.oneTerm = Function.update u i .one := Function.update_idem ..
    refine ⟨t, ⟨mem_allTriples t, hstar ▸ huw⟩, hstar, h0, ?_⟩
    simpa [TernaryTriple.idxOne, hone] using h1

/-- Closed-form evaluation of `weightReduceCircuit n w` on any state `S`. -/
theorem eval_weightReduceCircuit {n w : ℕ} (S : Fin (3 ^ n) → Bool) (u : Minterm n) :
    (weightReduceCircuit n w).eval Boolean.interpretation S (rho n u) =
      (S (rho n u) &&
        !decide (u.weight + 1 = w ∧ ∃ i : Fin n, u i ≠ .star ∧
          S (rho n (Function.update u i .star)) = true)) := by
  unfold weightReduceCircuit
  rw [eval_composeCircuits]
  have hfold : ((weightTriples n w).map reduceTripleCircuit).foldl
      (fun st c ↦ c.eval Boolean.interpretation st) S =
      (weightTriples n w).foldl (fun st t ↦ applyReduce t st) S := by
    rw [List.foldl_map]
    have hf : (fun (st : Fin (3 ^ n) → Bool) (t : TernaryTriple n) ↦
        (reduceTripleCircuit t).eval Boolean.interpretation st) =
        (fun st t ↦ applyReduce t st) := by
      funext st t
      exact eval_reduceTripleCircuit t st
    rw [hf]
  rw [hfold]
  rw [foldl_reduceTriple_eval (weightTriples n w)
    (fun t ht ↦ by
      simp only [weightTriples, List.mem_filter, decide_eq_true_eq] at ht
      exact ht.2)]
  congr 2
  apply decide_eq_decide.mpr
  simp only [weightTriples, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨t, ⟨_, htw⟩, rfl | rfl, hstar⟩
    · refine ⟨by rw [← htw]; exact t.weight_starTerm.symm, t.coord,
        by simp [TernaryTriple.zeroTerm, t.base_coord], hstar⟩
    · refine ⟨by rw [← htw, t.weight_oneTerm]; exact t.weight_starTerm.symm, t.coord,
        by simp [TernaryTriple.oneTerm], ?_⟩
      have heq : Function.update t.oneTerm t.coord .star = t.starTerm := Function.update_idem ..
      simpa [TernaryTriple.idxStar, heq] using hstar
  · rintro ⟨huw, i, hui, hstar⟩
    let t : TernaryTriple n := ⟨i, Function.update u i .zero, by simp⟩
    have hstar_eq : t.starTerm = Function.update u i .star := Function.update_idem ..
    have htw : t.starTerm.weight = w := by
      rw [hstar_eq, Minterm.weight_update_star u hui, huw]
    refine ⟨t, ⟨mem_allTriples t, htw⟩, ?_, ?_⟩
    · cases hui_val : u i with
      | zero =>
        left
        funext j
        by_cases hj : j = i
        · subst hj; simp [t, TernaryTriple.zeroTerm, hui_val]
        · simp [t, TernaryTriple.zeroTerm, Function.update_of_ne hj]
      | one =>
        right
        funext j
        by_cases hj : j = i
        · subst hj; simp [t, TernaryTriple.oneTerm, hui_val]
        · simp [t, TernaryTriple.oneTerm, Function.update_of_ne hj]
      | star => exact absurd hui_val hui
    · simpa [TernaryTriple.idxStar, hstar_eq] using hstar

/-- Evaluating `qmcBoolPrefixCircuit n (k + 1)` applies `weightLayerCircuit n (k + 1)` to the
state after iteration `k`. -/
theorem eval_qmcBoolPrefixCircuit_succ {n k : ℕ} (I : Fin (3 ^ n) → Bool) :
    (qmcBoolPrefixCircuit n (k + 1)).eval Boolean.interpretation I =
      (weightLayerCircuit n (k + 1)).eval Boolean.interpretation
        ((qmcBoolPrefixCircuit n k).eval Boolean.interpretation I) := by
  unfold qmcBoolPrefixCircuit
  rw [List.range_succ, List.map_append, List.map_append, eval_composeCircuits_append]
  simp only [List.map_cons, List.map_nil, composeCircuits, Circuit.eval_comp, Circuit.id,
    Circuit.eval_wiring, Function.comp_id]

/-- Invariant of Algorithm 2 after completing outer iterations `1, ..., k` (`0 ≤ k ≤ n`):
layers `w < k` hold prime implicants, layer `w = k` holds all implicants, and layers `w > k`
remain `false`. -/
theorem qmcBoolPrefixCircuit_eval_support {n k : ℕ} (hk : k ≤ n)
    (f : Cslib.BooleanFunction n) (u : Minterm n) :
    (qmcBoolPrefixCircuit n k).eval Boolean.interpretation (supportIndicator f) (rho n u) =
      if u.weight < k then decide (IsPrimeImplicant f u)
      else if u.weight = k then decide (IsImplicant f u)
      else false := by
  induction k generalizing u with
  | zero =>
    simp only [qmcBoolPrefixCircuit, List.range_zero, List.map_nil, composeCircuits, Circuit.id,
      Circuit.eval_wiring, Function.comp_apply, id_eq, Nat.not_lt_zero, ↓reduceIte]
    by_cases hw : u.weight = 0
    · simp only [hw, ↓reduceIte]
      obtain ⟨x, rfl⟩ := (Minterm.weight_eq_zero_iff_exists_ofBitString u).mp hw
      rw [supportIndicator_rho_ofBitString]
      apply Bool.eq_iff_iff.mpr
      simp [isImplicant_ofBitString_iff]
    · simp only [hw, ↓reduceIte]
      exact supportIndicator_rho_of_weight_pos f (Nat.pos_of_ne_zero hw)
  | succ k ih =>
    have ih' : ∀ v : Minterm n,
        (qmcBoolPrefixCircuit n k).eval Boolean.interpretation (supportIndicator f) (rho n v) =
          if v.weight < k then decide (IsPrimeImplicant f v)
          else if v.weight = k then decide (IsImplicant f v)
          else false := fun v ↦ ih (Nat.le_of_succ_le hk) v
    have hmid (v : Minterm n) :
        (weightMergeCircuit n (k + 1)).eval Boolean.interpretation
          ((qmcBoolPrefixCircuit n k).eval Boolean.interpretation (supportIndicator f)) (rho n v) =
          if v.weight < k then decide (IsPrimeImplicant f v)
          else if v.weight = k ∨ v.weight = k + 1 then decide (IsImplicant f v)
          else false := by
      rw [eval_weightMergeCircuit, ih' v]
      by_cases hlt : v.weight < k
      · have hne : v.weight ≠ k + 1 := by omega
        simp [hlt, hne]
      · by_cases heqk : v.weight = k
        · simp [heqk]
        · by_cases heq1 : v.weight = k + 1
          · rw [heq1]
            have hnlt : ¬(k + 1 < k) := by omega
            have hnek : k + 1 ≠ k := by omega
            simp only [hnlt, hnek, ↓reduceIte, or_true, Bool.false_or]
            apply decide_eq_decide.mpr
            simp only [true_and]
            constructor
            · rintro ⟨i, hvi, h0, h1⟩
              rw [ih'] at h0 h1
              have hw0 : Minterm.weight (Function.update v i .zero) = k := by
                have := Minterm.weight_update_of_star v hvi (a := .zero) (by decide)
                omega
              have hw1 : Minterm.weight (Function.update v i .one) = k := by
                have := Minterm.weight_update_of_star v hvi (a := .one) (by decide)
                omega
              simp only [hw0, lt_irrefl, ↓reduceIte, decide_eq_true_eq] at h0
              simp only [hw1, lt_irrefl, ↓reduceIte, decide_eq_true_eq] at h1
              exact (isImplicant_iff_update_zero_and_one f v hvi).mpr ⟨h0, h1⟩
            · intro hv
              obtain ⟨i, s, t, hcomp, hcomb, hsi, hti, hsw, htw⟩ :=
                exists_compatibleAt_of_isImplicant_weight_pos hv (by omega)
              have hvi : v i = .star := by rw [← hcomb]; exact Minterm.combineAt_self i s
              have hs_eq : Function.update v i .zero = s := by
                rw [← hcomb]; exact hcomp.update_zero_combineAt
              have ht_eq : Function.update v i .one = t := by
                rw [← hcomb]; exact hcomp.update_one_combineAt
              refine ⟨i, hvi, ?_, ?_⟩
              · rw [ih', hs_eq]
                have hsk : s.weight = k := by omega
                simp [hsk, hsi]
              · rw [ih', ht_eq]
                have htk : t.weight = k := by omega
                simp [htk, hti]
          · simp [hlt, heqk, heq1]
    rw [eval_qmcBoolPrefixCircuit_succ, weightLayerCircuit, Circuit.eval_comp,
      eval_weightReduceCircuit, hmid u]
    by_cases hlt : u.weight < k
    · have hlt' : u.weight < k + 1 := by omega
      have hnek : u.weight ≠ k := by omega
      simp [hlt, hlt', hnek]
    · by_cases heqk : u.weight = k
      · have hlt' : u.weight < k + 1 := by omega
        simp only [heqk, lt_irrefl, ↓reduceIte, true_or, Nat.lt_succ_self]
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq, isPrimeImplicant_iff_no_single_star_implicant]
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
          decide_eq_false_iff_not, true_and, not_exists, not_and]
        constructor
        · rintro ⟨hu, hno⟩
          refine ⟨hu, fun i hui himp ↦ hno i hui ?_⟩
          rw [hmid]
          have hwstar : Minterm.weight (Function.update u i .star) = k + 1 := by
            rw [Minterm.weight_update_star u hui, heqk]
          have hnlt : ¬(k + 1 < k) := by omega
          simp [hwstar, hnlt, himp]
        · rintro ⟨hu, hno⟩
          refine ⟨hu, fun i hui hstar ↦ ?_⟩
          rw [hmid] at hstar
          have hwstar : Minterm.weight (Function.update u i .star) = k + 1 := by
            rw [Minterm.weight_update_star u hui, heqk]
          have hnlt : ¬(k + 1 < k) := by omega
          simp only [hwstar, hnlt, ↓reduceIte, or_true, decide_eq_true_eq] at hstar
          exact hno i hui hstar
      · by_cases heq1 : u.weight = k + 1
        · simp [heq1]
        · have hnlt : ¬(u.weight < k + 1) := by omega
          simp [hlt, heqk, heq1, hnlt]

/-- Evaluation of Algorithm 2 on the support of `f`: outputs the exact indicator vector of all
prime implicants of `f`. -/
theorem qmcBoolCircuit_eval_support {n : ℕ} (f : Cslib.BooleanFunction n) :
    (qmcBoolCircuit n).eval Boolean.interpretation (supportIndicator f) =
      primeImplicantIndicator f := by
  funext k
  have hk : k = rho n ((rho n).symm k) := (Equiv.apply_symm_apply (rho n) k).symm
  rw [hk]
  rw [qmcBoolCircuit, qmcBoolPrefixCircuit_eval_support (le_refl n) f ((rho n).symm k),
    primeImplicantIndicator_rho]
  have hle : ((rho n).symm k).weight ≤ n := Minterm.weight_le _
  by_cases hlt : ((rho n).symm k).weight < n
  · simp only [hlt, ↓reduceIte]
  · have heq : ((rho n).symm k).weight = n := by omega
    rw [heq]
    simp only [lt_irrefl, ↓reduceIte]
    apply decide_eq_decide.mpr
    constructor
    · intro hu
      rw [isPrimeImplicant_iff_no_single_star_implicant]
      refine ⟨hu, fun i hui _ ↦ ?_⟩
      have hdeg : 0 < ((rho n).symm k).degree := Minterm.degree_pos_of_ne_star hui
      have hsum := Minterm.weight_add_degree ((rho n).symm k)
      omega
    · exact fun hp ↦ hp.1

/-- **Theorem 1** (`main.tex:611-613`): The Quine-McCluskey algorithm is implemented by the
De Morgan Boolean circuit `qmcBoolCircuit n : Circuit Boolean.signature (3^n) (3^n)` mapping
the support indicator of any `f : Cslib.BooleanFunction n` to the indicator of all prime
implicants of `f`, using exactly `3^(n-1) · n` OR gates, `3^(n-1) · n` NOT gates, `3^n · n`
AND gates, and `0` constant gates. -/
theorem theorem1_qmc_boolean_circuit (n : ℕ) :
    (∀ f : Cslib.BooleanFunction n,
      (qmcBoolCircuit n).eval Boolean.interpretation (supportIndicator f) =
        primeImplicantIndicator f) ∧
    orGateCount (qmcBoolCircuit n) = 3 ^ (n - 1) * n ∧
    notGateCount (qmcBoolCircuit n) = 3 ^ (n - 1) * n ∧
    andGateCount (qmcBoolCircuit n) = 3 ^ n * n ∧
    constGateCount (qmcBoolCircuit n) = 0 :=
  ⟨qmcBoolCircuit_eval_support, qmcBoolCircuit_or_count n, qmcBoolCircuit_not_count n,
    qmcBoolCircuit_and_count n, qmcBoolCircuit_const_count n⟩

/-! ### Lemma 1 (`main.tex:662-689`): Counterexamples and Sharp Repair -/

/-- Auxiliary recursion by weight `w` for `MergeAll` in Lemma 1 (`main.tex:665-669`). -/
@[expose]
def mergeAllSpecAux {n : ℕ} (I : Fin (3 ^ n) → Bool) : ℕ → Minterm n → Bool
  | 0, u => I (rho n u)
  | w + 1, u =>
      decide (∃ i : Fin n, u i = .star ∧
        mergeAllSpecAux I w (Function.update u i .zero) = true ∧
        mergeAllSpecAux I w (Function.update u i .one) = true)

/-- The `MergeAll` map of Lemma 1 (`main.tex:665-669`), defined recursively by wildcard weight. -/
@[expose]
def mergeAllSpec {n : ℕ} (I : Fin (3 ^ n) → Bool) (u : Minterm n) : Bool :=
  mergeAllSpecAux I u.weight u

/-- Recursive defining equation of `mergeAllSpec` (`main.tex:665-669`). -/
theorem mergeAllSpec_eq {n : ℕ} (I : Fin (3 ^ n) → Bool) (u : Minterm n) :
    mergeAllSpec I u =
      if u.weight = 0 then I (rho n u)
      else decide (∃ i : Fin n, u i = .star ∧
        mergeAllSpec I (Function.update u i .zero) = true ∧
        mergeAllSpec I (Function.update u i .one) = true) := by
  cases hw : u.weight with
  | zero =>
    simp [mergeAllSpec, hw, mergeAllSpecAux]
  | succ w =>
    simp only [mergeAllSpec, hw, Nat.add_one_ne_zero, ↓reduceIte, mergeAllSpecAux]
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨i, hi, h0, h1⟩
      have hw0 : Minterm.weight (Function.update u i .zero) = w := by
        have := Minterm.weight_update_of_star u hi (a := .zero) (by decide)
        omega
      have hw1 : Minterm.weight (Function.update u i .one) = w := by
        have := Minterm.weight_update_of_star u hi (a := .one) (by decide)
        omega
      exact ⟨i, hi, by simpa [hw0] using h0, by simpa [hw1] using h1⟩
    · rintro ⟨i, hi, h0, h1⟩
      have hw0 : Minterm.weight (Function.update u i .zero) = w := by
        have := Minterm.weight_update_of_star u hi (a := .zero) (by decide)
        omega
      have hw1 : Minterm.weight (Function.update u i .one) = w := by
        have := Minterm.weight_update_of_star u hi (a := .one) (by decide)
        omega
      exact ⟨i, hi, by simpa [hw0] using h0, by simpa [hw1] using h1⟩

/-- The literal `ReduceAll` formula printed in Lemma 1 (`main.tex:670-672`) with `⋀`:
`O_lit(s) = M(s) ∧ ¬(⋀_{u, t : s + t = u} M(u))`. -/
@[expose]
def reduceAllLiteralAnd {n : ℕ} (M : Minterm n → Bool) (s : Minterm n) : Bool :=
  M s && !decide (∀ i : Fin n, s i ≠ .star → M (Function.update s i .star) = true)

/-- The repaired `ReduceAll` formula for Lemma 1 (`main.tex:670-672`), replacing `⋀` with `⋁`:
`O(s) = M(s) ∧ ¬(⋁_{u, t : s + t = u} M(u))`. -/
@[expose]
def reduceAllSpec {n : ℕ} (M : Minterm n → Bool) (s : Minterm n) : Bool :=
  M s && !decide (∃ i : Fin n, s i ≠ .star ∧ M (Function.update s i .star) = true)

/-- **Lemma 1 (Part 1, `main.tex:676-679`)**: on `I = supportIndicator f`, `mergeAllSpec I u = 1`
iff `u ∈ L_w` (Algorithm 1) iff `S(u) = 1` at iteration `w` before the second inner loop in
Algorithm 2 (where `w = u.weight`). -/
theorem lemma1_mergeAll_equiv {n : ℕ} (f : Cslib.BooleanFunction n) (u : Minterm n) :
    (mergeAllSpec (supportIndicator f) u = true ↔ u ∈ qmcLevel f u.weight) ∧
    (u ∈ qmcLevel f u.weight ↔
      qmcBoolStateBeforeReduce (supportIndicator f) u.weight (rho n u) = true) := by
  have hM : ∀ w (v : Minterm n), v.weight = w →
      (mergeAllSpecAux (supportIndicator f) w v = true ↔ IsImplicant f v) := by
    intro w
    induction w with
    | zero =>
      intro v hv
      obtain ⟨x, rfl⟩ := (Minterm.weight_eq_zero_iff_exists_ofBitString v).mp hv
      simp [mergeAllSpecAux, supportIndicator_rho_ofBitString, isImplicant_ofBitString_iff]
    | succ w ih =>
      intro v hv
      simp only [mergeAllSpecAux, decide_eq_true_eq]
      constructor
      · rintro ⟨i, hvi, h0, h1⟩
        have hw0 : Minterm.weight (Function.update v i .zero) = w := by
          have := Minterm.weight_update_of_star v hvi (a := .zero) (by decide)
          omega
        have hw1 : Minterm.weight (Function.update v i .one) = w := by
          have := Minterm.weight_update_of_star v hvi (a := .one) (by decide)
          omega
        exact (isImplicant_iff_update_zero_and_one f v hvi).mpr
          ⟨(ih _ hw0).mp h0, (ih _ hw1).mp h1⟩
      · intro hv_imp
        obtain ⟨i, s, t, hcomp, hcomb, hsi, hti, hsw, htw⟩ :=
          exists_compatibleAt_of_isImplicant_weight_pos hv_imp (by omega)
        have hvi : v i = .star := by rw [← hcomb]; exact Minterm.combineAt_self i s
        have hs_eq : Function.update v i .zero = s := by
          rw [← hcomb]; exact hcomp.update_zero_combineAt
        have ht_eq : Function.update v i .one = t := by
          rw [← hcomb]; exact hcomp.update_one_combineAt
        refine ⟨i, hvi, ?_, ?_⟩
        · rw [hs_eq]; exact (ih s (by omega)).mpr hsi
        · rw [ht_eq]; exact (ih t (by omega)).mpr hti
  have h1 : mergeAllSpec (supportIndicator f) u = true ↔ u ∈ qmcLevel f u.weight := by
    rw [mergeAllSpec, hM u.weight u rfl, mem_qmcLevel_iff]
    simp
  have h2 : u ∈ qmcLevel f u.weight ↔
      qmcBoolStateBeforeReduce (supportIndicator f) u.weight (rho n u) = true := by
    rw [mem_qmcLevel_iff]
    simp only [true_and]
    cases hw : u.weight with
    | zero =>
      obtain ⟨x, rfl⟩ := (Minterm.weight_eq_zero_iff_exists_ofBitString u).mp hw
      simp [qmcBoolStateBeforeReduce, supportIndicator_rho_ofBitString,
        isImplicant_ofBitString_iff]
    | succ k =>
      have hk : k ≤ n := by
        have := Minterm.weight_le u
        omega
      have hnlt : ¬(k + 1 < k) := by omega
      have hne : k + 1 ≠ k := by omega
      simp only [qmcBoolStateBeforeReduce]
      rw [eval_weightMergeCircuit, qmcBoolPrefixCircuit_eval_support hk f u, hw]
      simp only [hnlt, hne, ↓reduceIte, Bool.false_or, decide_eq_true_eq, true_and]
      constructor
      · intro hu
        obtain ⟨i, s, t, hcomp, hcomb, hsi, hti, hsw, htw⟩ :=
          exists_compatibleAt_of_isImplicant_weight_pos hu (by omega)
        have hui : u i = .star := by rw [← hcomb]; exact Minterm.combineAt_self i s
        have hs_eq : Function.update u i .zero = s := by
          rw [← hcomb]; exact hcomp.update_zero_combineAt
        have ht_eq : Function.update u i .one = t := by
          rw [← hcomb]; exact hcomp.update_one_combineAt
        refine ⟨i, hui, ?_, ?_⟩
        · rw [qmcBoolPrefixCircuit_eval_support hk f, hs_eq]
          have hsk : s.weight = k := by omega
          simp [hsk, hsi]
        · rw [qmcBoolPrefixCircuit_eval_support hk f, ht_eq]
          have htk : t.weight = k := by omega
          simp [htk, hti]
      · rintro ⟨i, hui, h0, h1⟩
        rw [qmcBoolPrefixCircuit_eval_support hk f] at h0 h1
        have hw0 : Minterm.weight (Function.update u i .zero) = k := by
          have := Minterm.weight_update_of_star u hui (a := .zero) (by decide)
          omega
        have hw1 : Minterm.weight (Function.update u i .one) = k := by
          have := Minterm.weight_update_of_star u hui (a := .one) (by decide)
          omega
        simp only [hw0, lt_irrefl, ↓reduceIte, decide_eq_true_eq] at h0
        simp only [hw1, lt_irrefl, ↓reduceIte, decide_eq_true_eq] at h1
        exact (isImplicant_iff_update_zero_and_one f u hui).mpr ⟨h0, h1⟩
  exact ⟨h1, h2⟩

/-- **Case-1 counterexample to Lemma 1's literal `⋀`-formula** (`main.tex:670-672`): for `n = 2`,
`f(x₀, x₁) = ¬(x₀ ∧ x₁)`, and `s = 01` (redundant implicant since `0*` is an implicant), the
literal `⋀`-formula gives `true` while `s ∉ L'_0` (not prime). -/
theorem lemma1_literal_and_counterexample :
    let f : Cslib.BooleanFunction 2 := fun x ↦ !(x 0 && x 1)
    let s : Minterm 2 := ![Symbol.zero, Symbol.one]
    reduceAllLiteralAnd (mergeAllSpec (supportIndicator f)) s = true ∧
      s ∉ qmcPrimeLevel f s.weight := by
  intro f s
  have hM : ∀ u : Minterm 2, mergeAllSpec (supportIndicator f) u = true ↔ IsImplicant f u := by
    intro u
    rw [(lemma1_mergeAll_equiv f u).1, mem_qmcLevel_iff]
    simp
  have hs_imp : IsImplicant f s := by
    intro x hx
    rw [Minterm.eval_eq_true_iff] at hx
    have h0 := hx 0
    simp only [s, Matrix.cons_val_zero, Symbol.matchesBit_zero, Bool.not_eq_true'] at h0
    simp [f, h0]
  have h0star_imp : IsImplicant f ![Symbol.zero, Symbol.star] := by
    intro x hx
    rw [Minterm.eval_eq_true_iff] at hx
    have h0 := hx 0
    simp only [Matrix.cons_val_zero, Symbol.matchesBit_zero, Bool.not_eq_true'] at h0
    simp [f, h0]
  have hstar1_not_imp : ¬IsImplicant f ![Symbol.star, Symbol.one] := by
    intro himp
    let x11 : Cslib.BitString 2 := fun _ ↦ true
    have h11 : Minterm.eval ![Symbol.star, Symbol.one] x11 = true := by
      rw [Minterm.eval_eq_true_iff]
      intro i
      fin_cases i <;> rfl
    have hf := himp x11 h11
    simp [f, x11] at hf
  constructor
  · unfold reduceAllLiteralAnd
    have hMs : mergeAllSpec (supportIndicator f) s = true := (hM s).mpr hs_imp
    rw [hMs]
    simp only [Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not, not_forall]
    refine ⟨0, by decide, ?_⟩
    have hupd : Function.update s 0 .star = ![Symbol.star, Symbol.one] := by
      funext i; fin_cases i <;> rfl
    rw [hupd]
    intro htrue
    exact hstar1_not_imp ((hM _).mp htrue)
  · rw [mem_qmcPrimeLevel_iff, isPrimeImplicant_iff_no_single_star_implicant]
    rintro ⟨_, _, hno⟩
    have hupd : Function.update s 1 .star = ![Symbol.zero, Symbol.star] := by
      funext i; fin_cases i <;> rfl
    exact hno 1 (by decide) (hupd ▸ h0star_imp)

/-- **Second Case-1 counterexample to Lemma 1's literal `⋀`-formula** (`main.tex:670-672`): for
`n = 2`, `f = constTrue 2`, and `s = **` (the unique prime implicant), the empty conjunction
evaluates to `true`, so `reduceAllLiteralAnd` yields `false` while `** ∈ L'_2`. -/
theorem lemma1_literal_and_empty_counterexample :
    let s : Minterm 2 := ![Symbol.star, Symbol.star]
    reduceAllLiteralAnd (mergeAllSpec (supportIndicator (constTrue 2))) s = false ∧
      s ∈ qmcPrimeLevel (constTrue 2) s.weight := by
  intro s
  constructor
  · unfold reduceAllLiteralAnd
    have hall : ∀ i : Fin 2, s i ≠ .star →
        mergeAllSpec (supportIndicator (constTrue 2)) (Function.update s i .star) = true := by
      intro i hi
      fin_cases i <;> exact absurd rfl hi
    rw [decide_eq_true hall]
    simp
  · rw [mem_qmcPrimeLevel_iff, isPrimeImplicant_iff_no_single_star_implicant]
    refine ⟨rfl, isImplicant_constTrue s, fun i hi _ ↦ ?_⟩
    fin_cases i <;> exact absurd rfl hi

/-- **Case-1 counterexample to Lemma 1(2)'s iteration-`w` index** (`main.tex:681-684`): for `n = 2`,
`f = constTrue 2`, and `u = 0*` (weight `w = 1`), right after iteration `w = 1`'s second inner
loop in Algorithm 2 we still have `S(0*) = true`, whereas `0* ∉ L'_1` (it is only reduced at
iteration `w + 1 = 2`). -/
theorem lemma1_iter_w_index_counterexample :
    let u : Minterm 2 := ![Symbol.zero, Symbol.star]
    u.weight = 1 ∧
      qmcBoolStateAfterReduce (supportIndicator (constTrue 2)) 1 (rho 2 u) = true ∧
      u ∉ qmcPrimeLevel (constTrue 2) 1 := by
  intro u
  have hw : u.weight = 1 := by decide
  refine ⟨hw, ?_, ?_⟩
  · unfold qmcBoolStateAfterReduce
    rw [qmcBoolPrefixCircuit_eval_support (by omega : 1 ≤ 2) (constTrue 2) u, hw]
    simp [isImplicant_constTrue]
  · rw [mem_qmcPrimeLevel_iff, isPrimeImplicant_iff_no_single_star_implicant]
    rintro ⟨_, _, hno⟩
    exact hno 0 (by decide) (isImplicant_constTrue _)

/-- **Repaired Lemma 1 (Part 2, `main.tex:681-686`)**: using `⋁` in `reduceAllSpec` and
evaluating Algorithm 2 after iteration `min (u.weight + 1) n` (and at termination),
`reduceAllSpec (mergeAllSpec I_f) u = 1 ↔ u ∈ L'_w ↔ S_{after, min(w+1, n)}(u) = 1 ↔ O_alg2(u) = 1`.
-/
theorem lemma1_reduceAll_equiv {n : ℕ} (f : Cslib.BooleanFunction n) (u : Minterm n) :
    (reduceAllSpec (mergeAllSpec (supportIndicator f)) u = true ↔ u ∈ qmcPrimeLevel f u.weight) ∧
    (u ∈ qmcPrimeLevel f u.weight ↔
      qmcBoolStateAfterReduce (supportIndicator f) (min (u.weight + 1) n) (rho n u) = true) ∧
    (u ∈ qmcPrimeLevel f u.weight ↔
      (qmcBoolCircuit n).eval Boolean.interpretation (supportIndicator f) (rho n u) = true) := by
  have hM (v : Minterm n) : mergeAllSpec (supportIndicator f) v = true ↔ IsImplicant f v := by
    rw [(lemma1_mergeAll_equiv f v).1, mem_qmcLevel_iff]
    simp
  have h1 : reduceAllSpec (mergeAllSpec (supportIndicator f)) u = true ↔
      u ∈ qmcPrimeLevel f u.weight := by
    rw [mem_qmcPrimeLevel_iff, isPrimeImplicant_iff_no_single_star_implicant]
    unfold reduceAllSpec
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and,
      hM, true_and]
  have h2 : u ∈ qmcPrimeLevel f u.weight ↔
      qmcBoolStateAfterReduce (supportIndicator f) (min (u.weight + 1) n) (rho n u) = true := by
    rw [mem_qmcPrimeLevel_iff]
    simp only [true_and, qmcBoolStateAfterReduce]
    rw [qmcBoolPrefixCircuit_eval_support (Nat.min_le_right _ _) f u]
    have hle := Minterm.weight_le u
    by_cases hlt : u.weight < n
    · have hmin : min (u.weight + 1) n = u.weight + 1 := Nat.min_eq_left (by omega)
      simp [hmin]
    · have heq : u.weight = n := by omega
      have hmin : min (u.weight + 1) n = n := Nat.min_eq_right (by omega)
      rw [hmin, heq]
      simp only [lt_irrefl, ↓reduceIte, decide_eq_true_eq]
      constructor
      · exact fun hp ↦ hp.1
      · intro hu
        rw [isPrimeImplicant_iff_no_single_star_implicant]
        refine ⟨hu, fun i hui _ ↦ ?_⟩
        have hdeg : 0 < u.degree := Minterm.degree_pos_of_ne_star hui
        have hsum := Minterm.weight_add_degree u
        omega
  have h3 : u ∈ qmcPrimeLevel f u.weight ↔
      (qmcBoolCircuit n).eval Boolean.interpretation (supportIndicator f) (rho n u) = true := by
    rw [mem_qmcPrimeLevel_iff, qmcBoolCircuit_eval_support, primeImplicantIndicator_rho]
    simp
  exact ⟨h1, h2, h3⟩

end Papers.arxiv_2302_10083
