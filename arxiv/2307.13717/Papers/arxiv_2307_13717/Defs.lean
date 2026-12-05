module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Axel Durbet, Kevin Thiry-Atighehchi, Dorine
   Chagnon, Paul-Marie Grollemund, "Exploit the Leak: Understanding Risks in Biometric
   Matchers", arXiv:2307.13717v1, https://arxiv.org/abs/2307.13717v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.InformationTheory.Hamming
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Card

/-!
# Core Definitions for Biometric Matcher Leakage Analysis

Formalizes Section 2 (`main.tex:208-267`) of Durbet, Thiry-Atighehchi, Chagnon, and Grollemund,
*"Exploit the Leak: Understanding Risks in Biometric Matchers"* (`arXiv:2307.13717`):

- Templates in $\mathbb{Z}_q^n = \{0, \dots, q-1\}^n$ modeled as `Fin n → Fin q` equipped with
  Mathlib's canonical `hammingDist`.
- The error-position set `errorPositions x y` and integer coordinate-difference vector
  `errorDiff x y`.
- All seven leakage oracle models (`minimalOracle`, `belowDistOracle`, `belowPosOracle`,
  `belowPosValOracle`, `bothDistOracle`, `bothPosOracle`, `bothPosValOracle`) over
  `Cslib.OracleComp` with deterministic execution `runOracle` and worst-case query budget
  `Cslib.OracleComp.IsQueryBounded`.
- Reusable prefix exhaustive search (`allVectors`, `padPrefix`, `prefixCandidates`, `searchList`)
  shared across the below-threshold and minimal-leakage attacks.
-/

public section

namespace Papers.arxiv_2307_13717

open Cslib

/-! ### Error Positions and Integer Error Values -/

/-- The set of coordinate indices where two templates `x, y : Fin n → Fin q` differ. -/
def errorPositions {n q : ℕ} (x y : Fin n → Fin q) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ x i ≠ y i

/-- Membership characterization for `errorPositions`. -/
@[simp] theorem mem_errorPositions {n q : ℕ} {x y : Fin n → Fin q} {i : Fin n} :
    i ∈ errorPositions x y ↔ x i ≠ y i := by
  simp [errorPositions]

/-- Knowledge of the erroneous coordinate positions determines the Hamming distance
(`main.tex:259`). -/
theorem card_errorPositions {n q : ℕ} (x y : Fin n → Fin q) :
    (errorPositions x y).card = hammingDist x y := by
  rfl

/-- Updating a matching coordinate `y i = x i` to a different value `v ≠ y i` increases the
Hamming distance by `1`. -/
theorem hammingDist_update_of_eq {n q : ℕ} (x y : Fin n → Fin q) (i : Fin n) (v : Fin q)
    (heq : x i = y i) (hne : v ≠ y i) :
    hammingDist x (Function.update y i v) = hammingDist x y + 1 := by
  have h1 : errorPositions x (Function.update y i v) = insert i (errorPositions x y) := by
    ext j
    simp only [mem_errorPositions, Finset.mem_insert]
    by_cases hji : j = i
    · subst hji
      simp [Function.update_self, heq, hne.symm]
    · simp [hji]
  have hnotmem : i ∉ errorPositions x y := by
    simp [mem_errorPositions, heq]
  rw [← card_errorPositions, ← card_errorPositions, h1, Finset.card_insert_of_notMem hnotmem]

/-- Updating an erroneous coordinate `x i ≠ y i` to the true value `x i` decreases the Hamming
distance by `1`. -/
theorem hammingDist_update_self_of_ne {n q : ℕ} (x y : Fin n → Fin q) (i : Fin n)
    (hne : x i ≠ y i) :
    hammingDist x (Function.update y i (x i)) + 1 = hammingDist x y := by
  have h1 : insert i (errorPositions x (Function.update y i (x i))) = errorPositions x y := by
    ext j
    simp only [mem_errorPositions, Finset.mem_insert]
    by_cases hji : j = i
    · subst hji
      simp [Function.update_self, hne]
    · simp [hji]
  have hnotmem : i ∉ errorPositions x (Function.update y i (x i)) := by
    simp [mem_errorPositions, Function.update_self]
  rw [← card_errorPositions, ← card_errorPositions, ← h1, Finset.card_insert_of_notMem hnotmem]

/-- Updating an erroneous coordinate `x i ≠ y i` to another wrong value `v ≠ x i` leaves the
Hamming distance unchanged. -/
theorem hammingDist_update_of_ne_of_ne {n q : ℕ} (x y : Fin n → Fin q) (i : Fin n) (v : Fin q)
    (hne : x i ≠ y i) (hv : v ≠ x i) :
    hammingDist x (Function.update y i v) = hammingDist x y := by
  rw [← card_errorPositions, ← card_errorPositions]
  congr 1
  ext j
  simp only [mem_errorPositions]
  by_cases hji : j = i
  · subst hji
    simp [Function.update_self, hne, hv.symm]
  · simp [Function.update_of_ne hji]

/-- Coordinatewise integer error values `x_i - y_i ∈ ℤ` (`main.tex:401`). -/
def errorDiff {n q : ℕ} (x y : Fin n → Fin q) : Fin n → ℤ :=
  fun i ↦ (x i : ℤ) - (y i : ℤ)

/-- Pointwise evaluation of `errorDiff`. -/
@[simp] theorem errorDiff_apply {n q : ℕ} (x y : Fin n → Fin q) (i : Fin n) :
    errorDiff x y i = (x i : ℤ) - (y i : ℤ) := by
  rfl

/-- `errorDiff x y i = 0` holds iff `x i = y i`. -/
theorem errorDiff_eq_zero_iff {n q : ℕ} {x y : Fin n → Fin q} {i : Fin n} :
    errorDiff x y i = 0 ↔ x i = y i := by
  simp only [errorDiff, sub_eq_zero, Int.ofNat_inj, Fin.ext_iff]

/-- The error positions are determined by the support of `errorDiff`. -/
theorem errorPositions_eq_filter_errorDiff {n q : ℕ} (x y : Fin n → Fin q) :
    errorPositions x y = Finset.univ.filter fun i ↦ errorDiff x y i ≠ 0 := by
  ext i
  simp only [mem_errorPositions, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
    errorDiff_eq_zero_iff]

/-- Reconstruct a template in `Fin n → Fin q` from a query `y` and leaked integer errors
`d i = (x i : ℤ) - (y i : ℤ)`. -/
def reconstructFromDiff {n q : ℕ} (hq : 0 < q) (y : Fin n → Fin q) (d : Fin n → ℤ) :
    Fin n → Fin q :=
  fun i ↦ ⟨((y i : ℤ) + d i).toNat % q, Nat.mod_lt _ hq⟩

/-- Adding the leaked integer error vector `errorDiff x y` to `y` recovers `x` exactly. -/
theorem reconstructFromDiff_errorDiff {n q : ℕ} (hq : 0 < q) (x y : Fin n → Fin q) :
    reconstructFromDiff hq y (errorDiff x y) = x := by
  funext i
  apply Fin.ext
  have hsum : ((y i : ℤ) + ((x i : ℤ) - (y i : ℤ))) = ((x i : ℕ) : ℤ) := by omega
  simp only [reconstructFromDiff, errorDiff, hsum, Int.toNat_natCast,
    Nat.mod_eq_of_lt (x i).isLt]

/-! ### Oracle Specifications and Leakage Models -/

/-- Constant-response oracle specification over query space `Fin n → Fin q`. -/
abbrev constSpec (n q : ℕ) (R : Type) : OracleSpec (Fin n → Fin q) :=
  fun _ ↦ R

/-- Minimal (one-bit) matching oracle `Match_{x,ε}` (`main.tex:224-230`): returns `true` iff
`hammingDist x y ≤ ε`. -/
def minimalOracle {n q : ℕ} (x : Fin n → Fin q) (ε : ℕ) (y : Fin n → Fin q) : Bool :=
  decide (hammingDist x y ≤ ε)

/-- `minimalOracle x ε y = true` iff `hammingDist x y ≤ ε`. -/
@[simp] theorem minimalOracle_eq_true_iff {n q : ℕ} {x y : Fin n → Fin q} {ε : ℕ} :
    minimalOracle x ε y = true ↔ hammingDist x y ≤ ε := by
  simp [minimalOracle]

/-- `minimalOracle x ε y = false` iff `ε < hammingDist x y`. -/
@[simp] theorem minimalOracle_eq_false_iff {n q : ℕ} {x y : Fin n → Fin q} {ε : ℕ} :
    minimalOracle x ε y = false ↔ ε < hammingDist x y := by
  simp [minimalOracle]

/-- Distance leakage strictly below (or at) the threshold (`main.tex:299-303`). -/
def belowDistOracle {n q : ℕ} (x : Fin n → Fin q) (ε : ℕ) (y : Fin n → Fin q) : Option ℕ :=
  if hammingDist x y ≤ ε then some (hammingDist x y) else none

/-- Characterization of `belowDistOracle` returning `some d`. -/
theorem belowDistOracle_eq_some_iff {n q : ℕ} {x y : Fin n → Fin q} {ε d : ℕ} :
    belowDistOracle x ε y = some d ↔ hammingDist x y ≤ ε ∧ hammingDist x y = d := by
  unfold belowDistOracle
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Characterization of `belowDistOracle` returning `none`. -/
@[simp] theorem belowDistOracle_eq_none_iff {n q : ℕ} {x y : Fin n → Fin q} {ε : ℕ} :
    belowDistOracle x ε y = none ↔ ε < hammingDist x y := by
  unfold belowDistOracle
  split_ifs with h
  · simp [Nat.not_lt.mpr h]
  · simp [Nat.lt_of_not_ge h]

/-- Error-position leakage below (or at) the threshold (`main.tex:311-315`). -/
def belowPosOracle {n q : ℕ} (x : Fin n → Fin q) (ε : ℕ) (y : Fin n → Fin q) :
    Option (Finset (Fin n)) :=
  if hammingDist x y ≤ ε then some (errorPositions x y) else none

/-- Characterization of `belowPosOracle` returning `some E`. -/
theorem belowPosOracle_eq_some_iff {n q : ℕ} {x y : Fin n → Fin q} {ε : ℕ} {E : Finset (Fin n)} :
    belowPosOracle x ε y = some E ↔ hammingDist x y ≤ ε ∧ errorPositions x y = E := by
  unfold belowPosOracle
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Error-position and error-value leakage below (or at) the threshold (`main.tex:325-329`). -/
def belowPosValOracle {n q : ℕ} (x : Fin n → Fin q) (ε : ℕ) (y : Fin n → Fin q) :
    Option (Fin n → ℤ) :=
  if hammingDist x y ≤ ε then some (errorDiff x y) else none

/-- Characterization of `belowPosValOracle` returning `some d`. -/
theorem belowPosValOracle_eq_some_iff {n q : ℕ} {x y : Fin n → Fin q} {ε : ℕ} {d : Fin n → ℤ} :
    belowPosValOracle x ε y = some d ↔ hammingDist x y ≤ ε ∧ errorDiff x y = d := by
  unfold belowPosValOracle
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Characterization of `belowPosValOracle` returning `none`. -/
@[simp] theorem belowPosValOracle_eq_none_iff {n q : ℕ} {x y : Fin n → Fin q} {ε : ℕ} :
    belowPosValOracle x ε y = none ↔ ε < hammingDist x y := by
  unfold belowPosValOracle
  split_ifs with h
  · simp [Nat.not_lt.mpr h]
  · simp [Nat.lt_of_not_ge h]

/-- Distance leakage both below and above the threshold (`main.tex:352-356`). -/
def bothDistOracle {n q : ℕ} (x : Fin n → Fin q) (ε : ℕ) (y : Fin n → Fin q) : Bool × ℕ :=
  (minimalOracle x ε y, hammingDist x y)

/-- The second projection of `bothDistOracle` is always `hammingDist x y`. -/
@[simp] theorem bothDistOracle_snd {n q : ℕ} (x : Fin n → Fin q) (ε : ℕ) (y : Fin n → Fin q) :
    (bothDistOracle x ε y).2 = hammingDist x y := by
  rfl

/-- Error-position leakage both below and above the threshold (`main.tex:364-368`). -/
def bothPosOracle {n q : ℕ} (x : Fin n → Fin q) (ε : ℕ) (y : Fin n → Fin q) :
    Bool × Finset (Fin n) :=
  (minimalOracle x ε y, errorPositions x y)

/-- The second projection of `bothPosOracle` is always `errorPositions x y`. -/
@[simp] theorem bothPosOracle_snd {n q : ℕ} (x : Fin n → Fin q) (ε : ℕ) (y : Fin n → Fin q) :
    (bothPosOracle x ε y).2 = errorPositions x y := by
  rfl

/-- Error-position and error-value leakage both below and above the threshold
(`main.tex:389-392`). -/
def bothPosValOracle {n q : ℕ} (x : Fin n → Fin q) (ε : ℕ) (y : Fin n → Fin q) :
    Bool × (Fin n → ℤ) :=
  (minimalOracle x ε y, errorDiff x y)

/-- The second projection of `bothPosValOracle` is always `errorDiff x y`. -/
@[simp] theorem bothPosValOracle_snd {n q : ℕ} (x : Fin n → Fin q) (ε : ℕ) (y : Fin n → Fin q) :
    (bothPosValOracle x ε y).2 = errorDiff x y := by
  rfl

/-! ### Deterministic Execution of Adaptive Oracle Programs -/

/-- Run an adaptive `OracleComp` deterministically against a concrete oracle function. -/
def runOracle {n q : ℕ} {R α : Type} (oracle : (Fin n → Fin q) → R)
    (prog : OracleComp (constSpec n q R) α) : α :=
  OracleComp.interpret (m := Id) oracle prog

/-- Evaluating `pure a` returns `a`. -/
@[simp] theorem runOracle_pure {n q : ℕ} {R α : Type} (oracle : (Fin n → Fin q) → R) (a : α) :
    runOracle oracle (pure a) = a := by
  rfl

/-- Evaluating a single oracle query returns `oracle y`. -/
@[simp] theorem runOracle_query {n q : ℕ} {R : Type} (oracle : (Fin n → Fin q) → R)
    (y : Fin n → Fin q) :
    runOracle oracle (OracleComp.query (spec := constSpec n q R) y) = oracle y :=
  OracleComp.interpret_query (m := Id) oracle y

/-- Evaluating a bind evaluates the first computation and feeds the result to the continuation. -/
@[simp] theorem runOracle_bind {n q : ℕ} {R α β : Type} (oracle : (Fin n → Fin q) → R)
    (prog : OracleComp (constSpec n q R) α) (cont : α → OracleComp (constSpec n q R) β) :
    runOracle oracle (prog >>= cont) = runOracle oracle (cont (runOracle oracle prog)) :=
  OracleComp.interpret_bind (m := Id) oracle prog cont

/-- Evaluating a mapped computation applies the postprocessing function to the output. -/
@[simp] theorem runOracle_map {n q : ℕ} {R α β : Type} (oracle : (Fin n → Fin q) → R)
    (f : α → β) (prog : OracleComp (constSpec n q R) α) :
    runOracle oracle (f <$> prog) = f (runOracle oracle prog) :=
  OracleComp.interpret_map (m := Id) oracle f prog

/-! ### Exhaustive Prefix Search -/

/-- Exhaustive computable enumeration of all vectors in `Fin k → Fin q`. -/
def allVectors : (k q : ℕ) → List (Fin k → Fin q)
  | 0, _ => [Fin.elim0]
  | k + 1, q => (List.finRange q).flatMap fun a ↦ (allVectors k q).map (Fin.cons a)

/-- The enumeration `allVectors k q` has exact length `q ^ k`. -/
theorem length_allVectors (k q : ℕ) : (allVectors k q).length = q ^ k := by
  induction k with
  | zero => simp [allVectors]
  | succ k ih =>
    simp only [allVectors, List.length_flatMap, List.length_map, ih, List.map_const',
      List.sum_replicate, List.length_finRange, smul_eq_mul, pow_succ']

/-- Every vector `v : Fin k → Fin q` appears in `allVectors k q`. -/
theorem mem_allVectors {k q : ℕ} (v : Fin k → Fin q) : v ∈ allVectors k q := by
  induction k with
  | zero =>
    have hv : v = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    simp [allVectors, hv]
  | succ k ih =>
    rw [allVectors, List.mem_flatMap]
    refine ⟨v 0, List.mem_finRange (v 0), List.mem_map.mpr ⟨Fin.tail v, ih (Fin.tail v), ?_⟩⟩
    exact Fin.cons_self_tail v

/-- Extend a prefix `v : Fin k → Fin q` to `Fin n → Fin q` by padding remaining entries with `0`. -/
def padPrefix {n q : ℕ} (hq : 0 < q) (k : ℕ) (v : Fin k → Fin q) : Fin n → Fin q :=
  fun i ↦ if h : i.val < k then v ⟨i.val, h⟩ else ⟨0, hq⟩

/-- Candidate list of `q ^ (n - ε)` vectors fixing the last `min n ε` coordinates to `0`. -/
def prefixCandidates (n q ε : ℕ) (hq : 0 < q) : List (Fin n → Fin q) :=
  (allVectors (n - ε) q).map (padPrefix hq (n - ε))

/-- `prefixCandidates n q ε hq` has length `q ^ (n - ε)`. -/
theorem length_prefixCandidates (n q ε : ℕ) (hq : 0 < q) :
    (prefixCandidates n q ε hq).length = q ^ (n - ε) := by
  simp [prefixCandidates, length_allVectors]

/-- Every target `x : Fin n → Fin q` has a candidate in `prefixCandidates n q ε hq` within
Hamming distance `ε`. -/
theorem exists_mem_prefixCandidates_hammingDist_le {n q ε : ℕ} (hq : 0 < q) (x : Fin n → Fin q) :
    ∃ y ∈ prefixCandidates n q ε hq, hammingDist x y ≤ ε := by
  let v : Fin (n - ε) → Fin q := fun j ↦ x ⟨j.val, by omega⟩
  refine ⟨padPrefix hq (n - ε) v, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨v, mem_allVectors v, rfl⟩
  · have hsub :
        (Finset.univ.filter fun i : Fin n ↦ x i ≠ padPrefix hq (n - ε) v i) ⊆
          (Finset.univ.filter fun i : Fin n ↦ n - ε ≤ i.val) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hlt
      push Not at hlt
      apply hi
      simp [padPrefix, v, hlt]
    have hcard_tail : (Finset.univ.filter fun i : Fin n ↦ n - ε ≤ i.val).card ≤ ε := by
      let f : Fin n → ℕ := Fin.val
      have hinj : Set.InjOn f ↑(Finset.univ.filter fun i : Fin n ↦ n - ε ≤ i.val) :=
        fun a _ b _ h ↦ Fin.ext h
      have himg :
          (Finset.univ.filter fun i : Fin n ↦ n - ε ≤ i.val).image f ⊆
            Finset.Ico (n - ε) n := by
        intro m hm
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
      calc
        (Finset.univ.filter fun i : Fin n ↦ n - ε ≤ i.val).card
            = ((Finset.univ.filter fun i : Fin n ↦ n - ε ≤ i.val).image f).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Ico (n - ε) n).card := Finset.card_le_card himg
        _ = n - (n - ε) := Nat.card_Ico (n - ε) n
        _ ≤ ε := by omega
    exact (Finset.card_le_card hsub).trans hcard_tail

/-- Sequentially query candidates in a list, stopping at the first response satisfying `accept`. -/
def searchList {n q : ℕ} {R : Type} (accept : R → Bool) :
    List (Fin n → Fin q) → OracleComp (constSpec n q R) (Option ((Fin n → Fin q) × R))
  | [] => pure none
  | y :: ys => do
      let r ← OracleComp.query (spec := constSpec n q R) y
      if accept r then pure (some (y, r)) else searchList accept ys

/-- `searchList accept candidates` makes at most `candidates.length` queries on every path. -/
theorem isQueryBounded_searchList {n q : ℕ} {R : Type} (accept : R → Bool)
    (candidates : List (Fin n → Fin q)) :
    OracleComp.IsQueryBounded (searchList accept candidates) candidates.length := by
  induction candidates with
  | nil =>
    exact OracleComp.IsCostBounded.pure none 0
  | cons y ys ih =>
    have hq := OracleComp.IsCostBounded.query (spec := constSpec n q R) (cost := fun _ ↦ 1) y
    have hcont : ∀ r : R, OracleComp.IsQueryBounded
        (if accept r then pure (some (y, r)) else searchList accept ys) ys.length := by
      intro r
      split_ifs
      · exact OracleComp.IsCostBounded.pure _ _
      · exact ih
    simpa [searchList, Nat.add_comm] using hq.bind hcont

/-- If some candidate in `candidates` is accepted by `oracle`, then `searchList` returns an
accepted `(y, oracle y)` pair from `candidates`. -/
theorem runOracle_searchList_of_exists {n q : ℕ} {R : Type} {accept : R → Bool}
    {oracle : (Fin n → Fin q) → R} {candidates : List (Fin n → Fin q)}
    (hex : ∃ y ∈ candidates, accept (oracle y) = true) :
    ∃ y r, runOracle oracle (searchList accept candidates) = some (y, r) ∧
      y ∈ candidates ∧ oracle y = r ∧ accept r = true := by
  induction candidates with
  | nil =>
    obtain ⟨_, hmem, _⟩ := hex
    cases hmem
  | cons y ys ih =>
    simp only [searchList, runOracle_bind, runOracle_query]
    by_cases hacc : accept (oracle y) = true
    · simp only [hacc, ↓reduceIte, runOracle_pure]
      exact ⟨y, oracle y, rfl, List.mem_cons_self, rfl, hacc⟩
    · have hfalse : accept (oracle y) = false := Bool.eq_false_iff.mpr hacc
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      have hex' : ∃ z ∈ ys, accept (oracle z) = true := by
        obtain ⟨z, hz, hza⟩ := hex
        rcases List.mem_cons.mp hz with rfl | hzys
        · exact absurd hza hacc
        · exact ⟨z, hzys, hza⟩
      obtain ⟨z, r, hres, hzmem, hor, hzr⟩ := ih hex'
      exact ⟨z, r, hres, List.mem_cons_of_mem y hzmem, hor, hzr⟩

end Papers.arxiv_2307_13717
