module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Lyu, "Improved Pseudorandom Generators
   for $\mathsf{AC}^0$ Circuits", arXiv:2301.10102, https://arxiv.org/abs/2301.10102. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10102.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Decision Trees, Term Normalization, and Partial Decision Trees

Formalizes term consistency and variable deduplication (`termConsistent`, `dedupTermVars`,
`normDNF`), literal/term killing under restrictions (`litKilled`, `termKilled`, `termFreeLits`,
`firstAliveTerm`), the canonical decision tree construction for DNFs (`dnfCDT`, Algorithm 1),
root-to-leaf path extraction (`dtLeaves`), decision-tree negation and false-path DNF conversion
(`dtNeg`, `dtFalsePaths`), variable projection (`dtProjectVars`), and `w`-partial depth-`t`
decision trees (`HasPartialDT`, Definition 1).
-/

public section

namespace Papers.arxiv_2301_10102

/-! ### Term Consistency, Variable Deduplication, and DNF Normalization -/

/-- A term `T` is consistent iff it has no pair of contradictory literals on the same variable. -/
@[expose] def termConsistent {n : ℕ} (T : Term n) : Bool :=
  T.all fun l₁ => T.all fun l₂ => !(l₁.1 == l₂.1) || (l₁.2 == l₂.2)

/-- Deduplicate repeated occurrences of a variable in a term, keeping the first occurrence. -/
@[expose] def dedupTermVars {n : ℕ} : Term n → Term n
  | [] => []
  | l :: ls => l :: (dedupTermVars ls).filter (fun l' => l'.1 != l.1)

/-- Canonical truth assignment satisfying a nodup term `T`: sets `l.1 ↦ l.2` for `l ∈ T`. -/
@[expose] def termSatAssign {n : ℕ} (T : Term n) : Assignment n :=
  fun i =>
    match T.find? (fun l => l.1 == i) with
    | some l => l.2
    | none => false

/-- Normalize a DNF by dropping inconsistent terms and deduplicating variables in each term. -/
@[expose] def normDNF {n : ℕ} (F : DNF n) : DNF n :=
  (F.filter termConsistent).map dedupTermVars

/-- Every literal in `dedupTermVars T` comes from `T`. -/
theorem mem_of_mem_dedupTermVars {n : ℕ} {T : Term n} {l : Literal n}
    (hl : l ∈ dedupTermVars T) : l ∈ T := by
  induction T with
  | nil => simp [dedupTermVars] at hl
  | cons a ls ih =>
    simp only [dedupTermVars, List.mem_cons] at hl ⊢
    rcases hl with rfl | hrest
    · exact Or.inl rfl
    · exact Or.inr (ih (List.mem_filter.mp hrest).1)

/-- `dedupTermVars T` has pairwise distinct variables. -/
theorem dedupTermVars_nodup {n : ℕ} (T : Term n) :
    ((dedupTermVars T).map litVar).Nodup := by
  induction T with
  | nil => simp [dedupTermVars]
  | cons l ls ih =>
    simp only [dedupTermVars, List.map_cons, List.nodup_cons]
    refine ⟨?_, ((List.filter_sublist).map litVar).nodup ih⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨l', hl', heq⟩
    have hne := (List.mem_filter.mp hl').2
    simp [heq] at hne

/-- `dedupTermVars` never increases term length. -/
theorem dedupTermVars_length_le {n : ℕ} (T : Term n) :
    (dedupTermVars T).length ≤ T.length := by
  induction T with
  | nil => exact le_rfl
  | cons l ls ih =>
    simp only [dedupTermVars, List.length_cons]
    exact Nat.succ_le_succ (le_trans (List.length_filter_le _ _) ih)

/-- If a variable `v` appears in `T`, then some literal on `v` appears in `dedupTermVars T`. -/
theorem exists_mem_dedupTermVars_of_mem {n : ℕ} {T : Term n} {l : Literal n} (hl : l ∈ T) :
    ∃ l' ∈ dedupTermVars T, l'.1 = l.1 := by
  induction T with
  | nil => cases hl
  | cons a ls ih =>
    simp only [List.mem_cons] at hl
    by_cases hvar : a.1 = l.1
    · exact ⟨a, List.mem_cons_self, hvar⟩
    · rcases hl with rfl | hls
      · exact absurd rfl hvar
      · obtain ⟨l', hl', hvar'⟩ := ih hls
        refine ⟨l', List.mem_cons_of_mem a (List.mem_filter.mpr ⟨hl', ?_⟩), hvar'⟩
        have hne : l'.1 ≠ a.1 := fun h => hvar (h.symm.trans hvar')
        simp [hne]

/-- For a consistent term `T`, `dedupTermVars T` is semantically equivalent to `T`. -/
theorem eval_dedupTermVars_of_consistent {n : ℕ} {T : Term n}
    (hcons : termConsistent T = true) (x : Assignment n) :
    Cslib.Logic.PL.Term.eval x (dedupTermVars T) = Cslib.Logic.PL.Term.eval x T := by
  apply Bool.eq_iff_iff.mpr
  rw [Cslib.Logic.PL.Term.eval_eq_true_iff, Cslib.Logic.PL.Term.eval_eq_true_iff]
  constructor
  · intro hall l hl
    obtain ⟨l', hl', hvar⟩ := exists_mem_dedupTermVars_of_mem hl
    have hl'T : l' ∈ T := mem_of_mem_dedupTermVars hl'
    have hpol : l'.2 = l.2 := by
      unfold termConsistent at hcons
      rw [List.all_eq_true] at hcons
      have h1 := List.all_eq_true.mp (hcons l' hl'T) l hl
      simp only [hvar, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h1
      exact h1
    rw [← hvar, ← hpol]
    exact hall l' hl'
  · intro hall l hl
    exact hall l (mem_of_mem_dedupTermVars hl)

/-- An inconsistent term evaluates to `false` on every assignment. -/
theorem eval_false_of_not_termConsistent {n : ℕ} {T : Term n}
    (hinc : termConsistent T = false) (x : Assignment n) :
    Cslib.Logic.PL.Term.eval x T = false := by
  rw [Bool.eq_false_iff]
  intro htrue
  have hall := (Cslib.Logic.PL.Term.eval_eq_true_iff x T).mp htrue
  have hcons : termConsistent T = true := by
    unfold termConsistent
    rw [List.all_eq_true]
    intro l₁ hl₁
    rw [List.all_eq_true]
    intro l₂ hl₂
    by_cases hvar : l₁.1 = l₂.1
    · have h1 := hall l₁ hl₁
      have h2 := hall l₂ hl₂
      rw [hvar] at h1
      simp [hvar, h1.symm.trans h2]
    · simp [hvar]
  rw [hcons] at hinc
  cases hinc

/-- On a nodup term `T`, `termSatAssign T` assigns `l.2` to `l.1` for every `l ∈ T`. -/
theorem termSatAssign_eq_of_nodup {n : ℕ} {T : Term n}
    (hnodup : (T.map litVar).Nodup) {l : Literal n} (hl : l ∈ T) :
    termSatAssign T l.1 = l.2 := by
  induction T with
  | nil => cases hl
  | cons a ls ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    unfold termSatAssign
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hl with rfl | hls
    · simp
    · have hne : a.1 ≠ l.1 := fun heq => hnodup.1 (List.mem_map.mpr ⟨l, hls, heq.symm⟩)
      have hbeq : (a.1 == l.1) = false := beq_false_of_ne hne
      simp only [hbeq]
      exact ih hnodup.2 hls

/-- `normDNF F` evaluates identically to `F`. -/
theorem eval_normDNF {n : ℕ} (F : DNF n) :
    (fun x => Cslib.Logic.PL.DNF.eval x (normDNF F)) = fun x => Cslib.Logic.PL.DNF.eval x F := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [Cslib.Logic.PL.DNF.eval_eq_true_iff, Cslib.Logic.PL.DNF.eval_eq_true_iff]
  unfold normDNF
  constructor
  · rintro ⟨T', hT', hev⟩
    rcases List.mem_map.mp hT' with ⟨T, hTf, rfl⟩
    rcases List.mem_filter.mp hTf with ⟨hTF, hcons⟩
    rw [eval_dedupTermVars_of_consistent hcons] at hev
    exact ⟨T, hTF, hev⟩
  · rintro ⟨T, hTF, hev⟩
    have hcons : termConsistent T = true := by
      cases hc : termConsistent T
      · rw [eval_false_of_not_termConsistent hc] at hev; cases hev
      · rfl
    refine ⟨dedupTermVars T, List.mem_map_of_mem (List.mem_filter.mpr ⟨hTF, hcons⟩), ?_⟩
    rwa [eval_dedupTermVars_of_consistent hcons]

/-- `normDNF` preserves width bounds. -/
theorem widthAtMost_normDNF {n k : ℕ} {F : DNF n} (hw : F.WidthAtMost k) :
    (normDNF F).WidthAtMost k := by
  intro T' hT'
  rcases List.mem_map.mp hT' with ⟨T, hTf, rfl⟩
  exact le_trans (dedupTermVars_length_le T) (hw T (List.mem_filter.mp hTf).1)

/-- Every term in `normDNF F` has pairwise distinct variables. -/
theorem nodup_of_mem_normDNF {n : ℕ} {F : DNF n} {T : Term n} (hT : T ∈ normDNF F) :
    (T.map litVar).Nodup := by
  rcases List.mem_map.mp hT with ⟨U, _, rfl⟩
  exact dedupTermVars_nodup U

/-- `normDNF` never increases leaf count. -/
theorem dnfLeafCount_normDNF_le {n : ℕ} (F : DNF n) :
    dnfLeafCount (normDNF F) ≤ dnfLeafCount F := by
  unfold normDNF
  rw [dnfLeafCount_eq_sum, dnfLeafCount_eq_sum]
  induction F with
  | nil => simp
  | cons T tl ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases hc : termConsistent T
    · simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [↓reduceIte, List.map_cons, List.sum_cons]
      exact Nat.add_le_add (dedupTermVars_length_le T) ih

/-- `normDNF` never increases term count. -/
theorem length_normDNF_le {n : ℕ} (F : DNF n) : (normDNF F).length ≤ F.length := by
  unfold normDNF
  rw [List.length_map]
  exact List.length_filter_le _ _

/-! ### Killing Literals/Terms, Free Literals, and Canonical Decision Tree (`dnfCDT`) -/

/-- Whether literal `l` is falsified by restriction `ρ`. -/
@[expose] def litKilled {n : ℕ} (ρ : Restriction n) (l : Literal n) : Bool :=
  match ρ l.1 with
  | none => false
  | some b => b != l.2

/-- Whether term `T` is falsified by restriction `ρ`. -/
@[expose] def termKilled {n : ℕ} (ρ : Restriction n) (T : Term n) : Bool :=
  T.any (litKilled ρ)

/-- Literals of `T` whose variables remain unassigned (`none`) under `ρ`. -/
@[expose] def termFreeLits {n : ℕ} (ρ : Restriction n) (T : Term n) : List (Literal n) :=
  T.filter fun l => decide (ρ l.1 = none)

/-- Index of the first term in `G` not killed by `ρ`. -/
@[expose] def firstAliveTerm {n : ℕ} (G : DNF n) (ρ : Restriction n) : Option (Fin G.length) :=
  (List.finRange G.length).find? fun j => !(termKilled ρ (G.get j))

/-- Apply a list of bit values `bs` to the variables of literals `L`, extending `ρ`. -/
@[expose] def applyLitBits {n : ℕ} :
    List (Literal n) → List Bool → Restriction n → Restriction n
  | l :: ls, b :: bs, ρ => applyLitBits ls bs (Function.update ρ l.1 (some b))
  | _, _, ρ => ρ

/-- Whether all bits in `bs` match the polarities of the corresponding literals in `L`. -/
@[expose] def evalAllLitMatch {n : ℕ} : List (Literal n) → List Bool → Bool
  | l :: ls, b :: bs => (b == l.2) && evalAllLitMatch ls bs
  | _, _ => true

/-- `termKilled` is monotone under restriction extension. -/
theorem termKilled_mono {n : ℕ} {ρ σ : Restriction n} {T : Term n}
    (hext : RestrExtends ρ σ) (hk : termKilled ρ T = true) :
    termKilled σ T = true := by
  unfold termKilled at hk ⊢
  rw [List.any_eq_true] at hk ⊢
  rcases hk with ⟨l, hlT, hlk⟩
  refine ⟨l, hlT, ?_⟩
  unfold litKilled at hlk ⊢
  cases hρ : ρ l.1 with
  | none => rw [hρ] at hlk; cases hlk
  | some b =>
    rw [hρ] at hlk
    rw [hext l.1 b hρ]
    exact hlk

/-- Characterization of `firstAliveTerm G ρ = some j`. -/
theorem firstAliveTerm_some_iff {n : ℕ} (G : DNF n) (ρ : Restriction n) (j : Fin G.length) :
    firstAliveTerm G ρ = some j ↔
      termKilled ρ (G.get j) = false ∧
        ∀ j' : Fin G.length, j' < j → termKilled ρ (G.get j') = true := by
  unfold firstAliveTerm
  rw [List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨hnk, xs, ys, hsplit, hbefore⟩
    refine ⟨by simpa using hnk, fun j' hj' => ?_⟩
    have hj'_mem : j' ∈ List.finRange G.length := List.mem_finRange j'
    rw [hsplit, List.mem_append, List.mem_cons] at hj'_mem
    rcases hj'_mem with hxs | rfl | hys
    · have hf := hbefore j' hxs
      simpa using hf
    · exact absurd hj' (lt_irrefl _)
    · exfalso
      have hsorted : (List.finRange G.length).Pairwise (· < ·) := by
        simp [List.finRange]
      rw [hsplit, List.pairwise_append] at hsorted
      have hgt := (List.pairwise_cons.mp hsorted.2.1).1 j' hys
      omega
  · rintro ⟨hnk, hlt⟩
    have hj_mem : j ∈ List.finRange G.length := List.mem_finRange j
    rcases List.append_of_mem hj_mem with ⟨xs, ys, hsplit⟩
    refine ⟨by simpa using hnk, xs, ys, hsplit, fun j' hj' => ?_⟩
    have hsorted : (List.finRange G.length).Pairwise (· < ·) := by
      simp [List.finRange]
    rw [hsplit, List.pairwise_append] at hsorted
    have hlt' : j' < j := hsorted.2.2 j' hj' j List.mem_cons_self
    simpa using hlt j' hlt'

/-- Characterization of `firstAliveTerm G ρ = none`. -/
theorem firstAliveTerm_none_iff {n : ℕ} (G : DNF n) (ρ : Restriction n) :
    firstAliveTerm G ρ = none ↔ ∀ j : Fin G.length, termKilled ρ (G.get j) = true := by
  unfold firstAliveTerm
  rw [List.find?_eq_none]
  have hb : ∀ b : Bool, (¬b = false) ↔ b = true := by decide
  simp only [List.mem_finRange, true_implies, Bool.not_eq_true', hb]

/-- Equation lemma for `applyLitBits` on cons lists. -/
theorem applyLitBits_cons_cons {n : ℕ} (l : Literal n) (ls : List (Literal n))
    (b : Bool) (bs : List Bool) (ρ : Restriction n) :
    applyLitBits (l :: ls) (b :: bs) ρ =
      applyLitBits ls bs (Function.update ρ l.1 (some b)) := rfl

/-- Equation lemma for `evalAllLitMatch` on cons lists. -/
theorem evalAllLitMatch_cons_cons {n : ℕ} (l : Literal n) (ls : List (Literal n))
    (b : Bool) (bs : List Bool) :
    evalAllLitMatch (l :: ls) (b :: bs) = ((b == l.2) && evalAllLitMatch ls bs) := rfl

/-- `applyLitBits` leaves a variable `v` free iff `v` was free in `ρ` and not in `L.map litVar`. -/
theorem applyLitBits_free_iff {n : ℕ} (L : List (Literal n)) (bs : List Bool)
    (ρ : Restriction n) (v : Fin n) (hlen : bs.length = L.length) :
    applyLitBits L bs ρ v = none ↔ ρ v = none ∧ v ∉ L.map litVar := by
  induction L generalizing bs ρ with
  | nil => simp [applyLitBits]
  | cons l ls ih =>
    cases bs with
    | nil => simp at hlen
    | cons b rest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [applyLitBits_cons_cons, ih rest _ hlen, List.map_cons, List.mem_cons, not_or]
      by_cases hvl : v = l.1
      · subst hvl; simp
      · simp [hvl]

/-- `applyLitBits` commutes with `compRestr` when `bs.length = L.length`. -/
theorem compRestr_applyLitBits_eq {n : ℕ} (ρ : Restriction n) :
    ∀ (L : List (Literal n)) (bs : List Bool) (α : Restriction n),
      compRestr ρ (applyLitBits L bs α) =
        applyLitBits (L.filter fun l => decide (ρ l.1 = none))
          ((L.zip bs).filterMap fun p => if ρ p.1.1 = none then some p.2 else none)
          (compRestr ρ α) := by
  intro L
  induction L with
  | nil => intro bs α; simp [applyLitBits]
  | cons l ls ih =>
    intro bs α
    cases bs with
    | nil =>
      simp only [applyLitBits, List.zip_nil_right, List.filterMap_nil]
      cases hL : (l :: ls).filter (fun l => decide (ρ l.1 = none)) <;> rfl
    | cons b rest =>
      rw [applyLitBits_cons_cons, ih rest (Function.update α l.1 (some b))]
      have hcomp_upd : compRestr ρ (Function.update α l.1 (some b)) =
          if ρ l.1 = none then Function.update (compRestr ρ α) l.1 (some b)
          else compRestr ρ α := by
        funext i
        by_cases hρl : ρ l.1 = none
        · simp only [hρl, ↓reduceIte]
          by_cases hil : i = l.1
          · subst hil; simp [hρl]
          · simp [compRestr_eval, Function.update_of_ne hil]
        · simp only [hρl, ↓reduceIte]
          by_cases hil : i = l.1
          · subst hil
            cases hval : ρ l.1 with
            | none => exact absurd hval hρl
            | some c => simp [hval]
          · simp [compRestr_eval, Function.update_of_ne hil]
      rw [hcomp_upd, List.filter_cons, List.zip_cons_cons, List.filterMap_cons]
      by_cases hρl : ρ l.1 = none
      · simp [hρl, applyLitBits_cons_cons]
      · simp [hρl]

/-- Query all literals in a block `L`, outputting `leaf true` if every literal matches and
continuing with `cont ρ'` otherwise. -/
@[expose] def queryLitBlock {n : ℕ} :
    List (Literal n) → (Restriction n → DecisionTree n) → Bool → Restriction n → DecisionTree n
  | [], cont, allMatch, ρ => if allMatch then .leaf true else cont ρ
  | l :: ls, cont, allMatch, ρ =>
    .node l.1
      (queryLitBlock ls cont (allMatch && (false == l.2)) (Function.update ρ l.1 (some false)))
      (queryLitBlock ls cont (allMatch && (true == l.2)) (Function.update ρ l.1 (some true)))

/-- Canonical decision tree for a DNF `G` under restriction `ρ` with recursion fuel `fuel`
(Algorithm 1 of Lyu §5). -/
@[expose] def dnfCDT {n : ℕ} : ℕ → DNF n → Restriction n → DecisionTree n
  | 0, G, ρ => .leaf (firstAliveTerm G ρ).isSome
  | fuel + 1, G, ρ =>
    match firstAliveTerm G ρ with
    | none => .leaf false
    | some j =>
      let L := termFreeLits ρ (G.get j)
      if L.isEmpty then .leaf true
      else queryLitBlock L (dnfCDT fuel G) true ρ

/-- Base equation for `dnfCDT 0`: depth is `0`. -/
theorem dnfCDT_zero_depth {n : ℕ} (G : DNF n) (ρ : Restriction n) :
    (dnfCDT 0 G ρ).depth = 0 := rfl

/-- Recursive equation for `dnfCDT (fuel + 1)`. -/
theorem dnfCDT_succ {n : ℕ} (fuel : ℕ) (G : DNF n) (ρ : Restriction n) :
    dnfCDT (fuel + 1) G ρ =
      match firstAliveTerm G ρ with
      | none => .leaf false
      | some j =>
        let L := termFreeLits ρ (G.get j)
        if L.isEmpty then .leaf true
        else queryLitBlock L (dnfCDT fuel G) true ρ := rfl

/-- If `queryLitBlock L cont allMatch ρ` has depth `≥ d` with `L.length < d`, then there is a
branch `bs` of length `L.length` making `allMatch && evalAllLitMatch L bs = false` whose
continuation has depth `≥ d - L.length`. -/
theorem queryLitBlock_depth_gt_exists {n : ℕ} :
    ∀ (L : List (Literal n)) (cont : Restriction n → DecisionTree n)
      (allMatch : Bool) (ρ : Restriction n) (d : ℕ),
      L.length < d →
      d ≤ (queryLitBlock L cont allMatch ρ).depth →
      ∃ bs : List Bool, bs.length = L.length ∧
        (allMatch && evalAllLitMatch L bs) = false ∧
        d - L.length ≤ (cont (applyLitBits L bs ρ)).depth := by
  intro L
  induction L with
  | nil =>
    intro cont allMatch ρ d hlt hdepth
    simp only [queryLitBlock] at hdepth
    cases allMatch
    · simp only [Bool.false_eq_true, ↓reduceIte] at hdepth
      exact ⟨[], rfl, rfl, by simpa [applyLitBits] using hdepth⟩
    · simp only [↓reduceIte, Cslib.DecisionTree.depth_leaf] at hdepth
      simp only [List.length_nil] at hlt
      omega
  | cons l ls ih =>
    intro cont allMatch ρ d hlt hdepth
    simp only [queryLitBlock, Cslib.DecisionTree.depth_node] at hdepth
    simp only [List.length_cons] at hlt ⊢
    have hcases : d - 1 ≤ (queryLitBlock ls cont (allMatch && (false == l.2))
        (Function.update ρ l.1 (some false))).depth ∨
      d - 1 ≤ (queryLitBlock ls cont (allMatch && (true == l.2))
        (Function.update ρ l.1 (some true))).depth := by omega
    rcases hcases with hlo | hhi
    · obtain ⟨bs, hlen, hmatch, hd⟩ := ih cont (allMatch && (false == l.2))
        (Function.update ρ l.1 (some false)) (d - 1) (by omega) hlo
      refine ⟨false :: bs, by simp [hlen], ?_, ?_⟩
      · rw [evalAllLitMatch_cons_cons, ← Bool.and_assoc]; exact hmatch
      · have hsub : d - (ls.length + 1) = d - 1 - ls.length := by omega
        rw [hsub, applyLitBits_cons_cons]; exact hd
    · obtain ⟨bs, hlen, hmatch, hd⟩ := ih cont (allMatch && (true == l.2))
        (Function.update ρ l.1 (some true)) (d - 1) (by omega) hhi
      refine ⟨true :: bs, by simp [hlen], ?_, ?_⟩
      · rw [evalAllLitMatch_cons_cons, ← Bool.and_assoc]; exact hmatch
      · have hsub : d - (ls.length + 1) = d - 1 - ls.length := by omega
        rw [hsub, applyLitBits_cons_cons]; exact hd

/-- Evaluation of `queryLitBlock` on an assignment `x`. -/
theorem queryLitBlock_eval {n : ℕ} :
    ∀ (L : List (Literal n)) (cont : Restriction n → DecisionTree n)
      (allMatch : Bool) (ρ : Restriction n) (x : Assignment n),
      (queryLitBlock L cont allMatch ρ).eval x =
        if allMatch && Cslib.Logic.PL.Term.eval x L then true
        else (cont (applyLitBits L (L.map fun l => x l.1) ρ)).eval x := by
  intro L
  induction L with
  | nil =>
    intro cont allMatch ρ x
    cases allMatch <;> simp [queryLitBlock, Cslib.Logic.PL.Term.eval_nil, applyLitBits]
  | cons l ls ih =>
    intro cont allMatch ρ x
    simp only [queryLitBlock, Cslib.DecisionTree.eval_node, Cslib.Logic.PL.Term.eval_cons,
      Cslib.Logic.PL.Literal.eval, List.map_cons, applyLitBits_cons_cons]
    cases hx : x l.1
    · simp only [Bool.cond_false, ih, Bool.and_assoc]
    · simp only [Bool.cond_true, ih, Bool.and_assoc]

/-- `applyLitBits L (L.map (fun l => x l.1)) ρ` agrees with `ρ.fill x` when `L` is free in `ρ`. -/
theorem fill_applyLitBits_of_eval {n : ℕ} :
    ∀ (L : List (Literal n)) (ρ : Restriction n) (x : Assignment n),
      (∀ l ∈ L, ρ l.1 = none) →
      (applyLitBits L (L.map fun l => x l.1) ρ).fill x = ρ.fill x := by
  intro L ρ x hfree
  have hgen : ∀ (M : List (Literal n)) (σ : Restriction n),
      (∀ m ∈ M, σ m.1 = none ∨ σ m.1 = some (x m.1)) →
      (applyLitBits M (M.map fun m => x m.1) σ).fill x = σ.fill x := by
    intro M
    induction M with
    | nil => intro σ _; rfl
    | cons m ms ihm =>
      intro σ hm
      simp only [List.map_cons, applyLitBits_cons_cons]
      have hstep :
          Cslib.BitString.PartialAssignment.fill (Function.update σ m.1 (some (x m.1))) x =
            σ.fill x := by
        funext i
        by_cases hi : i = m.1
        · subst hi
          rw [Cslib.BitString.PartialAssignment.fill_of_eq_some (Function.update_self _ _ _)]
          rcases hm m List.mem_cons_self with h0 | h1
          · rw [Cslib.BitString.PartialAssignment.fill_of_eq_none h0]
          · rw [Cslib.BitString.PartialAssignment.fill_of_eq_some h1]
        · simp only [Cslib.BitString.PartialAssignment.fill, Function.update_of_ne hi]
      rw [ihm, hstep]
      intro u hu
      by_cases hu' : u.1 = m.1
      · right; rw [hu', Function.update_self]
      · rw [Function.update_of_ne hu']
        exact hm u (List.mem_cons_of_mem m hu)
  exact hgen L ρ (fun l hl => Or.inl (hfree l hl))

/-- An unkilled term `T` evaluates to `true` on `ρ.fill x` iff its free literals hold on `x`. -/
theorem eval_term_fill_of_not_killed {n : ℕ} {ρ : Restriction n} {T : Term n}
    (hnk : termKilled ρ T = false) (x : Assignment n) :
    Cslib.Logic.PL.Term.eval (ρ.fill x) T = Cslib.Logic.PL.Term.eval x (termFreeLits ρ T) := by
  apply Bool.eq_iff_iff.mpr
  rw [Cslib.Logic.PL.Term.eval_eq_true_iff, Cslib.Logic.PL.Term.eval_eq_true_iff]
  constructor
  · intro h l hl
    rcases List.mem_filter.mp hl with ⟨hlT, hnone⟩
    have hρ : ρ l.1 = none := of_decide_eq_true hnone
    have hv := h l hlT
    rwa [Cslib.BitString.PartialAssignment.fill_of_eq_none hρ] at hv
  · intro h l hlT
    cases hρ : ρ l.1 with
    | none =>
      rw [Cslib.BitString.PartialAssignment.fill_of_eq_none hρ]
      exact h l (List.mem_filter.mpr ⟨hlT, decide_eq_true hρ⟩)
    | some b =>
      rw [Cslib.BitString.PartialAssignment.fill_of_eq_some hρ]
      have hnlk : litKilled ρ l = false := by
        unfold termKilled at hnk
        cases hk : litKilled ρ l
        · rfl
        · rw [List.any_eq_true.mpr ⟨l, hlT, hk⟩] at hnk; cases hnk
      unfold litKilled at hnlk
      rw [hρ] at hnlk
      cases b <;> cases h2 : l.2 <;> simp_all

/-- A killed term evaluates to `false` on `ρ.fill x`. -/
theorem eval_term_fill_of_killed {n : ℕ} {ρ : Restriction n} {T : Term n}
    (hk : termKilled ρ T = true) (x : Assignment n) :
    Cslib.Logic.PL.Term.eval (ρ.fill x) T = false := by
  rcases List.any_eq_true.mp hk with ⟨l, hlT, hlk⟩
  rw [Bool.eq_false_iff]
  intro htrue
  have hv := (Cslib.Logic.PL.Term.eval_eq_true_iff (ρ.fill x) T).mp htrue l hlT
  unfold litKilled at hlk
  cases hρ : ρ l.1 with
  | none => rw [hρ] at hlk; cases hlk
  | some b =>
    rw [hρ] at hlk
    rw [Cslib.BitString.PartialAssignment.fill_of_eq_some hρ] at hv
    cases b <;> cases h2 : l.2 <;> simp [h2] at hlk hv

/-- Correctness of `dnfCDT`: when `ρ.free.card ≤ fuel`, `dnfCDT fuel G ρ` computes
`restrictFunc (fun x => DNF.eval x G) ρ`. -/
theorem dnfCDT_eval_eq {n : ℕ} {G : DNF n} :
    ∀ (fuel : ℕ) (ρ : Restriction n),
      ρ.free.card ≤ fuel →
      (dnfCDT fuel G ρ).eval = restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x G) ρ := by
  intro fuel
  induction fuel with
  | zero =>
    intro ρ hcard
    have hfree_empty : ρ.free = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    funext x
    simp only [dnfCDT, Cslib.DecisionTree.eval_leaf, restrictFunc_eval]
    cases hfa : firstAliveTerm G ρ with
    | none =>
      simp only [Option.isSome_none]
      symm
      rw [Bool.eq_false_iff]
      intro htrue
      rcases (Cslib.Logic.PL.DNF.eval_eq_true_iff (ρ.fill x) G).mp htrue with ⟨T, hTG, hTev⟩
      rcases List.mem_iff_get.mp hTG with ⟨j, rfl⟩
      have hk := (firstAliveTerm_none_iff G ρ).mp hfa j
      rw [eval_term_fill_of_killed hk x] at hTev
      cases hTev
    | some j =>
      simp only [Option.isSome_some]
      symm
      rw [Cslib.Logic.PL.DNF.eval_eq_true_iff]
      refine ⟨G.get j, List.get_mem G j, ?_⟩
      have hnk := ((firstAliveTerm_some_iff G ρ j).mp hfa).1
      rw [eval_term_fill_of_not_killed hnk x, Cslib.Logic.PL.Term.eval_eq_true_iff]
      intro l hl
      have hnone : ρ l.1 = none := of_decide_eq_true (List.mem_filter.mp hl).2
      have hm : l.1 ∈ ρ.free := Cslib.BitString.PartialAssignment.mem_free.mpr hnone
      rw [hfree_empty] at hm
      exact False.elim (Finset.notMem_empty l.1 hm)
  | succ fuel ih =>
    intro ρ hcard
    funext x
    rw [dnfCDT_succ]
    cases hfa : firstAliveTerm G ρ with
    | none =>
      simp only [Cslib.DecisionTree.eval_leaf, restrictFunc_eval]
      symm
      rw [Bool.eq_false_iff]
      intro htrue
      rcases (Cslib.Logic.PL.DNF.eval_eq_true_iff (ρ.fill x) G).mp htrue with ⟨T, hTG, hTev⟩
      rcases List.mem_iff_get.mp hTG with ⟨j, rfl⟩
      have hk := (firstAliveTerm_none_iff G ρ).mp hfa j
      rw [eval_term_fill_of_killed hk x] at hTev
      cases hTev
    | some j =>
      have hnk := ((firstAliveTerm_some_iff G ρ j).mp hfa).1
      dsimp only
      set L := termFreeLits ρ (G.get j) with hL_def
      cases hemp : L.isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte, queryLitBlock_eval, Bool.true_and,
          restrictFunc_eval]
        cases hL : Cslib.Logic.PL.Term.eval x L
        · simp only [Bool.false_eq_true, ↓reduceIte]
          set ρ' := applyLitBits L (L.map fun l => x l.1) ρ
          have hfree_L : ∀ l ∈ L, ρ l.1 = none := fun l hl =>
            of_decide_eq_true (List.mem_filter.mp hl).2
          have hsub : ρ'.free ⊂ ρ.free := by
            rw [Finset.ssubset_iff_subset_ne]
            have hss : ρ'.free ⊆ ρ.free := fun v hv => by
              rw [Cslib.BitString.PartialAssignment.mem_free] at hv ⊢
              exact ((applyLitBits_free_iff L _ ρ v (List.length_map _)).mp hv).1
            refine ⟨hss, fun heq => ?_⟩
            cases hLcons : L with
            | nil => simp [hLcons] at hemp
            | cons l ls =>
              have hl_mem : l.1 ∈ ρ.free :=
                Cslib.BitString.PartialAssignment.mem_free.mpr
                  (hfree_L l (hLcons ▸ List.mem_cons_self))
              rw [← heq, Cslib.BitString.PartialAssignment.mem_free] at hl_mem
              have hnot := ((applyLitBits_free_iff L _ ρ l.1 (List.length_map _)).mp hl_mem).2
              exact hnot (hLcons ▸ List.mem_cons_self)
          have hcard' : ρ'.free.card ≤ fuel := by
            have hlt := Finset.card_lt_card hsub
            omega
          have hih := congrFun (ih ρ' hcard') x
          rw [hih, restrictFunc_eval, fill_applyLitBits_of_eval L ρ x hfree_L]
        · simp only [↓reduceIte]
          symm
          rw [Cslib.Logic.PL.DNF.eval_eq_true_iff]
          refine ⟨G.get j, List.get_mem G j, ?_⟩
          rw [eval_term_fill_of_not_killed hnk x, ← hL_def]
          exact hL
      · simp only [↓reduceIte, Cslib.DecisionTree.eval_leaf, restrictFunc_eval]
        symm
        rw [Cslib.Logic.PL.DNF.eval_eq_true_iff]
        refine ⟨G.get j, List.get_mem G j, ?_⟩
        rw [eval_term_fill_of_not_killed hnk x, ← hL_def]
        have hLnil : L = [] := List.isEmpty_iff.mp hemp
        rw [hLnil]; rfl

/-! ### Ceiling Division, Root-to-Leaf Extraction, Tree Negation, and `HasPartialDT` -/

/-- Ceiling division `⌈t / w⌉ = (t + w - 1) / w` for positive integers. -/
@[expose] def ceilDiv (t w : ℕ) : ℕ :=
  (t + w - 1) / w

/-- `ceilDiv t w ≤ t` for positive `t, w`. -/
theorem ceilDiv_le_self {t w : ℕ} (ht1 : 1 ≤ t) (hw1 : 1 ≤ w) :
    ceilDiv t w ≤ t := by
  unfold ceilDiv
  rw [Nat.div_le_iff_le_mul_add_pred hw1]
  have hmul : t ≤ w * t := Nat.le_mul_of_pos_left t hw1
  omega

/-- If `r * w < t`, then `r + 1 ≤ ceilDiv t w`. -/
theorem le_ceilDiv_of_mul_lt {r t w : ℕ} (hw1 : 1 ≤ w) (hlt : r * w < t) :
    r + 1 ≤ ceilDiv t w := by
  unfold ceilDiv
  rw [Nat.le_div_iff_mul_le hw1, Nat.add_one_mul]
  omega

/-- Root-to-leaf path restrictions and path-literal conjunctions `(α, pathLits)` of `T`,
pruning redundant re-queries along any path. -/
@[expose] def dtLeavesAux {n : ℕ} :
    DecisionTree n → Restriction n → List (Literal n) →
      List (Restriction n × List (Literal n))
  | .leaf _, α, pathLits => [(α, pathLits)]
  | .node v lo hi, α, pathLits =>
    match α v with
    | some false => dtLeavesAux lo α pathLits
    | some true => dtLeavesAux hi α pathLits
    | none =>
      dtLeavesAux lo (Function.update α v (some false)) ((v, false) :: pathLits) ++
        dtLeavesAux hi (Function.update α v (some true)) ((v, true) :: pathLits)

/-- List of all root-to-leaf `(restriction, pathLiterals)` pairs of `T : DecisionTree n`. -/
@[expose] def dtLeaves {n : ℕ} (T : DecisionTree n) :
    List (Restriction n × List (Literal n)) :=
  dtLeavesAux T (fun _ => none) []

/-- Length and path-length bounds for `dtLeavesAux`. -/
theorem dtLeavesAux_length_le {n : ℕ} :
    ∀ (T : DecisionTree n) (α : Restriction n) (pathLits : List (Literal n)),
      (dtLeavesAux T α pathLits).length ≤ 2 ^ T.depth ∧
      ∀ leaf ∈ dtLeavesAux T α pathLits, leaf.2.length ≤ pathLits.length + T.depth := by
  intro T
  induction T with
  | leaf _ =>
    intro α pathLits
    simp [dtLeavesAux, Cslib.DecisionTree.depth_leaf]
  | node v lo hi ihlo ihhi =>
    intro α pathLits
    simp only [dtLeavesAux, Cslib.DecisionTree.depth_node]
    have hpow_lo : 2 ^ lo.depth ≤ 2 ^ max lo.depth hi.depth :=
      Nat.pow_le_pow_right (by decide) (le_max_left _ _)
    have hpow_hi : 2 ^ hi.depth ≤ 2 ^ max lo.depth hi.depth :=
      Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    have hpow_succ : 2 ^ (max lo.depth hi.depth + 1) =
        2 ^ max lo.depth hi.depth + 2 ^ max lo.depth hi.depth := by
      rw [pow_succ]; ring
    cases hαv : α v with
    | some b =>
      cases b
      · dsimp only
        obtain ⟨h1, h2⟩ := ihlo α pathLits
        exact ⟨by omega, fun lf hlf => by have := h2 lf hlf; omega⟩
      · dsimp only
        obtain ⟨h1, h2⟩ := ihhi α pathLits
        exact ⟨by omega, fun lf hlf => by have := h2 lf hlf; omega⟩
    | none =>
      dsimp only
      obtain ⟨h1_lo, h2_lo⟩ := ihlo (Function.update α v (some false)) ((v, false) :: pathLits)
      obtain ⟨h1_hi, h2_hi⟩ := ihhi (Function.update α v (some true)) ((v, true) :: pathLits)
      rw [List.length_append]
      refine ⟨by omega, fun lf hlf => ?_⟩
      rcases List.mem_append.mp hlf with hm_lo | hm_hi
      · have h := h2_lo lf hm_lo
        simp only [List.length_cons] at h
        omega
      · have h := h2_hi lf hm_hi
        simp only [List.length_cons] at h
        omega

/-- `dtLeaves T` has at most `2 ^ T.depth` leaves, each with path length `≤ T.depth`. -/
theorem dtLeaves_length_and_depth {n : ℕ} (T : DecisionTree n) :
    (dtLeaves T).length ≤ 2 ^ T.depth ∧
      ∀ leaf ∈ dtLeaves T, leaf.2.length ≤ T.depth := by
  obtain ⟨h1, h2⟩ := dtLeavesAux_length_le T (fun _ => none) []
  exact ⟨h1, fun lf hlf => by simpa using h2 lf hlf⟩

/-- Exact partition of `{0, 1}` indicator expectations over `dtLeaves T`. -/
theorem dtLeaves_partition_eval {n : ℕ} (T : DecisionTree n) (g : BoolFunc n) (x : Assignment n) :
    (if g x then (1 : ℝ) else 0) =
      ((dtLeaves T).map fun leaf =>
        if restrictFunc g leaf.1 x && Cslib.Logic.PL.Term.eval x leaf.2 then (1 : ℝ)
        else 0).sum := by
  unfold dtLeaves
  suffices ∀ (S : DecisionTree n) (α : Restriction n) (pathLits : List (Literal n)),
      (Cslib.Logic.PL.Term.eval x pathLits = true → ∀ i b, α i = some b → x i = b) →
      ((dtLeavesAux S α pathLits).map fun leaf =>
        if restrictFunc g leaf.1 x && Cslib.Logic.PL.Term.eval x leaf.2 then (1 : ℝ) else 0).sum =
      if Cslib.Logic.PL.Term.eval x pathLits then (if g x then 1 else 0) else 0 by
    have h0 := this T (fun _ => none) [] (fun _ _ _ h => by cases h)
    have htrue : Cslib.Logic.PL.Term.eval x ([] : List (Literal n)) = true := rfl
    simp only [htrue, ↓reduceIte] at h0
    exact h0.symm
  intro S
  induction S with
  | leaf _ =>
    intro α pathLits hinv
    simp only [dtLeavesAux, List.map_singleton, List.sum_singleton]
    cases hte : Cslib.Logic.PL.Term.eval x pathLits
    · simp
    · simp only [Bool.and_true, ↓reduceIte]
      have hgx : restrictFunc g α x = g x := by
        rw [restrictFunc_eval]
        congr 1
        funext i
        cases hαi : α i with
        | none => exact Cslib.BitString.PartialAssignment.fill_of_eq_none hαi x
        | some b =>
          rw [Cslib.BitString.PartialAssignment.fill_of_eq_some hαi x]
          exact (hinv hte i b hαi).symm
      rw [hgx]
  | node v lo hi ihlo ihhi =>
    intro α pathLits hinv
    dsimp only [dtLeavesAux]
    cases hαv : α v with
    | some b =>
      cases b
      · exact ihlo α pathLits hinv
      · exact ihhi α pathLits hinv
    | none =>
      dsimp only
      rw [List.map_append, List.sum_append]
      have hinv_f : Cslib.Logic.PL.Term.eval x ((v, false) :: pathLits) = true →
          ∀ i b, Function.update α v (some false) i = some b → x i = b := by
        intro hte i b hi
        simp only [Cslib.Logic.PL.Term.eval_cons, Bool.and_eq_true,
          Cslib.Logic.PL.Literal.eval_mk] at hte
        by_cases hiv : i = v
        · subst hiv
          simp only [Function.update_self, Option.some.injEq] at hi
          subst hi
          cases hxv : x i <;> simp_all
        · exact hinv hte.2 i b (by simpa [Function.update_of_ne hiv] using hi)
      have hinv_t : Cslib.Logic.PL.Term.eval x ((v, true) :: pathLits) = true →
          ∀ i b, Function.update α v (some true) i = some b → x i = b := by
        intro hte i b hi
        simp only [Cslib.Logic.PL.Term.eval_cons, Bool.and_eq_true,
          Cslib.Logic.PL.Literal.eval_mk] at hte
        by_cases hiv : i = v
        · subst hiv
          simp only [Function.update_self, Option.some.injEq] at hi
          subst hi
          cases hxv : x i <;> simp_all
        · exact hinv hte.2 i b (by simpa [Function.update_of_ne hiv] using hi)
      rw [ihlo _ _ hinv_f, ihhi _ _ hinv_t]
      clear ihlo ihhi hinv hinv_f hinv_t
      rw [Cslib.Logic.PL.Term.eval_cons, Cslib.Logic.PL.Term.eval_cons]
      rcases Bool.eq_false_or_eq_true (Cslib.Logic.PL.Term.eval x pathLits) with hall | hall <;>
        rcases Bool.eq_false_or_eq_true (x v) with hxv | hxv <;>
        simp [Cslib.Logic.PL.Literal.eval_mk, hall, hxv]

/-- Negate all leaf outputs of a decision tree, reusing `Cslib.DecisionTree.map`. -/
@[expose] def dtNeg {n : ℕ} (T : DecisionTree n) : DecisionTree n :=
  T.map (!·)

/-- Evaluation of `dtNeg T`. -/
theorem eval_dtNeg {n : ℕ} (T : DecisionTree n) (x : Assignment n) :
    (dtNeg T).eval x = !(T.eval x) :=
  Cslib.DecisionTree.eval_map (!·) T x

/-- Depth of `dtNeg T` equals `T.depth`. -/
theorem depth_dtNeg {n : ℕ} (T : DecisionTree n) : (dtNeg T).depth = T.depth :=
  Cslib.DecisionTree.depth_map (!·) T

/-- DNF listing all root-to-`false`-leaf paths of a decision tree `T` (so it computes `!T.eval`). -/
@[expose] def dtFalsePaths {n : ℕ} : DecisionTree n → DNF n
  | .leaf true => []
  | .leaf false => [[]]
  | .node v lo hi =>
    (dtFalsePaths lo).map ((v, false) :: ·) ++ (dtFalsePaths hi).map ((v, true) :: ·)

/-- `dtFalsePaths T` computes `!T.eval`. -/
theorem eval_dtFalsePaths {n : ℕ} (T : DecisionTree n) (x : Assignment n) :
    Cslib.Logic.PL.DNF.eval x (dtFalsePaths T) = !(T.eval x) := by
  induction T with
  | leaf b => cases b <;> rfl
  | node v lo hi ihlo ihhi =>
    simp only [dtFalsePaths, Cslib.Logic.PL.DNF.eval_append, Cslib.DecisionTree.eval_node]
    have hmap : ∀ (b : Bool) (D : DNF n),
        Cslib.Logic.PL.DNF.eval x (D.map ((v, b) :: ·)) =
          ((x v == b) && Cslib.Logic.PL.DNF.eval x D) := by
      intro b D
      induction D with
      | nil => simp [Cslib.Logic.PL.DNF.eval_nil]
      | cons t tl ih =>
        simp only [List.map_cons, Cslib.Logic.PL.DNF.eval_cons, Cslib.Logic.PL.Term.eval_cons,
          Cslib.Logic.PL.Literal.eval_mk, ih]
        cases x v == b <;> simp
    rw [hmap false, hmap true, ihlo, ihhi]
    cases x v <;> simp

/-- Width of `dtFalsePaths T` is at most `T.depth`. -/
theorem widthAtMost_dtFalsePaths {n : ℕ} (T : DecisionTree n) :
    (dtFalsePaths T).WidthAtMost T.depth := by
  induction T with
  | leaf b =>
    cases b
    · intro t ht
      simp only [dtFalsePaths, List.mem_singleton] at ht
      subst ht
      exact le_rfl
    · intro t ht
      simp only [dtFalsePaths, List.not_mem_nil] at ht
  | node v lo hi ihlo ihhi =>
    intro t ht
    simp only [dtFalsePaths, List.mem_append, List.mem_map] at ht
    simp only [Cslib.DecisionTree.depth_node]
    rcases ht with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · have := ihlo u hu; simp; omega
    · have := ihhi u hu; simp; omega

/-- Length of `dtFalsePaths T` is at most `2 ^ T.depth`. -/
theorem dtFalsePaths_length_le {n : ℕ} (T : DecisionTree n) :
    (dtFalsePaths T).length ≤ 2 ^ T.depth := by
  induction T with
  | leaf b => cases b <;> simp [dtFalsePaths, Cslib.DecisionTree.depth_leaf]
  | node v lo hi ihlo ihhi =>
    simp only [dtFalsePaths, List.length_append, List.length_map, Cslib.DecisionTree.depth_node]
    have hlo : 2 ^ lo.depth ≤ 2 ^ max lo.depth hi.depth :=
      Nat.pow_le_pow_right (by decide) (le_max_left _ _)
    have hhi : 2 ^ hi.depth ≤ 2 ^ max lo.depth hi.depth :=
      Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    rw [pow_succ]
    omega

/-- Clamp coordinates outside `V` to `false`. -/
@[expose] def clampOutside {n : ℕ} (V : Finset (Fin n)) (x : Assignment n) : Assignment n :=
  fun i => if i ∈ V then x i else false

/-- Prune decision-tree queries outside `V` by following the `false` branch whenever `v ∉ V`. -/
@[expose] def dtProjectVars {n : ℕ} (V : Finset (Fin n)) : DecisionTree n → DecisionTree n
  | .leaf b => .leaf b
  | .node v lo hi =>
    if v ∈ V then .node v (dtProjectVars V lo) (dtProjectVars V hi)
    else dtProjectVars V lo

/-- Evaluation of `dtProjectVars V T` equals evaluating `T` on `clampOutside V x`. -/
theorem dtProjectVars_eval_eq_clamp {n : ℕ} (V : Finset (Fin n)) (T : DecisionTree n)
    (x : Assignment n) :
    (dtProjectVars V T).eval x = T.eval (clampOutside V x) := by
  induction T with
  | leaf _ => rfl
  | node v lo hi ihlo ihhi =>
    unfold dtProjectVars
    by_cases hv : v ∈ V
    · simp only [hv, ↓reduceIte, Cslib.DecisionTree.eval_node]
      have hcv : clampOutside V x v = x v := by simp [clampOutside, hv]
      rw [hcv]
      cases x v <;> simp [ihlo, ihhi]
    · simp only [hv, ↓reduceIte, Cslib.DecisionTree.eval_node]
      have hcv : clampOutside V x v = false := by simp [clampOutside, hv]
      rw [hcv]
      simpa using ihlo

/-- `dtProjectVars` never increases tree depth. -/
theorem dtProjectVars_depth_le {n : ℕ} (V : Finset (Fin n)) (T : DecisionTree n) :
    (dtProjectVars V T).depth ≤ T.depth := by
  induction T with
  | leaf _ => exact le_rfl
  | node v lo hi ihlo ihhi =>
    unfold dtProjectVars
    split_ifs
    · simp only [Cslib.DecisionTree.depth_node]; omega
    · simp only [Cslib.DecisionTree.depth_node]; omega

/-- Existence of a common depth-`≤ t` decision tree `T` at every leaf `(α, _)` of which every
formula `F ∈ Fs` collapses to decision-tree depth `≤ w` (Definition 1 of Lyu §3.2). -/
@[expose] noncomputable def HasPartialDT {n : ℕ} (w t : ℕ) (Fs : List (DNF n)) : Prop :=
  ∃ T : DecisionTree n, T.depth ≤ t ∧
    ∀ leaf ∈ dtLeaves T, ∀ F ∈ Fs,
      dtDepth (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x F) leaf.1) ≤ w

/-- Characterization of `HasPartialDT w t (Fs.map (restrictDNF ρ))`. -/
theorem hasPartialDT_map_restrictDNF_iff {n : ℕ} (w t : ℕ) (Fs : List (DNF n))
    (ρ : Restriction n) :
    HasPartialDT w t (Fs.map (restrictDNF ρ)) ↔
      ∃ T : DecisionTree n, T.depth ≤ t ∧
        ∀ leaf ∈ dtLeaves T, ∀ F ∈ Fs,
          dtDepth (restrictFunc (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x F) ρ) leaf.1) ≤
            w := by
  unfold HasPartialDT
  refine exists_congr fun T => and_congr_right fun _ => ?_
  constructor
  · intro h leaf hleaf F hF
    have h1 := h leaf hleaf (restrictDNF ρ F) (List.mem_map_of_mem hF)
    have heq : restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x (restrictDNF ρ F)) leaf.1 =
        restrictFunc (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x F) ρ) leaf.1 := by
      funext x
      simp [restrictFunc_eval, restrictDNF_eval]
    rwa [heq] at h1
  · intro h leaf hleaf G hG
    rcases List.mem_map.mp hG with ⟨F, hF, rfl⟩
    have h1 := h leaf hleaf F hF
    have heq : restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x (restrictDNF ρ F)) leaf.1 =
        restrictFunc (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x F) ρ) leaf.1 := by
      funext x
      simp [restrictFunc_eval, restrictDNF_eval]
    rwa [heq]

/-! ### Semantic Characterization Lemmas -/

/-- `normDNF` filters consistent terms and deduplicates variables. -/
theorem normDNF_eq_map_filter {n : ℕ} (F : DNF n) :
    normDNF F = (F.filter termConsistent).map dedupTermVars := rfl

/-- `litKilled` on an unassigned variable is `false`. -/
@[simp] theorem litKilled_of_none {n : ℕ} {ρ : Restriction n} {l : Literal n}
    (h : ρ l.1 = none) : litKilled ρ l = false := by
  simp [litKilled, h]

/-- `litKilled` on an assigned variable tests inequality with polarity. -/
@[simp] theorem litKilled_of_some {n : ℕ} {ρ : Restriction n} {l : Literal n} {b : Bool}
    (h : ρ l.1 = some b) : litKilled ρ l = (b != l.2) := by
  simp [litKilled, h]

/-- Characterization of `litKilled ρ l = true`. -/
theorem litKilled_eq_true_iff {n : ℕ} (ρ : Restriction n) (l : Literal n) :
    litKilled ρ l = true ↔ ∃ b : Bool, ρ l.1 = some b ∧ b ≠ l.2 := by
  unfold litKilled
  cases h : ρ l.1 with
  | none => simp
  | some b =>
    simp only [Option.some.injEq, exists_eq_left']
    cases b <;> cases l.2 <;> decide

/-- `termKilled ρ T` checks whether any literal of `T` is killed by `ρ`. -/
theorem termKilled_eq_any {n : ℕ} (ρ : Restriction n) (T : Term n) :
    termKilled ρ T = T.any (litKilled ρ) := rfl

/-- `termFreeLits ρ T` filters the literals whose variables are unassigned in `ρ`. -/
theorem termFreeLits_eq_filter {n : ℕ} (ρ : Restriction n) (T : Term n) :
    termFreeLits ρ T = T.filter (fun l => decide (ρ l.1 = none)) := rfl

/-- `applyLitBits` on an empty literal list leaves `ρ` unchanged. -/
@[simp] theorem applyLitBits_nil_left {n : ℕ} (bs : List Bool) (ρ : Restriction n) :
    applyLitBits [] bs ρ = ρ := by
  cases bs <;> rfl

/-- `applyLitBits` on an empty bit list leaves `ρ` unchanged. -/
@[simp] theorem applyLitBits_nil_right {n : ℕ} (L : List (Literal n)) (ρ : Restriction n) :
    applyLitBits L [] ρ = ρ := by
  cases L <;> rfl

/-- `evalAllLitMatch` on an empty literal list is `true`. -/
@[simp] theorem evalAllLitMatch_nil_left {n : ℕ} (bs : List Bool) :
    evalAllLitMatch (n := n) [] bs = true := by
  cases bs <;> rfl

/-- `evalAllLitMatch` on an empty bit list is `true`. -/
@[simp] theorem evalAllLitMatch_nil_right {n : ℕ} (L : List (Literal n)) :
    evalAllLitMatch L [] = true := by
  cases L <;> rfl

/-- Integer division formula for `ceilDiv`. -/
theorem ceilDiv_eq_div (t w : ℕ) : ceilDiv t w = (t + w - 1) / w := rfl

/-- `dtLeavesAux` on a leaf returns a singleton list. -/
@[simp] theorem dtLeavesAux_leaf {n : ℕ} (b : Bool) (α : Restriction n)
    (pathLits : List (Literal n)) :
    dtLeavesAux (.leaf b) α pathLits = [(α, pathLits)] := rfl

/-- `dtLeavesAux` on a decision node branches on `α v`. -/
theorem dtLeavesAux_node {n : ℕ} (v : Fin n) (lo hi : DecisionTree n)
    (α : Restriction n) (pathLits : List (Literal n)) :
    dtLeavesAux (.node v lo hi) α pathLits =
      match α v with
      | some false => dtLeavesAux lo α pathLits
      | some true => dtLeavesAux hi α pathLits
      | none =>
        dtLeavesAux lo (Function.update α v (some false)) ((v, false) :: pathLits) ++
          dtLeavesAux hi (Function.update α v (some true)) ((v, true) :: pathLits) := rfl

/-- `dtLeaves T` initializes `dtLeavesAux` with the empty restriction and path. -/
theorem dtLeaves_eq_aux {n : ℕ} (T : DecisionTree n) :
    dtLeaves T = dtLeavesAux T (fun _ => none) [] := rfl

/-- `dtNeg` on a leaf negates its output. -/
@[simp] theorem dtNeg_leaf {n : ℕ} (b : Bool) : dtNeg (n := n) (.leaf b) = .leaf (!b) := rfl

/-- `dtNeg` on a node recurses into both subtrees. -/
@[simp] theorem dtNeg_node {n : ℕ} (v : Fin n) (lo hi : DecisionTree n) :
    dtNeg (.node v lo hi) = .node v (dtNeg lo) (dtNeg hi) := rfl

/-- `dtFalsePaths` on a `true` leaf is empty. -/
@[simp] theorem dtFalsePaths_leaf_true {n : ℕ} : dtFalsePaths (n := n) (.leaf true) = [] := rfl

/-- `dtFalsePaths` on a `false` leaf contains the empty term. -/
@[simp] theorem dtFalsePaths_leaf_false {n : ℕ} :
    dtFalsePaths (n := n) (.leaf false) = [[]] := rfl

/-- `dtFalsePaths` on a node prepends branch literals to both subtrees. -/
@[simp] theorem dtFalsePaths_node {n : ℕ} (v : Fin n) (lo hi : DecisionTree n) :
    dtFalsePaths (.node v lo hi) =
      (dtFalsePaths lo).map ((v, false) :: ·) ++ (dtFalsePaths hi).map ((v, true) :: ·) := rfl

/-- Coordinatewise value of `clampOutside V x`. -/
theorem clampOutside_eval {n : ℕ} (V : Finset (Fin n)) (x : Assignment n) (i : Fin n) :
    clampOutside V x i = if i ∈ V then x i else false := rfl

/-- `dtProjectVars` preserves leaves. -/
@[simp] theorem dtProjectVars_leaf {n : ℕ} (V : Finset (Fin n)) (b : Bool) :
    dtProjectVars V (.leaf b) = .leaf b := rfl

/-- `dtProjectVars` on a node keeps queries in `V` and follows the `false` branch otherwise. -/
theorem dtProjectVars_node {n : ℕ} (V : Finset (Fin n)) (v : Fin n) (lo hi : DecisionTree n) :
    dtProjectVars V (.node v lo hi) =
      if v ∈ V then .node v (dtProjectVars V lo) (dtProjectVars V hi)
      else dtProjectVars V lo := rfl

end Papers.arxiv_2301_10102
