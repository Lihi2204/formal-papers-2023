module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Mitrana, Mihaela Păun, "On the
   Degree of Extension of Some Models Defining Non-Regular Languages", arXiv:2309.02749,
   https://arxiv.org/abs/2309.02749, DOI: https://doi.org/10.4204/EPTCS.386.3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Computability.DFA
public import Papers.arxiv_2309_02749.Prelims
import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# Section 3 (Part 1): Context-Free Grammars, Degree of Non-Regularity, Parse Trees, and Bar-Hillel

Core definitions and structural theorems for Section 3 of Victor Mitrana and Mihaela Păun,
*"On the Degree of Extension of Some Models Defining Non-Regular Languages"* (`arXiv:2309.02749`,
`main.tex:126-255`), built directly on Mathlib's `ContextFreeGrammar` and `DFA`.

## Main definitions

* `Papers.arxiv_2309_02749.IsRegularRule`: right-linear rule `A → w` or `A → wB` (`main.tex:126`).
* `Papers.arxiv_2309_02749.IsProper`, `IsReduced`, `IsLinearCFG`, `IsQuasiNormalForm`,
  `IsQuasiChomskyNormalForm`: standard CFG normal-form predicates (`main.tex:128-204`).
* `Papers.arxiv_2309_02749.CFGDeriv`: CFG derivations counting non-regular rule applications.
* `Papers.arxiv_2309_02749.ParseTree`, `ParseForest`, `IsUnambiguous`: derivation trees and
  unambiguity (`main.tex:227-251`).
* `Papers.arxiv_2309_02749.dnregWord`, `dnregGrammar`, `langBoundedDnreg`, `DNREG`: degree of
  non-regularity measures and complexity classes (`main.tex:160-213`).
* `Papers.arxiv_2309_02749.cfgInterDFA`: Bar-Hillel intersection of a CFG with a finite DFA.

## Main results

* `cfgDeriv_iff_exists_parseTree`: derivations with `k` non-regular steps correspond 1-to-1 with
  parse trees of non-regular count `k`.
* `cfgInterDFA_language`, `cfgInterDFA_dnregWord`: Bar-Hillel intersection preserves both language
  (`L(G) ∩ L(D)`) and `dnreg` counts on accepted words.
-/

public section

namespace Papers.arxiv_2309_02749

/-! ### Rule predicates and CFG normal forms (`main.tex:126-204`) -/

/-- Boolean check whether a sentential form is right-linear (`w` or `wB` with `w ∈ T*`). -/
def isRightLinearList {T N : Type*} : List (Symbol T N) → Bool
  | [] => true
  | [.nonterminal _] => true
  | .terminal _ :: rest => isRightLinearList rest
  | .nonterminal _ :: _ :: _ => false

/-- Characterization of `isRightLinearList`. -/
theorem isRightLinearList_eq_true_iff {T N : Type*} (l : List (Symbol T N)) :
    isRightLinearList l = true ↔
      (∃ w : List T, l = w.map Symbol.terminal) ∨
      (∃ (w : List T) (B : N), l = w.map Symbol.terminal ++ [Symbol.nonterminal B]) := by
  induction l with
  | nil =>
    exact ⟨fun _ ↦ Or.inl ⟨[], rfl⟩, fun _ ↦ rfl⟩
  | cons s rest ih =>
    cases s with
    | terminal a =>
      simp only [isRightLinearList, ih]
      constructor
      · rintro (⟨w, rfl⟩ | ⟨w, B, rfl⟩)
        · exact Or.inl ⟨a :: w, rfl⟩
        · exact Or.inr ⟨a :: w, B, rfl⟩
      · rintro (⟨w, hw⟩ | ⟨w, B, hw⟩)
        · cases w with
          | nil => simp at hw
          | cons b ws => simp only [List.map_cons, List.cons.injEq] at hw; exact Or.inl ⟨ws, hw.2⟩
        · cases w with
          | nil => simp at hw
          | cons b ws =>
            simp only [List.map_cons, List.cons_append, List.cons.injEq] at hw
            exact Or.inr ⟨ws, B, hw.2⟩
    | nonterminal A =>
      cases rest with
      | nil =>
        refine ⟨fun _ ↦ Or.inr ⟨[], A, rfl⟩, fun _ ↦ rfl⟩
      | cons s₂ rest₂ =>
        simp only [isRightLinearList, Bool.false_eq_true, false_iff]
        rintro (⟨w, hw⟩ | ⟨w, B, hw⟩)
        · cases w <;> simp at hw
        · cases w <;> simp at hw

/-- A context-free rule `r` is regular (right-linear) if its right-hand side has the form `w` or
`wB` where `w ∈ T*` is a word of terminals and `B ∈ N` is a nonterminal (`main.tex:126`). -/
def IsRegularRule {T N : Type*} (r : ContextFreeRule T N) : Prop :=
  (∃ w : List T, r.output = w.map Symbol.terminal) ∨
  (∃ (w : List T) (B : N), r.output = w.map Symbol.terminal ++ [Symbol.nonterminal B])

/-- Characterization of `IsRegularRule`. -/
theorem isRegularRule_iff {T N : Type*} (r : ContextFreeRule T N) :
    IsRegularRule r ↔
      (∃ w : List T, r.output = w.map Symbol.terminal) ∨
      (∃ (w : List T) (B : N), r.output = w.map Symbol.terminal ++ [Symbol.nonterminal B]) :=
  Iff.rfl

/-- `IsRegularRule` is decidable via `isRightLinearList`. -/
instance instDecidablePredIsRegularRule {T N : Type*} :
    DecidablePred (@IsRegularRule T N) := fun r ↦
  decidable_of_iff (isRightLinearList r.output = true)
    ((isRightLinearList_eq_true_iff r.output).trans (isRegularRule_iff r).symm)

/-- `isRightLinearList` depends only on whether each symbol is terminal or nonterminal. -/
theorem isRightLinearList_map {T N₁ N₂ : Type*} (f : N₁ → N₂) (l : List (Symbol T N₁)) :
    isRightLinearList (l.map fun s ↦ match s with
      | .terminal a => .terminal a
      | .nonterminal A => .nonterminal (f A)) = isRightLinearList l := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | terminal a => exact ih
    | nonterminal A => cases rest <;> rfl

/-- A context-free grammar `G` is *proper* if it has no `ε`-rules (`A → ε`) and no chain/unit
rules (`A → B`) (`main.tex:130-131`). -/
@[expose] def IsProper {T : Type*} (G : ContextFreeGrammar T) : Prop :=
  ∀ r ∈ G.rules, r.output ≠ [] ∧ ∀ Y : G.NT, r.output ≠ [Symbol.nonterminal Y]

/-- A context-free grammar `G` is *reduced* if every nonterminal `X` is accessible from `G.initial`
and co-accessible (derives some terminal word) (`main.tex:128-129`). -/
@[expose] def IsReduced {T : Type*} (G : ContextFreeGrammar T) : Prop :=
  ∀ X : G.NT,
    (∃ α β : List (Symbol T G.NT),
      G.Derives [Symbol.nonterminal G.initial] (α ++ [Symbol.nonterminal X] ++ β)) ∧
    (∃ u : List T, G.Derives [Symbol.nonterminal X] (u.map Symbol.terminal))

/-- A context-free grammar `G` is *linear* if every rule has at most one nonterminal on its
right-hand side (`main.tex:235-238`). -/
@[expose] def IsLinearCFG {T : Type*} (G : ContextFreeGrammar T) : Prop :=
  ∀ r ∈ G.rules,
    (∃ w : List T, r.output = w.map Symbol.terminal) ∨
    (∃ (u v : List T) (B : G.NT),
      r.output = u.map Symbol.terminal ++ [Symbol.nonterminal B] ++ v.map Symbol.terminal)

/-- A context-free grammar `G` is in *quasi normal form* (QNF) if every rule has the form
`A → a`, `A → aB`, or `A → α` with `α ∈ N⁺`, `|α| ≥ 2` (`main.tex:191-197`). -/
@[expose] def IsQuasiNormalForm {T : Type*} (G : ContextFreeGrammar T) : Prop :=
  ∀ r ∈ G.rules,
    (∃ a : T, r.output = [Symbol.terminal a]) ∨
    (∃ (a : T) (B : G.NT), r.output = [Symbol.terminal a, Symbol.nonterminal B]) ∨
    (∃ α : List G.NT, 2 ≤ α.length ∧ r.output = α.map Symbol.nonterminal)

/-- A context-free grammar `G` is in *quasi Chomsky normal form* (QCNF) if every rule has the form
`A → a`, `A → aB`, or `A → BC` (`main.tex:203-204`). -/
@[expose] def IsQuasiChomskyNormalForm {T : Type*} (G : ContextFreeGrammar T) : Prop :=
  ∀ r ∈ G.rules,
    (∃ a : T, r.output = [Symbol.terminal a]) ∨
    (∃ (a : T) (B : G.NT), r.output = [Symbol.terminal a, Symbol.nonterminal B]) ∨
    (∃ B C : G.NT, r.output = [Symbol.nonterminal B, Symbol.nonterminal C])

/-- Every QCNF grammar is in QNF. -/
theorem IsQuasiChomskyNormalForm.isQuasiNormalForm {T : Type*} {G : ContextFreeGrammar T}
    (h : IsQuasiChomskyNormalForm G) : IsQuasiNormalForm G := by
  intro r hr
  rcases h r hr with h1 | h2 | ⟨B, C, h3⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ⟨[B, C], le_rfl, h3⟩)

/-- Every QNF grammar is proper. -/
theorem IsQuasiNormalForm.isProper {T : Type*} {G : ContextFreeGrammar T}
    (h : IsQuasiNormalForm G) : IsProper G := by
  intro r hr
  rcases h r hr with ⟨a, hout⟩ | ⟨a, B, hout⟩ | ⟨α, hlen, hout⟩
  · refine ⟨by simp [hout], fun Y hY ↦ by simp [hout] at hY⟩
  · refine ⟨by simp [hout], fun Y hY ↦ by simp [hout] at hY⟩
  · refine ⟨?_, fun Y hY ↦ ?_⟩
    · intro h0; have := congrArg List.length (hout.symm.trans h0)
      simp only [List.length_map, List.length_nil] at this; omega
    · have := congrArg List.length (hout.symm.trans hY)
      simp only [List.length_map, List.length_singleton] at this; omega

/-- A proper grammar does not derive the empty word from any nonempty sentential form. -/
theorem IsProper.derives_ne_nil {T : Type*} {G : ContextFreeGrammar T} (hG : IsProper G)
    {u v : List (Symbol T G.NT)} (h : G.Derives u v) (hu : u ≠ []) : v ≠ [] := by
  induction h with
  | refl => exact hu
  | tail _ hstep ih =>
    rcases hstep with ⟨r, hr, hrew⟩
    rcases hrew.exists_parts with ⟨p, q, _, rfl⟩
    intro hnil
    have hrne := (hG r hr).1
    simp only [List.append_eq_nil_iff] at hnil
    exact hrne hnil.1.2

/-- A proper grammar does not generate the empty word `[]`. -/
theorem IsProper.not_mem_language_nil {T : Type*} {G : ContextFreeGrammar T} (hG : IsProper G) :
    [] ∉ G.language := by
  intro h
  exact hG.derives_ne_nil h (List.cons_ne_nil _ _) rfl

/-- Characterization of non-regular rules in a QNF grammar: exactly the rules `A → α` with
`α ∈ N⁺` and `|α| ≥ 2`. -/
theorem IsQuasiNormalForm.not_isRegularRule_iff {T : Type*} {G : ContextFreeGrammar T}
    (hG : IsQuasiNormalForm G) {r : ContextFreeRule T G.NT} (hr : r ∈ G.rules) :
    ¬ IsRegularRule r ↔ ∃ α : List G.NT, 2 ≤ α.length ∧ r.output = α.map Symbol.nonterminal := by
  rcases hG r hr with ⟨a, hout⟩ | ⟨a, B, hout⟩ | ⟨α, hlen, hout⟩
  · constructor
    · intro hnr; exfalso; exact hnr (Or.inl ⟨[a], by simpa using hout⟩)
    · rintro ⟨α, _, hα⟩; cases α <;> simp [hout] at hα
  · constructor
    · intro hnr; exfalso; exact hnr (Or.inr ⟨[a], B, by simpa using hout⟩)
    · rintro ⟨α, _, hα⟩; cases α <;> simp [hout] at hα
  · constructor
    · intro _; exact ⟨α, hlen, hout⟩
    · intro _ hreg
      rw [isRegularRule_iff, ← isRightLinearList_eq_true_iff, hout] at hreg
      cases α with
      | nil => simp at hlen
      | cons A α' =>
        cases α' with
        | nil => simp at hlen
        | cons B α'' => simp [isRightLinearList] at hreg

/-! ### CFG derivations tracking non-regular rule applications (`main.tex:156-162`) -/

/-- `CFGDeriv G u v k` means `G` derives `v` from `u` using exactly `k` applications of
non-regular rules (`r ∈ G.rules` with `¬ IsRegularRule r`). -/
inductive CFGDeriv {T : Type*} (G : ContextFreeGrammar T) :
    List (Symbol T G.NT) → List (Symbol T G.NT) → ℕ → Prop
  | refl (u : List (Symbol T G.NT)) : CFGDeriv G u u 0
  | reg {r : ContextFreeRule T G.NT} {u v w : List (Symbol T G.NT)} {k : ℕ}
      (hr : r ∈ G.rules) (hreg : IsRegularRule r) (hrew : r.Rewrites u v)
      (hrest : CFGDeriv G v w k) : CFGDeriv G u w k
  | nonreg {r : ContextFreeRule T G.NT} {u v w : List (Symbol T G.NT)} {k : ℕ}
      (hr : r ∈ G.rules) (hnonreg : ¬ IsRegularRule r) (hrew : r.Rewrites u v)
      (hrest : CFGDeriv G v w k) : CFGDeriv G u w (k + 1)

namespace CFGDeriv

variable {T : Type*} {G : ContextFreeGrammar T}

/-- Forget the non-regular rule count to obtain a standard `ContextFreeGrammar.Derives`. -/
theorem to_derives {u v : List (Symbol T G.NT)} {k : ℕ} (h : CFGDeriv G u v k) :
    G.Derives u v := by
  induction h with
  | refl u => exact ContextFreeGrammar.Derives.refl u
  | reg hr _ hrew _ ih => exact ContextFreeGrammar.Produces.trans_derives ⟨_, hr, hrew⟩ ih
  | nonreg hr _ hrew _ ih => exact ContextFreeGrammar.Produces.trans_derives ⟨_, hr, hrew⟩ ih

/-- Transitivity of `CFGDeriv`, adding non-regular rule counts. -/
theorem trans {u v w : List (Symbol T G.NT)} {k₁ k₂ : ℕ}
    (h₁ : CFGDeriv G u v k₁) (h₂ : CFGDeriv G v w k₂) :
    CFGDeriv G u w (k₁ + k₂) := by
  induction h₁ with
  | refl _ => simpa using h₂
  | reg hr hreg hrew _ ih => exact CFGDeriv.reg hr hreg hrew (ih h₂)
  | nonreg hr hnonreg hrew _ ih =>
    rw [Nat.add_right_comm]
    exact CFGDeriv.nonreg hr hnonreg hrew (ih h₂)

/-- Prepend a constant prefix to a `CFGDeriv`. -/
theorem append_left {u v : List (Symbol T G.NT)} {k : ℕ}
    (h : CFGDeriv G u v k) (p : List (Symbol T G.NT)) :
    CFGDeriv G (p ++ u) (p ++ v) k := by
  induction h with
  | refl _ => exact CFGDeriv.refl _
  | reg hr hreg hrew _ ih => exact CFGDeriv.reg hr hreg (hrew.append_left p) ih
  | nonreg hr hnonreg hrew _ ih => exact CFGDeriv.nonreg hr hnonreg (hrew.append_left p) ih

/-- Append a constant suffix to a `CFGDeriv`. -/
theorem append_right {u v : List (Symbol T G.NT)} {k : ℕ}
    (h : CFGDeriv G u v k) (q : List (Symbol T G.NT)) :
    CFGDeriv G (u ++ q) (v ++ q) k := by
  induction h with
  | refl _ => exact CFGDeriv.refl _
  | reg hr hreg hrew _ ih => exact CFGDeriv.reg hr hreg (hrew.append_right q) ih
  | nonreg hr hnonreg hrew _ ih => exact CFGDeriv.nonreg hr hnonreg (hrew.append_right q) ih

/-- Concatenate two independent derivations, summing their non-regular rule counts. -/
theorem append {u₁ v₁ u₂ v₂ : List (Symbol T G.NT)} {k₁ k₂ : ℕ}
    (h₁ : CFGDeriv G u₁ v₁ k₁) (h₂ : CFGDeriv G u₂ v₂ k₂) :
    CFGDeriv G (u₁ ++ u₂) (v₁ ++ v₂) (k₁ + k₂) :=
  (h₁.append_right u₂).trans (h₂.append_left v₁)

/-- Single regular rule application from `[.nonterminal r.input]` to `r.output`. -/
theorem single_reg {r : ContextFreeRule T G.NT} (hr : r ∈ G.rules) (hreg : IsRegularRule r) :
    CFGDeriv G [Symbol.nonterminal r.input] r.output 0 :=
  CFGDeriv.reg hr hreg ContextFreeRule.Rewrites.input_output (CFGDeriv.refl _)

/-- Single non-regular rule application from `[.nonterminal r.input]` to `r.output`. -/
theorem single_nonreg {r : ContextFreeRule T G.NT} (hr : r ∈ G.rules)
    (hnonreg : ¬ IsRegularRule r) :
    CFGDeriv G [Symbol.nonterminal r.input] r.output 1 :=
  CFGDeriv.nonreg hr hnonreg ContextFreeRule.Rewrites.input_output (CFGDeriv.refl _)

/-- A terminal string only derives itself with `0` non-regular steps. -/
theorem map_terminal_inv {w : List T} {v : List (Symbol T G.NT)} {k : ℕ}
    (h : CFGDeriv G (w.map Symbol.terminal) v k) :
    v = w.map Symbol.terminal ∧ k = 0 := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | reg _ _ hrew _ | nonreg _ _ hrew _ =>
    exfalso
    have hmem := hrew.nonterminal_input_mem
    simp at hmem

end CFGDeriv

/-- Standard `ContextFreeGrammar.Derives` holds iff `CFGDeriv` holds for some count `k`. -/
theorem derives_iff_exists_cfgDeriv {T : Type*} {G : ContextFreeGrammar T}
    {u v : List (Symbol T G.NT)} :
    G.Derives u v ↔ ∃ k, CFGDeriv G u v k := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, CFGDeriv.refl _⟩
    | head hstep _ ih =>
      rcases hstep with ⟨r, hr, hrew⟩
      rcases ih with ⟨k, hrest⟩
      by_cases hreg : IsRegularRule r
      · exact ⟨k, CFGDeriv.reg hr hreg hrew hrest⟩
      · exact ⟨k + 1, CFGDeriv.nonreg hr hreg hrew hrest⟩
  · rintro ⟨k, h⟩; exact h.to_derives

private lemma list_split_at_singleton {α : Type*} {u v p q : List α} {x : α}
    (h : u ++ v = p ++ [x] ++ q) :
    (∃ q₁, u = p ++ [x] ++ q₁ ∧ q = q₁ ++ v) ∨
    (∃ p₂, p = u ++ p₂ ∧ v = p₂ ++ [x] ++ q) := by
  by_cases hlt : p.length < u.length
  · left
    have h1 := congrArg (List.take p.length) h
    have hp : u.take p.length = p := by
      rw [List.take_append_of_le_length (le_of_lt hlt)] at h1
      rw [List.append_assoc, List.take_left] at h1
      exact h1
    have h2 := congrArg (List.drop p.length) h
    rw [List.drop_append_of_le_length (le_of_lt hlt)] at h2
    rw [List.append_assoc, List.drop_left] at h2
    cases hdu : u.drop p.length with
    | nil =>
      have := congrArg List.length hdu
      simp only [List.length_drop, List.length_nil] at this; omega
    | cons y q₁ =>
      rw [hdu, List.cons_append, List.singleton_append, List.cons.injEq] at h2
      rcases h2 with ⟨rfl, hq⟩
      refine ⟨q₁, ?_, hq.symm⟩
      have hu := (List.take_append_drop p.length u).symm
      rw [hp, hdu] at hu; simpa [List.append_assoc] using hu
  · right
    have hle : u.length ≤ p.length := Nat.le_of_not_lt hlt
    have h1 := congrArg (List.take u.length) h
    rw [List.take_left] at h1
    rw [List.append_assoc, List.take_append_of_le_length hle] at h1
    have h2 := congrArg (List.drop u.length) h
    rw [List.drop_left] at h2
    rw [List.append_assoc, List.drop_append_of_le_length hle] at h2
    refine ⟨p.drop u.length, ?_, by simpa [List.append_assoc] using h2⟩
    have hp := (List.take_append_drop u.length p).symm
    rw [← h1] at hp; exact hp

/-- Splitting a `CFGDeriv` of a concatenation `u ++ v` into derivations of `u` and `v` whose
non-regular counts sum to `k`. -/
theorem CFGDeriv.append_split {T : Type*} {G : ContextFreeGrammar T}
    {u v w : List (Symbol T G.NT)} {k : ℕ} (h : CFGDeriv G (u ++ v) w k) :
    ∃ x y k₁ k₂, k = k₁ + k₂ ∧ CFGDeriv G u x k₁ ∧ CFGDeriv G v y k₂ ∧ w = x ++ y := by
  generalize huv : u ++ v = s at h
  induction h generalizing u v with
  | refl _ => exact ⟨u, v, 0, 0, rfl, CFGDeriv.refl _, CFGDeriv.refl _, huv.symm⟩
  | @reg r _ _ _ _ hr hreg hrew _ ih =>
    rcases hrew.exists_parts with ⟨p, q, hpq, rfl⟩
    rw [← huv] at hpq
    rcases list_split_at_singleton hpq with ⟨q₁, rfl, rfl⟩ | ⟨p₂, rfl, rfl⟩
    · have hrew' : r.Rewrites (p ++ [Symbol.nonterminal r.input] ++ q₁) (p ++ r.output ++ q₁) :=
        ContextFreeRule.rewrites_of_exists_parts r p q₁
      have hz : (p ++ r.output ++ q₁) ++ v = p ++ r.output ++ (q₁ ++ v) := by
        simp [List.append_assoc]
      rcases ih hz with ⟨x, y, k₁, k₂, rfl, hx, hy, rfl⟩
      exact ⟨x, y, k₁, k₂, rfl, CFGDeriv.reg hr hreg hrew' hx, hy, rfl⟩
    · have hrew' : r.Rewrites (p₂ ++ [Symbol.nonterminal r.input] ++ q) (p₂ ++ r.output ++ q) :=
        ContextFreeRule.rewrites_of_exists_parts r p₂ q
      have hz : u ++ (p₂ ++ r.output ++ q) = u ++ p₂ ++ r.output ++ q := by
        simp [List.append_assoc]
      rcases ih hz with ⟨x, y, k₁, k₂, rfl, hx, hy, rfl⟩
      exact ⟨x, y, k₁, k₂, rfl, hx, CFGDeriv.reg hr hreg hrew' hy, rfl⟩
  | @nonreg r _ _ _ _ hr hnonreg hrew _ ih =>
    rcases hrew.exists_parts with ⟨p, q, hpq, rfl⟩
    rw [← huv] at hpq
    rcases list_split_at_singleton hpq with ⟨q₁, rfl, rfl⟩ | ⟨p₂, rfl, rfl⟩
    · have hrew' : r.Rewrites (p ++ [Symbol.nonterminal r.input] ++ q₁) (p ++ r.output ++ q₁) :=
        ContextFreeRule.rewrites_of_exists_parts r p q₁
      have hz : (p ++ r.output ++ q₁) ++ v = p ++ r.output ++ (q₁ ++ v) := by
        simp [List.append_assoc]
      rcases ih hz with ⟨x, y, k₁, k₂, rfl, hx, hy, rfl⟩
      exact ⟨x, y, k₁ + 1, k₂, by omega, CFGDeriv.nonreg hr hnonreg hrew' hx, hy, rfl⟩
    · have hrew' : r.Rewrites (p₂ ++ [Symbol.nonterminal r.input] ++ q) (p₂ ++ r.output ++ q) :=
        ContextFreeRule.rewrites_of_exists_parts r p₂ q
      have hz : u ++ (p₂ ++ r.output ++ q) = u ++ p₂ ++ r.output ++ q := by
        simp [List.append_assoc]
      rcases ih hz with ⟨x, y, k₁, k₂, rfl, hx, hy, rfl⟩
      exact ⟨x, y, k₁, k₂ + 1, by omega, hx, CFGDeriv.nonreg hr hnonreg hrew' hy, rfl⟩

/-- First-step inversion for a `CFGDeriv` starting at a single nonterminal `[.nonterminal A]`. -/
theorem CFGDeriv.nonterminal_inv {T : Type*} {G : ContextFreeGrammar T} {A : G.NT}
    {w : List (Symbol T G.NT)} {k : ℕ} (h : CFGDeriv G [Symbol.nonterminal A] w k) :
    (w = [Symbol.nonterminal A] ∧ k = 0) ∨
    ∃ r ∈ G.rules, r.input = A ∧
      ((IsRegularRule r ∧ CFGDeriv G r.output w k) ∨
       (¬ IsRegularRule r ∧ ∃ k', k = k' + 1 ∧ CFGDeriv G r.output w k')) := by
  cases h with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | reg hr hreg hrew hrest =>
    right
    rcases hrew.exists_parts with ⟨p, q, hpq, rfl⟩
    cases p with
    | nil =>
      cases q with
      | nil =>
        simp only [List.nil_append, List.append_nil, List.cons.injEq, Symbol.nonterminal.injEq,
          and_true] at hpq
        exact ⟨_, hr, hpq.symm, Or.inl ⟨hreg, by simpa using hrest⟩⟩
      | cons _ _ => simp at hpq
    | cons _ _ => have := congrArg List.length hpq; simp at this
  | nonreg hr hnonreg hrew hrest =>
    right
    rcases hrew.exists_parts with ⟨p, q, hpq, rfl⟩
    cases p with
    | nil =>
      cases q with
      | nil =>
        simp only [List.nil_append, List.append_nil, List.cons.injEq, Symbol.nonterminal.injEq,
          and_true] at hpq
        exact ⟨_, hr, hpq.symm, Or.inr ⟨hnonreg, _, rfl, by simpa using hrest⟩⟩
      | cons _ _ => simp at hpq
    | cons _ _ => have := congrArg List.length hpq; simp at this

/-! ### Parse trees, forests, and unambiguity (`main.tex:227-251`) -/

section ParseTrees

universe u

mutual
  /-- Concrete derivation tree (parse tree) rooted at a grammar symbol `s`. -/
  inductive ParseTree {T : Type u} (G : ContextFreeGrammar T) : Symbol T G.NT → Type u
    | leaf (a : T) : ParseTree G (Symbol.terminal a)
    | node (r : ContextFreeRule T G.NT) (hr : r ∈ G.rules)
        (children : ParseForest G r.output) : ParseTree G (Symbol.nonterminal r.input)

  /-- Sequence of parse trees matching a sentential form `ss`. -/
  inductive ParseForest {T : Type u} (G : ContextFreeGrammar T) : List (Symbol T G.NT) → Type u
    | nil : ParseForest G []
    | cons {s : Symbol T G.NT} {ss : List (Symbol T G.NT)}
        (head : ParseTree G s) (tail : ParseForest G ss) : ParseForest G (s :: ss)
end

mutual
  /-- Terminal yield of a parse tree. -/
  def ParseTree.yield {T : Type u} {G : ContextFreeGrammar T} :
      {s : Symbol T G.NT} → ParseTree G s → List T
    | _, .leaf a => [a]
    | _, .node _ _ children => children.yield

  /-- Terminal yield of a parse forest. -/
  def ParseForest.yield {T : Type u} {G : ContextFreeGrammar T} :
      {ss : List (Symbol T G.NT)} → ParseForest G ss → List T
    | _, .nil => []
    | _, .cons h t => h.yield ++ t.yield
end

mutual
  /-- Number of non-regular rule nodes in a parse tree. -/
  def ParseTree.nonregCount {T : Type u} {G : ContextFreeGrammar T} :
      {s : Symbol T G.NT} → ParseTree G s → ℕ
    | _, .leaf _ => 0
    | _, .node r _ children => (if IsRegularRule r then 0 else 1) + children.nonregCount

  /-- Number of non-regular rule nodes in a parse forest. -/
  def ParseForest.nonregCount {T : Type u} {G : ContextFreeGrammar T} :
      {ss : List (Symbol T G.NT)} → ParseForest G ss → ℕ
    | _, .nil => 0
    | _, .cons h t => h.nonregCount + t.nonregCount
end

mutual
  /-- Total number of nodes (leaves and internal nodes) in a parse tree. -/
  def ParseTree.size {T : Type u} {G : ContextFreeGrammar T} :
      {s : Symbol T G.NT} → ParseTree G s → ℕ
    | _, .leaf _ => 1
    | _, .node _ _ children => 1 + children.size

  /-- Total size of a parse forest. -/
  def ParseForest.size {T : Type u} {G : ContextFreeGrammar T} :
      {ss : List (Symbol T G.NT)} → ParseForest G ss → ℕ
    | _, .nil => 0
    | _, .cons h t => 1 + h.size + t.size
end

/-- Semantic unfolding of `ParseTree.yield` on a leaf. -/
@[simp] theorem ParseTree.yield_leaf {T : Type u} {G : ContextFreeGrammar T} (a : T) :
    (ParseTree.leaf (G := G) a).yield = [a] := by
  rw [ParseTree.yield]

/-- Semantic unfolding of `ParseTree.yield` on a node. -/
@[simp] theorem ParseTree.yield_node {T : Type u} {G : ContextFreeGrammar T}
    (r : ContextFreeRule T G.NT) (hr : r ∈ G.rules) (ch : ParseForest G r.output) :
    (ParseTree.node r hr ch).yield = ch.yield := by
  rw [ParseTree.yield]

/-- Semantic unfolding of `ParseForest.yield` on `nil`. -/
@[simp] theorem ParseForest.yield_nil {T : Type u} {G : ContextFreeGrammar T} :
    (ParseForest.nil (G := G)).yield = [] := by
  rw [ParseForest.yield]

/-- Semantic unfolding of `ParseForest.yield` on `cons`. -/
@[simp] theorem ParseForest.yield_cons {T : Type u} {G : ContextFreeGrammar T}
    {s : Symbol T G.NT} {ss : List (Symbol T G.NT)}
    (h : ParseTree G s) (t : ParseForest G ss) :
    (ParseForest.cons h t).yield = h.yield ++ t.yield := by
  rw [ParseForest.yield]

/-- Semantic unfolding of `ParseTree.nonregCount` on a leaf. -/
@[simp] theorem ParseTree.nonregCount_leaf {T : Type u} {G : ContextFreeGrammar T} (a : T) :
    (ParseTree.leaf (G := G) a).nonregCount = 0 := by
  rw [ParseTree.nonregCount]

/-- Semantic unfolding of `ParseTree.nonregCount` on a node. -/
@[simp] theorem ParseTree.nonregCount_node {T : Type u} {G : ContextFreeGrammar T}
    (r : ContextFreeRule T G.NT) (hr : r ∈ G.rules) (ch : ParseForest G r.output) :
    (ParseTree.node r hr ch).nonregCount =
      (if IsRegularRule r then 0 else 1) + ch.nonregCount := by
  rw [ParseTree.nonregCount]

/-- Semantic unfolding of `ParseForest.nonregCount` on `nil`. -/
@[simp] theorem ParseForest.nonregCount_nil {T : Type u} {G : ContextFreeGrammar T} :
    (ParseForest.nil (G := G)).nonregCount = 0 := by
  rw [ParseForest.nonregCount]

/-- Semantic unfolding of `ParseForest.nonregCount` on `cons`. -/
@[simp] theorem ParseForest.nonregCount_cons {T : Type u} {G : ContextFreeGrammar T}
    {s : Symbol T G.NT} {ss : List (Symbol T G.NT)}
    (h : ParseTree G s) (t : ParseForest G ss) :
    (ParseForest.cons h t).nonregCount = h.nonregCount + t.nonregCount := by
  rw [ParseForest.nonregCount]

/-- Semantic unfolding of `ParseTree.size` on a leaf. -/
@[simp] theorem ParseTree.size_leaf {T : Type u} {G : ContextFreeGrammar T} (a : T) :
    (ParseTree.leaf (G := G) a).size = 1 := by
  rw [ParseTree.size]

/-- Semantic unfolding of `ParseTree.size` on a node. -/
@[simp] theorem ParseTree.size_node {T : Type u} {G : ContextFreeGrammar T}
    (r : ContextFreeRule T G.NT) (hr : r ∈ G.rules) (ch : ParseForest G r.output) :
    (ParseTree.node r hr ch).size = 1 + ch.size := by
  rw [ParseTree.size]

/-- Semantic unfolding of `ParseForest.size` on `nil`. -/
@[simp] theorem ParseForest.size_nil {T : Type u} {G : ContextFreeGrammar T} :
    (ParseForest.nil (G := G)).size = 0 := by
  rw [ParseForest.size]

/-- Semantic unfolding of `ParseForest.size` on `cons`. -/
@[simp] theorem ParseForest.size_cons {T : Type u} {G : ContextFreeGrammar T}
    {s : Symbol T G.NT} {ss : List (Symbol T G.NT)}
    (h : ParseTree G s) (t : ParseForest G ss) :
    (ParseForest.size (ParseForest.cons h t)) = 1 + h.size + t.size := by
  rw [ParseForest.size]

mutual
  /-- Every parse tree induces a `CFGDeriv` of its yield with matching non-regular rule count. -/
  theorem ParseTree.toCFGDeriv {T : Type u} {G : ContextFreeGrammar T} :
      {s : Symbol T G.NT} → (t : ParseTree G s) →
      CFGDeriv G [s] (t.yield.map Symbol.terminal) t.nonregCount
    | _, .leaf a => CFGDeriv.refl [Symbol.terminal a]
    | _, .node r hr children => by
      have hch := children.toCFGDeriv
      by_cases hreg : IsRegularRule r
      · simp only [ParseTree.nonregCount, hreg, ↓reduceIte, zero_add]
        exact CFGDeriv.reg hr hreg ContextFreeRule.Rewrites.input_output hch
      · simp only [ParseTree.nonregCount, hreg, ↓reduceIte, Nat.add_comm 1]
        exact CFGDeriv.nonreg hr hreg ContextFreeRule.Rewrites.input_output hch

  /-- Every parse forest induces a `CFGDeriv` of its yield with matching non-regular rule count. -/
  theorem ParseForest.toCFGDeriv {T : Type u} {G : ContextFreeGrammar T} :
      {ss : List (Symbol T G.NT)} → (f : ParseForest G ss) →
      CFGDeriv G ss (f.yield.map Symbol.terminal) f.nonregCount
    | _, .nil => CFGDeriv.refl []
    | _, .cons h t => by
      have h1 := h.toCFGDeriv
      have h2 := t.toCFGDeriv
      simpa [ParseForest.yield, ParseForest.nonregCount, List.map_append] using h1.append h2
end

end ParseTrees

/-- Construct a parse forest for a pure terminal word `w.map Symbol.terminal`. -/
def ParseForest.ofTerminals {T : Type*} (G : ContextFreeGrammar T) :
    (w : List T) → ParseForest G (w.map Symbol.terminal)
  | [] => .nil
  | a :: ws => .cons (.leaf a) (ParseForest.ofTerminals G ws)

/-- Yield of `ParseForest.ofTerminals`. -/
theorem ParseForest.yield_ofTerminals {T : Type*} (G : ContextFreeGrammar T) (w : List T) :
    (ParseForest.ofTerminals G w).yield = w := by
  induction w with
  | nil => rfl
  | cons a ws ih => simp [ParseForest.ofTerminals, ih]

/-- Non-regular count of `ParseForest.ofTerminals` is `0`. -/
theorem ParseForest.nonregCount_ofTerminals {T : Type*} (G : ContextFreeGrammar T) (w : List T) :
    (ParseForest.ofTerminals G w).nonregCount = 0 := by
  induction w with
  | nil => rfl
  | cons a ws ih =>
    simp [ParseForest.ofTerminals, ih]

/-- Concatenate two parse forests. -/
def ParseForest.append {T : Type*} {G : ContextFreeGrammar T} :
    {u v : List (Symbol T G.NT)} → ParseForest G u → ParseForest G v → ParseForest G (u ++ v)
  | [], _, .nil, f₂ => f₂
  | _ :: _, _, .cons h t, f₂ => .cons h (t.append f₂)

/-- Yield of concatenated parse forests. -/
theorem ParseForest.yield_append {T : Type*} {G : ContextFreeGrammar T} :
    {u v : List (Symbol T G.NT)} → (f₁ : ParseForest G u) → (f₂ : ParseForest G v) →
    (f₁.append f₂).yield = f₁.yield ++ f₂.yield
  | [], _, .nil, _ => rfl
  | _ :: _, _, .cons h t, f₂ => by
    simp [ParseForest.append, ParseForest.yield, ParseForest.yield_append t f₂, List.append_assoc]

/-- Non-regular count of concatenated parse forests. -/
theorem ParseForest.nonregCount_append {T : Type*} {G : ContextFreeGrammar T} :
    {u v : List (Symbol T G.NT)} → (f₁ : ParseForest G u) → (f₂ : ParseForest G v) →
    (f₁.append f₂).nonregCount = f₁.nonregCount + f₂.nonregCount
  | [], _, .nil, _ => by simp [ParseForest.append, ParseForest.nonregCount]
  | _ :: _, _, .cons h t, f₂ => by
    simp [ParseForest.append, ParseForest.nonregCount, ParseForest.nonregCount_append t f₂,
      Nat.add_assoc]

/-- Size of concatenated parse forests. -/
theorem ParseForest.size_append {T : Type*} {G : ContextFreeGrammar T} :
    {u v : List (Symbol T G.NT)} → (f₁ : ParseForest G u) → (f₂ : ParseForest G v) →
    (f₁.append f₂).size = f₁.size + f₂.size
  | [], _, .nil, _ => by simp [ParseForest.append]
  | _ :: _, _, .cons h t, f₂ => by
    simp [ParseForest.append, ParseForest.size_append t f₂]; omega

/-- Split a parse forest over `u ++ v` into forests over `u` and `v`. -/
def ParseForest.split {T : Type*} {G : ContextFreeGrammar T} :
    (u : List (Symbol T G.NT)) → {v : List (Symbol T G.NT)} → ParseForest G (u ++ v) →
    ParseForest G u × ParseForest G v
  | [], _, f => (.nil, f)
  | _ :: u', _, .cons h t =>
    let p := ParseForest.split u' t
    (.cons h p.1, p.2)

/-- Reassembling a split forest recovers the original forest. -/
theorem ParseForest.append_split {T : Type*} {G : ContextFreeGrammar T}
    (u : List (Symbol T G.NT)) {v : List (Symbol T G.NT)} (f : ParseForest G (u ++ v)) :
    (f.split u).1.append (f.split u).2 = f := by
  induction u with
  | nil => rfl
  | cons s u' ih =>
    cases f with
    | cons h t => simp [ParseForest.split, ParseForest.append, ih t]

private theorem cast_forest_yield {T : Type*} {G : ContextFreeGrammar T}
    {s₁ s₂ : List (Symbol T G.NT)} (h : s₁ = s₂) (f : ParseForest G s₁) :
    (h ▸ f).yield = f.yield := by
  subst h; rfl

private theorem cast_forest_nonregCount {T : Type*} {G : ContextFreeGrammar T}
    {s₁ s₂ : List (Symbol T G.NT)} (h : s₁ = s₂) (f : ParseForest G s₁) :
    (h ▸ f).nonregCount = f.nonregCount := by
  subst h; rfl

/-- Every `CFGDeriv` to a terminal word corresponds to a `ParseForest` with identical yield and
non-regular rule count. -/
theorem exists_parseForest_of_cfgDeriv {T : Type*} {G : ContextFreeGrammar T}
    {s : List (Symbol T G.NT)} {w : List T} {k : ℕ}
    (h : CFGDeriv G s (w.map Symbol.terminal) k) :
    ∃ f : ParseForest G s, f.yield = w ∧ f.nonregCount = k := by
  generalize hw : w.map Symbol.terminal = wt at h
  induction h with
  | refl _ =>
    subst hw
    exact ⟨ParseForest.ofTerminals G w, ParseForest.yield_ofTerminals G w,
      ParseForest.nonregCount_ofTerminals G w⟩
  | @reg r _ _ _ _ hr hreg hrew _ ih =>
    rcases ih hw with ⟨f, hy, hc⟩
    rcases hrew.exists_parts with ⟨p, q, rfl, rfl⟩
    let hf : ParseForest G (p ++ (r.output ++ q)) := List.append_assoc p r.output q ▸ f
    let hsplit1 := ParseForest.split p hf
    let hsplit2 := ParseForest.split r.output hsplit1.2
    let f_new : ParseForest G (p ++ [Symbol.nonterminal r.input] ++ q) :=
      (List.append_assoc p [Symbol.nonterminal r.input] q).symm ▸
        hsplit1.1.append (.cons (.node r hr hsplit2.1) hsplit2.2)
    have hf_eq : hsplit1.1.append (hsplit2.1.append hsplit2.2) = hf := by
      rw [ParseForest.append_split, ParseForest.append_split]
    have hfy : hf.yield = f.yield := cast_forest_yield _ f
    have hfc : hf.nonregCount = f.nonregCount := cast_forest_nonregCount _ f
    refine ⟨f_new, ?_, ?_⟩
    · rw [cast_forest_yield, ParseForest.yield_append, ParseForest.yield, ParseTree.yield]
      rw [← hy, ← hfy, ← hf_eq, ParseForest.yield_append, ParseForest.yield_append]
    · rw [cast_forest_nonregCount, ParseForest.nonregCount_append, ParseForest.nonregCount,
        ParseTree.nonregCount]
      split_ifs
      rw [zero_add, ← hc, ← hfc, ← hf_eq, ParseForest.nonregCount_append,
        ParseForest.nonregCount_append]
  | @nonreg r _ _ _ _ hr hnonreg hrew _ ih =>
    rcases ih hw with ⟨f, hy, hc⟩
    rcases hrew.exists_parts with ⟨p, q, rfl, rfl⟩
    let hf : ParseForest G (p ++ (r.output ++ q)) := List.append_assoc p r.output q ▸ f
    let hsplit1 := ParseForest.split p hf
    let hsplit2 := ParseForest.split r.output hsplit1.2
    let f_new : ParseForest G (p ++ [Symbol.nonterminal r.input] ++ q) :=
      (List.append_assoc p [Symbol.nonterminal r.input] q).symm ▸
        hsplit1.1.append (.cons (.node r hr hsplit2.1) hsplit2.2)
    have hf_eq : hsplit1.1.append (hsplit2.1.append hsplit2.2) = hf := by
      rw [ParseForest.append_split, ParseForest.append_split]
    have hfy : hf.yield = f.yield := cast_forest_yield _ f
    have hfc : hf.nonregCount = f.nonregCount := cast_forest_nonregCount _ f
    refine ⟨f_new, ?_, ?_⟩
    · rw [cast_forest_yield, ParseForest.yield_append, ParseForest.yield, ParseTree.yield]
      rw [← hy, ← hfy, ← hf_eq, ParseForest.yield_append, ParseForest.yield_append]
    · rw [cast_forest_nonregCount, ParseForest.nonregCount_append, ParseForest.nonregCount,
        ParseTree.nonregCount]
      split_ifs
      rw [← hc, ← hfc, ← hf_eq, ParseForest.nonregCount_append, ParseForest.nonregCount_append]
      omega

/-- Derivations from a single nonterminal `[.nonterminal A]` to a terminal word `w` with `k`
non-regular steps correspond 1-to-1 with parse trees rooted at `A` of yield `w` and count `k`. -/
theorem cfgDeriv_iff_exists_parseTree {T : Type*} {G : ContextFreeGrammar T} {A : G.NT}
    {w : List T} {k : ℕ} :
    CFGDeriv G [Symbol.nonterminal A] (w.map Symbol.terminal) k ↔
      ∃ t : ParseTree G (Symbol.nonterminal A), t.yield = w ∧ t.nonregCount = k := by
  constructor
  · intro h
    rcases exists_parseForest_of_cfgDeriv h with ⟨f, hy, hc⟩
    cases f with
    | cons t tail =>
      cases tail with
      | nil =>
        exact ⟨t, by simpa [ParseForest.yield] using hy,
          by simpa [ParseForest.nonregCount] using hc⟩
  · rintro ⟨t, rfl, rfl⟩
    exact t.toCFGDeriv

/-- A context-free grammar `G` is *unambiguous* if every terminal word has at most one parse tree
rooted at `G.initial` (`main.tex:227-251`). -/
@[expose] def IsUnambiguous {T : Type*} (G : ContextFreeGrammar T) : Prop :=
  ∀ (w : List T) (t₁ t₂ : ParseTree G (Symbol.nonterminal G.initial)),
    t₁.yield = w → t₂.yield = w → t₁ = t₂

/-! ### Degree of non-regularity `dnreg` and `DNREG(f)` (`main.tex:160-213`) -/

/-- Degree of non-regularity `dnreg_G(w)` of a terminal word `w` (`main.tex:165-169`): the minimum
number of non-regular rule applications in a derivation of `w` in `G`, or `0` if `w ∉ L(G)`. -/
noncomputable def dnregWord {T : Type*} (G : ContextFreeGrammar T) (w : List T) : ℕ := by
  classical
  exact if h : w ∈ G.language then Nat.find (derives_iff_exists_cfgDeriv.mp h) else 0

/-- If `w ∉ G.language`, then `dnregWord G w = 0`. -/
theorem dnregWord_eq_zero_of_not_mem {T : Type*} (G : ContextFreeGrammar T) {w : List T}
    (hw : w ∉ G.language) : dnregWord G w = 0 := by
  simp [dnregWord, hw]

/-- Any derivation of `w` with `k` non-regular steps bounds `dnregWord G w ≤ k`. -/
theorem dnregWord_le_of_deriv {T : Type*} (G : ContextFreeGrammar T) {w : List T} {k : ℕ}
    (h : CFGDeriv G [Symbol.nonterminal G.initial] (w.map Symbol.terminal) k) :
    dnregWord G w ≤ k := by
  classical
  have hmem : w ∈ G.language := derives_iff_exists_cfgDeriv.mpr ⟨k, h⟩
  simp only [dnregWord, hmem, ↓reduceDIte]
  exact Nat.find_min' _ h

/-- Every word `w ∈ G.language` has a derivation realizing `dnregWord G w`. -/
theorem exists_deriv_dnregWord {T : Type*} (G : ContextFreeGrammar T) {w : List T}
    (hw : w ∈ G.language) :
    CFGDeriv G [Symbol.nonterminal G.initial] (w.map Symbol.terminal) (dnregWord G w) := by
  classical
  simp only [dnregWord, hw, ↓reduceDIte]
  exact Nat.find_spec (derives_iff_exists_cfgDeriv.mp hw)

/-- If `G` is unambiguous and `t` is a parse tree for `w`, then `dnregWord G w = t.nonregCount`. -/
theorem dnregWord_eq_of_unambiguous {T : Type*} {G : ContextFreeGrammar T} (hU : IsUnambiguous G)
    (t : ParseTree G (Symbol.nonterminal G.initial)) :
    dnregWord G t.yield = t.nonregCount := by
  have hmem : t.yield ∈ G.language :=
    derives_iff_exists_cfgDeriv.mpr ⟨t.nonregCount, t.toCFGDeriv⟩
  rcases cfgDeriv_iff_exists_parseTree.mp (exists_deriv_dnregWord G hmem) with ⟨t', hy', hc'⟩
  have heq : t' = t := hU t.yield t' t hy' rfl
  subst heq
  exact hc'.symm

/-- Degree of non-regularity `dnreg_G(n) = max { dnreg_G(w) | |w| = n, w ∈ T⁺ }` (`main.tex:175`).
Takes value `0` when no nonempty word of length `n` exists (in particular for `n = 0`). -/
noncomputable def dnregGrammar {T : Type*} (G : ContextFreeGrammar T) (n : ℕ) : ℕ :=
  sSup { k | ∃ w : List T, w.length = n ∧ w ≠ [] ∧ dnregWord G w = k }

/-- For a finite terminal alphabet `T`, the set of `dnregWord G w` over length-`n` words is finite
and hence bounded above. -/
theorem bddAbove_dnregGrammar_set {T : Type*} [Finite T] (G : ContextFreeGrammar T) (n : ℕ) :
    BddAbove { k | ∃ w : List T, w.length = n ∧ w ≠ [] ∧ dnregWord G w = k } := by
  have hfin : { w : List T | w.length = n }.Finite := by
    have : Fintype T := Fintype.ofFinite T
    refine Set.Finite.of_surjOn (fun f : Fin n → T ↦ List.ofFn f) ?_
      (Set.toFinite (Set.univ : Set (Fin n → T)))
    intro w hw
    have hlen : w.length = n := hw
    exact ⟨fun i ↦ w[i.val]'(by omega), Set.mem_univ _, by
      apply List.ext_getElem (by simp [hlen]); intro i hi₁ hi₂; simp⟩
  refine (hfin.image (dnregWord G)).bddAbove.mono ?_
  rintro k ⟨w, hlen, _, rfl⟩
  exact ⟨w, hlen, rfl⟩

/-- `dnregWord G w ≤ dnregGrammar G w.length` for every nonempty word `w` over a finite alphabet. -/
theorem dnregWord_le_dnregGrammar {T : Type*} [Finite T] (G : ContextFreeGrammar T)
    {w : List T} (hw : w ≠ []) :
    dnregWord G w ≤ dnregGrammar G w.length :=
  le_csSup (bddAbove_dnregGrammar_set G w.length) ⟨w, rfl, hw, rfl⟩

/-- Characterization of `dnregGrammar G n ≤ c` over a finite alphabet `T`. -/
theorem dnregGrammar_le_iff {T : Type*} [Finite T] (G : ContextFreeGrammar T) {n c : ℕ} :
    dnregGrammar G n ≤ c ↔ ∀ w : List T, w.length = n → w ≠ [] → dnregWord G w ≤ c := by
  constructor
  · intro h w hlen hne
    exact le_trans (hlen ▸ dnregWord_le_dnregGrammar G hne) h
  · intro h
    by_cases hne : { k | ∃ w : List T, w.length = n ∧ w ≠ [] ∧ dnregWord G w = k }.Nonempty
    · exact csSup_le hne (by rintro k ⟨w, hlen, hw, rfl⟩; exact h w hlen hw)
    · rw [dnregGrammar, Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le c

/-- The bounded-non-regularity language `L(G, ≤ c) = { w ∈ L(G) | dnreg_G(w) ≤ c }`
(`main.tex:211-212`). -/
def langBoundedDnreg {T : Type*} (G : ContextFreeGrammar T) (c : ℕ) : Language T :=
  { w | w ∈ G.language ∧ dnregWord G w ≤ c }

/-- Characterization of membership in `langBoundedDnreg`. -/
theorem mem_langBoundedDnreg_iff {T : Type*} (G : ContextFreeGrammar T) (c : ℕ) (w : List T) :
    w ∈ langBoundedDnreg G c ↔
      ∃ k ≤ c, CFGDeriv G [Symbol.nonterminal G.initial] (w.map Symbol.terminal) k := by
  constructor
  · rintro ⟨hmem, hle⟩
    exact ⟨dnregWord G w, hle, exists_deriv_dnregWord G hmem⟩
  · rintro ⟨k, hk, hderiv⟩
    exact ⟨derives_iff_exists_cfgDeriv.mpr ⟨k, hderiv⟩,
      le_trans (dnregWord_le_of_deriv G hderiv) hk⟩

/-- For a proper grammar `G` over a finite alphabet `T`, `∀ n, dnreg_G(n) ≤ c` holds iff
`L(G, ≤ c) = L(G)` (`main.tex:213`). -/
theorem forall_dnregGrammar_le_iff_langBounded_eq {T : Type*} [Finite T]
    {G : ContextFreeGrammar T} (hG : IsProper G) (c : ℕ) :
    (∀ n, dnregGrammar G n ≤ c) ↔ langBoundedDnreg G c = G.language := by
  constructor
  · intro hall
    ext w
    constructor
    · exact fun h ↦ h.1
    · intro hw
      have hne : w ≠ [] := fun h0 ↦ hG.not_mem_language_nil (h0 ▸ hw)
      exact ⟨hw, (dnregGrammar_le_iff G).mp (hall w.length) w rfl hne⟩
  · intro heq n
    rw [dnregGrammar_le_iff]
    intro w _ _
    by_cases hw : w ∈ G.language
    · rw [← heq] at hw; exact hw.2
    · rw [dnregWord_eq_zero_of_not_mem G hw]; exact Nat.zero_le c

/-- The complexity class `DNREG(f)` of languages generated by context-free grammars `G` with
`dnreg_G(n) ∈ O(f(n))` (`main.tex:179-182`). -/
def DNREG {T : Type*} (f : ℕ → ℕ) : Set (Language T) :=
  { L | ∃ G : ContextFreeGrammar T, G.language = L ∧ IsBigO (dnregGrammar G) f }

/-- Characterization of `DNREG`. -/
theorem mem_dnreg_iff {T : Type*} {f : ℕ → ℕ} {L : Language T} :
    L ∈ DNREG f ↔ ∃ G : ContextFreeGrammar T, G.language = L ∧ IsBigO (dnregGrammar G) f :=
  Iff.rfl

/-! ### Bar-Hillel intersection `cfgInterDFA` preserving `dnreg` -/

/-- Enumerate all DFA-state-annotated right-hand sides from state `p` to state `q` corresponding
to a grammar RHS `rhs`. -/
noncomputable def annotateRHS {T N Q : Type*} [Fintype Q] [DecidableEq Q] (D : DFA T Q) :
    Q → List (Symbol T N) → Q → List (List (Symbol T (Option (Q × N × Q))))
  | p, [], q => if p = q then [[]] else []
  | p, .terminal a :: rest, q =>
    (annotateRHS D (D.step p a) rest q).map (.terminal a :: ·)
  | p, .nonterminal B :: rest, q =>
    Finset.univ.toList.flatMap fun r ↦
      (annotateRHS D r rest q).map (.nonterminal (some (p, B, r)) :: ·)

/-- `annotateRHS` preserves right-linearity of the RHS. -/
theorem isRightLinearList_of_mem_annotateRHS {T N Q : Type*} [Fintype Q] [DecidableEq Q]
    (D : DFA T Q) {p q : Q} {rhs : List (Symbol T N)}
    {rhs' : List (Symbol T (Option (Q × N × Q)))} (h : rhs' ∈ annotateRHS D p rhs q) :
    isRightLinearList rhs' = isRightLinearList rhs := by
  induction rhs generalizing p rhs' with
  | nil =>
    simp only [annotateRHS] at h
    split_ifs at h with hpq
    · simp only [List.mem_singleton] at h; subst h; rfl
    · simp at h
  | cons s rest ih =>
    cases s with
    | terminal a =>
      simp only [annotateRHS, List.mem_map] at h
      rcases h with ⟨l, hl, rfl⟩
      simp only [isRightLinearList]; exact ih hl
    | nonterminal B =>
      simp only [annotateRHS, List.mem_flatMap, List.mem_map] at h
      rcases h with ⟨r, _, l, hl, rfl⟩
      cases rest with
      | nil =>
        simp only [annotateRHS] at hl
        split_ifs at hl with hrq
        · simp only [List.mem_singleton] at hl; subst hl; rfl
        · simp at hl
      | cons s₂ rest₂ =>
        cases l with
        | nil =>
          exfalso
          cases s₂ with
          | terminal a₂ => simp [annotateRHS] at hl
          | nonterminal B₂ => simp [annotateRHS] at hl
        | cons x xs => rfl

/-- Rule finset for the Bar-Hillel intersection grammar `cfgInterDFA`. -/
noncomputable def cfgInterDFARules {T : Type*} {Q : Type} [Fintype Q] [DecidableEq Q]
    (G : ContextFreeGrammar T) (D : DFA T Q) :
    Finset (ContextFreeRule T (Option (Q × G.NT × Q))) := by
  classical
  exact
    ((Finset.univ.filter fun q : Q ↦ q ∈ D.accept).image fun q ↦
        ⟨none, [.nonterminal (some (D.start, G.initial, q))]⟩) ∪
    (G.rules.biUnion fun r ↦
      Finset.univ.biUnion fun p : Q ↦
        Finset.univ.biUnion fun q : Q ↦
          (annotateRHS D p r.output q).toFinset.image fun rhs' ↦
            ⟨some (p, r.input, q), rhs'⟩)

/-- Bar-Hillel intersection grammar of a CFG `G` with a finite DFA `D` (`L(G) ∩ L(D)`). -/
@[expose] noncomputable def cfgInterDFA {T : Type*} {Q : Type} [Fintype Q] [DecidableEq Q]
    (G : ContextFreeGrammar T) (D : DFA T Q) : ContextFreeGrammar T where
  NT := Option (Q × G.NT × Q)
  initial := none
  rules := cfgInterDFARules G D

private theorem mem_cfgInterDFA_rules_iff {T : Type*} {Q : Type} [Fintype Q] [DecidableEq Q]
    (G : ContextFreeGrammar T) (D : DFA T Q) (r' : ContextFreeRule T (Option (Q × G.NT × Q))) :
    r' ∈ (cfgInterDFA G D).rules ↔
      (∃ q ∈ D.accept, r' = ⟨none, [.nonterminal (some (D.start, G.initial, q))]⟩) ∨
      (∃ r ∈ G.rules, ∃ (p q : Q) (rhs' : List (Symbol T (Option (Q × G.NT × Q)))),
        rhs' ∈ annotateRHS D p r.output q ∧ r' = ⟨some (p, r.input, q), rhs'⟩) := by
  classical
  change r' ∈ cfgInterDFARules G D ↔ _
  unfold cfgInterDFARules
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_biUnion, List.mem_toFinset]
  constructor
  · rintro (⟨q, hq, rfl⟩ | ⟨r, hr, p, q, rhs', hmem, rfl⟩)
    · exact Or.inl ⟨q, hq, rfl⟩
    · exact Or.inr ⟨r, hr, p, q, rhs', hmem, rfl⟩
  · rintro (⟨q, hq, rfl⟩ | ⟨r, hr, p, q, rhs', hmem, rfl⟩)
    · exact Or.inl ⟨q, hq, rfl⟩
    · exact Or.inr ⟨r, hr, p, q, rhs', hmem, rfl⟩

section BarHillelAux

universe u

mutual
  private theorem cfgInterDFA_tree_fwd {T : Type u} {Q : Type} [Fintype Q] [DecidableEq Q]
      {G : ContextFreeGrammar T} {D : DFA T Q} :
      {x : Symbol T (Option (Q × G.NT × Q))} → (t : ParseTree (cfgInterDFA G D) x) →
      match x with
      | .terminal a => t.yield = [a] ∧ t.nonregCount = 0
      | .nonterminal none => True
      | .nonterminal (some (p, A, q)) =>
        CFGDeriv G [Symbol.nonterminal A] (t.yield.map Symbol.terminal) t.nonregCount ∧
        D.evalFrom p t.yield = q
    | _, .leaf _ => ⟨rfl, rfl⟩
    | _, .node r' hr' children => by
      have hch_ih := cfgInterDFA_forest_fwd children
      rcases (mem_cfgInterDFA_rules_iff G D r').mp hr' with
        ⟨_, _, rfl⟩ | ⟨r, hr, p₀, q₀, rhs', hmem, rfl⟩
      · trivial
      · rcases hch_ih p₀ q₀ r.output hmem with ⟨hd, hev⟩
        refine ⟨?_, hev⟩
        have hreg_iff : IsRegularRule (⟨some (p₀, r.input, q₀), rhs'⟩ :
            ContextFreeRule T (Option (Q × G.NT × Q))) ↔ IsRegularRule r := by
          rw [isRegularRule_iff, isRegularRule_iff, ← isRightLinearList_eq_true_iff,
            ← isRightLinearList_eq_true_iff]
          exact Iff.of_eq (congrArg (· = true) (isRightLinearList_of_mem_annotateRHS D hmem))
        change CFGDeriv G [Symbol.nonterminal r.input] (children.yield.map Symbol.terminal)
          ((if IsRegularRule (⟨some (p₀, r.input, q₀), rhs'⟩ :
              ContextFreeRule T (Option (Q × G.NT × Q))) then 0 else 1) + children.nonregCount)
        split_ifs with hreg'
        · rw [zero_add]
          exact CFGDeriv.reg hr (hreg_iff.mp hreg') ContextFreeRule.Rewrites.input_output hd
        · rw [Nat.add_comm 1]
          exact CFGDeriv.nonreg hr (fun h ↦ hreg' (hreg_iff.mpr h))
            ContextFreeRule.Rewrites.input_output hd

  private theorem cfgInterDFA_forest_fwd {T : Type u} {Q : Type} [Fintype Q] [DecidableEq Q]
      {G : ContextFreeGrammar T} {D : DFA T Q} :
      {xs : List (Symbol T (Option (Q × G.NT × Q)))} → (f : ParseForest (cfgInterDFA G D) xs) →
      ∀ (p q : Q) (s : List (Symbol T G.NT)),
        xs ∈ annotateRHS D p s q →
        CFGDeriv G s (f.yield.map Symbol.terminal) f.nonregCount ∧ D.evalFrom p f.yield = q
    | [], .nil, p₀, q₀, s, hmem => by
      have hmem' : ([] : List (Symbol T (Option (Q × G.NT × Q)))) ∈ annotateRHS D p₀ s q₀ := hmem
      cases s with
      | nil =>
        dsimp only [annotateRHS] at hmem'
        split_ifs at hmem' with hpq
        · exact ⟨CFGDeriv.refl [], hpq⟩
        · simp at hmem'
      | cons sym _ => cases sym <;> simp [annotateRHS] at hmem'
    | x :: xs, .cons head tail, p₀, q₀, s, hmem => by
      have ih_h := cfgInterDFA_tree_fwd head
      have ih_t := cfgInterDFA_forest_fwd tail
      have hmem' : (x :: xs : List (Symbol T (Option (Q × G.NT × Q)))) ∈
          annotateRHS D p₀ s q₀ := hmem
      cases s with
      | nil =>
        dsimp only [annotateRHS] at hmem'
        split_ifs at hmem' <;> simp at hmem'
      | cons sym rest =>
        cases sym with
        | terminal a =>
          dsimp only [annotateRHS] at hmem'
          rw [List.mem_map] at hmem'
          rcases hmem' with ⟨l, hl, heq⟩
          simp only [List.cons.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          rcases ih_h with ⟨hyh, hch⟩
          rcases ih_t (D.step p₀ a) q₀ rest hl with ⟨hdt, hevt⟩
          refine ⟨?_, ?_⟩
          · simp only [ParseForest.yield, ParseForest.nonregCount, hyh, hch, zero_add,
              List.map_cons, List.singleton_append]
            exact hdt.append_left [Symbol.terminal a]
          · simp only [ParseForest.yield, hyh, List.singleton_append, DFA.evalFrom_cons]
            exact hevt
        | nonterminal B =>
          dsimp only [annotateRHS] at hmem'
          rw [List.mem_flatMap] at hmem'
          rcases hmem' with ⟨r_mid, _, hmem₂⟩
          rw [List.mem_map] at hmem₂
          rcases hmem₂ with ⟨l, hl, heq⟩
          simp only [List.cons.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          rcases ih_h with ⟨hdh, hevh⟩
          rcases ih_t r_mid q₀ rest hl with ⟨hdt, hevt⟩
          refine ⟨?_, ?_⟩
          · simp only [ParseForest.yield, ParseForest.nonregCount, List.map_append]
            exact hdh.append hdt
          · simp only [ParseForest.yield, DFA.evalFrom_of_append, hevh]
            exact hevt
end

mutual
  private theorem cfgInterDFA_tree_back {T : Type u} {Q : Type} [Fintype Q] [DecidableEq Q]
      {G : ContextFreeGrammar T} {D : DFA T Q} :
      {x : Symbol T G.NT} → (t : ParseTree G x) → (p : Q) →
      match x with
      | .terminal _ => True
      | .nonterminal A =>
        CFGDeriv (cfgInterDFA G D) [Symbol.nonterminal (some (p, A, D.evalFrom p t.yield))]
          (t.yield.map Symbol.terminal) t.nonregCount
    | _, .leaf _, _ => trivial
    | _, .node r hr children, p₀ => by
      rcases cfgInterDFA_forest_back children p₀ with ⟨rhs', hmem, hderiv⟩
      have hr' : (⟨some (p₀, r.input, D.evalFrom p₀ children.yield), rhs'⟩ :
          ContextFreeRule T (Option (Q × G.NT × Q))) ∈ (cfgInterDFA G D).rules :=
        (mem_cfgInterDFA_rules_iff G D _).mpr
          (Or.inr ⟨r, hr, p₀, D.evalFrom p₀ children.yield, rhs', hmem, rfl⟩)
      have hreg_iff : IsRegularRule (⟨some (p₀, r.input, D.evalFrom p₀ children.yield), rhs'⟩ :
          ContextFreeRule T (Option (Q × G.NT × Q))) ↔ IsRegularRule r := by
        rw [isRegularRule_iff, isRegularRule_iff, ← isRightLinearList_eq_true_iff,
          ← isRightLinearList_eq_true_iff]
        exact Iff.of_eq (congrArg (· = true) (isRightLinearList_of_mem_annotateRHS D hmem))
      change CFGDeriv (cfgInterDFA G D)
        [Symbol.nonterminal (some (p₀, r.input, D.evalFrom p₀ children.yield))]
        (children.yield.map Symbol.terminal)
        ((if IsRegularRule r then 0 else 1) + children.nonregCount)
      split_ifs with hreg
      · rw [zero_add]
        exact CFGDeriv.reg hr' (hreg_iff.mpr hreg) ContextFreeRule.Rewrites.input_output hderiv
      · rw [Nat.add_comm 1]
        exact CFGDeriv.nonreg hr' (fun h ↦ hreg (hreg_iff.mp h))
          ContextFreeRule.Rewrites.input_output hderiv

  private theorem cfgInterDFA_forest_back {T : Type u} {Q : Type} [Fintype Q] [DecidableEq Q]
      {G : ContextFreeGrammar T} {D : DFA T Q} :
      {xs : List (Symbol T G.NT)} → (f : ParseForest G xs) → (p : Q) →
      ∃ xs' ∈ annotateRHS D p xs (D.evalFrom p f.yield),
        CFGDeriv (cfgInterDFA G D) xs' (f.yield.map Symbol.terminal) f.nonregCount
    | _, .nil, _ => ⟨[], by simp [annotateRHS, ParseForest.yield], CFGDeriv.refl []⟩
    | _, .cons head tail, p₀ => by
      cases head with
      | leaf a =>
        rcases cfgInterDFA_forest_back tail (D.step p₀ a) with ⟨xs', hmem, hdt⟩
        refine ⟨.terminal a :: xs', ?_, ?_⟩
        · simp only [ParseForest.yield, ParseTree.yield, List.singleton_append, DFA.evalFrom_cons,
            annotateRHS, List.mem_map]
          exact ⟨xs', hmem, rfl⟩
        · simp only [ParseForest.yield, ParseTree.yield, ParseForest.nonregCount,
            ParseTree.nonregCount, zero_add, List.singleton_append, List.map_cons]
          exact hdt.append_left [Symbol.terminal a]
      | node r hr ch =>
        have hdh := cfgInterDFA_tree_back (D := D) (.node r hr ch) p₀
        let r_mid := D.evalFrom p₀ ch.yield
        rcases cfgInterDFA_forest_back (D := D) tail r_mid with ⟨xs', hmem, hdt⟩
        refine ⟨.nonterminal (some (p₀, r.input, r_mid)) :: xs', ?_, ?_⟩
        · simp only [ParseForest.yield, ParseTree.yield, DFA.evalFrom_of_append, annotateRHS,
            List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and, List.mem_map]
          exact ⟨r_mid, xs', hmem, rfl⟩
        · simp only [ParseForest.yield, ParseTree.yield, ParseForest.nonregCount, List.map_append]
          exact hdh.append hdt
end

end BarHillelAux

/-- Semantic characterization of `cfgInterDFA` derivations from a triple `(p, A, q)`. -/
theorem cfgInterDFA_deriv_triple_iff {T : Type*} {Q : Type} [Fintype Q] [DecidableEq Q]
    (G : ContextFreeGrammar T) (D : DFA T Q) (p q : Q) (A : G.NT) (w : List T) (k : ℕ) :
    CFGDeriv (cfgInterDFA G D) [Symbol.nonterminal (some (p, A, q))] (w.map Symbol.terminal) k ↔
      CFGDeriv G [Symbol.nonterminal A] (w.map Symbol.terminal) k ∧ D.evalFrom p w = q := by
  constructor
  · intro h
    rcases cfgDeriv_iff_exists_parseTree.mp h with ⟨t, rfl, rfl⟩
    exact cfgInterDFA_tree_fwd t
  · rintro ⟨hd, hev⟩
    rcases cfgDeriv_iff_exists_parseTree.mp hd with ⟨t, rfl, rfl⟩
    rw [← hev]
    exact cfgInterDFA_tree_back t p

/-- Bar-Hillel intersection preserves both `G.language ∩ D.accepts` and `CFGDeriv` count `k`. -/
theorem cfgInterDFA_deriv_iff {T : Type*} {Q : Type} [Fintype Q] [DecidableEq Q]
    (G : ContextFreeGrammar T) (D : DFA T Q) (w : List T) (k : ℕ) :
    CFGDeriv (cfgInterDFA G D) [Symbol.nonterminal (cfgInterDFA G D).initial]
        (w.map Symbol.terminal) k ↔
      CFGDeriv G [Symbol.nonterminal G.initial] (w.map Symbol.terminal) k ∧ w ∈ D.accepts := by
  constructor
  · intro h
    rcases h.nonterminal_inv with ⟨hbad, _⟩ | ⟨r', hr', hin, ⟨_, hd⟩ | ⟨hnr, _, _, _⟩⟩
    · cases w <;> simp [cfgInterDFA] at hbad
    · rcases (mem_cfgInterDFA_rules_iff G D r').mp hr' with ⟨qf, hqf, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
      · rcases (cfgInterDFA_deriv_triple_iff G D D.start qf G.initial w k).mp hd with ⟨hdG, hev⟩
        exact ⟨hdG, by simpa [DFA.mem_accepts, DFA.eval, hev] using hqf⟩
      · simp [cfgInterDFA] at hin
    · rcases (mem_cfgInterDFA_rules_iff G D r').mp hr' with ⟨qf, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
      · exfalso; exact hnr (Or.inr ⟨[], some (D.start, G.initial, qf), rfl⟩)
      · simp [cfgInterDFA] at hin
  · rintro ⟨hdG, hacc⟩
    rw [DFA.mem_accepts, DFA.eval] at hacc
    have hr' : (⟨none, [.nonterminal (some (D.start, G.initial, D.evalFrom D.start w))]⟩ :
        ContextFreeRule T (Option (Q × G.NT × Q))) ∈ (cfgInterDFA G D).rules :=
      (mem_cfgInterDFA_rules_iff G D _).mpr (Or.inl ⟨D.evalFrom D.start w, hacc, rfl⟩)
    have hreg : IsRegularRule (⟨none,
        [.nonterminal (some (D.start, G.initial, D.evalFrom D.start w))]⟩ :
        ContextFreeRule T (Option (Q × G.NT × Q))) :=
      Or.inr ⟨[], some (D.start, G.initial, D.evalFrom D.start w), rfl⟩
    exact CFGDeriv.reg hr' hreg ContextFreeRule.Rewrites.input_output
      ((cfgInterDFA_deriv_triple_iff G D D.start (D.evalFrom D.start w) G.initial w k).mpr
        ⟨hdG, rfl⟩)

/-- Bar-Hillel intersection accepts `G.language ⊓ D.accepts`. -/
theorem cfgInterDFA_language {T : Type*} {Q : Type} [Fintype Q] [DecidableEq Q]
    (G : ContextFreeGrammar T) (D : DFA T Q) :
    (cfgInterDFA G D).language = G.language ⊓ D.accepts := by
  ext w
  constructor
  · intro h
    rw [ContextFreeGrammar.mem_language_iff, derives_iff_exists_cfgDeriv] at h
    rcases h with ⟨k, hk⟩
    rcases (cfgInterDFA_deriv_iff G D w k).mp hk with ⟨hd, hacc⟩
    exact ⟨derives_iff_exists_cfgDeriv.mpr ⟨k, hd⟩, hacc⟩
  · rintro ⟨hG, hacc⟩
    rcases derives_iff_exists_cfgDeriv.mp hG with ⟨k, hd⟩
    exact derives_iff_exists_cfgDeriv.mpr ⟨k, (cfgInterDFA_deriv_iff G D w k).mpr ⟨hd, hacc⟩⟩

/-- Bar-Hillel intersection preserves `dnregWord` on every word in `G.language ⊓ D.accepts`. -/
theorem cfgInterDFA_dnregWord {T : Type*} {Q : Type} [Fintype Q] [DecidableEq Q]
    (G : ContextFreeGrammar T) (D : DFA T Q) {w : List T}
    (hw : w ∈ G.language ⊓ D.accepts) :
    dnregWord (cfgInterDFA G D) w = dnregWord G w := by
  have hmemI : w ∈ (cfgInterDFA G D).language := by rw [cfgInterDFA_language]; exact hw
  have h1 : dnregWord (cfgInterDFA G D) w ≤ dnregWord G w :=
    dnregWord_le_of_deriv _
      ((cfgInterDFA_deriv_iff G D w _).mpr ⟨exists_deriv_dnregWord G hw.1, hw.2⟩)
  have h2 : dnregWord G w ≤ dnregWord (cfgInterDFA G D) w :=
    dnregWord_le_of_deriv _ ((cfgInterDFA_deriv_iff G D w _).mp (exists_deriv_dnregWord _ hmemI)).1
  exact le_antisymm h1 h2

end Papers.arxiv_2309_02749
