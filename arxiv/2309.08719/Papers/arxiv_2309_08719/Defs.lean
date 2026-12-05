module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomáš Kožár, Zbyněk Křivka, Alexander
   Meduna, "Final Sentential Forms", arXiv:2309.08719, https://arxiv.org/abs/2309.08719, DOI:
   https://doi.org/10.4204/EPTCS.388.6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Computability.DFA
public import Mathlib.Computability.RE
public import Mathlib.Logic.Relation

import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Palindrome

/-!
# Final Sentential Forms — Core Definitions and Grammar Hierarchy

This module defines the fundamental formal-language objects of Kožár, Křivka, and Meduna,
*"Final Sentential Forms"* (`arXiv:2309.08719`, Section 2):

## Main definitions

* `Papers.arxiv_2309_08719.weakId`, `weakIdT`, `weakIdNonW`: weak identity projections.
* `Papers.arxiv_2309_08719.IsPropagating`, `IsLinear`, `IsMinimalLinear`,
  `IsPalindromialGrammar`: structural restrictions on Mathlib's `ContextFreeGrammar`.
* `Papers.arxiv_2309_08719.IsLinearLang`, `IsPalindromial`, `IsRecursivelyEnumerable`:
  the language families $\mathbf{LIN}$, $\mathbf{PAL}$, and $\mathbf{RE}$.
* `Papers.arxiv_2309_08719.finalSententialForms`, `finalizedLanguage`, `IsCFReg`, `IsCFPal`:
  final sentential forms $\phi(G, F)$, finalized languages $L(G, F)$, and the families
  $\mathbf{CF_{REG}}$ and $\mathbf{CF_{PAL}}$.
* `Papers.arxiv_2309_08719.Ternary`, `centerPalindromeGrammar`, `centerPalindromeLang`,
  `evenPalindromeLang`: the constant palindrome languages $\{w\#w^R \mid w \in \{0,1\}^*\}$
  and $\{ww^R \mid w \in \{0,1\}^*\}$.
* `Papers.arxiv_2309_08719.QueueRule`, `LeftExtendedQueueGrammar`, `QueueGrammar`:
  queue grammars and left-extended queue grammars with their derivation relations and languages.

## Main results

* `Papers.arxiv_2309_08719.isPalindromial_iff`: exact structural characterization of
  palindromial languages.
* `Papers.arxiv_2309_08719.disjoint_isRegular_isPalindromial`: $\mathbf{REG} \cap \mathbf{PAL}
  = \emptyset$ (`main.tex:146`).
* `Papers.arxiv_2309_08719.isRegular_union_isPalindromial_ssubset_isLinear`:
  $\mathbf{REG} \cup \mathbf{PAL} \subsetneq \mathbf{LIN}$ over nontrivial finite alphabets
  (`main.tex:146`).
-/

public section

namespace Papers.arxiv_2309_08719

open Language

/-! ### Weak identities -/

section WeakIdentity

variable {α T N : Type*}

/-- The weak identity $\weakid{W} : V^* \to W^*$, keeping symbols in `W` and erasing symbols
outside `W`. -/
noncomputable def weakId (W : Set α) : List α → List W
  | [] => []
  | a :: xs =>
    let := Classical.decPred (· ∈ W)
    if h : a ∈ W then ⟨a, h⟩ :: weakId W xs else weakId W xs

@[simp]
theorem weakId_nil (W : Set α) : weakId W [] = [] := by rfl

theorem weakId_cons_of_mem {W : Set α} {a : α} (ha : a ∈ W) (xs : List α) :
    weakId W (a :: xs) = ⟨a, ha⟩ :: weakId W xs := by
  classical
  simp [weakId, ha]

theorem weakId_cons_of_notMem {W : Set α} {a : α} (ha : a ∉ W) (xs : List α) :
    weakId W (a :: xs) = weakId W xs := by
  classical
  simp [weakId, ha]

@[simp]
theorem weakId_append (W : Set α) (xs ys : List α) :
    weakId W (xs ++ ys) = weakId W xs ++ weakId W ys := by
  classical
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases h : a ∈ W
    · simp [weakId_cons_of_mem h, ih]
    · simp [weakId_cons_of_notMem h, ih]

theorem weakId_eq_nil_iff {W : Set α} {xs : List α} :
    weakId W xs = [] ↔ ∀ a ∈ xs, a ∉ W := by
  classical
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases h : a ∈ W
    · simp [weakId_cons_of_mem h, h]
    · simp [weakId_cons_of_notMem h, h, ih]

/-- The terminal projection $\weakid{T} : (T \sqcup N)^* \to T^*$, keeping terminals and erasing
all nonterminals. -/
def weakIdT : List (Symbol T N) → List T
  | [] => []
  | .terminal t :: xs => t :: weakIdT xs
  | .nonterminal _ :: xs => weakIdT xs

@[simp]
theorem weakIdT_nil : weakIdT ([] : List (Symbol T N)) = [] := by rfl

@[simp]
theorem weakIdT_cons_terminal (t : T) (xs : List (Symbol T N)) :
    weakIdT (.terminal t :: xs) = t :: weakIdT xs := by rfl

@[simp]
theorem weakIdT_cons_nonterminal (A : N) (xs : List (Symbol T N)) :
    weakIdT (.nonterminal A :: xs) = weakIdT xs := by rfl

@[simp]
theorem weakIdT_append (xs ys : List (Symbol T N)) :
    weakIdT (xs ++ ys) = weakIdT xs ++ weakIdT ys := by
  induction xs with
  | nil => simp
  | cons s xs ih => cases s <;> simp [ih]

@[simp]
theorem weakIdT_map_terminal (w : List T) :
    weakIdT (w.map (Symbol.terminal (N := N))) = w := by
  induction w with
  | nil => simp
  | cons t w ih => simp [ih]

@[simp]
theorem weakIdT_map_nonterminal (w : List N) :
    weakIdT (w.map (Symbol.nonterminal (T := T))) = [] := by
  induction w with
  | nil => simp
  | cons A w ih => simp [ih]

/-- The weak identity $\weakid{N - W}$, retaining nonterminals outside `W`. -/
noncomputable def weakIdNonW (W : Set (Symbol T N)) : List (Symbol T N) → List N
  | [] => []
  | .terminal _ :: xs => weakIdNonW W xs
  | .nonterminal A :: xs =>
    let := Classical.decPred (· ∈ W)
    if Symbol.nonterminal A ∈ W then weakIdNonW W xs else A :: weakIdNonW W xs

@[simp]
theorem weakIdNonW_nil (W : Set (Symbol T N)) : weakIdNonW W [] = [] := by rfl

@[simp]
theorem weakIdNonW_cons_terminal (W : Set (Symbol T N)) (t : T) (xs : List (Symbol T N)) :
    weakIdNonW W (.terminal t :: xs) = weakIdNonW W xs := by rfl

theorem weakIdNonW_cons_nonterminal_of_mem {W : Set (Symbol T N)} {A : N}
    (h : Symbol.nonterminal A ∈ W) (xs : List (Symbol T N)) :
    weakIdNonW W (.nonterminal A :: xs) = weakIdNonW W xs := by
  classical
  simp [weakIdNonW, h]

theorem weakIdNonW_cons_nonterminal_of_notMem {W : Set (Symbol T N)} {A : N}
    (h : Symbol.nonterminal A ∉ W) (xs : List (Symbol T N)) :
    weakIdNonW W (.nonterminal A :: xs) = A :: weakIdNonW W xs := by
  classical
  simp [weakIdNonW, h]

@[simp]
theorem weakIdNonW_append (W : Set (Symbol T N)) (xs ys : List (Symbol T N)) :
    weakIdNonW W (xs ++ ys) = weakIdNonW W xs ++ weakIdNonW W ys := by
  classical
  induction xs with
  | nil => simp
  | cons s xs ih =>
    cases s with
    | terminal t => simp [ih]
    | nonterminal A =>
      by_cases h : Symbol.nonterminal A ∈ W
      · simp [weakIdNonW_cons_nonterminal_of_mem h, ih]
      · simp [weakIdNonW_cons_nonterminal_of_notMem h, ih]

theorem weakIdNonW_eq_nil_iff {W : Set (Symbol T N)} {xs : List (Symbol T N)} :
    weakIdNonW W xs = [] ↔ ∀ A : N, Symbol.nonterminal A ∈ xs → Symbol.nonterminal A ∈ W := by
  classical
  induction xs with
  | nil => simp
  | cons s xs ih =>
    cases s with
    | terminal t => simp [ih]
    | nonterminal A =>
      by_cases h : Symbol.nonterminal A ∈ W
      · simp [weakIdNonW_cons_nonterminal_of_mem h, h, ih]
      · simp [weakIdNonW_cons_nonterminal_of_notMem h, h]

theorem exists_map_terminal_of_forall_not_nonterminal {xs : List (Symbol T N)}
    (h : ∀ A : N, Symbol.nonterminal A ∉ xs) :
    xs = (weakIdT xs).map Symbol.terminal := by
  induction xs with
  | nil => simp
  | cons s xs ih =>
    cases s with
    | terminal t =>
      simp only [weakIdT_cons_terminal, List.map_cons, List.cons.injEq, true_and]
      exact ih (fun A hA => h A (List.mem_cons_of_mem _ hA))
    | nonterminal A => exact absurd List.mem_cons_self (h A)

end WeakIdentity

/-! ### Grammar restrictions and language families -/

section Grammars

variable {T N : Type*}

/-- Number of nonterminal occurrences in a sentential form. -/
def nonterminalCount (w : List (Symbol T N)) : ℕ :=
  w.countP fun
    | .nonterminal _ => true
    | .terminal _ => false

@[simp]
theorem nonterminalCount_nil : nonterminalCount ([] : List (Symbol T N)) = 0 := by rfl

@[simp]
theorem nonterminalCount_cons_terminal (t : T) (w : List (Symbol T N)) :
    nonterminalCount (.terminal t :: w) = nonterminalCount w := by
  simp [nonterminalCount]

@[simp]
theorem nonterminalCount_cons_nonterminal (A : N) (w : List (Symbol T N)) :
    nonterminalCount (.nonterminal A :: w) = nonterminalCount w + 1 := by
  simp [nonterminalCount]

@[simp]
theorem nonterminalCount_append (u v : List (Symbol T N)) :
    nonterminalCount (u ++ v) = nonterminalCount u + nonterminalCount v := by
  simp [nonterminalCount]

@[simp]
theorem nonterminalCount_map_terminal (w : List T) :
    nonterminalCount (w.map (Symbol.terminal (N := N))) = 0 := by
  induction w with
  | nil => simp
  | cons t w ih => simp [ih]

@[simp]
theorem nonterminalCount_replicate_terminal (n : ℕ) (t : T) :
    nonterminalCount (List.replicate n (Symbol.terminal (N := N) t)) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]

theorem nonterminalCount_eq_zero_iff {w : List (Symbol T N)} :
    nonterminalCount w = 0 ↔ ∃ u : List T, w = u.map Symbol.terminal := by
  induction w with
  | nil => exact ⟨fun _ => ⟨[], rfl⟩, fun _ => by simp⟩
  | cons s w ih =>
    cases s with
    | terminal t =>
      simp only [nonterminalCount_cons_terminal, ih]
      constructor
      · rintro ⟨u, rfl⟩; exact ⟨t :: u, rfl⟩
      · rintro ⟨_ | ⟨t', u⟩, h⟩
        · cases h
        · cases h; exact ⟨u, rfl⟩
    | nonterminal A =>
      simp only [nonterminalCount_cons_nonterminal, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        false_iff]
      rintro ⟨u, hu⟩
      cases u <;> cases hu

/-- A CFG is *propagating* (non-erasing) if no rule has the empty right-hand side. -/
def IsPropagating (g : ContextFreeGrammar T) : Prop :=
  ∀ r ∈ g.rules, r.output ≠ []

theorem isPropagating_iff {g : ContextFreeGrammar T} :
    IsPropagating g ↔ ∀ r ∈ g.rules, r.output ≠ [] := by rfl

/-- A CFG is *linear* if every rule right-hand side contains at most one nonterminal. -/
def IsLinear (g : ContextFreeGrammar T) : Prop :=
  ∀ r ∈ g.rules, nonterminalCount r.output ≤ 1

theorem isLinear_iff {g : ContextFreeGrammar T} :
    IsLinear g ↔ ∀ r ∈ g.rules, nonterminalCount r.output ≤ 1 := by rfl

/-- A linear CFG is *minimal* (Salomaa 1973; `main.tex:134`) if $N = \{S\}$ and there is a unique
terminating rule $S \to \#$ with $\# \in T$ not occurring in any other rule. -/
def IsMinimalLinear (g : ContextFreeGrammar T) : Prop :=
  IsLinear g ∧ (∀ A : g.NT, A = g.initial) ∧
    ∃ hash : T,
      ⟨g.initial, [.terminal hash]⟩ ∈ g.rules ∧
      (∀ r ∈ g.rules, nonterminalCount r.output = 0 → r = ⟨g.initial, [.terminal hash]⟩) ∧
      (∀ r ∈ g.rules, r ≠ ⟨g.initial, [.terminal hash]⟩ → Symbol.terminal hash ∉ r.output)

/-- A minimal linear CFG is *palindromial* (`main.tex:134`) if `g.rules.card ≥ 2` and every
non-terminating rule has the form $S \to a S a$ for some $a \in T$. -/
def IsPalindromialGrammar (g : ContextFreeGrammar T) : Prop :=
  IsMinimalLinear g ∧ 2 ≤ g.rules.card ∧
    ∀ r ∈ g.rules, nonterminalCount r.output = 1 →
      ∃ a : T, r.output = [.terminal a, .nonterminal g.initial, .terminal a]

/-- The family $\mathbf{LIN}$ of linear languages. -/
def IsLinearLang (L : Language T) : Prop :=
  ∃ g : ContextFreeGrammar T, IsLinear g ∧ g.language = L

/-- The family $\mathbf{PAL}$ of palindromial languages. -/
def IsPalindromial (L : Language T) : Prop :=
  ∃ g : ContextFreeGrammar T, IsPalindromialGrammar g ∧ g.language = L

/-- The family $\mathbf{RE}$ of recursively enumerable languages over a primcodable alphabet. -/
def IsRecursivelyEnumerable [Primcodable T] (L : Language T) : Prop :=
  REPred (· ∈ L)

theorem isRecursivelyEnumerable_iff [Primcodable T] {L : Language T} :
    IsRecursivelyEnumerable L ↔ REPred (· ∈ L) := by rfl

/-- The set $\phi(G, F)$ of sentential forms of `g` finalized by `F` over `W ⊆ V`
(`main.tex:140`). -/
def finalSententialForms (g : ContextFreeGrammar T) (W : Set (Symbol T g.NT))
    (F : Language W) : Set (List (Symbol T g.NT)) :=
  {x | g.Generates x ∧ weakId W x ∈ F}

/-- The language $L(G, F)$ of `g` finalized by `F` over `W ⊆ V` (`main.tex:141`). -/
def finalizedLanguage (g : ContextFreeGrammar T) (W : Set (Symbol T g.NT))
    (F : Language W) : Language T :=
  {w | ∃ y ∈ finalSententialForms g W F, weakIdNonW W y = [] ∧ weakIdT y = w}

theorem mem_finalSententialForms_iff {g : ContextFreeGrammar T} {W : Set (Symbol T g.NT)}
    {F : Language W} {x : List (Symbol T g.NT)} :
    x ∈ finalSententialForms g W F ↔ g.Generates x ∧ weakId W x ∈ F := by rfl

theorem mem_finalizedLanguage_iff {g : ContextFreeGrammar T} {W : Set (Symbol T g.NT)}
    {F : Language W} {w : List T} :
    w ∈ finalizedLanguage g W F ↔
      ∃ y, g.Generates y ∧ weakId W y ∈ F ∧ weakIdNonW W y = [] ∧ weakIdT y = w := by
  change (∃ y ∈ finalSententialForms g W F, weakIdNonW W y = [] ∧ weakIdT y = w) ↔ _
  simp only [mem_finalSententialForms_iff, and_assoc]

/-- The family $\mathbf{CF_{REG}}$ of languages of CFGs finalized by regular languages
(`main.tex:152`). -/
def IsCFReg (L : Language T) : Prop :=
  ∃ (g : ContextFreeGrammar T) (W : Set (Symbol T g.NT)) (F : Language W),
    F.IsRegular ∧ finalizedLanguage g W F = L

theorem isCFReg_iff {L : Language T} :
    IsCFReg L ↔
      ∃ (g : ContextFreeGrammar T) (W : Set (Symbol T g.NT)) (F : Language W),
        F.IsRegular ∧ finalizedLanguage g W F = L := by rfl

/-- The family $\mathbf{CF_{PAL}}$ of languages of CFGs finalized by palindromial languages
(`main.tex:151`). -/
def IsCFPal (L : Language T) : Prop :=
  ∃ (g : ContextFreeGrammar T) (W : Set (Symbol T g.NT)) (F : Language W),
    IsPalindromial F ∧ finalizedLanguage g W F = L

theorem isCFPal_iff {L : Language T} :
    IsCFPal L ↔
      ∃ (g : ContextFreeGrammar T) (W : Set (Symbol T g.NT)) (F : Language W),
        IsPalindromial F ∧ finalizedLanguage g W F = L := by rfl

end Grammars

/-! ### Palindromial languages and the constant languages $\{w\#w^R\}$ and $\{ww^R\}$ -/

/-- The 3-symbol alphabet $\{0, 1, \#\}$ used for $\{w\#w^R \mid w \in \{0, 1\}^*\}$. -/
inductive Ternary : Type
  /-- The binary digit `0`. -/
  | zero
  /-- The binary digit `1`. -/
  | one
  /-- The central separator `#`. -/
  | hash
deriving DecidableEq

/-- Equivalence between `Ternary` and `Fin 3`. -/
def Ternary.equivFin : Ternary ≃ Fin 3 where
  toFun
    | .zero => 0
    | .one => 1
    | .hash => 2
  invFun
    | ⟨0, _⟩ => .zero
    | ⟨1, _⟩ => .one
    | ⟨2, _⟩ => .hash
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨n, hn⟩
    match n, hn with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl

instance instFintypeTernary : Fintype Ternary :=
  Fintype.ofEquiv (Fin 3) Ternary.equivFin.symm

/-- Embedding of `Bool` into `Ternary` (`false ↦ 0`, `true ↦ 1`). -/
def Ternary.ofBool : Bool → Ternary
  | false => .zero
  | true => .one

@[simp]
theorem Ternary.ofBool_false : Ternary.ofBool false = .zero := by rfl

@[simp]
theorem Ternary.ofBool_true : Ternary.ofBool true = .one := by rfl

theorem Ternary.ofBool_injective : Function.Injective Ternary.ofBool := by
  intro a b h
  cases a <;> cases b <;> simp [Ternary.ofBool] at h ⊢

@[simp]
theorem Ternary.ofBool_ne_hash (b : Bool) : Ternary.ofBool b ≠ .hash := by
  cases b <;> simp [Ternary.ofBool]

/-- The center-marked binary palindrome language $\{w\#w^R \mid w \in \{0, 1\}^*\}$. -/
def centerPalindromeLang : Language Ternary :=
  {x | ∃ w : List Bool, x = w.map Ternary.ofBool ++ [.hash] ++ (w.map Ternary.ofBool).reverse}

theorem mem_centerPalindromeLang_iff {x : List Ternary} :
    x ∈ centerPalindromeLang ↔
      ∃ w : List Bool, x = w.map Ternary.ofBool ++ [.hash] ++ (w.map Ternary.ofBool).reverse := by
  rfl

/-- The purely binary even-palindrome language $\{ww^R \mid w \in \{0, 1\}^*\}$. -/
def evenPalindromeLang : Language Bool :=
  {x | ∃ w : List Bool, x = w ++ w.reverse}

theorem mem_evenPalindromeLang_iff {x : List Bool} :
    x ∈ evenPalindromeLang ↔ ∃ w : List Bool, x = w ++ w.reverse := by rfl

/-- The palindromial grammar $H = (\{S, 0, 1, \#\}, \{0, 1, \#\},
\{S \to 0S0, S \to 1S1, S \to \#\}, S)$ from `main.tex:134`. -/
@[expose] def centerPalindromeGrammar : ContextFreeGrammar Ternary where
  NT := Unit
  initial := ()
  rules :=
    { ⟨(), [.terminal .zero, .nonterminal (), .terminal .zero]⟩,
      ⟨(), [.terminal .one, .nonterminal (), .terminal .one]⟩,
      ⟨(), [.terminal .hash]⟩ }

/-- Generalized center-marked palindrome language $\{w\#w^R \mid w \in S^*\}$ over `T`. -/
def palLangOf {T : Type*} (hash : T) (S : Finset T) : Language T :=
  {w | ∃ u : List T, (∀ a ∈ u, a ∈ S) ∧ w = u ++ [hash] ++ u.reverse}

theorem mem_palLangOf_iff {T : Type*} {hash : T} {S : Finset T} {w : List T} :
    w ∈ palLangOf hash S ↔ ∃ u : List T, (∀ a ∈ u, a ∈ S) ∧ w = u ++ [hash] ++ u.reverse := by
  rfl

private theorem palGrammar_derives_iff {T : Type*} {g : ContextFreeGrammar T} {hash : T}
    (hmin : IsMinimalLinear g) (hpal : IsPalindromialGrammar g)
    (hrhash : ⟨g.initial, [.terminal hash]⟩ ∈ g.rules)
    (huniq : ∀ r ∈ g.rules, nonterminalCount r.output = 0 →
      r = ⟨g.initial, [.terminal hash]⟩) :
    let S : Set T :=
      {a | ⟨g.initial, [.terminal a, .nonterminal g.initial, .terminal a]⟩ ∈ g.rules}
    ∀ s : List (Symbol T g.NT),
      g.Derives [.nonterminal g.initial] s ↔
        ∃ u : List T, (∀ a ∈ u, a ∈ S) ∧
          (s = u.map .terminal ++ [.nonterminal g.initial] ++ u.reverse.map .terminal ∨
           s = u.map .terminal ++ [.terminal hash] ++ u.reverse.map .terminal) := by
  intro S s
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], by simp, Or.inl (by simp)⟩
    | tail _ hprod ih =>
      rcases ih with ⟨u, hu, rfl | rfl⟩
      · rcases hprod with ⟨r, hr, hrw⟩
        rcases hrw.exists_parts with ⟨p, q, hpq, rfl⟩
        have hpq' : p = u.map .terminal ∧ r.input = g.initial ∧ q = u.reverse.map .terminal := by
          have hA : r.input = g.initial := hmin.2.1 r.input
          have h1 : nonterminalCount (p ++ [.nonterminal r.input] ++ q) = 1 := by
            rw [← hpq, nonterminalCount_append, nonterminalCount_append,
              nonterminalCount_map_terminal, nonterminalCount_map_terminal]
            simp
          have hp0 : nonterminalCount p = 0 := by
            simp only [nonterminalCount_append, nonterminalCount_cons_nonterminal,
              nonterminalCount_nil] at h1
            omega
          have hq0 : nonterminalCount q = 0 := by
            simp only [nonterminalCount_append, nonterminalCount_cons_nonterminal,
              nonterminalCount_nil] at h1
            omega
          rcases nonterminalCount_eq_zero_iff.mp hp0 with ⟨pu, rfl⟩
          rcases nonterminalCount_eq_zero_iff.mp hq0 with ⟨qu, rfl⟩
          have hlen : pu.length = u.length := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hidx := congrArg (fun l => l[pu.length]?) hpq
              have hL : (u.map (Symbol.terminal (N := g.NT)) ++ [.nonterminal g.initial] ++
                  u.reverse.map .terminal)[pu.length]? = some (.terminal (u[pu.length]'hlt)) := by
                rw [List.append_assoc, List.getElem?_append_left (by simp [hlt])]
                simp [hlt]
              have hR : (pu.map (Symbol.terminal (N := g.NT)) ++ [.nonterminal r.input] ++
                  qu.map .terminal)[pu.length]? = some (.nonterminal r.input) := by
                rw [List.append_assoc, List.getElem?_append_right (by simp)]
                simp
              rw [hL, hR] at hidx
              simp at hidx
            · have hidx := congrArg (fun l => l[u.length]?) hpq
              have hL : (u.map (Symbol.terminal (N := g.NT)) ++ [.nonterminal g.initial] ++
                  u.reverse.map .terminal)[u.length]? = some (.nonterminal g.initial) := by
                rw [List.append_assoc, List.getElem?_append_right (by simp)]
                simp
              have hR : (pu.map (Symbol.terminal (N := g.NT)) ++ [.nonterminal r.input] ++
                  qu.map .terminal)[u.length]? = some (.terminal (pu[u.length]'hgt)) := by
                rw [List.append_assoc, List.getElem?_append_left (by simp [hgt])]
                simp [hgt]
              rw [hL, hR] at hidx
              simp at hidx
          have hp_eq : pu.map (Symbol.terminal (N := g.NT)) = u.map .terminal := by
            have h1 := congrArg (List.take pu.length) hpq
            rw [List.append_assoc, List.append_assoc,
              List.take_append_of_le_length (by simp [hlen]),
              List.take_append_of_le_length (by simp),
              List.take_of_length_le (by simp [hlen]),
              List.take_of_length_le (by simp)] at h1
            exact h1.symm
          have hrest : ([Symbol.nonterminal r.input] : List (Symbol T g.NT)) ++ qu.map .terminal =
              [Symbol.nonterminal r.input] ++ u.reverse.map .terminal := by
            rw [hp_eq, hA, List.append_assoc, List.append_assoc] at hpq
            have hcancel := (List.append_cancel_left hpq).symm
            simpa [hA] using hcancel
          exact ⟨hp_eq, hA, List.append_cancel_left hrest⟩
        rcases hpq' with ⟨rfl, hrin, rfl⟩
        have hcnt : nonterminalCount r.output ≤ 1 := hmin.1 r hr
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcnt with h0 | h1
        · have hr_eq := huniq r hr h0
          rw [hr_eq]
          exact ⟨u, hu, Or.inr (by simp)⟩
        · rcases hpal.2.2 r hr h1 with ⟨a, hout⟩
          have ha_mem : a ∈ S := by
            have hr_eq : r = ⟨g.initial, [.terminal a, .nonterminal g.initial, .terminal a]⟩ := by
              cases r; simp only [ContextFreeRule.mk.injEq] at *; exact ⟨hrin, hout⟩
            simpa [S, hr_eq] using hr
          refine ⟨u ++ [a], ?_, Or.inl ?_⟩
          · intro b hb
            rcases List.mem_append.mp hb with hb | hb
            · exact hu b hb
            · simp only [List.mem_singleton] at hb; exact hb ▸ ha_mem
          · rw [hout]
            simp [List.reverse_append, List.map_append, List.append_assoc]
      · rcases hprod with ⟨r, hr, hrw⟩
        have hmem := hrw.nonterminal_input_mem
        simp only [List.mem_append, List.mem_map, List.mem_singleton, reduceCtorEq, and_false,
          exists_false, or_self] at hmem
  · rintro ⟨u, hu, rfl | rfl⟩
    · induction u with
      | nil => simpa using ContextFreeGrammar.Derives.refl _
      | cons a u ih =>
        have ha : a ∈ S := hu a List.mem_cons_self
        have hu' : ∀ b ∈ u, b ∈ S := fun b hb => hu b (List.mem_cons_of_mem _ hb)
        have hstep : g.Produces [.nonterminal g.initial]
            [.terminal a, .nonterminal g.initial, .terminal a] :=
          ⟨⟨g.initial, [.terminal a, .nonterminal g.initial, .terminal a]⟩, ha,
            ContextFreeRule.Rewrites.input_output⟩
        have hrest := ((ih hu').append_left [.terminal a]).append_right [.terminal a]
        refine hstep.trans_derives ?_
        simpa [List.reverse_cons, List.map_append, List.append_assoc] using hrest
    · have hbase : g.Derives [.nonterminal g.initial]
          (u.map .terminal ++ [.nonterminal g.initial] ++ u.reverse.map .terminal) := by
        clear huniq
        induction u with
        | nil => simpa using ContextFreeGrammar.Derives.refl _
        | cons a u ih =>
          have ha : a ∈ S := hu a List.mem_cons_self
          have hu' : ∀ b ∈ u, b ∈ S := fun b hb => hu b (List.mem_cons_of_mem _ hb)
          have hstep : g.Produces [.nonterminal g.initial]
              [.terminal a, .nonterminal g.initial, .terminal a] :=
            ⟨⟨g.initial, [.terminal a, .nonterminal g.initial, .terminal a]⟩, ha,
              ContextFreeRule.Rewrites.input_output⟩
          have hrest := ((ih hu').append_left [.terminal a]).append_right [.terminal a]
          refine hstep.trans_derives ?_
          simpa [List.reverse_cons, List.map_append, List.append_assoc] using hrest
      have hterm : g.Produces [.nonterminal g.initial] [.terminal hash] :=
        ⟨⟨g.initial, [.terminal hash]⟩, hrhash, ContextFreeRule.Rewrites.input_output⟩
      exact hbase.trans_produces ((hterm.append_left _).append_right _)

/-- A language is palindromial (`main.tex:134`) if and only if it has the form
$\{w\#w^R \mid w \in S^*\}$ for a nonempty finite subalphabet $S$ not containing $\#$. -/
theorem isPalindromial_iff {T : Type*} {L : Language T} :
    IsPalindromial L ↔
      ∃ (hash : T) (S : Finset T), S.Nonempty ∧ hash ∉ S ∧ L = palLangOf hash S := by
  classical
  constructor
  · rintro ⟨g, hpal, rfl⟩
    have hmin := hpal.1
    rcases hmin.2.2 with ⟨hash, hrhash, huniq, hnhash⟩
    let S : Finset T := g.rules.biUnion fun r =>
      match r.output with
      | [.terminal a, .nonterminal _, .terminal _] => {a}
      | _ => ∅
    have hmemS : ∀ a : T, a ∈ S ↔
        ⟨g.initial, [.terminal a, .nonterminal g.initial, .terminal a]⟩ ∈ g.rules := by
      intro a
      simp only [S, Finset.mem_biUnion]
      constructor
      · rintro ⟨r, hr, ha⟩
        have hcnt : nonterminalCount r.output ≤ 1 := hmin.1 r hr
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcnt with h0 | h1
        · rw [huniq r hr h0] at ha; simp at ha
        · rcases hpal.2.2 r hr h1 with ⟨b, hout⟩
          rw [hout] at ha
          simp only [Finset.mem_singleton] at ha
          subst ha
          have hr_eq : r = ⟨g.initial, [.terminal a, .nonterminal g.initial, .terminal a]⟩ := by
            cases r; exact ContextFreeRule.mk.injEq .. |>.mpr ⟨hmin.2.1 _, hout⟩
          exact hr_eq ▸ hr
      · intro hr
        exact ⟨⟨g.initial, [.terminal a, .nonterminal g.initial, .terminal a]⟩, hr, by simp⟩
    have hS_ne : S.Nonempty := by
      have hcard : 1 < g.rules.card := by have := hpal.2.1; omega
      obtain ⟨r, hr, hne⟩ := Finset.exists_mem_ne hcard ⟨g.initial, [.terminal hash]⟩
      have hcnt : nonterminalCount r.output = 1 := by
        have hle := hmin.1 r hr
        by_contra h1
        have h0 : nonterminalCount r.output = 0 := by omega
        exact hne (huniq r hr h0)
      rcases hpal.2.2 r hr hcnt with ⟨a, hout⟩
      refine ⟨a, (hmemS a).mpr ?_⟩
      have hr_eq : r = ⟨g.initial, [.terminal a, .nonterminal g.initial, .terminal a]⟩ := by
        cases r; exact ContextFreeRule.mk.injEq .. |>.mpr ⟨hmin.2.1 _, hout⟩
      exact hr_eq ▸ hr
    have hhash_nmem : hash ∉ S := by
      intro hmem
      have hr := (hmemS hash).mp hmem
      have hne : (⟨g.initial, [.terminal hash, .nonterminal g.initial, .terminal hash]⟩ :
          ContextFreeRule T g.NT) ≠ ⟨g.initial, [.terminal hash]⟩ := by
        intro heq; simp at heq
      exact hnhash _ hr hne (by simp)
    refine ⟨hash, S, hS_ne, hhash_nmem, ?_⟩
    ext w
    rw [ContextFreeGrammar.mem_language_iff,
      palGrammar_derives_iff hmin hpal hrhash huniq]
    simp only [palLangOf, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, h1 | h2⟩
      · exfalso
        have hmem : Symbol.nonterminal g.initial ∈ w.map (Symbol.terminal (N := g.NT)) := by
          rw [h1]; simp
        simp at hmem
      · refine ⟨u, fun a ha => (hmemS a).mpr (hu a ha), ?_⟩
        have hmap : w.map (Symbol.terminal (N := g.NT)) =
            (u ++ [hash] ++ u.reverse).map Symbol.terminal := by
          simpa [List.map_append, List.append_assoc] using h2
        exact List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) hmap
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u, fun a ha => (hmemS a).mp (hu a ha), Or.inr ?_⟩
      simp [List.map_append, List.append_assoc]
  · rintro ⟨hash, S, ⟨a₀, ha₀⟩, hhash, rfl⟩
    let g : ContextFreeGrammar T :=
      { NT := Unit
        initial := ()
        rules := insert ⟨(), [.terminal hash]⟩
          (S.image fun a => ⟨(), [.terminal a, .nonterminal (), .terminal a]⟩) }
    have hlin : IsLinear g := by
      intro r hr
      dsimp only [g] at hr
      simp only [Finset.mem_insert, Finset.mem_image] at hr
      rcases hr with rfl | ⟨a, -, rfl⟩ <;> simp
    have hrhash : ⟨g.initial, [.terminal hash]⟩ ∈ g.rules := by simp [g]
    have huniq : ∀ r ∈ g.rules, nonterminalCount r.output = 0 →
        r = ⟨g.initial, [.terminal hash]⟩ := by
      intro r hr h0
      dsimp only [g] at hr
      simp only [Finset.mem_insert, Finset.mem_image] at hr
      rcases hr with rfl | ⟨a, -, rfl⟩
      · rfl
      · simp at h0
    have hnhash : ∀ r ∈ g.rules, r ≠ ⟨g.initial, [.terminal hash]⟩ →
        Symbol.terminal hash ∉ r.output := by
      intro r hr hne hmem
      dsimp only [g] at hr
      simp only [Finset.mem_insert, Finset.mem_image] at hr
      rcases hr with rfl | ⟨a, ha, rfl⟩
      · exact hne rfl
      · simp only [List.mem_cons, Symbol.terminal.injEq, reduceCtorEq, List.not_mem_nil,
          or_false, false_or] at hmem
        rcases hmem with rfl | rfl <;> exact hhash ha
    have hmin : IsMinimalLinear g := ⟨hlin, fun _ => rfl, hash, hrhash, huniq, hnhash⟩
    have hcard : 2 ≤ g.rules.card := by
      have hsub : ({⟨(), [.terminal hash]⟩,
          ⟨(), [.terminal a₀, .nonterminal (), .terminal a₀]⟩} :
            Finset (ContextFreeRule T Unit)) ⊆ g.rules := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact hrhash
        · dsimp only [g]
          simp only [Finset.mem_insert, Finset.mem_image]
          exact Or.inr ⟨a₀, ha₀, rfl⟩
      have hne : (⟨(), [.terminal hash]⟩ : ContextFreeRule T Unit) ≠
          ⟨(), [.terminal a₀, .nonterminal (), .terminal a₀]⟩ := by
        intro h; simp at h
      have h2 : ({⟨(), [.terminal hash]⟩,
          ⟨(), [.terminal a₀, .nonterminal (), .terminal a₀]⟩} :
            Finset (ContextFreeRule T Unit)).card = 2 := Finset.card_pair hne
      exact h2 ▸ Finset.card_le_card hsub
    have hpal : IsPalindromialGrammar g := by
      refine ⟨hmin, hcard, fun r hr h1 => ?_⟩
      dsimp only [g] at hr
      simp only [Finset.mem_insert, Finset.mem_image] at hr
      rcases hr with rfl | ⟨a, -, rfl⟩
      · simp at h1
      · exact ⟨a, rfl⟩
    refine ⟨g, hpal, ?_⟩
    ext w
    rw [ContextFreeGrammar.mem_language_iff,
      palGrammar_derives_iff hmin hpal hrhash huniq]
    simp only [palLangOf, Set.mem_ofPred_eq]
    have hrule_iff : ∀ a : T,
        (⟨g.initial, [.terminal a, .nonterminal g.initial, .terminal a]⟩ ∈ g.rules) ↔ a ∈ S := by
      intro a
      dsimp only [g]
      simp only [Finset.mem_insert, Finset.mem_image, ContextFreeRule.mk.injEq, true_and,
        List.cons.injEq, Symbol.terminal.injEq, reduceCtorEq, and_false, false_or]
      constructor
      · rintro ⟨b, hb, rfl, -⟩; exact hb
      · intro ha; exact ⟨a, ha, rfl, rfl, trivial⟩
    constructor
    · rintro ⟨u, hu, h1 | h2⟩
      · exfalso
        have hmem : Symbol.nonterminal g.initial ∈ w.map (Symbol.terminal (N := g.NT)) := by
          rw [h1]; simp
        simp at hmem
      · refine ⟨u, fun a ha => (hrule_iff a).mp (hu a ha), ?_⟩
        have hmap : w.map (Symbol.terminal (N := g.NT)) =
            (u ++ [hash] ++ u.reverse).map Symbol.terminal := by
          simpa [List.map_append, List.append_assoc] using h2
        exact List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) hmap
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u, fun a ha => (hrule_iff a).mpr (hu a ha), Or.inr ?_⟩
      simp [List.map_append, List.append_assoc]

/-- The example grammar `centerPalindromeGrammar` from `main.tex:134` is a palindromial grammar. -/
theorem isPalindromialGrammar_centerPalindromeGrammar :
    IsPalindromialGrammar centerPalindromeGrammar := by
  have hmem_iff : ∀ r : ContextFreeRule Ternary Unit,
      r ∈ ({ ⟨(), [.terminal .zero, .nonterminal (), .terminal .zero]⟩,
             ⟨(), [.terminal .one, .nonterminal (), .terminal .one]⟩,
             ⟨(), [.terminal .hash]⟩ } : Finset (ContextFreeRule Ternary Unit)) ↔
        r = ⟨(), [.terminal .zero, .nonterminal (), .terminal .zero]⟩ ∨
        r = ⟨(), [.terminal .one, .nonterminal (), .terminal .one]⟩ ∨
        r = ⟨(), [.terminal .hash]⟩ := fun r => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
  change IsPalindromialGrammar
    ({ NT := Unit
       initial := ()
       rules :=
         { ⟨(), [.terminal .zero, .nonterminal (), .terminal .zero]⟩,
           ⟨(), [.terminal .one, .nonterminal (), .terminal .one]⟩,
           ⟨(), [.terminal .hash]⟩ } } : ContextFreeGrammar Ternary)
  refine ⟨⟨?_, fun _ => rfl, .hash, (hmem_iff _).mpr (Or.inr (Or.inr rfl)), ?_, ?_⟩, ?_, ?_⟩
  · intro r hr
    rcases (hmem_iff r).mp hr with rfl | rfl | rfl <;> simp
  · intro r hr h0
    rcases (hmem_iff r).mp hr with rfl | rfl | rfl <;> simp at h0 ⊢
  · intro r hr hne
    rcases (hmem_iff r).mp hr with rfl | rfl | rfl
    · simp
    · simp
    · exact absurd rfl hne
  · decide
  · intro r hr h1
    rcases (hmem_iff r).mp hr with rfl | rfl | rfl
    · exact ⟨.zero, rfl⟩
    · exact ⟨.one, rfl⟩
    · simp at h1

/-- `centerPalindromeGrammar` generates $\{w\#w^R \mid w \in \{0, 1\}^*\}$ (`main.tex:136`). -/
theorem language_centerPalindromeGrammar :
    centerPalindromeGrammar.language = centerPalindromeLang := by
  let g : ContextFreeGrammar Ternary :=
    { NT := Unit
      initial := ()
      rules :=
        { ⟨(), [.terminal .zero, .nonterminal (), .terminal .zero]⟩,
          ⟨(), [.terminal .one, .nonterminal (), .terminal .one]⟩,
          ⟨(), [.terminal .hash]⟩ } }
  change g.language = centerPalindromeLang
  have hpal : IsPalindromialGrammar g := isPalindromialGrammar_centerPalindromeGrammar
  have hmin := hpal.1
  have hmem_iff : ∀ r : ContextFreeRule Ternary Unit,
      r ∈ g.rules ↔
        r = ⟨(), [.terminal .zero, .nonterminal (), .terminal .zero]⟩ ∨
        r = ⟨(), [.terminal .one, .nonterminal (), .terminal .one]⟩ ∨
        r = ⟨(), [.terminal .hash]⟩ := fun r => by
    simp only [g, Finset.mem_insert, Finset.mem_singleton]
  have hrhash : ⟨(), [.terminal Ternary.hash]⟩ ∈ g.rules :=
    (hmem_iff _).mpr (Or.inr (Or.inr rfl))
  have huniq : ∀ r ∈ g.rules, nonterminalCount r.output = 0 →
      r = ⟨(), [.terminal Ternary.hash]⟩ := by
    intro r hr h0
    rcases (hmem_iff r).mp hr with rfl | rfl | rfl <;> simp at h0 ⊢
  ext x
  rw [ContextFreeGrammar.mem_language_iff,
    palGrammar_derives_iff hmin hpal hrhash huniq]
  change (∃ u, _) ↔ (∃ w : List Bool,
    x = w.map Ternary.ofBool ++ [.hash] ++ (w.map Ternary.ofBool).reverse)
  have hrule : ∀ a : Ternary,
      (⟨(), [.terminal a, .nonterminal (), .terminal a]⟩ ∈ g.rules) ↔
        ∃ b : Bool, Ternary.ofBool b = a := by
    intro a
    rw [hmem_iff]
    cases a <;> constructor <;> intro h
    · exact ⟨false, rfl⟩
    · exact Or.inl rfl
    · exact ⟨true, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · simp at h
    · rcases h with ⟨b, hb⟩; cases b <;> simp [Ternary.ofBool] at hb
  constructor
  · rintro ⟨u, hu, h1 | h2⟩
    · exfalso
      have hmem : Symbol.nonterminal g.initial ∈ x.map (Symbol.terminal (N := Unit)) := by
        rw [h1]; simp
      simp at hmem
    · have hmap : x.map (Symbol.terminal (N := Unit)) =
          (u ++ [Ternary.hash] ++ u.reverse).map Symbol.terminal := by
        simpa [List.map_append, List.append_assoc] using h2
      have hx : x = u ++ [Ternary.hash] ++ u.reverse :=
        List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) hmap
      have hex : ∃ w : List Bool, w.map Ternary.ofBool = u := by
        clear h2 hmap hx
        induction u with
        | nil => exact ⟨[], rfl⟩
        | cons a u ih =>
          obtain ⟨b, rfl⟩ := (hrule a).mp (hu a List.mem_cons_self)
          obtain ⟨w, rfl⟩ := ih (fun c hc => hu c (List.mem_cons_of_mem _ hc))
          exact ⟨b :: w, rfl⟩
      rcases hex with ⟨w, rfl⟩
      exact ⟨w, hx⟩
  · rintro ⟨w, rfl⟩
    refine ⟨w.map Ternary.ofBool, fun a ha => ?_, Or.inr ?_⟩
    · rcases List.mem_map.mp ha with ⟨b, -, rfl⟩
      exact (hrule _).mpr ⟨b, rfl⟩
    · simp [List.map_append, List.append_assoc]

/-- The constant language $\{w\#w^R \mid w \in \{0, 1\}^*\}$ is palindromial. -/
theorem isPalindromial_centerPalindromeLang : IsPalindromial centerPalindromeLang :=
  ⟨centerPalindromeGrammar, isPalindromialGrammar_centerPalindromeGrammar,
    language_centerPalindromeGrammar⟩

/-- The purely binary language $\{ww^R \mid w \in \{0, 1\}^*\}$ is not palindromial
(`main.tex:486`), since every palindromial language contains only nonempty words. -/
theorem not_isPalindromial_evenPalindromeLang : ¬ IsPalindromial evenPalindromeLang := by
  intro h
  rcases isPalindromial_iff.mp h with ⟨hash, S, -, -, heq⟩
  have hnil : [] ∈ evenPalindromeLang := ⟨[], rfl⟩
  rw [heq] at hnil
  rcases hnil with ⟨u, -, hcontra⟩
  have := congrArg List.length hcontra
  simp at this

/-! ### Section 2 hierarchy observations (`main.tex:145-147`) -/

/-- No palindromial language is regular: $\mathbf{REG} \cap \mathbf{PAL} = \emptyset$
(`main.tex:146`). -/
theorem not_isRegular_of_isPalindromial {T : Type*} {L : Language T} (hpal : IsPalindromial L) :
    ¬ L.IsRegular := by
  intro hreg
  rcases isPalindromial_iff.mp hpal with ⟨hash, S, ⟨a, ha⟩, hhash, rfl⟩
  rcases hreg with ⟨σ, _, M, hM⟩
  have hne : a ≠ hash := fun h => hhash (h ▸ ha)
  let p := Fintype.card σ
  let x : List T := List.replicate p a ++ [hash] ++ List.replicate p a
  have hx : x ∈ M.accepts := by
    rw [hM]
    refine ⟨List.replicate p a, fun b hb => ?_, by simp [x]⟩
    rw [List.mem_replicate] at hb
    exact hb.2 ▸ ha
  have hlen : p ≤ x.length := by simp [x]
  obtain ⟨u, v, w, hxw, huv_le, hv_ne, hpump⟩ := M.pumping_lemma hx hlen
  have h0 : u ++ w ∈ palLangOf hash S := by
    rw [← hM]
    apply hpump
    refine ⟨u ++ [], ?_, w, Set.mem_singleton w, by simp⟩
    exact ⟨u, Set.mem_singleton u, [], Language.nil_mem_kstar _, rfl⟩
  have htake : (u ++ v).length ≤ p := by simpa [List.length_append] using huv_le
  have hsplit : u ++ v ++ w = List.replicate p a ++ ([hash] ++ List.replicate p a) := by
    simpa [x, List.append_assoc] using hxw.symm
  have huv_pref : u ++ v = List.replicate (u.length + v.length) a := by
    have h1 := congrArg (List.take (u.length + v.length)) hsplit
    rw [← List.length_append, List.take_left, List.take_append_of_le_length (by simpa using htake),
      List.take_replicate, min_eq_left (by simpa using htake)] at h1
    simpa [List.length_append] using h1
  have hw_eq :
      w = List.replicate (p - (u.length + v.length)) a ++ [hash] ++ List.replicate p a := by
    have h1 := congrArg (List.drop (u.length + v.length)) hsplit
    rw [← List.length_append, List.drop_left, List.drop_append_of_le_length (by simpa using htake),
      List.drop_replicate] at h1
    simpa [List.length_append, List.append_assoc] using h1
  have hu_eq : u = List.replicate u.length a := by
    have h1 := congrArg (List.take u.length) huv_pref
    rw [List.take_left, List.take_replicate, min_eq_left (Nat.le_add_right _ _)] at h1
    exact h1
  have huw_eq : u ++ w = List.replicate (p - v.length) a ++ [hash] ++ List.replicate p a := by
    rw [hu_eq, hw_eq, ← List.append_assoc, ← List.append_assoc, ← List.replicate_add]
    have : u.length + (p - (u.length + v.length)) = p - v.length := by omega
    rw [this]
  rw [huw_eq] at h0
  rcases h0 with ⟨y, hy, heq⟩
  have hhash_nmem_y : hash ∉ y := fun hm => hhash (hy hash hm)
  have hylen : y.length = p - v.length := by
    by_contra hne_len
    rcases lt_or_gt_of_ne hne_len with hlt | hgt
    · have hidx := congrArg (fun l => l[y.length]?) heq
      have hL : (List.replicate (p - v.length) a ++ [hash] ++ List.replicate p a)[y.length]? =
          some a := by
        rw [List.append_assoc, List.getElem?_append_left (by simpa using hlt)]
        simp [hlt]
      have hR : (y ++ [hash] ++ y.reverse)[y.length]? = some hash := by
        rw [List.append_assoc, List.getElem?_append_right (le_refl _)]
        simp
      rw [hL, hR, Option.some.injEq] at hidx
      exact hne hidx
    · have hidx := congrArg (fun l => l[p - v.length]?) heq
      have hL : (List.replicate (p - v.length) a ++ [hash] ++ List.replicate p a)[p - v.length]? =
          some hash := by
        rw [List.append_assoc, List.getElem?_append_right (by simp)]
        simp
      have hR : (y ++ [hash] ++ y.reverse)[p - v.length]? = some (y[p - v.length]'hgt) := by
        rw [List.append_assoc, List.getElem?_append_left hgt]
        exact List.getElem?_eq_getElem hgt
      rw [hL, hR, Option.some.injEq] at hidx
      exact hhash_nmem_y (hidx ▸ List.getElem_mem hgt)
  have htot := congrArg List.length heq
  simp only [List.length_append, List.length_replicate, List.length_singleton,
    List.length_reverse] at htot
  have hvpos : 0 < v.length := List.length_pos_of_ne_nil hv_ne
  omega

/-- $\mathbf{REG} \cap \mathbf{PAL} = \emptyset$ (`main.tex:146`). -/
theorem disjoint_isRegular_isPalindromial (T : Type*) :
    Disjoint {L : Language T | L.IsRegular} {L : Language T | IsPalindromial L} := by
  rw [Set.disjoint_left]
  intro L hreg hpal
  exact not_isRegular_of_isPalindromial hpal hreg

/-- Every regular language over a finite alphabet is linear. -/
theorem isLinearLang_of_isRegular {T : Type*} [Finite T] {L : Language T}
    (hreg : L.IsRegular) : IsLinearLang L := by
  classical
  have := Fintype.ofFinite T
  rcases hreg with ⟨σ, _, M, rfl⟩
  let stepRules : Finset (ContextFreeRule T σ) :=
    (Finset.univ : Finset (σ × T)).image fun p =>
      ⟨p.1, [.terminal p.2, .nonterminal (M.step p.1 p.2)]⟩
  let accRules : Finset (ContextFreeRule T σ) :=
    ((Finset.univ : Finset σ).filter (· ∈ M.accept)).image fun q => ⟨q, []⟩
  let g : ContextFreeGrammar T :=
    { NT := σ
      initial := M.start
      rules := stepRules ∪ accRules }
  have hlin : IsLinear g := by
    intro r hr
    dsimp only [g] at hr
    simp only [stepRules, accRules, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_filter] at hr
    rcases hr with ⟨⟨q, a⟩, rfl⟩ | ⟨q, -, rfl⟩ <;> simp
  refine ⟨g, hlin, ?_⟩
  have hder : ∀ (q : σ) (w : List T),
      g.Derives [.nonterminal q] (w.map Symbol.terminal) ↔ M.evalFrom q w ∈ M.accept := by
    intro q w
    constructor
    · intro hd
      induction w generalizing q with
      | nil =>
        rcases hd.eq_or_head with h | ⟨v, hv, hvd⟩
        · simp at h
        · obtain ⟨r, hr, hrin, rfl⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hv
          dsimp only [g] at hr
          simp only [stepRules, accRules, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
            true_and, Finset.mem_filter] at hr
          rcases hr with ⟨⟨q', a⟩, rfl⟩ | ⟨q', hq', rfl⟩
          · dsimp only at hrin hvd
            have hvd' : g.Derives ([.terminal a] ++ [.nonterminal (M.step q' a)])
                (([] : List T).map Symbol.terminal) := by simpa using hvd
            obtain ⟨x, y, hx, -, hxy⟩ := hvd'.append_split
            have hx' := ContextFreeGrammar.derives_map_terminal_iff (w := [a]).mp
              (by simpa using hx)
            subst hx'
            simp at hxy
          · dsimp only at hrin; subst hrin; exact hq'
      | cons a w ih =>
        rcases hd.eq_or_head with h | ⟨v, hv, hvd⟩
        · simp at h
        · obtain ⟨r, hr, hrin, rfl⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hv
          dsimp only [g] at hr
          simp only [stepRules, accRules, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
            true_and, Finset.mem_filter] at hr
          rcases hr with ⟨⟨q', b⟩, rfl⟩ | ⟨q', -, rfl⟩
          · dsimp only at hrin hvd; subst hrin
            have hvd' : g.Derives ([.terminal b] ++ [.nonterminal (M.step q' b)])
                ((a :: w).map Symbol.terminal) := by simpa using hvd
            obtain ⟨x, y, hx, hy, hxy⟩ := hvd'.append_split
            have hx' := ContextFreeGrammar.derives_map_terminal_iff (w := [b]).mp
              (by simpa using hx)
            subst hx'
            simp only [List.map_cons, List.cons_append, List.cons.injEq,
              Symbol.terminal.injEq] at hxy
            rcases hxy with ⟨hba, rfl⟩
            subst hba
            exact ih (M.step q' a) hy
          · have hnil : g.Derives (([] : List T).map Symbol.terminal)
                ((a :: w).map Symbol.terminal) := by simpa using hvd
            have := ContextFreeGrammar.derives_map_terminal_iff.mp hnil
            simp at this
    · intro hacc
      induction w generalizing q with
      | nil =>
        have hmem : (⟨q, []⟩ : ContextFreeRule T σ) ∈ g.rules := by
          dsimp only [g]
          simp only [accRules, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact Or.inr ⟨q, hacc, rfl⟩
        exact (ContextFreeGrammar.produces_nonterminal_iff (g := g).mpr
          ⟨⟨q, []⟩, hmem, rfl, rfl⟩).single
      | cons a w ih =>
        have hmem : (⟨q, [.terminal a, .nonterminal (M.step q a)]⟩ :
            ContextFreeRule T σ) ∈ g.rules := by
          dsimp only [g]
          simp only [stepRules, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          exact Or.inl ⟨(q, a), rfl⟩
        have hstep : g.Produces [.nonterminal q] [.terminal a, .nonterminal (M.step q a)] :=
          ContextFreeGrammar.produces_nonterminal_iff (g := g).mpr ⟨_, hmem, rfl, rfl⟩
        have htail : g.Derives [.nonterminal (M.step q a)] (w.map Symbol.terminal) :=
          ih (M.step q a) hacc
        exact hstep.trans_derives (by simpa using htail.append_left [.terminal a])
  ext w
  rw [ContextFreeGrammar.mem_language_iff, hder M.start w]
  rfl

/-- Every palindromial language is linear. -/
theorem isLinearLang_of_isPalindromial {T : Type*} {L : Language T}
    (hpal : IsPalindromial L) : IsLinearLang L := by
  rcases hpal with ⟨g, hg, rfl⟩
  exact ⟨g, hg.1.1, rfl⟩

/-- $\mathbf{REG} \cup \mathbf{PAL} \subsetneq \mathbf{LIN}$ over any nontrivial finite alphabet
(`main.tex:146`). -/
theorem isRegular_union_isPalindromial_ssubset_isLinear (T : Type*) [Finite T] [Nontrivial T] :
    ({L : Language T | L.IsRegular} ∪ {L : Language T | IsPalindromial L}) ⊂
      {L : Language T | IsLinearLang L} := by
  classical
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · rintro L (hreg | hpal)
    · exact isLinearLang_of_isRegular hreg
    · exact isLinearLang_of_isPalindromial hpal
  · intro heq
    obtain ⟨a, b, hab⟩ := exists_pair_ne T
    let L₀ : Language T := {w | ∃ n : ℕ, w = List.replicate n a ++ List.replicate n b}
    let g₀ : ContextFreeGrammar T :=
      { NT := Unit
        initial := ()
        rules := { ⟨(), [.terminal a, .nonterminal (), .terminal b]⟩, ⟨(), []⟩ } }
    have hlin₀ : IsLinearLang L₀ := by
      refine ⟨g₀, ?_, ?_⟩
      · intro r hr
        dsimp only [g₀] at hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl <;> simp
      · have hder : ∀ s : List (Symbol T Unit),
            g₀.Derives [.nonterminal ()] s ↔
              ∃ n : ℕ,
                s = (List.replicate n a).map .terminal ++ [.nonterminal ()] ++
                    (List.replicate n b).map .terminal ∨
                s = (List.replicate n a).map .terminal ++ (List.replicate n b).map .terminal := by
          intro s
          constructor
          · intro h
            induction h with
            | refl => exact ⟨0, Or.inl (by simp)⟩
            | tail _ hprod ih =>
              rcases ih with ⟨n, rfl | rfl⟩
              · obtain ⟨r, hr, hrw⟩ := hprod
                obtain ⟨p, q, hpq, rfl⟩ := hrw.exists_parts
                have h1 : nonterminalCount (p ++ [.nonterminal r.input] ++ q) = 1 := by
                  rw [← hpq]; simp
                have hp0 : nonterminalCount p = 0 := by
                  simp only [nonterminalCount_append, nonterminalCount_cons_nonterminal,
                    nonterminalCount_nil] at h1
                  omega
                have hq0 : nonterminalCount q = 0 := by
                  simp only [nonterminalCount_append, nonterminalCount_cons_nonterminal,
                    nonterminalCount_nil] at h1
                  omega
                rcases nonterminalCount_eq_zero_iff.mp hp0 with ⟨pu, rfl⟩
                rcases nonterminalCount_eq_zero_iff.mp hq0 with ⟨qu, rfl⟩
                have hlen : pu.length = n := by
                  by_contra hne
                  rcases lt_or_gt_of_ne hne with hlt | hgt
                  · have hidx := congrArg (fun l => l[pu.length]?) hpq
                    have hL : ((List.replicate n a).map (Symbol.terminal (N := Unit)) ++
                        [.nonterminal ()] ++ (List.replicate n b).map .terminal)[pu.length]? =
                        some (.terminal a) := by
                      rw [List.append_assoc, List.getElem?_append_left (by simp [hlt])]
                      simp [hlt]
                    have hR : (pu.map (Symbol.terminal (N := Unit)) ++ [.nonterminal r.input] ++
                        qu.map .terminal)[pu.length]? = some (.nonterminal r.input) := by
                      rw [List.append_assoc, List.getElem?_append_right (by simp)]
                      simp
                    rw [hL, hR] at hidx
                    simp at hidx
                  · have hidx := congrArg (fun l => l[n]?) hpq
                    have hL : ((List.replicate n a).map (Symbol.terminal (N := Unit)) ++
                        [.nonterminal ()] ++ (List.replicate n b).map .terminal)[n]? =
                        some (.nonterminal ()) := by
                      rw [List.append_assoc, List.getElem?_append_right (by simp)]
                      simp
                    have hR : (pu.map (Symbol.terminal (N := Unit)) ++ [.nonterminal r.input] ++
                        qu.map .terminal)[n]? = some (.terminal (pu[n]'hgt)) := by
                      rw [List.append_assoc, List.getElem?_append_left (by simp [hgt])]
                      simp [hgt]
                    rw [hL, hR] at hidx
                    simp at hidx
                have hp_eq : pu.map (Symbol.terminal (N := Unit)) =
                    (List.replicate n a).map .terminal := by
                  have h1 := congrArg (List.take pu.length) hpq
                  rw [List.append_assoc, List.append_assoc,
                    List.take_append_of_le_length (by simp [hlen]),
                    List.take_append_of_le_length (by simp),
                    List.take_of_length_le (by simp [hlen]),
                    List.take_of_length_le (by simp)] at h1
                  exact h1.symm
                have hq_eq : qu.map (Symbol.terminal (N := Unit)) =
                    (List.replicate n b).map .terminal := by
                  have hrin : r.input = () := rfl
                  rw [hp_eq, hrin, List.append_assoc, List.append_assoc] at hpq
                  have hrest := List.append_cancel_left hpq
                  exact (List.append_cancel_left hrest).symm
                rw [hp_eq, hq_eq]
                dsimp only [g₀] at hr
                simp only [Finset.mem_insert, Finset.mem_singleton] at hr
                rcases hr with rfl | rfl
                · refine ⟨n + 1, Or.inl ?_⟩
                  rw [List.replicate_succ', List.replicate_succ]
                  simp [List.map_append, List.append_assoc]
                · exact ⟨n, Or.inr (by simp)⟩
              · obtain ⟨r, -, hrw⟩ := hprod
                have hmem := hrw.nonterminal_input_mem
                simp at hmem
          · rintro ⟨n, rfl | rfl⟩
            · induction n with
              | zero => simpa using ContextFreeGrammar.Derives.refl _
              | succ n ih =>
                have hstep : g₀.Produces [.nonterminal ()]
                    [.terminal a, .nonterminal (), .terminal b] :=
                  ⟨⟨(), [.terminal a, .nonterminal (), .terminal b]⟩, by simp [g₀],
                    ContextFreeRule.Rewrites.input_output⟩
                have hsub := (ih.append_left [.terminal a]).append_right [.terminal b]
                refine hstep.trans_derives ?_
                rw [List.replicate_succ, List.replicate_succ']
                simpa [List.map_append, List.append_assoc] using hsub
            · have hbase : g₀.Derives [.nonterminal ()]
                  ((List.replicate n a).map .terminal ++ [.nonterminal ()] ++
                    (List.replicate n b).map .terminal) := by
                induction n with
                | zero => simpa using ContextFreeGrammar.Derives.refl _
                | succ n ih =>
                  have hstep : g₀.Produces [.nonterminal ()]
                      [.terminal a, .nonterminal (), .terminal b] :=
                    ⟨⟨(), [.terminal a, .nonterminal (), .terminal b]⟩, by simp [g₀],
                      ContextFreeRule.Rewrites.input_output⟩
                  have hsub := (ih.append_left [.terminal a]).append_right [.terminal b]
                  refine hstep.trans_derives ?_
                  rw [List.replicate_succ, List.replicate_succ']
                  simpa [List.map_append, List.append_assoc] using hsub
              have hnil : g₀.Produces [.nonterminal ()] [] :=
                ⟨⟨(), []⟩, by simp [g₀], ContextFreeRule.Rewrites.input_output⟩
              simpa using hbase.trans_produces ((hnil.append_left _).append_right _)
        ext w
        rw [ContextFreeGrammar.mem_language_iff, hder]
        change (∃ n, _) ↔ (∃ n, w = List.replicate n a ++ List.replicate n b)
        constructor
        · rintro ⟨n, h1 | h2⟩
          · exfalso
            have hmem : Symbol.nonterminal () ∈ w.map (Symbol.terminal (N := Unit)) := by
              rw [h1]; simp
            simp at hmem
          · refine ⟨n, ?_⟩
            have hmap : w.map (Symbol.terminal (N := Unit)) =
                (List.replicate n a ++ List.replicate n b).map Symbol.terminal := by
              simpa [List.map_append] using h2
            exact List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) hmap
        · rintro ⟨n, rfl⟩
          exact ⟨n, Or.inr (by simp [List.map_append])⟩
    have hmem : L₀ ∈ ({L : Language T | L.IsRegular} ∪ {L : Language T | IsPalindromial L}) := by
      rw [heq]; exact hlin₀
    rcases hmem with hreg | hpal
    · rcases hreg with ⟨σ, _, M, hM⟩
      let p := Fintype.card σ
      let x : List T := List.replicate p a ++ List.replicate p b
      have hx : x ∈ M.accepts := by rw [hM]; exact ⟨p, rfl⟩
      have hlen : p ≤ x.length := by simp [x]
      obtain ⟨u, v, w, hxw, huv_le, hv_ne, hpump⟩ := M.pumping_lemma hx hlen
      have h0 : u ++ w ∈ L₀ := by
        rw [← hM]
        apply hpump
        refine ⟨u ++ [], ?_, w, Set.mem_singleton w, by simp⟩
        exact ⟨u, Set.mem_singleton u, [], Language.nil_mem_kstar _, rfl⟩
      have htake : (u ++ v).length ≤ p := by simpa [List.length_append] using huv_le
      have huv_pref : u ++ v = List.replicate (u.length + v.length) a := by
        have h1 := congrArg (List.take (u.length + v.length)) hxw.symm
        rw [← List.length_append, List.take_left,
          List.take_append_of_le_length (by simpa using htake),
          List.take_replicate, min_eq_left (by simpa using htake)] at h1
        simpa [List.length_append] using h1
      have hw_eq : w = List.replicate (p - (u.length + v.length)) a ++ List.replicate p b := by
        have h1 := congrArg (List.drop (u.length + v.length)) hxw.symm
        rw [← List.length_append, List.drop_left,
          List.drop_append_of_le_length (by simpa using htake),
          List.drop_replicate] at h1
        simpa [List.length_append] using h1
      have hu_eq : u = List.replicate u.length a := by
        have h1 := congrArg (List.take u.length) huv_pref
        rw [List.take_left, List.take_replicate, min_eq_left (Nat.le_add_right _ _)] at h1
        exact h1
      have huw_eq : u ++ w = List.replicate (p - v.length) a ++ List.replicate p b := by
        rw [hu_eq, hw_eq, ← List.append_assoc, ← List.replicate_add]
        have : u.length + (p - (u.length + v.length)) = p - v.length := by omega
        rw [this]
      rw [huw_eq] at h0
      rcases h0 with ⟨n, heq'⟩
      have hcnta := congrArg (List.count a) heq'
      have hcntb := congrArg (List.count b) heq'
      simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte,
        beq_iff_eq, hab, hab.symm, Nat.add_zero, Nat.zero_add] at hcnta hcntb
      have hvpos : 0 < v.length := List.length_pos_of_ne_nil hv_ne
      omega
    · rcases isPalindromial_iff.mp hpal with ⟨hash, S, -, -, heq'⟩
      have hnil : [] ∈ L₀ := ⟨0, rfl⟩
      rw [heq'] at hnil
      rcases hnil with ⟨u, -, hc⟩
      have := congrArg List.length hc
      simp at this

/-! ### Queue grammars and left-extended queue grammars (`main.tex:183-184`) -/

/-- A rule $(a, b, z, c)$ of a queue grammar or left-extended queue grammar: pop `popSym` in state
`fromState`, append `pushWord` to the rear of the queue, and transition to `toState`. -/
@[ext]
structure QueueRule (T NT State : Type*) where
  /-- The symbol popped from the front of the queue. -/
  popSym : Symbol T NT
  /-- The state before applying the rule (required to lie in $U - D$). -/
  fromState : State
  /-- The string appended to the rear of the queue. -/
  pushWord : List (Symbol T NT)
  /-- The state after applying the rule. -/
  toState : State
deriving DecidableEq

/-- A configuration $w\#rq$ of a left-extended queue grammar (`main.tex:184`). -/
@[ext]
structure LeftExtendedQueueCfg (T NT State : Type*) where
  /-- History string to the left of `#`. -/
  history : List (Symbol T NT)
  /-- Active queue string between `#` and the state. -/
  queue : List (Symbol T NT)
  /-- Current state symbol. -/
  state : State
deriving DecidableEq

/-- A left-extended queue grammar $Q = (V, T, U, D, s, P)$ (`main.tex:184`), where
$V = T \sqcup \mathrm{NT}$, $U = \mathrm{State}$, $D = \mathrm{finalStates}$,
$s = (\mathrm{initSym}, \mathrm{initState}) \in (V - T) \times (U - D)$, and
$P \subseteq (V \times (U - D)) \times (V^* \times U)$ is finite. -/
structure LeftExtendedQueueGrammar (T : Type*) where
  /-- Nonterminal alphabet $V - T$. -/
  NT : Type
  /-- State alphabet $U$. -/
  State : Type
  /-- Final state set $D \subseteq U$. -/
  finalStates : Set State
  /-- Initial nonterminal symbol in $V - T$. -/
  initSym : NT
  /-- Initial state in $U - D$. -/
  initState : State
  /-- Initial state is non-final. -/
  initState_notMem : initState ∉ finalStates
  /-- Finite set of rules $P$. -/
  rules : Finset (QueueRule T NT State)
  /-- Every rule originates from a non-final state in $U - D$. -/
  rules_from_notMem : ∀ r ∈ rules, r.fromState ∉ finalStates

namespace LeftExtendedQueueGrammar

variable {T : Type*}

/-- Initial configuration $\# a_0 q_0$ of `Q`. -/
def initCfg (Q : LeftExtendedQueueGrammar T) : LeftExtendedQueueCfg T Q.NT Q.State :=
  ⟨[], [.nonterminal Q.initSym], Q.initState⟩

@[simp]
theorem initCfg_history (Q : LeftExtendedQueueGrammar T) : Q.initCfg.history = [] := by rfl

@[simp]
theorem initCfg_queue (Q : LeftExtendedQueueGrammar T) :
    Q.initCfg.queue = [.nonterminal Q.initSym] := by rfl

@[simp]
theorem initCfg_state (Q : LeftExtendedQueueGrammar T) : Q.initCfg.state = Q.initState := by rfl

/-- One direct derivation step $w\#arb \Rightarrow wa\#rzc$ using a rule $(a, b, z, c) \in P$. -/
def Step (Q : LeftExtendedQueueGrammar T) (c₁ c₂ : LeftExtendedQueueCfg T Q.NT Q.State) : Prop :=
  ∃ r ∈ Q.rules, ∃ rest : List (Symbol T Q.NT),
    c₁.queue = r.popSym :: rest ∧
    c₁.state = r.fromState ∧
    c₂ = ⟨c₁.history ++ [r.popSym], rest ++ r.pushWord, r.toState⟩

theorem step_iff {Q : LeftExtendedQueueGrammar T}
    {c₁ c₂ : LeftExtendedQueueCfg T Q.NT Q.State} :
    Q.Step c₁ c₂ ↔
      ∃ r ∈ Q.rules, ∃ rest : List (Symbol T Q.NT),
        c₁.queue = r.popSym :: rest ∧
        c₁.state = r.fromState ∧
        c₂ = ⟨c₁.history ++ [r.popSym], rest ++ r.pushWord, r.toState⟩ := by rfl

/-- Reflexive-transitive closure $\Rightarrow^*$ of `Q.Step`. -/
abbrev Derives (Q : LeftExtendedQueueGrammar T) :
    LeftExtendedQueueCfg T Q.NT Q.State → LeftExtendedQueueCfg T Q.NT Q.State → Prop :=
  Relation.ReflTransGen Q.Step

theorem Derives.refl {Q : LeftExtendedQueueGrammar T} (c : LeftExtendedQueueCfg T Q.NT Q.State) :
    Q.Derives c c :=
  Relation.ReflTransGen.refl

theorem Derives.single {Q : LeftExtendedQueueGrammar T}
    {c₁ c₂ : LeftExtendedQueueCfg T Q.NT Q.State} (h : Q.Step c₁ c₂) :
    Q.Derives c₁ c₂ :=
  Relation.ReflTransGen.single h

theorem Derives.trans {Q : LeftExtendedQueueGrammar T}
    {c₁ c₂ c₃ : LeftExtendedQueueCfg T Q.NT Q.State}
    (h₁ : Q.Derives c₁ c₂) (h₂ : Q.Derives c₂ c₃) : Q.Derives c₁ c₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- The language $L(Q) = \{v \in T^* \mid \#s \Rightarrow^* w\#vf \text{ for some } w \in V^*
\text{ and } f \in D\}$ (`main.tex:184`). -/
def language (Q : LeftExtendedQueueGrammar T) : Language T :=
  {v | ∃ (w : List (Symbol T Q.NT)) (f : Q.State),
    f ∈ Q.finalStates ∧ Q.Derives Q.initCfg ⟨w, v.map Symbol.terminal, f⟩}

theorem mem_language_iff {Q : LeftExtendedQueueGrammar T} {v : List T} :
    v ∈ Q.language ↔
      ∃ (w : List (Symbol T Q.NT)) (f : Q.State),
        f ∈ Q.finalStates ∧ Q.Derives Q.initCfg ⟨w, v.map Symbol.terminal, f⟩ := by rfl

/-- Shifting the left history prefix preserves steps of a left-extended queue grammar. -/
theorem Step.prepend_history {Q : LeftExtendedQueueGrammar T}
    {c₁ c₂ : LeftExtendedQueueCfg T Q.NT Q.State}
    (h : Q.Step c₁ c₂) (p : List (Symbol T Q.NT)) :
    Q.Step ⟨p ++ c₁.history, c₁.queue, c₁.state⟩ ⟨p ++ c₂.history, c₂.queue, c₂.state⟩ := by
  rcases h with ⟨r, hr, rest, hq, hs, rfl⟩
  exact ⟨r, hr, rest, hq, hs, by simp [List.append_assoc]⟩

/-- Shifting the left history prefix preserves multi-step derivations. -/
theorem Derives.prepend_history {Q : LeftExtendedQueueGrammar T}
    {c₁ c₂ : LeftExtendedQueueCfg T Q.NT Q.State}
    (h : Q.Derives c₁ c₂) (p : List (Symbol T Q.NT)) :
    Q.Derives ⟨p ++ c₁.history, c₁.queue, c₁.state⟩ ⟨p ++ c₂.history, c₂.queue, c₂.state⟩ := by
  induction h with
  | refl => exact Derives.refl _
  | tail _ hstep ih => exact ih.trans (Derives.single (hstep.prepend_history p))

/-- Normal-form predicate from Lemma 2 (`main.tex:332`): every rule $(a, b, x, c) \in R$ has
$a \in V - T$, $b \in U - D$, $x \in (V - T)^* \cup T^*$, and $c \in U$. -/
def IsLemma2NormalForm (Q : LeftExtendedQueueGrammar T) : Prop :=
  ∀ r ∈ Q.rules,
    (∃ a : Q.NT, r.popSym = .nonterminal a) ∧
    r.fromState ∉ Q.finalStates ∧
    ((∃ z : List Q.NT, r.pushWord = z.map Symbol.nonterminal) ∨
     (∃ y : List T, r.pushWord = y.map Symbol.terminal))

theorem isLemma2NormalForm_iff {Q : LeftExtendedQueueGrammar T} :
    Q.IsLemma2NormalForm ↔
      ∀ r ∈ Q.rules,
        (∃ a : Q.NT, r.popSym = .nonterminal a) ∧
        r.fromState ∉ Q.finalStates ∧
        ((∃ z : List Q.NT, r.pushWord = z.map Symbol.nonterminal) ∨
         (∃ y : List T, r.pushWord = y.map Symbol.terminal)) := by rfl

end LeftExtendedQueueGrammar

/-- An ordinary queue grammar (`main.tex:183`), extending a left-extended queue grammar with the
totality condition that every symbol $a \in V$ appears as the popped symbol of some rule. -/
structure QueueGrammar (T : Type*) extends LeftExtendedQueueGrammar T where
  /-- Every symbol in $V$ is the popped symbol of at least one rule. -/
  rules_total : ∀ a : Symbol T NT, ∃ r ∈ rules, r.popSym = a

namespace QueueGrammar

variable {T : Type*} (Q : QueueGrammar T)

/-- One direct derivation step $arb \Rightarrow rzc$ of an ordinary queue grammar. -/
def Step (c₁ c₂ : List (Symbol T Q.NT) × Q.State) : Prop :=
  ∃ r ∈ Q.rules, ∃ rest : List (Symbol T Q.NT),
    c₁.1 = r.popSym :: rest ∧ c₁.2 = r.fromState ∧ c₂ = (rest ++ r.pushWord, r.toState)

/-- Reflexive-transitive closure $\Rightarrow^*$ of `Q.Step`. -/
def Derives : List (Symbol T Q.NT) × Q.State → List (Symbol T Q.NT) × Q.State → Prop :=
  Relation.ReflTransGen Q.Step

/-- Language of an ordinary queue grammar: $\{w \in T^* \mid s \Rightarrow^* wf,\; f \in D\}$. -/
def language : Language T :=
  {v | ∃ f ∈ Q.finalStates, Q.Derives ([.nonterminal Q.initSym], Q.initState)
    (v.map Symbol.terminal, f)}

/-- Ordinary queue grammar derivations agree with left-extended derivations upon forgetting the
recorded history. -/
theorem language_eq_leftExtended : Q.language = Q.toLeftExtendedQueueGrammar.language := by
  ext v
  constructor
  · rintro ⟨f, hf, hder⟩
    have hgen : ∀ (c₁ c₂ : List (Symbol T Q.NT) × Q.State), Q.Derives c₁ c₂ →
        ∀ h₁ : List (Symbol T Q.NT), ∃ h₂,
          Q.toLeftExtendedQueueGrammar.Derives ⟨h₁, c₁.1, c₁.2⟩ ⟨h₂, c₂.1, c₂.2⟩ := by
      intro c₁ c₂ hd
      induction hd with
      | refl => intro h₁; exact ⟨h₁, LeftExtendedQueueGrammar.Derives.refl _⟩
      | tail _ hstep ih =>
        intro h₁
        obtain ⟨h₂, hd₂⟩ := ih h₁
        rcases hstep with ⟨r, hr, rest, hq, hs, hEq⟩
        cases hEq
        exact ⟨h₂ ++ [r.popSym],
          hd₂.trans (LeftExtendedQueueGrammar.Derives.single ⟨r, hr, rest, hq, hs, rfl⟩)⟩
    obtain ⟨w, hw⟩ := hgen _ _ hder []
    exact ⟨w, f, hf, hw⟩
  · rintro ⟨w, f, hf, hder⟩
    have hgen : ∀ (c₁ c₂ : LeftExtendedQueueCfg T Q.NT Q.State),
        Q.toLeftExtendedQueueGrammar.Derives c₁ c₂ →
        Q.Derives (c₁.queue, c₁.state) (c₂.queue, c₂.state) := by
      intro c₁ c₂ hd
      induction hd with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hstep with ⟨r, hr, rest, hq, hs, rfl⟩
        exact ih.trans (Relation.ReflTransGen.single ⟨r, hr, rest, hq, hs, rfl⟩)
    exact ⟨f, hf, hgen _ _ hder⟩

end QueueGrammar

end Papers.arxiv_2309_08719
