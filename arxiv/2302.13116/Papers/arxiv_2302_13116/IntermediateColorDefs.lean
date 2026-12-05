module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Göller, Nathan Grosshans, "The
   $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages", arXiv:2302.13116,
   https://arxiv.org/abs/2302.13116, DOI: https://doi.org/10.46298/lmcs-22(3:5)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13116.VertVPCorr
public import Mathlib.Data.FinEnum

/-!
# Colored Visibly Pushdown Alphabet $\Upsilon$, $(\cdot)^\ddagger$, $N_e$, and $G_e$ (Section 5.4)

This module defines the colored visibly pushdown alphabet $\Upsilon = \Sigma \sqcup
\widetilde{\Sigma} \sqcup \overline{\Sigma} \sqcup \{\#\}$ (`UpsilonAlpha`, `upsilonVPAlphabet`),
the left/right coloring and uncoloring maps (`tildeWord`, `barWord`, `uncolorLeftLetter`,
`uncolorRightLetter`), the stair-coloring operation $(\cdot)^\ddagger$ (`colorStair`,
`colorContext`, `daggerWord`), the colored languages $N_e$ (`langNeHom`, `langNe`), and the
computable vertically visibly pushdown grammars $G_e$ (`computeVVPG`) for Section 5.4 of
*"The $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages"* (Göller & Grosshans,
`arXiv:2302.13116`).

## Main definitions

* `UpsilonAlpha`, `upsilonVPAlphabet`, `tildeWord`, `barWord`
* `uncolorLeftLetter`, `uncolorRightLetter`
* `colorStair`, `colorContext`, `daggerWord`
* `langNeHom`, `langNe`, `wordsUpToLen`, `wellMatchedWordsUpToLen`, `computeVVPG`

## Main results

* `colorStair_lengths`, `colorStair_delta`, `colorStair_chars`, `colorStair_uncolor`
* `mem_wordsUpToLen_iff`, `mem_wellMatchedWordsUpToLen_iff`
-/

public section

namespace Papers.arxiv_2302_13116

/-! ### Colored visibly pushdown alphabet $\Upsilon$, $(\cdot)^\ddagger$, $N_e$, and $G_e$ -/

/-- The extended alphabet $\Upsilon = \Sigma \sqcup \widetilde{\Sigma} \sqcup \overline{\Sigma}
\sqcup \{\#\}$ (`longversion.tex:5564–5588`). -/
inductive UpsilonAlpha (α : Type*) : Type _
  /-- Original letter $\sigma \in \Sigma$. -/
  | orig (a : α)
  /-- Left-colored hill letter $\widetilde{\sigma} \in \widetilde{\Sigma}$. -/
  | tilde (a : α)
  /-- Right-colored hill letter $\overline{\sigma} \in \overline{\Sigma}$. -/
  | bar (a : α)
  /-- Fresh separator letter $\#$. -/
  | hash
  deriving DecidableEq

/-- Explicit `FinEnum` instance on `UpsilonAlpha α`. -/
instance instFinEnumUpsilonAlpha (α : Type) [FinEnum α] : FinEnum (UpsilonAlpha α) :=
  FinEnum.ofList
    (((FinEnum.toList α).map .orig ++ (FinEnum.toList α).map .tilde) ++
      ((FinEnum.toList α).map .bar ++ [.hash]))
    (fun x => by
      cases x with
      | orig a => simp [FinEnum.mem_toList]
      | tilde a => simp [FinEnum.mem_toList]
      | bar a => simp [FinEnum.mem_toList]
      | hash => simp)

/-- Explicit `Fintype` instance on `UpsilonAlpha α`. -/
instance instFintypeUpsilonAlpha (α : Type*) [Fintype α] : Fintype (UpsilonAlpha α) :=
  Fintype.ofEquiv (α ⊕ α ⊕ α ⊕ Unit)
    { toFun
        | .inl a => .orig a
        | .inr (.inl a) => .tilde a
        | .inr (.inr (.inl a)) => .bar a
        | .inr (.inr (.inr ())) => .hash
      invFun
        | .orig a => .inl a
        | .tilde a => .inr (.inl a)
        | .bar a => .inr (.inr (.inl a))
        | .hash => .inr (.inr (.inr ()))
      left_inv := by rintro (a | a | a | ⟨⟩) <;> rfl
      right_inv := by rintro (a | a | a | _) <;> rfl }

/-- Visibly pushdown partition on $\Upsilon$: $\Upsilon_{\mathrm{call}} = \Sigma_{\mathrm{call}}$,
$\Upsilon_{\mathrm{ret}} = \Sigma_{\mathrm{ret}}$, and
$\Upsilon_{\mathrm{int}} = \Sigma_{\mathrm{int}} \sqcup \widetilde{\Sigma} \sqcup
\overline{\Sigma} \sqcup \{\#\}$ (`longversion.tex:5585–5588`). -/
@[expose] def upsilonVPAlphabet {α : Type*} (V : VPAlphabet α) : VPAlphabet (UpsilonAlpha α) where
  kind
    | .orig a => V.kind a
    | .tilde _ => .int
    | .bar _ => .int
    | .hash => .int

@[simp] theorem upsilonVPAlphabet_kind_orig {α : Type*} (V : VPAlphabet α) (a : α) :
    (upsilonVPAlphabet V).kind (.orig a) = V.kind a := rfl
@[simp] theorem upsilonVPAlphabet_kind_tilde {α : Type*} (V : VPAlphabet α) (a : α) :
    (upsilonVPAlphabet V).kind (.tilde a) = .int := rfl
@[simp] theorem upsilonVPAlphabet_kind_bar {α : Type*} (V : VPAlphabet α) (a : α) :
    (upsilonVPAlphabet V).kind (.bar a) = .int := rfl
@[simp] theorem upsilonVPAlphabet_kind_hash {α : Type*} (V : VPAlphabet α) :
    (upsilonVPAlphabet V).kind .hash = .int := rfl

/-- Left-coloring morphism $\widetilde{\vartheta} : \Sigma^* \to \widetilde{\Sigma}^*$. -/
@[expose] def tildeWord {α : Type*} (w : List α) : List (UpsilonAlpha α) :=
  w.map UpsilonAlpha.tilde

/-- Right-coloring morphism $\overline{\vartheta} : \Sigma^* \to \overline{\Sigma}^*$. -/
@[expose] def barWord {α : Type*} (w : List α) : List (UpsilonAlpha α) :=
  w.map UpsilonAlpha.bar

theorem tildeWord_eq_map {α : Type*} (w : List α) : tildeWord w = w.map UpsilonAlpha.tilde := rfl
theorem barWord_eq_map {α : Type*} (w : List α) : barWord w = w.map UpsilonAlpha.bar := rfl

/-- Left uncoloring map $\widetilde{\vartheta}^{-1} : \Upsilon \to \mathrm{Option}\; \alpha$. -/
@[expose] def uncolorLeftLetter {α : Type*} : UpsilonAlpha α → Option α
  | .orig a => some a
  | .tilde a => some a
  | _ => none

/-- Right uncoloring map $\overline{\vartheta}^{-1} : \Upsilon \to \mathrm{Option}\; \alpha$. -/
@[expose] def uncolorRightLetter {α : Type*} : UpsilonAlpha α → Option α
  | .orig a => some a
  | .bar a => some a
  | _ => none

@[simp] theorem uncolorLeftLetter_orig {α : Type*} (a : α) :
    uncolorLeftLetter (.orig a) = some a := rfl
@[simp] theorem uncolorLeftLetter_tilde {α : Type*} (a : α) :
    uncolorLeftLetter (.tilde a) = some a := rfl
@[simp] theorem uncolorLeftLetter_bar {α : Type*} (a : α) :
    uncolorLeftLetter (.bar a) = none := rfl
@[simp] theorem uncolorLeftLetter_hash {α : Type*} :
    uncolorLeftLetter (α := α) .hash = none := rfl
@[simp] theorem uncolorRightLetter_orig {α : Type*} (a : α) :
    uncolorRightLetter (.orig a) = some a := rfl
@[simp] theorem uncolorRightLetter_bar {α : Type*} (a : α) :
    uncolorRightLetter (.bar a) = some a := rfl
@[simp] theorem uncolorRightLetter_tilde {α : Type*} (a : α) :
    uncolorRightLetter (.tilde a) = none := rfl
@[simp] theorem uncolorRightLetter_hash {α : Type*} :
    uncolorRightLetter (α := α) .hash = none := rfl

/-- Every `tildeWord x` is well-matched in `upsilonVPAlphabet V` (all letters are internal). -/
theorem wellMatched_tildeWord {α : Type*} (V : VPAlphabet α) (w : List α) :
    WellMatched (upsilonVPAlphabet V) (tildeWord w) := by
  induction w with
  | nil => exact .nil
  | cons a w ih => exact WellMatched.append (.int (by rfl)) ih

/-- Every `barWord y` is well-matched in `upsilonVPAlphabet V` (all letters are internal). -/
theorem wellMatched_barWord {α : Type*} (V : VPAlphabet α) (w : List α) :
    WellMatched (upsilonVPAlphabet V) (barWord w) := by
  induction w with
  | nil => exact .nil
  | cons a w ih => exact WellMatched.append (.int (by rfl)) ih

/-- Color a stair factorization into a one-turn context over `upsilonVPAlphabet V`, turning all
left hills into $\widetilde{\Sigma}^*$ and all right hills into $\overline{\Sigma}^*$ while
preserving unmatched calls and returns (`longversion.tex:5599`). -/
@[expose] def colorStair {α : Type*} {V : VPAlphabet α} :
    StairFactorization V → Context (upsilonVPAlphabet V)
  | .base x y =>
      Context.ofPair ⟨tildeWord x.val, wellMatched_tildeWord V x.val⟩
        ⟨barWord y.val, wellMatched_barWord V y.val⟩
  | .step x y a b ha hb rest =>
      Context.ofPair ⟨tildeWord x.val, wellMatched_tildeWord V x.val⟩
        ⟨barWord y.val, wellMatched_barWord V y.val⟩ *
      Context.ofCallRet (V := upsilonVPAlphabet V) (a := .orig a) (b := .orig b)
        (show (upsilonVPAlphabet V).IsCall (.orig a) from ha)
        (show (upsilonVPAlphabet V).IsRet (.orig b) from hb) *
      colorStair rest

/-- Colored context associated to `c : Context V` via its canonical stair factorization. -/
@[expose] noncomputable def colorContext {α : Type*} {V : VPAlphabet α} (c : Context V) :
    Context (upsilonVPAlphabet V) :=
  colorStair (stairFactor c)

/-- The colored word $(u \# v)^\ddagger \in \Upsilon^\triangle$ (`longversion.tex:5599`). -/
@[expose] noncomputable def daggerWord {α : Type*} {V : VPAlphabet α} (c : Context V) :
    List (UpsilonAlpha α) :=
  (colorContext c).left ++ (colorContext c).right

@[simp] theorem colorStair_base {α : Type*} {V : VPAlphabet α} (x y : WellMatchedWord V) :
    colorStair (.base x y) = Context.ofPair ⟨tildeWord x.val, wellMatched_tildeWord V x.val⟩
      ⟨barWord y.val, wellMatched_barWord V y.val⟩ := rfl
@[simp] theorem colorStair_step {α : Type*} {V : VPAlphabet α} (x y : WellMatchedWord V)
    (a b : α) (ha : V.IsCall a) (hb : V.IsRet b) (rest : StairFactorization V) :
    colorStair (.step x y a b ha hb rest) =
      Context.ofPair ⟨tildeWord x.val, wellMatched_tildeWord V x.val⟩
        ⟨barWord y.val, wellMatched_barWord V y.val⟩ *
      Context.ofCallRet (V := upsilonVPAlphabet V) (a := .orig a) (b := .orig b)
        (show (upsilonVPAlphabet V).IsCall (.orig a) from ha)
        (show (upsilonVPAlphabet V).IsRet (.orig b) from hb) *
      colorStair rest := rfl
theorem colorContext_eq {α : Type*} {V : VPAlphabet α} (c : Context V) :
    colorContext c = colorStair (stairFactor c) := rfl
theorem daggerWord_eq {α : Type*} {V : VPAlphabet α} (c : Context V) :
    daggerWord c = (colorContext c).left ++ (colorContext c).right := rfl

theorem colorStair_lengths {α : Type*} {V : VPAlphabet α} (s : StairFactorization V) :
    (colorStair s).left.length = s.toContext.left.length ∧
    (colorStair s).right.length = s.toContext.right.length := by
  induction s with
  | base x y => simp [tildeWord, barWord]
  | step x y a b ha hb rest ih => simp [tildeWord, barWord, ih.1, ih.2]

theorem colorStair_delta {α : Type*} {V : VPAlphabet α} (s : StairFactorization V) :
    (colorStair s).delta = s.toContext.delta := by
  induction s with
  | base x y =>
    simp only [colorStair, StairFactorization.toContext_base, Context.delta_eq, Context.ofPair_left]
    rw [(wellMatched_tildeWord V x.val).heightDelta_eq_zero, x.prop.heightDelta_eq_zero]
  | step x y a b ha hb rest ih =>
    simp only [colorStair, StairFactorization.toContext_step, Context.delta_mul, ih]
    congr 1; congr 1
    · simp only [Context.delta_eq, Context.ofPair_left]
      rw [(wellMatched_tildeWord V x.val).heightDelta_eq_zero, x.prop.heightDelta_eq_zero]
    · simp only [Context.delta_eq, Context.ofCallRet_left, heightDelta_singleton]
      rw [(upsilonVPAlphabet V).letterDelta_call (a := .orig a) ha, V.letterDelta_call ha]

theorem colorStair_chars {α : Type*} {V : VPAlphabet α} (s : StairFactorization V) :
    (∀ u ∈ (colorStair s).left,
      (∃ a, u = .tilde a) ∨ (∃ a, u = .orig a ∧ V.IsCall a)) ∧
    (∀ v ∈ (colorStair s).right,
      (∃ b, v = .bar b) ∨ (∃ b, v = .orig b ∧ V.IsRet b)) := by
  induction s with
  | base x y =>
    refine ⟨fun u hu => Or.inl ?_, fun v hv => Or.inl ?_⟩
    · simp only [colorStair, Context.ofPair_left, tildeWord, List.mem_map] at hu
      obtain ⟨a, _, rfl⟩ := hu; exact ⟨a, rfl⟩
    · simp only [colorStair, Context.ofPair_right, barWord, List.mem_map] at hv
      obtain ⟨b, _, rfl⟩ := hv; exact ⟨b, rfl⟩
  | step x y a b ha hb rest ih =>
    constructor
    · intro u hu
      simp only [colorStair, Context.mul_left, Context.ofPair_left, Context.ofCallRet_left,
        tildeWord, List.mem_append, List.mem_map, List.mem_singleton] at hu
      rcases hu with (⟨c, _, rfl⟩ | rfl) | hrest
      · exact Or.inl ⟨c, rfl⟩
      · exact Or.inr ⟨a, rfl, ha⟩
      · exact ih.1 u hrest
    · intro v hv
      simp only [colorStair, Context.mul_right, Context.ofPair_right, Context.ofCallRet_right,
        barWord, List.mem_append, List.mem_map, List.mem_singleton] at hv
      rcases hv with hrest | (rfl | ⟨c, _, rfl⟩)
      · exact ih.2 v hrest
      · exact Or.inr ⟨b, rfl, hb⟩
      · exact Or.inl ⟨c, rfl⟩

theorem colorStair_uncolor {α : Type*} {V : VPAlphabet α} (s : StairFactorization V) :
    (colorStair s).left.map uncolorLeftLetter = s.toContext.left.map some ∧
    (colorStair s).right.map uncolorRightLetter = s.toContext.right.map some := by
  induction s with
  | base x y => simp [tildeWord, barWord]
  | step x y a b ha hb rest ih => simp [tildeWord, barWord, ih.1, ih.2]

/-- The colored language $N_e = \{ (u \# v)^\ddagger \mid u \# v \in M_e \} \cup \{\varepsilon\}
\subseteq \Upsilon^\triangle$ for a general morphism `f` (`longversion.tex:5611`). -/
@[expose] def langNeHom {α R : Type*} [Monoid R] {V : VPAlphabet α} {E : ExtAlgebra R}
    (f : FreeExtHom V E) (e : E.O) : Language (UpsilonAlpha α) :=
  { w | w = [] ∨ ∃ c : Context V, 0 < c.delta ∧ e * f.toFunO c = e ∧ w = daggerWord c }

/-- The colored language $N_e$ for the syntactic morphism $(\varphi_L, \psi_L)$. -/
abbrev langNe {α : Type*} (V : VPAlphabet α) (L : Language α)
    (e : (syntacticExtAlgebra V L).O) : Language (UpsilonAlpha α) :=
  langNeHom (syntacticHom V L) e

/-- Computable list of all words over `α` of length at most `n`. -/
def wordsUpToLen (α : Type) [FinEnum α] : ℕ → List (List α)
  | 0 => [[]]
  | n + 1 =>
      let prev := wordsUpToLen α n
      [] :: prev.flatMap fun w => (FinEnum.toList α).map fun a => a :: w

theorem mem_wordsUpToLen_iff (α : Type) [FinEnum α] (n : ℕ) (w : List α) :
    w ∈ wordsUpToLen α n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero =>
    simp only [wordsUpToLen, List.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
  | succ n ih =>
    simp only [wordsUpToLen, List.mem_cons, List.mem_flatMap, List.mem_map, FinEnum.mem_toList,
      true_and]
    cases w with
    | nil => simp
    | cons a rest =>
      simp only [reduceCtorEq, false_or, List.cons.injEq, List.length_cons]
      constructor
      · rintro ⟨w', hw', b, rfl, rfl⟩
        have := (ih w').mp hw'; omega
      · intro hlen
        exact ⟨rest, (ih rest).mpr (by omega), a, rfl, rfl⟩

/-- Computable list of all well-matched words over `V` of length at most `n`. -/
def wellMatchedWordsUpToLen {α : Type} [FinEnum α] (V : VPAlphabet α) (n : ℕ) :
    List (WellMatchedWord V) :=
  (wordsUpToLen α n).filterMap fun w =>
    if h : WellMatched V w then some ⟨w, h⟩ else none

theorem mem_wellMatchedWordsUpToLen_iff {α : Type} [FinEnum α] (V : VPAlphabet α) (n : ℕ)
    (w : WellMatchedWord V) :
    w ∈ wellMatchedWordsUpToLen V n ↔ w.val.length ≤ n := by
  simp only [wellMatchedWordsUpToLen, List.mem_filterMap, mem_wordsUpToLen_iff]
  constructor
  · rintro ⟨l, hlen, hopt⟩
    split_ifs at hopt with hwm
    injection hopt with heq; subst heq; exact hlen
  · intro hlen
    exact ⟨w.val, hlen, by simp only [w.prop, ↓reduceDIte]⟩

/-- Computable vertically visibly pushdown grammar $G_e$ witnessing that $N_e$ is an intermediate
VPL (`longversion.tex:5888–5903`). -/
@[expose] def computeVVPG {α R : Type} [FinEnum α] [DecidableEq α]
    [Monoid R] {V : VPAlphabet α} {E : ExtAlgebra R}
    [FinEnum E.O] [DecidableEq E.O] (f : FreeExtHom V E) (e : E.O) (n : ℕ) :
    VertVPGrammar (upsilonVPAlphabet V) :=
  let : Fintype E.O := Fintype.ofEquiv (Fin (FinEnum.card E.O)) (FinEnum.equiv.symm)
  let wmList := wellMatchedWordsUpToLen V n
  let calls := (FinEnum.toList α).filterMap fun a =>
    if h : V.IsCall a then some (⟨a, h⟩ : { a : α // V.IsCall a }) else none
  let rets := (FinEnum.toList α).filterMap fun b =>
    if h : V.IsRet b then some (⟨b, h⟩ : { b : α // V.IsRet b }) else none
  let stepRules : List (ContextFreeRule (UpsilonAlpha α) E.O) :=
    (FinEnum.toList E.O).flatMap fun s =>
      wmList.flatMap fun x₁ => wmList.flatMap fun x₂ =>
      wmList.flatMap fun y₁ => wmList.flatMap fun y₂ =>
      calls.flatMap fun a => rets.map fun b =>
        let cStep : Context V :=
          Context.ofPair x₁ y₁ * Context.ofCallRet a.2 b.2 * Context.ofPair x₂ y₂
        let g : E.O := s * f.toFunO cStep
        let lhs : List (UpsilonAlpha α) := tildeWord x₁.val ++ [.orig a.1] ++ tildeWord x₂.val
        let rhs : List (UpsilonAlpha α) := barWord y₂.val ++ [.orig b.1] ++ barWord y₁.val
        ⟨s, lhs.map Symbol.terminal ++ [Symbol.nonterminal g] ++ rhs.map Symbol.terminal⟩
  { cfg := {
      NT := E.O
      initial := e
      rules := (⟨e, []⟩ :: stepRules).toFinset
    }
    ntFintype := inferInstance
    ntDecidableEq := inferInstance
    initial_eps := by simp
    rules_spec := by
      intro r hr
      simp only [List.mem_toFinset, List.mem_cons] at hr
      rcases hr with rfl | hstep
      · exact Or.inl rfl
      · right
        simp only [stepRules, List.mem_flatMap, List.mem_map] at hstep
        obtain ⟨s, _, x₁, _, x₂, _, y₁, _, y₂, _, a, _, b, _, rfl⟩ := hstep
        let lhs : List (UpsilonAlpha α) := tildeWord x₁.val ++ [.orig a.1] ++ tildeWord x₂.val
        let rhs : List (UpsilonAlpha α) := barWord y₂.val ++ [.orig b.1] ++ barWord y₁.val
        refine ⟨lhs, rhs, s * f.toFunO
          (Context.ofPair x₁ y₁ * Context.ofCallRet a.2 b.2 * Context.ofPair x₂ y₂), rfl,
          ?_, ?_, ?_⟩
        · have h1 : WellMatched (upsilonVPAlphabet V) (tildeWord x₁.val) :=
            wellMatched_tildeWord V x₁.val
          have h2 : WellMatched (upsilonVPAlphabet V) (tildeWord x₂.val ++ barWord y₂.val) :=
            .append (wellMatched_tildeWord V x₂.val) (wellMatched_barWord V y₂.val)
          have h3 : WellMatched (upsilonVPAlphabet V)
              ([.orig a.1] ++ (tildeWord x₂.val ++ barWord y₂.val) ++ [.orig b.1]) :=
            .wrap (V := upsilonVPAlphabet V) a.2 b.2 h2
          have h4 := WellMatched.append (WellMatched.append h1 h3) (wellMatched_barWord V y₁.val)
          simpa [lhs, rhs, List.append_assoc] using h4
        · refine ⟨fun u hu => ?_, .orig a.1, by simp [lhs], a.2⟩
          simp only [lhs, tildeWord, List.mem_append, List.mem_map, List.mem_singleton] at hu
          rcases hu with (⟨_, _, rfl⟩ | rfl) | ⟨_, _, rfl⟩
          · intro h; cases h
          · intro h; change V.kind a.1 = .ret at h; have ha2 : V.kind a.1 = .call := a.2
            rw [ha2] at h; cases h
          · intro h; cases h
        · refine ⟨fun v hv => ?_, .orig b.1, by simp [rhs], b.2⟩
          simp only [rhs, barWord, List.mem_append, List.mem_map, List.mem_singleton] at hv
          rcases hv with (⟨_, _, rfl⟩ | rfl) | ⟨_, _, rfl⟩
          · intro h; cases h
          · intro h; change V.kind b.1 = .call at h; have hb2 : V.kind b.1 = .ret := b.2
            rw [hb2] at h; cases h
          · intro h; cases h }

/-- Semantic characterization of the rules of `computeVVPG f e n`. -/
theorem computeVVPG_mem_rules_iff {α R : Type} [FinEnum α] [DecidableEq α]
    [Monoid R] {V : VPAlphabet α} {E : ExtAlgebra R}
    [FinEnum E.O] [DecidableEq E.O] (f : FreeExtHom V E) (e : E.O) (n : ℕ)
    (r : ContextFreeRule (UpsilonAlpha α) E.O) :
    r ∈ (computeVVPG f e n).cfg.rules ↔
      r = ⟨e, []⟩ ∨
      ∃ (s : E.O) (x₁ x₂ y₁ y₂ : WellMatchedWord V)
        (a : { a : α // V.IsCall a }) (b : { b : α // V.IsRet b }),
        x₁.val.length ≤ n ∧ x₂.val.length ≤ n ∧ y₁.val.length ≤ n ∧ y₂.val.length ≤ n ∧
        r = ⟨s, (tildeWord x₁.val ++ [UpsilonAlpha.orig a.1] ++ tildeWord x₂.val).map
            Symbol.terminal ++
          [Symbol.nonterminal (s * f.toFunO
            (Context.ofPair x₁ y₁ * Context.ofCallRet a.2 b.2 * Context.ofPair x₂ y₂))] ++
          (barWord y₂.val ++ [UpsilonAlpha.orig b.1] ++ barWord y₁.val).map Symbol.terminal⟩ := by
  refine List.mem_toFinset.trans ?_
  simp only [List.mem_cons, List.mem_flatMap, List.mem_map,
    FinEnum.mem_toList, true_and, mem_wellMatchedWordsUpToLen_iff, List.mem_filterMap]
  constructor
  · rintro (rfl | ⟨s, x₁, hx₁, x₂, hx₂, y₁, hy₁, y₂, hy₂, a, ⟨a', ha'⟩, b, ⟨b', hb'⟩, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨s, x₁, x₂, y₁, y₂, a, b, hx₁, hx₂, hy₁, hy₂, rfl⟩
  · rintro (rfl | ⟨s, x₁, x₂, y₁, y₂, a, b, hx₁, hx₂, hy₁, hy₂, rfl⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨s, x₁, hx₁, x₂, hx₂, y₁, hy₁, y₂, hy₂, a, ⟨a.1, by simp [a.2]⟩,
        b, ⟨b.1, by simp [b.2]⟩, rfl⟩

end Papers.arxiv_2302_13116
