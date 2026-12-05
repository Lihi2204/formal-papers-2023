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

public import Papers.arxiv_2309_02749.CFGDefs
import Mathlib.Computability.EpsilonNFA
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Section 3 (Part 2): Regularity of `L(G, ≤ c)` and `DNREG(1) = REG`

Regularity of bounded-non-regularity slices `L(G, ≤ c)` and the equality `DNREG(1) = REG` from
Section 3 of Victor Mitrana and Mihaela Păun, *"On the Degree of Extension of Some Models
Defining Non-Regular Languages"* (`arXiv:2309.02749`, `main.tex:211-217`).

## Main definitions

* `Papers.arxiv_2309_02749.activeNTs`: finite set of active nonterminals of a CFG `G`.
* `Papers.arxiv_2309_02749.cfgOfDFA`: right-linear CFG equivalent to a finite DFA (using only
  regular rules, so `dnreg = 0`).

## Main results

* `isRegular_langBoundedDnreg`: `L(G, ≤ c)` is regular for every CFG `G` and every `c : ℕ`.
* `dnreg_one_eq_reg` (Theorem, `main.tex:215-217`): `DNREG(1) = REG`.
-/

public section

namespace Papers.arxiv_2309_02749

/-! ### Regular-language closure helpers via `εNFA` -/

/-- The empty language `0` is regular. -/
theorem isRegular_zero {T : Type*} : Language.IsRegular (0 : Language T) := by
  refine ⟨Unit, inferInstance, ⟨fun _ _ ↦ (), (), ∅⟩, ?_⟩
  ext w; simp [DFA.mem_accepts]

/-- The singleton empty-word language `1 = {[]}` is regular. -/
theorem isRegular_one {T : Type*} : Language.IsRegular (1 : Language T) := by
  refine ⟨Bool, inferInstance, ⟨fun _ _ ↦ false, true, {true}⟩, ?_⟩
  ext w
  cases w with
  | nil => simp [DFA.mem_accepts, DFA.eval, Language.mem_one]
  | cons a ws =>
    have hfalse : ∀ u : List T,
        (⟨fun (_ : Bool) (_ : T) ↦ false, true, {true}⟩ : DFA T Bool).evalFrom false u =
          false := by
      intro u; induction u with
      | nil => rfl
      | cons _ _ ih => exact ih
    simp [DFA.mem_accepts, DFA.eval, DFA.evalFrom_cons, hfalse, Language.mem_one]

/-- The singleton one-letter language `{[a]}` is regular. -/
theorem isRegular_singleton_char {T : Type*} (a : T) :
    Language.IsRegular ({[a]} : Language T) := by
  classical
  let D : DFA T (Fin 3) :=
    { start := 0
      accept := {1}
      step s b := if s = 0 ∧ b = a then 1 else 2 }
  refine ⟨Fin 3, inferInstance, D, ?_⟩
  have hdead : ∀ u : List T, D.evalFrom 2 u = 2 := by
    intro u; induction u with
    | nil => rfl
    | cons b bs ih =>
      rw [DFA.evalFrom_cons]
      have : D.step 2 b = 2 := by simp [D]
      rw [this, ih]
  ext w
  cases w with
  | nil => simp [DFA.mem_accepts, DFA.eval, D]
  | cons b bs =>
    rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_cons]
    by_cases hba : b = a
    · subst hba
      have hs : D.step 0 b = 1 := by simp [D]
      rw [hs]
      cases bs with
      | nil => simp [D]
      | cons c cs =>
        rw [DFA.evalFrom_cons]
        have hs2 : D.step 1 c = 2 := by simp [D]
        rw [hs2, hdead]; simp [D]
    · have hs : D.step 0 b = 2 := by simp [D, hba]
      rw [hs, hdead]; simp [D, hba]

/-- Concatenation `L₁ * L₂` of regular languages is regular. -/
theorem isRegular_mul {T : Type*} {L₁ L₂ : Language T}
    (h₁ : L₁.IsRegular) (h₂ : L₂.IsRegular) : (L₁ * L₂).IsRegular := by
  classical
  rcases h₁ with ⟨σ₁, _, D₁, hD₁⟩
  rcases h₂ with ⟨σ₂, _, D₂, hD₂⟩
  let M : εNFA T (σ₁ ⊕ σ₂) :=
    { start := {Sum.inl D₁.start}
      accept := Sum.inr '' D₂.accept
      step s oa :=
        match s, oa with
        | .inl q, some a => {.inl (D₁.step q a)}
        | .inl q, none => if q ∈ D₁.accept then {.inr D₂.start} else ∅
        | .inr q, some a => {.inr (D₂.step q a)}
        | .inr _, none => ∅ }
  have hpath_inr : ∀ {q₁ q₂ : σ₂} {xs : List (Option T)},
      M.IsPath (.inr q₁) (.inr q₂) xs → D₂.evalFrom q₁ xs.reduceOption = q₂ := by
    intro q₁ q₂ xs hp
    induction xs generalizing q₁ with
    | nil => cases hp; rfl
    | cons o rest ih =>
      cases hp with
      | cons t _ _ _ _ hstep hrest =>
        cases o with
        | none => simp [M] at hstep
        | some a =>
          simp only [M, Set.mem_singleton_iff] at hstep
          subst hstep
          simpa [List.reduceOption, DFA.evalFrom_cons] using ih hrest
  have hpath_fwd : ∀ {q₁ : σ₁} {q₂ : σ₂} {xs : List (Option T)},
      M.IsPath (.inl q₁) (.inr q₂) xs →
        ∃ u v : List T, xs.reduceOption = u ++ v ∧
          D₁.evalFrom q₁ u ∈ D₁.accept ∧ D₂.evalFrom D₂.start v = q₂ := by
    intro q₁ q₂ xs hp
    induction xs generalizing q₁ with
    | nil => cases hp
    | cons o rest ih =>
      cases hp with
      | cons t _ _ _ _ hstep hrest =>
        cases o with
        | none =>
          simp only [M] at hstep
          split_ifs at hstep with hacc
          · simp only [Set.mem_singleton_iff] at hstep
            subst hstep
            exact ⟨[], rest.reduceOption, rfl, hacc, hpath_inr hrest⟩
          · simp at hstep
        | some a =>
          simp only [M, Set.mem_singleton_iff] at hstep
          subst hstep
          rcases ih hrest with ⟨u, v, hred, hacc, hev⟩
          exact ⟨a :: u, v, by simpa [List.reduceOption] using hred,
            by simpa [DFA.evalFrom_cons] using hacc, hev⟩
  have hpath_d1 : ∀ (q : σ₁) (u : List T),
      M.IsPath (.inl q) (.inl (D₁.evalFrom q u)) (u.map some) := by
    intro q u; induction u generalizing q with
    | nil => exact εNFA.IsPath.nil _
    | cons a us ih =>
      exact εNFA.IsPath.cons (.inl (D₁.step q a)) _ _ _ _ (by simp [M]) (ih (D₁.step q a))
  have hpath_d2 : ∀ (q : σ₂) (v : List T),
      M.IsPath (.inr q) (.inr (D₂.evalFrom q v)) (v.map some) := by
    intro q v; induction v generalizing q with
    | nil => exact εNFA.IsPath.nil _
    | cons a vs ih =>
      exact εNFA.IsPath.cons (.inr (D₂.step q a)) _ _ _ _ (by simp [M]) (ih (D₂.step q a))
  have heq : M.accepts = L₁ * L₂ := by
    rw [← hD₁, ← hD₂]
    ext w
    rw [εNFA.mem_accepts_iff_exists_path, Language.mem_mul]
    constructor
    · rintro ⟨s₁, s₂, xs, hs₁, hs₂, rfl, hp⟩
      simp only [M, Set.mem_singleton_iff, Set.mem_image] at hs₁ hs₂
      subst hs₁
      rcases hs₂ with ⟨qf, hqf, rfl⟩
      rcases hpath_fwd hp with ⟨u, v, hred, hacc, hev⟩
      exact ⟨u, hacc, v, by simpa [DFA.mem_accepts, DFA.eval, hev] using hqf, hred.symm⟩
    · rintro ⟨u, hu, v, hv, rfl⟩
      refine ⟨.inl D₁.start, .inr (D₂.eval v), u.map some ++ [none] ++ v.map some,
        rfl, ⟨D₂.eval v, hv, rfl⟩, ?_, ?_⟩
      · simp [List.reduceOption]
      · rw [εNFA.isPath_append]
        refine ⟨.inr D₂.start, ?_, hpath_d2 D₂.start v⟩
        rw [εNFA.isPath_append]
        refine ⟨.inl (D₁.eval u), hpath_d1 D₁.start u, ?_⟩
        rw [εNFA.isPath_singleton]
        have hu' : D₁.eval u ∈ D₁.accept := hu
        simp [M, hu']
  rw [← heq]
  exact isRegular_of_εNFA M

private lemma mem_finset_biUnion_lang {T ι : Type*} (s : Finset ι) (f : ι → Language T)
    (w : List T) :
    (w ∈ (⋃ i ∈ s, (f i : Set (List T)) : Language T)) ↔ ∃ i ∈ s, w ∈ f i := by
  change (w ∈ ⋃ i ∈ s, (f i : Set (List T))) ↔ _
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, _, ⟨hi, rfl⟩, hw⟩; exact ⟨i, hi, hw⟩
  · rintro ⟨i, hi, hw⟩; exact ⟨i, f i, ⟨hi, rfl⟩, hw⟩

/-- Finite union of regular languages is regular. -/
theorem isRegular_finset_biUnion {T ι : Type*} (s : Finset ι) (f : ι → Language T)
    (hf : ∀ i ∈ s, (f i).IsRegular) :
    Language.IsRegular (⋃ i ∈ s, (f i : Set (List T)) : Language T) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have heq : (⋃ i ∈ (∅ : Finset ι), (f i : Set (List T)) : Language T) = (0 : Language T) := by
      ext w
      rw [mem_finset_biUnion_lang]
      change (∃ i ∈ (∅ : Finset ι), w ∈ f i) ↔ False
      simp
    rw [heq]; exact isRegular_zero
  | insert a s ha ih =>
    have h1 : (f a).IsRegular := hf a (Finset.mem_insert_self a s)
    let restL : Language T := ⋃ i ∈ s, (f i : Set (List T))
    have h2 : restL.IsRegular :=
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have heq : (⋃ i ∈ insert a s, (f i : Set (List T)) : Language T) = f a + restL := by
      ext w
      rw [mem_finset_biUnion_lang]
      change (∃ i ∈ insert a s, w ∈ f i) ↔ w ∈ f a ∨ w ∈ restL
      have hrest : w ∈ restL ↔ ∃ i ∈ s, w ∈ f i := mem_finset_biUnion_lang s f w
      rw [hrest]
      simp only [Finset.mem_insert]
      constructor
      · rintro ⟨i, rfl | hi, hfi⟩
        · exact Or.inl hfi
        · exact Or.inr ⟨i, hi, hfi⟩
      · rintro (ha' | ⟨i, hi, hfi⟩)
        · exact ⟨a, Or.inl rfl, ha'⟩
        · exact ⟨i, Or.inr hi, hfi⟩
    rw [heq]; exact h1.add h2

/-! ### Active nonterminals and right-linear `εNFA` for `L(G, ≤ c)` -/

/-- Finite set of active nonterminals occurring as `G.initial` or in any rule of `G`. -/
noncomputable def activeNTs {T : Type*} (G : ContextFreeGrammar T) : Finset G.NT := by
  classical
  exact insert G.initial (G.rules.biUnion fun r ↦
    insert r.input (r.output.filterMap fun s ↦ match s with
      | .nonterminal B => some B
      | .terminal _ => none).toFinset)

/-- `G.initial` belongs to `activeNTs G`. -/
theorem initial_mem_activeNTs {T : Type*} (G : ContextFreeGrammar T) :
    G.initial ∈ activeNTs G := by
  classical simp [activeNTs]

/-- The left-hand side of any rule in `G.rules` belongs to `activeNTs G`. -/
theorem input_mem_activeNTs {T : Type*} {G : ContextFreeGrammar T}
    {r : ContextFreeRule T G.NT} (hr : r ∈ G.rules) : r.input ∈ activeNTs G := by
  classical
  simp only [activeNTs, Finset.mem_insert, Finset.mem_biUnion]
  exact Or.inr ⟨r, hr, Or.inl rfl⟩

/-- Every nonterminal on the right-hand side of a rule in `G.rules` belongs to `activeNTs G`. -/
theorem nonterminal_mem_activeNTs {T : Type*} {G : ContextFreeGrammar T}
    {r : ContextFreeRule T G.NT} (hr : r ∈ G.rules) {B : G.NT}
    (hB : Symbol.nonterminal B ∈ r.output) : B ∈ activeNTs G := by
  classical
  simp only [activeNTs, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset,
    List.mem_filterMap]
  exact Or.inr ⟨r, hr, Or.inr ⟨.nonterminal B, hB, rfl⟩⟩

private def regTermPrefix {T N : Type*} : List (Symbol T N) → List T
  | .terminal a :: rest => a :: regTermPrefix rest
  | _ => []

private def regEndNT {T N : Type*} : List (Symbol T N) → Option N
  | [.nonterminal B] => some B
  | .terminal _ :: rest => regEndNT rest
  | _ => none

private def optTail {T N : Type*} : Option N → List (Symbol T N)
  | none => []
  | some B => [Symbol.nonterminal B]

private lemma regTermPrefix_length_le {T N : Type*} (l : List (Symbol T N)) :
    (regTermPrefix l).length ≤ l.length := by
  induction l with
  | nil => simp [regTermPrefix]
  | cons s rest ih => cases s <;> simp [regTermPrefix]; omega

private lemma regTermPrefix_map_terminal {T N : Type*} (w : List T) :
    regTermPrefix (N := N) (w.map Symbol.terminal) = w ∧
    regEndNT (N := N) (w.map Symbol.terminal) = none := by
  induction w with
  | nil => simp [regTermPrefix, regEndNT]
  | cons a ws ih => simp [regTermPrefix, regEndNT, ih.1, ih.2]

private lemma regTermPrefix_map_terminal_append_nt {T N : Type*} (w : List T) (B : N) :
    regTermPrefix (w.map Symbol.terminal ++ [Symbol.nonterminal B]) = w ∧
    regEndNT (w.map Symbol.terminal ++ [Symbol.nonterminal B]) = some B := by
  induction w with
  | nil => simp [regTermPrefix, regEndNT]
  | cons a ws ih => simp [regTermPrefix, regEndNT, ih.1, ih.2]

private lemma regDecomp {T N : Type*} {r : ContextFreeRule T N} (hreg : IsRegularRule r) :
    r.output = (regTermPrefix r.output).map Symbol.terminal ++ optTail (regEndNT r.output) := by
  rcases (isRegularRule_iff r).mp hreg with ⟨w, hw⟩ | ⟨w, B, hw⟩
  · rw [hw]
    rcases regTermPrefix_map_terminal (N := N) w with ⟨h1, h2⟩
    rw [h1, h2]; simp [optTail]
  · rw [hw]
    rcases regTermPrefix_map_terminal_append_nt w B with ⟨h1, h2⟩
    rw [h1, h2]; rfl

private lemma split_terminal_prefix_optTail {T N : Type*} {w w₀ : List T}
    {optB : Option N} {y : List (Symbol T N)}
    (hxy : w.map Symbol.terminal ++ optTail optB = w₀.map Symbol.terminal ++ y) :
    ∃ v : List T, w = w₀ ++ v ∧ y = v.map Symbol.terminal ++ optTail optB := by
  have hlen_le : w₀.length ≤ w.length := by
    by_contra hlt; push Not at hlt
    have hget := congrArg (fun l ↦ l[w.length]?) hxy
    have hL : (w.map Symbol.terminal ++ optTail optB)[w.length]? =
        match optB with | none => none | some B => some (Symbol.nonterminal B) := by
      rw [List.getElem?_append_right (by simp)]
      cases optB <;> simp [optTail]
    have hR : (w₀.map Symbol.terminal ++ y)[w.length]? =
        some (Symbol.terminal (w₀[w.length]'hlt)) := by
      rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_eq_getElem (by simp [hlt])]
      simp
    rw [hL, hR] at hget
    cases optB <;> simp at hget
  have hpref : w.take w₀.length = w₀ := by
    have htk := congrArg (List.take w₀.length) hxy
    rw [List.take_append_of_le_length (by simp [hlen_le]), ← List.map_take] at htk
    have hR : (w₀.map Symbol.terminal ++ y).take w₀.length = w₀.map Symbol.terminal := by simp
    rw [hR] at htk
    exact List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) htk
  have hw_eq : w = w₀ ++ w.drop w₀.length := by
    conv_lhs => rw [← List.take_append_drop w₀.length w, hpref]
  refine ⟨w.drop w₀.length, hw_eq, ?_⟩
  rw [hw_eq, List.map_append, List.append_assoc] at hxy
  exact (List.append_cancel_left hxy).symm

private lemma cfgDeriv_zero_rightLinear_iff {T : Type*} {G : ContextFreeGrammar T} :
    ∀ {A : G.NT} {w : List T} {optB : Option G.NT},
      CFGDeriv G [Symbol.nonterminal A] (w.map Symbol.terminal ++ optTail optB) 0 ↔
      (optB = some A ∧ w = []) ∨
      ∃ r ∈ G.rules, r.input = A ∧ IsRegularRule r ∧
        match regEndNT r.output with
        | none => optB = none ∧ w = regTermPrefix r.output
        | some C => ∃ v : List T, w = regTermPrefix r.output ++ v ∧
            CFGDeriv G [Symbol.nonterminal C] (v.map Symbol.terminal ++ optTail optB) 0 := by
  intro A w optB
  constructor
  · intro h
    rcases h.nonterminal_inv with ⟨heq, _⟩ | ⟨r, hr, hin, ⟨hreg, hrest⟩ | ⟨_, k', hk', _⟩⟩
    · left
      cases optB with
      | none =>
        simp only [optTail, List.append_nil] at heq
        cases w <;> simp at heq
      | some B =>
        cases w with
        | nil =>
          simp only [optTail, List.map_nil, List.nil_append, List.cons.injEq,
            Symbol.nonterminal.injEq, and_true] at heq
          exact ⟨congrArg some heq, rfl⟩
        | cons _ _ => simp [optTail] at heq
    · right
      refine ⟨r, hr, hin, hreg, ?_⟩
      have hdec := regDecomp hreg
      cases hend : regEndNT r.output with
      | none =>
        rw [hend, optTail, List.append_nil] at hdec
        rw [hdec] at hrest
        have hinv := hrest.map_terminal_inv.1
        cases optB with
        | none =>
          simp only [optTail, List.append_nil] at hinv
          exact ⟨rfl, List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hinv⟩
        | some B =>
          have hmem : Symbol.nonterminal B ∈ (regTermPrefix r.output).map Symbol.terminal := by
            rw [← hinv]; simp [optTail]
          simp at hmem
      | some C =>
        rw [hend, optTail] at hdec
        rw [hdec] at hrest
        rcases hrest.append_split with ⟨x, y, k₁, k₂, hk, hx, hy, hxy⟩
        have hk₂ : k₂ = 0 := by omega
        subst hk₂
        have hx_eq := hx.map_terminal_inv.1
        subst hx_eq
        rcases split_terminal_prefix_optTail hxy with ⟨v, hw_eq, hy_eq⟩
        exact ⟨v, hw_eq, by rwa [← hy_eq]⟩
    · omega
  · rintro (⟨rfl, rfl⟩ | ⟨r, hr, rfl, hreg, hmatch⟩)
    · exact CFGDeriv.refl _
    · have hdec := regDecomp hreg
      cases hend : regEndNT r.output with
      | none =>
        rw [hend, optTail, List.append_nil] at hdec
        rw [hend] at hmatch
        rcases hmatch with ⟨rfl, rfl⟩
        have h1 := CFGDeriv.single_reg hr hreg
        rw [hdec] at h1
        simpa [optTail] using h1
      | some C =>
        rw [hend, optTail] at hdec
        rw [hend] at hmatch
        rcases hmatch with ⟨v, rfl, hv⟩
        have h1 := CFGDeriv.single_reg hr hreg
        rw [hdec] at h1
        have h2 := hv.append_left ((regTermPrefix r.output).map Symbol.terminal)
        simpa [List.map_append, List.append_assoc] using h1.trans h2

private theorem isRegular_cfgDeriv_zero {T : Type*} (G : ContextFreeGrammar T)
    (A : G.NT) (hA : A ∈ activeNTs G) (optB : Option G.NT)
    (hB : ∀ B, optB = some B → B ∈ activeNTs G) :
    Language.IsRegular ({ w : List T | CFGDeriv G [Symbol.nonterminal A]
        (w.map Symbol.terminal ++ optTail optB) 0 } : Language T) := by
  classical
  let σ := Option { X : G.NT // X ∈ activeNTs G } ⊕
    Σ r : { r : ContextFreeRule T G.NT // r ∈ G.rules }, Fin (r.val.output.length + 1)
  let accOpt : Option { X : G.NT // X ∈ activeNTs G } :=
    match optB with
    | none => none
    | some B => some ⟨B, hB B rfl⟩
  let M : εNFA T σ :=
    { start := {Sum.inl (some ⟨A, hA⟩)}
      accept := {Sum.inl accOpt}
      step s oa :=
        match s, oa with
        | .inl (some ⟨X, _⟩), none =>
          { t | ∃ r : { r // r ∈ G.rules }, r.val.input = X ∧ IsRegularRule r.val ∧
              t = .inr ⟨r, ⟨0, Nat.zero_lt_succ _⟩⟩ }
        | .inl _, _ => ∅
        | .inr ⟨r, i⟩, some a =>
          { t | ∃ h : i.val < (regTermPrefix r.val.output).length,
              (regTermPrefix r.val.output)[i.val]'h = a ∧
              t = .inr ⟨r, ⟨i.val + 1, by
                have := regTermPrefix_length_le r.val.output; omega⟩⟩ }
        | .inr ⟨r, i⟩, none =>
          if i.val = (regTermPrefix r.val.output).length ∧ IsRegularRule r.val then
            match regEndNT r.val.output with
            | none => {Sum.inl none}
            | some C =>
              if hC : C ∈ activeNTs G then {Sum.inl (some ⟨C, hC⟩)} else ∅
          else ∅ }
  have hchain_fwd : ∀ (r : { r // r ∈ G.rules }) (hr_reg : IsRegularRule r.val)
      (i : Fin (r.val.output.length + 1)) (hi : i.val ≤ (regTermPrefix r.val.output).length)
      (xs : List (Option T)),
      M.IsPath (.inr ⟨r, i⟩) (.inl accOpt) xs →
      ∃ (target : Option { X // X ∈ activeNTs G }) (xs_rest : List (Option T)),
        (match regEndNT r.val.output with
          | none => target = none
          | some C => ∃ hC, target = some ⟨C, hC⟩) ∧
        xs.reduceOption = (regTermPrefix r.val.output).drop i.val ++ xs_rest.reduceOption ∧
        xs_rest.length < xs.length ∧
        M.IsPath (.inl target) (.inl accOpt) xs_rest := by
    intro r hr_reg i hi xs hp
    have hrec : ∀ (d : ℕ) (i : Fin (r.val.output.length + 1))
        (hd : (regTermPrefix r.val.output).length - i.val = d)
        (hi : i.val ≤ (regTermPrefix r.val.output).length) (xs : List (Option T)),
        M.IsPath (.inr ⟨r, i⟩) (.inl accOpt) xs →
        ∃ (target : Option { X // X ∈ activeNTs G }) (xs_rest : List (Option T)),
          (match regEndNT r.val.output with
            | none => target = none
            | some C => ∃ hC, target = some ⟨C, hC⟩) ∧
          xs.reduceOption = (regTermPrefix r.val.output).drop i.val ++ xs_rest.reduceOption ∧
          xs_rest.length < xs.length ∧
          M.IsPath (.inl target) (.inl accOpt) xs_rest := by
      intro d; induction d with
      | zero =>
        intro i hd hi xs hp
        have hi_eq : i.val = (regTermPrefix r.val.output).length := by omega
        cases xs with
        | nil => cases hp
        | cons o rest =>
          cases hp with
          | cons s' _ _ _ _ hstep hrest =>
            cases o with
            | some a =>
              rcases hstep with ⟨hlt, _, _⟩; omega
            | none =>
              simp only [M, hi_eq, hr_reg, and_self, ↓reduceIte] at hstep
              cases hend : regEndNT r.val.output with
              | none =>
                rw [hend] at hstep
                simp only [Set.mem_singleton_iff] at hstep
                subst hstep
                refine ⟨none, rest, rfl, ?_, by simp, hrest⟩
                simp [List.drop_eq_nil_of_le (le_of_eq hi_eq.symm), List.reduceOption]
              | some C =>
                rw [hend] at hstep
                have hdec := regDecomp hr_reg
                rw [hend, optTail] at hdec
                have hC : C ∈ activeNTs G :=
                  nonterminal_mem_activeNTs r.property (by rw [hdec]; simp)
                simp only [hC, ↓reduceDIte, Set.mem_singleton_iff] at hstep
                subst hstep
                refine ⟨some ⟨C, hC⟩, rest, ⟨hC, rfl⟩, ?_, by simp, hrest⟩
                simp [List.drop_eq_nil_of_le (le_of_eq hi_eq.symm), List.reduceOption]
      | succ d' ih =>
        intro i hd hi xs hp
        have hlt : i.val < (regTermPrefix r.val.output).length := by omega
        cases xs with
        | nil => cases hp
        | cons o rest =>
          cases hp with
          | cons s' _ _ _ _ hstep hrest =>
            cases o with
            | none =>
              simp only [M] at hstep
              split_ifs at hstep with hc
              · omega
              · simp at hstep
            | some a =>
              rcases hstep with ⟨h_lt, ha, rfl⟩
              have hi_next : i.val + 1 ≤ (regTermPrefix r.val.output).length := by omega
              rcases ih ⟨i.val + 1, by have := regTermPrefix_length_le r.val.output; omega⟩
                (by dsimp; omega) hi_next rest hrest
                with ⟨target, xs_rest, htar, hred, hlen, hp_rest⟩
              refine ⟨target, xs_rest, htar, ?_, by simp; omega, hp_rest⟩
              rw [List.drop_eq_getElem_cons hlt, ← ha, List.cons_append]
              rw [List.reduceOption_cons_of_some, hred]
    exact hrec ((regTermPrefix r.val.output).length - i.val) i rfl hi xs hp
  have hfwd : ∀ (n : ℕ) (xs : List (Option T)) (hxs : xs.length ≤ n)
      (s_opt : Option { X // X ∈ activeNTs G }),
      M.IsPath (.inl s_opt) (.inl accOpt) xs →
      match s_opt with
      | none => optB = none ∧ xs.reduceOption = []
      | some ⟨X, _⟩ =>
        CFGDeriv G [Symbol.nonterminal X]
          (xs.reduceOption.map Symbol.terminal ++ optTail optB) 0 := by
    intro n; induction n with
    | zero =>
      intro xs hxs s_opt hp
      cases xs with
      | nil =>
        cases hp
        cases optB with
        | none => exact ⟨rfl, rfl⟩
        | some B => exact CFGDeriv.refl _
      | cons _ _ => simp at hxs
    | succ n' ih =>
      intro xs hxs s_opt hp
      cases xs with
      | nil =>
        cases hp
        cases optB with
        | none => exact ⟨rfl, rfl⟩
        | some B => exact CFGDeriv.refl _
      | cons o rest =>
        cases hp with
        | cons s' _ _ _ _ hstep hrest =>
          cases s_opt with
          | none => cases o <;> simp [M] at hstep
          | some X =>
            cases o with
            | some a => simp [M] at hstep
            | none =>
              rcases hstep with ⟨r, hin, hreg, rfl⟩
              rcases hchain_fwd r hreg ⟨0, Nat.zero_lt_succ _⟩ (Nat.zero_le _) rest hrest
                with ⟨target, xs_rest, htar, hred, hlen_lt, hp_rest⟩
              have hlen_le : xs_rest.length ≤ n' := by simp at hxs; omega
              have hih := ih xs_rest hlen_le target hp_rest
              dsimp only
              rw [cfgDeriv_zero_rightLinear_iff]
              right
              refine ⟨r.val, r.property, hin, hreg, ?_⟩
              cases hend : regEndNT r.val.output with
              | none =>
                rw [hend] at htar; subst htar
                rcases hih with ⟨hopt, hred0⟩
                refine ⟨hopt, ?_⟩
                rw [List.reduceOption_cons_of_none, hred, hred0]; simp
              | some C =>
                rw [hend] at htar
                rcases htar with ⟨hC, rfl⟩
                exact ⟨xs_rest.reduceOption, by simpa [List.reduceOption] using hred, hih⟩
  have hchain_back : ∀ (r : { r // r ∈ G.rules }) (hr_reg : IsRegularRule r.val)
      (target : Option { X // X ∈ activeNTs G }),
      (match regEndNT r.val.output with
        | none => target = none
        | some C => ∃ hC, target = some ⟨C, hC⟩) →
      M.IsPath (.inr ⟨r, ⟨0, Nat.zero_lt_succ _⟩⟩) (.inl target)
        ((regTermPrefix r.val.output).map some ++ [none]) := by
    intro r hr_reg target htar
    let w := regTermPrefix r.val.output
    have hw_len : w.length ≤ r.val.output.length := regTermPrefix_length_le r.val.output
    have hrec : ∀ (k : ℕ) (hk : k ≤ w.length),
        M.IsPath (.inr ⟨r, ⟨w.length - k, by omega⟩⟩)
          (.inl target) ((w.drop (w.length - k)).map some ++ [none]) := by
      intro k; induction k with
      | zero =>
        intro _
        simp only [Nat.sub_zero, List.drop_length, List.map_nil, List.nil_append]
        rw [εNFA.isPath_singleton]
        dsimp only [M]
        have hcond : w.length = (regTermPrefix r.val.output).length ∧ IsRegularRule r.val :=
          ⟨rfl, hr_reg⟩
        split_ifs
        cases hend : regEndNT r.val.output with
        | none => rw [hend] at htar; subst htar; rfl
        | some C =>
          rw [hend] at htar; rcases htar with ⟨hC, rfl⟩
          simp [hC]
      | succ k' ih =>
        intro hk
        have hlt : w.length - (k' + 1) < w.length := by omega
        rw [List.drop_eq_getElem_cons hlt, List.map_cons, List.cons_append]
        have hidx_eq : w.length - (k' + 1) + 1 = w.length - k' := by omega
        rw [hidx_eq]
        refine εNFA.IsPath.cons (.inr ⟨r, ⟨w.length - k', by omega⟩⟩) _ _ _ _ ?_ (ih (by omega))
        refine ⟨hlt, rfl, ?_⟩
        congr 1
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
    simpa using hrec w.length le_rfl
  have hback_aux : ∀ {u v : List (Symbol T G.NT)} {k : ℕ}, CFGDeriv G u v k → k = 0 →
      ∀ (u₀ w : List T) (X : G.NT) (hX : X ∈ activeNTs G),
        u = u₀.map Symbol.terminal ++ [Symbol.nonterminal X] →
        v = (u₀ ++ w).map Symbol.terminal ++ optTail optB →
        ∃ xs : List (Option T), xs.reduceOption = w ∧
          M.IsPath (.inl (some ⟨X, hX⟩)) (.inl accOpt) xs := by
    intro u v k hd
    induction hd with
    | refl _ =>
      intro _ u₀ w X hX hu hv
      rw [hu, List.map_append, List.append_assoc] at hv
      have htail := List.append_cancel_left hv
      cases optB with
      | none =>
        simp only [optTail, List.append_nil] at htail
        have hmem : Symbol.nonterminal X ∈ w.map Symbol.terminal := by rw [← htail]; simp
        simp at hmem
      | some B =>
        cases w with
        | nil =>
          simp only [optTail, List.map_nil, List.nil_append, List.cons.injEq,
            Symbol.nonterminal.injEq, and_true] at htail
          subst htail
          exact ⟨[], rfl, εNFA.IsPath.nil _⟩
        | cons _ _ => simp [optTail] at htail
    | @reg r _ _ _ _ hr hreg hrew hrest ih =>
      intro hk u₀ w X hX hu hv
      rcases hrew.exists_parts with ⟨p, q, hpq, rfl⟩
      rw [hu] at hpq
      have hparts : p = u₀.map Symbol.terminal ∧ q = [] ∧ r.input = X := by
        have hlen_p : p.length = u₀.length := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hget := congrArg (fun l ↦ l[p.length]?) hpq
            rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_eq_getElem (by simp [hlt]),
              List.append_assoc, List.getElem?_append_right le_rfl] at hget
            simp at hget
          · have hlen_tot := congrArg List.length hpq
            simp only [List.length_append, List.length_map, List.length_singleton] at hlen_tot
            omega
        have hp_eq : p = u₀.map Symbol.terminal := by
          have htk := congrArg (List.take u₀.length) hpq
          rw [List.take_left' (by simp), List.append_assoc,
            List.take_left' (by omega)] at htk
          exact htk.symm
        subst hp_eq
        rw [List.append_assoc] at hpq
        have htail := List.append_cancel_left hpq
        cases q with
        | nil =>
          simp only [List.singleton_append, List.cons.injEq, Symbol.nonterminal.injEq,
            and_true] at htail
          exact ⟨rfl, rfl, htail.symm⟩
        | cons _ _ => simp at htail
      rcases hparts with ⟨rfl, rfl, rfl⟩
      simp only [List.append_nil] at hrest
      have hdec := regDecomp hreg
      cases hend : regEndNT r.output with
      | none =>
        rw [hend, optTail, List.append_nil] at hdec
        rw [hdec, ← List.map_append] at hrest
        have hinv := hrest.map_terminal_inv.1
        rw [hv] at hinv
        cases optB with
        | none =>
          simp only [optTail, List.append_nil] at hinv
          have hlist := List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hinv
          have hw_eq : w = regTermPrefix r.output := List.append_cancel_left hlist
          subst hw_eq
          refine ⟨none :: ((regTermPrefix r.output).map some ++ [none]),
            by simp [List.reduceOption], ?_⟩
          refine εNFA.IsPath.cons (.inr ⟨⟨r, hr⟩, ⟨0, Nat.zero_lt_succ _⟩⟩) _ _ _ _
            ⟨⟨r, hr⟩, rfl, hreg, rfl⟩ ?_
          simpa [accOpt] using hchain_back ⟨r, hr⟩ hreg none (by rw [hend])
        | some B =>
          have hmem : Symbol.nonterminal B ∈
              (u₀ ++ regTermPrefix r.output).map Symbol.terminal := by
            rw [← hinv]; simp [optTail]
          simp at hmem
      | some C =>
        rw [hend, optTail] at hdec
        rw [hdec, ← List.append_assoc, ← List.map_append] at hrest
        have hC : C ∈ activeNTs G := nonterminal_mem_activeNTs hr (by rw [hdec]; simp)
        rcases hrest.append_split with ⟨x, y, _, _, _, hx, _, hxy⟩
        have hx_eq := hx.map_terminal_inv.1
        subst hx_eq
        rw [hv, List.map_append, List.append_assoc] at hxy
        rw [List.map_append, List.append_assoc] at hxy
        have hxy' := List.append_cancel_left hxy
        rcases split_terminal_prefix_optTail hxy' with ⟨w', hw_eq, _⟩
        have hv' := hv
        rw [hw_eq, ← List.append_assoc] at hv'
        have hmid : List.map Symbol.terminal u₀ ++ r.output ++ [] =
            List.map Symbol.terminal (u₀ ++ regTermPrefix r.output) ++ [Symbol.nonterminal C] := by
          rw [List.append_nil, List.map_append, List.append_assoc]
          exact congrArg (List.map Symbol.terminal u₀ ++ ·) hdec
        rcases ih hk (u₀ ++ regTermPrefix r.output) w' C hC hmid hv' with ⟨xs', hred', hp'⟩
        refine ⟨none :: (((regTermPrefix r.output).map some ++ [none]) ++ xs'), ?_, ?_⟩
        · rw [List.reduceOption_cons_of_none, List.reduceOption_append, List.reduceOption_append,
            hred', hw_eq]; simp [List.reduceOption]
        · refine εNFA.IsPath.cons (.inr ⟨⟨r, hr⟩, ⟨0, Nat.zero_lt_succ _⟩⟩) _ _ _ _
            ⟨⟨r, hr⟩, rfl, hreg, rfl⟩ ?_
          rw [εNFA.isPath_append]
          exact ⟨.inl (some ⟨C, hC⟩),
            hchain_back ⟨r, hr⟩ hreg (some ⟨C, hC⟩) (by rw [hend]; exact ⟨hC, rfl⟩), hp'⟩
    | nonreg _ _ _ _ _ => intro hk; omega
  have heq : M.accepts =
      { w : List T | CFGDeriv G [Symbol.nonterminal A]
          (w.map Symbol.terminal ++ optTail optB) 0 } := by
    ext w
    rw [εNFA.mem_accepts_iff_exists_path]
    constructor
    · rintro ⟨s₁, s₂, xs, hs₁, hs₂, rfl, hp⟩
      simp only [M, Set.mem_singleton_iff] at hs₁ hs₂
      subst hs₁; subst hs₂
      exact hfwd xs.length xs le_rfl (some ⟨A, hA⟩) hp
    · intro hd
      rcases hback_aux hd rfl [] w A hA rfl (by simp) with ⟨xs, hred, hp⟩
      exact ⟨.inl (some ⟨A, hA⟩), .inl accOpt, xs, rfl, rfl, hred, hp⟩
  rw [← heq]
  exact isRegular_of_εNFA M

/-! ### Regularity of `L(G, ≤ c)` and `DNREG(1) = REG` (`main.tex:211-217`) -/

private def boundedLangFrom {T : Type*} (G : ContextFreeGrammar T)
    (s : Symbol T G.NT) (c : ℕ) : Language T :=
  { w | ∃ k ≤ c, CFGDeriv G [s] (w.map Symbol.terminal) k }

private def boundedLangList {T : Type*} (G : ContextFreeGrammar T) :
    List (Symbol T G.NT) → ℕ → Language T
  | [], _ => 1
  | s :: rest, c =>
    (⋃ k ∈ Finset.range (c + 1),
      ((boundedLangFrom G s k * boundedLangList G rest (c - k)) : Set (List T)))

private lemma mem_boundedLangList_iff {T : Type*} (G : ContextFreeGrammar T)
    (ss : List (Symbol T G.NT)) (c : ℕ) (w : List T) :
    w ∈ boundedLangList G ss c ↔ ∃ k ≤ c, CFGDeriv G ss (w.map Symbol.terminal) k := by
  induction ss generalizing c w with
  | nil =>
    simp only [boundedLangList, Language.mem_one]
    constructor
    · rintro rfl; exact ⟨0, Nat.zero_le _, CFGDeriv.refl []⟩
    · rintro ⟨_, _, hd⟩
      have h := hd.map_terminal_inv (w := [])
      cases w with
      | nil => rfl
      | cons _ _ => simp at h
  | cons s rest ih =>
    change (w ∈ (⋃ k ∈ Finset.range (c + 1),
        ((boundedLangFrom G s k * boundedLangList G rest (c - k)) : Set (List T)) : Language T)) ↔ _
    rw [mem_finset_biUnion_lang]
    constructor
    · rintro ⟨k, hk, hmem⟩
      rw [Finset.mem_range] at hk
      rcases Language.mem_mul.mp hmem with ⟨u, hu, v, hv, rfl⟩
      rcases hu with ⟨k₁, hk₁, hdu⟩
      rcases (ih (c - k) v).mp hv with ⟨k₂, hk₂, hdv⟩
      refine ⟨k₁ + k₂, by omega, ?_⟩
      simpa [List.map_append] using hdu.append hdv
    · rintro ⟨k, hk, hd⟩
      have hsplit := CFGDeriv.append_split (u := [s]) (v := rest) hd
      rcases hsplit with ⟨x, y, k₁, k₂, rfl, hx, hy, hxy⟩
      have hterm : ∀ {z₁ z₂ : List (Symbol T G.NT)},
          w.map Symbol.terminal = z₁ ++ z₂ →
          ∃ u v : List T, w = u ++ v ∧ z₁ = u.map Symbol.terminal ∧ z₂ = v.map Symbol.terminal := by
        intro z₁ z₂ heq
        refine ⟨w.take z₁.length, w.drop z₁.length, (List.take_append_drop _ _).symm, ?_, ?_⟩
        · have h1 := congrArg (List.take z₁.length) heq
          rw [List.take_left, ← List.map_take] at h1; exact h1.symm
        · have h2 := congrArg (List.drop z₁.length) heq
          rw [List.drop_left, ← List.map_drop] at h2; exact h2.symm
      rcases hterm hxy with ⟨u, v, rfl, rfl, rfl⟩
      refine ⟨k₁, Finset.mem_range.mpr (by omega), Language.mem_mul.mpr ?_⟩
      exact ⟨u, ⟨k₁, le_rfl, hx⟩, v, (ih (c - k₁) v).mpr ⟨k₂, by omega, hy⟩, rfl⟩

private lemma cast_forest_yield' {T : Type*} {G : ContextFreeGrammar T}
    {s₁ s₂ : List (Symbol T G.NT)} (h : s₁ = s₂) (f : ParseForest G s₁) :
    (h ▸ f).yield = f.yield := by subst h; rfl

private lemma cast_forest_nonregCount' {T : Type*} {G : ContextFreeGrammar T}
    {s₁ s₂ : List (Symbol T G.NT)} (h : s₁ = s₂) (f : ParseForest G s₁) :
    (h ▸ f).nonregCount = f.nonregCount := by subst h; rfl

private lemma cast_forest_size' {T : Type*} {G : ContextFreeGrammar T}
    {s₁ s₂ : List (Symbol T G.NT)} (h : s₁ = s₂) (f : ParseForest G s₁) :
    (h ▸ f).size = f.size := by subst h; rfl

private lemma parseTree_first_nonreg {T : Type*} {G : ContextFreeGrammar T} {A : G.NT}
    (t : ParseTree G (Symbol.nonterminal A)) (ht : 1 ≤ t.nonregCount) :
    ∃ (B : G.NT) (r : ContextFreeRule T G.NT) (u v : List T),
      r ∈ G.rules ∧ r.input = B ∧ ¬ IsRegularRule r ∧
      t.yield = u ++ v ∧
      CFGDeriv G [Symbol.nonterminal A] (u.map Symbol.terminal ++ [Symbol.nonterminal B]) 0 ∧
      ∃ k ≤ t.nonregCount - 1, CFGDeriv G r.output (v.map Symbol.terminal) k := by
  have hrec : ∀ (s : ℕ) {A : G.NT} (t : ParseTree G (Symbol.nonterminal A)),
      t.size ≤ s → 1 ≤ t.nonregCount →
      ∃ (B : G.NT) (r : ContextFreeRule T G.NT) (u v : List T),
        r ∈ G.rules ∧ r.input = B ∧ ¬ IsRegularRule r ∧
        t.yield = u ++ v ∧
        CFGDeriv G [Symbol.nonterminal A] (u.map Symbol.terminal ++ [Symbol.nonterminal B]) 0 ∧
        ∃ k ≤ t.nonregCount - 1, CFGDeriv G r.output (v.map Symbol.terminal) k := by
    intro s; induction s with
    | zero => intro _ t hs; cases t with | node _ _ _ => simp [ParseTree.size_node] at hs
    | succ s' ih =>
      intro A t hs ht
      cases t with
      | node r hr ch =>
        by_cases hreg : IsRegularRule r
        · have hdec := regDecomp hreg
          cases hend : regEndNT r.output with
          | none =>
            rw [hend, optTail, List.append_nil] at hdec
            exfalso
            have h0 : ch.nonregCount = 0 := by
              let wy := ch.yield
              let mc := ch.nonregCount
              have hto : CFGDeriv G r.output (wy.map Symbol.terminal) mc := ch.toCFGDeriv
              rw [hdec] at hto
              exact hto.map_terminal_inv.2
            simp only [ParseTree.nonregCount_node, hreg, ↓reduceIte, zero_add] at ht
            omega
          | some C =>
            rw [hend, optTail] at hdec
            let ch' : ParseForest G ((regTermPrefix r.output).map Symbol.terminal ++
                [Symbol.nonterminal C]) := hdec ▸ ch
            let sp := ParseForest.split ((regTermPrefix r.output).map Symbol.terminal) ch'
            have hch'_y : ch'.yield = ch.yield := cast_forest_yield' hdec ch
            have hch'_c : ch'.nonregCount = ch.nonregCount := cast_forest_nonregCount' hdec ch
            have hch'_s : ch'.size = ch.size := cast_forest_size' hdec ch
            have hsp_eq : sp.1.append sp.2 = ch' := ParseForest.append_split _ _
            have hsp1_inv := sp.1.toCFGDeriv.map_terminal_inv
            have hsp1_y : sp.1.yield = regTermPrefix r.output :=
              List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hsp1_inv.1
            have hsp1_c : sp.1.nonregCount = 0 := hsp1_inv.2
            cases hsp2 : sp.2 with
            | cons tC nilF =>
              cases nilF with
              | nil =>
                have htC_c : tC.nonregCount = (ParseTree.node r hr ch).nonregCount := by
                  simp only [ParseTree.nonregCount_node, hreg, ↓reduceIte, zero_add]
                  rw [← hch'_c, ← hsp_eq, ParseForest.nonregCount_append, hsp1_c, zero_add,
                    hsp2, ParseForest.nonregCount_cons, ParseForest.nonregCount_nil, Nat.add_zero]
                have htC_s : tC.size ≤ s' := by
                  have h1 := ParseForest.size_append sp.1 sp.2
                  rw [hsp_eq, hch'_s, hsp2, ParseForest.size_cons, ParseForest.size_nil] at h1
                  simp only [ParseTree.size_node] at hs
                  omega
                rcases ih tC htC_s (by omega) with
                  ⟨B, r₀, u₀, v₀, hr₀, hin₀, hnr₀, hy₀, hd₀, k₀, hk₀, hdk₀⟩
                refine ⟨B, r₀, regTermPrefix r.output ++ u₀, v₀, hr₀, hin₀, hnr₀, ?_, ?_, k₀,
                  by omega, hdk₀⟩
                · simp only [ParseTree.yield_node, ← hch'_y, ← hsp_eq, ParseForest.yield_append,
                    hsp1_y, hsp2, ParseForest.yield_cons, ParseForest.yield_nil, List.append_nil,
                    hy₀, List.append_assoc]
                · have hstep := CFGDeriv.single_reg hr hreg
                  rw [hdec] at hstep
                  simpa [List.map_append, List.append_assoc] using
                    hstep.trans (hd₀.append_left ((regTermPrefix r.output).map Symbol.terminal))
        · refine ⟨r.input, r, [], ch.yield, hr, rfl, hreg, by simp, CFGDeriv.refl _,
            ch.nonregCount, ?_, ch.toCFGDeriv⟩
          simp only [ParseTree.nonregCount_node, hreg, ↓reduceIte]; omega
  exact hrec t.size t le_rfl ht

/-- Regularity of `L(G, ≤ c)` from any active nonterminal `A`. -/
private theorem isRegular_boundedLangFrom {T : Type*} (G : ContextFreeGrammar T) :
    ∀ (c : ℕ) (A : G.NT), A ∈ activeNTs G →
      (boundedLangFrom G (Symbol.nonterminal A) c).IsRegular := by
  classical
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro A hA
    cases c with
    | zero =>
      have heq : boundedLangFrom G (Symbol.nonterminal A) 0 =
          { w : List T | CFGDeriv G [Symbol.nonterminal A]
              (w.map Symbol.terminal ++ optTail none) 0 } := by
        ext w; simp [boundedLangFrom, optTail]
      rw [heq]
      exact isRegular_cfgDeriv_zero G A hA none (fun _ h ↦ by cases h)
    | succ c' =>
      have hlist_reg : ∀ (ss : List (Symbol T G.NT)) (m : ℕ), m ≤ c' →
          (∀ B, Symbol.nonterminal B ∈ ss → B ∈ activeNTs G) →
          (boundedLangList G ss m).IsRegular := by
        intro ss
        induction ss with
        | nil => intro _ _ _; exact isRegular_one
        | cons s rest ihr =>
          intro m hm hss
          refine isRegular_finset_biUnion (Finset.range (m + 1)) _ fun k hk ↦ ?_
          have hk_le : k ≤ m := by simp only [Finset.mem_range] at hk; omega
          have h1 : (boundedLangFrom G s k).IsRegular := by
            cases s with
            | terminal a =>
              have heq : boundedLangFrom G (Symbol.terminal a) k = ({[a]} : Language T) := by
                ext w
                change (∃ m ≤ k, CFGDeriv G [Symbol.terminal a] (w.map Symbol.terminal) m) ↔
                  w = [a]
                constructor
                · rintro ⟨_, _, hd⟩
                  have h := hd.map_terminal_inv (w := [a])
                  exact List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) h.1
                · rintro rfl; exact ⟨0, Nat.zero_le _, CFGDeriv.refl _⟩
              rw [heq]; exact isRegular_singleton_char a
            | nonterminal B =>
              exact ih k (by omega) B (hss B (by simp))
          have h2 : (boundedLangList G rest (m - k)).IsRegular :=
            ihr (m - k) (by omega) (fun B hB ↦ hss B (by simp [hB]))
          exact isRegular_mul h1 h2
      let L0 : Language T := boundedLangFrom G (Symbol.nonterminal A) 0
      have hL0 : L0.IsRegular := ih 0 (Nat.zero_lt_succ c') A hA
      let nonregRules : Finset (ContextFreeRule T G.NT) :=
        G.rules.filter fun r ↦ ¬ IsRegularRule r
      let leftLang : ContextFreeRule T G.NT → Language T := fun r ↦
        { w : List T | CFGDeriv G [Symbol.nonterminal A]
            (w.map Symbol.terminal ++ optTail (some r.input)) 0 }
      let piece : ContextFreeRule T G.NT → Language T := fun r ↦
        leftLang r * boundedLangList G r.output c'
      have hpiece : ∀ r ∈ nonregRules, (piece r).IsRegular := by
        intro r hr
        have hrG : r ∈ G.rules := (Finset.mem_filter.mp hr).1
        have hR : (leftLang r).IsRegular :=
          isRegular_cfgDeriv_zero G A hA (some r.input)
            (fun B hB ↦ by cases hB; exact input_mem_activeNTs hrG)
        have hB : (boundedLangList G r.output c').IsRegular :=
          hlist_reg r.output c' le_rfl (fun B hB ↦ nonterminal_mem_activeNTs hrG hB)
        exact isRegular_mul hR hB
      let U : Language T := ⋃ r ∈ nonregRules, (piece r : Set (List T))
      have hU : U.IsRegular := isRegular_finset_biUnion nonregRules piece hpiece
      have heq : boundedLangFrom G (Symbol.nonterminal A) (c' + 1) = L0 + U := by
        ext w
        change (w ∈ boundedLangFrom G (Symbol.nonterminal A) (c' + 1)) ↔ w ∈ L0 ∨ w ∈ U
        have hUmem : w ∈ U ↔ ∃ r ∈ nonregRules, w ∈ piece r :=
          mem_finset_biUnion_lang nonregRules piece w
        rw [hUmem]
        constructor
        · rintro ⟨k, hk, hd⟩
          cases k with
          | zero => exact Or.inl ⟨0, le_rfl, hd⟩
          | succ k' =>
            right
            rcases cfgDeriv_iff_exists_parseTree.mp hd with ⟨t, rfl, htc⟩
            rcases parseTree_first_nonreg t (by omega) with
              ⟨B, r, u, v, hr, rfl, hnr, hy, hdu, k₀, hk₀, hdv⟩
            refine ⟨r, Finset.mem_filter.mpr ⟨hr, hnr⟩, Language.mem_mul.mpr ?_⟩
            exact ⟨u, hdu, v, (mem_boundedLangList_iff G r.output c' v).mpr ⟨k₀, by omega, hdv⟩,
              hy.symm⟩
        · rintro (⟨k, hk, hd⟩ | ⟨r, hr_mem, hmul⟩)
          · exact ⟨k, by omega, hd⟩
          · rcases Finset.mem_filter.mp hr_mem with ⟨hr, hnr⟩
            rcases Language.mem_mul.mp hmul with ⟨u, hdu, v, hdv_mem, rfl⟩
            rcases (mem_boundedLangList_iff G r.output c' v).mp hdv_mem with ⟨k₀, hk₀, hdv⟩
            refine ⟨k₀ + 1, by omega, ?_⟩
            have hstep : CFGDeriv G [Symbol.nonterminal A]
                (u.map Symbol.terminal ++ r.output) 1 := by
              have h1 := (CFGDeriv.single_nonreg hr hnr).append_left (u.map Symbol.terminal)
              simpa [leftLang, optTail] using hdu.trans h1
            have htot := hstep.trans (hdv.append_left (u.map Symbol.terminal))
            simpa [List.map_append, Nat.add_comm] using htot
      rw [heq]
      exact hL0.add hU

/-- For any context-free grammar `G` and bound `c : ℕ`, `L(G, ≤ c)` is regular (`main.tex:215`). -/
theorem isRegular_langBoundedDnreg {T : Type*} (G : ContextFreeGrammar T) (c : ℕ) :
    (langBoundedDnreg G c).IsRegular := by
  have heq : langBoundedDnreg G c = boundedLangFrom G (Symbol.nonterminal G.initial) c := by
    ext w
    rw [mem_langBoundedDnreg_iff]
    rfl
  rw [heq]
  exact isRegular_boundedLangFrom G c G.initial (initial_mem_activeNTs G)

/-- Rule finset for `cfgOfDFA D`. -/
noncomputable def cfgOfDFARules {T : Type*} {Q : Type} [Fintype T] [Fintype Q]
    (D : DFA T Q) : Finset (ContextFreeRule T Q) := by
  classical
  exact
    (Finset.univ.biUnion fun q : Q ↦
      Finset.univ.image fun a : T ↦
        (⟨q, [Symbol.terminal a, Symbol.nonterminal (D.step q a)]⟩ : ContextFreeRule T Q)) ∪
    ((Finset.univ.filter fun q : Q ↦ q ∈ D.accept).image fun q : Q ↦
      (⟨q, []⟩ : ContextFreeRule T Q))

/-- Standard right-linear CFG equivalent to a finite DFA `D` (`main.tex:215-217`). Every rule is
right-linear (`IsRegularRule`), so `dnreg = 0`. -/
@[expose] noncomputable def cfgOfDFA {T : Type*} {Q : Type} [Fintype T] [Fintype Q]
    (D : DFA T Q) : ContextFreeGrammar T where
  NT := Q
  initial := D.start
  rules := cfgOfDFARules D

private theorem mem_cfgOfDFA_rules_iff {T : Type*} {Q : Type} [Fintype T] [Fintype Q]
    (D : DFA T Q) (r : ContextFreeRule T Q) :
    r ∈ (cfgOfDFA D).rules ↔
      (∃ (q : Q) (a : T), r = ⟨q, [Symbol.terminal a, Symbol.nonterminal (D.step q a)]⟩) ∨
      (∃ q ∈ D.accept, r = ⟨q, []⟩) := by
  classical
  change r ∈ cfgOfDFARules D ↔ _
  unfold cfgOfDFARules
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro (⟨q, a, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact Or.inl ⟨q, a, rfl⟩
    · exact Or.inr ⟨q, hq, rfl⟩
  · rintro (⟨q, a, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact Or.inl ⟨q, a, rfl⟩
    · exact Or.inr ⟨q, hq, rfl⟩

/-- Every rule of `cfgOfDFA D` is regular (right-linear). -/
theorem cfgOfDFA_isRegularRule {T : Type*} {Q : Type} [Fintype T] [Fintype Q]
    (D : DFA T Q) {r : ContextFreeRule T Q} (hr : r ∈ (cfgOfDFA D).rules) :
    IsRegularRule r := by
  rcases (mem_cfgOfDFA_rules_iff D r).mp hr with ⟨q, a, rfl⟩ | ⟨q, _, rfl⟩
  · exact (isRegularRule_iff _).mpr (Or.inr ⟨[a], D.step q a, rfl⟩)
  · exact (isRegularRule_iff _).mpr (Or.inl ⟨[], rfl⟩)

/-- `cfgOfDFA D` generates `D.accepts` with `0` non-regular steps on every accepted word. -/
theorem cfgOfDFA_deriv_iff {T : Type*} {Q : Type} [Fintype T] [Fintype Q]
    (D : DFA T Q) (q : Q) (w : List T) :
    CFGDeriv (cfgOfDFA D) [Symbol.nonterminal q] (w.map Symbol.terminal) 0 ↔
      D.evalFrom q w ∈ D.accept := by
  constructor
  · intro hd
    induction w generalizing q with
    | nil =>
      rcases hd.nonterminal_inv with ⟨hbad, _⟩ | ⟨r, hr, hin, ⟨_, hrest⟩ | ⟨hnr, _⟩⟩
      · simp at hbad
      · rcases (mem_cfgOfDFA_rules_iff D r).mp hr with ⟨q', a, rfl⟩ | ⟨q', hq', rfl⟩
        · dsimp only at hrest
          have hrest' : CFGDeriv (cfgOfDFA D)
              ([Symbol.terminal a] ++ [Symbol.nonterminal (D.step q' a)]) _ 0 := hrest
          have hsp := hrest'.append_split
          rcases hsp with ⟨x, y, _, _, _, hx, _, hxy⟩
          have hx' := hx.map_terminal_inv (w := [a]).1
          subst hx'; simp at hxy
        · simp only at hin; subst hin; exact hq'
      · exact absurd (cfgOfDFA_isRegularRule D hr) hnr
    | cons a ws ih =>
      rcases hd.nonterminal_inv with ⟨hbad, _⟩ | ⟨r, hr, hin, ⟨_, hrest⟩ | ⟨hnr, _⟩⟩
      · simp at hbad
      · rcases (mem_cfgOfDFA_rules_iff D r).mp hr with ⟨q', b, rfl⟩ | ⟨q', _, rfl⟩
        · simp only at hin; subst hin; dsimp only at hrest
          have hrest' : CFGDeriv (cfgOfDFA D)
              ([Symbol.terminal b] ++ [Symbol.nonterminal (D.step q' b)]) _ 0 := hrest
          have hsp := hrest'.append_split
          rcases hsp with ⟨x, y, k₁, k₂, hk, hx, hy, hxy⟩
          have hk₂ : k₂ = 0 := by omega
          subst hk₂
          have hx' := hx.map_terminal_inv (w := [b]).1
          subst hx'
          simp only [List.map_cons, List.map_nil, List.singleton_append, List.cons.injEq,
            Symbol.terminal.injEq] at hxy
          rcases hxy with ⟨rfl, rfl⟩
          rw [DFA.evalFrom_cons]
          exact ih (D.step q' a) hy
        · have hinv := hrest.map_terminal_inv (w := []).1
          simp at hinv
      · exact absurd (cfgOfDFA_isRegularRule D hr) hnr
  · intro hacc
    induction w generalizing q with
    | nil =>
      have hr : (⟨q, []⟩ : ContextFreeRule T Q) ∈ (cfgOfDFA D).rules :=
        (mem_cfgOfDFA_rules_iff D _).mpr (Or.inr ⟨q, hacc, rfl⟩)
      exact CFGDeriv.single_reg hr ((isRegularRule_iff _).mpr (Or.inl ⟨[], rfl⟩))
    | cons a ws ih =>
      rw [DFA.evalFrom_cons] at hacc
      have hr : (⟨q, [Symbol.terminal a, Symbol.nonterminal (D.step q a)]⟩ :
          ContextFreeRule T Q) ∈ (cfgOfDFA D).rules :=
        (mem_cfgOfDFA_rules_iff D _).mpr (Or.inl ⟨q, a, rfl⟩)
      have hstep := CFGDeriv.single_reg hr
        ((isRegularRule_iff _).mpr (Or.inr ⟨[a], D.step q a, rfl⟩))
      have hrest := (ih (D.step q a) hacc).append_left [Symbol.terminal a]
      simpa using hstep.trans hrest

/-- `cfgOfDFA D` generates `D.accepts`. -/
theorem cfgOfDFA_language {T : Type*} {Q : Type} [Fintype T] [Fintype Q] (D : DFA T Q) :
    (cfgOfDFA D).language = D.accepts := by
  ext w
  rw [ContextFreeGrammar.mem_language_iff, derives_iff_exists_cfgDeriv, DFA.mem_accepts, DFA.eval]
  constructor
  · rintro ⟨k, hd⟩
    have hk0 : k = 0 := by
      have hzero : ∀ {G' : ContextFreeGrammar T} {u v : List (Symbol T G'.NT)} {m : ℕ},
          CFGDeriv G' u v m → (∀ r ∈ G'.rules, IsRegularRule r) → m = 0 := by
        intro G' u v m h hreg
        induction h with
        | refl _ => rfl
        | reg _ _ _ _ ih => exact ih
        | nonreg hr hnr _ _ _ => exact absurd (hreg _ hr) hnr
      exact hzero hd (fun _ hr ↦ cfgOfDFA_isRegularRule D hr)
    subst hk0
    exact (cfgOfDFA_deriv_iff D D.start w).mp hd
  · intro hacc
    exact ⟨0, (cfgOfDFA_deriv_iff D D.start w).mpr hacc⟩

/-- **Theorem (`main.tex:215-217`)**: `DNREG(1) = REG` — a language over a finite alphabet has
bounded degree of non-regularity iff it is regular. -/
theorem dnreg_one_eq_reg {T : Type*} [Finite T] :
    DNREG (T := T) (fun _ ↦ 1) = { L : Language T | L.IsRegular } := by
  ext L
  rw [mem_dnreg_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨G, rfl, hbigO⟩
    rw [isBigO_iff] at hbigO
    rcases hbigO with ⟨C, _, n₀, _, hC⟩
    let M : ℕ := max C ((Finset.range n₀).sup (dnregGrammar G))
    have hall : ∀ n, dnregGrammar G n ≤ M := by
      intro n
      by_cases hn : n ≥ n₀
      · have := hC n hn; simp only [mul_one] at this; exact le_trans this (le_max_left _ _)
      · have hlt : n < n₀ := Nat.lt_of_not_ge hn
        exact le_trans (Finset.le_sup (f := dnregGrammar G) (Finset.mem_range.mpr hlt))
          (le_max_right _ _)
    have hregM : (langBoundedDnreg G M).IsRegular := isRegular_langBoundedDnreg G M
    have hnonempty_reg : Language.IsRegular ({ w : List T | w ≠ [] } : Language T) := by
      have h1 : Language.IsRegular (1 : Language T) := isRegular_one
      have heq : ({ w : List T | w ≠ [] } : Language T) = (1 : Language T)ᶜ := by
        ext w; change w ≠ [] ↔ w ∉ (1 : Language T); simp [Language.mem_one]
      rw [heq]; exact h1.compl
    have hpos_eq : G.language ⊓ ({ w : List T | w ≠ [] } : Language T) =
        langBoundedDnreg G M ⊓ ({ w : List T | w ≠ [] } : Language T) := by
      ext w
      change (w ∈ G.language ∧ w ≠ []) ↔ (w ∈ langBoundedDnreg G M ∧ w ≠ [])
      rw [mem_langBoundedDnreg_iff]
      constructor
      · rintro ⟨hw, hne⟩
        exact ⟨⟨dnregWord G w, (dnregGrammar_le_iff G).mp (hall w.length) w rfl hne,
          exists_deriv_dnregWord G hw⟩, hne⟩
      · rintro ⟨⟨k, _, hd⟩, hne⟩
        exact ⟨derives_iff_exists_cfgDeriv.mpr ⟨k, hd⟩, hne⟩
    have hpos_reg : Language.IsRegular (G.language ⊓ ({ w : List T | w ≠ [] } : Language T)) := by
      rw [hpos_eq]; exact hregM.inf hnonempty_reg
    by_cases hnil : [] ∈ G.language
    · have hdecomp : G.language = (1 : Language T) +
          (G.language ⊓ ({ w : List T | w ≠ [] } : Language T)) := by
        ext w
        change w ∈ G.language ↔ w ∈ (1 : Language T) ∨ (w ∈ G.language ∧ w ≠ [])
        rw [Language.mem_one]
        by_cases hw : w = []
        · subst hw; simp [hnil]
        · simp [hw]
      rw [hdecomp]; exact isRegular_one.add hpos_reg
    · have hdecomp : G.language = G.language ⊓ ({ w : List T | w ≠ [] } : Language T) := by
        ext w
        change w ∈ G.language ↔ w ∈ G.language ∧ w ≠ []
        constructor
        · intro hw; exact ⟨hw, fun h0 ↦ hnil (h0 ▸ hw)⟩
        · exact fun h ↦ h.1
      rw [hdecomp]; exact hpos_reg
  · intro hreg
    have : Fintype T := Fintype.ofFinite T
    rcases hreg with ⟨Q, _, D, rfl⟩
    refine ⟨cfgOfDFA D, cfgOfDFA_language D, ?_⟩
    rw [isBigO_iff]
    refine ⟨1, by decide, 1, le_rfl, fun n _ ↦ ?_⟩
    rw [dnregGrammar_le_iff]
    intro w _ _
    by_cases hw : w ∈ (cfgOfDFA D).language
    · rw [cfgOfDFA_language] at hw
      have hd : CFGDeriv (cfgOfDFA D) [Symbol.nonterminal (cfgOfDFA D).initial]
          (w.map Symbol.terminal) 0 := (cfgOfDFA_deriv_iff D D.start w).mpr hw
      have h0 := dnregWord_le_of_deriv (cfgOfDFA D) hd
      omega
    · rw [dnregWord_eq_zero_of_not_mem _ hw]; omega

end Papers.arxiv_2309_02749
