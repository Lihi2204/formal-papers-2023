module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hari Govind V K, Isabel Garcia-Contreras,
   Sharon Shoham, Arie Gurfinkel, "Speculative SAT Modulo SAT", arXiv:2306.17765,
   https://arxiv.org/abs/2306.17765. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17765.SpecSMS.Trail

/-!
# Incremental DRUP Logging and `AnalyzeFinal` / Algorithm 1 (`Reason`)

This module formalizes the incremental strict modular DRUP log invariant (`ValidModDRUPPrefix`),
reverse-trail resolution (`analyzeFinalS`, `analyzeFinalM`), and Algorithm 1 (`alg:reason`,
`main.tex:558-576`) for `specSMS` (*Speculative SAT Modulo SAT*, `arXiv:2306.17765`).

## Main definitions

* `ValidModDRUPPrefix`, `initDRUPLog`: incremental strict modular DRUP proof log invariant.
* `analyzeFinalS`, `analyzeFinalM`: reverse-trail local propagation resolution in `S_s` and `S_m`.
* `reasonFromM`, `reasonFromS`: Algorithm 1 (`alg:reason`) computing interface reason clauses.

## Main results

* `analyzeFinalS_interface_of_noDecS`: SMS interface-clause guarantee when `S_s` has no decisions.
* `analyzeFinalM_exists_ext_above`: guaranteed existence of a shared refinement literal above the
  speculation level when `S_m` conflicts during speculation.
-/

public section

namespace Papers.arxiv_2306_17765

open Cslib.Logic.PL

section DRUPPrefix

variable {V : Type*} [DecidableEq V]

/-- Incremental invariant of the modular DRUP proof log maintained during a `specSMS` run. -/
structure ValidModDRUPPrefix (Φs Φm : CNF V) (I : V → Bool) (π : List (ModDRUPStep V)) : Prop where
  /-- Every `rup` step is RUP from preceding active clauses in its module. -/
  rup_valid : ∀ (i : ℕ) (hi : i < π.length) (idx : ModuleIdx) (c : Clause V),
    π[i] = .rup idx c → IsRUP (modActiveClauses (π.take i) idx) c
  /-- Every `cp(src)` step copies an active clause of `src`. -/
  cp_mem : ∀ (i : ℕ) (hi : i < π.length) (src dst : ModuleIdx) (c : Clause V),
    π[i] = .cp src dst c → c ∈ modActiveClauses (π.take i) src
  /-- Asserted clauses in `s` come from `Φs`. -/
  asserted_s : ∀ c ∈ modAsserted π .s, c ∈ Φs
  /-- Asserted clauses in `m` come from `Φm`. -/
  asserted_m : ∀ c ∈ modAsserted π .m, c ∈ Φm
  /-- All copied clauses use only interface variables. -/
  copy_interface : CopyOverInterface (fun v => I v = true) π
  /-- No deletion steps appear in the basic `specSMS` log. -/
  no_del : ∀ s ∈ π, s.isDel = false

/-- Initial modular DRUP log asserting all clauses of `Φs` and `Φm`. -/
@[expose] def initDRUPLog (Φs Φm : CNF V) : List (ModDRUPStep V) :=
  Φs.map (.asserted .s) ++ Φm.map (.asserted .m)

theorem ValidModDRUPPrefix.init (Φs Φm : CNF V) (I : V → Bool) :
    ValidModDRUPPrefix Φs Φm I (initDRUPLog Φs Φm) where
  rup_valid i hi idx c hstep := by
    exfalso
    have hmem : ModDRUPStep.rup idx c ∈ initDRUPLog Φs Φm := hstep ▸ List.getElem_mem hi
    simp only [initDRUPLog, List.mem_append, List.mem_map] at hmem
    rcases hmem with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  cp_mem i hi src dst c hstep := by
    exfalso
    have hmem : ModDRUPStep.cp src dst c ∈ initDRUPLog Φs Φm := hstep ▸ List.getElem_mem hi
    simp only [initDRUPLog, List.mem_append, List.mem_map] at hmem
    rcases hmem with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  asserted_s c hc := by
    rw [mem_modAsserted_iff] at hc
    simp only [initDRUPLog, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨d, hd, hEq⟩ | ⟨_, _, hEq⟩
    · cases hEq; exact hd
    · cases hEq
  asserted_m c hc := by
    rw [mem_modAsserted_iff] at hc
    simp only [initDRUPLog, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨_, _, hEq⟩ | ⟨d, hd, hEq⟩
    · cases hEq
    · cases hEq; exact hd
  copy_interface src dst c hc := by
    exfalso
    simp only [initDRUPLog, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  no_del s hs := by
    simp only [initDRUPLog, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

theorem mem_modActiveClauses_initDRUPLog_s {Φs Φm : CNF V} {c : Clause V} (hc : c ∈ Φs) :
    c ∈ modActiveClauses (initDRUPLog Φs Φm) .s := by
  rw [mem_modActiveClauses_iff]
  have hmem : ModDRUPStep.asserted .s c ∈ initDRUPLog Φs Φm :=
    List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩)
  obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.1 hmem
  refine ⟨j, hj, Or.inl hEq, fun k hk _ hdel => ?_⟩
  have hdmem : ModDRUPStep.del .s c ∈ initDRUPLog Φs Φm := hdel ▸ List.getElem_mem hk
  simp only [initDRUPLog, List.mem_append, List.mem_map] at hdmem
  rcases hdmem with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h

theorem mem_modActiveClauses_initDRUPLog_m {Φs Φm : CNF V} {c : Clause V} (hc : c ∈ Φm) :
    c ∈ modActiveClauses (initDRUPLog Φs Φm) .m := by
  rw [mem_modActiveClauses_iff]
  have hmem : ModDRUPStep.asserted .m c ∈ initDRUPLog Φs Φm :=
    List.mem_append_right _ (List.mem_map.2 ⟨c, hc, rfl⟩)
  obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.1 hmem
  refine ⟨j, hj, Or.inl hEq, fun k hk _ hdel => ?_⟩
  have hdmem : ModDRUPStep.del .m c ∈ initDRUPLog Φs Φm := hdel ▸ List.getElem_mem hk
  simp only [initDRUPLog, List.mem_append, List.mem_map] at hdmem
  rcases hdmem with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h

theorem ValidModDRUPPrefix.append_rup {Φs Φm : CNF V} {I : V → Bool} {π : List (ModDRUPStep V)}
    (h : ValidModDRUPPrefix Φs Φm I π) {idx : ModuleIdx} {c : Clause V}
    (hrup : IsRUP (modActiveClauses π idx) c) :
    ValidModDRUPPrefix Φs Φm I (π ++ [.rup idx c]) where
  rup_valid i hi idx' c' hstep := by
    by_cases hilt : i < π.length
    · rw [List.getElem_append_left hilt] at hstep
      rw [List.take_append_of_le_length (Nat.le_of_lt hilt)]
      exact h.rup_valid i hilt idx' c' hstep
    · have hEq : i = π.length := by simp at hi; omega
      subst hEq
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_singleton, ModDRUPStep.rup.injEq] at hstep
      rcases hstep with ⟨rfl, rfl⟩
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      exact hrup
  cp_mem i hi src dst c' hstep := by
    by_cases hilt : i < π.length
    · rw [List.getElem_append_left hilt] at hstep
      rw [List.take_append_of_le_length (Nat.le_of_lt hilt)]
      exact h.cp_mem i hilt src dst c' hstep
    · have hEq : i = π.length := by simp at hi; omega
      subst hEq
      simp at hstep
  asserted_s c' hc' := by
    rw [mem_modAsserted_iff, List.mem_append, List.mem_singleton] at hc'
    rcases hc' with h1 | h2
    · exact h.asserted_s c' (mem_modAsserted_iff.2 h1)
    · cases h2
  asserted_m c' hc' := by
    rw [mem_modAsserted_iff, List.mem_append, List.mem_singleton] at hc'
    rcases hc' with h1 | h2
    · exact h.asserted_m c' (mem_modAsserted_iff.2 h1)
    · cases h2
  copy_interface src dst c' hc' := by
    rw [List.mem_append, List.mem_singleton] at hc'
    rcases hc' with h1 | h2
    · exact h.copy_interface src dst c' h1
    · cases h2
  no_del s hs := by
    rw [List.mem_append, List.mem_singleton] at hs
    rcases hs with h1 | rfl
    · exact h.no_del s h1
    · rfl

theorem ValidModDRUPPrefix.append_cp {Φs Φm : CNF V} {I : V → Bool} {π : List (ModDRUPStep V)}
    (h : ValidModDRUPPrefix Φs Φm I π) {src dst : ModuleIdx} {c : Clause V}
    (hmem : c ∈ modActiveClauses π src) (hI : ∀ l ∈ c, I l.1 = true) :
    ValidModDRUPPrefix Φs Φm I (π ++ [.cp src dst c]) where
  rup_valid i hi idx' c' hstep := by
    by_cases hilt : i < π.length
    · rw [List.getElem_append_left hilt] at hstep
      rw [List.take_append_of_le_length (Nat.le_of_lt hilt)]
      exact h.rup_valid i hilt idx' c' hstep
    · have hEq : i = π.length := by simp at hi; omega
      subst hEq
      simp at hstep
  cp_mem i hi src' dst' c' hstep := by
    by_cases hilt : i < π.length
    · rw [List.getElem_append_left hilt] at hstep
      rw [List.take_append_of_le_length (Nat.le_of_lt hilt)]
      exact h.cp_mem i hilt src' dst' c' hstep
    · have hEq : i = π.length := by simp at hi; omega
      subst hEq
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_singleton, ModDRUPStep.cp.injEq] at hstep
      rcases hstep with ⟨rfl, rfl, rfl⟩
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      exact hmem
  asserted_s c' hc' := by
    rw [mem_modAsserted_iff, List.mem_append, List.mem_singleton] at hc'
    rcases hc' with h1 | h2
    · exact h.asserted_s c' (mem_modAsserted_iff.2 h1)
    · cases h2
  asserted_m c' hc' := by
    rw [mem_modAsserted_iff, List.mem_append, List.mem_singleton] at hc'
    rcases hc' with h1 | h2
    · exact h.asserted_m c' (mem_modAsserted_iff.2 h1)
    · cases h2
  copy_interface src' dst' c' hc' := by
    rw [List.mem_append, List.mem_singleton] at hc'
    rcases hc' with h1 | h2
    · exact h.copy_interface src' dst' c' h1
    · cases h2; exact hI
  no_del s hs := by
    rw [List.mem_append, List.mem_singleton] at hs
    rcases hs with h1 | rfl
    · exact h.no_del s h1
    · rfl

theorem ValidModDRUPPrefix.finish_rup_m {Φs Φm : CNF V} {I : V → Bool} {π : List (ModDRUPStep V)}
    (h : ValidModDRUPPrefix Φs Φm I π) (hrup : IsRUP (modActiveClauses π .m) []) :
    IsStrictModDRUPProofOf Φs Φm (π ++ [.rup .m []]) ∧
      CopyOverInterface (fun v => I v = true) (π ++ [.rup .m []]) := by
  have h' := h.append_rup hrup
  refine ⟨⟨⟨h'.rup_valid, h'.cp_mem, by simp, ?_⟩, h'.asserted_s, h'.asserted_m⟩,
    h'.copy_interface⟩
  left
  simp

theorem modActiveClauses_mono_of_append_noDel {π π' : List (ModDRUPStep V)}
    (hnoDel : ∀ s ∈ π', s.isDel = false) (idx : ModuleIdx) :
    ∀ c ∈ modActiveClauses π idx, c ∈ modActiveClauses (π ++ π') idx := by
  induction π' using List.reverseRecOn with
  | nil => intro c hc; simpa using hc
  | append_singleton π' s ih =>
    intro c hc
    have hprev := ih (fun t ht => hnoDel t (List.mem_append_left _ ht)) c hc
    rw [← List.append_assoc, modActiveClauses_append_singleton]
    have hnd := hnoDel s (List.mem_append_right _ List.mem_cons_self)
    cases s with
    | asserted i d =>
      by_cases hi : i = idx <;> simp [hi, hprev]
    | rup i d =>
      by_cases hi : i = idx <;> simp [hi, hprev]
    | cp src dst d =>
      by_cases hi : dst = idx <;> simp [hi, hprev]
    | del i d =>
      simp at hnd

end DRUPPrefix

section AnalyzeFinal

variable {V : Type*} [DecidableEq V]

/-- Reverse-trail resolution in `S_s` (`AnalyzeFinal` on `S_s`): resolves away every `propS`
literal in `T` whose negation appears in `C`. -/
@[expose] def analyzeFinalS : JointTrail V → Clause V → Clause V
  | [], C => C
  | .propS l r _ :: rest, C =>
    if l.negate ∈ C then analyzeFinalS rest (resolveClause C r l) else analyzeFinalS rest C
  | _ :: rest, C => analyzeFinalS rest C

/-- Reverse-trail resolution in `S_m` (`AnalyzeFinal` on `S_m`): resolves away every `propM`
literal in `T` whose negation appears in `C`. -/
@[expose] def analyzeFinalM : JointTrail V → Clause V → Clause V
  | [], C => C
  | .propM l r _ :: rest, C =>
    if l.negate ∈ C then analyzeFinalM rest (resolveClause C r l) else analyzeFinalM rest C
  | _ :: rest, C => analyzeFinalM rest C

/-- **Algorithm 1 (`alg:reason`, `main.tex:558-576`)** called on `S_m` (`other = S_m`) to explain
a shared literal propagated by `S_m` with reason clause `r` over preceding trail `rest`.
Returns `some c` if `c = S_m.AnalyzeFinal(lit)` uses only interface variables `I`, or `none`
(triggering `REFINE` with `refineLit := lit`) if some variable of `c` is not in `I`. -/
@[expose] def reasonFromM (I : V → Bool) (rest : JointTrail V) (r : Clause V) :
    Option (Clause V) :=
  let c := analyzeFinalM rest r
  if c.all (fun l => I l.1) then some c else none

/-- **Algorithm 1 (`alg:reason`, `main.tex:558-576`)** called on `S_s` (`other = S_s`) to explain
a shared literal propagated by `S_s` with reason clause `r` over preceding trail `rest`. -/
@[expose] def reasonFromS (I : V → Bool) (rest : JointTrail V) (r : Clause V) :
    Option (Clause V) :=
  let c := analyzeFinalS rest r
  if c.all (fun l => I l.1) then some c else none

theorem analyzeFinalS_isRUP {I : V → Bool} {V_all : List V} {dbS dbM : CNF V} :
    ∀ {T suf : JointTrail V} {C : Clause V},
      TrailWF I V_all dbS dbM (T ++ suf) → IsRUP dbS C → IsRUP dbS (analyzeFinalS T C)
  | [], _, C, _, hrup => hrup
  | e :: rest, suf, C, hwf, hrup => by
    have hwf' : TrailWF I V_all dbS dbM (rest ++ suf) := by
      have : e :: (rest ++ suf) = [e] ++ (rest ++ suf) := rfl
      rw [List.cons_append, this] at hwf
      exact hwf.of_append_right
    cases e with
    | propS l r b =>
      simp only [analyzeFinalS]
      split
      · obtain ⟨_, h2⟩ := hwf.reasons [] (.propS l r b) (rest ++ suf) rfl
        obtain ⟨hr, hl, _⟩ := h2 l r b rfl
        exact analyzeFinalS_isRUP hwf' (isRUP_resolve hrup hr hl)
      · exact analyzeFinalS_isRUP hwf' hrup
    | decideM _ _ => simp only [analyzeFinalS]; exact analyzeFinalS_isRUP hwf' hrup
    | decideS _ _ => simp only [analyzeFinalS]; exact analyzeFinalS_isRUP hwf' hrup
    | propM _ _ _ => simp only [analyzeFinalS]; exact analyzeFinalS_isRUP hwf' hrup

theorem analyzeFinalM_isRUP {I : V → Bool} {V_all : List V} {dbS dbM : CNF V} :
    ∀ {T suf : JointTrail V} {C : Clause V},
      TrailWF I V_all dbS dbM (T ++ suf) → IsRUP dbM C → IsRUP dbM (analyzeFinalM T C)
  | [], _, C, _, hrup => hrup
  | e :: rest, suf, C, hwf, hrup => by
    have hwf' : TrailWF I V_all dbS dbM (rest ++ suf) := by
      have : e :: (rest ++ suf) = [e] ++ (rest ++ suf) := rfl
      rw [List.cons_append, this] at hwf
      exact hwf.of_append_right
    cases e with
    | propM l r b =>
      simp only [analyzeFinalM]
      split
      · obtain ⟨h1, _⟩ := hwf.reasons [] (.propM l r b) (rest ++ suf) rfl
        obtain ⟨hr, hl, _⟩ := h1 l r b rfl
        exact analyzeFinalM_isRUP hwf' (isRUP_resolve hrup hr hl)
      · exact analyzeFinalM_isRUP hwf' hrup
    | decideM _ _ => simp only [analyzeFinalM]; exact analyzeFinalM_isRUP hwf' hrup
    | decideS _ _ => simp only [analyzeFinalM]; exact analyzeFinalM_isRUP hwf' hrup
    | propS _ _ _ => simp only [analyzeFinalM]; exact analyzeFinalM_isRUP hwf' hrup

/-- Helper: every literal introduced by a non-`propS` entry of `T` on `S_s`. -/
@[expose] def IsNonPropSLit (T : JointTrail V) (l : Literal V) : Prop :=
  (∃ b, JointEntry.decideS l b ∈ T) ∨
  JointEntry.decideM l true ∈ T ∨
  (∃ r, JointEntry.propM l r true ∈ T)

/-- Helper: every literal introduced by a non-`propM` entry of `T` on `S_m`. -/
@[expose] def IsNonPropMLit (T : JointTrail V) (l : Literal V) : Prop :=
  (∃ b, JointEntry.decideM l b ∈ T) ∨
  JointEntry.decideS l true ∈ T ∨
  (∃ r, JointEntry.propS l r true ∈ T)

omit [DecidableEq V] in
private theorem isNonPropSLit_mono {T₁ T₂ : JointTrail V} {l : Literal V}
    (hsub : ∀ e ∈ T₁, e ∈ T₂) (h : IsNonPropSLit T₁ l) : IsNonPropSLit T₂ l := by
  rcases h with ⟨b, hb⟩ | hm | ⟨r, hr⟩
  · exact Or.inl ⟨b, hsub _ hb⟩
  · exact Or.inr (Or.inl (hsub _ hm))
  · exact Or.inr (Or.inr ⟨r, hsub _ hr⟩)

omit [DecidableEq V] in
private theorem isNonPropMLit_mono {T₁ T₂ : JointTrail V} {l : Literal V}
    (hsub : ∀ e ∈ T₁, e ∈ T₂) (h : IsNonPropMLit T₁ l) : IsNonPropMLit T₂ l := by
  rcases h with ⟨b, hb⟩ | hs | ⟨r, hr⟩
  · exact Or.inl ⟨b, hsub _ hb⟩
  · exact Or.inr (Or.inl (hsub _ hs))
  · exact Or.inr (Or.inr ⟨r, hsub _ hr⟩)

omit [DecidableEq V] in
/-- Variables of a trail are preserved when prepending an entry on `S_s`. -/
theorem mem_varsS_cons_of_mem {e : JointEntry V} {rest : JointTrail V} {v : V}
    (hv : v ∈ varsS rest) : v ∈ varsS (e :: rest) := by
  rw [varsS_cons]
  cases e.litS with
  | none => exact hv
  | some l => exact List.mem_cons_of_mem l.1 hv

omit [DecidableEq V] in
/-- Variables of a trail are preserved when prepending an entry on `S_m`. -/
theorem mem_varsM_cons_of_mem {e : JointEntry V} {rest : JointTrail V} {v : V}
    (hv : v ∈ varsM rest) : v ∈ varsM (e :: rest) := by
  rw [varsM_cons]
  cases e.litM with
  | none => exact hv
  | some l => exact List.mem_cons_of_mem l.1 hv

private theorem resolveClause_mem_or_lits {C r keep : Clause V} {l : Literal V}
    {L : List (Literal V)}
    (hC : ∀ x ∈ C, x ∈ keep ∨ x.negate ∈ l :: L)
    (hfalse : ∀ x ∈ r, x ≠ l → x.negate ∈ L) :
    ∀ x ∈ resolveClause C r l, x ∈ keep ∨ x.negate ∈ L := by
  intro x hx
  rw [mem_resolveClause_iff] at hx
  rcases hx with ⟨hxC, hne⟩ | ⟨hxr, hne⟩
  · rcases hC x hxC with hk | hmem
    · exact Or.inl hk
    · rcases List.mem_cons.1 hmem with hnegEq | htail
      · exact absurd (by rw [← negate_negate x, hnegEq]) hne
      · exact Or.inr htail
  · exact Or.inr (hfalse x hxr hne)

omit [DecidableEq V] in
private theorem mem_tail_of_not_neg_mem {C : Clause V} {l x : Literal V} {L : List (Literal V)}
    (hlC : l.negate ∉ C) (hx : x ∈ C) (hmem : x.negate ∈ l :: L) : x.negate ∈ L := by
  rcases List.mem_cons.1 hmem with hnegEq | htail
  · exfalso
    have hxEq : x = l.negate := by rw [← negate_negate x, hnegEq]
    exact hlC (hxEq ▸ hx)
  · exact htail

omit [DecidableEq V] in
private theorem mem_cons_or_tail_of_mem {l x : Literal V} {keep L : List (Literal V)}
    (hmem : x.negate ∈ l :: L) : x ∈ l.negate :: keep ∨ x.negate ∈ L := by
  rcases List.mem_cons.1 hmem with hnegEq | htail
  · left; rw [← hnegEq, negate_negate]; exact List.mem_cons_self
  · exact Or.inr htail

/-- Structural specification of `analyzeFinalS` walking prefix `T` of `T ++ suf` with optional
distinguished preserved literal `keep`: every literal `x ∈ analyzeFinalS T C` is either in `keep`,
negated in `litsS suf`, or negated by a non-`propS` entry of `T`. -/
theorem analyzeFinalS_prefix_spec {I : V → Bool} {V_all : List V} {dbS dbM : CNF V} :
    ∀ {T suf : JointTrail V} {C : Clause V} {keep : List (Literal V)},
      TrailWF I V_all dbS dbM (T ++ suf) →
      (∀ x ∈ C, x ∈ keep ∨ x.negate ∈ litsS (T ++ suf)) →
      (∀ u ∈ keep, u.1 ∉ varsS T) →
      (∀ x ∈ analyzeFinalS T C,
        x ∈ keep ∨ x.negate ∈ litsS suf ∨ IsNonPropSLit T x.negate) ∧
      (∀ u ∈ keep, u ∈ C → u ∈ analyzeFinalS T C)
  | [], suf, C, keep, _, hC, _ => by
    refine ⟨fun x hx => ?_, fun _ _ hu => hu⟩
    rcases hC x hx with hk | hsuf
    · exact Or.inl hk
    · exact Or.inr (Or.inl hsuf)
  | e :: rest, suf, C, keep, hwf, hC, hkeep => by
    have hwf' : TrailWF I V_all dbS dbM (rest ++ suf) := by
      have : e :: (rest ++ suf) = [e] ++ (rest ++ suf) := rfl
      rw [List.cons_append, this] at hwf
      exact hwf.of_append_right
    have hkeep_rest : ∀ u ∈ keep, u.1 ∉ varsS rest := fun u hu hmem =>
      hkeep u hu (mem_varsS_cons_of_mem hmem)
    cases e with
    | propS l r b =>
      have hl_not_keep : ∀ u ∈ keep, u ≠ l.negate := by
        intro u hu hU
        apply hkeep u hu
        rw [hU]
        simp [Std.Sat.Literal.negate]
      have hndS : l.1 ∉ varsS (rest ++ suf) := by
        have hnd := hwf.nodupS
        rw [List.cons_append, varsS_cons_propS, List.nodup_cons] at hnd
        exact hnd.1
      simp only [analyzeFinalS]
      by_cases hlC : l.negate ∈ C
      · simp only [hlC, ↓reduceIte]
        obtain ⟨_, h2⟩ := hwf.reasons [] (.propS l r b) (rest ++ suf) rfl
        obtain ⟨_, _, hfalse⟩ := h2 l r b rfl
        have hC' : ∀ x ∈ resolveClause C r l, x ∈ keep ∨ x.negate ∈ litsS (rest ++ suf) :=
          resolveClause_mem_or_lits (fun x hx => by
            simpa only [List.cons_append, litsS_cons_propS] using hC x hx) hfalse
        obtain ⟨ih1, ih2⟩ := analyzeFinalS_prefix_spec hwf' hC' hkeep_rest
        refine ⟨fun x hx => ?_, fun u hu huC => ih2 u hu ?_⟩
        · rcases ih1 x hx with hk | hsuf | hnp
          · exact Or.inl hk
          · exact Or.inr (Or.inl hsuf)
          · exact Or.inr (Or.inr (isNonPropSLit_mono (fun _ h => List.mem_cons_of_mem _ h) hnp))
        · rw [mem_resolveClause_iff]
          exact Or.inl ⟨huC, hl_not_keep u hu⟩
      · simp only [hlC, ↓reduceIte]
        have hC' : ∀ x ∈ C, x ∈ keep ∨ x.negate ∈ litsS (rest ++ suf) := by
          intro x hx
          rcases hC x hx with hk | hmem
          · exact Or.inl hk
          · right
            exact mem_tail_of_not_neg_mem hlC hx (by simpa [List.cons_append] using hmem)
        obtain ⟨ih1, ih2⟩ := analyzeFinalS_prefix_spec hwf' hC' hkeep_rest
        refine ⟨fun x hx => ?_, ih2⟩
        rcases ih1 x hx with hk | hsuf | hnp
        · exact Or.inl hk
        · exact Or.inr (Or.inl hsuf)
        · exact Or.inr (Or.inr (isNonPropSLit_mono (fun _ h => List.mem_cons_of_mem _ h) hnp))
    | decideS l b =>
      simp only [analyzeFinalS]
      have hndS : l.1 ∉ varsS rest := by
        have hnd := hwf.nodupS
        rw [List.cons_append, varsS_cons_decideS,
          List.nodup_cons, varsS_append, List.mem_append, not_or] at hnd
        exact hnd.1.1
      have hkeep' : ∀ u ∈ l.negate :: keep, u.1 ∉ varsS rest := by
        intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hu'
        · simpa [Std.Sat.Literal.negate] using hndS
        · exact hkeep_rest u hu'
      have hC' : ∀ x ∈ C, x ∈ (l.negate :: keep) ∨ x.negate ∈ litsS (rest ++ suf) := by
        intro x hx
        rcases hC x hx with hk | hmem
        · exact Or.inl (List.mem_cons_of_mem _ hk)
        · exact mem_cons_or_tail_of_mem
            (by simpa only [List.cons_append, litsS_cons_decideS] using hmem)
      obtain ⟨ih1, ih2⟩ := analyzeFinalS_prefix_spec hwf' hC' hkeep'
      refine ⟨fun x hx => ?_, fun u hu huC => ih2 u (List.mem_cons_of_mem _ hu) huC⟩
      rcases ih1 x hx with hk | hsuf | hnp
      · simp only [List.mem_cons] at hk
        rcases hk with rfl | hk'
        · exact Or.inr (Or.inr (Or.inl ⟨b, by rw [negate_negate]; exact List.mem_cons_self⟩))
        · exact Or.inl hk'
      · exact Or.inr (Or.inl hsuf)
      · exact Or.inr (Or.inr (isNonPropSLit_mono (fun _ h => List.mem_cons_of_mem _ h) hnp))
    | decideM l b =>
      simp only [analyzeFinalS]
      cases b with
      | false =>
        have hC' : ∀ x ∈ C, x ∈ keep ∨ x.negate ∈ litsS (rest ++ suf) := by
          intro x hx
          rcases hC x hx with hk | hmem
          · exact Or.inl hk
          · rw [List.cons_append] at hmem
            simpa using Or.inr hmem
        obtain ⟨ih1, ih2⟩ := analyzeFinalS_prefix_spec hwf' hC' hkeep_rest
        refine ⟨fun x hx => ?_, ih2⟩
        rcases ih1 x hx with hk | hsuf | hnp
        · exact Or.inl hk
        · exact Or.inr (Or.inl hsuf)
        · exact Or.inr (Or.inr (isNonPropSLit_mono (fun _ h => List.mem_cons_of_mem _ h) hnp))
      | true =>
        have hndS : l.1 ∉ varsS rest := by
          have hnd := hwf.nodupS
          rw [List.cons_append, varsS_cons_decideM_true,
            List.nodup_cons, varsS_append, List.mem_append, not_or] at hnd
          exact hnd.1.1
        have hkeep' : ∀ u ∈ l.negate :: keep, u.1 ∉ varsS rest := by
          intro u hu
          simp only [List.mem_cons] at hu
          rcases hu with rfl | hu'
          · simpa [Std.Sat.Literal.negate] using hndS
          · exact hkeep_rest u hu'
        have hC' : ∀ x ∈ C, x ∈ (l.negate :: keep) ∨ x.negate ∈ litsS (rest ++ suf) := by
          intro x hx
          rcases hC x hx with hk | hmem
          · exact Or.inl (List.mem_cons_of_mem _ hk)
          · exact mem_cons_or_tail_of_mem
              (by simpa only [List.cons_append, litsS_cons_decideM_true] using hmem)
        obtain ⟨ih1, ih2⟩ := analyzeFinalS_prefix_spec hwf' hC' hkeep'
        refine ⟨fun x hx => ?_, fun u hu huC => ih2 u (List.mem_cons_of_mem _ hu) huC⟩
        rcases ih1 x hx with hk | hsuf | hnp
        · simp only [List.mem_cons] at hk
          rcases hk with rfl | hk'
          · exact Or.inr (Or.inr (Or.inr (Or.inl
              (by rw [negate_negate]; exact List.mem_cons_self))))
          · exact Or.inl hk'
        · exact Or.inr (Or.inl hsuf)
        · exact Or.inr (Or.inr (isNonPropSLit_mono (fun _ h => List.mem_cons_of_mem _ h) hnp))
    | propM l r b =>
      simp only [analyzeFinalS]
      cases b with
      | false =>
        have hC' : ∀ x ∈ C, x ∈ keep ∨ x.negate ∈ litsS (rest ++ suf) := by
          intro x hx
          rcases hC x hx with hk | hmem
          · exact Or.inl hk
          · rw [List.cons_append] at hmem
            simpa using Or.inr hmem
        obtain ⟨ih1, ih2⟩ := analyzeFinalS_prefix_spec hwf' hC' hkeep_rest
        refine ⟨fun x hx => ?_, ih2⟩
        rcases ih1 x hx with hk | hsuf | hnp
        · exact Or.inl hk
        · exact Or.inr (Or.inl hsuf)
        · exact Or.inr (Or.inr (isNonPropSLit_mono (fun _ h => List.mem_cons_of_mem _ h) hnp))
      | true =>
        have hndS : l.1 ∉ varsS rest := by
          have hnd := hwf.nodupS
          rw [List.cons_append, varsS_cons_propM_true,
            List.nodup_cons, varsS_append, List.mem_append, not_or] at hnd
          exact hnd.1.1
        have hkeep' : ∀ u ∈ l.negate :: keep, u.1 ∉ varsS rest := by
          intro u hu
          simp only [List.mem_cons] at hu
          rcases hu with rfl | hu'
          · simpa [Std.Sat.Literal.negate] using hndS
          · exact hkeep_rest u hu'
        have hC' : ∀ x ∈ C, x ∈ (l.negate :: keep) ∨ x.negate ∈ litsS (rest ++ suf) := by
          intro x hx
          rcases hC x hx with hk | hmem
          · exact Or.inl (List.mem_cons_of_mem _ hk)
          · exact mem_cons_or_tail_of_mem
              (by simpa only [List.cons_append, litsS_cons_propM_true] using hmem)
        obtain ⟨ih1, ih2⟩ := analyzeFinalS_prefix_spec hwf' hC' hkeep'
        refine ⟨fun x hx => ?_, fun u hu huC => ih2 u (List.mem_cons_of_mem _ hu) huC⟩
        rcases ih1 x hx with hk | hsuf | hnp
        · simp only [List.mem_cons] at hk
          rcases hk with rfl | hk'
          · exact Or.inr (Or.inr (Or.inr (Or.inr
              ⟨r, by rw [negate_negate]; exact List.mem_cons_self⟩)))
          · exact Or.inl hk'
        · exact Or.inr (Or.inl hsuf)
        · exact Or.inr (Or.inr (isNonPropSLit_mono (fun _ h => List.mem_cons_of_mem _ h) hnp))

/-- Symmetric specification of `analyzeFinalM` walking prefix `T` of `T ++ suf`. -/
theorem analyzeFinalM_prefix_spec {I : V → Bool} {V_all : List V} {dbS dbM : CNF V} :
    ∀ {T suf : JointTrail V} {C : Clause V} {keep : List (Literal V)},
      TrailWF I V_all dbS dbM (T ++ suf) →
      (∀ x ∈ C, x ∈ keep ∨ x.negate ∈ litsM (T ++ suf)) →
      (∀ u ∈ keep, u.1 ∉ varsM T) →
      (∀ x ∈ analyzeFinalM T C,
        x ∈ keep ∨ x.negate ∈ litsM suf ∨ IsNonPropMLit T x.negate) ∧
      (∀ u ∈ keep, u ∈ C → u ∈ analyzeFinalM T C)
  | [], suf, C, keep, _, hC, _ => by
    refine ⟨fun x hx => ?_, fun _ _ hu => hu⟩
    rcases hC x hx with hk | hsuf
    · exact Or.inl hk
    · exact Or.inr (Or.inl hsuf)
  | e :: rest, suf, C, keep, hwf, hC, hkeep => by
    have hwf' : TrailWF I V_all dbS dbM (rest ++ suf) := by
      have : e :: (rest ++ suf) = [e] ++ (rest ++ suf) := rfl
      rw [List.cons_append, this] at hwf
      exact hwf.of_append_right
    have hkeep_rest : ∀ u ∈ keep, u.1 ∉ varsM rest := fun u hu hmem =>
      hkeep u hu (mem_varsM_cons_of_mem hmem)
    cases e with
    | propM l r b =>
      have hl_not_keep : ∀ u ∈ keep, u ≠ l.negate := by
        intro u hu hU
        apply hkeep u hu
        rw [hU]
        simp [Std.Sat.Literal.negate]
      simp only [analyzeFinalM]
      by_cases hlC : l.negate ∈ C
      · simp only [hlC, ↓reduceIte]
        obtain ⟨h1, _⟩ := hwf.reasons [] (.propM l r b) (rest ++ suf) rfl
        obtain ⟨_, _, hfalse⟩ := h1 l r b rfl
        have hC' : ∀ x ∈ resolveClause C r l, x ∈ keep ∨ x.negate ∈ litsM (rest ++ suf) :=
          resolveClause_mem_or_lits (fun x hx => by
            simpa only [List.cons_append, litsM_cons_propM] using hC x hx) hfalse
        obtain ⟨ih1, ih2⟩ := analyzeFinalM_prefix_spec hwf' hC' hkeep_rest
        refine ⟨fun x hx => ?_, fun u hu huC => ih2 u hu ?_⟩
        · rcases ih1 x hx with hk | hsuf | hnp
          · exact Or.inl hk
          · exact Or.inr (Or.inl hsuf)
          · exact Or.inr (Or.inr (isNonPropMLit_mono (fun _ h => List.mem_cons_of_mem _ h) hnp))
        · rw [mem_resolveClause_iff]
          exact Or.inl ⟨huC, hl_not_keep u hu⟩
      · simp only [hlC, ↓reduceIte]
        have hC' : ∀ x ∈ C, x ∈ keep ∨ x.negate ∈ litsM (rest ++ suf) := by
          intro x hx
          rcases hC x hx with hk | hmem
          · exact Or.inl hk
          · right
            exact mem_tail_of_not_neg_mem hlC hx (by simpa [List.cons_append] using hmem)
        obtain ⟨ih1, ih2⟩ := analyzeFinalM_prefix_spec hwf' hC' hkeep_rest
        refine ⟨fun x hx => ?_, ih2⟩
        rcases ih1 x hx with hk | hsuf | hnp
        · exact Or.inl hk
        · exact Or.inr (Or.inl hsuf)
        · exact Or.inr (Or.inr (isNonPropMLit_mono (fun _ h => List.mem_cons_of_mem _ h) hnp))
    | decideM l b =>
      simp only [analyzeFinalM]
      have hndM : l.1 ∉ varsM rest := by
        have hnd := hwf.nodupM
        rw [List.cons_append, varsM_cons_decideM,
          List.nodup_cons, varsM_append, List.mem_append, not_or] at hnd
        exact hnd.1.1
      have hkeep' : ∀ u ∈ l.negate :: keep, u.1 ∉ varsM rest := by
        intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hu'
        · simpa [Std.Sat.Literal.negate] using hndM
        · exact hkeep_rest u hu'
      have hC' : ∀ x ∈ C, x ∈ (l.negate :: keep) ∨ x.negate ∈ litsM (rest ++ suf) := by
        intro x hx
        rcases hC x hx with hk | hmem
        · exact Or.inl (List.mem_cons_of_mem _ hk)
        · exact mem_cons_or_tail_of_mem
            (by simpa only [List.cons_append, litsM_cons_decideM] using hmem)
      obtain ⟨ih1, ih2⟩ := analyzeFinalM_prefix_spec hwf' hC' hkeep'
      refine ⟨fun x hx => ?_, fun u hu huC => ih2 u (List.mem_cons_of_mem _ hu) huC⟩
      rcases ih1 x hx with hk | hsuf | hnp
      · simp only [List.mem_cons] at hk
        rcases hk with rfl | hk'
        · exact Or.inr (Or.inr (Or.inl ⟨b, by rw [negate_negate]; exact List.mem_cons_self⟩))
        · exact Or.inl hk'
      · exact Or.inr (Or.inl hsuf)
      · exact Or.inr (Or.inr (isNonPropMLit_mono (fun _ h => List.mem_cons_of_mem _ h) hnp))
    | decideS l b =>
      simp only [analyzeFinalM]
      cases b with
      | false =>
        have hC' : ∀ x ∈ C, x ∈ keep ∨ x.negate ∈ litsM (rest ++ suf) := by
          intro x hx
          rcases hC x hx with hk | hmem
          · exact Or.inl hk
          · rw [List.cons_append] at hmem
            simpa using Or.inr hmem
        obtain ⟨ih1, ih2⟩ := analyzeFinalM_prefix_spec hwf' hC' hkeep_rest
        refine ⟨fun x hx => ?_, ih2⟩
        rcases ih1 x hx with hk | hsuf | hnp
        · exact Or.inl hk
        · exact Or.inr (Or.inl hsuf)
        · exact Or.inr (Or.inr (isNonPropMLit_mono (fun _ h => List.mem_cons_of_mem _ h) hnp))
      | true =>
        have hndM : l.1 ∉ varsM rest := by
          have hnd := hwf.nodupM
          rw [List.cons_append, varsM_cons_decideS_true,
            List.nodup_cons, varsM_append, List.mem_append, not_or] at hnd
          exact hnd.1.1
        have hkeep' : ∀ u ∈ l.negate :: keep, u.1 ∉ varsM rest := by
          intro u hu
          simp only [List.mem_cons] at hu
          rcases hu with rfl | hu'
          · simpa [Std.Sat.Literal.negate] using hndM
          · exact hkeep_rest u hu'
        have hC' : ∀ x ∈ C, x ∈ (l.negate :: keep) ∨ x.negate ∈ litsM (rest ++ suf) := by
          intro x hx
          rcases hC x hx with hk | hmem
          · exact Or.inl (List.mem_cons_of_mem _ hk)
          · exact mem_cons_or_tail_of_mem
              (by simpa only [List.cons_append, litsM_cons_decideS_true] using hmem)
        obtain ⟨ih1, ih2⟩ := analyzeFinalM_prefix_spec hwf' hC' hkeep'
        refine ⟨fun x hx => ?_, fun u hu huC => ih2 u (List.mem_cons_of_mem _ hu) huC⟩
        rcases ih1 x hx with hk | hsuf | hnp
        · simp only [List.mem_cons] at hk
          rcases hk with rfl | hk'
          · exact Or.inr (Or.inr (Or.inr (Or.inl
              (by rw [negate_negate]; exact List.mem_cons_self))))
          · exact Or.inl hk'
        · exact Or.inr (Or.inl hsuf)
        · exact Or.inr (Or.inr (isNonPropMLit_mono (fun _ h => List.mem_cons_of_mem _ h) hnp))
    | propS l r b =>
      simp only [analyzeFinalM]
      cases b with
      | false =>
        have hC' : ∀ x ∈ C, x ∈ keep ∨ x.negate ∈ litsM (rest ++ suf) := by
          intro x hx
          rcases hC x hx with hk | hmem
          · exact Or.inl hk
          · rw [List.cons_append] at hmem
            simpa using Or.inr hmem
        obtain ⟨ih1, ih2⟩ := analyzeFinalM_prefix_spec hwf' hC' hkeep_rest
        refine ⟨fun x hx => ?_, ih2⟩
        rcases ih1 x hx with hk | hsuf | hnp
        · exact Or.inl hk
        · exact Or.inr (Or.inl hsuf)
        · exact Or.inr (Or.inr (isNonPropMLit_mono (fun _ h => List.mem_cons_of_mem _ h) hnp))
      | true =>
        have hndM : l.1 ∉ varsM rest := by
          have hnd := hwf.nodupM
          rw [List.cons_append, varsM_cons_propS_true,
            List.nodup_cons, varsM_append, List.mem_append, not_or] at hnd
          exact hnd.1.1
        have hkeep' : ∀ u ∈ l.negate :: keep, u.1 ∉ varsM rest := by
          intro u hu
          simp only [List.mem_cons] at hu
          rcases hu with rfl | hu'
          · simpa [Std.Sat.Literal.negate] using hndM
          · exact hkeep_rest u hu'
        have hC' : ∀ x ∈ C, x ∈ (l.negate :: keep) ∨ x.negate ∈ litsM (rest ++ suf) := by
          intro x hx
          rcases hC x hx with hk | hmem
          · exact Or.inl (List.mem_cons_of_mem _ hk)
          · exact mem_cons_or_tail_of_mem
              (by simpa only [List.cons_append, litsM_cons_propS_true] using hmem)
        obtain ⟨ih1, ih2⟩ := analyzeFinalM_prefix_spec hwf' hC' hkeep'
        refine ⟨fun x hx => ?_, fun u hu huC => ih2 u (List.mem_cons_of_mem _ hu) huC⟩
        rcases ih1 x hx with hk | hsuf | hnp
        · simp only [List.mem_cons] at hk
          rcases hk with rfl | hk'
          · exact Or.inr (Or.inr (Or.inr (Or.inr
              ⟨r, by rw [negate_negate]; exact List.mem_cons_self⟩)))
          · exact Or.inl hk'
        · exact Or.inr (Or.inl hsuf)
        · exact Or.inr (Or.inr (isNonPropMLit_mono (fun _ h => List.mem_cons_of_mem _ h) hnp))

/-- Key SMS lemma (`main.tex:333-344`): if `S_s` has no decisions in `T`, then `analyzeFinalS T C`
is a pure interface clause falsified by `litsM T`. -/
theorem analyzeFinalS_interface_of_noDecS {I : V → Bool} {V_all : List V} {dbS dbM : CNF V}
    {T : JointTrail V} {C : Clause V}
    (hwf : TrailWF I V_all dbS dbM T) (hnoS : ∀ e ∈ T, ∀ l b, e ≠ .decideS l b)
    (hF : FalsifiesS T C) :
    (∀ x ∈ analyzeFinalS T C, I x.1 = true) ∧ FalsifiesM T (analyzeFinalS T C) := by
  have hwf' : TrailWF I V_all dbS dbM (T ++ []) := by simpa using hwf
  have hC : ∀ x ∈ C, x ∈ ([] : List (Literal V)) ∨ x.negate ∈ litsS (T ++ []) := by
    intro x hx; right; simpa using hF x hx
  obtain ⟨hspec, _⟩ := analyzeFinalS_prefix_spec hwf' hC (fun _ h => by simp at h)
  constructor
  · intro x hx
    rcases hspec x hx with h1 | h2 | hnp
    · simp at h1
    · simp at h2
    · rcases hnp with ⟨b, hb⟩ | hm | ⟨r, hr⟩
      · exact absurd rfl (hnoS _ hb _ b)
      · have hsh := hwf.shared_ok _ hm
        simpa [Std.Sat.Literal.negate] using hsh.symm
      · have hsh := hwf.shared_ok _ hr
        simpa [Std.Sat.Literal.negate] using hsh.symm
  · intro x hx
    rcases hspec x hx with h1 | h2 | hnp
    · simp at h1
    · simp at h2
    · rcases hnp with ⟨b, hb⟩ | hm | ⟨r, hr⟩
      · exact absurd rfl (hnoS _ hb _ b)
      · exact List.mem_filterMap.2 ⟨.decideM x.negate true, hm, rfl⟩
      · exact List.mem_filterMap.2 ⟨.propM x.negate r true, hr, rfl⟩

/-- Key speculation-refinement lemma: if `T = T_above ++ T_i`, `dbM` has no falsified or unit
clause under `T_i`, `T_above` has no `decideM` entries, and `C` has at least one literal falsified
in `T_above`, then `analyzeFinalM T_above C` contains `l.negate` for some external shared literal
`l` in `T_above` (`I l.1 = true`, `l.1 ∉ varsM T_i`). -/
theorem analyzeFinalM_exists_ext_above {I : V → Bool} {V_all : List V} {dbS dbM : CNF V} :
    ∀ {T_above T_i : JointTrail V} {C : Clause V},
      TrailWF I V_all dbS dbM (T_above ++ T_i) →
      NoConflictOrUnitM dbM T_i →
      (∀ e ∈ T_above, ∀ l b, e ≠ .decideM l b) →
      FalsifiesM (T_above ++ T_i) C →
      (∃ x ∈ C, x.negate ∉ litsM T_i) →
      ∃ x ∈ analyzeFinalM T_above C,
        (JointEntry.decideS x.negate true ∈ T_above ∨
          ∃ r, JointEntry.propS x.negate r true ∈ T_above) ∧
        I x.1 = true ∧ x.1 ∉ varsM T_i
  | [], _, _, _, _, _, _, ⟨x, hx, hnot⟩ => by
    exfalso
    exact hnot (by simpa using ‹FalsifiesM ([] ++ _) _› x hx)
  | e :: rest, T_i, C, hwf, hquiesc, hnoM, hF, ⟨x₀, hx₀, hx₀not⟩ => by
    have hwf' : TrailWF I V_all dbS dbM (rest ++ T_i) := by
      have : e :: (rest ++ T_i) = [e] ++ (rest ++ T_i) := rfl
      rw [List.cons_append, this] at hwf
      exact hwf.of_append_right
    have hnoM_rest : ∀ e' ∈ rest, ∀ l b, e' ≠ .decideM l b :=
      fun e' he' => hnoM e' (List.mem_cons_of_mem _ he')
    cases e with
    | decideM l b => exact absurd rfl (hnoM _ List.mem_cons_self l b)
    | propM l r b =>
      simp only [analyzeFinalM]
      by_cases hlC : l.negate ∈ C
      · simp only [hlC, ↓reduceIte]
        obtain ⟨h1, _⟩ := hwf.reasons [] (.propM l r b) (rest ++ T_i) rfl
        obtain ⟨hrdb, hlr, hfalse⟩ := h1 l r b rfl
        have hF' : FalsifiesM (rest ++ T_i) (resolveClause C r l) := fun x hx => by
          have hres := resolveClause_mem_or_lits (keep := []) (fun y hy => Or.inr (by
            simpa only [List.cons_append, litsM_cons_propM] using hF y hy)) hfalse x hx
          simpa using hres
        have hlnotTi : l.1 ∉ varsM T_i := by
          have hnd := hwf.nodupM
          rw [List.cons_append, varsM_cons_propM,
            List.nodup_cons, varsM_append, List.mem_append, not_or] at hnd
          exact hnd.1.2
        obtain ⟨l', hl'r, hne, hl'notTi⟩ := hquiesc.2 r hrdb l hlr hlnotTi
        have hex' : ∃ x ∈ resolveClause C r l, x.negate ∉ litsM T_i :=
          ⟨l', by rw [mem_resolveClause_iff]
                  exact Or.inr ⟨hl'r, hne⟩, hl'notTi⟩
        obtain ⟨y, hy, hext, hIy, hynot⟩ :=
          analyzeFinalM_exists_ext_above hwf' hquiesc hnoM_rest hF' hex'
        refine ⟨y, hy, ?_, hIy, hynot⟩
        rcases hext with hd | ⟨r', hp⟩
        · exact Or.inl (List.mem_cons_of_mem _ hd)
        · exact Or.inr ⟨r', List.mem_cons_of_mem _ hp⟩
      · simp only [hlC, ↓reduceIte]
        have hF' : FalsifiesM (rest ++ T_i) C := by
          intro x hx
          have hmem := hF x hx
          exact mem_tail_of_not_neg_mem hlC hx (by simpa [List.cons_append] using hmem)
        obtain ⟨y, hy, hext, hIy, hynot⟩ :=
          analyzeFinalM_exists_ext_above hwf' hquiesc hnoM_rest hF' ⟨x₀, hx₀, hx₀not⟩
        refine ⟨y, hy, ?_, hIy, hynot⟩
        rcases hext with hd | ⟨r', hp⟩
        · exact Or.inl (List.mem_cons_of_mem _ hd)
        · exact Or.inr ⟨r', List.mem_cons_of_mem _ hp⟩
    | decideS l b =>
      simp only [analyzeFinalM]
      cases b with
      | false =>
        have hF' : FalsifiesM (rest ++ T_i) C := by
          intro x hx
          have hmem := hF x hx
          rw [List.cons_append] at hmem
          simpa using hmem
        obtain ⟨y, hy, hext, hIy, hynot⟩ :=
          analyzeFinalM_exists_ext_above hwf' hquiesc hnoM_rest hF' ⟨x₀, hx₀, hx₀not⟩
        refine ⟨y, hy, ?_, hIy, hynot⟩
        rcases hext with hd | ⟨r', hp⟩
        · exact Or.inl (List.mem_cons_of_mem _ hd)
        · exact Or.inr ⟨r', List.mem_cons_of_mem _ hp⟩
      | true =>
        by_cases hlC : l.negate ∈ C
        · have hndM : l.1 ∉ varsM rest ∧ l.1 ∉ varsM T_i := by
            have hnd := hwf.nodupM
            rw [List.cons_append, varsM_cons_decideS_true, List.nodup_cons,
              varsM_append, List.mem_append, not_or] at hnd
            exact hnd.1
          have hCkeep : ∀ x ∈ C, x ∈ [l.negate] ∨ x.negate ∈ litsM (rest ++ T_i) := by
            intro x hx
            have hmem := hF x hx
            exact mem_cons_or_tail_of_mem
              (by simpa only [List.cons_append, litsM_cons_decideS_true] using hmem)
          obtain ⟨_, hpres⟩ := analyzeFinalM_prefix_spec hwf' hCkeep
            (fun u hu => by
              simp only [List.mem_singleton] at hu; subst hu
              simpa [Std.Sat.Literal.negate] using hndM.1)
          have hsh := hwf.shared_ok _ List.mem_cons_self
          refine ⟨l.negate, hpres l.negate List.mem_cons_self hlC, ?_, ?_, ?_⟩
          · exact Or.inl (by rw [negate_negate]; exact List.mem_cons_self)
          · simpa [Std.Sat.Literal.negate] using hsh.symm
          · simpa [Std.Sat.Literal.negate] using hndM.2
        · have hF' : FalsifiesM (rest ++ T_i) C := by
            intro x hx
            have hmem := hF x hx
            exact mem_tail_of_not_neg_mem hlC hx (by simpa [List.cons_append] using hmem)
          obtain ⟨y, hy, hext, hIy, hynot⟩ :=
            analyzeFinalM_exists_ext_above hwf' hquiesc hnoM_rest hF' ⟨x₀, hx₀, hx₀not⟩
          refine ⟨y, hy, ?_, hIy, hynot⟩
          rcases hext with hd | ⟨r', hp⟩
          · exact Or.inl (List.mem_cons_of_mem _ hd)
          · exact Or.inr ⟨r', List.mem_cons_of_mem _ hp⟩
    | propS l r b =>
      simp only [analyzeFinalM]
      cases b with
      | false =>
        have hF' : FalsifiesM (rest ++ T_i) C := by
          intro x hx
          have hmem := hF x hx
          rw [List.cons_append] at hmem
          simpa using hmem
        obtain ⟨y, hy, hext, hIy, hynot⟩ :=
          analyzeFinalM_exists_ext_above hwf' hquiesc hnoM_rest hF' ⟨x₀, hx₀, hx₀not⟩
        refine ⟨y, hy, ?_, hIy, hynot⟩
        rcases hext with hd | ⟨r', hp⟩
        · exact Or.inl (List.mem_cons_of_mem _ hd)
        · exact Or.inr ⟨r', List.mem_cons_of_mem _ hp⟩
      | true =>
        by_cases hlC : l.negate ∈ C
        · have hndM : l.1 ∉ varsM rest ∧ l.1 ∉ varsM T_i := by
            have hnd := hwf.nodupM
            rw [List.cons_append, varsM_cons_propS_true, List.nodup_cons,
              varsM_append, List.mem_append, not_or] at hnd
            exact hnd.1
          have hCkeep : ∀ x ∈ C, x ∈ [l.negate] ∨ x.negate ∈ litsM (rest ++ T_i) := by
            intro x hx
            have hmem := hF x hx
            exact mem_cons_or_tail_of_mem
              (by simpa only [List.cons_append, litsM_cons_propS_true] using hmem)
          obtain ⟨_, hpres⟩ := analyzeFinalM_prefix_spec hwf' hCkeep
            (fun u hu => by
              simp only [List.mem_singleton] at hu; subst hu
              simpa [Std.Sat.Literal.negate] using hndM.1)
          have hsh := hwf.shared_ok _ List.mem_cons_self
          refine ⟨l.negate, hpres l.negate List.mem_cons_self hlC, ?_, ?_, ?_⟩
          · exact Or.inr ⟨r, by rw [negate_negate]; exact List.mem_cons_self⟩
          · simpa [Std.Sat.Literal.negate] using hsh.symm
          · simpa [Std.Sat.Literal.negate] using hndM.2
        · have hF' : FalsifiesM (rest ++ T_i) C := by
            intro x hx
            have hmem := hF x hx
            exact mem_tail_of_not_neg_mem hlC hx (by simpa [List.cons_append] using hmem)
          obtain ⟨y, hy, hext, hIy, hynot⟩ :=
            analyzeFinalM_exists_ext_above hwf' hquiesc hnoM_rest hF' ⟨x₀, hx₀, hx₀not⟩
          refine ⟨y, hy, ?_, hIy, hynot⟩
          rcases hext with hd | ⟨r', hp⟩
          · exact Or.inl (List.mem_cons_of_mem _ hd)
          · exact Or.inr ⟨r', List.mem_cons_of_mem _ hp⟩

end AnalyzeFinal

section SemanticAPI

variable {V : Type*} [DecidableEq V]

@[simp] theorem analyzeFinalS_nil (C : Clause V) : analyzeFinalS [] C = C := rfl

@[simp] theorem analyzeFinalS_cons_decideM (l : Literal V) (b : Bool) (rest : JointTrail V)
    (C : Clause V) : analyzeFinalS (.decideM l b :: rest) C = analyzeFinalS rest C := rfl

@[simp] theorem analyzeFinalS_cons_decideS (l : Literal V) (b : Bool) (rest : JointTrail V)
    (C : Clause V) : analyzeFinalS (.decideS l b :: rest) C = analyzeFinalS rest C := rfl

@[simp] theorem analyzeFinalS_cons_propM (l : Literal V) (r : Clause V) (b : Bool)
    (rest : JointTrail V) (C : Clause V) :
    analyzeFinalS (.propM l r b :: rest) C = analyzeFinalS rest C := rfl

theorem analyzeFinalS_cons_propS (l : Literal V) (r : Clause V) (b : Bool)
    (rest : JointTrail V) (C : Clause V) :
    analyzeFinalS (.propS l r b :: rest) C =
      if l.negate ∈ C then analyzeFinalS rest (resolveClause C r l)
      else analyzeFinalS rest C := rfl

@[simp] theorem analyzeFinalM_nil (C : Clause V) : analyzeFinalM [] C = C := rfl

@[simp] theorem analyzeFinalM_cons_decideM (l : Literal V) (b : Bool) (rest : JointTrail V)
    (C : Clause V) : analyzeFinalM (.decideM l b :: rest) C = analyzeFinalM rest C := rfl

@[simp] theorem analyzeFinalM_cons_decideS (l : Literal V) (b : Bool) (rest : JointTrail V)
    (C : Clause V) : analyzeFinalM (.decideS l b :: rest) C = analyzeFinalM rest C := rfl

@[simp] theorem analyzeFinalM_cons_propS (l : Literal V) (r : Clause V) (b : Bool)
    (rest : JointTrail V) (C : Clause V) :
    analyzeFinalM (.propS l r b :: rest) C = analyzeFinalM rest C := rfl

theorem analyzeFinalM_cons_propM (l : Literal V) (r : Clause V) (b : Bool)
    (rest : JointTrail V) (C : Clause V) :
    analyzeFinalM (.propM l r b :: rest) C =
      if l.negate ∈ C then analyzeFinalM rest (resolveClause C r l)
      else analyzeFinalM rest C := rfl

theorem reasonFromM_eq_some_iff (I : V → Bool) (rest : JointTrail V) (r R : Clause V) :
    reasonFromM I rest r = some R ↔
      R = analyzeFinalM rest r ∧ ∀ x ∈ R, I x.1 = true := by
  dsimp only [reasonFromM]
  split
  · rename_i h
    rw [Option.some.injEq]
    constructor
    · intro hEq; subst hEq; exact ⟨rfl, List.all_eq_true.1 h⟩
    · rintro ⟨rfl, _⟩; rfl
  · rename_i h
    constructor
    · intro hEq; cases hEq
    · rintro ⟨rfl, hI⟩; exact absurd (List.all_eq_true.2 hI) h

theorem reasonFromM_eq_none_iff (I : V → Bool) (rest : JointTrail V) (r : Clause V) :
    reasonFromM I rest r = none ↔ ∃ x ∈ analyzeFinalM rest r, I x.1 = false := by
  dsimp only [reasonFromM]
  split
  · rename_i h
    constructor
    · intro hEq; cases hEq
    · rintro ⟨x, hx, hxf⟩
      have hxt := List.all_eq_true.1 h x hx
      rw [hxf] at hxt; cases hxt
  · rename_i h
    constructor
    · intro _
      by_contra hno
      push Not at hno
      have hall : (analyzeFinalM rest r).all (fun l => I l.1) = true :=
        List.all_eq_true.2 (fun x hx => by
          cases hb : I x.1 with
          | true => rfl
          | false => exact absurd hb (hno x hx))
      exact h hall
    · intro _; rfl

theorem reasonFromS_eq_some_iff (I : V → Bool) (rest : JointTrail V) (r R : Clause V) :
    reasonFromS I rest r = some R ↔
      R = analyzeFinalS rest r ∧ ∀ x ∈ R, I x.1 = true := by
  dsimp only [reasonFromS]
  split
  · rename_i h
    rw [Option.some.injEq]
    constructor
    · intro hEq; subst hEq; exact ⟨rfl, List.all_eq_true.1 h⟩
    · rintro ⟨rfl, _⟩; rfl
  · rename_i h
    constructor
    · intro hEq; cases hEq
    · rintro ⟨rfl, hI⟩; exact absurd (List.all_eq_true.2 hI) h

end SemanticAPI

end Papers.arxiv_2306_17765
