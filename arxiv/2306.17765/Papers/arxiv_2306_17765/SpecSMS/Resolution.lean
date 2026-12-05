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

public import Papers.arxiv_2306_17765.SpecSMS.Analyze

/-!
# Inter-Modular Conflict Analysis and Asserting-Clause Extraction

This module formalizes full inter-modular conflict resolution (`resolveInterModM` and
`resolveSpecS`, calling Algorithm 1 `reasonFromM`) and asserting-clause backjump extraction
(`exists_asserting_of_allDecM`, `exists_asserting_of_allDecS`) for `specSMS`
(*Speculative SAT Modulo SAT*, `arXiv:2306.17765`).

## Main definitions

* `resolveInterModM`: inter-modular conflict analysis in `S_m` (when `S_s` has no decisions),
  logging `(rup, s, R)` and `(cp(s), m, R)` steps.
* `SpecResolveResult`, `resolveSpecS`: inter-modular conflict analysis in `S_s` during speculation
  (`⟨D^i, P⟩`), calling Algorithm 1 (`reasonFromM`) and logging `(rup, m, R)` and `(cp(m), s, R)`.

## Main results

* `resolveInterModM_spec`, `resolveSpecS_spec`: full correctness and strict modular DRUP logging
  invariants for inter-modular conflict analysis.
* `exists_asserting_of_allDecM`, `exists_asserting_of_allDecS`: asserting literal and strict
  backjump level extraction for all-decision conflict clauses.
-/

public section

namespace Papers.arxiv_2306_17765

open Cslib.Logic.PL

section InterModResolution

variable {V : Type*} [DecidableEq V]

/-- Inter-modular conflict resolution in `S_m` when `S_s` has made no decisions (used in
`⟨P, D^0⟩`, level-`≤ i` exit from speculation/validation, and `⟨D^N, F⟩`). Returns
`(C', dbS', dbM', π')` where `C'` is an all-decision clause of `S_m`. -/
@[expose] def resolveInterModM :
    JointTrail V → Clause V → CNF V → CNF V → List (ModDRUPStep V) →
      Clause V × CNF V × CNF V × List (ModDRUPStep V)
  | [], C, dbS, dbM, π => (C, dbS, dbM, π)
  | .propM l r _ :: rest, C, dbS, dbM, π =>
    if l.negate ∈ C then
      resolveInterModM rest (resolveClause C r l) dbS dbM π
    else
      resolveInterModM rest C dbS dbM π
  | .propS l r true :: rest, C, dbS, dbM, π =>
    if l.negate ∈ C then
      let R := analyzeFinalS rest r
      let π' := π ++ [.rup .s R, .cp .s .m R]
      resolveInterModM rest (resolveClause C R l) (R :: dbS) (R :: dbM) π'
    else
      resolveInterModM rest C dbS dbM π
  | _ :: rest, C, dbS, dbM, π =>
    resolveInterModM rest C dbS dbM π

/-- Specification of `resolveInterModM`: preserves `ValidModDRUPPrefix`, keeps databases subsets of
active clauses, produces an RUP clause `C'` in `dbM'`, and ensures every literal of `C'` is the
negation of a `decideM` entry in `T` (or in `keep`). -/
theorem resolveInterModM_spec {Φs Φm : CNF V} {I : V → Bool} {V_all : List V} :
    ∀ {T : JointTrail V} {C : Clause V} {dbS dbM : CNF V} {π : List (ModDRUPStep V)}
      {keep : List (Literal V)},
      TrailWF I V_all dbS dbM T →
      (∀ e ∈ T, ∀ l b, e ≠ .decideS l b) →
      ValidModDRUPPrefix Φs Φm I π →
      (∀ c ∈ dbS, c ∈ modActiveClauses π .s) →
      (∀ c ∈ dbM, c ∈ modActiveClauses π .m) →
      IsRUP dbM C →
      (∀ x ∈ C, x ∈ keep ∨ x.negate ∈ litsM T) →
      (∀ u ∈ keep, u.1 ∉ varsM T) →
      let res := resolveInterModM T C dbS dbM π
      ValidModDRUPPrefix Φs Φm I res.2.2.2 ∧
      (∀ c ∈ dbS, c ∈ res.2.1) ∧ (∀ c ∈ dbM, c ∈ res.2.2.1) ∧
      (∀ c ∈ res.2.1, c ∈ modActiveClauses res.2.2.2 .s) ∧
      (∀ c ∈ res.2.2.1, c ∈ modActiveClauses res.2.2.2 .m) ∧
      IsRUP res.2.2.1 res.1 ∧
      (∀ x ∈ res.1, x ∈ keep ∨ ∃ b, JointEntry.decideM x.negate b ∈ T)
  | [], C, dbS, dbM, π, keep, _, _, hπ, hactS, hactM, hrup, hC, _ => by
    refine ⟨hπ, fun _ h => h, fun _ h => h, hactS, hactM, hrup, fun x hx => ?_⟩
    rcases hC x hx with hk | hnil
    · exact Or.inl hk
    · simp at hnil
  | e :: rest, C, dbS, dbM, π, keep, hwf, hnoS, hπ, hactS, hactM, hrup, hC, hkeep => by
    have hwf_rest : TrailWF I V_all dbS dbM rest := by
      have : e :: rest = [e] ++ rest := rfl
      rw [this] at hwf
      exact hwf.of_append_right
    have hnoS_rest : ∀ e' ∈ rest, ∀ l b, e' ≠ .decideS l b :=
      fun e' he' => hnoS e' (List.mem_cons_of_mem _ he')
    have hkeep_rest : ∀ u ∈ keep, u.1 ∉ varsM rest := fun u hu hmem =>
      hkeep u hu (mem_varsM_cons_of_mem hmem)
    cases e with
    | decideS l b => exact absurd rfl (hnoS _ List.mem_cons_self l b)
    | decideM l b =>
      simp only [resolveInterModM]
      have hndM : l.1 ∉ varsM rest := by
        have hnd := hwf.nodupM
        rw [varsM_cons_decideM, List.nodup_cons] at hnd
        exact hnd.1
      have hkeep' : ∀ u ∈ l.negate :: keep, u.1 ∉ varsM rest := by
        intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hu'
        · simpa [Std.Sat.Literal.negate] using hndM
        · exact hkeep_rest u hu'
      have hC' : ∀ x ∈ C, x ∈ (l.negate :: keep) ∨ x.negate ∈ litsM rest := by
        intro x hx
        rcases hC x hx with hk | hmem
        · exact Or.inl (List.mem_cons_of_mem _ hk)
        · rw [litsM_cons_decideM, List.mem_cons] at hmem
          rcases hmem with hnegEq | htail
          · left; rw [← hnegEq, negate_negate]; exact List.mem_cons_self
          · exact Or.inr htail
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
        resolveInterModM_spec hwf_rest hnoS_rest hπ hactS hactM hrup hC' hkeep'
      refine ⟨h1, h2, h3, h4, h5, h6, fun x hx => ?_⟩
      rcases h7 x hx with hk | ⟨b', hb'⟩
      · simp only [List.mem_cons] at hk
        rcases hk with rfl | hk'
        · exact Or.inr ⟨b, by rw [negate_negate]; exact List.mem_cons_self⟩
        · exact Or.inl hk'
      · exact Or.inr ⟨b', List.mem_cons_of_mem _ hb'⟩
    | propM l r b =>
      simp only [resolveInterModM]
      by_cases hlC : l.negate ∈ C
      · simp only [hlC, ↓reduceIte]
        obtain ⟨h1, _⟩ := hwf.reasons [] (.propM l r b) rest rfl
        obtain ⟨hrdb, hlr, hfalse⟩ := h1 l r b rfl
        have hC' : ∀ x ∈ resolveClause C r l, x ∈ keep ∨ x.negate ∈ litsM rest := by
          intro x hx
          rw [mem_resolveClause_iff] at hx
          rcases hx with ⟨hxC, hne⟩ | ⟨hxr, hne⟩
          · rcases hC x hxC with hk | hmem
            · exact Or.inl hk
            · right
              rw [litsM_cons_propM, List.mem_cons] at hmem
              rcases hmem with hnegEq | htail
              · exact absurd (by rw [← negate_negate x, hnegEq]) hne
              · exact htail
          · exact Or.inr (hfalse x hxr hne)
        obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := resolveInterModM_spec hwf_rest hnoS_rest hπ hactS
          hactM (isRUP_resolve hrup hrdb hlr) hC' hkeep_rest
        refine ⟨o1, o2, o3, o4, o5, o6, fun x hx => ?_⟩
        rcases o7 x hx with hk | ⟨b', hb'⟩
        · exact Or.inl hk
        · exact Or.inr ⟨b', List.mem_cons_of_mem _ hb'⟩
      · simp only [hlC, ↓reduceIte]
        have hC' : ∀ x ∈ C, x ∈ keep ∨ x.negate ∈ litsM rest := by
          intro x hx
          rcases hC x hx with hk | hmem
          · exact Or.inl hk
          · right
            rw [litsM_cons_propM, List.mem_cons] at hmem
            rcases hmem with hnegEq | htail
            · exfalso
              have hxEq : x = l.negate := by rw [← negate_negate x, hnegEq]
              exact hlC (hxEq ▸ hx)
            · exact htail
        obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ :=
          resolveInterModM_spec hwf_rest hnoS_rest hπ hactS hactM hrup hC' hkeep_rest
        refine ⟨o1, o2, o3, o4, o5, o6, fun x hx => ?_⟩
        rcases o7 x hx with hk | ⟨b', hb'⟩
        · exact Or.inl hk
        · exact Or.inr ⟨b', List.mem_cons_of_mem _ hb'⟩
    | propS l r b =>
      cases b with
      | false =>
        simp only [resolveInterModM]
        have hC' : ∀ x ∈ C, x ∈ keep ∨ x.negate ∈ litsM rest := by
          intro x hx
          rcases hC x hx with hk | hmem
          · exact Or.inl hk
          · simpa using Or.inr hmem
        obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ :=
          resolveInterModM_spec hwf_rest hnoS_rest hπ hactS hactM hrup hC' hkeep_rest
        refine ⟨o1, o2, o3, o4, o5, o6, fun x hx => ?_⟩
        rcases o7 x hx with hk | ⟨b', hb'⟩
        · exact Or.inl hk
        · exact Or.inr ⟨b', List.mem_cons_of_mem _ hb'⟩
      | true =>
        simp only [resolveInterModM]
        by_cases hlC : l.negate ∈ C
        · simp only [hlC, ↓reduceIte]
          obtain ⟨_, h2⟩ := hwf.reasons [] (.propS l r true) rest rfl
          obtain ⟨hrdb, hlr, hfalse⟩ := h2 l r true rfl
          let R := analyzeFinalS rest r
          have hshl : I l.1 = true := (hwf.shared_ok _ List.mem_cons_self).symm
          have hndS : l.1 ∉ varsS rest := by
            have hnd := hwf.nodupS
            rw [varsS_cons_propS, List.nodup_cons] at hnd
            exact hnd.1
          have hwf_rest_nil : TrailWF I V_all dbS dbM (rest ++ []) := by simpa using hwf_rest
          have hR_rup : IsRUP dbS R := analyzeFinalS_isRUP hwf_rest_nil (isRUP_of_mem hrdb)
          have hr_spec : ∀ x ∈ r, x ∈ [l] ∨ x.negate ∈ litsS (rest ++ []) := by
            intro x hx
            by_cases hxl : x = l
            · exact Or.inl (by simp [hxl])
            · exact Or.inr (by simpa using hfalse x hx hxl)
          obtain ⟨hR_mem, hR_keep⟩ := analyzeFinalS_prefix_spec hwf_rest_nil hr_spec
            (fun u hu => by simp only [List.mem_singleton] at hu; exact hu ▸ hndS)
          have hlR : l ∈ R := hR_keep l List.mem_cons_self hlr
          have hRI : ∀ x ∈ R, I x.1 = true := by
            intro x hx
            rcases hR_mem x hx with hk | hnil | hnp
            · simp only [List.mem_singleton] at hk; exact hk ▸ hshl
            · simp at hnil
            · rcases hnp with ⟨b', hb'⟩ | hm | ⟨r', hr'⟩
              · exact absurd rfl (hnoS_rest _ hb' _ b')
              · have hsh := hwf_rest.shared_ok _ hm
                simpa [Std.Sat.Literal.negate] using hsh.symm
              · have hsh := hwf_rest.shared_ok _ hr'
                simpa [Std.Sat.Literal.negate] using hsh.symm
          have hR_other : ∀ x ∈ R, x ≠ l → x.negate ∈ litsM rest := by
            intro x hx hne
            rcases hR_mem x hx with hk | hnil | hnp
            · simp only [List.mem_singleton] at hk; exact absurd hk hne
            · simp at hnil
            · rcases hnp with ⟨b', hb'⟩ | hm | ⟨r', hr'⟩
              · exact absurd rfl (hnoS_rest _ hb' _ b')
              · exact List.mem_filterMap.2 ⟨.decideM x.negate true, hm, rfl⟩
              · exact List.mem_filterMap.2 ⟨.propM x.negate r' true, hr', rfl⟩
          have hπ1 : ValidModDRUPPrefix Φs Φm I (π ++ [.rup .s R]) :=
            hπ.append_rup (hR_rup.mono hactS)
          have hR_actS : R ∈ modActiveClauses (π ++ [.rup .s R]) .s := by
            rw [modActiveClauses_append_singleton]; simp
          have hπ2 : ValidModDRUPPrefix Φs Φm I (π ++ [.rup .s R, .cp .s .m R]) := by
            have hEq : π ++ [.rup .s R, .cp .s .m R] = (π ++ [.rup .s R]) ++ [.cp .s .m R] := by
              simp [List.append_assoc]
            rw [hEq]
            exact hπ1.append_cp hR_actS hRI
          have hactS' : ∀ c ∈ R :: dbS,
              c ∈ modActiveClauses (π ++ [.rup .s R, .cp .s .m R]) .s := by
            intro c hc
            have hEq : π ++ [.rup .s R, .cp .s .m R] = (π ++ [.rup .s R]) ++ [.cp .s .m R] := by
              simp [List.append_assoc]
            rw [hEq, modActiveClauses_append_singleton]
            simp only [modActiveStep_cp, reduceCtorEq, ↓reduceIte]
            cases hc with
            | head => exact hR_actS
            | tail _ hct =>
              exact modActiveClauses_mono_of_append_noDel
                (fun _ h => by simp only [List.mem_singleton] at h; subst h; rfl)
                .s c (hactS c hct)
          have hactM' : ∀ c ∈ R :: dbM,
              c ∈ modActiveClauses (π ++ [.rup .s R, .cp .s .m R]) .m := by
            intro c hc
            have hEq : π ++ [.rup .s R, .cp .s .m R] = (π ++ [.rup .s R]) ++ [.cp .s .m R] := by
              simp [List.append_assoc]
            rw [hEq, modActiveClauses_append_singleton]
            simp only [modActiveStep_cp, ↓reduceIte, List.mem_cons]
            cases hc with
            | head => exact Or.inl rfl
            | tail _ hct =>
              exact Or.inr (modActiveClauses_mono_of_append_noDel
                (fun _ h => by simp only [List.mem_singleton] at h; subst h; rfl)
                .m c (hactM c hct))
          have hwf' : TrailWF I V_all (R :: dbS) (R :: dbM) rest :=
            hwf_rest.mono_db (fun _ h => List.mem_cons_of_mem _ h)
              (fun _ h => List.mem_cons_of_mem _ h)
          have hrup' : IsRUP (R :: dbM) (resolveClause C R l) :=
            isRUP_resolve (hrup.mono fun _ h => List.mem_cons_of_mem _ h) List.mem_cons_self hlR
          have hC' : ∀ x ∈ resolveClause C R l, x ∈ keep ∨ x.negate ∈ litsM rest := by
            intro x hx
            rw [mem_resolveClause_iff] at hx
            rcases hx with ⟨hxC, hne⟩ | ⟨hxR, hne⟩
            · rcases hC x hxC with hk | hmem
              · exact Or.inl hk
              · right
                rw [litsM_cons_propS_true, List.mem_cons] at hmem
                rcases hmem with hnegEq | htail
                · exact absurd (by rw [← negate_negate x, hnegEq]) hne
                · exact htail
            · exact Or.inr (hR_other x hxR hne)
          obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ :=
            resolveInterModM_spec hwf' hnoS_rest hπ2 hactS' hactM' hrup' hC' hkeep_rest
          refine ⟨o1, fun c hc => o2 c (List.mem_cons_of_mem _ hc),
            fun c hc => o3 c (List.mem_cons_of_mem _ hc), o4, o5, o6, fun x hx => ?_⟩
          rcases o7 x hx with hk | ⟨b', hb'⟩
          · exact Or.inl hk
          · exact Or.inr ⟨b', List.mem_cons_of_mem _ hb'⟩
        · simp only [hlC, ↓reduceIte]
          have hC' : ∀ x ∈ C, x ∈ keep ∨ x.negate ∈ litsM rest := by
            intro x hx
            rcases hC x hx with hk | hmem
            · exact Or.inl hk
            · right
              rw [litsM_cons_propS_true, List.mem_cons] at hmem
              rcases hmem with hnegEq | htail
              · exfalso
                have hxEq : x = l.negate := by rw [← negate_negate x, hnegEq]
                exact hlC (hxEq ▸ hx)
              · exact htail
          obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ :=
            resolveInterModM_spec hwf_rest hnoS_rest hπ hactS hactM hrup hC' hkeep_rest
          refine ⟨o1, o2, o3, o4, o5, o6, fun x hx => ?_⟩
          rcases o7 x hx with hk | ⟨b', hb'⟩
          · exact Or.inl hk
          · exact Or.inr ⟨b', List.mem_cons_of_mem _ hb'⟩

/-- Outcome of inter-modular conflict resolution in `S_s` during speculation (`⟨D^i, P⟩`). -/
inductive SpecResolveResult (V : Type*) where
  /-- Algorithm 1 (`Reason`) failed on shared literal `lit` (depends on a local variable of `S_m`),
  triggering `REFINE` with `refineLit = lit`. -/
  | refine (lit : Literal V) (dbS : CNF V) (log : List (ModDRUPStep V))
  /-- All external literals above `specLevel` were successfully explained by interface clauses from
  `S_m`, yielding conflict clause `clause`. -/
  | resolved (clause : Clause V) (dbS : CNF V) (log : List (ModDRUPStep V))

/-- Inter-modular conflict analysis in `S_s` over suffix `T_above` during speculation
(`T = T_above ++ T_i`), invoking Algorithm 1 (`reasonFromM`) on shared propagations from `S_m`.
Note that copied interface clauses `R` are logged via `(rup, m, R)` and `(cp(m), s, R)` and added
to `dbS` (the requesting solver, matching Algorithm 1 line 570), leaving `dbM` unchanged. -/
@[expose] def resolveSpecS (I : V → Bool) :
    JointTrail V → JointTrail V → Clause V → CNF V → List (ModDRUPStep V) →
      SpecResolveResult V
  | [], _, C, dbS, π => .resolved C dbS π
  | .propS l r _ :: rest, T_i, C, dbS, π =>
    if l.negate ∈ C then
      resolveSpecS I rest T_i (resolveClause C r l) dbS π
    else
      resolveSpecS I rest T_i C dbS π
  | .propM l r true :: rest, T_i, C, dbS, π =>
    if l.negate ∈ C then
      match reasonFromM I (rest ++ T_i) r with
      | none => .refine l dbS π
      | some R =>
        let π' := π ++ [.rup .m R, .cp .m .s R]
        resolveSpecS I rest T_i (resolveClause C R l) (R :: dbS) π'
    else
      resolveSpecS I rest T_i C dbS π
  | _ :: rest, T_i, C, dbS, π =>
    resolveSpecS I rest T_i C dbS π

/-- Full correctness specification of `resolveSpecS` (Algorithm 1 in speculation mode `⟨D^i, P⟩`).
-/
theorem resolveSpecS_spec {Φs Φm : CNF V} {I : V → Bool} {V_all : List V} :
    ∀ {T_above T_i : JointTrail V} {C : Clause V} {dbS dbM : CNF V} {π : List (ModDRUPStep V)}
      {keep : List (Literal V)},
      TrailWF I V_all dbS dbM (T_above ++ T_i) →
      (∀ e ∈ T_above, ∀ l b, e ≠ .decideM l b) →
      ValidModDRUPPrefix Φs Φm I π →
      (∀ c ∈ dbS, c ∈ modActiveClauses π .s) →
      (∀ c ∈ dbM, c ∈ modActiveClauses π .m) →
      IsRUP dbS C →
      (∀ x ∈ C, x ∈ keep ∨ x.negate ∈ litsS (T_above ++ T_i)) →
      (∀ u ∈ keep, u.1 ∉ varsS T_above) →
      match resolveSpecS I T_above T_i C dbS π with
      | .refine lit dbS' π' =>
        ValidModDRUPPrefix Φs Φm I π' ∧
        (∀ c ∈ dbS, c ∈ dbS') ∧
        (∀ c ∈ dbS', c ∈ modActiveClauses π' .s) ∧
        (∀ c ∈ dbM, c ∈ modActiveClauses π' .m) ∧
        I lit.1 = true ∧ lit.1 ∈ V_all ∧ lit.1 ∉ varsM T_i
      | .resolved C' dbS' π' =>
        ValidModDRUPPrefix Φs Φm I π' ∧
        (∀ c ∈ dbS, c ∈ dbS') ∧
        (∀ c ∈ dbS', c ∈ modActiveClauses π' .s) ∧
        (∀ c ∈ dbM, c ∈ modActiveClauses π' .m) ∧
        IsRUP dbS' C' ∧
        (∀ x ∈ C', x ∈ keep ∨ x.negate ∈ litsS T_i ∨ ∃ b, JointEntry.decideS x.negate b ∈ T_above)
  | [], _, C, dbS, _, π, _, _, _, hπ, hactS, hactM, hrup, hC, _ => by
    refine ⟨hπ, fun _ h => h, hactS, hactM, hrup, fun x hx => ?_⟩
    rcases hC x hx with hk | hTi
    · exact Or.inl hk
    · exact Or.inr (Or.inl hTi)
  | e :: rest, T_i, C, dbS, dbM, π, keep, hwf, hnoM, hπ, hactS, hactM, hrup, hC, hkeep => by
    have hwf_rest : TrailWF I V_all dbS dbM (rest ++ T_i) := by
      have : e :: (rest ++ T_i) = [e] ++ (rest ++ T_i) := rfl
      rw [List.cons_append, this] at hwf
      exact hwf.of_append_right
    have hnoM_rest : ∀ e' ∈ rest, ∀ l b, e' ≠ .decideM l b :=
      fun e' he' => hnoM e' (List.mem_cons_of_mem _ he')
    have hkeep_rest : ∀ u ∈ keep, u.1 ∉ varsS rest := fun u hu hmem =>
      hkeep u hu (mem_varsS_cons_of_mem hmem)
    cases e with
    | decideM l b => exact absurd rfl (hnoM _ List.mem_cons_self l b)
    | decideS l b =>
      simp only [resolveSpecS]
      have hndS : l.1 ∉ varsS rest := by
        have hnd := hwf.nodupS
        rw [List.cons_append] at hnd
        rw [varsS_cons_decideS, List.nodup_cons, varsS_append, List.mem_append, not_or] at hnd
        exact hnd.1.1
      have hkeep' : ∀ u ∈ l.negate :: keep, u.1 ∉ varsS rest := by
        intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hu'
        · simpa [Std.Sat.Literal.negate] using hndS
        · exact hkeep_rest u hu'
      have hC' : ∀ x ∈ C, x ∈ (l.negate :: keep) ∨ x.negate ∈ litsS (rest ++ T_i) := by
        intro x hx
        rcases hC x hx with hk | hmem
        · exact Or.inl (List.mem_cons_of_mem _ hk)
        · rw [List.cons_append] at hmem
          rw [litsS_cons_decideS, List.mem_cons] at hmem
          rcases hmem with hnegEq | htail
          · left; rw [← hnegEq, negate_negate]; exact List.mem_cons_self
          · exact Or.inr htail
      have hrec := resolveSpecS_spec (I := I) hwf_rest hnoM_rest hπ hactS hactM hrup hC' hkeep'
      cases hres : resolveSpecS I rest T_i C dbS π with
      | refine lit dbS' π' => simpa [hres] using hrec
      | resolved C' dbS' π' =>
        simp only [hres] at hrec
        obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hrec
        refine ⟨o1, o2, o3, o4, o5, fun x hx => ?_⟩
        rcases o6 x hx with hk | hTi | ⟨b', hb'⟩
        · simp only [List.mem_cons] at hk
          rcases hk with rfl | hk'
          · exact Or.inr (Or.inr ⟨b, by rw [negate_negate]; exact List.mem_cons_self⟩)
          · exact Or.inl hk'
        · exact Or.inr (Or.inl hTi)
        · exact Or.inr (Or.inr ⟨b', List.mem_cons_of_mem _ hb'⟩)
    | propS l r b =>
      simp only [resolveSpecS]
      by_cases hlC : l.negate ∈ C
      · simp only [hlC, ↓reduceIte]
        obtain ⟨_, h2⟩ := hwf.reasons [] (.propS l r b) (rest ++ T_i) rfl
        obtain ⟨hrdb, hlr, hfalse⟩ := h2 l r b rfl
        have hC' : ∀ x ∈ resolveClause C r l, x ∈ keep ∨ x.negate ∈ litsS (rest ++ T_i) := by
          intro x hx
          rw [mem_resolveClause_iff] at hx
          rcases hx with ⟨hxC, hne⟩ | ⟨hxr, hne⟩
          · rcases hC x hxC with hk | hmem
            · exact Or.inl hk
            · right
              rw [List.cons_append] at hmem
              rw [litsS_cons_propS, List.mem_cons] at hmem
              rcases hmem with hnegEq | htail
              · exact absurd (by rw [← negate_negate x, hnegEq]) hne
              · exact htail
          · exact Or.inr (hfalse x hxr hne)
        have hrec := resolveSpecS_spec (I := I) hwf_rest hnoM_rest hπ hactS hactM
          (isRUP_resolve hrup hrdb hlr) hC' hkeep_rest
        cases hres : resolveSpecS I rest T_i (resolveClause C r l) dbS π with
        | refine lit dbS' π' => simpa [hres] using hrec
        | resolved C' dbS' π' =>
          simp only [hres] at hrec
          obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hrec
          refine ⟨o1, o2, o3, o4, o5, fun x hx => ?_⟩
          rcases o6 x hx with hk | hTi | ⟨b', hb'⟩
          · exact Or.inl hk
          · exact Or.inr (Or.inl hTi)
          · exact Or.inr (Or.inr ⟨b', List.mem_cons_of_mem _ hb'⟩)
      · simp only [hlC, ↓reduceIte]
        have hC' : ∀ x ∈ C, x ∈ keep ∨ x.negate ∈ litsS (rest ++ T_i) := by
          intro x hx
          rcases hC x hx with hk | hmem
          · exact Or.inl hk
          · right
            rw [List.cons_append] at hmem
            rw [litsS_cons_propS, List.mem_cons] at hmem
            rcases hmem with hnegEq | htail
            · exfalso
              have hxEq : x = l.negate := by rw [← negate_negate x, hnegEq]
              exact hlC (hxEq ▸ hx)
            · exact htail
        have hrec :=
          resolveSpecS_spec (I := I) hwf_rest hnoM_rest hπ hactS hactM hrup hC' hkeep_rest
        cases hres : resolveSpecS I rest T_i C dbS π with
        | refine lit dbS' π' => simpa [hres] using hrec
        | resolved C' dbS' π' =>
          simp only [hres] at hrec
          obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hrec
          refine ⟨o1, o2, o3, o4, o5, fun x hx => ?_⟩
          rcases o6 x hx with hk | hTi | ⟨b', hb'⟩
          · exact Or.inl hk
          · exact Or.inr (Or.inl hTi)
          · exact Or.inr (Or.inr ⟨b', List.mem_cons_of_mem _ hb'⟩)
    | propM l r b =>
      cases b with
      | false =>
        simp only [resolveSpecS]
        have hC' : ∀ x ∈ C, x ∈ keep ∨ x.negate ∈ litsS (rest ++ T_i) := by
          intro x hx
          rcases hC x hx with hk | hmem
          · exact Or.inl hk
          · rw [List.cons_append] at hmem
            simpa using Or.inr hmem
        have hrec :=
          resolveSpecS_spec (I := I) hwf_rest hnoM_rest hπ hactS hactM hrup hC' hkeep_rest
        cases hres : resolveSpecS I rest T_i C dbS π with
        | refine lit dbS' π' => simpa [hres] using hrec
        | resolved C' dbS' π' =>
          simp only [hres] at hrec
          obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hrec
          refine ⟨o1, o2, o3, o4, o5, fun x hx => ?_⟩
          rcases o6 x hx with hk | hTi | ⟨b', hb'⟩
          · exact Or.inl hk
          · exact Or.inr (Or.inl hTi)
          · exact Or.inr (Or.inr ⟨b', List.mem_cons_of_mem _ hb'⟩)
      | true =>
        simp only [resolveSpecS]
        by_cases hlC : l.negate ∈ C
        · simp only [hlC, ↓reduceIte]
          have hshl : I l.1 = true := (hwf.shared_ok _ List.mem_cons_self).symm
          have hlV : l.1 ∈ V_all :=
            hwf.varsM_sub l.1 (by rw [List.cons_append]; simp)
          have hlnotTi : l.1 ∉ varsM T_i := by
            have hnd := hwf.nodupM
            rw [List.cons_append] at hnd
            rw [varsM_cons_propM, List.nodup_cons, varsM_append, List.mem_append, not_or] at hnd
            exact hnd.1.2
          cases hreason : reasonFromM I (rest ++ T_i) r with
          | none =>
            exact ⟨hπ, fun _ h => h, hactS, hactM, hshl, hlV, hlnotTi⟩
          | some R =>
            obtain ⟨rfl, hRI⟩ := (reasonFromM_eq_some_iff I (rest ++ T_i) r R).1 hreason
            obtain ⟨h1, _⟩ := hwf.reasons [] (.propM l r true) (rest ++ T_i) rfl
            obtain ⟨hrdb, hlr, hfalse⟩ := h1 l r true rfl
            have hndM : l.1 ∉ varsM (rest ++ T_i) := by
              have hnd := hwf.nodupM
              rw [List.cons_append, varsM_cons_propM, List.nodup_cons] at hnd
              exact hnd.1
            have hwf_rest_nil : TrailWF I V_all dbS dbM ((rest ++ T_i) ++ []) := by
              simpa using hwf_rest
            have hR_rup : IsRUP dbM (analyzeFinalM (rest ++ T_i) r) :=
              analyzeFinalM_isRUP hwf_rest_nil (isRUP_of_mem hrdb)
            have hr_spec : ∀ x ∈ r, x ∈ [l] ∨ x.negate ∈ litsM ((rest ++ T_i) ++ []) := by
              intro x hx
              by_cases hxl : x = l
              · exact Or.inl (by simp [hxl])
              · exact Or.inr (by simpa using hfalse x hx hxl)
            obtain ⟨hR_mem, hR_keep⟩ := analyzeFinalM_prefix_spec hwf_rest_nil hr_spec
              (fun u hu => by simp only [List.mem_singleton] at hu; exact hu ▸ hndM)
            have hlR : l ∈ analyzeFinalM (rest ++ T_i) r := hR_keep l List.mem_cons_self hlr
            have hR_other : ∀ x ∈ analyzeFinalM (rest ++ T_i) r,
                x ≠ l → x.negate ∈ litsS (rest ++ T_i) := by
              intro x hx hne
              have hIx : I x.1 = true := hRI x hx
              have hnegM : x.negate ∈ litsM (rest ++ T_i) := by
                rcases hR_mem x hx with hk | hnil | hnp
                · simp only [List.mem_singleton] at hk; exact absurd hk hne
                · simp at hnil
                · rcases hnp with ⟨b', hb'⟩ | hs | ⟨r', hr'⟩
                  · exact List.mem_filterMap.2 ⟨.decideM x.negate b', hb', rfl⟩
                  · exact List.mem_filterMap.2 ⟨.decideS x.negate true, hs, rfl⟩
                  · exact List.mem_filterMap.2 ⟨.propS x.negate r' true, hr', rfl⟩
              exact (hwf_rest.mem_litsM_iff_mem_litsS_of_shared
                (by simpa [Std.Sat.Literal.negate] using hIx)).1 hnegM
            set R' := analyzeFinalM (rest ++ T_i) r
            have hπ1 : ValidModDRUPPrefix Φs Φm I (π ++ [.rup .m R']) :=
              hπ.append_rup (hR_rup.mono hactM)
            have hR_actM : R' ∈ modActiveClauses (π ++ [.rup .m R']) .m := by
              rw [modActiveClauses_append_singleton]; simp
            have hπ2 : ValidModDRUPPrefix Φs Φm I (π ++ [.rup .m R', .cp .m .s R']) := by
              have hEq : π ++ [.rup .m R', .cp .m .s R'] =
                  (π ++ [.rup .m R']) ++ [.cp .m .s R'] := by simp [List.append_assoc]
              rw [hEq]
              exact hπ1.append_cp hR_actM hRI
            have hactS' : ∀ c ∈ R' :: dbS,
                c ∈ modActiveClauses (π ++ [.rup .m R', .cp .m .s R']) .s := by
              intro c hc
              have hEq : π ++ [.rup .m R', .cp .m .s R'] =
                  (π ++ [.rup .m R']) ++ [.cp .m .s R'] := by simp [List.append_assoc]
              rw [hEq, modActiveClauses_append_singleton]
              simp only [modActiveStep_cp, ↓reduceIte, List.mem_cons]
              cases hc with
              | head => exact Or.inl rfl
              | tail _ hct =>
                exact Or.inr (modActiveClauses_mono_of_append_noDel
                  (fun _ h => by simp only [List.mem_singleton] at h; subst h; rfl)
                  .s c (hactS c hct))
            have hactM' : ∀ c ∈ dbM,
                c ∈ modActiveClauses (π ++ [.rup .m R', .cp .m .s R']) .m := by
              intro c hc
              exact modActiveClauses_mono_of_append_noDel
                (fun s hs => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
                  rcases hs with rfl | rfl <;> rfl)
                .m c (hactM c hc)
            have hwf' : TrailWF I V_all (R' :: dbS) dbM (rest ++ T_i) :=
              hwf_rest.mono_db (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h)
            have hrup' : IsRUP (R' :: dbS) (resolveClause C R' l) :=
              isRUP_resolve (hrup.mono fun _ h => List.mem_cons_of_mem _ h) List.mem_cons_self hlR
            have hC' : ∀ x ∈ resolveClause C R' l,
                x ∈ keep ∨ x.negate ∈ litsS (rest ++ T_i) := by
              intro x hx
              rw [mem_resolveClause_iff] at hx
              rcases hx with ⟨hxC, hne⟩ | ⟨hxR, hne⟩
              · rcases hC x hxC with hk | hmem
                · exact Or.inl hk
                · right
                  rw [List.cons_append, litsS_cons_propM_true, List.mem_cons] at hmem
                  rcases hmem with hnegEq | htail
                  · exact absurd (by rw [← negate_negate x, hnegEq]) hne
                  · exact htail
              · exact Or.inr (hR_other x hxR hne)
            have hrec := resolveSpecS_spec (I := I) hwf' hnoM_rest hπ2 hactS' hactM' hrup'
              hC' hkeep_rest
            dsimp only
            cases hres : resolveSpecS I rest T_i (resolveClause C R' l) (R' :: dbS)
                (π ++ [.rup .m R', .cp .m .s R']) with
            | refine lit dbS' π' =>
              simp only [hres] at hrec
              exact ⟨hrec.1, fun c hc => hrec.2.1 c (List.mem_cons_of_mem _ hc),
                hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1, hrec.2.2.2.2.2.2⟩
            | resolved C' dbS' π' =>
              simp only [hres] at hrec
              obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hrec
              refine ⟨o1, fun c hc => o2 c (List.mem_cons_of_mem _ hc),
                o3, o4, o5, fun x hx => ?_⟩
              rcases o6 x hx with hk | hTi | ⟨b', hb'⟩
              · exact Or.inl hk
              · exact Or.inr (Or.inl hTi)
              · exact Or.inr (Or.inr ⟨b', List.mem_cons_of_mem _ hb'⟩)
        · simp only [hlC, ↓reduceIte]
          have hC' : ∀ x ∈ C, x ∈ keep ∨ x.negate ∈ litsS (rest ++ T_i) := by
            intro x hx
            rcases hC x hx with hk | hmem
            · exact Or.inl hk
            · right
              rw [List.cons_append] at hmem
              rw [litsS_cons_propM_true, List.mem_cons] at hmem
              rcases hmem with hnegEq | htail
              · exfalso
                have hxEq : x = l.negate := by rw [← negate_negate x, hnegEq]
                exact hlC (hxEq ▸ hx)
              · exact htail
          have hrec :=
            resolveSpecS_spec (I := I) hwf_rest hnoM_rest hπ hactS hactM hrup hC' hkeep_rest
          cases hres : resolveSpecS I rest T_i C dbS π with
          | refine lit dbS' π' => simpa [hres] using hrec
          | resolved C' dbS' π' =>
            simp only [hres] at hrec
            obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hrec
            refine ⟨o1, o2, o3, o4, o5, fun x hx => ?_⟩
            rcases o6 x hx with hk | hTi | ⟨b', hb'⟩
            · exact Or.inl hk
            · exact Or.inr (Or.inl hTi)
            · exact Or.inr (Or.inr ⟨b', List.mem_cons_of_mem _ hb'⟩)

end InterModResolution

section AssertingExtraction

variable {V : Type*} [DecidableEq V]

private theorem decideM_unique_at_level {T : JointTrail V} (hnd : (varsM T).Nodup)
    {d₁ d₂ : Literal V} {b₁ b₂ : Bool}
    (h1 : JointEntry.decideM d₁ b₁ ∈ T) (h2 : JointEntry.decideM d₂ b₂ ∈ T)
    (hlev : litLevelM T d₁ = litLevelM T d₂) : d₁ = d₂ := by
  induction T with
  | nil => simp at h1
  | cons e rest ih =>
    have hnd_rest : (varsM rest).Nodup := by
      rw [varsM_cons] at hnd
      cases hopt : e.litM with
      | none => rw [hopt] at hnd; exact hnd
      | some u =>
        rw [hopt] at hnd
        exact (List.nodup_cons.1 hnd).2
    simp only [List.mem_cons] at h1 h2
    rcases h1 with rfl | h1' <;> rcases h2 with h2eq | h2'
    · cases h2eq; rfl
    · exfalso
      have hne : d₁ ≠ d₂ := by
        intro hEq; subst hEq
        rw [varsM_cons_decideM, List.nodup_cons] at hnd
        exact hnd.1 (mem_varsM_of_mem_litsM
          (List.mem_filterMap.2 ⟨.decideM d₁ b₂, h2', rfl⟩))
      rw [litLevelM_cons, litLevelM_cons] at hlev
      simp only [JointEntry.litM_decideM, ↓reduceIte, Option.some.injEq, hne] at hlev
      have hle := litLevelM_le_level rest d₂
      have hstep : level (JointEntry.decideM d₁ b₁ :: rest) = level rest + 1 := by
        simp [level_cons]
      omega
    · exfalso
      subst h2eq
      have hne : d₂ ≠ d₁ := by
        intro hEq; subst hEq
        rw [varsM_cons_decideM, List.nodup_cons] at hnd
        exact hnd.1 (mem_varsM_of_mem_litsM
          (List.mem_filterMap.2 ⟨.decideM d₂ b₁, h1', rfl⟩))
      rw [litLevelM_cons, litLevelM_cons] at hlev
      simp only [JointEntry.litM_decideM, ↓reduceIte, Option.some.injEq, hne] at hlev
      have hle := litLevelM_le_level rest d₁
      have hstep : level (JointEntry.decideM d₂ b₂ :: rest) = level rest + 1 := by
        simp [level_cons]
      omega
    · have hne1 : e.litM ≠ some d₁ := by
        intro hEq
        rw [varsM_cons, hEq, List.nodup_cons] at hnd
        exact hnd.1 (mem_varsM_of_mem_litsM
          (List.mem_filterMap.2 ⟨.decideM d₁ b₁, h1', rfl⟩))
      have hne2 : e.litM ≠ some d₂ := by
        intro hEq
        rw [varsM_cons, hEq, List.nodup_cons] at hnd
        exact hnd.1 (mem_varsM_of_mem_litsM
          (List.mem_filterMap.2 ⟨.decideM d₂ b₂, h2', rfl⟩))
      rw [litLevelM_cons, litLevelM_cons] at hlev
      simp only [hne1, hne2, ↓reduceIte] at hlev
      exact ih hnd_rest h1' h2' hlev

private theorem decideS_unique_at_level {T : JointTrail V} (hnd : (varsS T).Nodup)
    {d₁ d₂ : Literal V} {b₁ b₂ : Bool}
    (h1 : JointEntry.decideS d₁ b₁ ∈ T) (h2 : JointEntry.decideS d₂ b₂ ∈ T)
    (hlev : litLevelS T d₁ = litLevelS T d₂) : d₁ = d₂ := by
  induction T with
  | nil => simp at h1
  | cons e rest ih =>
    have hnd_rest : (varsS rest).Nodup := by
      rw [varsS_cons] at hnd
      cases hopt : e.litS with
      | none => rw [hopt] at hnd; exact hnd
      | some u =>
        rw [hopt] at hnd
        exact (List.nodup_cons.1 hnd).2
    simp only [List.mem_cons] at h1 h2
    rcases h1 with rfl | h1' <;> rcases h2 with h2eq | h2'
    · cases h2eq; rfl
    · exfalso
      have hne : d₁ ≠ d₂ := by
        intro hEq; subst hEq
        rw [varsS_cons_decideS, List.nodup_cons] at hnd
        exact hnd.1 (mem_varsS_of_mem_litsS
          (List.mem_filterMap.2 ⟨.decideS d₁ b₂, h2', rfl⟩))
      rw [litLevelS_cons, litLevelS_cons] at hlev
      simp only [JointEntry.litS_decideS, ↓reduceIte, Option.some.injEq, hne] at hlev
      have hle := litLevelS_le_level rest d₂
      have hstep : level (JointEntry.decideS d₁ b₁ :: rest) = level rest + 1 := by
        simp [level_cons]
      omega
    · exfalso
      subst h2eq
      have hne : d₂ ≠ d₁ := by
        intro hEq; subst hEq
        rw [varsS_cons_decideS, List.nodup_cons] at hnd
        exact hnd.1 (mem_varsS_of_mem_litsS
          (List.mem_filterMap.2 ⟨.decideS d₂ b₁, h1', rfl⟩))
      rw [litLevelS_cons, litLevelS_cons] at hlev
      simp only [JointEntry.litS_decideS, ↓reduceIte, Option.some.injEq, hne] at hlev
      have hle := litLevelS_le_level rest d₁
      have hstep : level (JointEntry.decideS d₂ b₂ :: rest) = level rest + 1 := by
        simp [level_cons]
      omega
    · have hne1 : e.litS ≠ some d₁ := by
        intro hEq
        rw [varsS_cons, hEq, List.nodup_cons] at hnd
        exact hnd.1 (mem_varsS_of_mem_litsS
          (List.mem_filterMap.2 ⟨.decideS d₁ b₁, h1', rfl⟩))
      have hne2 : e.litS ≠ some d₂ := by
        intro hEq
        rw [varsS_cons, hEq, List.nodup_cons] at hnd
        exact hnd.1 (mem_varsS_of_mem_litsS
          (List.mem_filterMap.2 ⟨.decideS d₂ b₂, h2', rfl⟩))
      rw [litLevelS_cons, litLevelS_cons] at hlev
      simp only [hne1, hne2, ↓reduceIte] at hlev
      exact ih hnd_rest h1' h2' hlev

private theorem litLevelM_gt_of_mem_aboveLevel {T : JointTrail V} {base : ℕ} {l : Literal V}
    (hl : l ∈ litsM (aboveLevel T base)) : base < litLevelM T l := by
  induction T with
  | nil => simp at hl
  | cons e rest ih =>
    by_cases hle : level (e :: rest) ≤ base
    · rw [aboveLevel_cons_of_le hle] at hl; simp at hl
    · rw [aboveLevel_cons_of_not_le hle, litsM_cons] at hl
      rw [litLevelM_cons]
      cases hopt : e.litM with
      | none =>
        rw [hopt] at hl
        simp only [reduceCtorEq, ↓reduceIte]
        exact ih hl
      | some u =>
        rw [hopt] at hl
        simp only [List.mem_cons] at hl
        by_cases hu : u = l
        · subst hu; simp; omega
        · simp only [Option.some.injEq, hu, ↓reduceIte]
          rcases hl with rfl | htail
          · exact absurd rfl hu
          · exact ih htail

private theorem litLevelS_gt_of_mem_aboveLevel {T : JointTrail V} {base : ℕ} {l : Literal V}
    (hl : l ∈ litsS (aboveLevel T base)) : base < litLevelS T l := by
  induction T with
  | nil => simp at hl
  | cons e rest ih =>
    by_cases hle : level (e :: rest) ≤ base
    · rw [aboveLevel_cons_of_le hle] at hl; simp at hl
    · rw [aboveLevel_cons_of_not_le hle, litsS_cons] at hl
      rw [litLevelS_cons]
      cases hopt : e.litS with
      | none =>
        rw [hopt] at hl
        simp only [reduceCtorEq, ↓reduceIte]
        exact ih hl
      | some u =>
        rw [hopt] at hl
        simp only [List.mem_cons] at hl
        by_cases hu : u = l
        · subst hu; simp; omega
        · simp only [Option.some.injEq, hu, ↓reduceIte]
          rcases hl with rfl | htail
          · exact absurd rfl hu
          · exact ih htail

private theorem notMem_varsM_truncate_of_lt_litLevelM {T : JointTrail V} (hnd : (varsM T).Nodup)
    {l : Literal V} {j : ℕ} (hlt : j < litLevelM T l) :
    l.1 ∉ varsM (truncate T j) := by
  have hsplit := aboveLevel_append_truncate T j
  have hnd' : (varsM (aboveLevel T j ++ truncate T j)).Nodup := by rwa [hsplit]
  rw [varsM_append, List.nodup_append] at hnd'
  intro hmem
  have hnot_pre : l ∉ litsM (aboveLevel T j) := by
    intro hpre
    exact hnd'.2.2 l.1 (mem_varsM_of_mem_litsM hpre) l.1 hmem rfl
  have hlev_eq : litLevelM T l = litLevelM (truncate T j) l := by
    conv_lhs => rw [← hsplit]
    exact litLevelM_eq_of_append hnot_pre
  have hle : litLevelM (truncate T j) l ≤ j :=
    Nat.le_trans (litLevelM_le_level _ _) (by rw [level_truncate]; exact Nat.min_le_right _ _)
  omega

private theorem notMem_varsS_truncate_of_lt_litLevelS {T : JointTrail V} (hnd : (varsS T).Nodup)
    {l : Literal V} {j : ℕ} (hlt : j < litLevelS T l) :
    l.1 ∉ varsS (truncate T j) := by
  have hsplit := aboveLevel_append_truncate T j
  have hnd' : (varsS (aboveLevel T j ++ truncate T j)).Nodup := by rwa [hsplit]
  rw [varsS_append, List.nodup_append] at hnd'
  intro hmem
  have hnot_pre : l ∉ litsS (aboveLevel T j) := by
    intro hpre
    exact hnd'.2.2 l.1 (mem_varsS_of_mem_litsS hpre) l.1 hmem rfl
  have hlev_eq : litLevelS T l = litLevelS (truncate T j) l := by
    conv_lhs => rw [← hsplit]
    exact litLevelS_eq_of_append hnot_pre
  have hle : litLevelS (truncate T j) l ≤ j :=
    Nat.le_trans (litLevelS_le_level _ _) (by rw [level_truncate]; exact Nat.min_le_right _ _)
  omega

/-- Every conflict clause `C` whose literals above `base` are all negated `decideM` entries of
`aboveLevel T base` — and which has at least one such literal above `base` — is asserting at some
target level `base ≤ target < level T`. -/
theorem exists_asserting_of_allDecM {I : V → Bool} {V_all : List V} {dbS dbM : CNF V}
    {T : JointTrail V} {base : ℕ} {C : Clause V}
    (hwf : TrailWF I V_all dbS dbM T)
    (hC : ∀ x ∈ C, x.negate ∈ litsM (truncate T base) ∨
      ∃ b, JointEntry.decideM x.negate b ∈ aboveLevel T base)
    (hgt : base < maxLevelM T C) :
    ∃ (x₀ : Literal V) (target : ℕ),
      x₀ ∈ C ∧ base ≤ target ∧ target < level T ∧
      x₀.1 ∈ V_all ∧ x₀.1 ∉ varsM (truncate T target) ∧
      ∀ l' ∈ C, l' ≠ x₀ → l'.negate ∈ litsM (truncate T target) := by
  have hpos : 0 < maxLevelM T C := by omega
  obtain ⟨x₀, hx₀C, hx₀lev⟩ := exists_mem_litLevelM_eq_maxLevelM hpos
  have hk_le : maxLevelM T C ≤ level T := by
    rw [← hx₀lev]; exact litLevelM_le_level T x₀.negate
  have hx₀_memT : x₀.negate ∈ litsM T := by
    rcases hC x₀ hx₀C with htr | ⟨b, hb⟩
    · rw [← aboveLevel_append_truncate T base]
      rw [litsM_append, List.mem_append]; exact Or.inr htr
    · rw [← aboveLevel_append_truncate T base]
      rw [litsM_append, List.mem_append]
      exact Or.inl (List.mem_filterMap.2 ⟨.decideM x₀.negate b, hb, rfl⟩)
  have hx₀_dec : ∃ b, JointEntry.decideM x₀.negate b ∈ T := by
    rcases hC x₀ hx₀C with htr | ⟨b, hb⟩
    · exfalso
      have hnot := notMem_varsM_truncate_of_lt_litLevelM hwf.nodupM
        (l := x₀.negate) (j := base) (by omega)
      exact hnot (mem_varsM_of_mem_litsM htr)
    · rw [← aboveLevel_append_truncate T base]
      exact ⟨b, List.mem_append_left _ hb⟩
  obtain ⟨b₀, hb₀⟩ := hx₀_dec
  let target := max base (maxLevelM T (C.filter (· != x₀)))
  have htarget_lt : target < maxLevelM T C := by
    simp only [target, Nat.max_lt]
    refine ⟨hgt, ?_⟩
    have hlt_all : ∀ l' ∈ C.filter (· != x₀), litLevelM T l'.negate < maxLevelM T C := by
      intro l' hl'
      simp only [List.mem_filter, bne_iff_ne] at hl'
      rcases hl' with ⟨hl'C, hne⟩
      have hle := litLevelM_le_maxLevelM (T := T) hl'C
      by_contra hge
      have hEq : litLevelM T l'.negate = maxLevelM T C := by omega
      rcases hC l' hl'C with htr | ⟨b', hb'⟩
      · have hnot := notMem_varsM_truncate_of_lt_litLevelM hwf.nodupM
          (l := l'.negate) (j := base) (by omega)
        exact hnot (mem_varsM_of_mem_litsM htr)
      · have hb'T : JointEntry.decideM l'.negate b' ∈ T := by
          rw [← aboveLevel_append_truncate T base]; exact List.mem_append_left _ hb'
        have hnegEq := decideM_unique_at_level hwf.nodupM hb'T hb₀ (by omega)
        have hEqL : l' = x₀ := by rw [← negate_negate l', hnegEq, negate_negate]
        exact hne hEqL
    have hle_pred : maxLevelM T (C.filter (· != x₀)) ≤ maxLevelM T C - 1 := by
      rw [maxLevelM_le_iff]
      intro l' hl'
      have := hlt_all l' hl'
      omega
    omega
  refine ⟨x₀, target, hx₀C, Nat.le_max_left _ _, by omega, ?_, ?_, ?_⟩
  · have := hwf.varsM_sub x₀.negate.1 (mem_varsM_of_mem_litsM hx₀_memT)
    simpa [Std.Sat.Literal.negate] using this
  · have hlt_target : target < litLevelM T x₀.negate := by omega
    have := notMem_varsM_truncate_of_lt_litLevelM hwf.nodupM hlt_target
    simpa [Std.Sat.Literal.negate] using this
  · intro l' hl'C hne
    have hl'mem : l'.negate ∈ litsM T := by
      rcases hC l' hl'C with htr | ⟨b', hb'⟩
      · rw [← aboveLevel_append_truncate T base]
        rw [litsM_append, List.mem_append]; exact Or.inr htr
      · rw [← aboveLevel_append_truncate T base]
        rw [litsM_append, List.mem_append]
        exact Or.inl (List.mem_filterMap.2 ⟨.decideM l'.negate b', hb', rfl⟩)
    have hmem_filt : l' ∈ C.filter (· != x₀) := List.mem_filter.2 ⟨hl'C, bne_iff_ne.2 hne⟩
    have hlev : litLevelM T l'.negate ≤ target :=
      Nat.le_trans (litLevelM_le_maxLevelM (T := T) hmem_filt) (Nat.le_max_right _ _)
    exact mem_litsM_truncate_of_litLevelM_le hl'mem hlev

/-- Symmetric asserting-clause extraction for `S_s` above `base` (used in `⟨D^i, P⟩` and
`⟨D^N, F⟩`). -/
theorem exists_asserting_of_allDecS {I : V → Bool} {V_all : List V} {dbS dbM : CNF V}
    {T : JointTrail V} {base : ℕ} {C : Clause V}
    (hwf : TrailWF I V_all dbS dbM T)
    (hC : ∀ x ∈ C, x.negate ∈ litsS (truncate T base) ∨
      ∃ b, JointEntry.decideS x.negate b ∈ aboveLevel T base)
    (hgt : base < maxLevelS T C) :
    ∃ (x₀ : Literal V) (target : ℕ),
      x₀ ∈ C ∧ base ≤ target ∧ target < level T ∧
      x₀.1 ∈ V_all ∧ x₀.1 ∉ varsS (truncate T target) ∧
      ∀ l' ∈ C, l' ≠ x₀ → l'.negate ∈ litsS (truncate T target) := by
  have hpos : 0 < maxLevelS T C := by omega
  obtain ⟨x₀, hx₀C, hx₀lev⟩ := exists_mem_litLevelS_eq_maxLevelS hpos
  have hk_le : maxLevelS T C ≤ level T := by
    rw [← hx₀lev]; exact litLevelS_le_level T x₀.negate
  have hx₀_memT : x₀.negate ∈ litsS T := by
    rcases hC x₀ hx₀C with htr | ⟨b, hb⟩
    · rw [← aboveLevel_append_truncate T base]
      rw [litsS_append, List.mem_append]; exact Or.inr htr
    · rw [← aboveLevel_append_truncate T base]
      rw [litsS_append, List.mem_append]
      exact Or.inl (List.mem_filterMap.2 ⟨.decideS x₀.negate b, hb, rfl⟩)
  have hx₀_dec : ∃ b, JointEntry.decideS x₀.negate b ∈ T := by
    rcases hC x₀ hx₀C with htr | ⟨b, hb⟩
    · exfalso
      have hnot := notMem_varsS_truncate_of_lt_litLevelS hwf.nodupS
        (l := x₀.negate) (j := base) (by omega)
      exact hnot (mem_varsS_of_mem_litsS htr)
    · rw [← aboveLevel_append_truncate T base]
      exact ⟨b, List.mem_append_left _ hb⟩
  obtain ⟨b₀, hb₀⟩ := hx₀_dec
  let target := max base (maxLevelS T (C.filter (· != x₀)))
  have htarget_lt : target < maxLevelS T C := by
    simp only [target, Nat.max_lt]
    refine ⟨hgt, ?_⟩
    have hlt_all : ∀ l' ∈ C.filter (· != x₀), litLevelS T l'.negate < maxLevelS T C := by
      intro l' hl'
      simp only [List.mem_filter, bne_iff_ne] at hl'
      rcases hl' with ⟨hl'C, hne⟩
      have hle := litLevelS_le_maxLevelS (T := T) hl'C
      by_contra hge
      have hEq : litLevelS T l'.negate = maxLevelS T C := by omega
      rcases hC l' hl'C with htr | ⟨b', hb'⟩
      · have hnot := notMem_varsS_truncate_of_lt_litLevelS hwf.nodupS
          (l := l'.negate) (j := base) (by omega)
        exact hnot (mem_varsS_of_mem_litsS htr)
      · have hb'T : JointEntry.decideS l'.negate b' ∈ T := by
          rw [← aboveLevel_append_truncate T base]; exact List.mem_append_left _ hb'
        have hnegEq := decideS_unique_at_level hwf.nodupS hb'T hb₀ (by omega)
        have hEqL : l' = x₀ := by rw [← negate_negate l', hnegEq, negate_negate]
        exact hne hEqL
    have hle_pred : maxLevelS T (C.filter (· != x₀)) ≤ maxLevelS T C - 1 := by
      rw [maxLevelS_le_iff]
      intro l' hl'
      have := hlt_all l' hl'
      omega
    omega
  refine ⟨x₀, target, hx₀C, Nat.le_max_left _ _, by omega, ?_, ?_, ?_⟩
  · have := hwf.varsS_sub x₀.negate.1 (mem_varsS_of_mem_litsS hx₀_memT)
    simpa [Std.Sat.Literal.negate] using this
  · have hlt_target : target < litLevelS T x₀.negate := by omega
    have := notMem_varsS_truncate_of_lt_litLevelS hwf.nodupS hlt_target
    simpa [Std.Sat.Literal.negate] using this
  · intro l' hl'C hne
    have hl'mem : l'.negate ∈ litsS T := by
      rcases hC l' hl'C with htr | ⟨b', hb'⟩
      · rw [← aboveLevel_append_truncate T base]
        rw [litsS_append, List.mem_append]; exact Or.inr htr
      · rw [← aboveLevel_append_truncate T base]
        rw [litsS_append, List.mem_append]
        exact Or.inl (List.mem_filterMap.2 ⟨.decideS l'.negate b', hb', rfl⟩)
    have hmem_filt : l' ∈ C.filter (· != x₀) := List.mem_filter.2 ⟨hl'C, bne_iff_ne.2 hne⟩
    have hlev : litLevelS T l'.negate ≤ target :=
      Nat.le_trans (litLevelS_le_maxLevelS (T := T) hmem_filt) (Nat.le_max_right _ _)
    exact mem_litsS_truncate_of_litLevelS_le hl'mem hlev

/-- If `C` contains a `decideM` literal from `aboveLevel T base`, then `base < maxLevelM T C`. -/
theorem lt_maxLevelM_of_mem_decideM_above {T : JointTrail V} {base : ℕ} {C : Clause V}
    {x : Literal V} {b : Bool} (hx : x ∈ C)
    (hdec : JointEntry.decideM x.negate b ∈ aboveLevel T base) :
    base < maxLevelM T C :=
  Nat.lt_of_lt_of_le
    (litLevelM_gt_of_mem_aboveLevel (List.mem_filterMap.2 ⟨.decideM x.negate b, hdec, rfl⟩))
    (litLevelM_le_maxLevelM (T := T) hx)

/-- If `C` contains a `decideS` literal from `aboveLevel T base`, then `base < maxLevelS T C`. -/
theorem lt_maxLevelS_of_mem_decideS_above {T : JointTrail V} {base : ℕ} {C : Clause V}
    {x : Literal V} {b : Bool} (hx : x ∈ C)
    (hdec : JointEntry.decideS x.negate b ∈ aboveLevel T base) :
    base < maxLevelS T C :=
  Nat.lt_of_lt_of_le
    (litLevelS_gt_of_mem_aboveLevel (List.mem_filterMap.2 ⟨.decideS x.negate b, hdec, rfl⟩))
    (litLevelS_le_maxLevelS (T := T) hx)

end AssertingExtraction

section SemanticAPI

variable {V : Type*} [DecidableEq V]

@[simp] theorem resolveInterModM_nil (C : Clause V) (dbS dbM : CNF V)
    (π : List (ModDRUPStep V)) :
    resolveInterModM [] C dbS dbM π = (C, dbS, dbM, π) := rfl

@[simp] theorem resolveInterModM_cons_decideM (l : Literal V) (b : Bool) (rest : JointTrail V)
    (C : Clause V) (dbS dbM : CNF V) (π : List (ModDRUPStep V)) :
    resolveInterModM (.decideM l b :: rest) C dbS dbM π =
      resolveInterModM rest C dbS dbM π := rfl

@[simp] theorem resolveInterModM_cons_decideS (l : Literal V) (b : Bool) (rest : JointTrail V)
    (C : Clause V) (dbS dbM : CNF V) (π : List (ModDRUPStep V)) :
    resolveInterModM (.decideS l b :: rest) C dbS dbM π =
      resolveInterModM rest C dbS dbM π := rfl

@[simp] theorem resolveInterModM_cons_propS_false (l : Literal V) (r : Clause V)
    (rest : JointTrail V) (C : Clause V) (dbS dbM : CNF V) (π : List (ModDRUPStep V)) :
    resolveInterModM (.propS l r false :: rest) C dbS dbM π =
      resolveInterModM rest C dbS dbM π := rfl

theorem resolveInterModM_cons_propM (l : Literal V) (r : Clause V) (b : Bool)
    (rest : JointTrail V) (C : Clause V) (dbS dbM : CNF V) (π : List (ModDRUPStep V)) :
    resolveInterModM (.propM l r b :: rest) C dbS dbM π =
      if l.negate ∈ C then resolveInterModM rest (resolveClause C r l) dbS dbM π
      else resolveInterModM rest C dbS dbM π := rfl

theorem resolveInterModM_cons_propS_true (l : Literal V) (r : Clause V) (rest : JointTrail V)
    (C : Clause V) (dbS dbM : CNF V) (π : List (ModDRUPStep V)) :
    resolveInterModM (.propS l r true :: rest) C dbS dbM π =
      if l.negate ∈ C then
        let R := analyzeFinalS rest r
        let π' := π ++ [.rup .s R, .cp .s .m R]
        resolveInterModM rest (resolveClause C R l) (R :: dbS) (R :: dbM) π'
      else resolveInterModM rest C dbS dbM π := rfl

@[simp] theorem resolveSpecS_nil (I : V → Bool) (T_i : JointTrail V) (C : Clause V)
    (dbS : CNF V) (π : List (ModDRUPStep V)) :
    resolveSpecS I [] T_i C dbS π = .resolved C dbS π := rfl

@[simp] theorem resolveSpecS_cons_decideM (I : V → Bool) (l : Literal V) (b : Bool)
    (rest T_i : JointTrail V) (C : Clause V) (dbS : CNF V) (π : List (ModDRUPStep V)) :
    resolveSpecS I (.decideM l b :: rest) T_i C dbS π =
      resolveSpecS I rest T_i C dbS π := rfl

@[simp] theorem resolveSpecS_cons_decideS (I : V → Bool) (l : Literal V) (b : Bool)
    (rest T_i : JointTrail V) (C : Clause V) (dbS : CNF V) (π : List (ModDRUPStep V)) :
    resolveSpecS I (.decideS l b :: rest) T_i C dbS π =
      resolveSpecS I rest T_i C dbS π := rfl

@[simp] theorem resolveSpecS_cons_propM_false (I : V → Bool) (l : Literal V) (r : Clause V)
    (rest T_i : JointTrail V) (C : Clause V) (dbS : CNF V) (π : List (ModDRUPStep V)) :
    resolveSpecS I (.propM l r false :: rest) T_i C dbS π =
      resolveSpecS I rest T_i C dbS π := rfl

theorem resolveSpecS_cons_propS (I : V → Bool) (l : Literal V) (r : Clause V) (b : Bool)
    (rest T_i : JointTrail V) (C : Clause V) (dbS : CNF V) (π : List (ModDRUPStep V)) :
    resolveSpecS I (.propS l r b :: rest) T_i C dbS π =
      if l.negate ∈ C then resolveSpecS I rest T_i (resolveClause C r l) dbS π
      else resolveSpecS I rest T_i C dbS π := rfl

theorem resolveSpecS_cons_propM_true (I : V → Bool) (l : Literal V) (r : Clause V)
    (rest T_i : JointTrail V) (C : Clause V) (dbS : CNF V) (π : List (ModDRUPStep V)) :
    resolveSpecS I (.propM l r true :: rest) T_i C dbS π =
      if l.negate ∈ C then
        match reasonFromM I (rest ++ T_i) r with
        | none => .refine l dbS π
        | some R =>
          let π' := π ++ [.rup .m R, .cp .m .s R]
          resolveSpecS I rest T_i (resolveClause C R l) (R :: dbS) π'
      else resolveSpecS I rest T_i C dbS π := rfl

end SemanticAPI

end Papers.arxiv_2306_17765
