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

public import Papers.arxiv_2309_02749.CFGUndecidableDeriv

/-!
# Section 3 (Part 6c): Branch Soundness of `tm0SemCFG`

Complete soundness and branch-inversion analysis for the semantic linear context-free grammar
`tm0SemCFG` (`arXiv:2309.02749`, `main.tex:235-238`).

## Main results

* `tm0SemCFG_deriv_sound`: every derivation in `tm0SemCFG M l` of a well-formatted word starting
  with `# C₀ #` witnesses a transition mismatch (with non-regular cost at least the skipped prefix),
  a copy mismatch, or a block-count mismatch.
-/

public section

namespace Papers.arxiv_2309_02749

open Turing

section TM0Sound

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
variable [Fintype Γ] [DecidableEq Γ] [Fintype Λ] [DecidableEq Λ]

/-! ### Fast rule-inversion helpers for `tm0SemCFG` -/

omit [Inhabited Γ] [DecidableEq Γ] [DecidableEq Λ] in
private lemma tmNotMem_base_of {M : TM0.Machine Γ Λ} {m : ℕ} {A : TMConstNT Γ Λ} {rhs}
    (h1 : A ≠ .start) (h2 : A ≠ .univ) (h3 : ∀ s, A ≠ .fmt s) :
    ⟨.inl A, rhs⟩ ∉ tmConstRulesBase M m := fun hr ↦ by
  simp only [tmConstRulesBase_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_flatMap, ContextFreeRule.mk.injEq, Sum.inl.injEq] at hr
  rcases hr with ((h0 | ⟨_, _, h, _⟩) | ⟨s, _, ⟨_, _, h, _⟩ | hs⟩)
  · rcases h0 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact h1 h | exact h2 h
  · exact h2 h.symm
  · exact h3 s h.symm
  · split_ifs at hs
    · exact h3 s (Sum.inl.inj (congrArg ContextFreeRule.input (List.mem_singleton.mp hs)))
    · cases hs

private lemma tmNotMem_step_of {M : TM0.Machine Γ Λ} {m : ℕ} {A : TMConstNT Γ Λ} {rhs}
    (h1 : A ≠ .skipStep) (h2 : A ≠ .skipStepL) (h3 : A ≠ .skipStepR)
    (h4 : A ≠ .cmpStart) (h5 : ∀ p q, A ≠ .cmpScan p q) (h6 : ∀ q, A ≠ .cmpEnd q)
    (h7 : A ≠ .cmpFinal) :
    ⟨.inl A, rhs⟩ ∉ tmConstRulesStep M m := fun hr ↦ by
  simp only [tmConstRulesStep_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_flatMap, ContextFreeRule.mk.injEq, Sum.inl.injEq] at hr
  rcases hr with (((((h0 | ⟨_, _, h, _⟩) | ⟨_, _, h, _⟩) | ⟨_, _, _, _, h⟩) |
    ⟨p, _, q, _, ((⟨_, _, _, _, h⟩ | ⟨_, _, h, _⟩) | ⟨h, _⟩) | ⟨_, _, h⟩⟩) |
    ⟨q, _, ⟨h, _⟩ | ⟨_, _, h⟩⟩) | ⟨_, _, h, _⟩
  · rcases h0 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      first | exact h1 h | exact h2 h | exact h3 h
  · exact h2 h.symm
  · exact h3 h.symm
  · split_ifs at h <;> exact h4 (congrArg ContextFreeRule.input h |> Sum.inl.inj).symm
  · split_ifs at h <;> exact h5 p q (congrArg ContextFreeRule.input h |> Sum.inl.inj).symm
  · exact h5 p q h.symm
  · exact h5 p q h
  · split_ifs at h <;> exact h5 p q (congrArg ContextFreeRule.input h |> Sum.inl.inj).symm
  · exact h6 q h
  · split_ifs at h <;> exact h6 q (congrArg ContextFreeRule.input h |> Sum.inl.inj).symm
  · exact h7 h.symm

omit [Inhabited Γ] [Inhabited Λ] in
private lemma tmNotMem_copy_of {m : ℕ} {A : TMConstNT Γ Λ} {rhs}
    (h1 : A ≠ .skipCopy0) (h2 : A ≠ .skipCopy0L) (h3 : A ≠ .skipCopy)
    (h4 : A ≠ .skipCopyL) (h5 : A ≠ .skipCopyR) (h6 : A ≠ .eqCmp) :
    ⟨.inl A, rhs⟩ ∉ tmConstRulesCopy m := by
  intro hr
  simp only [tmConstRulesCopy_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_flatMap, ContextFreeRule.mk.injEq, Sum.inl.injEq] at hr
  rcases hr with (((((h0 | ⟨_, _, h, _⟩) | ⟨_, _, h, _⟩) | ⟨_, _, h, _⟩) |
    ⟨_, _, _, _, h⟩) | ⟨_, _, h, _⟩) | ⟨_, _, h, _⟩
  · rcases h0 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      first | exact h1 h | exact h2 h | exact h3 h | exact h4 h | exact h5 h
  · exact h2 h.symm
  · exact h4 h.symm
  · exact h5 h.symm
  · split_ifs at h <;> exact h6 (congrArg ContextFreeRule.input h |> Sum.inl.inj).symm
  · exact h6 h.symm
  · exact h6 h.symm

omit [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ] in
private lemma tmNotMem_count_of {m : ℕ} {A : TMConstNT Γ Λ} {rhs}
    (h1 : A ≠ .skipCount) (h2 : A ≠ .skipCountL) (h3 : A ≠ .skipCountR)
    (h4 : A ≠ .countCheck) :
    ⟨.inl A, rhs⟩ ∉ tmConstRulesCount m := by
  intro hr
  simp only [tmConstRulesCount_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, ContextFreeRule.mk.injEq, Sum.inl.injEq] at hr
  rcases hr with (((h0 | ⟨_, _, h, _⟩) | ⟨_, _, h, _⟩) | ⟨_, _, h, _⟩) | ⟨_, _, h, _⟩
  · rcases h0 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      first | exact h1 h | exact h2 h | exact h3 h
  · exact h2 h.symm
  · exact h3 h.symm
  · exact h4 h.symm
  · exact h4 h.symm

omit [Inhabited Γ] [Inhabited Λ] in
private lemma tmNotMem_initPref_of {pref : List (TMSym Γ Λ)} {hpos : 0 < pref.length}
    {A : TMConstNT Γ Λ} {rhs} (h1 : A ≠ .start) :
    ⟨.inl A, rhs⟩ ∉ tmInitPrefSemRules pref hpos := by
  intro hr
  simp only [tmInitPrefSemRules_eq, List.mem_cons, List.mem_flatMap, ContextFreeRule.mk.injEq,
    Sum.inl.injEq, reduceCtorEq, false_and, false_or] at hr
  rcases hr with ⟨h, _⟩ | ⟨_, _, _, _, hb⟩
  · exact h1 h
  · split_ifs at hb <;>
      first | cases congrArg ContextFreeRule.input (List.mem_singleton.mp hb) | cases hb

private lemma getLast_append_singleton_eq {α : Type*} {l₁ l₂ : List α} {a b : α}
    (h : l₁ ++ [a] = l₂ ++ [b]) : a = b := by
  have := congrArg List.getLast? h; simpa using this

private lemma tmNotMem_const_inr {M : TM0.Machine Γ Λ} {m : ℕ} {i : Fin m} {rhs} :
    ⟨.inr i, rhs⟩ ∉ tmConstSemRules M m := by
  intro hr
  simp only [tmConstSemRules_eq, List.mem_append] at hr
  rcases hr with ((h0 | h1) | h2) | h3
  · simp only [tmConstRulesBase_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_flatMap, ContextFreeRule.mk.injEq, reduceCtorEq, false_and,
      and_false, exists_false, false_or] at h0
    rcases h0 with ⟨_, _, h⟩
    split_ifs at h <;>
      first | cases congrArg ContextFreeRule.input (List.mem_singleton.mp h) | cases h
  · simp only [tmConstRulesStep_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_flatMap, ContextFreeRule.mk.injEq, reduceCtorEq, false_and,
      and_false, exists_false, false_or] at h1
    rcases h1 with ((⟨_, _, _, _, h⟩ | ⟨_, _, _, _, (⟨_, _, _, _, h⟩ | ⟨_, _, h⟩)⟩) |
      ⟨_, _, _, _, h⟩) <;> (split_ifs at h <;> cases congrArg ContextFreeRule.input h)
  · simp only [tmConstRulesCopy_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_flatMap, ContextFreeRule.mk.injEq, reduceCtorEq, false_and,
      and_false, exists_false, false_or] at h2
    rcases h2 with ⟨_, _, _, _, h⟩; split_ifs at h <;> cases congrArg ContextFreeRule.input h
  · simp only [tmConstRulesCount_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, ContextFreeRule.mk.injEq, reduceCtorEq, false_and, and_false,
      exists_false] at h3

private lemma mem_tm0SemCFG_split (M : TM0.Machine Γ Λ) (l : List Γ)
    {A : (tm0SemCFG M l).NT} {rhs : List (Symbol (TMSym Γ Λ) (tm0SemCFG M l).NT)}
    (hr : (⟨A, rhs⟩ : ContextFreeRule (TMSym Γ Λ) (tm0SemCFG M l).NT) ∈ (tm0SemCFG M l).rules) :
    ∃ (A' : TMSemNT Γ Λ (TMSym.sep :: tmInitCfgWord (Λ := Λ) l ++ [TMSym.sep]).length)
      (rhs' : List (Symbol (TMSym Γ Λ)
        (TMSemNT Γ Λ (TMSym.sep :: tmInitCfgWord (Λ := Λ) l ++ [TMSym.sep]).length))),
      tmSemRuleView M l ⟨A, rhs⟩ = ⟨A', rhs'⟩ ∧
      ((⟨A', rhs'⟩ : ContextFreeRule (TMSym Γ Λ) _) ∈
          tmConstRulesBase M (TMSym.sep :: tmInitCfgWord (Λ := Λ) l ++ [TMSym.sep]).length ∨
       (⟨A', rhs'⟩ : ContextFreeRule (TMSym Γ Λ) _) ∈
          tmConstRulesStep M (TMSym.sep :: tmInitCfgWord (Λ := Λ) l ++ [TMSym.sep]).length ∨
       (⟨A', rhs'⟩ : ContextFreeRule (TMSym Γ Λ) _) ∈
          tmConstRulesCopy (TMSym.sep :: tmInitCfgWord (Λ := Λ) l ++ [TMSym.sep]).length ∨
       (⟨A', rhs'⟩ : ContextFreeRule (TMSym Γ Λ) _) ∈
          tmConstRulesCount (TMSym.sep :: tmInitCfgWord (Λ := Λ) l ++ [TMSym.sep]).length ∨
       (⟨A', rhs'⟩ : ContextFreeRule (TMSym Γ Λ) _) ∈
          tmInitPrefSemRules (TMSym.sep :: tmInitCfgWord (Λ := Λ) l ++ [TMSym.sep])
            (by simp)) := by
  let A' : TMSemNT Γ Λ (TMSym.sep :: tmInitCfgWord (Λ := Λ) l ++ [TMSym.sep]).length := A
  let rhs' : List (Symbol (TMSym Γ Λ)
      (TMSemNT Γ Λ (TMSym.sep :: tmInitCfgWord (Λ := Λ) l ++ [TMSym.sep]).length)) := rhs
  refine ⟨A', rhs', rfl, ?_⟩
  rcases (mem_tm0SemCFG_rules M l ⟨A', rhs'⟩).mp hr with hc | hp
  · simp only [tmConstSemRules_eq, List.mem_append] at hc
    rcases hc with ((h0 | h1) | h2) | h3
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hp)))

private lemma mem_tm0SemCFG_onlyStep (M : TM0.Machine Γ Λ) (l : List Γ)
    {A : TMConstNT Γ Λ} {rhs : List (Symbol (TMSym Γ Λ) (tm0SemCFG M l).NT)}
    (hA : A = .skipStep ∨ A = .skipStepL ∨ A = .skipStepR ∨ A = .cmpStart ∨
      (∃ p q, A = .cmpScan p q) ∨ (∃ q, A = .cmpEnd q) ∨ A = .cmpFinal)
    (hr : (⟨.inl A, rhs⟩ : ContextFreeRule (TMSym Γ Λ) (tm0SemCFG M l).NT) ∈
      (tm0SemCFG M l).rules) :
    ∃ rhs' : List (Symbol (TMSym Γ Λ)
      (TMSemNT Γ Λ (TMSym.sep :: tmInitCfgWord (Λ := Λ) l ++ [TMSym.sep]).length)),
      tmSemRuleView M l ⟨.inl A, rhs⟩ = ⟨.inl A, rhs'⟩ ∧
      (⟨.inl A, rhs'⟩ : ContextFreeRule (TMSym Γ Λ) _) ∈
        tmConstRulesStep M (TMSym.sep :: tmInitCfgWord (Λ := Λ) l ++ [TMSym.sep]).length := by
  rcases mem_tm0SemCFG_split M l hr with ⟨A', rhs', hEq, hcases⟩
  have hAe : A' = .inl A := (ContextFreeRule.mk.inj hEq).1.symm; subst hAe
  rcases hcases with h0 | hs | hc | hct | hp
  · exfalso; refine tmNotMem_base_of ?_ ?_ (fun _ ↦ ?_) h0 <;>
    · rcases hA with rfl | rfl | rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | rfl <;> simp
  · exact ⟨rhs', hEq, hs⟩
  · exfalso; refine tmNotMem_copy_of ?_ ?_ ?_ ?_ ?_ ?_ hc <;>
    · rcases hA with rfl | rfl | rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | rfl <;> simp
  · exfalso; refine tmNotMem_count_of ?_ ?_ ?_ ?_ hct <;>
    · rcases hA with rfl | rfl | rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | rfl <;> simp
  · exfalso; refine tmNotMem_initPref_of ?_ hp
    rcases hA with rfl | rfl | rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | rfl <;> simp

private lemma mem_tm0SemCFG_onlyCopy (M : TM0.Machine Γ Λ) (l : List Γ)
    {A : TMConstNT Γ Λ} {rhs : List (Symbol (TMSym Γ Λ) (tm0SemCFG M l).NT)}
    (hA : A = .skipCopy0 ∨ A = .skipCopy0L ∨ A = .skipCopy ∨ A = .skipCopyL ∨
      A = .skipCopyR ∨ A = .eqCmp)
    (hr : (⟨.inl A, rhs⟩ : ContextFreeRule (TMSym Γ Λ) (tm0SemCFG M l).NT) ∈
      (tm0SemCFG M l).rules) :
    ∃ rhs' : List (Symbol (TMSym Γ Λ)
      (TMSemNT Γ Λ (TMSym.sep :: tmInitCfgWord (Λ := Λ) l ++ [TMSym.sep]).length)),
      tmSemRuleView M l ⟨.inl A, rhs⟩ = ⟨.inl A, rhs'⟩ ∧
      (⟨.inl A, rhs'⟩ : ContextFreeRule (TMSym Γ Λ) _) ∈
        tmConstRulesCopy (TMSym.sep :: tmInitCfgWord (Λ := Λ) l ++ [TMSym.sep]).length := by
  rcases mem_tm0SemCFG_split M l hr with ⟨A', rhs', hEq, hcases⟩
  have hAe : A' = .inl A := (ContextFreeRule.mk.inj hEq).1.symm; subst hAe
  rcases hcases with h0 | hs | hc | hct | hp
  · exfalso; refine tmNotMem_base_of ?_ ?_ (fun _ ↦ ?_) h0 <;>
    · rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exfalso; refine tmNotMem_step_of ?_ ?_ ?_ ?_ (fun _ _ ↦ ?_) (fun _ ↦ ?_) ?_ hs <;>
    · rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact ⟨rhs', hEq, hc⟩
  · exfalso; refine tmNotMem_count_of ?_ ?_ ?_ ?_ hct <;>
    · rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exfalso; refine tmNotMem_initPref_of ?_ hp
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma mem_tm0SemCFG_onlyCount (M : TM0.Machine Γ Λ) (l : List Γ)
    {A : TMConstNT Γ Λ} {rhs : List (Symbol (TMSym Γ Λ) (tm0SemCFG M l).NT)}
    (hA : A = .skipCount ∨ A = .skipCountL ∨ A = .skipCountR ∨ A = .countCheck)
    (hr : (⟨.inl A, rhs⟩ : ContextFreeRule (TMSym Γ Λ) (tm0SemCFG M l).NT) ∈
      (tm0SemCFG M l).rules) :
    ∃ rhs' : List (Symbol (TMSym Γ Λ)
      (TMSemNT Γ Λ (TMSym.sep :: tmInitCfgWord (Λ := Λ) l ++ [TMSym.sep]).length)),
      tmSemRuleView M l ⟨.inl A, rhs⟩ = ⟨.inl A, rhs'⟩ ∧
      (⟨.inl A, rhs'⟩ : ContextFreeRule (TMSym Γ Λ) _) ∈
        tmConstRulesCount (TMSym.sep :: tmInitCfgWord (Λ := Λ) l ++ [TMSym.sep]).length := by
  rcases mem_tm0SemCFG_split M l hr with ⟨A', rhs', hEq, hcases⟩
  have hAe : A' = .inl A := (ContextFreeRule.mk.inj hEq).1.symm; subst hAe
  rcases hcases with h0 | hs | hc | hct | hp
  · exfalso; refine tmNotMem_base_of ?_ ?_ (fun _ ↦ ?_) h0 <;>
    · rcases hA with rfl | rfl | rfl | rfl <;> simp
  · exfalso; refine tmNotMem_step_of ?_ ?_ ?_ ?_ (fun _ _ ↦ ?_) (fun _ ↦ ?_) ?_ hs <;>
    · rcases hA with rfl | rfl | rfl | rfl <;> simp
  · exfalso; refine tmNotMem_copy_of ?_ ?_ ?_ ?_ ?_ ?_ hc <;>
    · rcases hA with rfl | rfl | rfl | rfl <;> simp
  · exact ⟨rhs', hEq, hct⟩
  · exfalso; refine tmNotMem_initPref_of ?_ hp
    rcases hA with rfl | rfl | rfl | rfl <;> simp

/-! ### Branch soundness lemmas -/

private lemma tmFmt_deriv_sound (M : TM0.Machine Γ Λ) (l : List Γ) :
    ∀ (w : List (TMSym Γ Λ)) (s : TMFmtState) (k : ℕ),
      CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl (.fmt s))] (w.map .terminal) k →
      tmFmtEval M s w ≠ .afterBlockV := by
  have hrules : ∀ (s : TMFmtState) rhs, ⟨.inl (.fmt s), rhs⟩ ∈ (tm0SemCFG M l).rules →
      (∃ x, rhs = [.terminal x, .nonterminal (.inl (.fmt (tmFmtStep M s x)))]) ∨
      (s ≠ .afterBlockV ∧ rhs = []) := by
    intro s rhs hr
    rcases mem_tm0SemCFG_split M l hr with ⟨A', rhs', hEq, hcases⟩
    rcases ContextFreeRule.mk.inj hEq with ⟨hA, hrhs_eq⟩
    have hA' : A' = .inl (.fmt s) := hA.symm
    subst hA'
    rcases hcases with h0 | h1 | h2 | h3 | hp
    · simp only [tmConstRulesBase_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_flatMap, ContextFreeRule.mk.injEq, Sum.inl.injEq,
        reduceCtorEq, false_and, and_false, exists_false, false_or] at h0
      rcases h0 with ⟨s', _, ⟨x, _, h1, h2⟩ | h2⟩
      · cases TMConstNT.fmt.inj h1; exact Or.inl ⟨x, hrhs_eq.trans h2.symm⟩
      · split_ifs at h2 with hne
        · rcases ContextFreeRule.mk.inj (List.mem_singleton.mp h2) with ⟨h1, h3⟩
          cases TMConstNT.fmt.inj (Sum.inl.inj h1); exact Or.inr ⟨hne, hrhs_eq.trans h3⟩
        · cases h2
    · exact absurd h1 (tmNotMem_step_of (by simp) (by simp) (by simp) (by simp)
        (fun _ _ ↦ by simp) (fun _ ↦ by simp) (by simp))
    · exact absurd h2 (tmNotMem_copy_of (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp))
    · exact absurd h3 (tmNotMem_count_of (by simp) (by simp) (by simp) (by simp))
    · exact absurd hp (tmNotMem_initPref_of (by simp))
  intro w
  induction w with
  | nil =>
    intro s k hd
    rcases cfgDeriv_nonterminal_inv hd with ⟨⟨lhs, rhs⟩, hr, hlin, hcase⟩
    dsimp only at hlin; subst hlin
    rcases hrules s rhs hr with ⟨x, rfl⟩ | ⟨hne, _⟩
    · rcases hcase with ⟨_, h0⟩ | ⟨_, _, _, h0⟩ <;>
      · rcases cfgDeriv_linear_out_inv (u := [x]) (v := []) h0 with ⟨_, hw, _⟩; cases hw
    · exact hne
  | cons x xs ih =>
    intro s k hd
    rcases cfgDeriv_nonterminal_inv hd with ⟨⟨lhs, rhs⟩, hr, hlin, hcase⟩
    dsimp only at hlin; subst hlin
    rcases hrules s rhs hr with ⟨a, rfl⟩ | ⟨_, rfl⟩
    · have h0 : ∃ k', CFGDeriv (tm0SemCFG M l)
          [.terminal a, .nonterminal (.inl (.fmt (tmFmtStep M s a)))]
          ((x :: xs).map .terminal) k' := by
        rcases hcase with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> exact ⟨_, h⟩
      rcases h0 with ⟨k', h0⟩
      rcases cfgDeriv_linear_out_inv (u := [a]) (v := []) h0 with ⟨mid, hw, hmid⟩
      simp only [List.singleton_append, List.append_nil, List.cons.injEq] at hw
      rcases hw with ⟨rfl, rfl⟩
      exact ih (tmFmtStep M s x) k' hmid
    · rcases hcase with ⟨_, h0⟩ | ⟨_, _, _, h0⟩ <;>
      · rcases cfgDeriv_terminals_inv (u := []) h0 with ⟨hw, _⟩; cases hw

private lemma tmInitPref_deriv_sound (M : TM0.Machine Γ Λ) (l : List Γ) :
    ∀ (u : List (TMSym Γ Λ))
      (i : Fin (TMSym.sep :: tmInitCfgWord (Λ := Λ) l ++ [TMSym.sep]).length) (k : ℕ),
      CFGDeriv (tm0SemCFG M l) [.nonterminal (.inr i)] (u.map .terminal) k →
      ¬ ((TMSym.sep :: tmInitCfgWord (Λ := Λ) l ++ [TMSym.sep]).drop i.val <+: u) := by
  let pref : List (TMSym Γ Λ) := TMSym.sep :: tmInitCfgWord l ++ [TMSym.sep]
  intro u
  induction u with
  | nil =>
    intro i _ _ hp
    rcases hp with ⟨s, hs⟩
    have hlen := congrArg List.length hs
    rw [List.length_append, List.length_drop, List.length_nil] at hlen
    have hi := i.isLt; omega
  | cons a as ih =>
    intro i k hd hp
    rcases cfgDeriv_nonterminal_inv hd with ⟨⟨lhs, rhs⟩, hr, hlin, hcase⟩
    dsimp only at hlin; subst hlin
    let rhs' : List (Symbol (TMSym Γ Λ) (TMSemNT Γ Λ pref.length)) := rhs
    rcases (mem_tm0SemCFG_rules M l (⟨.inr i, rhs'⟩ : ContextFreeRule (TMSym Γ Λ) _)).mp hr with
      hc | hr
    · exact tmNotMem_const_inr (M := M) hc
    have hrhs_eq : rhs = rhs' := rfl
    simp only [tmInitPrefSemRules_eq, List.mem_cons, List.mem_flatMap, ContextFreeRule.mk.injEq,
      Sum.inr.injEq, reduceCtorEq, false_and, false_or] at hr
    rcases hr with ⟨i', _, ⟨rfl, hrhs⟩ | ⟨b, _, hb⟩⟩
    · have hrhs' : rhs = [] := hrhs_eq.trans hrhs
      subst hrhs'
      rcases hcase with ⟨_, h0⟩ | ⟨_, _, _, h0⟩ <;>
      · rcases cfgDeriv_terminals_inv (u := []) h0 with ⟨hw, _⟩; cases hw
    · have ha_eq : a = pref[i.val] := by
        rw [List.drop_eq_getElem_cons i.isLt] at hp
        exact (List.cons_prefix_cons.mp hp).1.symm
      split_ifs at hb with hne hnext
      · rcases ContextFreeRule.mk.inj (List.mem_singleton.mp hb) with ⟨hi', hrhs⟩
        cases Sum.inr.inj hi'
        have hrhs' : rhs = [.terminal b, .nonterminal (.inl .univ)] := hrhs_eq.trans hrhs
        subst hrhs'
        rcases hcase with ⟨_, h0⟩ | ⟨_, _, _, h0⟩ <;>
        · rcases cfgDeriv_linear_out_inv (u := [b]) (v := []) h0 with ⟨_, hw, _⟩
          simp only [List.singleton_append, List.append_nil, List.cons.injEq] at hw
          exact hne (hw.1.symm.trans ha_eq)
      · rcases ContextFreeRule.mk.inj (List.mem_singleton.mp hb) with ⟨hi', hrhs⟩
        cases Sum.inr.inj hi'
        have hrhs' : rhs = [.terminal b, .nonterminal (.inr ⟨i.val + 1, hnext⟩)] :=
          hrhs_eq.trans hrhs
        subst hrhs'
        have h0 : ∃ k', CFGDeriv (tm0SemCFG M l)
            [.terminal b, .nonterminal (.inr ⟨i.val + 1, hnext⟩)]
            ((a :: as).map .terminal) k' := by
          rcases hcase with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> exact ⟨_, h⟩
        rcases h0 with ⟨k', h0⟩
        rcases cfgDeriv_linear_out_inv (u := [b]) (v := []) h0 with ⟨mid, hw, hmid⟩
        simp only [List.singleton_append, List.append_nil, List.cons.injEq] at hw
        rcases hw with ⟨_, rfl⟩
        rw [List.drop_eq_getElem_cons i.isLt] at hp
        exact ih ⟨i.val + 1, hnext⟩ k' hmid (List.cons_prefix_cons.mp hp).2
      · cases hb

private lemma tmSkipL_inv (M : TM0.Machine Γ Λ) (l : List Γ) (AL AR : TMConstNT Γ Λ)
    (hrules : ∀ rhs, ⟨.inl AL, rhs⟩ ∈ (tm0SemCFG M l).rules →
      rhs = [.nonterminal (.inl AR)] ∨
      ∃ x, tmIsBodySym x = true ∧ rhs = [.terminal x, .nonterminal (.inl AL)]) :
    ∀ (w : List (TMSym Γ Λ)) (k : ℕ),
      CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl AL)] (w.map .terminal) k →
      ∃ u w', (∀ x ∈ u, tmIsBodySym x = true) ∧ w = u ++ w' ∧
        CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl AR)] (w'.map .terminal) k := by
  have hreg_out : IsRegularRule (⟨.inl AL, [.nonterminal (.inl AR)]⟩ :
      ContextFreeRule (TMSym Γ Λ) (tm0SemCFG M l).NT) :=
    (isRegularRule_iff _).mpr (Or.inr ⟨[], .inl AR, rfl⟩)
  intro w
  induction w with
  | nil =>
    intro k hd
    rcases cfgDeriv_nonterminal_inv hd with ⟨⟨lhs, rhs⟩, hr, hlin, hcase⟩
    dsimp only at hlin; subst hlin
    rcases hrules rhs hr with rfl | ⟨x, _, rfl⟩
    · rcases hcase with ⟨_, h0⟩ | ⟨hnr, _⟩
      · exact ⟨[], [], (fun _ h ↦ by cases h), rfl, h0⟩
      · exact absurd hreg_out hnr
    · rcases hcase with ⟨_, h0⟩ | ⟨_, _, _, h0⟩ <;>
      · rcases cfgDeriv_linear_out_inv (u := [x]) (v := []) h0 with ⟨_, hw, _⟩; cases hw
  | cons a as ih =>
    intro k hd
    rcases cfgDeriv_nonterminal_inv hd with ⟨⟨lhs, rhs⟩, hr, hlin, hcase⟩
    dsimp only at hlin; subst hlin
    rcases hrules rhs hr with rfl | ⟨x, hx, rfl⟩
    · rcases hcase with ⟨_, h0⟩ | ⟨hnr, _⟩
      · exact ⟨[], a :: as, (fun _ h ↦ by cases h), rfl, h0⟩
      · exact absurd hreg_out hnr
    · have hreg : IsRegularRule (⟨.inl AL, [.terminal x, .nonterminal (.inl AL)]⟩ :
          ContextFreeRule (TMSym Γ Λ) (tm0SemCFG M l).NT) :=
        (isRegularRule_iff _).mpr (Or.inr ⟨[x], .inl AL, rfl⟩)
      rcases hcase with ⟨_, h0⟩ | ⟨hnr, _⟩
      · rcases cfgDeriv_linear_out_inv (u := [x]) (v := []) h0 with ⟨mid, hw, hmid⟩
        simp only [List.singleton_append, List.append_nil, List.cons.injEq] at hw
        rcases hw with ⟨rfl, rfl⟩
        rcases ih k hmid with ⟨u, w', hu, rfl, hw'⟩
        refine ⟨a :: u, w', fun z hz ↦ ?_, rfl, hw'⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hx
        · exact hu z hz
      · exact absurd hreg hnr

private lemma tmSkipR_inv (M : TM0.Machine Γ Λ) (l : List Γ) (AR A : TMConstNT Γ Λ)
    (hrules : ∀ rhs, ⟨.inl AR, rhs⟩ ∈ (tm0SemCFG M l).rules →
      rhs = [.nonterminal (.inl A)] ∨
      ∃ y, tmIsBodySym y = true ∧ rhs = [.nonterminal (.inl AR), .terminal y]) :
    ∀ (w : List (TMSym Γ Λ)) (k : ℕ),
      CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl AR)] (w.map .terminal) k →
      ∃ (v w' : List (TMSym Γ Λ)) (k' : ℕ),
        (∀ y ∈ v, tmIsBodySym y = true) ∧ w = w' ++ v.reverse ∧ k = k' + v.length ∧
        CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl A)] (w'.map .terminal) k' := by
  have hreg_out : IsRegularRule (⟨.inl AR, [.nonterminal (.inl A)]⟩ :
      ContextFreeRule (TMSym Γ Λ) (tm0SemCFG M l).NT) :=
    (isRegularRule_iff _).mpr (Or.inr ⟨[], .inl A, rfl⟩)
  have hrec : ∀ n (w : List (TMSym Γ Λ)) (k : ℕ), w.length = n →
      CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl AR)] (w.map .terminal) k →
      ∃ (v w' : List (TMSym Γ Λ)) (k' : ℕ),
        (∀ y ∈ v, tmIsBodySym y = true) ∧ w = w' ++ v.reverse ∧ k = k' + v.length ∧
        CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl A)] (w'.map .terminal) k' := by
    intro n
    induction n with
    | zero =>
      intro w k hlen hd
      have hw0 : w = [] := List.eq_nil_of_length_eq_zero hlen
      subst hw0
      rcases cfgDeriv_nonterminal_inv hd with ⟨⟨lhs, rhs⟩, hr, hlin, hcase⟩
      dsimp only at hlin; subst hlin
      rcases hrules rhs hr with rfl | ⟨y, _, rfl⟩
      · rcases hcase with ⟨_, h0⟩ | ⟨hnr, _⟩
        · exact ⟨[], [], k, (fun _ h ↦ by cases h), rfl, rfl, h0⟩
        · exact absurd hreg_out hnr
      · rcases hcase with ⟨_, h0⟩ | ⟨_, _, _, h0⟩ <;>
        · rcases cfgDeriv_linear_out_inv (u := []) (v := [y]) h0 with ⟨_, hw, _⟩
          have := congrArg List.length hw; simp at this
    | succ n ih =>
      intro w k hlen hd
      rcases cfgDeriv_nonterminal_inv hd with ⟨⟨lhs, rhs⟩, hr, hlin, hcase⟩
      dsimp only at hlin; subst hlin
      rcases hrules rhs hr with rfl | ⟨y, hy, rfl⟩
      · rcases hcase with ⟨_, h0⟩ | ⟨hnr, _⟩
        · exact ⟨[], w, k, (fun _ h ↦ by cases h), by simp, rfl, h0⟩
        · exact absurd hreg_out hnr
      · have hnr := not_isRegularRule_rightTerm (T := TMSym Γ Λ) (N := (tm0SemCFG M l).NT)
          (.inl AR) (.inl AR) [] y
        rcases hcase with ⟨hreg, _⟩ | ⟨_, k₁, rfl, h0⟩
        · exact absurd hreg hnr
        · rcases cfgDeriv_linear_out_inv (u := []) (v := [y]) h0 with ⟨mid, hw, hmid⟩
          simp only [List.nil_append] at hw
          have hmlen : mid.length = n := by have := congrArg List.length hw; simp at this; omega
          rcases ih mid k₁ hmlen hmid with ⟨v, w', k', hv, rfl, rfl, hw'⟩
          refine ⟨y :: v, w', k', fun z hz ↦ ?_, ?_, by simp; omega, hw'⟩
          · rcases List.mem_cons.mp hz with rfl | hz
            · exact hy
            · exact hv z hz
          · simpa [List.reverse_cons, List.append_assoc] using hw
  exact fun w k hd ↦ hrec w.length w k rfl hd

/-- Generic block-pair peel theorem shared by Branches 1, 2, and 3! -/
private lemma tmSkipBlocks_peel (M : TM0.Machine Γ Λ) (l : List Γ)
    (A AL AR EndNT : TMConstNT Γ Λ)
    (hArules : ∀ rhs, ⟨.inl A, rhs⟩ ∈ (tm0SemCFG M l).rules →
      rhs = [.terminal .sep, .nonterminal (.inl AL), .terminal .sep] ∨
      rhs = [.terminal .sep, .nonterminal (.inl EndNT), .terminal .sep])
    (hLrules : ∀ rhs, ⟨.inl AL, rhs⟩ ∈ (tm0SemCFG M l).rules →
      rhs = [.nonterminal (.inl AR)] ∨
      ∃ x, tmIsBodySym x = true ∧ rhs = [.terminal x, .nonterminal (.inl AL)])
    (hRrules : ∀ rhs, ⟨.inl AR, rhs⟩ ∈ (tm0SemCFG M l).rules →
      rhs = [.nonterminal (.inl A)] ∨
      ∃ y, tmIsBodySym y = true ∧ rhs = [.nonterminal (.inl AR), .terminal y]) :
    ∀ (Bs Ds : List (List (TMSym Γ Λ))) (k : ℕ),
      (∀ B ∈ Bs, B ≠ [] ∧ ∀ x ∈ B, tmIsBodySym x = true) →
      (∀ D ∈ Ds, D ≠ [] ∧ ∀ y ∈ D, tmIsBodySym y = true) →
      CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl A)]
        ((tmJoinSep Bs ++ [TMSym.mid] ++ (tmJoinSep Ds).reverse).map .terminal) k →
      ∃ r k', r ≤ Bs.length ∧ r ≤ Ds.length ∧
        ((Ds.take r).flatMap fun D ↦ TMSym.sep :: D).length + k' ≤ k ∧
        CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl EndNT)]
          ((((Bs.drop r).flatMap fun B ↦ B ++ [TMSym.sep]) ++ [TMSym.mid] ++
            ((Ds.drop r).flatMap fun D ↦ D ++ [TMSym.sep]).reverse).map .terminal) k' := by
  have hAEnds : ∀ {w : List (TMSym Γ Λ)} {k : ℕ},
      CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl A)] (w.map .terminal) k →
      ∃ m, w = TMSym.sep :: m ++ [TMSym.sep] := by
    intro w k hd
    rcases cfgDeriv_nonterminal_inv hd with ⟨⟨lhs, rhs⟩, hr, hlin, hcase⟩
    dsimp only at hlin; subst hlin
    rcases hArules rhs hr with rfl | rfl <;>
    · rcases hcase with ⟨_, h0⟩ | ⟨_, _, _, h0⟩ <;>
      · rcases cfgDeriv_linear_out_inv (u := [TMSym.sep]) (v := [TMSym.sep]) h0 with ⟨mid, hw, _⟩
        exact ⟨mid, by simpa using hw⟩
  have hnrA : ∀ Y : (tm0SemCFG M l).NT,
      ¬ IsRegularRule (⟨.inl A, [.terminal .sep, .nonterminal Y, .terminal .sep]⟩ :
        ContextFreeRule (TMSym Γ Λ) (tm0SemCFG M l).NT) := fun Y ↦
    not_isRegularRule_rightTerm (.inl A) Y [TMSym.sep] .sep
  have hEndCase : ∀ (Bs Ds : List (List (TMSym Γ Λ))) (k₁ : ℕ),
      CFGDeriv (tm0SemCFG M l) [.terminal .sep, .nonterminal (.inl EndNT), .terminal .sep]
        ((tmJoinSep Bs ++ [TMSym.mid] ++ (tmJoinSep Ds).reverse).map .terminal) k₁ →
      ∃ r k', r ≤ Bs.length ∧ r ≤ Ds.length ∧
        ((Ds.take r).flatMap fun D ↦ TMSym.sep :: D).length + k' ≤ k₁ + 1 ∧
        CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl EndNT)]
          ((((Bs.drop r).flatMap fun B ↦ B ++ [TMSym.sep]) ++ [TMSym.mid] ++
            ((Ds.drop r).flatMap fun D ↦ D ++ [TMSym.sep]).reverse).map .terminal) k' := by
    intro Bs Ds k₁ h0
    rcases cfgDeriv_linear_out_inv (u := [TMSym.sep]) (v := [TMSym.sep]) h0 with ⟨m, hmEq, hE⟩
    rw [tmJoinSep_eq_sep_cons Bs, tmJoinSep_reverse_eq_append_sep Ds] at hmEq
    have hm : m = (Bs.flatMap fun E ↦ E ++ [TMSym.sep]) ++ [TMSym.mid] ++
        (Ds.flatMap fun E ↦ E ++ [TMSym.sep]).reverse := by
      simp only [List.cons_append, List.cons.injEq, true_and] at hmEq
      exact (List.append_cancel_right (by simpa [List.append_assoc] using hmEq :
        ((Bs.flatMap fun E ↦ E ++ [TMSym.sep]) ++ [TMSym.mid] ++
          (Ds.flatMap fun E ↦ E ++ [TMSym.sep]).reverse) ++ [TMSym.sep] = m ++ [TMSym.sep])).symm
    exact ⟨0, k₁, Nat.zero_le _, Nat.zero_le _, by simp, by
      simp only [List.drop_zero]; rw [← hm]; exact hE⟩
  intro Bs
  induction Bs with
  | nil =>
    intro Ds k _ _ hd
    rcases cfgDeriv_nonterminal_inv hd with ⟨⟨lhs, rhs⟩, hr, hlin, hcase⟩
    dsimp only at hlin; subst hlin
    rcases hArules rhs hr with rfl | rfl
    · exfalso
      rcases hcase with ⟨hreg, _⟩ | ⟨_, k₁, rfl, h0⟩
      · exact absurd hreg (hnrA _)
      · rcases cfgDeriv_linear_out_inv (u := [TMSym.sep]) (v := [TMSym.sep]) h0 with ⟨m, hmEq, hL⟩
        rcases tmSkipL_inv M l AL AR hLrules m k₁ hL with ⟨u, w', hu, rfl, hR⟩
        rcases tmSkipR_inv M l AR A hRrules w' k₁ hR with ⟨_, _, _, _, rfl, _, hS⟩
        rcases hAEnds hS with ⟨_, rfl⟩
        have hm2 := (List.cons.inj (by simpa [tmJoinSep_nil, List.append_assoc] using hmEq :
          TMSym.sep :: (TMSym.mid :: (tmJoinSep Ds).reverse) =
            TMSym.sep :: ((u ++ TMSym.sep :: _ ++ [TMSym.sep] ++ _) ++ [TMSym.sep]))).2
        cases u with
        | nil => simp at hm2
        | cons a _ =>
          simp only [List.cons_append, List.cons.injEq] at hm2
          have ha := hu a (by simp); rw [← hm2.1] at ha; simp at ha
    · rcases hcase with ⟨hreg, _⟩ | ⟨_, k₁, rfl, h0⟩
      · exact absurd hreg (hnrA _)
      · exact hEndCase [] Ds k₁ h0
  | cons B Bs' ih =>
    intro Ds k hBs hDs hd
    rcases cfgDeriv_nonterminal_inv hd with ⟨⟨lhs, rhs⟩, hr, hlin, hcase⟩
    dsimp only at hlin; subst hlin
    rcases hArules rhs hr with rfl | rfl
    · rcases hcase with ⟨hreg, _⟩ | ⟨_, k₁, rfl, h0⟩
      · exact absurd hreg (hnrA _)
      · cases Ds with
        | nil =>
          exfalso
          rcases cfgDeriv_linear_out_inv (u := [TMSym.sep]) (v := [TMSym.sep]) h0 with ⟨m, hmEq, hL⟩
          rcases tmSkipL_inv M l AL AR hLrules m k₁ hL with ⟨u, w', _, rfl, hR⟩
          rcases tmSkipR_inv M l AR A hRrules w' k₁ hR with ⟨v, _, _, hv, rfl, _, hS⟩
          rcases hAEnds hS with ⟨m₂, rfl⟩
          have hmEq2 := List.append_cancel_right (by
            simpa [tmJoinSep_cons, tmJoinSep_nil, List.append_assoc] using hmEq :
            (B ++ tmJoinSep Bs' ++ [TMSym.mid]) ++ [TMSym.sep] =
              (u ++ TMSym.sep :: m₂ ++ [TMSym.sep] ++ v.reverse) ++ [TMSym.sep])
          cases v with
          | nil =>
            have hEq := getLast_append_singleton_eq (by
              simpa [List.append_assoc] using hmEq2 :
              (B ++ tmJoinSep Bs') ++ [TMSym.mid] = (u ++ TMSym.sep :: m₂) ++ [TMSym.sep])
            cases hEq
          | cons y ys =>
            have hEq := getLast_append_singleton_eq (by
              simpa [List.reverse_cons, List.append_assoc] using hmEq2 :
              (B ++ tmJoinSep Bs') ++ [TMSym.mid] =
                (u ++ TMSym.sep :: m₂ ++ [TMSym.sep] ++ ys.reverse) ++ [y])
            have hy := hv y (by simp); rw [← hEq] at hy; simp at hy
        | cons D Ds' =>
          have hW_eq : tmJoinSep (B :: Bs') ++ [TMSym.mid] ++ (tmJoinSep (D :: Ds')).reverse =
              [TMSym.sep] ++ (B ++ tmJoinSep Bs' ++ [TMSym.mid] ++ (tmJoinSep Ds').reverse ++
                D.reverse) ++ [TMSym.sep] := by
            simp [tmJoinSep_cons, List.reverse_append, List.append_assoc]
          rcases cfgDeriv_linear_out_inv (u := [TMSym.sep]) (v := [TMSym.sep]) h0 with ⟨m, hmEq, hL⟩
          rw [hW_eq] at hmEq
          have hm : m = B ++ tmJoinSep Bs' ++ [TMSym.mid] ++ (tmJoinSep Ds').reverse ++
              D.reverse := by
            have := List.cons.inj hmEq
            exact (List.append_cancel_right (by simpa [List.append_assoc] using this.2)).symm
          rcases tmSkipL_inv M l AL AR hLrules m k₁ hL with ⟨u, w', hu, hw_u, hR⟩
          rcases tmSkipR_inv M l AR A hRrules w' k₁ hR with ⟨v, w'', k', hv, rfl, rfl, hS⟩
          rcases hAEnds hS with ⟨m₂, hw''⟩
          have hSplitL : u ++ TMSym.sep :: (m₂ ++ [TMSym.sep] ++ v.reverse) =
              B ++ TMSym.sep :: ((Bs'.flatMap fun E ↦ E ++ [TMSym.sep]) ++ [TMSym.mid] ++
                (tmJoinSep Ds').reverse ++ D.reverse) := by
            have h1 := hm.symm.trans hw_u
            rw [hw'', tmJoinSep_eq_sep_cons Bs'] at h1
            simpa [List.append_assoc] using h1.symm
          rcases tmSplit_body_sep hu (hBs B (by simp)).2 hSplitL with ⟨huB, _⟩
          subst huB
          have hSplitR : (tmJoinSep Bs' ++ [TMSym.mid] ++
              (Ds'.flatMap fun E ↦ E ++ [TMSym.sep]).reverse) ++ [TMSym.sep] ++ D.reverse =
              (TMSym.sep :: m₂) ++ [TMSym.sep] ++ v.reverse := by
            have h1 : u ++ tmJoinSep Bs' ++ [TMSym.mid] ++ (tmJoinSep Ds').reverse ++ D.reverse =
                u ++ ((TMSym.sep :: m₂ ++ [TMSym.sep]) ++ v.reverse) := by
              rw [← hw'', ← hw_u, hm]
            have h2 := (List.append_right_inj u).mp (by simpa [List.append_assoc] using h1)
            rw [tmJoinSep_reverse_eq_append_sep Ds'] at h2
            simpa [List.append_assoc] using h2
          rcases tmSplit_body_sep_rev (hDs D (by simp)).2 hv hSplitR with ⟨rfl, hMid⟩
          have hw''_eq : TMSym.sep :: m₂ ++ [TMSym.sep] =
              tmJoinSep Bs' ++ [TMSym.mid] ++ (tmJoinSep Ds').reverse := by
            rw [← hMid, tmJoinSep_reverse_eq_append_sep Ds']
            simp [List.append_assoc]
          rw [hw'', hw''_eq] at hS
          rcases ih Ds' k' (fun x hx ↦ hBs x (by simp [hx])) (fun y hy ↦ hDs y (by simp [hy])) hS
            with ⟨r', k₂, hrB, hrD, hcost, hEnd⟩
          refine ⟨r' + 1, k₂, by simp; omega, by simp; omega, ?_, by simpa using hEnd⟩
          simp only [List.take_succ_cons, List.flatMap_cons, List.length_append, List.length_cons]
          omega
    · rcases hcase with ⟨hreg, _⟩ | ⟨_, k₁, rfl, h0⟩
      · exact absurd hreg (hnrA _)
      · exact hEndCase (B :: Bs') Ds k₁ h0

private lemma tmCmpStart_sound (M : TM0.Machine Γ Λ) (l : List Γ)
    {B D midW : List (TMSym Γ Λ)} {k : ℕ}
    (hB : ∀ x ∈ B, tmIsBodySym x = true) (hD : ∀ y ∈ D, tmIsBodySym y = true)
    (hd : CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl .cmpStart)]
      ((B ++ [TMSym.sep] ++ midW ++ [TMSym.sep] ++ D.reverse).map .terminal) k) :
    D ≠ tmStepWord M B := by
  have hFinal : ∀ {dRest mW : List (TMSym Γ Λ)} {k' : ℕ},
      CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl .cmpFinal)]
        ((mW ++ [TMSym.sep] ++ dRest.reverse).map .terminal) k' → dRest ≠ [] := by
    intro dRest mW k' hf hnil
    subst hnil
    rcases cfgDeriv_nonterminal_inv hf with ⟨⟨lhs, rhs⟩, hr, hlin, hcase⟩
    dsimp only at hlin; subst hlin
    rcases mem_tm0SemCFG_onlyStep M l (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) hr
      with ⟨rhs', hEq, hst⟩
    have hrhs_eq := (ContextFreeRule.mk.inj hEq).2
    simp only [tmConstRulesStep_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_flatMap, ContextFreeRule.mk.injEq, Sum.inl.injEq,
      reduceCtorEq, false_and, and_false, exists_false, false_or, List.mem_filter,
      Finset.mem_toList, Finset.mem_univ, true_and] at hst
    rcases hst with (((⟨_, _, _, _, h⟩ |
      ⟨_, _, _, _, (⟨_, _, _, _, h⟩ | ⟨_, _, h⟩)⟩) | ⟨_, _, _, _, h⟩) | ⟨y, hy, hrhs⟩)
    · split_ifs at h <;> cases congrArg ContextFreeRule.input h |> Sum.inl.inj
    · split_ifs at h <;> cases congrArg ContextFreeRule.input h |> Sum.inl.inj
    · split_ifs at h <;> cases congrArg ContextFreeRule.input h |> Sum.inl.inj
    · split_ifs at h <;> cases congrArg ContextFreeRule.input h |> Sum.inl.inj
    · have hrhs' : rhs = [.nonterminal (.inl .univ), .terminal y] := hrhs_eq.trans hrhs.symm
      subst hrhs'
      rcases hcase with ⟨_, h0⟩ | ⟨_, _, _, h0⟩ <;>
      · rcases cfgDeriv_linear_out_inv (u := []) (v := [y]) h0 with ⟨_, hw, _⟩
        have hlast := getLast_append_singleton_eq (by
          simpa using hw : mW ++ [TMSym.sep] = _ ++ [y])
        rw [← hlast] at hy; simp at hy
  have hEnd : ∀ {q : TMSym Γ Λ} {dRest mW : List (TMSym Γ Λ)} {k' : ℕ},
      (∀ y ∈ dRest, tmIsBodySym y = true) →
      CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl (.cmpEnd q))]
        ((mW ++ [TMSym.sep] ++ dRest.reverse).map .terminal) k' →
      dRest ≠ [tmStepSym M (some q) (.tape default) none] := by
    intro q dRest mW k' hdR he hEq
    subst hEq
    rcases cfgDeriv_nonterminal_inv he with ⟨⟨lhs, rhs⟩, hr, hlin, hcase⟩
    dsimp only at hlin; subst hlin
    rcases mem_tm0SemCFG_onlyStep M l (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, rfl⟩))))))
      hr with ⟨rhs', hEq, hst⟩
    have hrhs_eq := (ContextFreeRule.mk.inj hEq).2
    simp only [tmConstRulesStep_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_flatMap, ContextFreeRule.mk.injEq, Sum.inl.injEq,
      reduceCtorEq, false_and, and_false, exists_false, false_or, List.mem_filter,
      Finset.mem_toList, Finset.mem_univ, true_and] at hst
    rcases hst with (⟨_, _, _, _, h⟩ | ⟨_, _, _, _, (⟨_, _, _, _, h⟩ | ⟨_, _, h⟩)⟩) |
      ⟨q', _, ⟨hq, hrhs⟩ | ⟨y, _, hif⟩⟩
    · split_ifs at h <;> cases congrArg ContextFreeRule.input h |> Sum.inl.inj
    · split_ifs at h <;> cases congrArg ContextFreeRule.input h |> Sum.inl.inj
    · split_ifs at h <;> cases congrArg ContextFreeRule.input h |> Sum.inl.inj
    · cases TMConstNT.cmpEnd.inj hq
      have hrhs' : rhs = [.nonterminal (.inl .univ), .terminal .sep] := hrhs_eq.trans hrhs
      subst hrhs'
      rcases hcase with ⟨_, h0⟩ | ⟨_, _, _, h0⟩ <;>
      · rcases cfgDeriv_linear_out_inv (u := []) (v := [TMSym.sep]) h0 with
          ⟨_, hw, _⟩
        have hlast := getLast_append_singleton_eq (by
          simpa using hw :
          (mW ++ [TMSym.sep]) ++ [tmStepSym M (some q) (.tape default) none] = _ ++ [TMSym.sep])
        have hb := hdR (tmStepSym M (some q) (.tape default) none) (by simp)
        rw [hlast] at hb; simp at hb
    · split_ifs at hif with hyv
      · rcases ContextFreeRule.mk.inj hif with ⟨hq, hrhs⟩
        cases TMConstNT.cmpEnd.inj (Sum.inl.inj hq)
        have hrhs' : rhs = [.nonterminal (.inl .cmpFinal), .terminal y] := hrhs_eq.trans hrhs.symm
        subst hrhs'
        have h0 : ∃ k₀, CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl .cmpFinal), .terminal y]
            ((mW ++ [TMSym.sep] ++
              [tmStepSym M (some q) (.tape default) none]).map .terminal) k₀ := by
          rcases hcase with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> exact ⟨_, h⟩
        rcases h0 with ⟨k₀, h0⟩
        rcases cfgDeriv_linear_out_inv (u := []) (v := [y]) h0 with ⟨mid, hw, hmid⟩
        have hmid_eq : mid = mW ++ [TMSym.sep] :=
          (List.append_cancel_right (by simpa [hyv] using hw :
            (mW ++ [TMSym.sep]) ++ [y] = mid ++ [y])).symm
        rw [hmid_eq] at hmid
        exact hFinal (dRest := []) (by rwa [← List.append_nil (mW ++ [TMSym.sep])] at hmid) rfl
      · rcases ContextFreeRule.mk.inj hif with ⟨hq, hrhs⟩
        cases TMConstNT.cmpEnd.inj (Sum.inl.inj hq)
        have hrhs' : rhs = [.nonterminal (.inl .univ), .terminal y] := hrhs_eq.trans hrhs.symm
        subst hrhs'
        rcases hcase with ⟨_, h0⟩ | ⟨_, _, _, h0⟩ <;>
        · rcases cfgDeriv_linear_out_inv (u := []) (v := [y]) h0 with ⟨_, hw, _⟩
          have hlast := getLast_append_singleton_eq (by
            simpa using hw :
            (mW ++ [TMSym.sep]) ++ [tmStepSym M (some q) (.tape default) none] = _ ++ [y])
          exact hyv hlast.symm
  have hScan : ∀ (bRest dRest : List (TMSym Γ Λ)) (p q : TMSym Γ Λ) (mW : List (TMSym Γ Λ))
      (k' : ℕ),
      (∀ x ∈ bRest, tmIsBodySym x = true) → (∀ y ∈ dRest, tmIsBodySym y = true) →
      CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl (.cmpScan p q))]
        ((bRest ++ [TMSym.sep] ++ mW ++ [TMSym.sep] ++ dRest.reverse).map .terminal) k' →
      dRest ≠ tmStepScan M p q bRest := by
    have hScanRules : ∀ (p q : TMSym Γ Λ) rhs,
        ⟨.inl (.cmpScan p q), rhs⟩ ∈ (tm0SemCFG M l).rules →
        (∃ x y, tmIsBodySym x = true ∧ tmIsBodySym y = true ∧
          rhs = if y = tmStepSym M (some p) q (some x) then
              [.terminal x, .nonterminal (.inl (.cmpScan q x)), .terminal y]
            else [.terminal x, .nonterminal (.inl .univ), .terminal y]) ∨
        (∃ x, tmIsBodySym x = true ∧
          rhs = [.terminal x, .nonterminal (.inl .univ), .terminal .sep]) ∨
        rhs = [.terminal .sep, .nonterminal (.inl .univ), .terminal .sep] ∨
        (∃ y, tmIsBodySym y = true ∧
          rhs = if y = tmStepSym M (some p) q (some (.tape default)) then
              [.terminal .sep, .nonterminal (.inl (.cmpEnd q)), .terminal y]
            else [.terminal .sep, .nonterminal (.inl .univ), .terminal y]) := by
      intro p q rhs hr
      rcases mem_tm0SemCFG_onlyStep M l (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, q, rfl⟩))))) hr
        with ⟨rhs', hEq, hst⟩
      have hrhs_eq := (ContextFreeRule.mk.inj hEq).2
      simp only [tmConstRulesStep_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_flatMap, ContextFreeRule.mk.injEq, Sum.inl.injEq,
        reduceCtorEq, false_and, and_false, exists_false, false_or, List.mem_filter,
        Finset.mem_toList, Finset.mem_univ, true_and] at hst
      rcases hst with ((⟨_, _, _, _, h1⟩ |
        ⟨p', _, q', _, ((⟨x, hx, y, hy, h2⟩ | ⟨x, hx, h3, hrhs⟩) | ⟨h4, hrhs⟩) | ⟨y, hy, h5⟩⟩) |
        ⟨_, _, _, _, h6⟩)
      · split_ifs at h1 <;> cases congrArg ContextFreeRule.input h1 |> Sum.inl.inj
      · split_ifs at h2 with hyv
        · rcases ContextFreeRule.mk.inj h2 with ⟨h, hrhs⟩
          rcases TMConstNT.cmpScan.inj (Sum.inl.inj h) with ⟨rfl, rfl⟩
          exact Or.inl ⟨x, y, hx, hy, by rw [ite_eq_left hyv]; exact hrhs_eq.trans hrhs.symm⟩
        · rcases ContextFreeRule.mk.inj h2 with ⟨h, hrhs⟩
          rcases TMConstNT.cmpScan.inj (Sum.inl.inj h) with ⟨rfl, rfl⟩
          exact Or.inl ⟨x, y, hx, hy, by rw [ite_eq_right hyv]; exact hrhs_eq.trans hrhs.symm⟩
      · rcases TMConstNT.cmpScan.inj h3 with ⟨rfl, rfl⟩
        exact Or.inr (Or.inl ⟨x, hx, hrhs_eq.trans hrhs.symm⟩)
      · rcases TMConstNT.cmpScan.inj h4 with ⟨rfl, rfl⟩
        exact Or.inr (Or.inr (Or.inl (hrhs_eq.trans hrhs)))
      · split_ifs at h5 with hyv <;>
        · rcases ContextFreeRule.mk.inj h5 with ⟨h, hrhs⟩
          rcases TMConstNT.cmpScan.inj (Sum.inl.inj h) with ⟨rfl, rfl⟩
          exact Or.inr (Or.inr (Or.inr ⟨y, hy, by
            first | rw [ite_eq_left hyv] | rw [ite_eq_right hyv]
            exact hrhs_eq.trans hrhs.symm⟩))
      · split_ifs at h6 <;> cases congrArg ContextFreeRule.input h6 |> Sum.inl.inj
    intro bRest
    induction bRest with
    | nil =>
      intro dRest p q mW k' _ hdR hs hEq
      subst hEq
      simp only [tmStepScan_nil, List.nil_append, List.reverse_cons, List.reverse_nil,
        List.append_assoc] at hs
      rcases cfgDeriv_nonterminal_inv hs with ⟨⟨lhs, rhs⟩, hr, hlin, hcase⟩
      dsimp only at hlin; subst hlin
      rcases hScanRules p q rhs hr with
        ⟨x, y, hx, _, rfl⟩ | ⟨x, hx, rfl⟩ | rfl | ⟨y, _, rfl⟩
      · split_ifs at hcase <;>
        · rcases hcase with ⟨_, h0⟩ | ⟨_, _, _, h0⟩ <;>
          · rcases cfgDeriv_linear_out_inv (u := [x]) (v := [y]) h0 with ⟨_, hw, _⟩
            simp only [List.cons_append, List.cons.injEq] at hw
            rw [← hw.1] at hx; simp at hx
      · rcases hcase with ⟨_, h0⟩ | ⟨_, _, _, h0⟩ <;>
        · rcases cfgDeriv_linear_out_inv (u := [x]) (v := [TMSym.sep]) h0 with ⟨_, hw, _⟩
          simp only [List.cons_append, List.cons.injEq] at hw
          rw [← hw.1] at hx; simp at hx
      · rcases hcase with ⟨_, h0⟩ | ⟨_, _, _, h0⟩ <;>
        · rcases cfgDeriv_linear_out_inv (u := [TMSym.sep]) (v := [TMSym.sep]) h0 with ⟨_, hw, _⟩
          have hlast := getLast_append_singleton_eq (by
            simpa [List.append_assoc] using hw :
            ([TMSym.sep] ++ mW ++ [TMSym.sep, tmStepSym M (some q) (.tape default) none]) ++
              [tmStepSym M (some p) q (some (.tape default))] =
              ([TMSym.sep] ++ _) ++ [TMSym.sep])
          have hb := hdR (tmStepSym M (some p) q (some (.tape default))) (by simp [tmStepScan_nil])
          rw [hlast] at hb; simp at hb
      · split_ifs at hcase with hyv
        · have h0 : ∃ k₀, CFGDeriv (tm0SemCFG M l)
              [.terminal .sep, .nonterminal (.inl (.cmpEnd q)), .terminal y]
              ((TMSym.sep :: mW ++ TMSym.sep :: [tmStepSym M (some q) (.tape default) none,
                tmStepSym M (some p) q (some (.tape default))]).map .terminal) k₀ := by
            rcases hcase with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;>
              exact ⟨_, by simpa [List.append_assoc] using h⟩
          rcases h0 with ⟨k₀, h0⟩
          rcases cfgDeriv_linear_out_inv (u := [TMSym.sep]) (v := [y]) h0 with ⟨mid, hw, hmid⟩
          have hmid_eq : mid = mW ++ [TMSym.sep] ++ [tmStepSym M (some q) (.tape default) none] :=
            (List.append_cancel_right (by
              have htail := (List.cons.inj (by simpa [List.append_assoc, hyv] using hw :
                TMSym.sep :: ((mW ++ [TMSym.sep] ++
                  [tmStepSym M (some q) (.tape default) none]) ++ [y]) =
                TMSym.sep :: (mid ++ [y]))).2
              exact htail)).symm
          exact hEnd (dRest := [tmStepSym M (some q) (.tape default) none]) (mW := mW)
            (fun z hz ↦ hdR z (by simp at hz; simp [tmStepScan_nil, hz]))
            (by rw [hmid_eq] at hmid; exact hmid) rfl
        · rcases hcase with ⟨_, h0⟩ | ⟨_, _, _, h0⟩ <;>
          · rcases cfgDeriv_linear_out_inv (u := [TMSym.sep]) (v := [y]) h0 with ⟨_, hw, _⟩
            have hlast := getLast_append_singleton_eq (by
              simpa [List.append_assoc] using hw :
              ([TMSym.sep] ++ mW ++ [TMSym.sep, tmStepSym M (some q) (.tape default) none]) ++
                [tmStepSym M (some p) q (some (.tape default))] =
                ([TMSym.sep] ++ _) ++ [y])
            exact hyv hlast.symm
    | cons x xs ih =>
      intro dRest p q mW k' hbR hdR hs hEq
      subst hEq
      simp only [tmStepScan_cons, List.cons_append, List.reverse_cons, List.append_assoc] at hs
      have hx : tmIsBodySym x = true := hbR x (by simp)
      have hy0 : tmIsBodySym (tmStepSym M (some p) q (some x)) = true :=
        hdR _ (by simp [tmStepScan_cons])
      rcases cfgDeriv_nonterminal_inv hs with ⟨⟨lhs, rhs⟩, hr, hlin, hcase⟩
      dsimp only at hlin; subst hlin
      rcases hScanRules p q rhs hr with
        ⟨x', y', _, _, rfl⟩ | ⟨x', _, rfl⟩ | rfl | ⟨y', _, rfl⟩
      · split_ifs at hcase with hyv
        · have h0 : ∃ k₀, CFGDeriv (tm0SemCFG M l)
              [.terminal x', .nonterminal (.inl (.cmpScan q x')), .terminal y']
              ((x :: (xs ++ TMSym.sep :: mW ++ TMSym.sep :: (tmStepScan M q x xs).reverse ++
                [tmStepSym M (some p) q (some x)])).map .terminal) k₀ := by
            rcases hcase with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;>
              exact ⟨_, by simpa [List.append_assoc] using h⟩
          rcases h0 with ⟨k₀, h0⟩
          rcases cfgDeriv_linear_out_inv (u := [x']) (v := [y']) h0 with ⟨mid, hw, hmid⟩
          simp only [List.cons_append, List.cons.injEq] at hw
          rcases hw with ⟨rfl, htail⟩
          have hlast := getLast_append_singleton_eq (by
            simpa [List.append_assoc] using htail :
            (xs ++ [TMSym.sep] ++ mW ++ [TMSym.sep] ++ (tmStepScan M q x xs).reverse) ++
              [tmStepSym M (some p) q (some x)] = mid ++ [y'])
          have hmid_eq : mid = xs ++ [TMSym.sep] ++ mW ++ [TMSym.sep] ++
              (tmStepScan M q x xs).reverse :=
            (List.append_cancel_right (by
              simpa [List.append_assoc, hlast] using htail :
              (xs ++ [TMSym.sep] ++ mW ++ [TMSym.sep] ++ (tmStepScan M q x xs).reverse) ++
                [y'] = mid ++ [y'])).symm
          exact ih (tmStepScan M q x xs) q x mW k₀ (fun z hz ↦ hbR z (by simp [hz]))
            (fun z hz ↦ hdR z (by simp [tmStepScan_cons, hz])) (by rw [← hmid_eq]; exact hmid) rfl
        · rcases hcase with ⟨_, h0⟩ | ⟨_, _, _, h0⟩ <;>
          · rcases cfgDeriv_linear_out_inv (u := [x']) (v := [y']) h0 with ⟨_, hw, _⟩
            simp only [List.cons_append, List.cons.injEq] at hw
            have hlast := getLast_append_singleton_eq (by
              simpa [List.append_assoc] using hw.2 :
              (xs ++ [TMSym.sep] ++ mW ++ [TMSym.sep] ++ (tmStepScan M q x xs).reverse) ++
                [tmStepSym M (some p) q (some x)] = _ ++ [y'])
            rw [← hw.1] at hyv; exact hyv hlast.symm
      · rcases hcase with ⟨_, h0⟩ | ⟨_, _, _, h0⟩ <;>
        · rcases cfgDeriv_linear_out_inv (u := [x']) (v := [TMSym.sep]) h0 with ⟨_, hw, _⟩
          have hlast := getLast_append_singleton_eq (by
            simpa [List.append_assoc] using hw :
            (x :: xs ++ [TMSym.sep] ++ mW ++ [TMSym.sep] ++ (tmStepScan M q x xs).reverse) ++
              [tmStepSym M (some p) q (some x)] = ([x'] ++ _) ++ [TMSym.sep])
          rw [hlast] at hy0; simp at hy0
      · rcases hcase with ⟨_, h0⟩ | ⟨_, _, _, h0⟩ <;>
        · rcases cfgDeriv_linear_out_inv (u := [TMSym.sep]) (v := [TMSym.sep]) h0 with ⟨_, hw, _⟩
          simp only [List.cons_append, List.cons.injEq] at hw
          rw [hw.1] at hx; simp at hx
      · split_ifs at hcase <;>
        · rcases hcase with ⟨_, h0⟩ | ⟨_, _, _, h0⟩ <;>
          · rcases cfgDeriv_linear_out_inv (u := [TMSym.sep]) (v := [y']) h0 with ⟨_, hw, _⟩
            simp only [List.cons_append, List.cons.injEq] at hw
            rw [hw.1] at hx; simp at hx
  have hStartRules : ∀ rhs, ⟨.inl .cmpStart, rhs⟩ ∈ (tm0SemCFG M l).rules →
      ∃ x y, tmIsBodySym x = true ∧ tmIsBodySym y = true ∧
        rhs = if y = tmStepSym M none (.tape default) (some x) then
            [.terminal x, .nonterminal (.inl (.cmpScan (.tape default) x)), .terminal y]
          else [.terminal x, .nonterminal (.inl .univ), .terminal y] := by
    intro rhs hr
    rcases mem_tm0SemCFG_onlyStep M l (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hr with
      ⟨rhs', hEq, hst⟩
    have hrhs_eq := (ContextFreeRule.mk.inj hEq).2
    simp only [tmConstRulesStep_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_flatMap, ContextFreeRule.mk.injEq, Sum.inl.injEq,
      reduceCtorEq, false_and, and_false, exists_false, false_or, List.mem_filter,
      Finset.mem_toList, Finset.mem_univ, true_and] at hst
    rcases hst with ((⟨x, hx, y, hy, h1⟩ | ⟨_, _, _, _, (⟨_, _, _, _, h⟩ | ⟨_, _, h⟩)⟩) |
      ⟨_, _, _, _, h⟩)
    · split_ifs at h1 with hyv
      · rcases ContextFreeRule.mk.inj h1 with ⟨_, hrhs⟩
        exact ⟨x, y, hx, hy, by rw [ite_eq_left hyv]; exact hrhs_eq.trans hrhs.symm⟩
      · rcases ContextFreeRule.mk.inj h1 with ⟨_, hrhs⟩
        exact ⟨x, y, hx, hy, by rw [ite_eq_right hyv]; exact hrhs_eq.trans hrhs.symm⟩
    all_goals split_ifs at h <;> cases congrArg ContextFreeRule.input h |> Sum.inl.inj
  intro hEq
  cases B with
  | nil =>
    rcases cfgDeriv_nonterminal_inv hd with ⟨⟨lhs, rhs⟩, hr, hlin, hcase⟩
    dsimp only at hlin; subst hlin
    rcases hStartRules rhs hr with ⟨x, y, hx, _, rfl⟩
    split_ifs at hcase <;>
    · rcases hcase with ⟨_, h0⟩ | ⟨_, _, _, h0⟩ <;>
      · rcases cfgDeriv_linear_out_inv (u := [x]) (v := [y]) h0 with ⟨_, hw, _⟩
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at hw
        rw [← hw.1] at hx; simp at hx
  | cons x xs =>
    rw [tmStepWord_cons] at hEq
    subst hEq
    rcases cfgDeriv_nonterminal_inv hd with ⟨⟨lhs, rhs⟩, hr, hlin, hcase⟩
    dsimp only at hlin; subst hlin
    rcases hStartRules rhs hr with ⟨x', y', _, _, rfl⟩
    split_ifs at hcase with hyv
    · have h0 : ∃ k₀, CFGDeriv (tm0SemCFG M l)
          [.terminal x', .nonterminal (.inl (.cmpScan (.tape default) x')), .terminal y']
          ((x :: xs ++ [TMSym.sep] ++ midW ++ [TMSym.sep] ++
            ((tmStepScan M (.tape default) x xs).reverse ++
            [tmStepSym M none (.tape default) (some x)])).map .terminal) k₀ := by
        rcases hcase with ⟨_, h⟩ | ⟨_, k₀, _, h⟩
        · exact ⟨k, by simpa [List.reverse_cons, List.append_assoc] using h⟩
        · exact ⟨k₀, by simpa [List.reverse_cons, List.append_assoc] using h⟩
      rcases h0 with ⟨k₀, h0⟩
      rcases cfgDeriv_linear_out_inv (u := [x']) (v := [y']) h0 with ⟨mid, hw, hmid⟩
      simp only [List.cons_append, List.cons.injEq] at hw
      rcases hw with ⟨rfl, htail⟩
      have hlast := getLast_append_singleton_eq (by
        simpa [List.append_assoc] using htail :
        (xs ++ [TMSym.sep] ++ midW ++ [TMSym.sep] ++ (tmStepScan M (.tape default) x xs).reverse) ++
          [tmStepSym M none (.tape default) (some x)] = mid ++ [y'])
      have hmid_eq : mid = xs ++ [TMSym.sep] ++ midW ++ [TMSym.sep] ++
          (tmStepScan M (.tape default) x xs).reverse :=
        (List.append_cancel_right (by
          simpa [List.append_assoc, hlast] using htail :
          (xs ++ [TMSym.sep] ++ midW ++ [TMSym.sep] ++
            (tmStepScan M (.tape default) x xs).reverse) ++ [y'] = mid ++ [y'])).symm
      exact hScan xs (tmStepScan M (.tape default) x xs) (.tape default) x midW k₀
        (fun z hz ↦ hB z (by simp [hz])) (fun z hz ↦ hD z (by simp [hz]))
        (by rw [← hmid_eq]; exact hmid) rfl
    · rcases hcase with ⟨_, h0⟩ | ⟨_, _, _, h0⟩ <;>
      · rcases cfgDeriv_linear_out_inv (u := [x']) (v := [y']) h0 with ⟨_, hw, _⟩
        simp only [List.cons_append, List.reverse_cons, List.append_assoc, List.cons.injEq] at hw
        have hlast := getLast_append_singleton_eq (by
          simpa [List.append_assoc] using hw.2 :
          (xs ++ [TMSym.sep] ++ midW ++ [TMSym.sep] ++
            (tmStepScan M (.tape default) x xs).reverse) ++
            [tmStepSym M none (.tape default) (some x)] = _ ++ [y'])
        rw [← hw.1] at hyv; exact hyv hlast.symm

private lemma tmEqCmp_rules (M : TM0.Machine Γ Λ) (l : List Γ) (rhs : List _)
    (hr : ⟨.inl .eqCmp, rhs⟩ ∈ (tm0SemCFG M l).rules) :
    (∃ x y, tmIsBodySym x = true ∧ tmIsBodySym y = true ∧
      rhs = if x = y then [.terminal x, .nonterminal (.inl .eqCmp), .terminal y]
            else [.terminal x, .nonterminal (.inl .univ), .terminal y]) ∨
    (∃ x, tmIsBodySym x = true ∧ rhs = [.terminal x, .nonterminal (.inl .univ), .terminal .sep]) ∨
    (∃ y, tmIsBodySym y = true ∧ rhs = [.terminal .sep, .nonterminal (.inl .univ), .terminal y]) :=
  by
  rcases mem_tm0SemCFG_onlyCopy M l (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) hr with
    ⟨rhs', hEq, h2⟩
  have hrhs_eq := (ContextFreeRule.mk.inj hEq).2
  simp only [tmConstRulesCopy_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_flatMap, ContextFreeRule.mk.injEq, Sum.inl.injEq,
    reduceCtorEq, false_and, and_false, exists_false, false_or, List.mem_filter,
    Finset.mem_toList, Finset.mem_univ, true_and] at h2
  rcases h2 with ((⟨x, hx, y, hy, hif⟩ | ⟨x, hx, hrhs⟩) | ⟨y, hy, hrhs⟩)
  · split_ifs at hif with hxy
    · rcases ContextFreeRule.mk.inj hif with ⟨_, hrhs⟩
      exact Or.inl ⟨x, y, hx, hy, by rw [ite_eq_left hxy]; exact hrhs_eq.trans hrhs.symm⟩
    · rcases ContextFreeRule.mk.inj hif with ⟨_, hrhs⟩
      exact Or.inl ⟨x, y, hx, hy, by rw [ite_eq_right hxy]; exact hrhs_eq.trans hrhs.symm⟩
  · exact Or.inr (Or.inl ⟨x, hx, hrhs_eq.trans hrhs.symm⟩)
  · exact Or.inr (Or.inr ⟨y, hy, hrhs_eq.trans hrhs.symm⟩)

private lemma tmEqCmp_sound (M : TM0.Machine Γ Λ) (l : List Γ) :
    ∀ (B D midW : List (TMSym Γ Λ)) (k : ℕ),
      (∀ x ∈ B, tmIsBodySym x = true) → (∀ y ∈ D, tmIsBodySym y = true) →
      CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl .eqCmp)]
        ((B ++ [TMSym.sep] ++ midW ++ [TMSym.sep] ++ D.reverse).map .terminal) k → B ≠ D := by
  intro B
  induction B with
  | nil =>
    intro D midW k _ _ hd hEq
    subst hEq
    rcases cfgDeriv_nonterminal_inv hd with ⟨⟨lhs, rhs⟩, hr, hlin, hcase⟩
    dsimp only at hlin; subst hlin
    rcases tmEqCmp_rules M l rhs hr with ⟨x, y, hx, _, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · split_ifs at hcase <;>
      · rcases hcase with ⟨_, h0⟩ | ⟨_, _, _, h0⟩ <;>
        · rcases cfgDeriv_linear_out_inv (u := [x]) (v := [y]) h0 with ⟨_, hw, _⟩
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hw
          rw [← hw.1] at hx; simp at hx
    · rcases hcase with ⟨_, h0⟩ | ⟨_, _, _, h0⟩ <;>
      · rcases cfgDeriv_linear_out_inv (u := [x]) (v := [TMSym.sep]) h0 with ⟨_, hw, _⟩
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at hw
        rw [← hw.1] at hx; simp at hx
    · rcases hcase with ⟨_, h0⟩ | ⟨_, _, _, h0⟩ <;>
      · rcases cfgDeriv_linear_out_inv (u := [TMSym.sep]) (v := [y]) h0 with ⟨_, hw, _⟩
        have hlast := getLast_append_singleton_eq (by
          simpa [List.append_assoc] using hw :
          ([TMSym.sep] ++ midW) ++ [TMSym.sep] = ([TMSym.sep] ++ _) ++ [y])
        rw [← hlast] at hy; simp at hy
  | cons x xs ih =>
    intro D midW k hB _ hd hEq
    subst hEq
    have hx : tmIsBodySym x = true := hB x (by simp)
    rcases cfgDeriv_nonterminal_inv hd with ⟨⟨lhs, rhs⟩, hr, hlin, hcase⟩
    dsimp only at hlin; subst hlin
    rcases tmEqCmp_rules M l rhs hr with ⟨x', y', _, _, rfl⟩ | ⟨x', _, rfl⟩ | ⟨y', _, rfl⟩
    · split_ifs at hcase with hxy
      · subst hxy
        have h0 : ∃ k₀, CFGDeriv (tm0SemCFG M l)
            [.terminal x', .nonterminal (.inl .eqCmp), .terminal x']
            ((x :: xs ++ [TMSym.sep] ++ midW ++ [TMSym.sep] ++
              (xs.reverse ++ [x])).map .terminal) k₀ := by
          rcases hcase with ⟨_, h⟩ | ⟨_, k₀, _, h⟩
          · exact ⟨k, by simpa [List.reverse_cons, List.append_assoc] using h⟩
          · exact ⟨k₀, by simpa [List.reverse_cons, List.append_assoc] using h⟩
        rcases h0 with ⟨k₀, h0⟩
        rcases cfgDeriv_linear_out_inv (u := [x']) (v := [x']) h0 with ⟨mid, hw, hmid⟩
        simp only [List.cons_append, List.cons.injEq] at hw
        rcases hw with ⟨rfl, htail⟩
        have hmid_eq : mid = xs ++ [TMSym.sep] ++ midW ++ [TMSym.sep] ++ xs.reverse :=
          (List.append_cancel_right (by
            simpa [List.append_assoc] using htail :
            (xs ++ [TMSym.sep] ++ midW ++ [TMSym.sep] ++ xs.reverse) ++ [x] = mid ++ [x])).symm
        exact ih xs midW k₀ (fun z hz ↦ hB z (by simp [hz])) (fun z hz ↦ hB z (by simp [hz]))
          (by rw [← hmid_eq]; exact hmid) rfl
      · rcases hcase with ⟨_, h0⟩ | ⟨_, _, _, h0⟩ <;>
        · rcases cfgDeriv_linear_out_inv (u := [x']) (v := [y']) h0 with ⟨_, hw, _⟩
          simp only [List.cons_append, List.reverse_cons, List.append_assoc, List.cons.injEq] at hw
          have hlast := getLast_append_singleton_eq (by
            simpa [List.append_assoc] using hw.2 :
            (xs ++ [TMSym.sep] ++ midW ++ [TMSym.sep] ++ xs.reverse) ++ [x] = _ ++ [y'])
          exact hxy (hw.1.symm.trans hlast)
    · rcases hcase with ⟨_, h0⟩ | ⟨_, _, _, h0⟩ <;>
      · rcases cfgDeriv_linear_out_inv (u := [x']) (v := [TMSym.sep]) h0 with ⟨_, hw, _⟩
        have hlast := getLast_append_singleton_eq (by
          simpa [List.reverse_cons, List.append_assoc] using hw :
          (x :: xs ++ [TMSym.sep] ++ midW ++ [TMSym.sep] ++ xs.reverse) ++ [x] =
            ([x'] ++ _) ++ [TMSym.sep])
        rw [hlast] at hx; simp at hx
    · rcases hcase with ⟨_, h0⟩ | ⟨_, _, _, h0⟩ <;>
      · rcases cfgDeriv_linear_out_inv (u := [TMSym.sep]) (v := [y']) h0 with ⟨_, hw, _⟩
        simp only [List.cons_append, List.cons.injEq] at hw
        rw [hw.1] at hx; simp at hx

/-- Master soundness of `tm0SemCFG M l` on valid-format words with `Bs[0] = tmInitCfgWord l`. -/
theorem tm0SemCFG_deriv_sound (M : TM0.Machine Γ Λ) (l : List Γ)
    {Bs Ds : List (List (TMSym Γ Λ))} {k : ℕ}
    (hBs_ne : Bs ≠ []) (hDs_ne : Ds ≠ [])
    (hBval : ∀ B ∈ Bs, TMIsValidNonHaltingBlock M B)
    (hDval : ∀ D ∈ Ds, D ≠ [] ∧ ∀ y ∈ D, tmIsBodySym y = true)
    (hB0 : Bs[0]'(List.length_pos_of_ne_nil hBs_ne) = tmInitCfgWord l)
    (hd : CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl .start)]
      ((tmJoinSep Bs ++ [TMSym.mid] ++ (tmJoinSep Ds).reverse).map .terminal) k) :
    (∃ (i : ℕ) (hiB : i < Bs.length) (hiD : i < Ds.length),
      Ds[i]'hiD ≠ tmStepWord M (Bs[i]'hiB) ∧
      ((Ds.take i).flatMap fun D ↦ TMSym.sep :: D).length ≤ k) ∨
    (∃ (i : ℕ) (hiB : i + 1 < Bs.length) (hiD : i < Ds.length), Bs[i + 1]'hiB ≠ Ds[i]'hiD) ∨
    Bs.length ≠ Ds.length := by
  have hBbody : ∀ B ∈ Bs, B ≠ [] ∧ ∀ x ∈ B, tmIsBodySym x = true := by
    intro B hB
    rcases hBval B hB with ⟨L, R, q, a, rfl, _⟩
    refine ⟨by simp, fun x hx ↦ ?_⟩
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx
    rcases hx with (⟨_, _, rfl⟩ | rfl) | ⟨_, _, rfl⟩ <;> rfl
  rcases cfgDeriv_nonterminal_inv hd with ⟨⟨lhs, rhs⟩, hr, hlin, hcase⟩
  dsimp only at hlin; subst hlin
  have hStart : rhs = [.nonterminal (.inl (.fmt .start))] ∨
      rhs = [.nonterminal (.inl .skipStep)] ∨
      rhs = [.nonterminal (.inl .skipCopy0)] ∨
      rhs = [.nonterminal (.inl .skipCount)] ∨
      rhs = [.nonterminal (.inr ⟨0, by simp⟩)] := by
    rcases mem_tm0SemCFG_split M l hr with ⟨A', rhs', hEq, hcases⟩
    rcases ContextFreeRule.mk.inj hEq with ⟨hAe, hrhs_eq⟩
    have hA' : A' = .inl .start := hAe.symm; subst hA'
    rcases hcases with h0 | h1 | h2 | h3 | hp
    · simp only [tmConstRulesBase_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_flatMap, ContextFreeRule.mk.injEq, Sum.inl.injEq, true_and,
        reduceCtorEq, false_and, and_false, exists_false, false_or] at h0
      rcases h0 with (hrhs | hrhs | hrhs | hrhs) | ⟨_, _, h⟩
      · exact Or.inl (hrhs_eq.trans hrhs)
      · exact Or.inr (Or.inl (hrhs_eq.trans hrhs))
      · exact Or.inr (Or.inr (Or.inl (hrhs_eq.trans hrhs)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hrhs_eq.trans hrhs))))
      · split_ifs at h
        · cases Sum.inl.inj (congrArg ContextFreeRule.input (List.mem_singleton.mp h))
        · cases h
    · exact absurd h1 (tmNotMem_step_of (by simp) (by simp) (by simp) (by simp)
        (fun _ _ ↦ by simp) (fun _ ↦ by simp) (by simp))
    · exact absurd h2 (tmNotMem_copy_of (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp))
    · exact absurd h3 (tmNotMem_count_of (by simp) (by simp) (by simp) (by simp))
    · simp only [tmInitPrefSemRules_eq, List.mem_cons, List.mem_flatMap, ContextFreeRule.mk.injEq,
        reduceCtorEq, false_and, false_or] at hp
      rcases hp with ⟨_, hrhs⟩ | ⟨_, _, _, _, h⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (hrhs_eq.trans hrhs))))
      · split_ifs at h
        · cases congrArg ContextFreeRule.input (List.mem_singleton.mp h)
        · cases congrArg ContextFreeRule.input (List.mem_singleton.mp h)
        · cases h
  have hreg_u : ∀ Y : (tm0SemCFG M l).NT,
      IsRegularRule (⟨.inl .start, [.nonterminal Y]⟩ :
        ContextFreeRule (TMSym Γ Λ) (tm0SemCFG M l).NT) :=
    fun Y ↦ (isRegularRule_iff _).mpr (Or.inr ⟨[], Y, rfl⟩)
  rcases hStart with rfl | rfl | rfl | rfl | rfl
  · -- Branch 0a: format DFA
    rcases hcase with ⟨_, h0⟩ | ⟨hnr, _⟩
    · exact absurd (tmFmtEval_valid_word M hBs_ne hDs_ne hBval hDval)
        (tmFmt_deriv_sound M l _ .start k h0)
    · exact absurd (hreg_u _) hnr
  · -- Branch 1: `skipStep` → `cmpStart`
    rcases hcase with ⟨_, h0⟩ | ⟨hnr, _⟩
    swap; · exact absurd (hreg_u _) hnr
    have hPeel := tmSkipBlocks_peel M l .skipStep .skipStepL .skipStepR .cmpStart
      (fun rhs hr' ↦ by
        rcases mem_tm0SemCFG_onlyStep M l (Or.inl rfl) hr' with ⟨rhs', hEq, h1⟩
        have hrhs_eq := (ContextFreeRule.mk.inj hEq).2
        simp only [tmConstRulesStep_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, List.mem_flatMap, ContextFreeRule.mk.injEq, Sum.inl.injEq, true_and,
          reduceCtorEq, false_and, and_false, exists_false, false_or] at h1
        rcases h1 with ((((hrhs | hrhs) | ⟨_, _, _, _, h⟩) |
          ⟨_, _, _, _, (⟨_, _, _, _, h⟩ | ⟨_, _, h⟩)⟩) | ⟨_, _, _, _, h⟩)
        · exact Or.inl (hrhs_eq.trans hrhs)
        · exact Or.inr (hrhs_eq.trans hrhs)
        all_goals split_ifs at h <;> cases congrArg ContextFreeRule.input h |> Sum.inl.inj)
      (fun rhs hr' ↦ by
        rcases mem_tm0SemCFG_onlyStep M l (Or.inr (Or.inl rfl)) hr' with ⟨rhs', hEq, h1⟩
        have hrhs_eq := (ContextFreeRule.mk.inj hEq).2
        simp only [tmConstRulesStep_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, List.mem_flatMap, ContextFreeRule.mk.injEq, Sum.inl.injEq,
          reduceCtorEq, false_and, and_false, exists_false, false_or, List.mem_filter,
          Finset.mem_toList, Finset.mem_univ, true_and] at h1
        rcases h1 with (((hrhs | ⟨x, hx, hrhs⟩) | ⟨_, _, _, _, h⟩) |
          ⟨_, _, _, _, (⟨_, _, _, _, h⟩ | ⟨_, _, h⟩)⟩) | ⟨_, _, _, _, h⟩
        · exact Or.inl (hrhs_eq.trans hrhs)
        · exact Or.inr ⟨x, hx, hrhs_eq.trans hrhs.symm⟩
        all_goals split_ifs at h <;> cases congrArg ContextFreeRule.input h |> Sum.inl.inj)
      (fun rhs hr' ↦ by
        rcases mem_tm0SemCFG_onlyStep M l (Or.inr (Or.inr (Or.inl rfl))) hr' with ⟨rhs', hEq, h1⟩
        have hrhs_eq := (ContextFreeRule.mk.inj hEq).2
        simp only [tmConstRulesStep_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, List.mem_flatMap, ContextFreeRule.mk.injEq, Sum.inl.injEq,
          reduceCtorEq, false_and, and_false, exists_false, false_or, List.mem_filter,
          Finset.mem_toList, Finset.mem_univ, true_and] at h1
        rcases h1 with (((hrhs | ⟨y, hy, hrhs⟩) | ⟨_, _, _, _, h⟩) |
          ⟨_, _, _, _, (⟨_, _, _, _, h⟩ | ⟨_, _, h⟩)⟩) | ⟨_, _, _, _, h⟩
        · exact Or.inl (hrhs_eq.trans hrhs)
        · exact Or.inr ⟨y, hy, hrhs_eq.trans hrhs.symm⟩
        all_goals split_ifs at h <;> cases congrArg ContextFreeRule.input h |> Sum.inl.inj)
      Bs Ds k hBbody hDval h0
    rcases hPeel with ⟨r, k', hrB, hrD, hcost, hC⟩
    have hCmpBody : ∀ {w : List (TMSym Γ Λ)} {k₀ : ℕ},
        CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl .cmpStart)] (w.map .terminal) k₀ →
        ∃ x y m, tmIsBodySym x = true ∧ tmIsBodySym y = true ∧ w = x :: m ++ [y] := by
      intro w k₀ hc0
      rcases cfgDeriv_nonterminal_inv hc0 with ⟨⟨lhs₂, rhs₂⟩, hr₂, hlin₂, hcase₂⟩
      dsimp only at hlin₂; subst hlin₂
      rcases mem_tm0SemCFG_onlyStep M l (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hr₂ with
        ⟨rhs', hEq, h1⟩
      have hrhs_eq := (ContextFreeRule.mk.inj hEq).2
      simp only [tmConstRulesStep_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_flatMap, ContextFreeRule.mk.injEq, Sum.inl.injEq,
        reduceCtorEq, false_and, and_false, exists_false, false_or, List.mem_filter,
        Finset.mem_toList, Finset.mem_univ, true_and] at h1
      rcases h1 with ((⟨x, hx, y, hy, h⟩ | ⟨_, _, _, _, (⟨_, _, _, _, h⟩ | ⟨_, _, h⟩)⟩) |
        ⟨_, _, _, _, h⟩)
      · split_ifs at h <;>
        · rcases ContextFreeRule.mk.inj h with ⟨_, hrhs⟩
          have hrhs' : rhs₂ = _ := hrhs_eq.trans hrhs.symm
          subst hrhs'
          rcases hcase₂ with ⟨_, h'⟩ | ⟨_, _, _, h'⟩ <;>
          · rcases cfgDeriv_linear_out_inv (u := [x]) (v := [y]) h' with ⟨m, hw, _⟩
            exact ⟨x, y, m, hx, hy, by simpa using hw⟩
      all_goals split_ifs at h <;> cases congrArg ContextFreeRule.input h |> Sum.inl.inj
    cases hBd : Bs.drop r with
    | nil =>
      exfalso
      rcases hCmpBody hC with ⟨x, _, _, hx, _, hw⟩
      rw [hBd] at hw; simp only [List.flatMap_nil, List.nil_append, List.cons_append,
        List.cons.injEq] at hw
      rw [← hw.1] at hx; simp at hx
    | cons B Bs' =>
      cases hDd : Ds.drop r with
      | nil =>
        exfalso
        rcases hCmpBody hC with ⟨_, y, _, _, hy, hw⟩
        rw [hDd] at hw
        have hlast := getLast_append_singleton_eq (by
          simpa [List.append_assoc] using hw :
          ((Bs.drop r).flatMap fun B ↦ B ++ [TMSym.sep]) ++ [TMSym.mid] = (_ :: _) ++ [y])
        rw [← hlast] at hy; simp at hy
      | cons D Ds' =>
        have hrB_lt : r < Bs.length := by
          by_contra h; rw [List.drop_eq_nil_of_le (by omega)] at hBd; cases hBd
        have hrD_lt : r < Ds.length := by
          by_contra h; rw [List.drop_eq_nil_of_le (by omega)] at hDd; cases hDd
        have hB_eq : B = Bs[r]'hrB_lt := by
          have := List.cons_getElem_drop_succ (h := hrB_lt); rw [hBd] at this
          exact (List.cons.inj this).1.symm
        have hD_eq : D = Ds[r]'hrD_lt := by
          have := List.cons_getElem_drop_succ (h := hrD_lt); rw [hDd] at this
          exact (List.cons.inj this).1.symm
        rw [hBd, hDd] at hC
        let midW := (Bs'.flatMap fun E ↦ E ++ [TMSym.sep]) ++ [TMSym.mid] ++
          (Ds'.flatMap fun E ↦ E ++ [TMSym.sep]).reverse
        have hC' : CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl .cmpStart)]
            ((B ++ [TMSym.sep] ++ midW ++ [TMSym.sep] ++ D.reverse).map .terminal) k' :=
          by simpa [midW, List.flatMap_cons, List.reverse_append, List.reverse_cons,
            List.append_assoc] using hC
        have hne := tmCmpStart_sound M l (hBbody _ (hB_eq ▸ List.getElem_mem hrB_lt)).2
          (hDval _ (hD_eq ▸ List.getElem_mem hrD_lt)).2 hC'
        exact Or.inl ⟨r, hrB_lt, hrD_lt, by rwa [← hB_eq, ← hD_eq], by omega⟩
  · -- Branch 2: `skipCopy0` → `skipCopy` → `eqCmp`
    rcases hcase with ⟨_, h0⟩ | ⟨hnr, _⟩
    swap; · exact absurd (hreg_u _) hnr
    cases Bs with
    | nil => exact absurd rfl hBs_ne
    | cons B₀ Bs' =>
      rcases cfgDeriv_nonterminal_inv h0 with ⟨⟨lhs₂, rhs₂⟩, hr₂, hlin₂, hcase₂⟩
      dsimp only at hlin₂; subst hlin₂
      have hr2_eq : rhs₂ = [.terminal .sep, .nonterminal (.inl .skipCopy0L)] := by
        rcases mem_tm0SemCFG_onlyCopy M l (Or.inl rfl) hr₂ with ⟨rhs', hEq, h2⟩
        have hrhs_eq := (ContextFreeRule.mk.inj hEq).2
        simp only [tmConstRulesCopy_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, List.mem_flatMap, ContextFreeRule.mk.injEq, Sum.inl.injEq, true_and,
          reduceCtorEq, false_and, and_false, exists_false] at h2
        rcases h2 with hrhs | ⟨_, _, _, _, h⟩
        · exact hrhs_eq.trans hrhs
        · split_ifs at h <;> cases congrArg ContextFreeRule.input h |> Sum.inl.inj
      subst hr2_eq
      have h0' : ∃ k₀, CFGDeriv (tm0SemCFG M l) [.terminal .sep, .nonterminal (.inl .skipCopy0L)]
          ((tmJoinSep (B₀ :: Bs') ++ [TMSym.mid] ++ (tmJoinSep Ds).reverse).map .terminal) k₀ := by
        rcases hcase₂ with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> exact ⟨_, h⟩
      rcases h0' with ⟨k₀, h0'⟩
      rcases cfgDeriv_linear_out_inv (u := [TMSym.sep]) (v := []) h0' with ⟨m, hmEq, hL0⟩
      have hL0rules : ∀ rhs, ⟨.inl .skipCopy0L, rhs⟩ ∈ (tm0SemCFG M l).rules →
          rhs = [.nonterminal (.inl .skipCopy)] ∨
          ∃ x, tmIsBodySym x = true ∧ rhs = [.terminal x, .nonterminal (.inl .skipCopy0L)] := by
        intro rhs hr'
        rcases mem_tm0SemCFG_onlyCopy M l (Or.inr (Or.inl rfl)) hr' with ⟨rhs', hEq, h2⟩
        have hrhs_eq := (ContextFreeRule.mk.inj hEq).2
        simp only [tmConstRulesCopy_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, List.mem_flatMap, ContextFreeRule.mk.injEq, Sum.inl.injEq,
          reduceCtorEq, false_and, and_false, exists_false, false_or, List.mem_filter,
          Finset.mem_toList, Finset.mem_univ, true_and] at h2
        rcases h2 with (hrhs | ⟨x, hx, hrhs⟩) | ⟨_, _, _, _, h⟩
        · exact Or.inl (hrhs_eq.trans hrhs)
        · exact Or.inr ⟨x, hx, hrhs_eq.trans hrhs.symm⟩
        · split_ifs at h <;> cases congrArg ContextFreeRule.input h |> Sum.inl.inj
      have hCopyRules : ∀ rhs, ⟨.inl .skipCopy, rhs⟩ ∈ (tm0SemCFG M l).rules →
          rhs = [.terminal .sep, .nonterminal (.inl .skipCopyL), .terminal .sep] ∨
          rhs = [.terminal .sep, .nonterminal (.inl .eqCmp), .terminal .sep] := by
        intro rhs hr'
        rcases mem_tm0SemCFG_onlyCopy M l (Or.inr (Or.inr (Or.inl rfl))) hr' with ⟨rhs', hEq, h2⟩
        have hrhs_eq := (ContextFreeRule.mk.inj hEq).2
        simp only [tmConstRulesCopy_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, List.mem_flatMap, ContextFreeRule.mk.injEq, Sum.inl.injEq, true_and,
          reduceCtorEq, false_and, and_false, exists_false, false_or] at h2
        rcases h2 with (hrhs | hrhs) | ⟨_, _, _, _, h⟩
        · exact Or.inl (hrhs_eq.trans hrhs)
        · exact Or.inr (hrhs_eq.trans hrhs)
        · split_ifs at h <;> cases congrArg ContextFreeRule.input h |> Sum.inl.inj
      rcases tmSkipL_inv M l .skipCopy0L .skipCopy hL0rules m k₀ hL0 with ⟨u, w', hu, rfl, hSC⟩
      have hw'_sep : ∃ r, w' = TMSym.sep :: r := by
        rcases cfgDeriv_nonterminal_inv hSC with ⟨⟨lhs₃, rhs₃⟩, hr₃, hlin₃, hcase₃⟩
        dsimp only at hlin₃; subst hlin₃
        rcases hCopyRules rhs₃ hr₃ with rfl | rfl <;>
        · rcases hcase₃ with ⟨_, h1⟩ | ⟨_, _, _, h1⟩ <;>
          · rcases cfgDeriv_linear_out_inv (u := [TMSym.sep]) (v := [TMSym.sep]) h1 with
              ⟨mid, hw, _⟩
            exact ⟨mid ++ [TMSym.sep], by simpa using hw⟩
      rcases hw'_sep with ⟨r, rfl⟩
      have hm : u ++ TMSym.sep :: r = B₀ ++ TMSym.sep :: ((Bs'.flatMap fun E ↦ E ++ [TMSym.sep]) ++
          [TMSym.mid] ++ (tmJoinSep Ds).reverse) := by
        simp only [tmJoinSep_cons, tmJoinSep_eq_sep_cons Bs',
          List.cons_append, List.append_nil, List.cons.injEq, true_and] at hmEq
        simpa [List.append_assoc] using hmEq.symm
      rcases tmSplit_body_sep hu (hBbody B₀ (by simp)).2 hm with ⟨rfl, hr_eq⟩
      have hw_eq : TMSym.sep :: r = tmJoinSep Bs' ++ [TMSym.mid] ++ (tmJoinSep Ds).reverse := by
        rw [hr_eq, tmJoinSep_eq_sep_cons Bs']; simp [List.append_assoc]
      rw [hw_eq] at hSC
      have hPeel := tmSkipBlocks_peel M l .skipCopy .skipCopyL .skipCopyR .eqCmp hCopyRules
        (fun rhs hr' ↦ by
          rcases mem_tm0SemCFG_onlyCopy M l (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hr' with
            ⟨rhs', hEq, h2⟩
          have hrhs_eq := (ContextFreeRule.mk.inj hEq).2
          simp only [tmConstRulesCopy_eq, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, List.mem_map, List.mem_flatMap, ContextFreeRule.mk.injEq, Sum.inl.injEq,
            reduceCtorEq, false_and, and_false, exists_false, false_or, List.mem_filter,
            Finset.mem_toList, Finset.mem_univ, true_and] at h2
          rcases h2 with (hrhs | ⟨x, hx, hrhs⟩) | ⟨_, _, _, _, h⟩
          · exact Or.inl (hrhs_eq.trans hrhs)
          · exact Or.inr ⟨x, hx, hrhs_eq.trans hrhs.symm⟩
          · split_ifs at h <;> cases congrArg ContextFreeRule.input h |> Sum.inl.inj)
        (fun rhs hr' ↦ by
          rcases mem_tm0SemCFG_onlyCopy M l (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hr'
            with ⟨rhs', hEq, h2⟩
          have hrhs_eq := (ContextFreeRule.mk.inj hEq).2
          simp only [tmConstRulesCopy_eq, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, List.mem_map, List.mem_flatMap, ContextFreeRule.mk.injEq, Sum.inl.injEq,
            reduceCtorEq, false_and, and_false, exists_false, false_or, List.mem_filter,
            Finset.mem_toList, Finset.mem_univ, true_and] at h2
          rcases h2 with (hrhs | ⟨y, hy, hrhs⟩) | ⟨_, _, _, _, h⟩
          · exact Or.inl (hrhs_eq.trans hrhs)
          · exact Or.inr ⟨y, hy, hrhs_eq.trans hrhs.symm⟩
          · split_ifs at h <;> cases congrArg ContextFreeRule.input h |> Sum.inl.inj)
        Bs' Ds k₀ (fun x hx ↦ hBbody x (by simp [hx])) hDval hSC
      rcases hPeel with ⟨i, k', _, _, _, hE⟩
      have hEqEnds : ∀ {w : List (TMSym Γ Λ)} {k₀ : ℕ},
          CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl .eqCmp)] (w.map .terminal) k₀ →
          ∃ x y m, x ≠ .mid ∧ y ≠ .mid ∧ w = x :: m ++ [y] := by
        intro w k₀ he0
        rcases cfgDeriv_nonterminal_inv he0 with ⟨⟨_, rhs₃⟩, hr₃, hlin₃, hcase₃⟩
        dsimp only at hlin₃; subst hlin₃
        rcases tmEqCmp_rules M l rhs₃ hr₃ with ⟨x, y, hx, hy, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
        · split_ifs at hcase₃ <;>
          · rcases hcase₃ with ⟨_, h1⟩ | ⟨_, _, _, h1⟩ <;>
            · rcases cfgDeriv_linear_out_inv (u := [x]) (v := [y]) h1 with ⟨m, hw, _⟩
              exact ⟨x, y, m, fun h ↦ by simp [h] at hx,
                fun h ↦ by simp [h] at hy, by simpa using hw⟩
        · rcases hcase₃ with ⟨_, h1⟩ | ⟨_, _, _, h1⟩ <;>
          · rcases cfgDeriv_linear_out_inv (u := [x]) (v := [TMSym.sep]) h1 with ⟨m, hw, _⟩
            exact ⟨x, .sep, m, fun h ↦ by simp [h] at hx, by simp, by simpa using hw⟩
        · rcases hcase₃ with ⟨_, h1⟩ | ⟨_, _, _, h1⟩ <;>
          · rcases cfgDeriv_linear_out_inv (u := [TMSym.sep]) (v := [y]) h1 with ⟨m, hw, _⟩
            exact ⟨.sep, y, m, by simp, fun h ↦ by simp [h] at hy, by simpa using hw⟩
      cases hBd : Bs'.drop i with
      | nil =>
        exfalso
        rcases hEqEnds hE with ⟨x, _, _, hx, _, hw⟩
        rw [hBd] at hw
        simp only [List.flatMap_nil, List.nil_append, List.cons_append, List.cons.injEq] at hw
        exact hx hw.1.symm
      | cons B Bs'' =>
        cases hDd : Ds.drop i with
        | nil =>
          exfalso
          rcases hEqEnds hE with ⟨_, y, _, _, hy, hw⟩
          rw [hDd] at hw
          have hlast := getLast_append_singleton_eq (by
            simpa [List.append_assoc] using hw :
            ((Bs'.drop i).flatMap fun E ↦ E ++ [TMSym.sep]) ++ [TMSym.mid] = (_ :: _) ++ [y])
          exact hy hlast.symm
        | cons D Ds'' =>
          have hiB' : i < Bs'.length := by
            by_contra h; rw [List.drop_eq_nil_of_le (by omega)] at hBd; cases hBd
          have hiD : i < Ds.length := by
            by_contra h; rw [List.drop_eq_nil_of_le (by omega)] at hDd; cases hDd
          have hB_eq : B = Bs'[i]'hiB' := by
            have := List.cons_getElem_drop_succ (h := hiB'); rw [hBd] at this
            exact (List.cons.inj this).1.symm
          have hD_eq : D = Ds[i]'hiD := by
            have := List.cons_getElem_drop_succ (h := hiD); rw [hDd] at this
            exact (List.cons.inj this).1.symm
          rw [hBd, hDd] at hE
          let midW := (Bs''.flatMap fun E ↦ E ++ [TMSym.sep]) ++ [TMSym.mid] ++
            (Ds''.flatMap fun E ↦ E ++ [TMSym.sep]).reverse
          have hE' : CFGDeriv (tm0SemCFG M l) [.nonterminal (.inl .eqCmp)]
              ((B ++ [TMSym.sep] ++ midW ++ [TMSym.sep] ++ D.reverse).map .terminal) k' :=
            by simpa [midW, List.flatMap_cons, List.reverse_append, List.reverse_cons,
              List.append_assoc] using hE
          have hne := tmEqCmp_sound M l B D _ k'
            (hBbody _ (by simp [hB_eq])).2 (hDval _ (hD_eq ▸ List.getElem_mem hiD)).2 hE'
          exact Or.inr (Or.inl ⟨i, by simp; omega, hiD, by simpa [← hB_eq, ← hD_eq] using hne⟩)
  · -- Branch 3: `skipCount` → `countCheck`
    rcases hcase with ⟨_, h0⟩ | ⟨hnr, _⟩
    swap; · exact absurd (hreg_u _) hnr
    have hPeel := tmSkipBlocks_peel M l .skipCount .skipCountL .skipCountR .countCheck
      (fun rhs hr' ↦ by
        rcases mem_tm0SemCFG_onlyCount M l (Or.inl rfl) hr' with ⟨rhs', hEq, h3⟩
        have hrhs_eq := (ContextFreeRule.mk.inj hEq).2
        simp only [tmConstRulesCount_eq, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, List.mem_map, ContextFreeRule.mk.injEq, Sum.inl.injEq, true_and,
          reduceCtorEq, false_and, and_false, exists_false] at h3
        rcases h3 with hrhs | hrhs
        · exact Or.inl (hrhs_eq.trans hrhs)
        · exact Or.inr (hrhs_eq.trans hrhs))
      (fun rhs hr' ↦ by
        rcases mem_tm0SemCFG_onlyCount M l (Or.inr (Or.inl rfl)) hr' with ⟨rhs', hEq, h3⟩
        have hrhs_eq := (ContextFreeRule.mk.inj hEq).2
        simp only [tmConstRulesCount_eq, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, List.mem_map, ContextFreeRule.mk.injEq, Sum.inl.injEq,
          reduceCtorEq, false_and, and_false, exists_false, false_or, List.mem_filter,
          Finset.mem_toList, Finset.mem_univ, true_and] at h3
        rcases h3 with hrhs | ⟨x, hx, hrhs⟩
        · exact Or.inl (hrhs_eq.trans hrhs)
        · exact Or.inr ⟨x, hx, hrhs_eq.trans hrhs.symm⟩)
      (fun rhs hr' ↦ by
        rcases mem_tm0SemCFG_onlyCount M l (Or.inr (Or.inr (Or.inl rfl))) hr' with ⟨rhs', hEq, h3⟩
        have hrhs_eq := (ContextFreeRule.mk.inj hEq).2
        simp only [tmConstRulesCount_eq, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, List.mem_map, ContextFreeRule.mk.injEq, Sum.inl.injEq,
          reduceCtorEq, false_and, and_false, exists_false, false_or, List.mem_filter,
          Finset.mem_toList, Finset.mem_univ, true_and] at h3
        rcases h3 with hrhs | ⟨y, hy, hrhs⟩
        · exact Or.inl (hrhs_eq.trans hrhs)
        · exact Or.inr ⟨y, hy, hrhs_eq.trans hrhs.symm⟩)
      Bs Ds k hBbody hDval h0
    rcases hPeel with ⟨r, k', hrB, hrD, _, hcc⟩
    rcases cfgDeriv_nonterminal_inv hcc with ⟨⟨lhs₂, rhs₂⟩, hr₂, hlin₂, hcase₂⟩
    dsimp only at hlin₂; subst hlin₂
    have hccR : (∃ y, tmIsBodySym y = true ∧
          rhs₂ = [.terminal .mid, .nonterminal (.inl .univ), .terminal y]) ∨
        (∃ x, tmIsBodySym x = true ∧
          rhs₂ = [.terminal x, .nonterminal (.inl .univ), .terminal .mid]) := by
      rcases mem_tm0SemCFG_onlyCount M l (Or.inr (Or.inr (Or.inr rfl))) hr₂ with ⟨rhs', hEq, h3⟩
      have hrhs_eq := (ContextFreeRule.mk.inj hEq).2
      simp only [tmConstRulesCount_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, ContextFreeRule.mk.injEq, Sum.inl.injEq, reduceCtorEq,
        false_and, and_false, exists_false, false_or, List.mem_filter, Finset.mem_toList,
        Finset.mem_univ, true_and] at h3
      rcases h3 with ⟨y, hy, hrhs⟩ | ⟨x, hx, hrhs⟩
      · exact Or.inl ⟨y, hy, hrhs_eq.trans hrhs.symm⟩
      · exact Or.inr ⟨x, hx, hrhs_eq.trans hrhs.symm⟩
    right; right
    rcases hccR with ⟨y, hy, rfl⟩ | ⟨x, hx, rfl⟩
    · have h0' : ∃ k₀, CFGDeriv (tm0SemCFG M l)
          [.terminal .mid, .nonterminal (.inl .univ), .terminal y]
          ((((Bs.drop r).flatMap fun B ↦ B ++ [TMSym.sep]) ++ [TMSym.mid] ++
            ((Ds.drop r).flatMap fun D ↦ D ++ [TMSym.sep]).reverse).map .terminal) k₀ := by
        rcases hcase₂ with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> exact ⟨_, h⟩
      rcases h0' with ⟨_, h0'⟩
      rcases cfgDeriv_linear_out_inv (u := [TMSym.mid]) (v := [y]) h0' with ⟨_, hw, _⟩
      have hB0d : Bs.drop r = [] := by
        cases hBd : Bs.drop r with
        | nil => rfl
        | cons B _ =>
          have hBm := List.mem_of_mem_drop (hBd ▸ List.mem_cons_self)
          cases hB : B with
          | nil => exact absurd hB (hBbody B hBm).1
          | cons b _ =>
            rw [hBd, hB] at hw
            simp only [List.flatMap_cons, List.cons_append, List.cons.injEq] at hw
            have hb := (hBbody B hBm).2 b (by simp [hB])
            rw [hw.1] at hb; simp at hb
      have hDne : Ds.drop r ≠ [] := by
        intro hDd; rw [hB0d, hDd] at hw; simp at hw
      have hBlen : Bs.length ≤ r := List.drop_eq_nil_iff.mp hB0d
      have hDlen : r < Ds.length := by
        by_contra h; exact hDne (List.drop_eq_nil_of_le (by omega))
      omega
    · have h0' : ∃ k₀, CFGDeriv (tm0SemCFG M l)
          [.terminal x, .nonterminal (.inl .univ), .terminal .mid]
          ((((Bs.drop r).flatMap fun B ↦ B ++ [TMSym.sep]) ++ [TMSym.mid] ++
            ((Ds.drop r).flatMap fun D ↦ D ++ [TMSym.sep]).reverse).map .terminal) k₀ := by
        rcases hcase₂ with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> exact ⟨_, h⟩
      rcases h0' with ⟨_, h0'⟩
      rcases cfgDeriv_linear_out_inv (u := [x]) (v := [TMSym.mid]) h0' with ⟨_, hw, _⟩
      have hBne : Bs.drop r ≠ [] := by
        intro hBd; rw [hBd] at hw
        simp only [List.flatMap_nil, List.nil_append, List.cons_append, List.cons.injEq] at hw
        rw [← hw.1] at hx; simp at hx
      have hD0d : Ds.drop r = [] := by
        cases hDd : Ds.drop r with
        | nil => rfl
        | cons D Ds'' =>
          have hDm := List.mem_of_mem_drop (hDd ▸ List.mem_cons_self)
          cases hD : D with
          | nil => exact absurd hD (hDval D hDm).1
          | cons d ds =>
            rw [hDd, hD] at hw
            have hlast := getLast_append_singleton_eq (by
              simpa [List.flatMap_cons, List.reverse_append, List.reverse_cons,
                List.append_assoc] using hw :
              (((Bs.drop r).flatMap fun B ↦ B ++ [TMSym.sep]) ++ [TMSym.mid] ++
                (Ds''.flatMap fun D ↦ D ++ [TMSym.sep]).reverse ++ [TMSym.sep] ++ ds.reverse) ++
                [d] = ([x] ++ _) ++ [TMSym.mid])
            have hd' := (hDval D hDm).2 d (by simp [hD])
            rw [hlast] at hd'; simp at hd'
      have hDlen : Ds.length ≤ r := List.drop_eq_nil_iff.mp hD0d
      have hBlen : r < Bs.length := by
        by_contra h; exact hBne (List.drop_eq_nil_of_le (by omega))
      omega
  · -- Branch 0b: initial prefix mismatch
    rcases hcase with ⟨_, h0⟩ | ⟨hnr, _⟩
    · exfalso
      apply tmInitPref_deriv_sound M l _ ⟨0, by simp⟩ k h0
      cases Bs with
      | nil => exact absurd rfl hBs_ne
      | cons B₀ Bs' =>
        simp only [List.getElem_cons_zero] at hB0
        rw [List.drop_zero, tmJoinSep_cons, tmJoinSep_eq_sep_cons Bs', hB0]
        exact ⟨(Bs'.flatMap fun E ↦ E ++ [TMSym.sep]) ++ [TMSym.mid] ++ (tmJoinSep Ds).reverse,
          by simp [List.append_assoc]⟩
    · exact absurd (hreg_u _) hnr

end TM0Sound

end Papers.arxiv_2309_02749
