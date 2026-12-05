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

public import Papers.arxiv_2309_02749.CFGCore

/-!
# Section 3 (Part 3): Quasi Normal Form and Quasi Chomsky Normal Form

Formalization of Proposition `normal form` (`main.tex:199-201`) and the quasi Chomsky normal form
remark (`main.tex:203-209`) from Section 3 of Victor Mitrana and Mihaela Păun, *"On the Degree of
Extension of Some Models Defining Non-Regular Languages"* (`arXiv:2309.02749`).

## Main definitions

* `Papers.arxiv_2309_02749.qnfGrammar`: equivalent quasi normal form grammar of a proper CFG.
* `Papers.arxiv_2309_02749.qcnfGrammar`: binarized quasi Chomsky normal form grammar of a QNF CFG.

## Main results

* `exists_quasiNormalForm_dnreg_eq` (Proposition `normal form`, `main.tex:199-201`): every proper
  context-free grammar `G` has an equivalent QNF grammar `G'` with `dnreg_{G'}(n) = dnreg_G(n)`.
* `exists_quasiChomskyNormalForm_dnreg_bigO` (`main.tex:203-209`): every QNF grammar `G` has an
  equivalent QCNF grammar `G'` whose degree of non-regularity agrees with `dnreg_G` up to a
  positive constant factor.
-/

public section

namespace Papers.arxiv_2309_02749

/-! ### Private regular-rule decomposition and `flatMap` homomorphism helpers -/

private def nfTermPrefix {T N : Type*} : List (Symbol T N) → List T
  | .terminal a :: rest => a :: nfTermPrefix rest
  | _ => []

private def nfEndNT {T N : Type*} : List (Symbol T N) → Option N
  | [.nonterminal B] => some B
  | .terminal _ :: rest => nfEndNT rest
  | _ => none

private def nfOptTail {T N : Type*} : Option N → List (Symbol T N)
  | none => []
  | some B => [Symbol.nonterminal B]

private lemma nfTermPrefix_map_terminal {T N : Type*} (w : List T) :
    nfTermPrefix (N := N) (w.map Symbol.terminal) = w ∧
    nfEndNT (N := N) (w.map Symbol.terminal) = none := by
  induction w with
  | nil => simp [nfTermPrefix, nfEndNT]
  | cons a ws ih => simp [nfTermPrefix, nfEndNT, ih.1, ih.2]

private lemma nfTermPrefix_map_terminal_nt {T N : Type*} (w : List T) (B : N) :
    nfTermPrefix (w.map Symbol.terminal ++ [Symbol.nonterminal B]) = w ∧
    nfEndNT (w.map Symbol.terminal ++ [Symbol.nonterminal B]) = some B := by
  induction w with
  | nil => simp [nfTermPrefix, nfEndNT]
  | cons a ws ih => simp [nfTermPrefix, nfEndNT, ih.1, ih.2]

private lemma nfRegDecomp {T N : Type*} {r : ContextFreeRule T N} (h : IsRegularRule r) :
    r.output = (nfTermPrefix r.output).map Symbol.terminal ++ nfOptTail (nfEndNT r.output) := by
  rcases (isRegularRule_iff r).mp h with ⟨w, hw⟩ | ⟨w, B, hw⟩
  · rw [hw, (nfTermPrefix_map_terminal w).1, (nfTermPrefix_map_terminal w).2]; simp [nfOptTail]
  · rw [hw, (nfTermPrefix_map_terminal_nt w B).1, (nfTermPrefix_map_terminal_nt w B).2]; rfl

private lemma nfTermPrefix_pos_of_proper {T : Type*} {G : ContextFreeGrammar T} (hG : IsProper G)
    {r : ContextFreeRule T G.NT} (hr : r ∈ G.rules) (hreg : IsRegularRule r) :
    0 < (nfTermPrefix r.output).length := by
  have hdec := nfRegDecomp hreg
  cases h : nfTermPrefix r.output with
  | nil =>
    rw [h, List.map_nil, List.nil_append] at hdec
    cases hend : nfEndNT r.output with
    | none => rw [hend, nfOptTail] at hdec; exact absurd hdec (hG r hr).1
    | some B => rw [hend, nfOptTail] at hdec; exact absurd hdec ((hG r hr).2 B)
  | cons _ _ => simp

private lemma nonreg_length_ge_two {T N : Type*} {r : ContextFreeRule T N}
    (hnr : ¬ IsRegularRule r) : 2 ≤ r.output.length := by
  cases h : r.output with
  | nil => exact absurd ((isRegularRule_iff r).mpr (Or.inl ⟨[], h⟩)) hnr
  | cons s rest =>
    cases rest with
    | nil =>
      cases s with
      | terminal a => exact absurd ((isRegularRule_iff r).mpr (Or.inl ⟨[a], h⟩)) hnr
      | nonterminal B => exact absurd ((isRegularRule_iff r).mpr (Or.inr ⟨[], B, h⟩)) hnr
    | cons _ _ => simp

private lemma flatMap_map_terminal {T N₁ N₂ : Type*}
    (f : Symbol T N₁ → List (Symbol T N₂))
    (hf : ∀ a : T, f (.terminal a) = [.terminal a]) (w : List T) :
    (w.map Symbol.terminal).flatMap f = w.map Symbol.terminal := by
  induction w with
  | nil => rfl
  | cons a ws ih => simp only [List.map_cons, List.flatMap_cons, hf, List.singleton_append, ih]

private lemma cfgDeriv_flatMap_compat {T : Type*} {G₁ G₂ : ContextFreeGrammar T}
    (f : Symbol T G₁.NT → List (Symbol T G₂.NT))
    (hstep : ∀ r ∈ G₁.rules,
      (IsRegularRule r → CFGDeriv G₂ (f (.nonterminal r.input)) (r.output.flatMap f) 0) ∧
      (¬ IsRegularRule r → CFGDeriv G₂ (f (.nonterminal r.input)) (r.output.flatMap f) 1))
    {u v : List (Symbol T G₁.NT)} {k : ℕ} (hd : CFGDeriv G₁ u v k) :
    CFGDeriv G₂ (u.flatMap f) (v.flatMap f) k := by
  induction hd with
  | refl _ => exact CFGDeriv.refl _
  | @reg r u₁ v₁ w₁ k₁ hr hreg hrew _ ih =>
    rcases hrew.exists_parts with ⟨p, q, rfl, rfl⟩
    have h1 := ((hstep r hr).1 hreg).append_left (p.flatMap f)
    have h2 := h1.append_right (q.flatMap f)
    have h3 : CFGDeriv G₂ ((p ++ [Symbol.nonterminal r.input] ++ q).flatMap f)
        ((p ++ r.output ++ q).flatMap f) 0 := by
      simpa [List.flatMap_append, List.append_assoc] using h2
    simpa [Nat.zero_add] using h3.trans ih
  | @nonreg r u₁ v₁ w₁ k₁ hr hnr hrew _ ih =>
    rcases hrew.exists_parts with ⟨p, q, rfl, rfl⟩
    have h1 := ((hstep r hr).2 hnr).append_left (p.flatMap f)
    have h2 := h1.append_right (q.flatMap f)
    have h3 : CFGDeriv G₂ ((p ++ [Symbol.nonterminal r.input] ++ q).flatMap f)
        ((p ++ r.output ++ q).flatMap f) 1 := by
      simpa [List.flatMap_append, List.append_assoc] using h2
    simpa [Nat.add_comm 1 k₁] using h3.trans ih

private lemma cfgDeriv_flatMap_scaled {T : Type*} {G₁ G₂ : ContextFreeGrammar T}
    (R : ℕ) (f : Symbol T G₁.NT → List (Symbol T G₂.NT))
    (hstep : ∀ r ∈ G₁.rules,
      (IsRegularRule r → CFGDeriv G₂ (f (.nonterminal r.input)) (r.output.flatMap f) 0) ∧
      (¬ IsRegularRule r → ∃ c ≤ R,
        CFGDeriv G₂ (f (.nonterminal r.input)) (r.output.flatMap f) c))
    {u v : List (Symbol T G₁.NT)} {k : ℕ} (hd : CFGDeriv G₁ u v k) :
    ∃ k' ≤ R * k, CFGDeriv G₂ (u.flatMap f) (v.flatMap f) k' := by
  induction hd with
  | refl _ => exact ⟨0, by simp, CFGDeriv.refl _⟩
  | @reg r u₁ v₁ w₁ k₁ hr hreg hrew _ ih =>
    rcases ih with ⟨k', hk', hrest⟩
    rcases hrew.exists_parts with ⟨p, q, rfl, rfl⟩
    have h1 := ((hstep r hr).1 hreg).append_left (p.flatMap f)
    have h2 := h1.append_right (q.flatMap f)
    have h3 : CFGDeriv G₂ ((p ++ [Symbol.nonterminal r.input] ++ q).flatMap f)
        ((p ++ r.output ++ q).flatMap f) 0 := by
      simpa [List.flatMap_append, List.append_assoc] using h2
    exact ⟨k', hk', by simpa [Nat.zero_add] using h3.trans hrest⟩
  | @nonreg r u₁ v₁ w₁ k₁ hr hnr hrew _ ih =>
    rcases ih with ⟨k', hk', hrest⟩
    rcases hrew.exists_parts with ⟨p, q, rfl, rfl⟩
    rcases (hstep r hr).2 hnr with ⟨c, hc, hstep_c⟩
    have h1 := (hstep_c.append_left (p.flatMap f)).append_right (q.flatMap f)
    have h2 : CFGDeriv G₂ ((p ++ [Symbol.nonterminal r.input] ++ q).flatMap f)
        ((p ++ r.output ++ q).flatMap f) c := by
      simpa [List.flatMap_append, List.append_assoc] using h1
    refine ⟨c + k', ?_, h2.trans hrest⟩
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-! ### Part 1: Quasi normal form (`main.tex:199-201`) -/

/-- Nonterminal type for `qnfGrammar G`: original nonterminals, terminal-proxy indices, and
regular-rule chain positions. -/
abbrev QNFNT {T : Type*} (G : ContextFreeGrammar T) : Type := G.NT ⊕ ℕ ⊕ (ℕ × ℕ)

private noncomputable def qnfRulesList {T : Type*} (G : ContextFreeGrammar T) :
    List (ContextFreeRule T G.NT) :=
  G.rules.toList

private noncomputable def qnfTermsList {T : Type*} (G : ContextFreeGrammar T) : List T := by
  classical
  exact ((qnfRulesList G).flatMap fun r ↦
    r.output.filterMap fun s ↦ match s with
      | .terminal a => some a
      | .nonterminal _ => none).dedup

private lemma mem_qnfTermsList {T : Type*} {G : ContextFreeGrammar T}
    {r : ContextFreeRule T G.NT} (hr : r ∈ G.rules) {a : T}
    (ha : Symbol.terminal a ∈ r.output) : a ∈ qnfTermsList G := by
  classical
  simp only [qnfTermsList, List.mem_dedup, List.mem_flatMap, List.mem_filterMap, qnfRulesList,
    Finset.mem_toList]
  exact ⟨r, hr, Symbol.terminal a, ha, rfl⟩

private noncomputable def qnfChainRule {T : Type*} (G : ContextFreeGrammar T)
    (ri : ℕ) (r : ContextFreeRule T G.NT) (pos : ℕ) (hpos : pos < (nfTermPrefix r.output).length) :
    ContextFreeRule T (QNFNT G) :=
  let w := nfTermPrefix r.output
  let lhs : QNFNT G := if pos = 0 then .inl r.input else .inr (.inr (ri, pos))
  let rhs : List (Symbol T (QNFNT G)) :=
    if pos + 1 < w.length then
      [.terminal w[pos], .nonterminal (.inr (.inr (ri, pos + 1)))]
    else
      match nfEndNT r.output with
      | none => [.terminal w[pos]]
      | some B => [.terminal w[pos], .nonterminal (.inl B)]
  ⟨lhs, rhs⟩

private lemma isRegularRule_qnfChainRule {T : Type*} (G : ContextFreeGrammar T)
    (ri : ℕ) (r : ContextFreeRule T G.NT) (pos : ℕ) (hpos : pos < (nfTermPrefix r.output).length) :
    IsRegularRule (qnfChainRule G ri r pos hpos) := by
  unfold qnfChainRule; dsimp only
  by_cases hlt : pos + 1 < (nfTermPrefix r.output).length
  · simp only [hlt, ↓reduceIte]
    exact (isRegularRule_iff _).mpr (Or.inr ⟨[(nfTermPrefix r.output)[pos]], _, rfl⟩)
  · simp only [hlt, ↓reduceIte]
    cases nfEndNT r.output with
    | none => exact (isRegularRule_iff _).mpr (Or.inl ⟨[(nfTermPrefix r.output)[pos]], rfl⟩)
    | some B =>
      exact (isRegularRule_iff _).mpr (Or.inr ⟨[(nfTermPrefix r.output)[pos]], .inl B, rfl⟩)

private noncomputable def qnfNonregSym {T : Type*} (G : ContextFreeGrammar T) :
    Symbol T G.NT → QNFNT G
  | .nonterminal B => .inl B
  | .terminal a => by classical exact .inr (.inl ((qnfTermsList G).idxOf a))

/-- Rule finset for `qnfGrammar G`. -/
noncomputable def qnfRuleSet {T : Type*} (G : ContextFreeGrammar T) :
    Finset (ContextFreeRule T (QNFNT G)) := by
  classical
  let rulesL := qnfRulesList G
  let termsL := qnfTermsList G
  let regChains : List (ContextFreeRule T (QNFNT G)) :=
    (List.range rulesL.length).flatMap fun ri ↦
      if hri : ri < rulesL.length then
        let r := rulesL[ri]
        if IsRegularRule r then
          let w := nfTermPrefix r.output
          (List.range w.length).filterMap fun pos ↦
            if hpos : pos < w.length then some (qnfChainRule G ri r pos hpos) else none
        else
          [⟨.inl r.input, r.output.map fun s ↦ Symbol.nonterminal (qnfNonregSym G s)⟩]
      else []
  let termRules : List (ContextFreeRule T (QNFNT G)) :=
    (List.range termsL.length).filterMap fun j ↦
      if hj : j < termsL.length then some ⟨.inr (.inl j), [.terminal termsL[j]]⟩ else none
  exact (regChains ++ termRules).toFinset

/-- Equivalent quasi normal form grammar associated with a proper CFG `G` (`main.tex:199-201`). -/
noncomputable abbrev qnfGrammar {T : Type*} (G : ContextFreeGrammar T) :
    ContextFreeGrammar T where
  NT := QNFNT G
  initial := .inl G.initial
  rules := qnfRuleSet G

private lemma mem_qnfGrammar_rules_iff {T : Type*} (G : ContextFreeGrammar T)
    (r' : ContextFreeRule T (QNFNT G)) :
    r' ∈ (qnfGrammar G).rules ↔
      (∃ (ri : ℕ) (hri : ri < (qnfRulesList G).length),
        IsRegularRule (qnfRulesList G)[ri] ∧
        ∃ (pos : ℕ) (hpos : pos < (nfTermPrefix (qnfRulesList G)[ri].output).length),
          r' = qnfChainRule G ri (qnfRulesList G)[ri] pos hpos) ∨
      (∃ (ri : ℕ) (hri : ri < (qnfRulesList G).length),
        ¬ IsRegularRule (qnfRulesList G)[ri] ∧
        r' = ⟨.inl (qnfRulesList G)[ri].input,
          (qnfRulesList G)[ri].output.map fun s ↦ Symbol.nonterminal (qnfNonregSym G s)⟩) ∨
      (∃ (j : ℕ) (hj : j < (qnfTermsList G).length),
        r' = ⟨.inr (.inl j), [.terminal (qnfTermsList G)[j]]⟩) := by
  classical
  change r' ∈ qnfRuleSet G ↔ _
  unfold qnfRuleSet
  simp only [List.mem_toFinset, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_filterMap]
  constructor
  · rintro (⟨ri, hri, hmem⟩ | ⟨j, hj, hopt⟩)
    · simp only [hri, ↓reduceDIte] at hmem
      split_ifs at hmem with hreg
      · simp only [List.mem_filterMap, List.mem_range] at hmem
        rcases hmem with ⟨pos, hpos, heq⟩
        simp only [hpos, ↓reduceDIte, Option.some.injEq] at heq
        exact Or.inl ⟨ri, hri, hreg, pos, hpos, heq.symm⟩
      · simp only [List.mem_singleton] at hmem
        exact Or.inr (Or.inl ⟨ri, hri, hreg, hmem⟩)
    · simp only [hj, ↓reduceDIte, Option.some.injEq] at hopt
      exact Or.inr (Or.inr ⟨j, hj, hopt.symm⟩)
  · rintro (⟨ri, hri, hreg, pos, hpos, rfl⟩ | ⟨ri, hri, hnr, rfl⟩ | ⟨j, hj, rfl⟩)
    · left
      refine ⟨ri, hri, ?_⟩
      simp only [hri, ↓reduceDIte, hreg, ↓reduceIte, List.mem_filterMap, List.mem_range]
      exact ⟨pos, hpos, by simp [hpos]⟩
    · left
      refine ⟨ri, hri, ?_⟩
      simp only [hri, ↓reduceDIte, hnr, ↓reduceIte, List.mem_singleton]
    · right
      exact ⟨j, hj, by simp [hj]⟩

/-- For any proper CFG `G`, `qnfGrammar G` is in quasi normal form (`main.tex:199-201`). -/
theorem qnfGrammar_isQuasiNormalForm {T : Type*} {G : ContextFreeGrammar T} (_hG : IsProper G) :
    IsQuasiNormalForm (qnfGrammar G) := by
  intro r' hr'
  rcases (mem_qnfGrammar_rules_iff G r').mp hr' with
    ⟨ri, hri, _, pos, hpos, rfl⟩ | ⟨ri, hri, hnr, rfl⟩ | ⟨j, hj, rfl⟩
  · unfold qnfChainRule
    dsimp only
    split_ifs
    · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
    · cases nfEndNT (qnfRulesList G)[ri].output with
      | none => exact Or.inl ⟨_, rfl⟩
      | some B => exact Or.inr (Or.inl ⟨_, .inl B, rfl⟩)
  · right; right
    refine ⟨(qnfRulesList G)[ri].output.map (qnfNonregSym G), ?_,
      by rw [List.map_map]; rfl⟩
    simp only [List.length_map]
    exact nonreg_length_ge_two hnr
  · exact Or.inl ⟨(qnfTermsList G)[j], rfl⟩

/-- Every derivation in a proper CFG `G` with `k` non-regular steps translates 1-to-1 to a
derivation in `qnfGrammar G` with the exact same non-regular count `k`. -/
theorem qnfGrammar_deriv_iff {T : Type*} {G : ContextFreeGrammar T} (hG : IsProper G)
    (A : G.NT) (w : List T) (k : ℕ) :
    CFGDeriv (qnfGrammar G) [Symbol.nonterminal (.inl A)] (w.map Symbol.terminal) k ↔
      CFGDeriv G [Symbol.nonterminal A] (w.map Symbol.terminal) k := by
  classical
  constructor
  · intro hd
    let unmapSym : Symbol T (QNFNT G) → List (Symbol T G.NT) := fun s ↦ match s with
      | .terminal a => [.terminal a]
      | .nonterminal (.inl X) => [.nonterminal X]
      | .nonterminal (.inr (.inl j)) =>
        if hj : j < (qnfTermsList G).length then [.terminal (qnfTermsList G)[j]] else []
      | .nonterminal (.inr (.inr (ri, pos))) =>
        if hri : ri < (qnfRulesList G).length then
          ((nfTermPrefix (qnfRulesList G)[ri].output).drop pos).map Symbol.terminal ++
            nfOptTail (nfEndNT (qnfRulesList G)[ri].output)
        else []
    have hstep : ∀ r' ∈ (qnfGrammar G).rules,
        (IsRegularRule r' →
          CFGDeriv G (unmapSym (.nonterminal r'.input)) (r'.output.flatMap unmapSym) 0) ∧
        (¬ IsRegularRule r' →
          CFGDeriv G (unmapSym (.nonterminal r'.input)) (r'.output.flatMap unmapSym) 1) := by
      intro r' hr'
      rcases (mem_qnfGrammar_rules_iff G r').mp hr' with
        ⟨ri, hri, hreg, pos, hpos, rfl⟩ | ⟨ri, hri, hnr, rfl⟩ | ⟨j, hj, rfl⟩
      · have hreg' := isRegularRule_qnfChainRule G ri (qnfRulesList G)[ri] pos hpos
        refine ⟨fun _ ↦ ?_, fun hbad ↦ absurd hreg' hbad⟩
        have hrG : (qnfRulesList G)[ri] ∈ G.rules :=
          Finset.mem_toList.mp (List.getElem_mem hri)
        have hdrop : ((nfTermPrefix (qnfRulesList G)[ri].output).drop pos) =
            (nfTermPrefix (qnfRulesList G)[ri].output)[pos] ::
              (nfTermPrefix (qnfRulesList G)[ri].output).drop (pos + 1) :=
          List.drop_eq_getElem_cons hpos
        have hrhs : (qnfChainRule G ri (qnfRulesList G)[ri] pos hpos).output.flatMap unmapSym =
            ((nfTermPrefix (qnfRulesList G)[ri].output).drop pos).map Symbol.terminal ++
              nfOptTail (nfEndNT (qnfRulesList G)[ri].output) := by
          unfold qnfChainRule; dsimp only
          by_cases hlt : pos + 1 < (nfTermPrefix (qnfRulesList G)[ri].output).length
          · simp only [hlt, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              unmapSym, hri, ↓reduceDIte, List.singleton_append]
            rw [hdrop, List.map_cons, List.cons_append]
          · simp only [hlt, ↓reduceIte]
            have heq_nil : (nfTermPrefix (qnfRulesList G)[ri].output).drop (pos + 1) = [] :=
              List.drop_eq_nil_of_le (by omega)
            rw [hdrop, heq_nil, List.map_cons, List.map_nil]
            cases hend : nfEndNT (qnfRulesList G)[ri].output with
            | none => simp [unmapSym, nfOptTail]
            | some B => simp [unmapSym, nfOptTail]
        rw [hrhs]
        unfold qnfChainRule; dsimp only
        split_ifs with hp0
        · subst hp0
          simp only [unmapSym, List.drop_zero]
          rw [← nfRegDecomp hreg]
          exact CFGDeriv.single_reg hrG hreg
        · simp only [unmapSym, hri, ↓reduceDIte]
          exact CFGDeriv.refl _
      · have hnr' : ¬ IsRegularRule (⟨.inl (qnfRulesList G)[ri].input,
            (qnfRulesList G)[ri].output.map fun s ↦ Symbol.nonterminal (qnfNonregSym G s)⟩ :
            ContextFreeRule T (QNFNT G)) := by
          have hqnf := qnfGrammar_isQuasiNormalForm hG
          rw [hqnf.not_isRegularRule_iff hr']
          refine ⟨(qnfRulesList G)[ri].output.map (qnfNonregSym G), ?_,
            by rw [List.map_map]; rfl⟩
          simp only [List.length_map]; exact nonreg_length_ge_two hnr
        refine ⟨fun hbad ↦ absurd hbad hnr', fun _ ↦ ?_⟩
        have hrG : (qnfRulesList G)[ri] ∈ G.rules :=
          Finset.mem_toList.mp (List.getElem_mem hri)
        have hflat : ∀ l : List (Symbol T G.NT),
            (∀ a, Symbol.terminal a ∈ l → a ∈ qnfTermsList G) →
            (l.map fun s ↦ Symbol.nonterminal (qnfNonregSym G s)).flatMap unmapSym = l := by
          intro l hl
          induction l with
          | nil => rfl
          | cons s rest ih =>
            rw [List.map_cons, List.flatMap_cons]
            have ih' := ih (fun a ha ↦ hl a (List.mem_cons_of_mem _ ha))
            rw [ih']
            cases s with
            | nonterminal B => rfl
            | terminal a =>
              have ha : a ∈ qnfTermsList G := hl a (List.mem_cons_self ..)
              have hlt : (qnfTermsList G).idxOf a < (qnfTermsList G).length :=
                List.idxOf_lt_length_of_mem ha
              have hget : (qnfTermsList G)[(qnfTermsList G).idxOf a]'hlt = a :=
                List.getElem_idxOf hlt
              change (if hj : (qnfTermsList G).idxOf a < (qnfTermsList G).length then
                [Symbol.terminal (qnfTermsList G)[(qnfTermsList G).idxOf a]] else []) ++ rest =
                Symbol.terminal a :: rest
              simp only [hlt, ↓reduceDIte, hget, List.singleton_append]
        dsimp only
        rw [hflat (qnfRulesList G)[ri].output (fun a ha ↦ mem_qnfTermsList hrG ha)]
        exact CFGDeriv.single_nonreg hrG hnr
      · have hreg' : IsRegularRule (⟨.inr (.inl j), [.terminal (qnfTermsList G)[j]]⟩ :
            ContextFreeRule T (QNFNT G)) :=
          (isRegularRule_iff _).mpr (Or.inl ⟨[(qnfTermsList G)[j]], rfl⟩)
        refine ⟨fun _ ↦ ?_, fun hbad ↦ absurd hreg' hbad⟩
        simp only [unmapSym, hj, ↓reduceDIte, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact CFGDeriv.refl _
    have hres := cfgDeriv_flatMap_compat unmapSym hstep hd
    have hmap_w := flatMap_map_terminal unmapSym (fun _ ↦ rfl) w
    rw [hmap_w] at hres
    simpa [unmapSym] using hres
  · intro hd
    let liftSym : Symbol T G.NT → List (Symbol T (QNFNT G)) := fun s ↦ match s with
      | .terminal a => [.terminal a]
      | .nonterminal X => [.nonterminal (.inl X)]
    have hlift_map : ∀ u : List T, (u.map Symbol.terminal).flatMap liftSym =
        u.map Symbol.terminal :=
      flatMap_map_terminal liftSym (fun _ ↦ rfl)
    have hstep : ∀ r ∈ G.rules,
        (IsRegularRule r →
          CFGDeriv (qnfGrammar G) (liftSym (.nonterminal r.input)) (r.output.flatMap liftSym) 0) ∧
        (¬ IsRegularRule r →
          CFGDeriv (qnfGrammar G) (liftSym (.nonterminal r.input))
            (r.output.flatMap liftSym) 1) := by
      intro r hr
      have hr_mem : r ∈ qnfRulesList G := Finset.mem_toList.mpr hr
      rcases List.mem_iff_getElem.mp hr_mem with ⟨ri, hri, rfl⟩
      refine ⟨fun hreg ↦ ?_, fun hnr ↦ ?_⟩
      · let pref := nfTermPrefix (qnfRulesList G)[ri].output
        have hpref_pos : 0 < pref.length := nfTermPrefix_pos_of_proper hG hr hreg
        have hchain : ∀ (d : ℕ) (pos : ℕ), pos < pref.length → pref.length - pos = d →
            CFGDeriv (qnfGrammar G)
              [Symbol.nonterminal (if pos = 0 then .inl (qnfRulesList G)[ri].input
                else .inr (.inr (ri, pos)))]
              ((pref.drop pos).map Symbol.terminal ++
                (nfOptTail (nfEndNT (qnfRulesList G)[ri].output)).flatMap liftSym)
              0 := by
          intro d; induction d with
          | zero => intro pos hpos h0; omega
          | succ d' ih =>
            intro pos hpos hdiff
            have hrule_mem : qnfChainRule G ri (qnfRulesList G)[ri] pos hpos ∈
                (qnfGrammar G).rules :=
              (mem_qnfGrammar_rules_iff G _).mpr (Or.inl ⟨ri, hri, hreg, pos, hpos, rfl⟩)
            have hrule_reg := isRegularRule_qnfChainRule G ri (qnfRulesList G)[ri] pos hpos
            have h1 := CFGDeriv.single_reg hrule_mem hrule_reg
            rw [List.drop_eq_getElem_cons hpos, List.map_cons, List.cons_append]
            unfold qnfChainRule at h1; dsimp only at h1
            by_cases hlt : pos + 1 < pref.length
            · have hlt' : pos + 1 < (nfTermPrefix (qnfRulesList G)[ri].output).length := hlt
              simp only [hlt', ↓reduceIte] at h1
              have h2 := ih (pos + 1) hlt (by omega)
              have hne0 : pos + 1 ≠ 0 := by omega
              simp only [hne0, ↓reduceIte] at h2
              have h2' := h2.append_left [Symbol.terminal pref[pos]]
              simpa [pref] using h1.trans h2'
            · have hlt' : ¬ pos + 1 < (nfTermPrefix (qnfRulesList G)[ri].output).length := hlt
              simp only [hlt', ↓reduceIte] at h1
              have hnil : pref.drop (pos + 1) = [] := List.drop_eq_nil_of_le (by omega)
              rw [hnil, List.map_nil, List.nil_append]
              cases hend : nfEndNT (qnfRulesList G)[ri].output with
              | none =>
                rw [hend] at h1
                simpa [nfOptTail, liftSym, pref] using h1
              | some B =>
                rw [hend] at h1
                simpa [nfOptTail, liftSym, pref] using h1
        have h0 := hchain pref.length 0 hpref_pos (Nat.sub_zero _)
        simp only [↓reduceIte, List.drop_zero] at h0
        have heq_out : (qnfRulesList G)[ri].output.flatMap liftSym =
            pref.map Symbol.terminal ++
              (nfOptTail (nfEndNT (qnfRulesList G)[ri].output)).flatMap liftSym := by
          conv_lhs => rw [nfRegDecomp hreg]
          rw [List.flatMap_append, hlift_map]
        rw [heq_out]; exact h0
      · have hrule_mem : (⟨.inl (qnfRulesList G)[ri].input,
            (qnfRulesList G)[ri].output.map fun s ↦ Symbol.nonterminal (qnfNonregSym G s)⟩ :
            ContextFreeRule T (QNFNT G)) ∈ (qnfGrammar G).rules :=
          (mem_qnfGrammar_rules_iff G _).mpr (Or.inr (Or.inl ⟨ri, hri, hnr, rfl⟩))
        have hrule_nr : ¬ IsRegularRule (⟨.inl (qnfRulesList G)[ri].input,
            (qnfRulesList G)[ri].output.map fun s ↦ Symbol.nonterminal (qnfNonregSym G s)⟩ :
            ContextFreeRule T (QNFNT G)) := by
          have hqnf := qnfGrammar_isQuasiNormalForm hG
          rw [hqnf.not_isRegularRule_iff hrule_mem]
          refine ⟨(qnfRulesList G)[ri].output.map (qnfNonregSym G), ?_,
            by rw [List.map_map]; rfl⟩
          simp only [List.length_map]; exact nonreg_length_ge_two hnr
        have h1 := CFGDeriv.single_nonreg hrule_mem hrule_nr
        have hterms : ∀ l : List (Symbol T G.NT),
            (∀ a, Symbol.terminal a ∈ l → a ∈ qnfTermsList G) →
            CFGDeriv (qnfGrammar G)
              (l.map fun s ↦ Symbol.nonterminal (qnfNonregSym G s))
              (l.flatMap liftSym) 0 := by
          intro l hl
          induction l with
          | nil => exact CFGDeriv.refl []
          | cons s rest ih =>
            have ih' := ih (fun a ha ↦ hl a (List.mem_cons_of_mem _ ha))
            rw [List.map_cons, List.flatMap_cons]
            cases s with
            | nonterminal B =>
              exact (CFGDeriv.refl [Symbol.nonterminal (Sum.inl B)]).append ih'
            | terminal a =>
              have ha : a ∈ qnfTermsList G := hl a (List.mem_cons_self ..)
              have hlt : (qnfTermsList G).idxOf a < (qnfTermsList G).length :=
                List.idxOf_lt_length_of_mem ha
              have hget : (qnfTermsList G)[(qnfTermsList G).idxOf a]'hlt = a :=
                List.getElem_idxOf hlt
              have htr : (⟨.inr (.inl ((qnfTermsList G).idxOf a)), [.terminal a]⟩ :
                  ContextFreeRule T (QNFNT G)) ∈ (qnfGrammar G).rules := by
                refine (mem_qnfGrammar_rules_iff G _).mpr
                  (Or.inr (Or.inr ⟨(qnfTermsList G).idxOf a, hlt, ?_⟩))
                rw [hget]
              have htr_reg : IsRegularRule (⟨.inr (.inl ((qnfTermsList G).idxOf a)),
                  [.terminal a]⟩ : ContextFreeRule T (QNFNT G)) :=
                (isRegularRule_iff _).mpr (Or.inl ⟨[a], rfl⟩)
              have ht1 := CFGDeriv.single_reg htr htr_reg
              exact ht1.append ih'
        have h2 := hterms (qnfRulesList G)[ri].output (fun a ha ↦ mem_qnfTermsList hr ha)
        exact h1.trans h2
    have hres := cfgDeriv_flatMap_compat (G₂ := qnfGrammar G) liftSym hstep hd
    rw [hlift_map w] at hres
    simpa [liftSym] using hres

/-- `qnfGrammar G` generates the same language as any proper CFG `G`. -/
theorem qnfGrammar_language {T : Type*} {G : ContextFreeGrammar T} (hG : IsProper G) :
    (qnfGrammar G).language = G.language := by
  ext w
  rw [ContextFreeGrammar.mem_language_iff, ContextFreeGrammar.mem_language_iff,
    derives_iff_exists_cfgDeriv, derives_iff_exists_cfgDeriv]
  exact exists_congr fun k ↦ qnfGrammar_deriv_iff hG G.initial w k

/-- `qnfGrammar G` preserves `dnregWord` on every word `w`. -/
theorem qnfGrammar_dnregWord {T : Type*} {G : ContextFreeGrammar T} (hG : IsProper G)
    (w : List T) : dnregWord (qnfGrammar G) w = dnregWord G w := by
  classical
  by_cases hw : w ∈ G.language
  · have hw' : w ∈ (qnfGrammar G).language := by rw [qnfGrammar_language hG]; exact hw
    refine le_antisymm ?_ ?_
    · exact dnregWord_le_of_deriv (qnfGrammar G)
        ((qnfGrammar_deriv_iff hG G.initial w _).mpr (exists_deriv_dnregWord G hw))
    · exact dnregWord_le_of_deriv G
        ((qnfGrammar_deriv_iff hG G.initial w _).mp (exists_deriv_dnregWord (qnfGrammar G) hw'))
  · have hw' : w ∉ (qnfGrammar G).language := by rw [qnfGrammar_language hG]; exact hw
    rw [dnregWord_eq_zero_of_not_mem _ hw', dnregWord_eq_zero_of_not_mem _ hw]

/-- `qnfGrammar G` preserves `dnregGrammar` on every length `n`. -/
theorem qnfGrammar_dnregGrammar {T : Type*} [Finite T] {G : ContextFreeGrammar T}
    (hG : IsProper G) (n : ℕ) :
    dnregGrammar (qnfGrammar G) n = dnregGrammar G n := by
  refine le_antisymm ?_ ?_
  · rw [dnregGrammar_le_iff]
    intro w hlen hne
    rw [qnfGrammar_dnregWord hG w]
    exact hlen ▸ dnregWord_le_dnregGrammar G hne
  · rw [dnregGrammar_le_iff]
    intro w hlen hne
    rw [← qnfGrammar_dnregWord hG w]
    exact hlen ▸ dnregWord_le_dnregGrammar (qnfGrammar G) hne

/-- **Proposition `normal form` (`main.tex:199-201`)**: For every proper context-free grammar `G`,
there exists an equivalent context-free grammar `G'` in quasi normal form such that
`dnreg_G(n) = dnreg_{G'}(n)` for all `n`. -/
theorem exists_quasiNormalForm_dnreg_eq {T : Type*} [Finite T]
    (G : ContextFreeGrammar T) (hG : IsProper G) :
    ∃ G' : ContextFreeGrammar T,
      IsQuasiNormalForm G' ∧
      G'.language = G.language ∧
      (∀ w : List T, dnregWord G' w = dnregWord G w) ∧
      (∀ n : ℕ, dnregGrammar G' n = dnregGrammar G n) :=
  ⟨qnfGrammar G, qnfGrammar_isQuasiNormalForm hG, qnfGrammar_language hG,
    qnfGrammar_dnregWord hG, qnfGrammar_dnregGrammar hG⟩

/-! ### Part 2: Quasi Chomsky normal form binarization (`main.tex:203-209`) -/

/-- Nonterminal type for `qcnfGrammar G`: original nonterminals plus binarization chain states. -/
abbrev QCNFNT {T : Type*} (G : ContextFreeGrammar T) : Type := G.NT ⊕ (ℕ × ℕ)

private def qcnfNonregNTs {T N : Type*} (l : List (Symbol T N)) : List N :=
  l.filterMap fun s ↦ match s with
    | .nonterminal B => some B
    | .terminal _ => none

private lemma qcnfNonregNTs_map {T N : Type*} (α : List N) :
    qcnfNonregNTs (T := T) (α.map Symbol.nonterminal) = α := by
  induction α with
  | nil => rfl
  | cons B bs ih =>
    simp only [List.map_cons, qcnfNonregNTs, List.filterMap_cons]
    exact congrArg (B :: ·) ih

private noncomputable def qcnfBinRule {T : Type*} (G : ContextFreeGrammar T)
    (ri : ℕ) (r : ContextFreeRule T G.NT) (pos : ℕ)
    (hpos : pos + 1 < (qcnfNonregNTs r.output).length) :
    ContextFreeRule T (QCNFNT G) :=
  let α := qcnfNonregNTs r.output
  let lhs : QCNFNT G := if pos = 0 then .inl r.input else .inr (ri, pos)
  let rhs2 : QCNFNT G :=
    if pos + 2 < α.length then .inr (ri, pos + 1) else .inl (α[pos + 1]'hpos)
  ⟨lhs, [.nonterminal (.inl (α[pos]'(Nat.lt_of_succ_lt hpos))), .nonterminal rhs2]⟩

/-- Rule finset for `qcnfGrammar G`. -/
noncomputable def qcnfRuleSet {T : Type*} (G : ContextFreeGrammar T) :
    Finset (ContextFreeRule T (QCNFNT G)) := by
  classical
  let rulesL := qnfRulesList G
  exact ((List.range rulesL.length).flatMap fun ri ↦
    if hri : ri < rulesL.length then
      let r := rulesL[ri]
      if IsRegularRule r then
        [⟨.inl r.input, r.output.map fun s ↦ match s with
          | .terminal a => .terminal a
          | .nonterminal B => .nonterminal (.inl B)⟩]
      else
        let α := qcnfNonregNTs r.output
        (List.range (α.length - 1)).filterMap fun pos ↦
          if hpos : pos + 1 < α.length then some (qcnfBinRule G ri r pos hpos) else none
    else []).toFinset

/-- Equivalent quasi Chomsky normal form grammar obtained by binarizing a QNF grammar `G`
(`main.tex:203-209`). -/
noncomputable abbrev qcnfGrammar {T : Type*} (G : ContextFreeGrammar T) :
    ContextFreeGrammar T where
  NT := QCNFNT G
  initial := .inl G.initial
  rules := qcnfRuleSet G

private lemma mem_qcnfGrammar_rules_iff {T : Type*} (G : ContextFreeGrammar T)
    (r' : ContextFreeRule T (QCNFNT G)) :
    r' ∈ (qcnfGrammar G).rules ↔
      (∃ (ri : ℕ) (hri : ri < (qnfRulesList G).length),
        IsRegularRule (qnfRulesList G)[ri] ∧
        r' = ⟨.inl (qnfRulesList G)[ri].input,
          (qnfRulesList G)[ri].output.map fun s ↦ match s with
            | .terminal a => .terminal a
            | .nonterminal B => .nonterminal (.inl B)⟩) ∨
      (∃ (ri : ℕ) (hri : ri < (qnfRulesList G).length),
        ¬ IsRegularRule (qnfRulesList G)[ri] ∧
        ∃ (pos : ℕ) (hpos : pos + 1 < (qcnfNonregNTs (qnfRulesList G)[ri].output).length),
          r' = qcnfBinRule G ri (qnfRulesList G)[ri] pos hpos) := by
  classical
  change r' ∈ qcnfRuleSet G ↔ _
  unfold qcnfRuleSet
  simp only [List.mem_toFinset, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨ri, hri, hmem⟩
    simp only [hri, ↓reduceDIte] at hmem
    split_ifs at hmem with hreg
    · simp only [List.mem_singleton] at hmem
      exact Or.inl ⟨ri, hri, hreg, hmem⟩
    · simp only [List.mem_filterMap, List.mem_range] at hmem
      rcases hmem with ⟨pos, _, heq⟩
      split_ifs at heq with hpos
      simp only [Option.some.injEq] at heq
      exact Or.inr ⟨ri, hri, hreg, pos, hpos, heq.symm⟩
  · rintro (⟨ri, hri, hreg, rfl⟩ | ⟨ri, hri, hnr, pos, hpos, rfl⟩)
    · refine ⟨ri, hri, ?_⟩
      simp only [hri, ↓reduceDIte, hreg, ↓reduceIte, List.mem_singleton]
    · refine ⟨ri, hri, ?_⟩
      simp only [hri, ↓reduceDIte, hnr, ↓reduceIte, List.mem_filterMap, List.mem_range]
      exact ⟨pos, by omega, by simp [hpos]⟩

/-- For any QNF grammar `G`, `qcnfGrammar G` is in quasi Chomsky normal form. -/
theorem qcnfGrammar_isQuasiChomskyNormalForm {T : Type*} {G : ContextFreeGrammar T}
    (hG : IsQuasiNormalForm G) : IsQuasiChomskyNormalForm (qcnfGrammar G) := by
  intro r' hr'
  rcases (mem_qcnfGrammar_rules_iff G r').mp hr' with
    ⟨ri, hri, hreg, rfl⟩ | ⟨ri, hri, _, pos, hpos, rfl⟩
  · have hrG : (qnfRulesList G)[ri] ∈ G.rules := Finset.mem_toList.mp (List.getElem_mem hri)
    rcases hG _ hrG with ⟨a, hout⟩ | ⟨a, B, hout⟩ | ⟨α, hlen, hout⟩
    · exact Or.inl ⟨a, by simp [hout]⟩
    · exact Or.inr (Or.inl ⟨a, .inl B, by simp [hout]⟩)
    · exact absurd ((hG.not_isRegularRule_iff hrG).mpr ⟨α, hlen, hout⟩) (not_not.mpr hreg)
  · unfold qcnfBinRule; exact Or.inr (Or.inr ⟨_, _, rfl⟩)

/-- **QCNF remark (`main.tex:203-209`)**: Every QNF grammar `G` has an equivalent QCNF grammar `G'`
whose degree of non-regularity agrees with `dnreg_G` up to a positive constant factor. -/
theorem exists_quasiChomskyNormalForm_dnreg_bigO {T : Type*} [Finite T]
    (G : ContextFreeGrammar T) (hG : IsQuasiNormalForm G) :
    ∃ G' : ContextFreeGrammar T,
      IsQuasiChomskyNormalForm G' ∧
      G'.language = G.language ∧
      ∃ C : ℕ, 0 < C ∧
        (∀ w : List T, dnregWord G w ≤ dnregWord G' w ∧ dnregWord G' w ≤ C * dnregWord G w) ∧
        (∀ n : ℕ, dnregGrammar G n ≤ dnregGrammar G' n ∧
          dnregGrammar G' n ≤ C * dnregGrammar G n) := by
  classical
  let R : ℕ := max 1 (G.rules.sup fun r ↦ r.output.length)
  have hR_pos : 0 < R := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  let unmapSym : Symbol T (QCNFNT G) → List (Symbol T G.NT) := fun s ↦ match s with
    | .terminal a => [.terminal a]
    | .nonterminal (.inl X) => [.nonterminal X]
    | .nonterminal (.inr (ri, pos)) =>
      if hri : ri < (qnfRulesList G).length then (qnfRulesList G)[ri].output.drop pos else []
  have hbwd_step : ∀ r' ∈ (qcnfGrammar G).rules,
      (IsRegularRule r' →
        CFGDeriv G (unmapSym (.nonterminal r'.input)) (r'.output.flatMap unmapSym) 0) ∧
      (¬ IsRegularRule r' → ∃ c ≤ 1,
        CFGDeriv G (unmapSym (.nonterminal r'.input)) (r'.output.flatMap unmapSym) c) := by
    intro r' hr'
    rcases (mem_qcnfGrammar_rules_iff G r').mp hr' with
      ⟨ri, hri, hreg, rfl⟩ | ⟨ri, hri, hnr, pos, hpos, rfl⟩
    · have hreg' : IsRegularRule (⟨.inl (qnfRulesList G)[ri].input,
          (qnfRulesList G)[ri].output.map fun s ↦ match s with
            | .terminal a => Symbol.terminal a
            | .nonterminal B => Symbol.nonterminal (.inl B)⟩ :
          ContextFreeRule T (QCNFNT G)) := by
        rcases (isRegularRule_iff _).mp hreg with ⟨w, hw⟩ | ⟨w, B, hw⟩
        · refine (isRegularRule_iff _).mpr (Or.inl ⟨w, ?_⟩)
          dsimp only; rw [hw, List.map_map]; rfl
        · refine (isRegularRule_iff _).mpr (Or.inr ⟨w, .inl B, ?_⟩)
          dsimp only; rw [hw, List.map_append, List.map_map]; rfl
      refine ⟨fun _ ↦ ?_, fun hbad ↦ absurd hreg' hbad⟩
      have hrG : (qnfRulesList G)[ri] ∈ G.rules := Finset.mem_toList.mp (List.getElem_mem hri)
      have hflat : ∀ l : List (Symbol T G.NT),
          (l.map fun s ↦ match s with
            | .terminal a => Symbol.terminal a
            | .nonterminal B => Symbol.nonterminal (.inl B)).flatMap unmapSym = l := by
        intro l; induction l with
        | nil => rfl
        | cons s rest ihs =>
          rw [List.map_cons, List.flatMap_cons, ihs]
          cases s <;> rfl
      dsimp only
      rw [hflat]
      exact CFGDeriv.single_reg hrG hreg
    · have hnr' : ¬ IsRegularRule (qcnfBinRule G ri (qnfRulesList G)[ri] pos hpos) := by
        rw [(qcnfGrammar_isQuasiChomskyNormalForm hG).isQuasiNormalForm.not_isRegularRule_iff hr']
        unfold qcnfBinRule; exact ⟨[_, _], le_rfl, rfl⟩
      refine ⟨fun hbad ↦ absurd hbad hnr', fun _ ↦ ?_⟩
      have hrG : (qnfRulesList G)[ri] ∈ G.rules := Finset.mem_toList.mp (List.getElem_mem hri)
      rcases (hG.not_isRegularRule_iff hrG).mp hnr with ⟨α, hα_len, hα_eq⟩
      have hα_nt : qcnfNonregNTs (qnfRulesList G)[ri].output = α := by
        rw [hα_eq, qcnfNonregNTs_map]
      have hpos' : pos + 1 < α.length := by rwa [← hα_nt]
      have hrhs : (qcnfBinRule G ri (qnfRulesList G)[ri] pos hpos).output.flatMap unmapSym =
          (qnfRulesList G)[ri].output.drop pos := by
        unfold qcnfBinRule; dsimp only
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, unmapSym]
        have hget0 : (qcnfNonregNTs (qnfRulesList G)[ri].output)[pos]'(Nat.lt_of_succ_lt hpos) =
            α[pos]'(by omega) := by simp only [hα_nt]
        have hget1 : (qcnfNonregNTs (qnfRulesList G)[ri].output)[pos + 1]'hpos =
            α[pos + 1]'hpos' := by simp only [hα_nt]
        by_cases hlt : pos + 2 < (qcnfNonregNTs (qnfRulesList G)[ri].output).length
        · simp only [hlt, ↓reduceIte, hri, ↓reduceDIte, List.singleton_append, hget0]
          rw [hα_eq, ← List.map_drop, ← List.map_drop,
            List.drop_eq_getElem_cons (show pos < α.length by omega), List.map_cons]
        · simp only [hlt, ↓reduceIte, List.singleton_append, hget0, hget1]
          have heq_len : pos + 2 = α.length := by
            have : ¬ pos + 2 < α.length := by rwa [← hα_nt]
            omega
          rw [hα_eq, ← List.map_drop, List.drop_eq_getElem_cons (show pos < α.length by omega),
            List.drop_eq_getElem_cons (show pos + 1 < α.length by omega),
            List.drop_eq_nil_of_le (by omega), List.map_cons, List.map_cons, List.map_nil]
      rw [hrhs]
      unfold qcnfBinRule; dsimp only
      split_ifs with hp0
      · subst hp0
        exact ⟨1, le_rfl, by simpa [unmapSym] using CFGDeriv.single_nonreg hrG hnr⟩
      · exact ⟨0, Nat.zero_le 1, by
          simp only [unmapSym, hri, ↓reduceDIte]; exact CFGDeriv.refl _⟩
  let liftSym : Symbol T G.NT → List (Symbol T (QCNFNT G)) := fun s ↦ match s with
    | .terminal a => [.terminal a]
    | .nonterminal X => [.nonterminal (.inl X)]
  have hfwd_step : ∀ r ∈ G.rules,
      (IsRegularRule r →
        CFGDeriv (qcnfGrammar G) (liftSym (.nonterminal r.input)) (r.output.flatMap liftSym) 0) ∧
      (¬ IsRegularRule r → ∃ c ≤ R,
        CFGDeriv (qcnfGrammar G) (liftSym (.nonterminal r.input))
          (r.output.flatMap liftSym) c) := by
    intro r hr
    have hr_mem : r ∈ qnfRulesList G := Finset.mem_toList.mpr hr
    rcases List.mem_iff_getElem.mp hr_mem with ⟨ri, hri, rfl⟩
    refine ⟨fun hreg ↦ ?_, fun hnr ↦ ?_⟩
    · have hr'_mem : (⟨.inl (qnfRulesList G)[ri].input,
          (qnfRulesList G)[ri].output.map fun s ↦ match s with
            | .terminal a => .terminal a
            | .nonterminal B => .nonterminal (.inl B)⟩ :
          ContextFreeRule T (QCNFNT G)) ∈ (qcnfGrammar G).rules :=
        (mem_qcnfGrammar_rules_iff G _).mpr (Or.inl ⟨ri, hri, hreg, rfl⟩)
      have hr'_reg : IsRegularRule (⟨.inl (qnfRulesList G)[ri].input,
          (qnfRulesList G)[ri].output.map fun s ↦ match s with
            | .terminal a => .terminal a
            | .nonterminal B => .nonterminal (.inl B)⟩ : ContextFreeRule T (QCNFNT G)) := by
        rcases (isRegularRule_iff _).mp hreg with ⟨w, hw⟩ | ⟨w, B, hw⟩
        · refine (isRegularRule_iff _).mpr (Or.inl ⟨w, ?_⟩)
          dsimp only; rw [hw, List.map_map]; rfl
        · refine (isRegularRule_iff _).mpr (Or.inr ⟨w, .inl B, ?_⟩)
          dsimp only; rw [hw, List.map_append, List.map_map]; rfl
      have hflat : ∀ l : List (Symbol T G.NT), l.flatMap liftSym = l.map fun s ↦ match s with
          | .terminal a => .terminal a
          | .nonterminal B => .nonterminal (.inl B) := by
        intro l; induction l with
        | nil => rfl
        | cons s rest ihs =>
          rw [List.flatMap_cons, List.map_cons, ihs]
          cases s <;> rfl
      rw [hflat]
      exact CFGDeriv.single_reg hr'_mem hr'_reg
    · rcases (hG.not_isRegularRule_iff hr).mp hnr with ⟨α, hα_len, hα_eq⟩
      have hα_nt : qcnfNonregNTs (qnfRulesList G)[ri].output = α := by
        rw [hα_eq, qcnfNonregNTs_map]
      have hchain : ∀ (d : ℕ) (pos : ℕ), pos + 1 < α.length → α.length - 1 - pos = d →
          CFGDeriv (qcnfGrammar G)
            [Symbol.nonterminal (if pos = 0 then .inl (qnfRulesList G)[ri].input
              else .inr (ri, pos))]
            ((α.drop pos).map fun B ↦ Symbol.nonterminal (.inl B)) d := by
        intro d; induction d with
        | zero => intro pos hpos h0; omega
        | succ d' ihc =>
          intro pos hpos hdiff
          have hpos_nt : pos + 1 < (qcnfNonregNTs (qnfRulesList G)[ri].output).length := by
            rwa [hα_nt]
          have hrmem : qcnfBinRule G ri (qnfRulesList G)[ri] pos hpos_nt ∈
              (qcnfGrammar G).rules :=
            (mem_qcnfGrammar_rules_iff G _).mpr (Or.inr ⟨ri, hri, hnr, pos, hpos_nt, rfl⟩)
          have hrnr : ¬ IsRegularRule (qcnfBinRule G ri (qnfRulesList G)[ri] pos hpos_nt) := by
            rw [(qcnfGrammar_isQuasiChomskyNormalForm hG).isQuasiNormalForm.not_isRegularRule_iff
              hrmem]
            unfold qcnfBinRule; exact ⟨[_, _], le_rfl, rfl⟩
          have h1 := CFGDeriv.single_nonreg hrmem hrnr
          unfold qcnfBinRule at h1; dsimp only at h1
          rw [List.drop_eq_getElem_cons (show pos < α.length by omega), List.map_cons]
          by_cases hlt : pos + 2 < (qcnfNonregNTs (qnfRulesList G)[ri].output).length
          · simp only [hlt, ↓reduceIte] at h1
            have hlt' : pos + 2 < α.length := by rwa [← hα_nt]
            have h2 := ihc (pos + 1) (by omega) (by omega)
            have hne0 : pos + 1 ≠ 0 := by omega
            simp only [hne0, ↓reduceIte] at h2
            have h2' := h2.append_left [Symbol.nonterminal (.inl α[pos])]
            have heq_el : (qcnfNonregNTs (qnfRulesList G)[ri].output)[pos]'(by omega) =
                α[pos]'(by omega) := by simp only [hα_nt]
            rw [heq_el] at h1
            have htot := h1.trans h2'
            simpa [Nat.add_comm 1 d'] using htot
          · simp only [hlt, ↓reduceIte] at h1
            have hnot : ¬ pos + 2 < α.length := by rwa [← hα_nt]
            have hd0 : d' = 0 := by omega
            subst hd0
            rw [List.drop_eq_getElem_cons hpos, List.drop_eq_nil_of_le (by omega),
              List.map_cons, List.map_nil]
            have heq1 : (qcnfNonregNTs (qnfRulesList G)[ri].output)[pos]'(by omega) =
                α[pos]'(by omega) := by simp only [hα_nt]
            have heq2 : (qcnfNonregNTs (qnfRulesList G)[ri].output)[pos + 1]'hpos_nt =
                α[pos + 1]'hpos := by simp only [hα_nt]
            rw [heq1, heq2] at h1
            exact h1
      have hbin := hchain (α.length - 1) 0 (by omega) (by omega)
      simp only [↓reduceIte, List.drop_zero] at hbin
      have hflat_nt : ∀ l : List G.NT,
          (l.map Symbol.nonterminal).flatMap liftSym =
            l.map fun B ↦ Symbol.nonterminal (.inl B) := by
        intro l; induction l with
        | nil => rfl
        | cons B bs ihb => rw [List.map_cons, List.flatMap_cons, List.map_cons, ihb]; rfl
      have hflat_out : (qnfRulesList G)[ri].output.flatMap liftSym =
          α.map fun B ↦ Symbol.nonterminal (.inl B) := by
        rw [hα_eq]; exact hflat_nt α
      have hlen_le : α.length ≤ R := by
        have hsup : (qnfRulesList G)[ri].output.length ≤ G.rules.sup (fun r ↦ r.output.length) :=
          Finset.le_sup (f := fun r ↦ r.output.length) hr
        have hlen_eq : (qnfRulesList G)[ri].output.length = α.length := by
          rw [hα_eq, List.length_map]
        exact le_trans (le_of_eq hlen_eq.symm) (le_trans hsup (le_max_right _ _))
      refine ⟨α.length - 1, by omega, ?_⟩
      rw [hflat_out]; exact hbin
  have hbwd : ∀ {w : List T} {k' : ℕ},
      CFGDeriv (qcnfGrammar G) [Symbol.nonterminal (qcnfGrammar G).initial]
        (w.map Symbol.terminal) k' →
      ∃ k ≤ k', CFGDeriv G [Symbol.nonterminal G.initial] (w.map Symbol.terminal) k := by
    intro w k' hd
    rcases cfgDeriv_flatMap_scaled 1 unmapSym hbwd_step hd with ⟨k, hk, hdk⟩
    rw [one_mul] at hk
    rw [flatMap_map_terminal unmapSym (fun _ ↦ rfl) w] at hdk
    exact ⟨k, hk, hdk⟩
  have hfwd : ∀ {w : List T} {k : ℕ},
      CFGDeriv G [Symbol.nonterminal G.initial] (w.map Symbol.terminal) k →
      ∃ k' ≤ R * k, CFGDeriv (qcnfGrammar G) [Symbol.nonterminal (qcnfGrammar G).initial]
        (w.map Symbol.terminal) k' := by
    intro w k hd
    rcases cfgDeriv_flatMap_scaled (G₂ := qcnfGrammar G) R liftSym hfwd_step hd with ⟨k', hk', hdk'⟩
    rw [flatMap_map_terminal liftSym (fun _ ↦ rfl) w] at hdk'
    exact ⟨k', hk', hdk'⟩
  have hlang : (qcnfGrammar G).language = G.language := by
    ext w
    rw [ContextFreeGrammar.mem_language_iff, ContextFreeGrammar.mem_language_iff,
      derives_iff_exists_cfgDeriv, derives_iff_exists_cfgDeriv]
    constructor
    · rintro ⟨k', hd⟩; rcases hbwd hd with ⟨k, _, hdk⟩; exact ⟨k, hdk⟩
    · rintro ⟨k, hd⟩; rcases hfwd hd with ⟨k', _, hdk'⟩; exact ⟨k', hdk'⟩
  have hword : ∀ w : List T,
      dnregWord G w ≤ dnregWord (qcnfGrammar G) w ∧
      dnregWord (qcnfGrammar G) w ≤ R * dnregWord G w := by
    intro w
    by_cases hw : w ∈ G.language
    · have hw' : w ∈ (qcnfGrammar G).language := by rw [hlang]; exact hw
      constructor
      · rcases hbwd (exists_deriv_dnregWord (qcnfGrammar G) hw') with ⟨k, hk, hdk⟩
        exact le_trans (dnregWord_le_of_deriv G hdk) hk
      · rcases hfwd (exists_deriv_dnregWord G hw) with ⟨k', hk', hdk'⟩
        exact le_trans (dnregWord_le_of_deriv (qcnfGrammar G) hdk') hk'
    · have hw' : w ∉ (qcnfGrammar G).language := by rw [hlang]; exact hw
      rw [dnregWord_eq_zero_of_not_mem _ hw, dnregWord_eq_zero_of_not_mem _ hw']
      simp
  refine ⟨qcnfGrammar G, qcnfGrammar_isQuasiChomskyNormalForm hG, hlang, R, hR_pos, hword, ?_⟩
  intro n
  constructor
  · rw [dnregGrammar_le_iff]
    intro w hlen hne
    exact le_trans (hword w).1 (hlen ▸ dnregWord_le_dnregGrammar (qcnfGrammar G) hne)
  · rw [dnregGrammar_le_iff]
    intro w hlen hne
    exact le_trans (hword w).2 (Nat.mul_le_mul_left R (hlen ▸ dnregWord_le_dnregGrammar G hne))

end Papers.arxiv_2309_02749
