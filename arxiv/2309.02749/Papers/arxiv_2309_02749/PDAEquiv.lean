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

public import Papers.arxiv_2309_02749.PDADefs

/-!
# Section 3 (Part 7b): Exact Equivalence `PUSH_λ(f) = PUSH_f(f) = DNREG(f)`

Formalization of the exact equivalence between pushdown automaton push complexity classes and
context-free grammar degree of non-regularity classes in Section 3 of Victor Mitrana and Mihaela
Păun, *"On the Degree of Extension of Some Models Defining Non-Regular Languages"*
(`arXiv:2309.02749`, `main.tex:294`):
- `PUSH_λ(f) ⊆ DNREG(f)` via the Hopcroft–Ullman triple grammar (pop and neutral moves map to
  regular rules; push moves `|α| ≥ 2` map to single non-regular rules).
- `DNREG(f) ⊆ PUSH_λ(f)` via a buffered top-down pushdown automaton (regular rules consume their
  terminal prefix using neutral/pop moves with zero pushes; non-regular rules perform one push).

## Main results

* `push_lambda_subset_dnreg`: `PUSH_λ(f) ⊆ DNREG(f)` for finite alphabets.
* `dnreg_subset_push_lambda`: `DNREG(f) ⊆ PUSH_λ(f)`.
* `push_lambda_eq_dnreg` (`main.tex:294`): `PUSH_λ(f) = DNREG(f)`.
* `push_f_eq_dnreg` (`main.tex:290-294`): `PUSH_f(f) = DNREG(f)`.
-/

public section

namespace Papers.arxiv_2309_02749

/-! ### `PUSH_λ(f) ⊆ DNREG(f)` via the Hopcroft–Ullman triple grammar -/

section PushToCFG

private noncomputable def tripleChains {Q U : Type} [Fintype Q] [DecidableEq Q]
    (s : Q) : List U → Q → List (List (Q × U × Q))
  | [], q => if s = q then [[]] else []
  | [B], q => [[(s, B, q)]]
  | B :: B' :: rest, q =>
      Finset.univ.toList.flatMap fun r ↦ (tripleChains r (B' :: rest) q).map ((s, B, r) :: ·)

private lemma tripleChains_length {Q U : Type} [Fintype Q] [DecidableEq Q]
    {s q : Q} {α : List U} {c : List (Q × U × Q)}
    (hc : c ∈ tripleChains s α q) : c.length = α.length := by
  induction α generalizing s c with
  | nil =>
    simp only [tripleChains] at hc
    split_ifs at hc
    · simp only [List.mem_singleton] at hc; subst hc; rfl
    · simp at hc
  | cons B rest ih =>
    cases rest with
    | nil => simp only [tripleChains, List.mem_singleton] at hc; subst hc; rfl
    | cons B' bs =>
      simp only [tripleChains, List.mem_flatMap, List.mem_map] at hc
      rcases hc with ⟨r, _, c', hc', rfl⟩
      simp [ih hc']

private lemma tripleChains_append_inv {Q U : Type} [Fintype Q] [DecidableEq Q]
    {s q : Q} {α γ : List U} {c : List (Q × U × Q)}
    (hc : c ∈ tripleChains s (α ++ γ) q) :
    ∃ r c₁ c₂, c = c₁ ++ c₂ ∧ c₁ ∈ tripleChains s α r ∧ c₂ ∈ tripleChains r γ q := by
  induction α generalizing s c with
  | nil =>
    exact ⟨s, [], c, rfl, by simp [tripleChains], hc⟩
  | cons A rest ih =>
    cases rest with
    | nil =>
      cases γ with
      | nil =>
        simp only [List.append_nil, tripleChains, List.mem_singleton] at hc
        subst hc
        exact ⟨q, [(s, A, q)], [], by simp, by simp [tripleChains], by simp [tripleChains]⟩
      | cons B bs =>
        simp only [List.singleton_append, tripleChains, List.mem_flatMap, List.mem_map,
          Finset.mem_toList, Finset.mem_univ, true_and] at hc
        rcases hc with ⟨r, c₂, hc₂, rfl⟩
        exact ⟨r, [(s, A, r)], c₂, rfl, by simp [tripleChains], hc₂⟩
    | cons B bs =>
      simp only [List.cons_append, tripleChains, List.mem_flatMap, List.mem_map,
        Finset.mem_toList, Finset.mem_univ, true_and] at hc
      rcases hc with ⟨r₁, c', hc', rfl⟩
      rcases ih hc' with ⟨r, c₁, c₂, rfl, hc₁, hc₂⟩
      refine ⟨r, (s, A, r₁) :: c₁, c₂, rfl, ?_, hc₂⟩
      simp only [tripleChains, List.mem_flatMap, List.mem_map, Finset.mem_toList,
        Finset.mem_univ, true_and]
      exact ⟨r₁, c₁, hc₁, rfl⟩

private def tripleRuleRHS {Q V U : Type} (a : Option V) (c : List (Q × U × Q)) :
    List (Symbol V (Option (Q × U × Q))) :=
  (match a with | none => [] | some x => [.terminal x]) ++
    c.map (fun t ↦ .nonterminal (some t))

private lemma isRegularRule_tripleRuleRHS {Q V U : Type} {lhs : Option (Q × U × Q)}
    {a : Option V} {c : List (Q × U × Q)} :
    IsRegularRule (⟨lhs, tripleRuleRHS a c⟩ : ContextFreeRule V (Option (Q × U × Q))) ↔
      ¬ (2 ≤ c.length) := by
  rw [isRegularRule_iff]
  dsimp only [tripleRuleRHS]
  cases c with
  | nil =>
    simp only [List.map_nil, List.append_nil, List.length_nil, not_le, Nat.zero_lt_two, iff_true]
    cases a with
    | none => exact Or.inl ⟨[], rfl⟩
    | some x => exact Or.inl ⟨[x], rfl⟩
  | cons t ts =>
    cases ts with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.length_singleton, not_le, Nat.one_lt_two,
        iff_true]
      cases a with
      | none => exact Or.inr ⟨[], some t, rfl⟩
      | some x => exact Or.inr ⟨[x], some t, rfl⟩
    | cons t₂ ts' =>
      simp only [List.length_cons, Nat.reduceLeDiff, not_true_eq_false, iff_false]
      rintro (⟨w, hw⟩ | ⟨w, B, hw⟩)
      · have hmem : Symbol.nonterminal (some t) ∈ w.map Symbol.terminal := by
          rw [← hw]; simp
        simp at hmem
      · have hlen := congrArg (fun l ↦ l.countP fun s : Symbol V (Option (Q × U × Q)) ↦
            match s with | .terminal _ => false | .nonterminal _ => true) hw
        cases a <;>
          simp only [List.nil_append, List.singleton_append, List.countP_cons, List.countP_append,
            List.countP_map, List.map_cons] at hlen <;>
          · have h0 : List.countP ((fun s : Symbol V (Option (Q × U × Q)) ↦
                match s with | .terminal _ => false | .nonterminal _ => true) ∘ Symbol.terminal)
                w = 0 := by
              rw [List.countP_eq_zero]; intro _ _; simp
            rw [h0] at hlen; simp at hlen

private noncomputable def pdaToCFGRules {Q V U : Type} [Fintype Q] [DecidableEq Q]
    [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    (P : PDA Q V U) : Finset (ContextFreeRule V (Option (Q × U × Q))) :=
  let startRules : List (ContextFreeRule V (Option (Q × U × Q))) :=
    Finset.univ.toList.map fun q ↦ ⟨none, [.nonterminal (some (P.start, P.initStack, q))]⟩
  let stepRules : List (ContextFreeRule V (Option (Q × U × Q))) :=
    Finset.univ.toList.flatMap fun p ↦
      Finset.univ.toList.flatMap fun a : Option V ↦
        Finset.univ.toList.flatMap fun A ↦
          (P.trans p a A).toList.flatMap fun sa ↦
            Finset.univ.toList.flatMap fun q ↦
              (tripleChains sa.1 sa.2 q).map fun c ↦
                ⟨some (p, A, q), tripleRuleRHS a c⟩
  (startRules ++ stepRules).toFinset

private noncomputable abbrev pdaToCFG {Q V U : Type} [Fintype Q] [DecidableEq Q]
    [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    (P : PDA Q V U) : ContextFreeGrammar V where
  NT := Option (Q × U × Q)
  initial := none
  rules := pdaToCFGRules P

private lemma mem_pdaToCFG_rules {Q V U : Type} [Fintype Q] [DecidableEq Q]
    [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] (P : PDA Q V U)
    (r : ContextFreeRule V (Option (Q × U × Q))) :
    r ∈ (pdaToCFG P).rules ↔
      (∃ q, r = ⟨none, [.nonterminal (some (P.start, P.initStack, q))]⟩) ∨
      (∃ p a A s α q c, (s, α) ∈ P.trans p a A ∧ c ∈ tripleChains s α q ∧
        r = ⟨some (p, A, q), tripleRuleRHS a c⟩) := by
  unfold pdaToCFG pdaToCFGRules
  simp only [List.mem_toFinset, List.mem_append, List.mem_map, List.mem_flatMap,
    Finset.mem_toList, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro (⟨q, rfl⟩ | ⟨p, a, A, s, α, htr, q, c, hc, rfl⟩)
    · exact Or.inl ⟨q, rfl⟩
    · exact Or.inr ⟨p, a, A, s, α, q, c, htr, hc, rfl⟩
  · rintro (⟨q, rfl⟩ | ⟨p, a, A, s, α, q, c, htr, hc, rfl⟩)
    · exact Or.inl ⟨q, rfl⟩
    · exact Or.inr ⟨p, a, A, s, α, htr, q, c, hc, rfl⟩

private lemma pdaToCFG_complete_aux {Q V U : Type} [Fintype Q] [DecidableEq Q]
    [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    (P : PDA Q V U) {p q : Q} {w w' : List V} {γ γ' : List U} {k : ℕ}
    (hr : P.Run p w γ q w' γ' k) :
    w' = [] → γ' = [] →
      ∃ c ∈ tripleChains p γ q,
        CFGDeriv (pdaToCFG P)
          (c.map fun t : Q × U × Q ↦ (.nonterminal (some t) : Symbol V (pdaToCFG P).NT))
          (w.map .terminal) k := by
  induction hr with
  | refl p w γ =>
    intro hw' hγ'
    subst hw' hγ'
    exact ⟨[], by simp [tripleChains], CFGDeriv.refl []⟩
  | @step_eps p s q w w' A α γ γ' k htr hrest ih =>
    intro hw' hγ'
    subst hw' hγ'
    rcases ih rfl rfl with ⟨c, hc, hderiv⟩
    rcases tripleChains_append_inv hc with ⟨r, c₁, c₂, rfl, hc₁, hc₂⟩
    have hr_mem : (⟨some (p, A, r), tripleRuleRHS none c₁⟩ :
        ContextFreeRule V (Option (Q × U × Q))) ∈ (pdaToCFG P).rules :=
      (mem_pdaToCFG_rules P _).mpr (Or.inr ⟨p, none, A, s, α, r, c₁, htr, hc₁, rfl⟩)
    have hrew : (⟨some (p, A, r), tripleRuleRHS none c₁⟩ :
        ContextFreeRule V (pdaToCFG P).NT).Rewrites
        (((p, A, r) :: c₂).map fun t ↦ (.nonterminal (some t) : Symbol V (pdaToCFG P).NT))
        ((c₁ ++ c₂).map fun t ↦ (.nonterminal (some t) : Symbol V (pdaToCFG P).NT)) := by
      have h0 := ContextFreeRule.Rewrites.head
        (r := (⟨some (p, A, r), tripleRuleRHS none c₁⟩ : ContextFreeRule V (pdaToCFG P).NT))
        (s := c₂.map fun t ↦ (.nonterminal (some t) : Symbol V (pdaToCFG P).NT))
      rw [List.map_cons, List.map_append]
      exact h0
    have hchain : (p, A, r) :: c₂ ∈ tripleChains p (A :: γ) q := by
      cases γ with
      | nil =>
        simp only [tripleChains] at hc₂
        split_ifs at hc₂ with hrq
        · subst hrq; simp only [List.mem_singleton] at hc₂; subst hc₂; simp [tripleChains]
        · simp at hc₂
      | cons B bs =>
        simp only [tripleChains, List.mem_flatMap, List.mem_map, Finset.mem_toList,
          Finset.mem_univ, true_and]
        exact ⟨r, c₂, hc₂, rfl⟩
    refine ⟨(p, A, r) :: c₂, hchain, ?_⟩
    have hlen : c₁.length = α.length := tripleChains_length hc₁
    by_cases hpush : 2 ≤ α.length
    · have hnr : ¬ IsRegularRule (⟨some (p, A, r), tripleRuleRHS none c₁⟩ :
          ContextFreeRule V (Option (Q × U × Q))) := by
        rw [isRegularRule_tripleRuleRHS]; omega
      simpa [PDA.pushCost_eq_ite, hpush] using CFGDeriv.nonreg hr_mem hnr hrew hderiv
    · have hrg : IsRegularRule (⟨some (p, A, r), tripleRuleRHS none c₁⟩ :
          ContextFreeRule V (Option (Q × U × Q))) := by
        rw [isRegularRule_tripleRuleRHS]; omega
      simpa [PDA.pushCost_eq_ite, hpush] using CFGDeriv.reg hr_mem hrg hrew hderiv
  | @step_read p s q a w w' A α γ γ' k htr hrest ih =>
    intro hw' hγ'
    subst hw' hγ'
    rcases ih rfl rfl with ⟨c, hc, hderiv⟩
    rcases tripleChains_append_inv hc with ⟨r, c₁, c₂, rfl, hc₁, hc₂⟩
    have hr_mem : (⟨some (p, A, r), tripleRuleRHS (some a) c₁⟩ :
        ContextFreeRule V (Option (Q × U × Q))) ∈ (pdaToCFG P).rules :=
      (mem_pdaToCFG_rules P _).mpr (Or.inr ⟨p, some a, A, s, α, r, c₁, htr, hc₁, rfl⟩)
    have hrew : (⟨some (p, A, r), tripleRuleRHS (some a) c₁⟩ :
        ContextFreeRule V (pdaToCFG P).NT).Rewrites
        (((p, A, r) :: c₂).map fun t ↦ (.nonterminal (some t) : Symbol V (pdaToCFG P).NT))
        (.terminal a :: (c₁ ++ c₂).map fun t ↦
          (.nonterminal (some t) : Symbol V (pdaToCFG P).NT)) := by
      have h0 := ContextFreeRule.Rewrites.head
        (r := (⟨some (p, A, r), tripleRuleRHS (some a) c₁⟩ : ContextFreeRule V (pdaToCFG P).NT))
        (s := c₂.map fun t ↦ (.nonterminal (some t) : Symbol V (pdaToCFG P).NT))
      rw [List.map_cons, List.map_append]
      dsimp only [tripleRuleRHS] at h0
      rw [← List.cons_append]
      exact h0
    have hchain : (p, A, r) :: c₂ ∈ tripleChains p (A :: γ) q := by
      cases γ with
      | nil =>
        simp only [tripleChains] at hc₂
        split_ifs at hc₂ with hrq
        · subst hrq; simp only [List.mem_singleton] at hc₂; subst hc₂; simp [tripleChains]
        · simp at hc₂
      | cons B bs =>
        simp only [tripleChains, List.mem_flatMap, List.mem_map, Finset.mem_toList,
          Finset.mem_univ, true_and]
        exact ⟨r, c₂, hc₂, rfl⟩
    refine ⟨(p, A, r) :: c₂, hchain, ?_⟩
    have hderiv' : CFGDeriv (pdaToCFG P)
        (.terminal a :: (c₁ ++ c₂).map fun t ↦
          (.nonterminal (some t) : Symbol V (pdaToCFG P).NT))
        ((a :: w).map .terminal) k := by
      simpa [List.map_cons] using hderiv.append_left [.terminal a]
    have hlen : c₁.length = α.length := tripleChains_length hc₁
    by_cases hpush : 2 ≤ α.length
    · have hnr : ¬ IsRegularRule (⟨some (p, A, r), tripleRuleRHS (some a) c₁⟩ :
          ContextFreeRule V (Option (Q × U × Q))) := by
        rw [isRegularRule_tripleRuleRHS]; omega
      simpa [PDA.pushCost_eq_ite, hpush] using CFGDeriv.nonreg hr_mem hnr hrew hderiv'
    · have hrg : IsRegularRule (⟨some (p, A, r), tripleRuleRHS (some a) c₁⟩ :
          ContextFreeRule V (Option (Q × U × Q))) := by
        rw [isRegularRule_tripleRuleRHS]; omega
      simpa [PDA.pushCost_eq_ite, hpush] using CFGDeriv.reg hr_mem hrg hrew hderiv'

private lemma pdaToCFG_complete {Q V U : Type} [Fintype Q] [DecidableEq Q]
    [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    (P : PDA Q V U) {p q : Q} {w : List V} {γ : List U} {k : ℕ}
    (hr : P.Run p w γ q [] [] k) :
    ∃ c ∈ tripleChains p γ q,
      CFGDeriv (pdaToCFG P)
        (c.map fun t : Q × U × Q ↦ (.nonterminal (some t) : Symbol V (pdaToCFG P).NT))
        (w.map .terminal) k :=
  pdaToCFG_complete_aux P hr rfl rfl

private lemma pdaToCFG_sound_ind {Q V U : Type} [Fintype Q] [DecidableEq Q]
    [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] (P : PDA Q V U) :
    ∀ n : ℕ,
      (∀ {s : Symbol V (pdaToCFG P).NT} (t : ParseTree (pdaToCFG P) s), t.size ≤ n →
        (∀ p A q, s = .nonterminal (some (p, A, q)) →
          P.Run p t.yield [A] q [] [] t.nonregCount) ∧
        (s = .nonterminal none →
          ∃ q, P.Run P.start t.yield [P.initStack] q [] [] t.nonregCount)) ∧
      (∀ {ss : List (Symbol V (pdaToCFG P).NT)} (f : ParseForest (pdaToCFG P) ss), f.size ≤ n →
        ∀ (s : Q) (α : List U) (q : Q) (c : List (Q × U × Q)),
          c ∈ tripleChains s α q →
          ss = c.map (fun x ↦ (.nonterminal (some x) : Symbol V (pdaToCFG P).NT)) →
          P.Run s f.yield α q [] [] f.nonregCount) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    constructor
    · intro s t hsz
      cases t with
      | leaf _ => exact ⟨(fun _ _ _ h ↦ nomatch h), (fun h ↦ nomatch h)⟩
      | node r hr ch =>
        simp only [ParseTree.size_node] at hsz
        have hch_lt : ch.size < n := by omega
        simp only [ParseTree.yield_node, ParseTree.nonregCount_node]
        rcases (mem_pdaToCFG_rules P r).mp hr with
          ⟨q₀, hrEq⟩ | ⟨p₀, a, A₀, s₀, α, q₀, c, htr, hc, hrEq⟩
        · have hreg : IsRegularRule r := by
            rw [hrEq]
            exact (isRegularRule_iff _).mpr (Or.inr ⟨[], some (P.start, P.initStack, q₀), rfl⟩)
          have hch_out : r.output = [.nonterminal (some (P.start, P.initStack, q₀))] := by
            rw [hrEq]
          have hch_extract : ∀ {ss : List (Symbol V (pdaToCFG P).NT)}
              (f : ParseForest (pdaToCFG P) ss), f.size < n →
              ss = [.nonterminal (some (P.start, P.initStack, q₀))] →
              ∃ th : ParseTree (pdaToCFG P) (.nonterminal (some (P.start, P.initStack, q₀))),
                th.size < n ∧ f.yield = th.yield ∧ f.nonregCount = th.nonregCount := by
            intro ss f hf hss
            cases f with
            | nil => cases hss
            | cons th tt =>
              rcases List.cons.inj hss with ⟨h1, h2⟩
              subst h1; subst h2
              cases tt with
              | nil =>
                simp only [ParseForest.size_cons, ParseForest.size_nil] at hf
                exact ⟨th, by omega, by simp, by simp⟩
          rcases hch_extract ch hch_lt hch_out with ⟨th, hth_lt, hyl, hnc⟩
          constructor
          · intro _ _ _ h; rw [hrEq] at h; cases h
          · intro _
            have hrun := (ih th.size hth_lt).1 th le_rfl |>.1 P.start P.initStack q₀ rfl
            refine ⟨q₀, ?_⟩
            rw [hyl, hnc]; simpa [hreg] using hrun
        · have hlen : c.length = α.length := tripleChains_length hc
          have hcost : (if IsRegularRule r then 0 else 1) = PDA.pushCost α := by
            rw [hrEq]
            simp only [isRegularRule_tripleRuleRHS, PDA.pushCost_eq_ite, hlen]
            split_ifs <;> omega
          constructor
          · intro p A q hEq
            rw [hrEq] at hEq
            rcases Prod.mk.inj (Option.some.inj (Symbol.nonterminal.inj hEq)) with ⟨rfl, hAq⟩
            rcases Prod.mk.inj hAq with ⟨rfl, rfl⟩
            cases a with
            | none =>
              have hch_out : r.output = c.map (fun x ↦ (.nonterminal (some x) :
                  Symbol V (pdaToCFG P).NT)) := by
                rw [hrEq]; rfl
              have hrun := (ih ch.size hch_lt).2 ch le_rfl s₀ α q₀ c hc hch_out
              have hstep := PDA.Run.step_eps (γ := []) htr (by simpa using hrun)
              simpa [hcost, Nat.add_comm] using hstep
            | some x =>
              have hch_out : r.output = .terminal x :: c.map (fun t ↦ (.nonterminal (some t) :
                  Symbol V (pdaToCFG P).NT)) := by
                rw [hrEq]; rfl
              have hch_extract : ∀ {ss : List (Symbol V (pdaToCFG P).NT)}
                  (f : ParseForest (pdaToCFG P) ss), f.size < n →
                  ss = .terminal x :: c.map (fun t ↦ (.nonterminal (some t) :
                    Symbol V (pdaToCFG P).NT)) →
                  ∃ f' : ParseForest (pdaToCFG P)
                      (c.map (fun t ↦ (.nonterminal (some t) : Symbol V (pdaToCFG P).NT))),
                    f'.size < n ∧ f.yield = x :: f'.yield ∧ f.nonregCount = f'.nonregCount := by
                intro ss f hf hss
                cases f with
                | nil => cases hss
                | cons tl f' =>
                  rcases List.cons.inj hss with ⟨h1, h2⟩
                  subst h1; subst h2
                  cases tl with
                  | leaf _ =>
                    simp only [ParseForest.size_cons, ParseTree.size_leaf] at hf
                    exact ⟨f', by omega, by simp, by simp⟩
              rcases hch_extract ch hch_lt hch_out with ⟨ch', hch'_lt, hyl, hnc⟩
              have hrun := (ih ch'.size hch'_lt).2 ch' le_rfl s₀ α q₀ c hc rfl
              have hstep := PDA.Run.step_read (γ := []) htr (by simpa using hrun)
              rw [hyl, hnc]
              simpa [hcost, Nat.add_comm] using hstep
          · intro h; rw [hrEq] at h; cases h
    · intro ss f hsz s α q c hc hss
      cases f with
      | nil =>
        cases c with
        | nil =>
          cases α with
          | nil =>
            simp only [tripleChains] at hc
            split_ifs at hc with hsq
            · subst hsq; simpa using PDA.Run.refl s [] []
            · simp at hc
          | cons _ _ => have := tripleChains_length hc; simp at this
        | cons _ _ => cases hss
      | cons th tt =>
        simp only [ParseForest.size_cons] at hsz
        have hth_lt : th.size < n := by omega
        have htt_lt : tt.size < n := by omega
        cases c with
        | nil => cases hss
        | cons t cs =>
          rcases List.cons.inj hss with ⟨h1, h2⟩
          rcases t with ⟨p₁, B₁, r₁⟩
          cases α with
          | nil => have := tripleChains_length hc; simp at this
          | cons B rest =>
            cases rest with
            | nil =>
              simp only [tripleChains, List.mem_singleton, List.cons.injEq] at hc
              rcases hc with ⟨ht, rfl⟩
              rcases Prod.mk.inj ht with ⟨rfl, hBr⟩
              rcases Prod.mk.inj hBr with ⟨rfl, rfl⟩
              simp only [List.map_nil] at h2
              subst h2
              match tt with
              | .nil => simpa using ((ih th.size hth_lt).1 th le_rfl).1 p₁ B₁ r₁ h1
            | cons B' bs =>
              simp only [tripleChains, List.mem_flatMap, List.mem_map, Finset.mem_toList,
                Finset.mem_univ, true_and] at hc
              rcases hc with ⟨r', cs', hcs', hEq⟩
              rcases List.cons.inj hEq with ⟨ht, rfl⟩
              rcases Prod.mk.inj ht with ⟨rfl, hBr⟩
              rcases Prod.mk.inj hBr with ⟨rfl, rfl⟩
              have hr1 := (((ih th.size hth_lt).1 th le_rfl).1 s B r' h1).append_input tt.yield
              have hr2 := hr1.append_stack (B' :: bs)
              have hr3 := (ih tt.size htt_lt).2 tt le_rfl r' (B' :: bs) q cs' hcs' h2
              simpa using hr2.trans hr3

private lemma pdaToCFG_parseTree_sound {Q V U : Type} [Fintype Q] [DecidableEq Q]
    [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] (P : PDA Q V U)
    {s : Symbol V (pdaToCFG P).NT} (t : ParseTree (pdaToCFG P) s) :
    (∀ p A q, s = .nonterminal (some (p, A, q)) →
      P.Run p t.yield [A] q [] [] t.nonregCount) ∧
    (s = .nonterminal none →
      ∃ q, P.Run P.start t.yield [P.initStack] q [] [] t.nonregCount) :=
  (pdaToCFG_sound_ind P t.size).1 t le_rfl

/-- `PUSH_λ(f) ⊆ DNREG(f)` for any finite alphabet `V` (`main.tex:294`). -/
theorem push_lambda_subset_dnreg {V : Type} [Finite V] {f : ℕ → ℕ} :
    PUSH_lambda (V := V) f ⊆ DNREG (T := V) f := by
  classical
  have : Fintype V := Fintype.ofFinite V
  intro L hL
  rcases (mem_push_lambda_iff.mp hL) with ⟨Q, U, _, _, P, rfl, hbig⟩
  rw [mem_dnreg_iff]
  refine ⟨pdaToCFG P, ?_, ?_⟩
  · ext w
    change (pdaToCFG P).Derives _ _ ↔ _
    rw [derives_iff_exists_cfgDeriv, PDA.mem_langEmpty_iff]
    constructor
    · rintro ⟨k, hd⟩
      rcases cfgDeriv_iff_exists_parseTree.mp hd with ⟨t, rfl, rfl⟩
      rcases (pdaToCFG_parseTree_sound P t).2 rfl with ⟨q, hrun⟩
      exact ⟨q, t.nonregCount, hrun⟩
    · rintro ⟨q, k, hrun⟩
      rcases pdaToCFG_complete P hrun with ⟨c, hc, hderiv⟩
      simp only [tripleChains, List.mem_singleton] at hc
      subst hc
      have hr : (⟨none, [.nonterminal (some (P.start, P.initStack, q))]⟩ :
          ContextFreeRule V (Option (Q × U × Q))) ∈ (pdaToCFG P).rules :=
        (mem_pdaToCFG_rules P _).mpr (Or.inl ⟨q, rfl⟩)
      have hreg : IsRegularRule (⟨none, [.nonterminal (some (P.start, P.initStack, q))]⟩ :
          ContextFreeRule V (Option (Q × U × Q))) :=
        (isRegularRule_iff _).mpr (Or.inr ⟨[], some (P.start, P.initStack, q), rfl⟩)
      exact ⟨k, CFGDeriv.reg hr hreg ContextFreeRule.Rewrites.input_output hderiv⟩
  · have hword : ∀ w : List V, dnregWord (pdaToCFG P) w = P.pushWordEmpty w := by
      intro w
      by_cases hw : w ∈ P.langEmpty
      · have hwG : w ∈ (pdaToCFG P).language := by
          rcases (PDA.mem_langEmpty_iff P w).mp hw with ⟨q, k, hrun⟩
          rcases pdaToCFG_complete P hrun with ⟨c, hc, hderiv⟩
          simp only [tripleChains, List.mem_singleton] at hc; subst hc
          have hr : (⟨none, [.nonterminal (some (P.start, P.initStack, q))]⟩ :
              ContextFreeRule V (Option (Q × U × Q))) ∈ (pdaToCFG P).rules :=
            (mem_pdaToCFG_rules P _).mpr (Or.inl ⟨q, rfl⟩)
          have hreg : IsRegularRule (⟨none, [.nonterminal (some (P.start, P.initStack, q))]⟩ :
              ContextFreeRule V (Option (Q × U × Q))) :=
            (isRegularRule_iff _).mpr (Or.inr ⟨[], some (P.start, P.initStack, q), rfl⟩)
          exact derives_iff_exists_cfgDeriv.mpr
            ⟨k, CFGDeriv.reg hr hreg ContextFreeRule.Rewrites.input_output hderiv⟩
        apply le_antisymm
        · rcases P.exists_run_pushWordEmpty hw with ⟨q, hrun⟩
          rcases pdaToCFG_complete P hrun with ⟨c, hc, hderiv⟩
          simp only [tripleChains, List.mem_singleton] at hc; subst hc
          have hr : (⟨none, [.nonterminal (some (P.start, P.initStack, q))]⟩ :
              ContextFreeRule V (Option (Q × U × Q))) ∈ (pdaToCFG P).rules :=
            (mem_pdaToCFG_rules P _).mpr (Or.inl ⟨q, rfl⟩)
          have hreg : IsRegularRule (⟨none, [.nonterminal (some (P.start, P.initStack, q))]⟩ :
              ContextFreeRule V (Option (Q × U × Q))) :=
            (isRegularRule_iff _).mpr (Or.inr ⟨[], some (P.start, P.initStack, q), rfl⟩)
          exact dnregWord_le_of_deriv _
            (CFGDeriv.reg hr hreg ContextFreeRule.Rewrites.input_output hderiv)
        · rcases cfgDeriv_iff_exists_parseTree.mp (exists_deriv_dnregWord _ hwG) with ⟨t, hy, hc⟩
          rcases (pdaToCFG_parseTree_sound P t).2 rfl with ⟨q, hrun⟩
          rw [hy, hc] at hrun
          exact P.pushWordEmpty_le_of_run hrun
      · have hwG : w ∉ (pdaToCFG P).language := by
          intro h
          rcases derives_iff_exists_cfgDeriv.mp h with ⟨k, hd⟩
          rcases cfgDeriv_iff_exists_parseTree.mp hd with ⟨t, rfl, rfl⟩
          rcases (pdaToCFG_parseTree_sound P t).2 rfl with ⟨q, hrun⟩
          exact hw ((PDA.mem_langEmpty_iff P t.yield).mpr ⟨q, t.nonregCount, hrun⟩)
        rw [dnregWord_eq_zero_of_not_mem _ hwG, P.pushWordEmpty_eq_zero_of_not_mem hw]
    rw [isBigO_iff] at hbig ⊢
    rcases hbig with ⟨c, hc, n₀, hn₀, hle⟩
    refine ⟨c, hc, n₀, hn₀, fun n hn ↦ ?_⟩
    rw [dnregGrammar_le_iff]
    intro w hlen _
    rw [hword w]
    exact le_trans (hlen ▸ P.pushWordEmpty_le_pushEmpty w) (hle n hn)

end PushToCFG

/-! ### Reverse inclusion `DNREG(f) ⊆ PUSH_λ(f)` (`main.tex:294`) -/

section CFGToPush

variable {V : Type*}

private noncomputable def cfgActiveSyms (G : ContextFreeGrammar V) : Finset (Symbol V G.NT) := by
  classical
  exact insert (.nonterminal G.initial)
    (G.rules.biUnion fun r ↦ insert (.nonterminal r.input) r.output.toFinset)

private def cfgTermPrefix {T N : Type*} : List (Symbol T N) → List T
  | .terminal a :: rest => a :: cfgTermPrefix rest
  | _ => []

private def listSuffixes {α : Type*} : List α → List (List α)
  | [] => [[]]
  | a :: rest => (a :: rest) :: listSuffixes rest

private lemma mem_listSuffixes_self {α : Type*} (l : List α) : l ∈ listSuffixes l := by
  cases l <;> simp [listSuffixes]

private lemma mem_listSuffixes_tail {α : Type*} {a : α} {rest l : List α}
    (h : a :: rest ∈ listSuffixes l) : rest ∈ listSuffixes l := by
  induction l with
  | nil => simp [listSuffixes] at h
  | cons b bs ih =>
    simp only [listSuffixes, List.mem_cons] at h ⊢
    rcases h with h1 | h2
    · rcases List.cons.inj h1 with ⟨_, rfl⟩
      exact Or.inr (mem_listSuffixes_self rest)
    · exact Or.inr (ih h2)

private noncomputable def cfgBufFinset (G : ContextFreeGrammar V) : Finset (List V) := by
  classical
  exact insert [] (G.rules.biUnion fun r ↦ (listSuffixes (cfgTermPrefix r.output)).toFinset)

private lemma cfgTermPrefix_mem_buf (G : ContextFreeGrammar V) {r : ContextFreeRule V G.NT}
    (hr : r ∈ G.rules) : cfgTermPrefix r.output ∈ cfgBufFinset G := by
  classical
  simp only [cfgBufFinset, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset]
  exact Or.inr ⟨r, hr, mem_listSuffixes_self _⟩

private lemma cfgBuf_tail {G : ContextFreeGrammar V} {a : V} {rest : List V}
    (h : a :: rest ∈ cfgBufFinset G) : rest ∈ cfgBufFinset G := by
  classical
  simp only [cfgBufFinset, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset] at h ⊢
  rcases h with h0 | ⟨r, hr, hs⟩
  · cases h0
  · exact Or.inr ⟨r, hr, mem_listSuffixes_tail hs⟩

private lemma cfgTermPrefix_map_terminal {T N : Type*} (u : List T) :
    cfgTermPrefix (N := N) (u.map .terminal) = u := by
  induction u with
  | nil => rfl
  | cons a rest ih => simp [cfgTermPrefix, ih]

private lemma cfgTermPrefix_map_terminal_append_nt {T N : Type*} (u : List T) (B : N) :
    cfgTermPrefix (u.map Symbol.terminal ++ [.nonterminal B]) = u := by
  induction u with
  | nil => rfl
  | cons a rest ih => simp [cfgTermPrefix, ih]

private lemma cfgRule_output_mem_active {G : ContextFreeGrammar V} {r : ContextFreeRule V G.NT}
    (hr : r ∈ G.rules) {s : Symbol V G.NT} (hs : s ∈ r.output) : s ∈ cfgActiveSyms G := by
  classical
  simp only [cfgActiveSyms, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset]
  exact Or.inr ⟨r, hr, Or.inr hs⟩

private lemma cfgInitial_mem_active (G : ContextFreeGrammar V) :
    Symbol.nonterminal G.initial ∈ cfgActiveSyms G := by
  classical
  simp [cfgActiveSyms]

private def liftActiveList {G : ContextFreeGrammar V} :
    (l : List (Symbol V G.NT)) → (∀ s ∈ l, s ∈ cfgActiveSyms G) →
      List { s : Symbol V G.NT // s ∈ cfgActiveSyms G }
  | [], _ => []
  | s :: rest, h => ⟨s, h s (by simp)⟩ :: liftActiveList rest (fun x hx ↦ h x (by simp [hx]))

private lemma liftActiveList_map_val {G : ContextFreeGrammar V} (l : List (Symbol V G.NT))
    (h : ∀ s ∈ l, s ∈ cfgActiveSyms G) : (liftActiveList l h).map Subtype.val = l := by
  induction l with
  | nil => rfl
  | cons s rest ih => simp [liftActiveList, ih]

private lemma liftActiveList_length {G : ContextFreeGrammar V} (l : List (Symbol V G.NT))
    (h : ∀ s ∈ l, s ∈ cfgActiveSyms G) : (liftActiveList l h).length = l.length := by
  induction l with
  | nil => rfl
  | cons s rest ih => simp [liftActiveList, ih]

private noncomputable def cfgToPDA (G : ContextFreeGrammar V) :
    PDA (Option ({ u : List V // u ∈ cfgBufFinset G } × Bool)) V
      { s : Symbol V G.NT // s ∈ cfgActiveSyms G } where
  start := none
  initStack := ⟨.nonterminal G.initial, cfgInitial_mem_active G⟩
  accept := Set.univ
  trans st a sym := by
    classical
    exact match st, a with
    | none, some x =>
        if sym.val = .terminal x then {(none, [])} else ∅
    | none, none =>
        match sym.val with
        | .terminal _ => ∅
        | .nonterminal A =>
            G.rules.attach.biUnion fun ⟨r, hr⟩ ↦
              if r.input = A then
                if IsRegularRule r then
                  match r.output.getLast? with
                  | some (.nonterminal B) =>
                      if hB : Symbol.nonterminal B ∈ cfgActiveSyms G then
                        {(some (⟨cfgTermPrefix r.output, cfgTermPrefix_mem_buf G hr⟩, false),
                          [⟨.nonterminal B, hB⟩])}
                      else ∅
                  | _ =>
                      if cfgTermPrefix r.output = [] then {(none, [])}
                      else {(some (⟨cfgTermPrefix r.output, cfgTermPrefix_mem_buf G hr⟩, true),
                        [sym])}
                else
                  {(none, liftActiveList r.output (fun s hs ↦ cfgRule_output_mem_active hr hs))}
              else ∅
    | some (⟨[], _⟩, true), none => {(none, [])}
    | some (⟨[], _⟩, false), none => {(none, [sym])}
    | some (⟨[], _⟩, _), some _ => ∅
    | some (⟨b :: rest, hu⟩, popAfter), some x =>
        if x = b then {(some (⟨rest, cfgBuf_tail hu⟩, popAfter), [sym])} else ∅
    | some (⟨_ :: _, _⟩, _), none => ∅

private lemma not_isRegularRule_length_ge_two {T N : Type*} {r : ContextFreeRule T N}
    (hnr : ¬ IsRegularRule r) : 2 ≤ r.output.length := by
  by_contra hlt
  apply hnr
  rw [isRegularRule_iff]
  cases h : r.output with
  | nil => exact Or.inl ⟨[], rfl⟩
  | cons s rest =>
    cases rest with
    | nil =>
      cases s with
      | terminal a => exact Or.inl ⟨[a], rfl⟩
      | nonterminal B => exact Or.inr ⟨[], B, rfl⟩
    | cons _ _ => simp [h] at hlt

private lemma regularRule_output_of_getLast_nt {T N : Type*} {r : ContextFreeRule T N}
    (hreg : IsRegularRule r) {B : N} (hlast : r.output.getLast? = some (.nonterminal B)) :
    r.output = (cfgTermPrefix r.output).map .terminal ++ [.nonterminal B] := by
  rcases (isRegularRule_iff r).mp hreg with ⟨u, hu⟩ | ⟨u, B', hu⟩
  · rw [hu] at hlast
    cases u with
    | nil => simp at hlast
    | cons a as =>
      have : ((a :: as).map (Symbol.terminal (N := N))).getLast? =
          some (.terminal ((a :: as).getLast (by simp))) := by
        rw [List.getLast?_eq_some_getLast (by simp), List.getLast_map (by simp)]
      rw [this] at hlast; cases hlast
  · rw [hu] at hlast ⊢
    simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
      Option.some.injEq, Symbol.nonterminal.injEq] at hlast
    subst hlast
    rw [cfgTermPrefix_map_terminal_append_nt]

private lemma regularRule_output_of_getLast_not_nt {T N : Type*} {r : ContextFreeRule T N}
    (hreg : IsRegularRule r) (hlast : ∀ B, r.output.getLast? ≠ some (.nonterminal B)) :
    r.output = (cfgTermPrefix r.output).map .terminal := by
  rcases (isRegularRule_iff r).mp hreg with ⟨u, hu⟩ | ⟨u, B, hu⟩
  · rw [hu, cfgTermPrefix_map_terminal]
  · exfalso
    apply hlast B
    rw [hu, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]

private lemma cfgToPDA_drainBuf_true (G : ContextFreeGrammar V)
    (u : List V) (hu : u ∈ cfgBufFinset G) (sym : { s : Symbol V G.NT // s ∈ cfgActiveSyms G }) :
    (cfgToPDA G).Run (some (⟨u, hu⟩, true)) u [sym] none [] [] 0 := by
  induction u with
  | nil =>
    have htr : (none, []) ∈ (cfgToPDA G).trans (some (⟨[], hu⟩, true)) none sym := by
      simp [cfgToPDA]
    simpa [PDA.pushCost_eq_ite] using PDA.Run.step_eps htr (PDA.Run.refl _ _ _)
  | cons b rest ih =>
    have htr : (some (⟨rest, cfgBuf_tail hu⟩, true), [sym]) ∈
        (cfgToPDA G).trans (some (⟨b :: rest, hu⟩, true)) (some b) sym := by
      simp [cfgToPDA]
    simpa [PDA.pushCost_eq_ite] using PDA.Run.step_read htr (ih (cfgBuf_tail hu))

private lemma cfgToPDA_drainBuf_false (G : ContextFreeGrammar V)
    (u : List V) (hu : u ∈ cfgBufFinset G) (sym : { s : Symbol V G.NT // s ∈ cfgActiveSyms G }) :
    (cfgToPDA G).Run (some (⟨u, hu⟩, false)) u [sym] none [] [sym] 0 := by
  induction u with
  | nil =>
    have htr : (none, [sym]) ∈ (cfgToPDA G).trans (some (⟨[], hu⟩, false)) none sym := by
      simp [cfgToPDA]
    simpa [PDA.pushCost_eq_ite] using PDA.Run.step_eps htr (PDA.Run.refl _ _ _)
  | cons b rest ih =>
    have htr : (some (⟨rest, cfgBuf_tail hu⟩, false), [sym]) ∈
        (cfgToPDA G).trans (some (⟨b :: rest, hu⟩, false)) (some b) sym := by
      simp [cfgToPDA]
    simpa [PDA.pushCost_eq_ite] using PDA.Run.step_read htr (ih (cfgBuf_tail hu))

mutual
  private lemma cfgToPDA_parseTree_complete (G : ContextFreeGrammar V) :
      ∀ {s : Symbol V G.NT} (t : ParseTree G s) (hs : s ∈ cfgActiveSyms G),
        (cfgToPDA G).Run none t.yield [⟨s, hs⟩] none [] [] t.nonregCount
    | _, .leaf a, ha => by
      have htr : (none, []) ∈ (cfgToPDA G).trans none (some a) ⟨.terminal a, ha⟩ := by
        simp [cfgToPDA]
      simpa [PDA.pushCost_eq_ite] using PDA.Run.step_read htr (PDA.Run.refl _ _ _)
    | _, .node r hr ch, hA => by
      have hch_mem : ∀ s ∈ r.output, s ∈ cfgActiveSyms G := fun s hs ↦
        cfgRule_output_mem_active hr hs
      by_cases hreg : IsRegularRule r
      · rcases (isRegularRule_iff r).mp hreg with ⟨u, hu⟩ | ⟨u, B, hu⟩
        · have hpref : cfgTermPrefix r.output = u := by rw [hu, cfgTermPrefix_map_terminal]
          have hlast_not_nt : ∀ B, r.output.getLast? ≠ some (.nonterminal B) := by
            intro B h
            rw [hu] at h
            cases u with
            | nil => simp at h
            | cons a as =>
              have h1 : ((a :: as).map (Symbol.terminal (N := G.NT))).getLast? =
                  some (.terminal ((a :: as).getLast (by simp))) := by
                rw [List.getLast?_eq_some_getLast (by simp), List.getLast_map (by simp)]
              rw [h1] at h; cases h
          have hch_info : ∀ (l : List V) (f : ParseForest G (l.map .terminal)),
              f.yield = l ∧ f.nonregCount = 0 := by
            intro l; induction l with
            | nil => intro f; cases f; exact ⟨by simp, by simp⟩
            | cons x xs ihx =>
              intro f; cases f with
              | cons th tt =>
                cases th with
                | leaf _ =>
                  rcases ihx tt with ⟨hy, hc⟩
                  exact ⟨by simp [hy], by simp [hc]⟩
          have ⟨hy, hc⟩ : ch.yield = u ∧ ch.nonregCount = 0 := by
            revert ch; rw [hu]; intro ch; exact hch_info u ch
          simp only [ParseTree.yield_node, ParseTree.nonregCount_node, hreg, ↓reduceIte,
            zero_add, hy, hc]
          by_cases hu0 : u = []
          · subst hu0
            have htr : (none, []) ∈ (cfgToPDA G).trans none none ⟨.nonterminal r.input, hA⟩ := by
              classical
              simp only [cfgToPDA, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
              refine ⟨r, hr, ?_⟩
              rw [ite_eq_left rfl, ite_eq_left hreg]
              cases hl : r.output.getLast? with
              | none => simp [hpref]
              | some sym =>
                cases sym with
                | terminal _ => simp [hpref]
                | nonterminal B => exact absurd hl (hlast_not_nt B)
            simpa [PDA.pushCost_eq_ite] using PDA.Run.step_eps htr (PDA.Run.refl _ _ _)
          · have hu_buf : u ∈ cfgBufFinset G := hpref ▸ cfgTermPrefix_mem_buf G hr
            have htr : (some (⟨u, hu_buf⟩, true), [⟨.nonterminal r.input, hA⟩]) ∈
                (cfgToPDA G).trans none none ⟨.nonterminal r.input, hA⟩ := by
              classical
              simp only [cfgToPDA, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
              refine ⟨r, hr, ?_⟩
              rw [ite_eq_left rfl, ite_eq_left hreg]
              cases hl : r.output.getLast? with
              | none => simp [hpref, hu0]
              | some sym =>
                cases sym with
                | terminal _ => simp [hpref, hu0]
                | nonterminal B => exact absurd hl (hlast_not_nt B)
            have hdrain := cfgToPDA_drainBuf_true G u hu_buf ⟨.nonterminal r.input, hA⟩
            simpa [PDA.pushCost_eq_ite] using PDA.Run.step_eps htr hdrain
        · have hpref : cfgTermPrefix r.output = u := by
            rw [hu, cfgTermPrefix_map_terminal_append_nt]
          have hB_mem : Symbol.nonterminal B ∈ cfgActiveSyms G :=
            cfgRule_output_mem_active hr (by rw [hu]; simp)
          have hu_buf : u ∈ cfgBufFinset G := hpref ▸ cfgTermPrefix_mem_buf G hr
          have hlast : r.output.getLast? = some (.nonterminal B) := by
            rw [hu, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast?_singleton]
          have htr : (some (⟨u, hu_buf⟩, false), [⟨.nonterminal B, hB_mem⟩]) ∈
              (cfgToPDA G).trans none none ⟨.nonterminal r.input, hA⟩ := by
            classical
            simp only [cfgToPDA, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
            refine ⟨r, hr, ?_⟩
            rw [ite_eq_left rfl, ite_eq_left hreg, hlast]
            dsimp only
            rw [dite_eq_left hB_mem]
            simp [hpref]
          have hch_split : ∀ (l : List V) (f : ParseForest G (l.map .terminal ++ [.nonterminal B]))
              (hf : ∀ s ∈ l.map Symbol.terminal ++ [.nonterminal B], s ∈ cfgActiveSyms G),
              (cfgToPDA G).Run none f.yield (liftActiveList _ hf) none [] [] f.nonregCount →
              ∃ wB, f.yield = l ++ wB ∧
                (cfgToPDA G).Run none wB [⟨.nonterminal B, hB_mem⟩] none [] [] f.nonregCount := by
            intro l
            induction l with
            | nil => intro f _ hrun; exact ⟨f.yield, rfl, hrun⟩
            | cons x xs ihx =>
              intro f hf hrun
              cases f with
              | cons th tt =>
                cases th with
                | leaf _ =>
                  have hrun' : (cfgToPDA G).Run none (x :: tt.yield)
                      (⟨.terminal x, hf _ (by simp)⟩ ::
                        liftActiveList (xs.map .terminal ++ [.nonterminal B])
                          (fun s hs ↦ hf s (by simp [hs])))
                      none [] [] tt.nonregCount := by
                    simpa [liftActiveList] using hrun
                  generalize hst : (none : Option _) = st at hrun'
                  generalize hw0 : x :: tt.yield = w0 at hrun'
                  generalize hk0 : tt.nonregCount = k0 at hrun'
                  generalize hσ0 : (⟨Symbol.terminal x, hf _ (by simp)⟩ ::
                      liftActiveList (xs.map .terminal ++ [.nonterminal B])
                        (fun s hs ↦ hf s (by simp [hs]))) = σ0 at hrun'
                  cases hrun' with
                  | refl => cases hσ0
                  | step_eps htr0 _ => subst hst; cases hσ0; simp [cfgToPDA] at htr0
                  | step_read htr0 hrest0 =>
                    subst hst
                    rcases List.cons.inj hw0 with ⟨rfl, rfl⟩
                    rcases List.cons.inj hσ0 with ⟨rfl, rfl⟩
                    simp only [cfgToPDA, ↓reduceIte, Finset.mem_singleton, Prod.mk.injEq] at htr0
                    rcases htr0 with ⟨rfl, rfl⟩
                    have hrest1 : (cfgToPDA G).Run none tt.yield
                        (liftActiveList (xs.map .terminal ++ [.nonterminal B])
                          (fun s hs ↦ hf s (by simp [hs]))) none [] [] tt.nonregCount := by
                      rw [hk0]; simpa [PDA.pushCost_eq_ite] using hrest0
                    rcases ihx tt _ hrest1 with ⟨wB, hyB, hrunB⟩
                    exact ⟨wB, by simp [hyB], by simpa using hrunB⟩
          have hrun_ch := cfgToPDA_parseForest_complete G ch hch_mem
          have ⟨wB, hyB, hrunB⟩ : ∃ wB, ch.yield = u ++ wB ∧
              (cfgToPDA G).Run none wB [⟨.nonterminal B, hB_mem⟩] none [] [] ch.nonregCount := by
            revert ch hch_mem hrun_ch
            rw [hu]
            intro ch hch_mem hrun_ch
            exact hch_split u ch hch_mem hrun_ch
          have hdrain :=
            (cfgToPDA_drainBuf_false G u hu_buf ⟨.nonterminal B, hB_mem⟩).append_input wB
          have hcomb := hdrain.trans hrunB
          simp only [ParseTree.yield_node, ParseTree.nonregCount_node, hreg, ↓reduceIte,
            zero_add, hyB]
          simpa [PDA.pushCost_eq_ite, zero_add] using PDA.Run.step_eps htr hcomb
      · have hlen : 2 ≤ r.output.length := not_isRegularRule_length_ge_two hreg
        have htr : (none, liftActiveList r.output hch_mem) ∈
            (cfgToPDA G).trans none none ⟨.nonterminal r.input, hA⟩ := by
          classical
          simp only [cfgToPDA, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
          refine ⟨r, hr, ?_⟩
          rw [ite_eq_left rfl, ite_eq_right hreg]; simp
        have hcost : PDA.pushCost (liftActiveList r.output hch_mem) = 1 := by
          simp [PDA.pushCost_eq_ite, liftActiveList_length, hlen]
        have hrun := PDA.Run.step_eps (γ := []) htr
          (by simpa [List.append_nil] using cfgToPDA_parseForest_complete G ch hch_mem)
        simp only [ParseTree.yield_node, ParseTree.nonregCount_node, hreg, ↓reduceIte]
        simpa [hcost, Nat.add_comm] using hrun

  private lemma cfgToPDA_parseForest_complete (G : ContextFreeGrammar V) :
      ∀ {ss : List (Symbol V G.NT)} (f : ParseForest G ss) (hss : ∀ s ∈ ss, s ∈ cfgActiveSyms G),
        (cfgToPDA G).Run none f.yield (liftActiveList ss hss) none [] [] f.nonregCount
    | _, .nil, _ => by simpa [liftActiveList] using PDA.Run.refl none [] []
    | _ :: ss', .cons th tt, hss => by
      have hss' : ∀ s ∈ ss', s ∈ cfgActiveSyms G := fun s hs ↦ hss s (List.mem_cons_of_mem _ hs)
      have h1 := (cfgToPDA_parseTree_complete G th (hss _ (List.mem_cons_self))).append_input
        tt.yield
      have h2 := h1.append_stack (liftActiveList ss' hss')
      have h3 := cfgToPDA_parseForest_complete G tt hss'
      simpa [liftActiveList] using h2.trans h3
end

private def cfgToPDAInv (G : ContextFreeGrammar V)
    (st : Option ({ u : List V // u ∈ cfgBufFinset G } × Bool))
    (w : List V) (σ : List { s : Symbol V G.NT // s ∈ cfgActiveSyms G }) (k : ℕ) : Prop :=
  match st with
  | none => CFGDeriv G (σ.map Subtype.val) (w.map .terminal) k
  | some (⟨u, _⟩, true) =>
      ∀ sym rest, σ = sym :: rest →
        ∃ w', w = u ++ w' ∧ CFGDeriv G (rest.map Subtype.val) (w'.map .terminal) k
  | some (⟨u, _⟩, false) =>
      σ ≠ [] → ∃ w', w = u ++ w' ∧ CFGDeriv G (σ.map Subtype.val) (w'.map .terminal) k

private lemma cfgToPDA_sound_aux (G : ContextFreeGrammar V)
    {st st' : Option ({ u : List V // u ∈ cfgBufFinset G } × Bool)}
    {w w' : List V} {σ σ' : List { s : Symbol V G.NT // s ∈ cfgActiveSyms G }} {k : ℕ}
    (hr : (cfgToPDA G).Run st w σ st' w' σ' k) :
    w' = [] → σ' = [] → cfgToPDAInv G st w σ k := by
  induction hr with
  | refl st w σ =>
    intro hw' hσ'
    subst hw' hσ'
    cases st with
    | none => exact CFGDeriv.refl []
    | some p =>
      rcases p with ⟨⟨u, hu⟩, b⟩
      cases b with
      | true => intro _ _ h; cases h
      | false => intro h; exact absurd rfl h
  | @step_eps st₁ s st₂ w w' sym α rest σ' k htr hrest ih =>
    intro hw' hσ'
    have ih' := ih hw' hσ'
    cases st₁ with
    | none =>
      cases hsym : sym.val with
      | terminal a => simp [cfgToPDA, hsym] at htr
      | nonterminal A =>
        classical
        simp only [cfgToPDA, hsym, Finset.mem_biUnion, Finset.mem_attach, true_and,
          Subtype.exists] at htr
        rcases htr with ⟨r, hr, htr⟩
        by_cases hinput : r.input = A
        · rw [ite_eq_left hinput] at htr
          subst hinput
          by_cases hreg : IsRegularRule r
          · rw [ite_eq_left hreg] at htr
            cases hlast : r.output.getLast? with
            | none =>
              rw [hlast] at htr
              dsimp only at htr
              have hrout := regularRule_output_of_getLast_not_nt hreg (by simp [hlast])
              by_cases hpref0 : cfgTermPrefix r.output = []
              · rw [ite_eq_left hpref0] at htr
                rcases Prod.mk.inj (Finset.mem_singleton.mp htr) with ⟨rfl, rfl⟩
                rw [hpref0, List.map_nil] at hrout
                have hrew : r.Rewrites (Symbol.nonterminal r.input :: rest.map Subtype.val)
                    (rest.map Subtype.val) := by
                  simpa [hrout] using
                    (ContextFreeRule.Rewrites.head (r := r) (s := rest.map Subtype.val))
                simpa [cfgToPDAInv, hsym, PDA.pushCost_eq_ite] using CFGDeriv.reg hr hreg hrew ih'
              · rw [ite_eq_right hpref0] at htr
                rcases Prod.mk.inj (Finset.mem_singleton.mp htr) with ⟨rfl, rfl⟩
                rcases ih' sym rest rfl with ⟨w₀, rfl, hd⟩
                have hrew : r.Rewrites (Symbol.nonterminal r.input :: rest.map Subtype.val)
                    ((cfgTermPrefix r.output).map .terminal ++ rest.map Subtype.val) := by
                  have h0 := ContextFreeRule.Rewrites.head (r := r) (s := rest.map Subtype.val)
                  rwa [hrout] at h0
                have hd' : CFGDeriv G
                    ((cfgTermPrefix r.output).map .terminal ++ rest.map Subtype.val)
                    ((cfgTermPrefix r.output ++ w₀).map .terminal) k := by
                  simpa [List.map_append] using
                    hd.append_left ((cfgTermPrefix r.output).map .terminal)
                simpa [cfgToPDAInv, hsym, PDA.pushCost_eq_ite] using CFGDeriv.reg hr hreg hrew hd'
            | some x =>
              rw [hlast] at htr
              cases x with
              | terminal a =>
                dsimp only at htr
                have hrout := regularRule_output_of_getLast_not_nt hreg (by simp [hlast])
                by_cases hpref0 : cfgTermPrefix r.output = []
                · rw [ite_eq_left hpref0] at htr
                  rcases Prod.mk.inj (Finset.mem_singleton.mp htr) with ⟨rfl, rfl⟩
                  rw [hpref0, List.map_nil] at hrout
                  have hrew : r.Rewrites (Symbol.nonterminal r.input :: rest.map Subtype.val)
                      (rest.map Subtype.val) := by
                    simpa [hrout] using
                      (ContextFreeRule.Rewrites.head (r := r) (s := rest.map Subtype.val))
                  simpa [cfgToPDAInv, hsym, PDA.pushCost_eq_ite] using CFGDeriv.reg hr hreg hrew ih'
                · rw [ite_eq_right hpref0] at htr
                  rcases Prod.mk.inj (Finset.mem_singleton.mp htr) with ⟨rfl, rfl⟩
                  rcases ih' sym rest rfl with ⟨w₀, rfl, hd⟩
                  have hrew : r.Rewrites (Symbol.nonterminal r.input :: rest.map Subtype.val)
                      ((cfgTermPrefix r.output).map .terminal ++ rest.map Subtype.val) := by
                    have h0 := ContextFreeRule.Rewrites.head (r := r) (s := rest.map Subtype.val)
                    rwa [hrout] at h0
                  have hd' : CFGDeriv G
                      ((cfgTermPrefix r.output).map .terminal ++ rest.map Subtype.val)
                      ((cfgTermPrefix r.output ++ w₀).map .terminal) k := by
                    simpa [List.map_append] using
                      hd.append_left ((cfgTermPrefix r.output).map .terminal)
                  simpa [cfgToPDAInv, hsym, PDA.pushCost_eq_ite] using CFGDeriv.reg hr hreg hrew hd'
              | nonterminal B =>
                dsimp only at htr
                by_cases hB : Symbol.nonterminal B ∈ cfgActiveSyms G
                · rw [dite_eq_left hB] at htr
                  rcases Prod.mk.inj (Finset.mem_singleton.mp htr) with ⟨rfl, rfl⟩
                  rcases ih' (by simp) with ⟨w₀, rfl, hd⟩
                  have hrout := regularRule_output_of_getLast_nt hreg hlast
                  have hrew : r.Rewrites (Symbol.nonterminal r.input :: rest.map Subtype.val)
                      ((cfgTermPrefix r.output).map .terminal ++
                        .nonterminal B :: rest.map Subtype.val) := by
                    have h0 := ContextFreeRule.Rewrites.head (r := r) (s := rest.map Subtype.val)
                    rw [hrout, List.append_assoc] at h0
                    exact h0
                  have hd' : CFGDeriv G
                      ((cfgTermPrefix r.output).map .terminal ++
                        .nonterminal B :: rest.map Subtype.val)
                      ((cfgTermPrefix r.output ++ w₀).map .terminal) k := by
                    simpa [List.map_append] using
                      hd.append_left ((cfgTermPrefix r.output).map .terminal)
                  simpa [cfgToPDAInv, hsym, PDA.pushCost_eq_ite] using CFGDeriv.reg hr hreg hrew hd'
                · rw [dite_eq_right hB] at htr; simp at htr
          · rw [ite_eq_right hreg] at htr
            rcases Prod.mk.inj (Finset.mem_singleton.mp htr) with ⟨rfl, rfl⟩
            have hlen : 2 ≤ r.output.length := not_isRegularRule_length_ge_two hreg
            have hcost : PDA.pushCost
                (liftActiveList r.output (fun s hs ↦ cfgRule_output_mem_active hr hs)) = 1 := by
              simp [PDA.pushCost_eq_ite, liftActiveList_length, hlen]
            have hrew : r.Rewrites (Symbol.nonterminal r.input :: rest.map Subtype.val)
                (r.output ++ rest.map Subtype.val) :=
              ContextFreeRule.Rewrites.head (r := r) (s := rest.map Subtype.val)
            have hmap : (liftActiveList r.output (fun s hs ↦ cfgRule_output_mem_active hr hs) ++
                rest).map Subtype.val = r.output ++ rest.map Subtype.val := by
              rw [List.map_append, liftActiveList_map_val]
            dsimp only [cfgToPDAInv] at ih' ⊢
            rw [hmap] at ih'
            simpa [hsym, hcost] using CFGDeriv.nonreg hr hreg hrew ih'
        · rw [ite_eq_right hinput] at htr; simp at htr
    | some p =>
      rcases p with ⟨⟨u, hu⟩, popAfter⟩
      cases u with
      | nil =>
        cases popAfter with
        | true =>
          simp only [cfgToPDA, Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, rfl⟩
          intro sym' rest' hEq
          rcases List.cons.inj hEq with ⟨rfl, rfl⟩
          exact ⟨w, rfl, by simpa [cfgToPDAInv, PDA.pushCost_eq_ite] using ih'⟩
        | false =>
          simp only [cfgToPDA, Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, rfl⟩
          intro _
          exact ⟨w, rfl, by simpa [cfgToPDAInv, PDA.pushCost_eq_ite] using ih'⟩
      | cons _ _ => simp [cfgToPDA] at htr
  | @step_read st₁ s st₂ a w w' sym α rest σ' k htr hrest ih =>
    intro hw' hσ'
    have ih' := ih hw' hσ'
    cases st₁ with
    | none =>
      classical
      simp only [cfgToPDA] at htr
      split_ifs at htr with hsym
      · rcases Prod.mk.inj (Finset.mem_singleton.mp htr) with ⟨rfl, rfl⟩
        simpa [cfgToPDAInv, hsym, PDA.pushCost_eq_ite, List.map_cons] using
          ih'.append_left [.terminal a]
      · simp at htr
    | some p =>
      rcases p with ⟨⟨u, hu⟩, popAfter⟩
      cases u with
      | nil => simp [cfgToPDA] at htr
      | cons b bs =>
        classical
        simp only [cfgToPDA] at htr
        split_ifs at htr with hab
        · subst hab
          rcases Prod.mk.inj (Finset.mem_singleton.mp htr) with ⟨rfl, rfl⟩
          cases popAfter with
          | true =>
            intro sym' rest' hEq
            rcases List.cons.inj hEq with ⟨rfl, rfl⟩
            rcases ih' sym rest rfl with ⟨w₀, rfl, hd⟩
            exact ⟨w₀, rfl, by simpa [PDA.pushCost_eq_ite] using hd⟩
          | false =>
            intro _
            rcases ih' (by simp) with ⟨w₀, rfl, hd⟩
            exact ⟨w₀, rfl, by simpa [PDA.pushCost_eq_ite] using hd⟩
        · simp at htr

private lemma cfgToPDA_sound (G : ContextFreeGrammar V)
    {st' : Option ({ u : List V // u ∈ cfgBufFinset G } × Bool)}
    {w : List V} {σ : List { s : Symbol V G.NT // s ∈ cfgActiveSyms G }} {k : ℕ}
    (hr : (cfgToPDA G).Run none w σ st' [] [] k) :
    CFGDeriv G (σ.map Subtype.val) (w.map .terminal) k :=
  cfgToPDA_sound_aux G hr rfl rfl

/-- `DNREG(f) ⊆ PUSH_λ(f)` (`main.tex:294`). -/
theorem dnreg_subset_push_lambda {V : Type} [Finite V] {f : ℕ → ℕ} :
    DNREG (T := V) f ⊆ PUSH_lambda (V := V) f := by
  intro L hL
  rcases (mem_dnreg_iff.mp hL) with ⟨G, rfl, hbig⟩
  rw [mem_push_lambda_iff]
  refine ⟨Option ({ u : List V // u ∈ cfgBufFinset G } × Bool),
    { s : Symbol V G.NT // s ∈ cfgActiveSyms G }, inferInstance, inferInstance, cfgToPDA G, ?_, ?_⟩
  · ext w
    rw [PDA.mem_langEmpty_iff]
    change (∃ q k, (cfgToPDA G).Run none w [⟨.nonterminal G.initial, _⟩] q [] [] k) ↔
      G.Derives _ _
    rw [derives_iff_exists_cfgDeriv]
    constructor
    · rintro ⟨q, k, hrun⟩
      exact ⟨k, by simpa using cfgToPDA_sound G hrun⟩
    · rintro ⟨k, hd⟩
      rcases cfgDeriv_iff_exists_parseTree.mp hd with ⟨t, rfl, rfl⟩
      exact ⟨none, t.nonregCount, cfgToPDA_parseTree_complete G t (cfgInitial_mem_active G)⟩
  · have hword : ∀ w : List V, (cfgToPDA G).pushWordEmpty w = dnregWord G w := by
      intro w
      by_cases hw : w ∈ G.language
      · have hwP : w ∈ (cfgToPDA G).langEmpty := by
          rcases derives_iff_exists_cfgDeriv.mp hw with ⟨k, hd⟩
          rcases cfgDeriv_iff_exists_parseTree.mp hd with ⟨t, rfl, rfl⟩
          exact (PDA.mem_langEmpty_iff (cfgToPDA G) t.yield).mpr
            ⟨none, t.nonregCount, cfgToPDA_parseTree_complete G t (cfgInitial_mem_active G)⟩
        apply le_antisymm
        · rcases cfgDeriv_iff_exists_parseTree.mp (exists_deriv_dnregWord G hw) with ⟨t, hy, hc⟩
          have hrun := cfgToPDA_parseTree_complete G t (cfgInitial_mem_active G)
          rw [hy, hc] at hrun
          exact (cfgToPDA G).pushWordEmpty_le_of_run hrun
        · rcases (cfgToPDA G).exists_run_pushWordEmpty hwP with ⟨q, hrun⟩
          exact dnregWord_le_of_deriv G (by simpa [cfgToPDA] using cfgToPDA_sound G hrun)
      · have hwP : w ∉ (cfgToPDA G).langEmpty := by
          intro h
          rcases (PDA.mem_langEmpty_iff (cfgToPDA G) w).mp h with ⟨q, k, hrun⟩
          exact hw (derives_iff_exists_cfgDeriv.mpr
            ⟨k, by simpa [cfgToPDA] using cfgToPDA_sound G hrun⟩)
        rw [(cfgToPDA G).pushWordEmpty_eq_zero_of_not_mem hwP, dnregWord_eq_zero_of_not_mem G hw]
    rw [isBigO_iff] at hbig ⊢
    rcases hbig with ⟨c, hc, n₀, hn₀, hle⟩
    refine ⟨c, hc, n₀, hn₀, fun n hn ↦ ?_⟩
    rw [PDA.pushEmpty_le_iff]
    intro w hlen
    rw [hword w]
    have hne : w ≠ [] := by intro h0; rw [h0] at hlen; simp at hlen; omega
    exact le_trans (hlen ▸ dnregWord_le_dnregGrammar G hne) (hle n hn)

/-- **Equality `PUSH_λ(f) = DNREG(f)` (`main.tex:294`)**: for any finite alphabet `V`, the
empty-stack push complexity class `PUSH_λ(f)` equals `DNREG(f)`. -/
theorem push_lambda_eq_dnreg {V : Type} [Finite V] (f : ℕ → ℕ) :
    PUSH_lambda (V := V) f = DNREG (T := V) f :=
  Set.Subset.antisymm push_lambda_subset_dnreg dnreg_subset_push_lambda

/-- **Equality `PUSH_f(f) = DNREG(f)` (`main.tex:290-294`)**: for any finite alphabet `V`, the
final-state push complexity class `PUSH_f(f)` equals `DNREG(f)`. -/
theorem push_f_eq_dnreg {V : Type} [Finite V] (f : ℕ → ℕ) :
    PUSH_f (V := V) f = DNREG (T := V) f :=
  (push_lambda_eq_push_f f).symm.trans (push_lambda_eq_dnreg f)

end CFGToPush

end Papers.arxiv_2309_02749
