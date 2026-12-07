module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann Disser, Nils Mosis, "A unified worst
   case for classical simplex and policy iteration pivot rules", arXiv:2309.14034 (v2),
   https://arxiv.org/abs/2309.14034. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14034.BlandEvenPhases
public import Papers.arxiv_2309_14034.BlandOddPhases

/-!
# Bland Odd Canonical Phases, Exponential Bound, and Observations 15–16

This module completes Section 3 of Disser and Mosis (`arXiv:2309.14034v2`):
* **Lemma 13** (`bland_applies_odd_can_phases`): Bland's
  pivot rule executes all 7 odd canonical phases from `canonicalPolicy n hn x` to `x + 1`.
* **Theorem 14** (`bland_exp_on_B`): from `π₀`, Bland's pivot rule visits
  every canonical policy `π_x` (`x < 2 ^ n`) and then steps via `stay(n - 1)` to `optBlandPolicy`,
  performing at least `2 ^ n` switches (`blandFullTrace`).
* **Observation 15** (`obs_red_costs_in_ai`) and **Observation 16**
  (`obs_only_one_travel_improving`), together with the step
  classification and higher-vertex-revisit property along `blandFullTrace`.

## Source correspondence

* `main_arXiv.tex`: Lemma 13 (`lines 954-1400`), Theorem 14
  (`lines 1406-1408`), Observation 15 (`lines 1412-1440`), and Observation 16 (`lines 1442-1453`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_14034

/-! ### Part 1: Optimality Termination, Bland-Step Checkers, and Trace Composition -/

section Helpers

/-- `optBlandPolicy n hn` admits no improving switches on `blandMDP n hn`. -/
theorem optBlandPolicy_not_exists_isImprovingSwitch (n : ℕ) (hn : 1 ≤ n) :
    ¬ ∃ u v, (blandMDP n hn).IsImprovingSwitch (optBlandPolicy n hn) u v := by
  rintro ⟨u, v, himp⟩
  have hwu := optBlandPolicy_isWeakUnichain n hn
  have hopt := optBlandPolicy_isOptimalPolicy n hn
  have hπ' := (blandMDP n hn).isWeakUnichain_applySwitch_of_exists_optimal hwu ⟨_, hwu, hopt⟩ himp
  have hlt := (blandMDP n hn).policyValue_lt_applySwitch hwu himp hπ'
  have hle := ((blandMDP n hn).expectedTotalReward_le_iff_policyValue_le hwu hπ').mp
    (((blandMDP n hn).isOptimalPolicy_iff _).mp hopt _)
  linarith [hle u]

/-- An active outgoing edge `(u, π u)` cannot be an improving switch under `π`. -/
lemma not_isImprovingSwitch_of_active {n : ℕ} {hn : 1 ≤ n}
    {π : Policy (blandMDP n hn)} (hwu : (blandMDP n hn).IsWeakUnichain π)
    {u : BlandVertex n} {v : BlandVertex n ⊕ Empty} (hact : π u = v) :
    ¬ (blandMDP n hn).IsImprovingSwitch π u v := fun h ↦ by
  linarith [h.reducedCost_pos, hact ▸ (blandMDP n hn).reducedCost_self hwu u]

/-- Neither `.d` nor `.s` admits an improving switch under any weak unichain policy. -/
lemma not_isImprovingSwitch_d_or_s {n : ℕ} {hn : 1 ≤ n}
    {π : Policy (blandMDP n hn)} (hwu : (blandMDP n hn).IsWeakUnichain π)
    (v : BlandVertex n ⊕ Empty) :
    ¬ (blandMDP n hn).IsImprovingSwitch π .d v ∧
      ¬ (blandMDP n hn).IsImprovingSwitch π .s v :=
  ⟨fun h ↦ not_isImprovingSwitch_of_active hwu
      (((mem_agentEdges_d_iff (π .d)).mp (π.mem_agentEdges .d)).trans
        ((mem_agentEdges_d_iff v).mp h.mem_agentEdges).symm) h,
    (blandMDP n hn).not_isImprovingSwitch_sink hwu (isSink_blandMDP n hn) v⟩

/-- Bland numbering bounds for edges out of `.a r`. -/
lemma blandOrder_a_bounds {n : ℕ} {hn : 1 ≤ n} {r : Fin n}
    {v : BlandVertex n ⊕ Empty} (h : (.a r, v) ∈ (blandMDP n hn).agentEdges) :
    n + 1 + 5 * r.1 ≤ blandOrder n hn ⟨(.a r, v), h⟩ ∧
      blandOrder n hn ⟨(.a r, v), h⟩ ≤ n + 3 + 5 * r.1 := by
  rcases (mem_agentEdges_a_iff r v).mp h with rfl | rfl | rfl
  · rw [blandOrder_enter r]; omega
  · rw [blandOrder_skip r]; omega
  · rw [blandOrder_board r]; omega

/-- Bland numbering bounds for edges out of `.b r`. -/
lemma blandOrder_b_bounds {n : ℕ} {hn : 1 ≤ n} {r : Fin n}
    {v : BlandVertex n ⊕ Empty} (h : (.b r, v) ∈ (blandMDP n hn).agentEdges) :
    n + 4 + 5 * r.1 ≤ blandOrder n hn ⟨(.b r, v), h⟩ ∧
      blandOrder n hn ⟨(.b r, v), h⟩ ≤ n + 5 + 5 * r.1 := by
  rcases (mem_agentEdges_b_iff r v).mp h with rfl | rfl
  · rw [blandOrder_stay r]; omega
  · rw [blandOrder_leave r]; omega

/-- Any improving switch at `.a r` or `.b r` with Bland number below `n + 1 + 5 * m` has `r < m`.
-/
lemma r_lt_of_lt_n_add_one {n : ℕ} {hn : 1 ≤ n} {π : Policy (blandMDP n hn)}
    {u' : BlandVertex n} {v' : BlandVertex n ⊕ Empty}
    (himp' : (blandMDP n hn).IsImprovingSwitch π u' v') (m : ℕ)
    (he : blandOrder n hn ⟨(u', v'), himp'.mem_agentEdges⟩ < n + 1 + 5 * m)
    (r : Fin n) (hr : u' = .a r ∨ u' = .b r) : r.1 < m := by
  rcases hr with rfl | rfl
  · have := (blandOrder_a_bounds himp'.mem_agentEdges).1; omega
  · have := (blandOrder_b_bounds himp'.mem_agentEdges).1; omega

/-- No switch out of `.a r` is improving when `enter(r)` is active and dominates `skip`/`board`.
-/
lemma not_isImprovingSwitch_a_enter {n : ℕ} {hn : 1 ≤ n}
    {π : Policy (blandMDP n hn)} (hwu : (blandMDP n hn).IsWeakUnichain π) (r : Fin n)
    (ha : π (.a r) = Sum.inl (.b r))
    (h1 : (blandMDP n hn).policyValue π (Sum.inl (aNext r)) ≤
      (blandMDP n hn).policyValue π (Sum.inl (.a r)))
    (h2 : -(2 : ℝ) ^ (r.1 + 1) + 5 / 4 + (blandMDP n hn).policyValue π (Sum.inl .t) ≤
      (blandMDP n hn).policyValue π (Sum.inl (.a r)))
    (v : BlandVertex n ⊕ Empty) : ¬ (blandMDP n hn).IsImprovingSwitch π (.a r) v := by
  intro h; rcases (mem_agentEdges_a_iff r v).mp h.mem_agentEdges with rfl | rfl | rfl
  · exact not_isImprovingSwitch_of_active hwu ha h
  · have := h.reducedCost_pos; rw [MDP.reducedCost_def, reward_skip, zero_add] at this; linarith
  · have := h.reducedCost_pos; rw [MDP.reducedCost_def, reward_board] at this; linarith

/-- No switch out of `.a r` is improving when `board(r)` is active and dominates `enter`/`skip`.
-/
lemma not_isImprovingSwitch_a_board {n : ℕ} {hn : 1 ≤ n}
    {π : Policy (blandMDP n hn)} (hwu : (blandMDP n hn).IsWeakUnichain π) (r : Fin n)
    (ha : π (.a r) = Sum.inl .t)
    (h1 : (2 : ℝ) ^ (r.1 + 1) + (blandMDP n hn).policyValue π (Sum.inl (.b r)) ≤
      (blandMDP n hn).policyValue π (Sum.inl (.a r)))
    (h2 : (blandMDP n hn).policyValue π (Sum.inl (aNext r)) ≤
      (blandMDP n hn).policyValue π (Sum.inl (.a r)))
    (v : BlandVertex n ⊕ Empty) : ¬ (blandMDP n hn).IsImprovingSwitch π (.a r) v := by
  intro h; rcases (mem_agentEdges_a_iff r v).mp h.mem_agentEdges with rfl | rfl | rfl
  · have := h.reducedCost_pos; rw [MDP.reducedCost_def, reward_enter] at this; linarith
  · have := h.reducedCost_pos; rw [MDP.reducedCost_def, reward_skip, zero_add] at this; linarith
  · exact not_isImprovingSwitch_of_active hwu ha h

/-- No switch out of `.b r` is improving when `leave(r)` is active and dominates `stay(r)`. -/
lemma not_isImprovingSwitch_b_leave {n : ℕ} {hn : 1 ≤ n}
    {π : Policy (blandMDP n hn)} (hwu : (blandMDP n hn).IsWeakUnichain π) (r : Fin n)
    (hb : π (.b r) = Sum.inl (aNext r))
    (h1 : 3 / 4 + (blandMDP n hn).policyValue π (Sum.inl (bNext r)) ≤
      (blandMDP n hn).policyValue π (Sum.inl (.b r)))
    (v : BlandVertex n ⊕ Empty) : ¬ (blandMDP n hn).IsImprovingSwitch π (.b r) v := by
  intro h; rcases (mem_agentEdges_b_iff r v).mp h.mem_agentEdges with rfl | rfl
  · have := h.reducedCost_pos; rw [MDP.reducedCost_def, reward_stay] at this; linarith
  · exact not_isImprovingSwitch_of_active hwu hb h

/-- No switch out of `.b r` is improving when `stay(r)` is active and dominates `leave(r)`. -/
lemma not_isImprovingSwitch_b_stay {n : ℕ} {hn : 1 ≤ n}
    {π : Policy (blandMDP n hn)} (hwu : (blandMDP n hn).IsWeakUnichain π) (r : Fin n)
    (hb : π (.b r) = Sum.inl (bNext r))
    (h1 : (blandMDP n hn).policyValue π (Sum.inl (aNext r)) ≤
      (blandMDP n hn).policyValue π (Sum.inl (.b r)))
    (v : BlandVertex n ⊕ Empty) : ¬ (blandMDP n hn).IsImprovingSwitch π (.b r) v := by
  intro h; rcases (mem_agentEdges_b_iff r v).mp h.mem_agentEdges with rfl | rfl
  · exact not_isImprovingSwitch_of_active hwu hb h
  · have := h.reducedCost_pos; rw [MDP.reducedCost_def, reward_leave, zero_add] at this; linarith

/-- An improving switch `(u, v)` with no lower-numbered improving switch defines a Bland step. -/
lemma isBlandStep_of_min {n : ℕ} {hn : 1 ≤ n}
    {π : Policy (blandMDP n hn)} {u : BlandVertex n} {v : BlandVertex n ⊕ Empty}
    (himp : (blandMDP n hn).IsImprovingSwitch π u v)
    (hmin : ∀ (u' : BlandVertex n) (v' : BlandVertex n ⊕ Empty)
      (h' : (blandMDP n hn).IsImprovingSwitch π u' v'),
      blandOrder n hn ⟨(u', v'), h'.mem_agentEdges⟩ <
        blandOrder n hn ⟨(u, v), himp.mem_agentEdges⟩ → False) :
    (blandMDP n hn).IsBlandStep (blandOrder n hn) π
      ((blandMDP n hn).applySwitch π u v himp.mem_agentEdges) := by
  rw [MDP.isBlandStep_iff]
  exact ⟨u, v, himp, rfl, fun u' v' h' ↦ not_lt.mp fun hlt ↦ hmin u' v' h' hlt⟩

/-- Weak unichain preservation under any single improving switch on `blandMDP n hn`. -/
lemma isWeakUnichain_applySwitch_blandMDP {n : ℕ} {hn : 1 ≤ n}
    {π : Policy (blandMDP n hn)} (hwu : (blandMDP n hn).IsWeakUnichain π)
    {u : BlandVertex n} {v : BlandVertex n ⊕ Empty}
    (himp : (blandMDP n hn).IsImprovingSwitch π u v) :
    (blandMDP n hn).IsWeakUnichain ((blandMDP n hn).applySwitch π u v himp.mem_agentEdges) :=
  MDP.isWeakUnichain_applySwitch_of_exists_optimal hwu
    ⟨optBlandPolicy n hn, optBlandPolicy_isWeakUnichain n hn, optBlandPolicy_isOptimalPolicy n hn⟩
    himp

/-- Value update formula when switching out of a vertex `u` with no incoming active edges. -/
lemma policyValue_applySwitch_unreachable {n : ℕ} {hn : 1 ≤ n}
    {π π' : Policy (blandMDP n hn)} (hwu : (blandMDP n hn).IsWeakUnichain π)
    (hwu' : (blandMDP n hn).IsWeakUnichain π') {u : BlandVertex n} {v : BlandVertex n ⊕ Empty}
    (huv : (u, v) ∈ (blandMDP n hn).agentEdges) (hπ' : π' = (blandMDP n hn).applySwitch π u v huv)
    (hno : ∀ w : BlandVertex n, π' w ≠ Sum.inl u) (z : BlandVertex n ⊕ Empty) :
    (blandMDP n hn).policyValue π' z =
      if z = Sum.inl u then (blandMDP n hn).reward u v + (blandMDP n hn).policyValue π v
      else (blandMDP n hn).policyValue π z := by
  let val : BlandVertex n ⊕ Empty → ℝ := fun q ↦
    if q = Sum.inl u then (blandMDP n hn).reward u v + (blandMDP n hn).policyValue π v
    else (blandMDP n hn).policyValue π q
  have hbell_π := (blandMDP n hn).satisfiesBellman_policyValue hwu
  have hbell : (blandMDP n hn).SatisfiesBellman π' val := by
    rw [MDP.satisfiesBellman_iff]; refine ⟨fun w ↦ ?_, fun r ↦ r.elim, fun s' hs' ↦ ?_⟩
    · by_cases hw : w = u
      · subst hw
        have hne : v ≠ Sum.inl w := fun hv ↦ hno w (by rw [hπ', MDP.applySwitch_apply, hv]; simp)
        rw [hπ', MDP.applySwitch_apply]; simp only [↓reduceIte, val, hne]
      · have hpi : π' w = π w := by rw [hπ', MDP.applySwitch_apply]; simp [hw]
        have hne_π : π w ≠ Sum.inl u := hpi ▸ hno w
        have hne_w : (Sum.inl w : BlandVertex n ⊕ Empty) ≠ Sum.inl u := by simpa using hw
        dsimp only [val]; simp only [hne_w, ↓reduceIte, hpi, hne_π]; exact hbell_π.agent_eq w
    · cases hs'.eq (isSink_blandMDP n hn); dsimp only [val]
      have hns : (Sum.inl .s : BlandVertex n ⊕ Empty) ≠ Sum.inl u :=
        fun h ↦ hno .s ((π'.apply_sink (isSink_blandMDP n hn)).trans h)
      rw [ite_eq_right (fun h ↦ hns h)]
      exact (blandMDP n hn).policyValue_sink π (isSink_blandMDP n hn)
  exact congrFun ((MDP.eq_policyValue_of_satisfiesBellman hwu' hbell).symm) z

/-- Stepwise property along every sequential switch `es = l₁ ++ e :: l₂` starting from `π`. -/
def TraceStepAll {VA VR : Type*} [Fintype VA] [Fintype VR] [DecidableEq VA]
    (G : MDP VA VR) (π : Policy G) (es : List G.AgentEdge)
    (P : Policy G → G.AgentEdge → Policy G → Prop) : Prop :=
  ∀ l₁ e l₂, es = l₁ ++ e :: l₂ →
    P (applySwitchList G π l₁) e (G.applySwitch (applySwitchList G π l₁) e.1.1 e.1.2 e.2)

theorem traceStepAll_def {VA VR : Type*} [Fintype VA] [Fintype VR] [DecidableEq VA]
    (G : MDP VA VR) (π : Policy G) (es : List G.AgentEdge)
    (P : Policy G → G.AgentEdge → Policy G → Prop) :
    TraceStepAll G π es P =
      ∀ l₁ e l₂, es = l₁ ++ e :: l₂ →
        P (applySwitchList G π l₁) e (G.applySwitch (applySwitchList G π l₁) e.1.1 e.1.2 e.2) := by
  rfl

theorem traceStepAll_elim {VA VR : Type*} [Fintype VA] [Fintype VR] [DecidableEq VA]
    {G : MDP VA VR} {π : Policy G} {es : List G.AgentEdge}
    {P : Policy G → G.AgentEdge → Policy G → Prop}
    (h : TraceStepAll G π es P) (l₁ : List G.AgentEdge) (e : G.AgentEdge)
    (l₂ : List G.AgentEdge) (heq : es = l₁ ++ e :: l₂) :
    P (applySwitchList G π l₁) e (G.applySwitch (applySwitchList G π l₁) e.1.1 e.1.2 e.2) :=
  h l₁ e l₂ heq

theorem traceStepAll_nil {VA VR : Type*} [Fintype VA] [Fintype VR] [DecidableEq VA]
    (G : MDP VA VR) (π : Policy G) (P : Policy G → G.AgentEdge → Policy G → Prop) :
    TraceStepAll G π [] P := fun l₁ _ _ h ↦ by cases l₁ <;> simp at h

theorem traceStepAll_singleton {VA VR : Type*} [Fintype VA] [Fintype VR] [DecidableEq VA]
    (G : MDP VA VR) (π : Policy G) (e : G.AgentEdge)
    (P : Policy G → G.AgentEdge → Policy G → Prop) :
    TraceStepAll G π [e] P ↔ P π e (G.applySwitch π e.1.1 e.1.2 e.2) := by
  refine ⟨fun h ↦ by simpa only [applySwitchList_nil] using h [] e [] rfl, fun hp l₁ e' l₂ heq ↦ ?_⟩
  cases l₁ with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
    simpa only [applySwitchList_nil] using hp
  | cons _ _ => simp at heq

theorem traceStepAll_append {VA VR : Type*} [Fintype VA] [Fintype VR] [DecidableEq VA]
    (G : MDP VA VR) (π : Policy G) (l₁ l₂ : List G.AgentEdge)
    (P : Policy G → G.AgentEdge → Policy G → Prop) :
    TraceStepAll G π (l₁ ++ l₂) P ↔
      TraceStepAll G π l₁ P ∧ TraceStepAll G (applySwitchList G π l₁) l₂ P := by
  induction l₁ generalizing π with
  | nil =>
    simp only [List.nil_append, applySwitchList_nil]
    exact ⟨fun h ↦ ⟨traceStepAll_nil G π P, h⟩, And.right⟩
  | cons a l₁ ih =>
    constructor
    · intro h
      have h12 := (ih _).mp fun x e y hxy ↦ by
        simpa only [applySwitchList_cons] using h (a :: x) e y (by simp [hxy])
      refine ⟨fun x e y hxy ↦ ?_, by simpa only [applySwitchList_cons] using h12.2⟩
      cases x with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hxy; rcases hxy with ⟨rfl, rfl⟩
        simpa only [applySwitchList_nil] using h [] a (l₁ ++ l₂) rfl
      | cons b x' =>
        simp only [List.cons_append, List.cons.injEq] at hxy; rcases hxy with ⟨rfl, rfl⟩
        simpa only [applySwitchList_cons] using h12.1 x' e y rfl
    · rintro ⟨h₁, h₂⟩ x e y hxy
      have h1' : TraceStepAll G (G.applySwitch π a.1.1 a.1.2 a.2) l₁ P := fun c ec yc hc ↦ by
        simpa only [applySwitchList_cons] using h₁ (a :: c) ec yc (by simp [hc])
      cases x with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at hxy
        rcases hxy with ⟨rfl, rfl⟩; simpa only [applySwitchList_nil] using h₁ [] a l₁ rfl
      | cons b x' =>
        simp only [List.cons_append, List.cons.injEq] at hxy; rcases hxy with ⟨rfl, ht⟩
        simp only [applySwitchList_cons] at h₂ ⊢; exact ((ih _).mpr ⟨h1', h₂⟩) x' e y ht

theorem traceStepAll_mono {VA VR : Type*} [Fintype VA] [Fintype VR] [DecidableEq VA]
    {G : MDP VA VR} {π : Policy G} {es : List G.AgentEdge}
    {P Q : Policy G → G.AgentEdge → Policy G → Prop}
    (h : TraceStepAll G π es P) (hpq : ∀ σ e σ', P σ e σ' → Q σ e σ') :
    TraceStepAll G π es Q := fun l₁ e l₂ heq ↦ hpq _ _ _ (h l₁ e l₂ heq)

theorem isChain_switchTrace_of_traceStepAll {VA VR : Type*} [Fintype VA] [Fintype VR]
    [DecidableEq VA] {G : MDP VA VR} {π : Policy G} {es : List G.AgentEdge}
    {R : Policy G → Policy G → Prop} (h : TraceStepAll G π es fun σ _ σ' ↦ R σ σ') :
    (switchTrace G π es).IsChain R := isChain_switchTrace G π es R h

theorem mem_switchTrace_iff {VA VR : Type*} [Fintype VA] [Fintype VR] [DecidableEq VA]
    (G : MDP VA VR) (π : Policy G) (es : List G.AgentEdge) (σ : Policy G) :
    σ ∈ switchTrace G π es ↔
      (∃ l₁ e l₂, es = l₁ ++ e :: l₂ ∧ σ = applySwitchList G π l₁) ∨
        σ = applySwitchList G π es := by
  induction es generalizing π with
  | nil =>
    simp only [switchTrace_nil, List.mem_singleton, applySwitchList_nil]
    exact ⟨Or.inr, fun h ↦ h.elim (fun ⟨l₁, _, _, heq, _⟩ ↦ by cases l₁ <;> simp at heq) id⟩
  | cons a es ih =>
    rw [switchTrace_cons, List.mem_cons, ih]; constructor
    · rintro (rfl | ⟨l₁, e, l₂, rfl, rfl⟩ | rfl)
      · exact Or.inl ⟨[], a, es, rfl, (applySwitchList_nil G _).symm⟩
      · exact Or.inl ⟨a :: l₁, e, l₂, rfl, (applySwitchList_cons G _ a l₁).symm⟩
      · exact Or.inr (applySwitchList_cons G _ a es).symm
    · rintro (⟨l₁, e, l₂, heq, rfl⟩ | rfl)
      · cases l₁ with
        | nil => exact Or.inl (applySwitchList_nil G _)
        | cons _ l₁' =>
          simp only [List.cons_append, List.cons.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
          exact Or.inr (Or.inl ⟨l₁', e, l₂, rfl, applySwitchList_cons G _ _ _⟩)
      · exact Or.inr (Or.inr (applySwitchList_cons G _ a es))

theorem switchTrace_getElem {VA VR : Type*} [Fintype VA] [Fintype VR] [DecidableEq VA]
    (G : MDP VA VR) (π : Policy G) (es : List G.AgentEdge) (k : ℕ) (hk : k ≤ es.length) :
    (switchTrace G π es)[k]'(by simp; omega) = applySwitchList G π (es.take k) := by
  induction k generalizing π es with
  | zero => cases es <;> simp [applySwitchList_nil]
  | succ k ih =>
    cases es with | nil => simp at hk | cons e es => simpa using ih _ es (by simpa using hk)

theorem switchTrace_getElem_step {VA VR : Type*} [Fintype VA] [Fintype VR] [DecidableEq VA]
    (G : MDP VA VR) (π : Policy G) (es : List G.AgentEdge) (k : ℕ) (hk : k < es.length) :
    ∃ l₁ e l₂, es = l₁ ++ e :: l₂ ∧ l₁.length = k ∧ e = es[k] ∧
      (switchTrace G π es)[k]'(by simp; omega) = applySwitchList G π l₁ ∧
      (switchTrace G π es)[k + 1]'(by simp; omega) =
        G.applySwitch (applySwitchList G π l₁) e.1.1 e.1.2 e.2 := by
  have hsp : es = es.take k ++ es[k] :: es.drop (k + 1) := by
    rw [List.cons_getElem_drop_succ (h := hk), List.take_append_drop]
  refine ⟨es.take k, es[k], es.drop (k + 1), hsp, by simp [Nat.min_eq_left hk.le], rfl,
    switchTrace_getElem G π es k hk.le, ?_⟩
  rw [switchTrace_getElem G π es (k + 1) hk, List.take_succ_eq_append_getElem hk,
    applySwitchList_append, applySwitchList_cons, applySwitchList_nil]

end Helpers

/-! ### Part 2: Final Bland Step from `π_{2^n - 1}` to `optBlandPolicy` -/

section MaxCanonicalStep

theorem bitOf_two_pow_sub_one {n i : ℕ} (hi : i < n) : bitOf (2 ^ n - 1) i = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [show 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 by rw [pow_succ']; omega]
    cases i with | zero => exact bitOf_two_mul_add_one_zero _ | succ i => simpa using ih (by omega)

theorem lsb_two_pow_sub_one {n : ℕ} (hn : 1 ≤ n) : lsb (2 ^ n - 1) = 0 := by
  have h2 : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega) 2
  have hdiv : 2 ^ n = 2 * 2 ^ (n - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  exact (lsb_eq_zero_iff (by omega)).mpr (by omega)

theorem msb_two_pow_sub_one {n : ℕ} (hn : 1 ≤ n) : msb (2 ^ n - 1) = n - 1 := by
  have h2 : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega) 2
  have hle : n - 1 ≤ msb (2 ^ n - 1) := le_msb_of_bitOf (bitOf_two_pow_sub_one (by omega))
  have hlt : msb (2 ^ n - 1) < n := msb_lt_of_lt_two_pow (by omega) (by omega)
  omega

/-- Applying `stayEdge ⟨n - 1, hn⟩` to `π_{2^n - 1}` yields `optBlandPolicy n hn`. -/
theorem applySwitch_canonicalPolicy_max_stay (n : ℕ) (hn : 1 ≤ n) :
    (blandMDP n hn).applySwitch
        (canonicalPolicy n hn (2 ^ n - 1) (Nat.sub_lt (by positivity) Nat.one_pos))
        (.b ⟨n - 1, by omega⟩) (Sum.inl (bNext ⟨n - 1, by omega⟩))
        (stay_mem_agentEdges _) = optBlandPolicy n hn := by
  ext v; cases v with
  | d | s => simp
  | t => simp [lsb_two_pow_sub_one hn]
  | a i => rw [MDP.applySwitch_apply]; simp [bitOf_two_pow_sub_one i.isLt]
  | b i =>
    rw [MDP.applySwitch_apply, optBlandPolicy_b]
    by_cases hil : i.1 + 1 < n
    · have hne : i ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [hne, hil, bitOf_two_pow_sub_one i.isLt, bitOf_two_pow_sub_one hil]
    · have heq : i = ⟨n - 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
      rw [heq]; simp [show ¬ ((⟨n - 1, by omega⟩ : Fin n).1 + 1 < n) by dsimp; omega]

/-- At `π_{2^n - 1}`, Bland's rule takes `stay(n - 1)` to reach `optBlandPolicy n hn`. -/
theorem isBlandStep_canonicalPolicy_max (n : ℕ) (hn : 1 ≤ n) :
    (blandMDP n hn).IsBlandStep (blandOrder n hn)
      (canonicalPolicy n hn (2 ^ n - 1) (Nat.sub_lt (by positivity) Nat.one_pos))
      (optBlandPolicy n hn) := by
  have hmax : 2 ^ n - 1 < 2 ^ n := Nat.sub_lt (by positivity) Nat.one_pos
  let π := canonicalPolicy n hn (2 ^ n - 1) hmax
  have hwu := canonicalPolicy_isWeakUnichain n hn (2 ^ n - 1) hmax
  have hpref := policyValue_canonicalPolicy_a_prefix hn hmax hn le_rfl
    (fun _ hr ↦ bitOf_two_pow_sub_one hr)
  have hbm : (blandMDP n hn).policyValue π (Sum.inl (.b ⟨n - 1, by omega⟩)) = 0 :=
    policyValue_canonicalPolicy_b_of_msb_le hn hmax (by rw [msb_two_pow_sub_one hn])
  have ht_val : (blandMDP n hn).policyValue π (Sum.inl .t) = (2 : ℝ) ^ (n + 1) - 2 := by
    rw [policyValue_canonicalPolicy_t hn hmax,
      show (⟨lsb (2 ^ n - 1), lsb_lt_of_lt_two_pow hn hmax⟩ : Fin n) = ⟨0, hn⟩ from
        Fin.ext (lsb_two_pow_sub_one hn)]
    have ha0 := hpref.1 ⟨0, hn⟩ hn; dsimp at ha0; rw [ha0, hbm]; norm_num
  have himp : (blandMDP n hn).IsImprovingSwitch π (.b ⟨n - 1, by omega⟩)
      (Sum.inl (bNext ⟨n - 1, by omega⟩)) := by
    rw [MDP.isImprovingSwitch_iff]; refine ⟨stay_mem_agentEdges _, ?_⟩
    rw [MDP.reducedCost_def, reward_stay, bNext_of_eq (by dsimp; omega),
      policyValue_canonicalPolicy_d, hbm]; norm_num
  have hstep := isBlandStep_of_min himp fun u' v' himp' he ↦ by
    cases u' with
    | d | s =>
      rcases not_isImprovingSwitch_d_or_s hwu v' with ⟨hd, hs⟩
      first | exact hd himp' | exact hs himp'
    | t =>
      obtain ⟨j, rfl⟩ := (mem_agentEdges_t_iff v').mp himp'.mem_agentEdges
      exact no_pointer_improving hn hmax j himp'
    | a r =>
      have ha_eq := hpref.1 r r.isLt; rw [hbm, add_zero] at ha_eq
      refine not_isImprovingSwitch_a_enter hwu r
        (canonicalPolicy_a_enter (bitOf_two_pow_sub_one r.isLt)) ?_
        (by rw [ht_val, ha_eq]; linarith) v' himp'
      rw [aNext_def, ha_eq]; split_ifs with hlt
      · have hn1 := hpref.1 ⟨r.1 + 1, hlt⟩ hlt; rw [hbm, add_zero] at hn1
        have : (2 : ℝ) ^ (r.1 + 1) ≤ (2 : ℝ) ^ (r.1 + 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        dsimp at hn1; linarith
      · rw [policyValue_canonicalPolicy_s]
        have : (2 : ℝ) ^ (r.1 + 1) ≤ (2 : ℝ) ^ (n + 1) :=
          pow_le_pow_right₀ (by norm_num) (by have := r.isLt; omega)
        linarith
    | b r =>
      have hr_lt : r.1 < n - 1 := by
        have := (blandOrder_b_bounds himp'.mem_agentEdges).1
        rw [blandOrder_stay ⟨n - 1, by omega⟩] at he; dsimp at he; omega
      have hbr : π (.b r) = Sum.inl (aNext r) := by
        rw [canonicalPolicy_b]
        simp [bitOf_two_pow_sub_one r.isLt, bitOf_two_pow_sub_one (show r.1 + 1 < n by omega)]
      have hb_eq := hpref.2 r hr_lt; rw [hbm, add_zero] at hb_eq
      refine not_isImprovingSwitch_b_leave hwu r hbr ?_ v' himp'
      rw [bNext_of_lt (by omega), hb_eq]
      have hpow : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (r.1 + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      by_cases hr2 : r.1 + 1 < n - 1
      · have hb_n := hpref.2 ⟨r.1 + 1, by omega⟩ hr2; rw [hbm, add_zero] at hb_n
        have hpow3 : (2 : ℝ) ^ ((r.1 + 2) + 1) = 2 * (2 : ℝ) ^ (r.1 + 2) := by rw [pow_succ]; ring
        rw [hb_n, show (⟨r.1 + 1, by omega⟩ : Fin n).1 + 2 = (r.1 + 2) + 1 by rfl, hpow3]
        norm_num at hpow; linarith
      · rw [show (⟨r.1 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ from
            Fin.ext (by dsimp; omega),
          hbm, show r.1 + 2 = n by omega,
          show (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n by rw [pow_succ]; ring]
        rw [show r.1 + 2 = n by omega] at hpow; norm_num at hpow; linarith
  rwa [applySwitch_canonicalPolicy_max_stay n hn] at hstep

end MaxCanonicalStep

/-! ### Part 3: Odd Canonical Phases (Lemma 13) -/

section OddCanonicalPhases

/-- For odd `x`, `lsb x = 0`. -/
lemma lsb_eq_zero_of_odd {x : ℕ} (hodd : x % 2 = 1) : lsb x = 0 :=
  (lsb_eq_zero_iff (by omega)).mpr hodd

/-- Prefix values and active edges of `canonicalPolicy n hn x` for odd `x`. -/
lemma odd_canon_prefix_vals {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) :
    let ℓ := luz x; let hlpos : 0 < ℓ := luz_pos_of_odd hodd
    let hln : ℓ < n := luz_lt_of_lt_two_pow_sub_one (by omega)
    let π := canonicalPolicy n hn x (by omega)
    let B := (blandMDP n hn).policyValue π (Sum.inl (.b ⟨ℓ - 1, by omega⟩))
    (blandMDP n hn).policyValue π (Sum.inl .t) = (2 : ℝ) ^ (ℓ + 1) - 2 + B ∧
      (∀ j : Fin n, j.1 < ℓ → (blandMDP n hn).policyValue π (Sum.inl (.a j)) =
        (2 : ℝ) ^ (ℓ + 1) - (2 : ℝ) ^ (j.1 + 1) + B) ∧
      (∀ j : Fin n, j.1 < ℓ - 1 → (blandMDP n hn).policyValue π (Sum.inl (.b j)) =
        (2 : ℝ) ^ (ℓ + 1) - (2 : ℝ) ^ (j.1 + 2) + B) ∧
      (∀ j : Fin n, j.1 < ℓ - 1 →
        π (.a j) = Sum.inl (.b j) ∧ π (.b j) = Sum.inl (aNext j)) := by
  intro ℓ hlpos hln π B; have hx : x < 2 ^ n := by omega
  have hpref :=
    policyValue_canonicalPolicy_a_prefix hn hx hlpos hln.le (fun _ h ↦ bitOf_of_lt_luz h)
  have ht : (blandMDP n hn).policyValue π (Sum.inl .t) = (2 : ℝ) ^ (ℓ + 1) - 2 + B := by
    rw [policyValue_canonicalPolicy_t hn hx,
      show (⟨lsb x, lsb_lt_of_lt_two_pow hn hx⟩ : Fin n) = ⟨0, hn⟩ from
        Fin.ext (lsb_eq_zero_of_odd hodd)]
    have ha0 := hpref.1 ⟨0, hn⟩ hlpos; dsimp only at ha0; rw [ha0]; dsimp only [B]; norm_num; rfl
  refine ⟨ht, hpref.1, hpref.2,
    fun j hj ↦ ⟨canonicalPolicy_a_enter (bitOf_of_lt_luz (by omega)), ?_⟩⟩
  rw [canonicalPolicy_b]
  simp [bitOf_of_lt_luz (x := x) (j := j.1) (by omega),
    bitOf_of_lt_luz (x := x) (j := j.1 + 1) (by omega)]

/-- Behavior and value of `.b (luz x - 1)` in `canonicalPolicy n hn x` when `bitOf x (luz x + 1)`.
-/
lemma odd_b_pred_canon {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) (hb : bitOf x (luz x + 1) = true) :
    let hpos := luz_pos_of_odd hodd
    let hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
    let π := canonicalPolicy n hn x (by omega)
    π (.b ⟨luz x - 1, by omega⟩) = Sum.inl (aNext ⟨luz x - 1, by omega⟩) ∧
      (blandMDP n hn).policyValue π (Sum.inl (.b ⟨luz x - 1, by omega⟩)) =
        (blandMDP n hn).policyValue π (Sum.inl (.a ⟨luz x, hln⟩)) := by
  intro hpos hln π
  have hx : x < 2 ^ n := by omega
  have hact : π (.b ⟨luz x - 1, by omega⟩) = Sum.inl (aNext ⟨luz x - 1, by omega⟩) := by
    rw [canonicalPolicy_b]
    simp [bitOf_of_lt_luz (x := x) (j := luz x - 1) (by omega),
      show luz x - 1 + 1 = luz x by omega, show luz x - 1 + 2 = luz x + 1 by omega, hb]
  refine ⟨hact, ?_⟩
  rw [policyValue_canonicalPolicy_b_leave hn hx hact,
    aNext_of_lt (show (⟨luz x - 1, by omega⟩ : Fin n).1 + 1 < n by dsimp; omega)]
  exact congrArg (fun j ↦ (blandMDP n hn).policyValue π (Sum.inl (.a j)))
    (Fin.ext (by dsimp; omega))

/-- No improving switch can originate at `.d`, `.s`, `.t`, or levels below `luz x - 1` under the
odd-phase prefix invariants. -/
lemma not_isImprovingSwitch_odd_below_pred {n : ℕ} {hn : 1 ≤ n} {x : ℕ}
    (hx1 : x + 1 < 2 ^ n) (hodd : x % 2 = 1) {σ : Policy (blandMDP n hn)}
    (hwu : (blandMDP n hn).IsWeakUnichain σ) {B' : ℝ}
    (hact_a : ∀ j : Fin n, j.1 < luz x → σ (.a j) = Sum.inl (.b j))
    (hact_b : ∀ j : Fin n, j.1 < luz x - 1 → σ (.b j) = Sum.inl (aNext j))
    (ht_eq : (blandMDP n hn).policyValue σ (Sum.inl .t) = (2 : ℝ) ^ (luz x + 1) - 2 + B')
    (ha_lt : ∀ j : Fin n, j.1 < luz x → (blandMDP n hn).policyValue σ (Sum.inl (.a j)) =
      (2 : ℝ) ^ (luz x + 1) - (2 : ℝ) ^ (j.1 + 1) + B')
    (hb_lt : ∀ j : Fin n, j.1 < luz x - 1 → (blandMDP n hn).policyValue σ (Sum.inl (.b j)) =
      (2 : ℝ) ^ (luz x + 1) - (2 : ℝ) ^ (j.1 + 2) + B')
    (hb_pred : (blandMDP n hn).policyValue σ (Sum.inl (.b ⟨luz x - 1, by
      have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega); omega⟩)) = B')
    (ha_l_le : (blandMDP n hn).policyValue σ (Sum.inl (.a ⟨luz x,
      luz_lt_of_lt_two_pow_sub_one (by omega)⟩)) ≤ B')
    (ht_ge_a : ∀ i : Fin n, luz x ≤ i.1 →
      (blandMDP n hn).policyValue σ (Sum.inl (.a i)) ≤
        (blandMDP n hn).policyValue σ (Sum.inl .t))
    {u' : BlandVertex n} {v' : BlandVertex n ⊕ Empty}
    (himp' : (blandMDP n hn).IsImprovingSwitch σ u' v')
    (hbound : ∀ r : Fin n, u' = .a r ∨ u' = .b r → r.1 < luz x)
    (hnot_b_pred : u' ≠ .b ⟨luz x - 1, by
      have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega); omega⟩) : False := by
  have hlpos := luz_pos_of_odd hodd
  have hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
  cases u' with
  | d | s =>
    rcases not_isImprovingSwitch_d_or_s hwu v' with ⟨hd, hs⟩
    first | exact hd himp' | exact hs himp'
  | t =>
    obtain ⟨j, rfl⟩ := (mem_agentEdges_t_iff v').mp himp'.mem_agentEdges
    have hpos := himp'.reducedCost_pos; rw [MDP.reducedCost_def, reward_travel, zero_add] at hpos
    by_cases hjl : j.1 < luz x
    · have hj := ha_lt j hjl
      have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (j.1 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow; linarith
    · linarith [ht_ge_a j (Nat.le_of_not_lt hjl)]
  | a r =>
    have hr_lt := hbound r (Or.inl rfl); have ha_r := ha_lt r hr_lt
    refine not_isImprovingSwitch_a_enter hwu r (hact_a r hr_lt) ?_
      (by rw [ht_eq, ha_r]; linarith) v' himp'
    rw [aNext_of_lt (by omega), ha_r]
    by_cases hrl : r.1 < luz x - 1
    · have ha_n := ha_lt ⟨r.1 + 1, by omega⟩ (by dsimp; omega)
      have hpow : (2 : ℝ) ^ (r.1 + 1) ≤ (2 : ℝ) ^ (r.1 + 2) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      dsimp at ha_n; linarith
    · have hpow2 : (2 : ℝ) ^ (luz x + 1) = 2 * (2 : ℝ) ^ (r.1 + 1) := by
        rw [← show r.1 + 1 = luz x by omega, pow_succ]; ring
      have hpow1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (r.1 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [show (⟨r.1 + 1, by omega⟩ : Fin n) = ⟨luz x, hln⟩ from Fin.ext (by dsimp; omega)]
      norm_num at hpow1; linarith
  | b r =>
    have hrl : r.1 < luz x - 1 := by
      have := hbound r (Or.inr rfl)
      by_contra hge; exact hnot_b_pred (congrArg BlandVertex.b (Fin.ext (by dsimp; omega)))
    have hb_r := hb_lt r hrl
    refine not_isImprovingSwitch_b_leave hwu r (hact_b r hrl) ?_ v' himp'
    rw [bNext_of_lt (by omega), hb_r]
    have hpow : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (r.1 + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    by_cases hr2 : r.1 + 1 < luz x - 1
    · have hb_n := hb_lt ⟨r.1 + 1, by omega⟩ hr2
      have hsucc : (2 : ℝ) ^ (r.1 + 3) = 2 * (2 : ℝ) ^ (r.1 + 2) := by rw [pow_succ]; ring
      rw [hb_n, show (⟨r.1 + 1, by omega⟩ : Fin n).1 + 2 = r.1 + 3 from rfl, hsucc]
      norm_num at hpow; linarith
    · have hpow' : (2 : ℝ) ^ (r.1 + 2) = (2 : ℝ) ^ luz x := by rw [show r.1 + 2 = luz x by omega]
      have hsucc' : (2 : ℝ) ^ (luz x + 1) = 2 * (2 : ℝ) ^ luz x := by rw [pow_succ]; ring
      rw [show (⟨r.1 + 1, by omega⟩ : Fin n) = ⟨luz x - 1, by omega⟩ from
        Fin.ext (by dsimp; omega), hb_pred]
      norm_num at hpow; linarith

/-- Phase 1 (`leave(ℓ)` when `x_{ℓ+1} = 1`) is a valid Bland step from `π_x` to
`oddAfterPhase1 n hn x hx1`. -/
theorem oddAfterPhase1_isBlandStep_of_bit {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) (hb : bitOf x (luz x + 1) = true) :
    (blandMDP n hn).IsBlandStep (blandOrder n hn) (canonicalPolicy n hn x (by omega))
      (oddAfterPhase1 n hn x hx1) := by
  have hx : x < 2 ^ n := by omega
  have hlpos := luz_pos_of_odd hodd
  have hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
  have hln1 : luz x + 1 < n := by
    by_contra hge; have hf := bitOf_eq_false_of_le hx (Nat.le_of_not_lt hge)
    rw [hb] at hf; exact absurd hf (by decide)
  let π := canonicalPolicy n hn x hx
  let lfin : Fin n := ⟨luz x, hln⟩; let idx : Fin n := ⟨luz x - 1, by omega⟩
  have hwu := canonicalPolicy_isWeakUnichain n hn x hx
  have hpref := odd_canon_prefix_vals hn hx1 hodd; dsimp only at hpref
  have hbp_canon := odd_b_pred_canon hn hx1 hodd hb; dsimp only at hbp_canon
  have hl_lt_msb : luz x < msb x := lt_of_lt_of_le (Nat.lt_succ_self _) (le_msb_of_bitOf hb)
  have hb_l_act : π (.b lfin) = Sum.inl (bNext lfin) := by
    rw [canonicalPolicy_b]; simp [lfin, hl_lt_msb, hlpos, bitOf_luz x, hb]
  have ha_l_act : π (.a lfin) = Sum.inl (aNext lfin) :=
    canonicalPolicy_a_skip_of_succ (bitOf_luz x) hb
  have hval_a_l : (blandMDP n hn).policyValue π (Sum.inl (.a lfin)) =
      (2 : ℝ) ^ (luz x + 2) + (blandMDP n hn).policyValue π (Sum.inl (.b ⟨luz x + 1, hln1⟩)) := by
    rw [policyValue_canonicalPolicy_a_skip_of_succ hn hx (bitOf_luz x) hb, aNext_of_lt hln1,
      policyValue_canonicalPolicy_a_enter hn hx hb]
  have hval_b_l : (blandMDP n hn).policyValue π (Sum.inl (.b lfin)) =
      3 / 4 + (blandMDP n hn).policyValue π (Sum.inl (.b ⟨luz x + 1, hln1⟩)) := by
    rw [policyValue_canonicalPolicy_b_stay hn hx hb_l_act, bNext_of_lt hln1]
  have himp : (blandMDP n hn).IsImprovingSwitch π (.b lfin) (Sum.inl (aNext lfin)) := by
    rw [MDP.isImprovingSwitch_iff]; refine ⟨leave_mem_agentEdges _, ?_⟩
    rw [MDP.reducedCost_def, reward_leave, zero_add, aNext_of_lt hln1,
      policyValue_canonicalPolicy_a_enter hn hx hb, hval_b_l]
    have hpow : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (luz x + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at hpow ⊢; linarith
  have hstep := isBlandStep_of_min himp fun u' v' himp' he ↦ by
    have hbound : ∀ r : Fin n, u' = .a r ∨ u' = .b r → r.1 ≤ luz x := fun r hr ↦
      Nat.lt_succ_iff.mp (r_lt_of_lt_n_add_one himp' (luz x + 1) (by
        rw [blandOrder_leave lfin] at he; dsimp [lfin] at he; omega) r hr)
    by_cases hal : u' = .a lfin
    · subst hal; rcases (mem_agentEdges_a_iff lfin v').mp himp'.mem_agentEdges with rfl | rfl | rfl
      · have hpos := himp'.reducedCost_pos
        rw [MDP.reducedCost_def, reward_enter, hval_a_l, hval_b_l] at hpos
        have hpow : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (luz x + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hpow2 : (2 : ℝ) ^ (luz x + 2) = 2 * (2 : ℝ) ^ (luz x + 1) := by rw [pow_succ]; ring
        dsimp [lfin] at hpos; norm_num at hpow; linarith
      · exact not_isImprovingSwitch_of_active hwu ha_l_act himp'
      · have hpos := himp'.reducedCost_pos
        rw [MDP.reducedCost_def, reward_board, hpref.1, hbp_canon.2] at hpos
        dsimp [lfin] at hpos; linarith
    · by_cases hbl : u' = .b lfin
      · rcases (mem_agentEdges_b_iff lfin v').mp (hbl ▸ himp'.mem_agentEdges) with hv | hv <;>
          (subst hbl; subst hv)
        · exact not_isImprovingSwitch_of_active hwu hb_l_act himp'
        · rw [blandOrder_leave lfin] at he; exact lt_irrefl _ he
      · by_cases hbp : u' = .b idx
        · refine not_isImprovingSwitch_b_leave hwu idx hbp_canon.1 ?_ v' (hbp ▸ himp')
          rw [bNext_of_lt (show idx.1 + 1 < n by dsimp [idx]; omega),
            show (⟨idx.1 + 1, _⟩ : Fin n) = lfin from Fin.ext (by dsimp [idx, lfin]; omega),
            hval_b_l, hbp_canon.2, hval_a_l]
          have hpow : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ (luz x + 2) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          norm_num at hpow; linarith
        · refine not_isImprovingSwitch_odd_below_pred hx1 hodd hwu
            (fun j hj ↦ canonicalPolicy_a_enter (bitOf_of_lt_luz hj))
            (fun j hj ↦ (hpref.2.2.2 j hj).2) hpref.1 hpref.2.1 hpref.2.2.1 rfl
            hbp_canon.2.ge (fun i _ ↦ policyValue_canonicalPolicy_a_le_t hn hx i) himp'
            (fun r hr ↦ hr.elim
              (fun h ↦ lt_of_le_of_ne (hbound r (Or.inl h))
                fun e ↦ hal (h ▸ congrArg BlandVertex.a (Fin.ext e)))
              (fun h ↦ lt_of_le_of_ne (hbound r (Or.inr h))
                fun e ↦ hbl (h ▸ congrArg BlandVertex.b (Fin.ext e)))) hbp
  rw [oddAfterPhase1_eq_applySwitch n hn x hx1 hb]; exact hstep

/-- `oddAfterPhase1 n hn x hx1` is weak unichain for odd `x` with `x + 1 < 2 ^ n`. -/
lemma oddAfterPhase1_isWeakUnichain {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) : (blandMDP n hn).IsWeakUnichain (oddAfterPhase1 n hn x hx1) := by
  by_cases hb : bitOf x (luz x + 1) = true
  · have hstep := oddAfterPhase1_isBlandStep_of_bit hn hx1 hodd hb
    rw [oddAfterPhase1_eq_applySwitch n hn x hx1 hb, MDP.isBlandStep_iff] at hstep
    obtain ⟨u, v, himp, heq, _⟩ := hstep; rw [oddAfterPhase1_eq_applySwitch n hn x hx1 hb, heq]
    exact isWeakUnichain_applySwitch_blandMDP (canonicalPolicy_isWeakUnichain n hn x (by omega))
      himp
  · have hbf : bitOf x (luz x + 1) = false := by cases h : bitOf x (luz x + 1) <;> simp_all
    rw [oddAfterPhase1_eq_canon n hn x hx1 hbf]
    exact canonicalPolicy_isWeakUnichain n hn x (by omega)

/-- Under `oddAfterPhase1`, no vertex points into `.b (luz x)` when `bitOf x (luz x + 1) = true`. -/
lemma oddAfterPhase1_ne_b_luz {n : ℕ} {hn : 1 ≤ n} {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) (hb : bitOf x (luz x + 1) = true) (u : BlandVertex n) :
    oddAfterPhase1 n hn x hx1 u ≠
      Sum.inl (.b ⟨luz x, luz_lt_of_lt_two_pow_sub_one (n := n) (by omega)⟩) := by
  have hlpos := luz_pos_of_odd hodd
  have hx : x < 2 ^ n := by omega
  have hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
  rw [oddAfterPhase1_eq]; split_ifs
  · exact fun h ↦ aNext_ne_b ⟨luz x, hln⟩ ⟨luz x, hln⟩ (Sum.inl.inj h)
  · cases u with
    | t | d | s => simp
    | a j =>
      rw [canonicalPolicy_a]; split_ifs with h1 _
      · intro heq; have h2 := Fin.ext_iff.mp (BlandVertex.b.inj (Sum.inl.inj heq))
        dsimp at h2; rw [h2, bitOf_luz x] at h1; exact absurd h1 (by decide)
      · exact fun h ↦ aNext_ne_b j ⟨luz x, hln⟩ (Sum.inl.inj h)
      · simp
    | b j =>
      rw [canonicalPolicy_b]; split_ifs with hbc
      · rw [bNext_def]; split_ifs
        · intro heq; have h2 := Fin.ext_iff.mp (BlandVertex.b.inj (Sum.inl.inj heq))
          dsimp at h2; rcases hbc with ⟨_, ⟨_, hbf, _⟩ | ⟨_, hf2⟩⟩
          · rw [show j.1 = luz x - 1 by omega, bitOf_of_lt_luz (by omega)] at hbf; simp at hbf
          · rw [show j.1 + 2 = luz x + 1 by omega, hb] at hf2; simp at hf2
        · simp
      · exact fun h ↦ aNext_ne_b j ⟨luz x, hln⟩ (Sum.inl.inj h)

/-- Policy values under `oddAfterPhase1` when `bitOf x (luz x + 1) = true`. -/
lemma policyValue_oddAfterPhase1_of_bit {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) (hb : bitOf x (luz x + 1) = true) (w : BlandVertex n ⊕ Empty) :
    let hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
    let π := canonicalPolicy n hn x (by omega)
    (blandMDP n hn).policyValue (oddAfterPhase1 n hn x hx1) w =
      if w = Sum.inl (.b ⟨luz x, hln⟩) then
        (blandMDP n hn).policyValue π (Sum.inl (.a ⟨luz x, hln⟩))
      else (blandMDP n hn).policyValue π w := by
  intro hln π; have hx : x < 2 ^ n := by omega
  have h1 := policyValue_applySwitch_unreachable (canonicalPolicy_isWeakUnichain n hn x hx)
    (oddAfterPhase1_isWeakUnichain hn hx1 hodd) (leave_mem_agentEdges ⟨luz x, hln⟩)
    (oddAfterPhase1_eq_applySwitch n hn x hx1 hb) (oddAfterPhase1_ne_b_luz hx1 hodd hb) w
  rw [h1, reward_leave, zero_add]
  have hskip :=
    policyValue_canonicalPolicy_a_skip_of_succ hn hx (i := ⟨luz x, hln⟩) (bitOf_luz x) hb
  dsimp only [π]; split_ifs <;> simp_all

/-- Phase 2 (`stay(ℓ - 1)` when `x_{ℓ+1} = 1 ∨ luz x > msb x`) is a valid Bland step from
`oddAfterPhase1` to `oddAfterPhase2`. -/
theorem oddAfterPhase2_isBlandStep_of_cond {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) (hc : bitOf x (luz x + 1) = true ∨ msb x < luz x) :
    (blandMDP n hn).IsBlandStep (blandOrder n hn)
      (oddAfterPhase1 n hn x hx1) (oddAfterPhase2 n hn x hx1 hodd) := by
  have hx : x < 2 ^ n := by omega
  have hlpos := luz_pos_of_odd hodd
  have hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
  let π₁ := oddAfterPhase1 n hn x hx1; let π := canonicalPolicy n hn x hx
  let lfin : Fin n := ⟨luz x, hln⟩; let idx : Fin n := ⟨luz x - 1, by omega⟩
  have hwu₁ := oddAfterPhase1_isWeakUnichain hn hx1 hodd
  have hpref := odd_canon_prefix_vals hn hx1 hodd; dsimp only at hpref
  have hval_eq : ∀ w, w ≠ Sum.inl (.b lfin) →
      (blandMDP n hn).policyValue π₁ w = (blandMDP n hn).policyValue π w := fun w hw ↦ by
    by_cases hb : bitOf x (luz x + 1) = true
    · rw [policyValue_oddAfterPhase1_of_bit hn hx1 hodd hb w]; exact ite_eq_right (fun h ↦ hw h)
    · have hbf : bitOf x (luz x + 1) = false := by cases h : bitOf x (luz x + 1) <;> simp_all
      dsimp only [π₁]; rw [oddAfterPhase1_eq_canon n hn x hx1 hbf]
  have hπ₁_lt : ∀ u, u ≠ .b lfin → π₁ u = π u := fun u hu ↦ by
    dsimp only [π₁]; rw [oddAfterPhase1_eq]; exact ite_eq_right (fun h ↦ hu h.2)
  have hval_b_l : (blandMDP n hn).policyValue π₁ (Sum.inl (.b lfin)) =
      (blandMDP n hn).policyValue π₁ (Sum.inl (.a lfin)) := by
    by_cases hb : bitOf x (luz x + 1) = true
    · dsimp only [π₁]; rw [policyValue_oddAfterPhase1_of_bit hn hx1 hodd hb,
        policyValue_oddAfterPhase1_of_bit hn hx1 hodd hb]; simp [lfin]
    · have hbf : bitOf x (luz x + 1) = false := by cases h : bitOf x (luz x + 1) <;> simp_all
      have hmsb : msb x < luz x := hc.elim (fun h ↦ by simp [h] at hbf) id
      dsimp only [π₁]; rw [oddAfterPhase1_eq_canon n hn x hx1 hbf,
        policyValue_canonicalPolicy_b_of_msb_le hn hx (by dsimp [lfin]; omega),
        policyValue_canonicalPolicy_a_skip_of_msb_le hn hx (bitOf_luz x) (by dsimp [lfin]; omega)]
  have hb_pred_act : π₁ (.b idx) = Sum.inl (aNext idx) := by
    rw [hπ₁_lt _ (by simp [idx, lfin, Fin.ext_iff]; omega)]
    by_cases hb : bitOf x (luz x + 1) = true
    · exact (odd_b_pred_canon hn hx1 hodd hb).1
    · have hbf : bitOf x (luz x + 1) = false := by cases h : bitOf x (luz x + 1) <;> simp_all
      have hmsb : msb x < luz x := hc.elim (fun h ↦ by simp [h] at hbf) id
      exact canonicalPolicy_b_leave_of_msb_le (by dsimp [idx]; omega)
  have hval_b_pred : (blandMDP n hn).policyValue π₁ (Sum.inl (.b idx)) =
      (blandMDP n hn).policyValue π₁ (Sum.inl (.a lfin)) := by
    rw [hval_eq _ (by simp [idx, lfin, Fin.ext_iff]; omega), hval_eq _ (by simp)]
    by_cases hb : bitOf x (luz x + 1) = true
    · exact (odd_b_pred_canon hn hx1 hodd hb).2
    · have hbf : bitOf x (luz x + 1) = false := by cases h : bitOf x (luz x + 1) <;> simp_all
      have hmsb : msb x < luz x := hc.elim (fun h ↦ by simp [h] at hbf) id
      rw [policyValue_canonicalPolicy_b_of_msb_le hn hx (by dsimp [idx]; omega),
        policyValue_canonicalPolicy_a_skip_of_msb_le hn hx (bitOf_luz x) (by dsimp [lfin]; omega)]
  have himp : (blandMDP n hn).IsImprovingSwitch π₁ (.b idx) (Sum.inl (bNext idx)) := by
    rw [MDP.isImprovingSwitch_iff]; refine ⟨stay_mem_agentEdges _, ?_⟩
    rw [MDP.reducedCost_def, reward_stay, bNext_of_lt (show idx.1 + 1 < n by dsimp [idx]; omega),
      show (⟨idx.1 + 1, _⟩ : Fin n) = lfin from Fin.ext (by dsimp [idx, lfin]; omega),
      hval_b_l, hval_b_pred]; norm_num
  have hstep := isBlandStep_of_min himp fun u' v' himp' he ↦ by
    have hbound : ∀ r : Fin n, u' = .a r ∨ u' = .b r → r.1 < luz x := fun r hr ↦
      r_lt_of_lt_n_add_one himp' (luz x) (by
        rw [blandOrder_stay idx] at he; dsimp [idx] at he; omega) r hr
    by_cases hbp : u' = .b idx
    · rcases (mem_agentEdges_b_iff idx v').mp (hbp ▸ himp'.mem_agentEdges) with hv | hv <;>
        (subst hbp; subst hv)
      · rw [blandOrder_stay idx] at he; exact lt_irrefl _ he
      · exact not_isImprovingSwitch_of_active hwu₁ hb_pred_act himp'
    · have hne_b : (Sum.inl (.b idx) : BlandVertex n ⊕ Empty) ≠ Sum.inl (.b lfin) := by
        simp [idx, lfin, Fin.ext_iff]; omega
      exact not_isImprovingSwitch_odd_below_pred hx1 hodd hwu₁
        (fun j hj ↦ by rw [hπ₁_lt _ (by simp)]; exact canonicalPolicy_a_enter (bitOf_of_lt_luz hj))
        (fun j hj ↦ by
          rw [hπ₁_lt _ (by simp [lfin, Fin.ext_iff]; omega)]; exact (hpref.2.2.2 j hj).2)
        (by rw [hval_eq _ (by simp), hval_eq _ hne_b]; exact hpref.1)
        (fun j hj ↦ by rw [hval_eq _ (by simp), hval_eq _ hne_b]; exact hpref.2.1 j hj)
        (fun j hj ↦ by
          rw [hval_eq _ (by simp [lfin, Fin.ext_iff]; omega), hval_eq _ hne_b]
          exact hpref.2.2.1 j hj)
        rfl hval_b_pred.ge
        (fun i _ ↦ by
          rw [hval_eq _ (by simp), hval_eq _ (by simp)]
          exact policyValue_canonicalPolicy_a_le_t hn hx i)
        himp' hbound hbp
  rw [oddAfterPhase2_eq_applySwitch n hn x hx1 hodd hc]; exact hstep

/-- `oddAfterPhase2 n hn x hx1 hodd` is weak unichain for odd `x` with `x + 1 < 2 ^ n`. -/
lemma oddAfterPhase2_isWeakUnichain {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) : (blandMDP n hn).IsWeakUnichain (oddAfterPhase2 n hn x hx1 hodd) := by
  by_cases hc : bitOf x (luz x + 1) = true ∨ msb x < luz x
  · have hstep := oddAfterPhase2_isBlandStep_of_cond hn hx1 hodd hc
    rw [oddAfterPhase2_eq_applySwitch n hn x hx1 hodd hc, MDP.isBlandStep_iff] at hstep
    obtain ⟨u, v, himp, heq, _⟩ := hstep
    rw [oddAfterPhase2_eq_applySwitch n hn x hx1 hodd hc, heq]
    exact isWeakUnichain_applySwitch_blandMDP (oddAfterPhase1_isWeakUnichain hn hx1 hodd) himp
  · rw [oddAfterPhase2_eq_phase1 n hn x hx1 hodd hc]
    exact oddAfterPhase1_isWeakUnichain hn hx1 hodd

private def canonBoard (x i : ℕ) : Bool := !bitOf x i && decide (i < msb x) && !bitOf x (i + 1)

@[simp] private lemma canonBoard_eq_true (x i : ℕ) :
    canonBoard x i = true ↔ bitOf x i = false ∧ i < msb x ∧ bitOf x (i + 1) = false := by
  simp [canonBoard, and_assoc]

@[simp] private lemma canonBoard_eq_false (x i : ℕ) :
    canonBoard x i = false ↔ ¬ (bitOf x i = false ∧ i < msb x ∧ bitOf x (i + 1) = false) := by
  rw [← Bool.not_eq_true, canonBoard_eq_true]

private lemma canonicalPolicy_a_eq_t_iff {n : ℕ} {hn : 1 ≤ n} {x : ℕ} {hx : x < 2 ^ n}
    (i : Fin n) : canonicalPolicy n hn x hx (.a i) = Sum.inl .t ↔ canonBoard x i.1 = true := by
  rw [canonBoard_eq_true, canonicalPolicy_a]; split_ifs with h1 h2
  · simp [h1]
  · refine ⟨fun h ↦ absurd (Sum.inl.inj h) (aNext_ne_t i), fun ⟨_, hm, hs⟩ ↦ ?_⟩
    rcases h2 with h | h
    · omega
    · simp [h] at hs
  · push Not at h2
    exact ⟨fun _ ↦ ⟨Bool.eq_false_iff.mpr h1, h2.1, Bool.eq_false_iff.mpr h2.2⟩, fun _ ↦ rfl⟩

private lemma canonicalPolicy_b_nonBoarding {n : ℕ} {hn : 1 ≤ n} {x : ℕ} (hx : x < 2 ^ n)
    {i : Fin n} (hb : canonicalPolicy n hn x hx (.b i) = Sum.inl (aNext i)) :
    canonBoard x (i.1 + 1) = false := by
  rw [canonBoard_eq_false]; rw [canonicalPolicy_b] at hb; split_ifs at hb with hcond
  · exact absurd (Sum.inl.inj hb) (aNext_ne_bNext i).symm
  · rintro ⟨h1, hm, h2⟩; exact hcond ⟨by omega, Or.inr ⟨h1, h2⟩⟩

private lemma canonicalPolicy_a_skip_nonBoarding {n : ℕ} {hn : 1 ≤ n} {x : ℕ} (hx : x < 2 ^ n)
    {i : Fin n} (ha : canonicalPolicy n hn x hx (.a i) = Sum.inl (aNext i)) :
    canonBoard x (i.1 + 1) = false := by
  rw [canonBoard_eq_false]; rw [canonicalPolicy_a] at ha; split_ifs at ha with h1 h2
  · exact absurd (Sum.inl.inj ha).symm (aNext_ne_b i i)
  · rintro ⟨_, hm, _⟩; rcases h2 with h | h
    · omega
    · simp_all
  · exact absurd (Sum.inl.inj ha) (aNext_ne_t i).symm

private noncomputable def odd2Val (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n) :
    BlandVertex n ⊕ Empty → ℝ
  | Sum.inl .t =>
    (blandMDP n hn).policyValue (canonicalPolicy n hn x (by omega)) (Sum.inl .t) + 3 / 4
  | Sum.inl (.a i) =>
    (blandMDP n hn).policyValue (canonicalPolicy n hn x (by omega)) (Sum.inl (.a i)) +
      if i.1 < luz x ∨ canonBoard x i.1 then 3 / 4 else 0
  | Sum.inl (.b i) =>
    if i.1 < luz x then
      (blandMDP n hn).policyValue (canonicalPolicy n hn x (by omega)) (Sum.inl (.b i)) + 3 / 4
    else if bitOf x (luz x + 1) = true ∧ i.1 = luz x then
      (blandMDP n hn).policyValue (canonicalPolicy n hn x (by omega))
        (Sum.inl (.a ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩))
    else (blandMDP n hn).policyValue (canonicalPolicy n hn x (by omega)) (Sum.inl (.b i))
  | Sum.inl .d | Sum.inl .s => 0
  | Sum.inr e => e.elim

/-- `oddAfterPhase2` agrees with `canonicalPolicy` away from `.b (luz x)` and `.b (luz x - 1)`.
-/
lemma oddAfterPhase2_eq_canon_of_ne {n : ℕ} {hn : 1 ≤ n} {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) {u : BlandVertex n}
    (h1 : u ≠ .b ⟨luz x, luz_lt_of_lt_two_pow_sub_one (n := n) (by omega)⟩)
    (h2 : u ≠ .b ⟨luz x - 1, by
      have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega)
      have := luz_pos_of_odd hodd; omega⟩) :
    oddAfterPhase2 n hn x hx1 hodd u = canonicalPolicy n hn x (by omega) u := by
  rw [oddAfterPhase2_eq, ite_eq_right (fun h ↦ h2 h.2),
    oddAfterPhase1_eq, ite_eq_right (fun h ↦ h1 h.2)]

private lemma policyValue_oddAfterPhase2_of_cond {n : ℕ} (hn : 1 ≤ n) {x : ℕ}
    (hx1 : x + 1 < 2 ^ n) (hodd : x % 2 = 1) (hc : bitOf x (luz x + 1) = true ∨ msb x < luz x) :
    (blandMDP n hn).policyValue (oddAfterPhase2 n hn x hx1 hodd) = odd2Val n hn x hx1 := by
  have hx : x < 2 ^ n := by omega
  have hlpos := luz_pos_of_odd hodd
  have hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
  let π := canonicalPolicy n hn x hx; let lfin : Fin n := ⟨luz x, hln⟩
  have hbell_π := (blandMDP n hn).satisfiesBellman_policyValue
    (canonicalPolicy_isWeakUnichain n hn x hx)
  have hbell : (blandMDP n hn).SatisfiesBellman (oddAfterPhase2 n hn x hx1 hodd)
      (odd2Val n hn x hx1) := by
    rw [MDP.satisfiesBellman_iff]; refine ⟨fun u ↦ ?_, fun r ↦ r.elim, fun s' hs' ↦ ?_⟩
    · cases u with
      | s =>
        rw [oddAfterPhase2_eq_canon_of_ne hx1 hodd (by simp) (by simp), canonicalPolicy_s,
          reward_sink, zero_add]
      | d =>
        rw [oddAfterPhase2_eq_canon_of_ne hx1 hodd (by simp) (by simp), canonicalPolicy_d,
          reward_dummy, zero_add]; rfl
      | t =>
        rw [oddAfterPhase2_eq_canon_of_ne hx1 hodd (by simp) (by simp), canonicalPolicy_t,
          reward_travel, zero_add,
          show (⟨lsb x, lsb_lt_of_lt_two_pow hn hx⟩ : Fin n) = ⟨0, hn⟩ from
            Fin.ext (lsb_eq_zero_of_odd hodd)]
        have ht := hbell_π.agent_eq .t
        rw [canonicalPolicy_t, reward_travel, zero_add,
          show (⟨lsb x, lsb_lt_of_lt_two_pow hn hx⟩ : Fin n) = ⟨0, hn⟩ from
            Fin.ext (lsb_eq_zero_of_odd hodd)] at ht
        simp only [odd2Val, hlpos, true_or, ↓reduceIte]; linarith
      | a i =>
        rw [oddAfterPhase2_eq_canon_of_ne hx1 hodd (by simp) (by simp)]
        have hbell_i := hbell_π.agent_eq (.a i)
        rcases (mem_agentEdges_a_iff i (π (.a i))).mp (π.mem_agentEdges (.a i)) with
          hact | hact | hact
        · rw [hact, reward_enter] at hbell_i ⊢
          have hbi : bitOf x i.1 = true := (canonicalPolicy_enter_iff i).mp hact
          have hcb : canonBoard x i.1 = false := by simp [hbi]
          have hne_l : i.1 ≠ luz x := fun h ↦ by
            have hf := bitOf_luz x; rw [← h, hbi] at hf; simp at hf
          by_cases hil : i.1 < luz x
          · simp only [odd2Val, hil, true_or, ↓reduceIte]; linarith
          · simp only [odd2Val, hil, hcb, Bool.false_eq_true, or_self, ↓reduceIte, hne_l,
              and_false, add_zero]
            exact hbell_i
        · rw [hact, reward_skip, zero_add] at hbell_i ⊢
          have hil_not : ¬ i.1 < luz x := fun hil ↦
            absurd (Sum.inl.inj (hact.symm.trans (canonicalPolicy_a_enter (bitOf_of_lt_luz hil))))
              (aNext_ne_b i i)
          have hcb : canonBoard x i.1 = false :=
            Bool.eq_false_iff.mpr ((canonicalPolicy_a_eq_t_iff i).not.mp
              (by rw [hact]; exact fun h ↦ aNext_ne_t i (Sum.inl.inj h)))
          simp only [odd2Val, hil_not, hcb, Bool.false_eq_true, or_self, ↓reduceIte, add_zero]
          by_cases hlt1 : i.1 + 1 < n
          · rw [aNext_of_lt hlt1] at hbell_i ⊢
            have hnb' := canonicalPolicy_a_skip_nonBoarding hx hact
            simp only [show ¬ (⟨i.1 + 1, hlt1⟩ : Fin n).1 < luz x by dsimp; omega, hnb',
              Bool.false_eq_true, or_self, ↓reduceIte, add_zero]
            exact hbell_i
          · rw [aNext_of_eq hlt1] at hbell_i ⊢
            rw [policyValue_canonicalPolicy_s hn hx] at hbell_i; exact hbell_i
        · rw [hact, reward_board] at hbell_i ⊢
          have hbd := (canonicalPolicy_a_eq_t_iff i).mp hact
          simp only [odd2Val, hbd, or_true, ↓reduceIte]; linarith
      | b i =>
        by_cases hilp : i.1 = luz x - 1
        · rw [show i = ⟨luz x - 1, by omega⟩ from Fin.ext hilp,
            oddAfterPhase2_b_pred n hn x hx1 hodd, reward_stay,
            bNext_of_lt (show (⟨luz x - 1, by omega⟩ : Fin n).1 + 1 < n by dsimp; omega),
            show (⟨(⟨luz x - 1, by omega⟩ : Fin n).1 + 1, _⟩ : Fin n) = lfin from
              Fin.ext (by dsimp [lfin]; omega)]
          simp only [odd2Val, show luz x - 1 < luz x by omega, ↓reduceIte, lfin, lt_irrefl]
          by_cases hb : bitOf x (luz x + 1) = true
          · simp only [hb, and_self, ↓reduceIte]
            have hbp := (odd_b_pred_canon hn hx1 hodd hb).2
            change (blandMDP n hn).policyValue π (Sum.inl (.b ⟨luz x - 1, _⟩)) =
              (blandMDP n hn).policyValue π (Sum.inl (.a lfin)) at hbp
            linarith
          · have hbf : bitOf x (luz x + 1) = false := by cases h : bitOf x (luz x + 1) <;> simp_all
            have hmsb : msb x < luz x := hc.elim (fun h ↦ by simp [h] at hbf) id
            simp only [hbf, Bool.false_eq_true, false_and, ↓reduceIte]
            rw [policyValue_canonicalPolicy_b_of_msb_le hn hx (by dsimp; omega),
              policyValue_canonicalPolicy_b_of_msb_le hn hx (by dsimp [lfin]; omega)]; norm_num
        · by_cases hil : i.1 = luz x
          · rw [show i = lfin from Fin.ext hil]
            have hpi2' : oddAfterPhase2 n hn x hx1 hodd (.b lfin) =
                oddAfterPhase1 n hn x hx1 (.b lfin) := by
              rw [oddAfterPhase2_eq, ite_eq_right (by
                rintro ⟨_, he⟩; have := congrArg Fin.val (BlandVertex.b.inj he)
                dsimp [lfin] at this; omega)]
            rw [hpi2']; simp only [odd2Val, lfin, lt_irrefl, and_true, ↓reduceIte]
            by_cases hb : bitOf x (luz x + 1) = true
            · rw [ite_eq_left hb, oddAfterPhase1_eq_applySwitch n hn x hx1 hb,
                MDP.applySwitch_apply, ite_eq_left rfl, reward_leave, zero_add]
              have hlt1 : luz x + 1 < n := by
                by_contra hge; have hf := bitOf_eq_false_of_le hx (Nat.le_of_not_lt hge)
                rw [hb] at hf; exact absurd hf (by decide)
              rw [aNext_of_lt hlt1]
              have hcb : canonBoard x (luz x + 1) = false := by simp [hb]
              simp only [show ¬ (⟨luz x + 1, hlt1⟩ : Fin n).1 < luz x by dsimp; omega, hcb,
                Bool.false_eq_true, or_self, ↓reduceIte, add_zero]
              have ha_skip := policyValue_canonicalPolicy_a_skip_of_succ hn hx
                (i := lfin) (bitOf_luz x) hb
              rw [aNext_of_lt hlt1] at ha_skip; exact ha_skip
            · have hbf : bitOf x (luz x + 1) = false := by
                cases h : bitOf x (luz x + 1) <;> simp_all
              have hmsb : msb x < luz x := hc.elim (fun h ↦ by simp [h] at hbf) id
              rw [ite_eq_right (by simp [hbf]), oddAfterPhase1_eq_canon n hn x hx1 hbf,
                canonicalPolicy_b_leave_of_msb_le hmsb.le, reward_leave, zero_add,
                policyValue_canonicalPolicy_b_of_msb_le hn hx (by dsimp [lfin]; omega)]
              by_cases hlt1 : luz x + 1 < n
              · rw [aNext_of_lt hlt1]
                have hcb : canonBoard x (luz x + 1) = false := by
                  rw [canonBoard_eq_false]; intro h; omega
                simp only [show ¬ (⟨luz x + 1, hlt1⟩ : Fin n).1 < luz x by dsimp; omega, hcb,
                  Bool.false_eq_true, or_self, ↓reduceIte, add_zero]
                exact (policyValue_canonicalPolicy_a_skip_of_msb_le hn hx
                  (bitOf_eq_false_of_msb_lt (x := x) (j := luz x + 1) (by omega))
                  (by dsimp; omega)).symm
              · rw [aNext_of_eq hlt1]
          · rw [oddAfterPhase2_eq_canon_of_ne hx1 hodd
              (by simp [Fin.ext_iff, hil]) (by simp [Fin.ext_iff, hilp])]
            have hbell_i := hbell_π.agent_eq (.b i)
            rcases (mem_agentEdges_b_iff i (π (.b i))).mp (π.mem_agentEdges (.b i)) with
              hact | hact
            · rw [hact, reward_stay] at hbell_i ⊢
              have hilt : i.1 < msb x := by
                rw [canonicalPolicy_b] at hact; split_ifs at hact with hbc
                · exact hbc.1
                · exact absurd (Sum.inl.inj hact) (aNext_ne_bNext i)
              have hlt1 : i.1 + 1 < n :=
                lt_of_le_of_lt (by omega) (msb_lt_of_lt_two_pow (by omega) hx)
              rw [bNext_of_lt hlt1] at hbell_i ⊢
              have hil_not : ¬ i.1 < luz x := fun hil_lt ↦ by
                rw [canonicalPolicy_b] at hact
                simp [bitOf_of_lt_luz (x := x) (j := i.1) hil_lt,
                  bitOf_of_lt_luz (x := x) (j := i.1 + 1) (by omega)] at hact
              simp only [odd2Val, hil_not, hil, and_false, ↓reduceIte,
                show ¬ (⟨i.1 + 1, hlt1⟩ : Fin n).1 < luz x by dsimp; omega,
                show (⟨i.1 + 1, hlt1⟩ : Fin n).1 ≠ luz x by dsimp; omega]
              exact hbell_i
            · rw [hact, reward_leave, zero_add] at hbell_i ⊢
              by_cases hil_lt : i.1 < luz x
              · rw [aNext_of_lt (by omega)] at hbell_i ⊢
                simp only [odd2Val, hil_lt, ↓reduceIte,
                  show (⟨i.1 + 1, by omega⟩ : Fin n).1 < luz x by dsimp; omega, true_or]
                linarith
              · simp only [odd2Val, hil_lt, hil, and_false, ↓reduceIte]
                by_cases hlt1 : i.1 + 1 < n
                · rw [aNext_of_lt hlt1] at hbell_i ⊢
                  have hnb := canonicalPolicy_b_nonBoarding hx hact
                  simp only [show ¬ (⟨i.1 + 1, hlt1⟩ : Fin n).1 < luz x by dsimp; omega, hnb,
                    Bool.false_eq_true, or_self, ↓reduceIte, add_zero]
                  exact hbell_i
                · rw [aNext_of_eq hlt1] at hbell_i ⊢
                  rw [policyValue_canonicalPolicy_s hn hx] at hbell_i; exact hbell_i
    · cases hs'.eq (isSink_blandMDP n hn); simp [odd2Val]
  exact (MDP.eq_policyValue_of_satisfiesBellman (oddAfterPhase2_isWeakUnichain hn hx1 hodd)
    hbell).symm

/-- Value specification for `oddAfterPhase2 n hn x hx1 hodd`. -/
lemma oddAfterPhase2_val_spec {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) :
    let hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
    let hlpos : 0 < luz x := luz_pos_of_odd hodd
    let π₂ := oddAfterPhase2 n hn x hx1 hodd
    let B₀ := (blandMDP n hn).policyValue π₂ (Sum.inl (.b ⟨luz x, hln⟩))
    0 ≤ B₀ ∧ (blandMDP n hn).policyValue π₂ (Sum.inl (.a ⟨luz x, hln⟩)) = B₀ ∧
      (blandMDP n hn).policyValue π₂ (Sum.inl (.b ⟨luz x - 1, by omega⟩)) = 3 / 4 + B₀ ∧
      (blandMDP n hn).policyValue π₂ (Sum.inl .t) = (2 : ℝ) ^ (luz x + 1) - 5 / 4 + B₀ ∧
      (∀ j : Fin n, j.1 < luz x → (blandMDP n hn).policyValue π₂ (Sum.inl (.a j)) =
        (2 : ℝ) ^ (luz x + 1) - (2 : ℝ) ^ (j.1 + 1) + (3 / 4 + B₀)) ∧
      (∀ j : Fin n, j.1 < luz x - 1 → (blandMDP n hn).policyValue π₂ (Sum.inl (.b j)) =
        (2 : ℝ) ^ (luz x + 1) - (2 : ℝ) ^ (j.1 + 2) + (3 / 4 + B₀)) ∧
      (∀ i : Fin n, luz x < i.1 →
        (blandMDP n hn).policyValue π₂ (Sum.inl (.a i)) ≤
          (blandMDP n hn).policyValue π₂ (Sum.inl .t)) ∧
      (blandMDP n hn).policyValue π₂ (Sum.inl (aNext ⟨luz x, hln⟩)) ≤
        (blandMDP n hn).policyValue π₂ (Sum.inl .t) := by
  intro hln hlpos π₂ B₀; have hx : x < 2 ^ n := by omega
  let π := canonicalPolicy n hn x hx; let lfin : Fin n := ⟨luz x, hln⟩
  have hpref := odd_canon_prefix_vals hn hx1 hodd; dsimp only at hpref
  have hnn := policyValue_canonicalPolicy_nonneg hn hx
  have hle_t := policyValue_canonicalPolicy_a_le_t hn hx
  by_cases hc : bitOf x (luz x + 1) = true ∨ msb x < luz x
  · have hval := policyValue_oddAfterPhase2_of_cond hn hx1 hodd hc
    have hgt : ∀ i : Fin n, luz x < i.1 →
        (blandMDP n hn).policyValue π₂ (Sum.inl (.a i)) ≤
          (blandMDP n hn).policyValue π₂ (Sum.inl .t) := fun i hi ↦ by
      rw [hval]; simp only [odd2Val]; split_ifs <;> linarith [hle_t i]
    have haNext : (blandMDP n hn).policyValue π₂ (Sum.inl (aNext lfin)) ≤
        (blandMDP n hn).policyValue π₂ (Sum.inl .t) := by
      rw [aNext_def]; split_ifs with hlt1
      · exact hgt ⟨luz x + 1, hlt1⟩ (Nat.lt_succ_self _)
      · rw [hval]; simp only [odd2Val]; linarith [hnn (Sum.inl .t)]
    have hB₀ : B₀ = if bitOf x (luz x + 1) = true then
          (blandMDP n hn).policyValue π (Sum.inl (.a lfin))
        else (blandMDP n hn).policyValue π (Sum.inl (.b lfin)) := by
      dsimp only [B₀]; rw [hval]; simp only [odd2Val, lfin, lt_irrefl, and_true, ↓reduceIte]
      split_ifs <;> rfl
    have hB_pred : (blandMDP n hn).policyValue π (Sum.inl (.b ⟨luz x - 1, by omega⟩)) = B₀ := by
      rw [hB₀]; split_ifs with hb
      · exact (odd_b_pred_canon hn hx1 hodd hb).2
      · have hbf : bitOf x (luz x + 1) = false := by cases h : bitOf x (luz x + 1) <;> simp_all
        have hm : msb x < luz x := hc.elim (fun h ↦ by simp [h] at hbf) id
        rw [policyValue_canonicalPolicy_b_of_msb_le hn hx (by dsimp; omega),
          policyValue_canonicalPolicy_b_of_msb_le hn hx (by dsimp [lfin]; omega)]
    have ha_l_eq : (blandMDP n hn).policyValue π₂ (Sum.inl (.a lfin)) = B₀ := by
      have hnt : canonBoard x (luz x) = false := by
        rw [canonBoard_eq_false]; rintro ⟨_, hlt, hf⟩
        exact absurd (hc.elim (fun h ↦ by simp [h] at hf) id) (by omega)
      rw [hval]; simp only [odd2Val, lfin, lt_irrefl, hnt, Bool.false_eq_true, or_self, ↓reduceIte,
        add_zero, hB₀]
      split_ifs with hb
      · rfl
      · have hbf : bitOf x (luz x + 1) = false := by cases h : bitOf x (luz x + 1) <;> simp_all
        have hm : msb x < luz x := hc.elim (fun h ↦ by simp [h] at hbf) id
        rw [policyValue_canonicalPolicy_a_skip_of_msb_le hn hx (bitOf_luz x)
            (by dsimp [lfin]; omega),
          policyValue_canonicalPolicy_b_of_msb_le hn hx (by dsimp [lfin]; omega)]
    refine ⟨by rw [hB₀]; split_ifs <;> exact hnn _, ha_l_eq,
      by rw [hval]; simp only [odd2Val, show luz x - 1 < luz x by omega, ↓reduceIte]
         linarith [hB_pred],
      by rw [hval]; simp only [odd2Val]; linarith [hpref.1, hB_pred],
      fun j hj ↦ by
        rw [hval]; simp only [odd2Val, hj, true_or, ↓reduceIte]; linarith [hpref.2.1 j hj, hB_pred],
      fun j hj ↦ by
        rw [hval]; simp only [odd2Val, show j.1 < luz x by omega, ↓reduceIte]
        linarith [hpref.2.2.1 j hj, hB_pred],
      hgt, haNext⟩
  · push Not at hc
    have hbf : bitOf x (luz x + 1) = false := by cases h : bitOf x (luz x + 1) <;> simp_all
    have hlt_msb : luz x < msb x := lt_of_le_of_ne hc.2 fun heq ↦ by
      have hm := bitOf_msb (show 0 < x by omega); rw [← heq, bitOf_luz x] at hm
      exact absurd hm (by decide)
    have hπ2 : π₂ = π := by
      dsimp only [π₂]
      rw [oddAfterPhase2_eq_phase1 n hn x hx1 hodd (by push Not; exact hc),
        oddAfterPhase1_eq_canon n hn x hx1 hbf]
    have hb_pred_act :
        π (.b ⟨luz x - 1, by omega⟩) = Sum.inl (bNext ⟨luz x - 1, by omega⟩) := by
      rw [canonicalPolicy_b]
      simp [show luz x - 1 < msb x by omega, show luz x - 1 + 1 = luz x by omega,
        show luz x - 1 + 2 = luz x + 1 by omega, bitOf_luz x, hbf]
    have hB_pred :
        (blandMDP n hn).policyValue π (Sum.inl (.b ⟨luz x - 1, by omega⟩)) = 3 / 4 + B₀ := by
      dsimp only [B₀]; rw [hπ2, policyValue_canonicalPolicy_b_stay hn hx hb_pred_act,
        bNext_of_lt (show (⟨luz x - 1, by omega⟩ : Fin n).1 + 1 < n by dsimp; omega)]
      exact congrArg (fun j ↦ 3 / 4 + (blandMDP n hn).policyValue π (Sum.inl (.b j)))
        (Fin.ext (by dsimp [lfin]; omega))
    have ht_eq :
        (blandMDP n hn).policyValue π₂ (Sum.inl .t) = (2 : ℝ) ^ (luz x + 1) - 5 / 4 + B₀ := by
      rw [hπ2]; linarith [hpref.1, hB_pred]
    have ha_l_eq : (blandMDP n hn).policyValue π₂ (Sum.inl (.a lfin)) = B₀ := by
      have ht_π :
          (blandMDP n hn).policyValue π (Sum.inl .t) = (2 : ℝ) ^ (luz x + 1) - 5 / 4 + B₀ := by
        rw [← hπ2]; exact ht_eq
      rw [hπ2, policyValue_canonicalPolicy_a_board hn hx (bitOf_luz x) hlt_msb hbf, ht_π]; linarith
    refine ⟨by dsimp only [B₀]; rw [hπ2]; exact hnn _, ha_l_eq,
      by rw [hπ2]; exact hB_pred, ht_eq,
      fun j hj ↦ by rw [hπ2]; linarith [hpref.2.1 j hj, hB_pred],
      fun j hj ↦ by rw [hπ2]; linarith [hpref.2.2.1 j hj, hB_pred],
      fun i _ ↦ by rw [hπ2]; exact hle_t i, ?_⟩
    rw [aNext_def]; split_ifs with hlt1
    · rw [hπ2]; exact hle_t ⟨luz x + 1, hlt1⟩
    · rw [hπ2, policyValue_canonicalPolicy_s]; exact hnn (Sum.inl .t)

/-- Phase 3, first switch (`enter(ℓ)`): valid Bland step from `oddAfterPhase2` to
`oddAfterPhase3Enter`, with `enter(ℓ)` strictly beating `skip(ℓ)` and `board(ℓ)` (Obs 15). -/
theorem oddAfterPhase3Enter_isBlandStep {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) :
    (blandMDP n hn).IsBlandStep (blandOrder n hn)
      (oddAfterPhase2 n hn x hx1 hodd) (oddAfterPhase3Enter n hn x hx1 hodd) ∧
    (blandMDP n hn).reducedCost (oddAfterPhase2 n hn x hx1 hodd)
        (.a ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩)
        (Sum.inl (aNext ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩)) <
      (blandMDP n hn).reducedCost (oddAfterPhase2 n hn x hx1 hodd)
        (.a ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩)
        (Sum.inl (.b ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩)) ∧
    (blandMDP n hn).reducedCost (oddAfterPhase2 n hn x hx1 hodd)
        (.a ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩) (Sum.inl .t) <
      (blandMDP n hn).reducedCost (oddAfterPhase2 n hn x hx1 hodd)
        (.a ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩)
        (Sum.inl (.b ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩)) := by
  have hx : x < 2 ^ n := by omega
  have hlpos := luz_pos_of_odd hodd
  have hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
  let π₂ := oddAfterPhase2 n hn x hx1 hodd
  let lfin : Fin n := ⟨luz x, hln⟩; let idx : Fin n := ⟨luz x - 1, by omega⟩
  have hwu₂ := oddAfterPhase2_isWeakUnichain hn hx1 hodd
  have hspec := oddAfterPhase2_val_spec hn hx1 hodd; dsimp only at hspec
  obtain ⟨_, ha_l, hb_pred, ht_val, ha_lt, hb_lt, hgt_le, haNext_le⟩ := hspec
  have hrc_enter : (blandMDP n hn).reducedCost π₂ (.a lfin) (Sum.inl (.b lfin)) =
      (2 : ℝ) ^ (luz x + 1) := by rw [MDP.reducedCost_def, reward_enter, ha_l]; ring
  have hrc_skip : (blandMDP n hn).reducedCost π₂ (.a lfin) (Sum.inl (aNext lfin)) <
      (2 : ℝ) ^ (luz x + 1) := by
    rw [MDP.reducedCost_def, reward_skip, zero_add, ha_l]; linarith [haNext_le, ht_val]
  have hrc_board : (blandMDP n hn).reducedCost π₂ (.a lfin) (Sum.inl .t) <
      (2 : ℝ) ^ (luz x + 1) := by
    rw [MDP.reducedCost_def, reward_board, ht_val, ha_l]
    have : (0 : ℝ) < (2 : ℝ) ^ (luz x + 1) := by positivity
    linarith
  have himp : (blandMDP n hn).IsImprovingSwitch π₂ (.a lfin) (Sum.inl (.b lfin)) := by
    rw [MDP.isImprovingSwitch_iff]; refine ⟨enter_mem_agentEdges _, ?_⟩; rw [hrc_enter]; positivity
  have hstep := isBlandStep_of_min himp fun u' v' himp' he ↦ by
    have hbound : ∀ r : Fin n, u' = .a r ∨ u' = .b r → r.1 < luz x := fun r hr ↦
      r_lt_of_lt_n_add_one himp' (luz x) (by rw [blandOrder_enter lfin] at he; exact he) r hr
    by_cases hbp : u' = .b idx
    · refine not_isImprovingSwitch_b_stay hwu₂ idx (oddAfterPhase2_b_pred n hn x hx1 hodd) ?_ v'
        (hbp ▸ himp')
      rw [aNext_of_lt (show idx.1 + 1 < n by dsimp [idx]; omega),
        show (⟨idx.1 + 1, _⟩ : Fin n) = lfin from Fin.ext (by dsimp [idx, lfin]; omega),
        ha_l, hb_pred]; linarith
    · refine not_isImprovingSwitch_odd_below_pred hx1 hodd hwu₂
        (fun j hj ↦ by
          rw [oddAfterPhase2_eq_canon_of_ne hx1 hodd (by simp) (by simp)]
          exact canonicalPolicy_a_enter (bitOf_of_lt_luz hj))
        (fun j hj ↦ by
          rw [oddAfterPhase2_eq_canon_of_ne hx1 hodd
            (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
          exact (odd_canon_prefix_vals hn hx1 hodd).2.2.2 j hj |>.2)
        (by linarith) ha_lt hb_lt hb_pred (by rw [ha_l]; linarith)
        (fun i hi ↦ by
          rcases eq_or_lt_of_le hi with heq | hgt
          · rw [show i = lfin from Fin.ext heq.symm, ha_l, ht_val]
            have hpow : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (luz x + 1) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            norm_num at hpow; linarith
          · exact hgt_le i hgt)
        himp' hbound hbp
  rw [oddAfterPhase3Enter_eq_applySwitch n hn x hx1 hodd]
  refine ⟨hstep, by simpa [π₂, lfin, hrc_enter] using hrc_skip,
    by simpa [π₂, lfin, hrc_enter] using hrc_board⟩

/-- `oddAfterPhase3Enter` is weak unichain for odd `x` with `x + 1 < 2 ^ n`. -/
lemma oddAfterPhase3Enter_isWeakUnichain {n : ℕ} (hn : 1 ≤ n) {x : ℕ}
    (hx1 : x + 1 < 2 ^ n) (hodd : x % 2 = 1) :
    (blandMDP n hn).IsWeakUnichain (oddAfterPhase3Enter n hn x hx1 hodd) := by
  have hstep := (oddAfterPhase3Enter_isBlandStep hn hx1 hodd).1
  rw [MDP.isBlandStep_iff] at hstep; obtain ⟨u, v, himp, heq, _⟩ := hstep; rw [heq]
  exact isWeakUnichain_applySwitch_blandMDP (oddAfterPhase2_isWeakUnichain hn hx1 hodd) himp

/-- Under `oddAfterPhase3Enter`, no vertex points into `.a (luz x)`. -/
lemma oddAfterPhase3Enter_ne_a_luz {n : ℕ} {hn : 1 ≤ n} {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) (u : BlandVertex n) :
    oddAfterPhase3Enter n hn x hx1 hodd u ≠
      Sum.inl (.a ⟨luz x, luz_lt_of_lt_two_pow_sub_one (n := n) (by omega)⟩) := by
  have hlpos := luz_pos_of_odd hodd
  have hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
  rw [oddAfterPhase3Enter_eq]; split_ifs
  · simp
  · cases u with
    | d | s => rw [oddAfterPhase2_eq_canon_of_ne hx1 hodd (by simp) (by simp)]; simp
    | t =>
      rw [oddAfterPhase2_eq_canon_of_ne hx1 hodd (by simp) (by simp), canonicalPolicy_t,
        show (⟨lsb x, lsb_lt_of_lt_two_pow hn (by omega)⟩ : Fin n) = ⟨0, hn⟩ from
          Fin.ext (lsb_eq_zero_of_odd hodd)]
      simp [Fin.ext_iff]; omega
    | a i =>
      rw [oddAfterPhase2_eq_canon_of_ne hx1 hodd (by simp) (by simp), canonicalPolicy_a]
      split_ifs
      · simp
      · rw [aNext_def]; split_ifs
        · intro heq; have h2 := Fin.ext_iff.mp (BlandVertex.a.inj (Sum.inl.inj heq))
          dsimp at h2; have hbt := bitOf_of_lt_luz (x := x) (j := luz x - 1) (by omega)
          rw [show luz x - 1 = i.1 by omega] at hbt; simp_all
        · simp
      · simp
    | b i =>
      by_cases hip : i.1 = luz x - 1
      · rw [show i = ⟨luz x - 1, by omega⟩ from Fin.ext hip, oddAfterPhase2_b_pred n hn x hx1 hodd]
        exact fun h ↦ bNext_ne_a _ _ (Sum.inl.inj h)
      · rw [oddAfterPhase2_eq, ite_eq_right (by
            rintro ⟨_, heq⟩; exact hip (congrArg Fin.val (BlandVertex.b.inj heq))),
          oddAfterPhase1_eq]; split_ifs with h1
        · rw [aNext_def]; split_ifs
          · simp only [ne_eq, Sum.inl.injEq, BlandVertex.a.injEq, Fin.ext_iff]
            have := congrArg Fin.val (BlandVertex.b.inj h1.2); dsimp at this ⊢; omega
          · simp
        · rw [canonicalPolicy_b]; split_ifs
          · exact fun h ↦ bNext_ne_a i _ (Sum.inl.inj h)
          · rw [aNext_def]; split_ifs
            · intro heq; have h2 := Fin.ext_iff.mp (BlandVertex.a.inj (Sum.inl.inj heq))
              dsimp at h2; exact hip (by omega)
            · simp

/-- Policy values under `oddAfterPhase3Enter`. -/
lemma policyValue_oddAfterPhase3Enter_eq {n : ℕ} (hn : 1 ≤ n) {x : ℕ}
    (hx1 : x + 1 < 2 ^ n) (hodd : x % 2 = 1) (w : BlandVertex n ⊕ Empty) :
    let hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
    let π₂ := oddAfterPhase2 n hn x hx1 hodd
    let B₀ := (blandMDP n hn).policyValue π₂ (Sum.inl (.b ⟨luz x, hln⟩))
    (blandMDP n hn).policyValue (oddAfterPhase3Enter n hn x hx1 hodd) w =
      if w = Sum.inl (.a ⟨luz x, hln⟩) then (2 : ℝ) ^ (luz x + 1) + B₀
      else (blandMDP n hn).policyValue π₂ w := by
  intro hln π₂ B₀
  have h1 := policyValue_applySwitch_unreachable (oddAfterPhase2_isWeakUnichain hn hx1 hodd)
    (oddAfterPhase3Enter_isWeakUnichain hn hx1 hodd) (enter_mem_agentEdges ⟨luz x, hln⟩)
    (oddAfterPhase3Enter_eq_applySwitch n hn x hx1 hodd) (oddAfterPhase3Enter_ne_a_luz hx1 hodd) w
  simpa [reward_enter, B₀] using h1

/-- Phase 3, second switch (`travel(ℓ)`): valid Bland step from `oddAfterPhase3Enter` to
`oddAfterPhase3`, and `travel(ℓ)` is the unique improving travel edge (Obs 16). -/
theorem oddAfterPhase3_isBlandStep {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) :
    (blandMDP n hn).IsBlandStep (blandOrder n hn)
      (oddAfterPhase3Enter n hn x hx1 hodd) (oddAfterPhase3 n hn x hx1 hodd) ∧
    (∀ i : Fin n, i ≠ ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩ →
      ¬ (blandMDP n hn).IsImprovingSwitch (oddAfterPhase3Enter n hn x hx1 hodd) .t
        (Sum.inl (.a i))) := by
  have hlpos := luz_pos_of_odd hodd
  have hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
  let π₃E := oddAfterPhase3Enter n hn x hx1 hodd; let lfin : Fin n := ⟨luz x, hln⟩
  have hspec := oddAfterPhase2_val_spec hn hx1 hodd; dsimp only at hspec
  obtain ⟨_, _, _, ht_val, ha_lt, _, hgt_le, _⟩ := hspec
  have hval := policyValue_oddAfterPhase3Enter_eq hn hx1 hodd
  have himp : (blandMDP n hn).IsImprovingSwitch π₃E .t (Sum.inl (.a lfin)) := by
    rw [MDP.isImprovingSwitch_iff]; refine ⟨travel_mem_agentEdges _, ?_⟩
    rw [MDP.reducedCost_def, reward_travel, zero_add, hval, hval]
    simp only [lfin, ↓reduceIte, Sum.inl.injEq, reduceCtorEq, ht_val]; norm_num
  have hno_other : ∀ i : Fin n, i ≠ lfin →
      ¬ (blandMDP n hn).IsImprovingSwitch π₃E .t (Sum.inl (.a i)) := fun i hi himp' ↦ by
    have hpos := himp'.reducedCost_pos
    have hne : (Sum.inl (.a i) : BlandVertex n ⊕ Empty) ≠ Sum.inl (.a lfin) :=
      fun h ↦ hi (BlandVertex.a.inj (Sum.inl.inj h))
    rw [MDP.reducedCost_def, reward_travel, zero_add, hval, hval] at hpos
    simp only [lfin, hne, ↓reduceIte, Sum.inl.injEq, reduceCtorEq] at hpos
    rcases lt_or_gt_of_ne (fun h ↦ hi (Fin.ext h)) with hlt | hgt
    · rw [ha_lt i hlt, ht_val] at hpos
      have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (i.1 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hpow; linarith
    · linarith [hgt_le i hgt]
  have hstep := isBlandStep_of_min himp fun u' v' himp' he ↦ by
    cases u' with
    | t =>
      obtain ⟨j, rfl⟩ := (mem_agentEdges_t_iff v').mp himp'.mem_agentEdges
      exact hno_other j
        (fun hj ↦ by subst hj; rw [blandOrder_travel lfin] at he; exact lt_irrefl _ he) himp'
    | a r =>
      have := (blandOrder_a_bounds himp'.mem_agentEdges).1
      rw [blandOrder_travel lfin] at he; omega
    | b r =>
      have := (blandOrder_b_bounds himp'.mem_agentEdges).1
      rw [blandOrder_travel lfin] at he; omega
    | d =>
      obtain rfl := (mem_agentEdges_d_iff v').mp himp'.mem_agentEdges
      rw [blandOrder_travel lfin, blandOrder_dummy] at he; omega
    | s =>
      obtain rfl := (mem_agentEdges_s_iff v').mp himp'.mem_agentEdges
      rw [blandOrder_travel lfin, blandOrder_sink] at he; omega
  rw [oddAfterPhase3_eq_applySwitch n hn x hx1 hodd]; exact ⟨hstep, hno_other⟩

/-- `oddAfterPhase3` is weak unichain for odd `x` with `x + 1 < 2 ^ n`. -/
lemma oddAfterPhase3_isWeakUnichain {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) : (blandMDP n hn).IsWeakUnichain (oddAfterPhase3 n hn x hx1 hodd) := by
  have hstep := (oddAfterPhase3_isBlandStep hn hx1 hodd).1
  rw [MDP.isBlandStep_iff] at hstep; obtain ⟨u, v, himp, heq, _⟩ := hstep
  rw [heq]; exact isWeakUnichain_applySwitch_blandMDP
    (oddAfterPhase3Enter_isWeakUnichain hn hx1 hodd) himp

end OddCanonicalPhases

end Papers.arxiv_2309_14034
