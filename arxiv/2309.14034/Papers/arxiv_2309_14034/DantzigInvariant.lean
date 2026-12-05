module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann Disser, Nils Mosis, "A unified worst
   case for classical simplex and policy iteration pivot rules", arXiv:2309.14034 (v1),
   https://arxiv.org/abs/2309.14034. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14034.DantzigLemma24

/-!
# Quasi-Twin Invariant, Pending Origins, and Repaired Lemma `\label{pr conditions}`

This module formalizes the quasi-twin invariant (`IsQuasiTwin`), the pending-origin invariant
(`PendingOriginInv`), and the repaired pivot-rule reduction lemma (`repaired_pr_conditions`) from
Disser and Mosis (`arXiv:2309.14034v1`, Section 4), under standard Lean axioms.

## Main declarations

* `blandPrefixPolicy`, `blandPrefixPolicy_zero`, `blandPrefixPolicy_length`,
  `blandPrefixPolicy_mem_blandFullTrace`, `blandPrefixPolicy_isWeakUnichain`,
  `blandPrefixPolicy_step`.
* `IsQuasiTwin`, `isQuasiTwin_twinPolicy`, `isQuasiTwin_not_isImprovingSwitch_base`,
  `isQuasiTwin_x_eq_base_of_improving`, `isQuasiTwin_improving_cases`.
* `PendingOriginInv`, `pendingOriginInv_props`.
* `SatisfiesRepairedPRConditions`, `repaired_pr_conditions`: repaired Lemma
  `\label{pr conditions}` showing every terminating PolicyIteration run on `dantzigMDP` starting
  from `twinPolicy π₀` under a pivot rule satisfying `SatisfiesRepairedPRConditions` executes
  exactly `3 * (blandFullSwitches n hn).length` improving switches (hence `≥ 3 * 2 ^ n`).

## Source correspondence

* `main_arXiv.tex`: Lemma `\label{pr conditions}` (lines
  1747–1772 of `arXiv:2309.14034v1`).

## Formalization Notes

* The literal statement of Lemma `\label{pr conditions}` (`main_arXiv.tex:1747-1772`) fails on a
  `9n - 3`-switch counterexample (`Papers/arxiv_2309_14034/Errata.lean`) because pending
  `(x_{v,π(v)}, v)` cleanup switches may linger across lower-vertex steps and may be interleaved
  via conditions `(a)`–`(b)` whenever `(x_{v,π(v)}, v)` is strictly before any `x_{u,·} → y_{u,·}`
  with `N_V(u) > N_V(v)` and does not block condition `(a)` when `N_V(u) > N_V(v)`.
  `SatisfiesRepairedPRConditions` and `repaired_pr_conditions` give the sharp repair satisfied by
  Bland, Dantzig, Largest Increase, and their combinations.
-/

public section

namespace Papers.arxiv_2309_14034

section RepairedPRConditions

/-- Bland-trace prefix policy after `k` steps of `blandFullSwitches n hn`. -/
noncomputable def blandPrefixPolicy (n : ℕ) (hn : 1 ≤ n) (k : ℕ) : Policy (blandMDP n hn) :=
  applySwitchList (blandMDP n hn) (canonicalPolicy n hn 0 (by positivity))
    ((blandFullSwitches n hn).take k)

/-- Definitional equality for `blandPrefixPolicy`. -/
theorem blandPrefixPolicy_def (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    blandPrefixPolicy n hn k =
      applySwitchList (blandMDP n hn) (canonicalPolicy n hn 0 (by positivity))
        ((blandFullSwitches n hn).take k) := by rfl

/-- At `k = 0`, `blandPrefixPolicy` is `π₀`. -/
@[simp] theorem blandPrefixPolicy_zero (n : ℕ) (hn : 1 ≤ n) :
    blandPrefixPolicy n hn 0 = canonicalPolicy n hn 0 (by positivity) := by
  simp [blandPrefixPolicy]

/-- At `k = (blandFullSwitches n hn).length`, `blandPrefixPolicy` is `optBlandPolicy n hn`. -/
@[simp] theorem blandPrefixPolicy_length (n : ℕ) (hn : 1 ≤ n) :
    blandPrefixPolicy n hn (blandFullSwitches n hn).length = optBlandPolicy n hn := by
  have h1 := switchTrace_getLast (blandMDP n hn) (canonicalPolicy n hn 0 (by positivity))
    (blandFullSwitches n hn)
  have h2 : (switchTrace (blandMDP n hn) (canonicalPolicy n hn 0 (by positivity))
      (blandFullSwitches n hn)).getLast (switchTrace_ne_nil _ _ _) = optBlandPolicy n hn := by
    simpa only [blandFullTrace_def] using blandFullTrace_getLast n hn
  rw [blandPrefixPolicy, List.take_length]
  exact h1.symm.trans h2

/-- Every prefix policy `blandPrefixPolicy n hn k` (`k ≤ len`) belongs to `blandFullTrace n hn`. -/
theorem blandPrefixPolicy_mem_blandFullTrace {n : ℕ} {hn : 1 ≤ n} {k : ℕ}
    (hk : k ≤ (blandFullSwitches n hn).length) :
    blandPrefixPolicy n hn k ∈ blandFullTrace n hn := by
  rw [blandFullTrace_def]
  have hlt : k < (switchTrace (blandMDP n hn) (canonicalPolicy n hn 0 (by positivity))
      (blandFullSwitches n hn)).length := by
    rw [switchTrace_length]; omega
  have heq : blandPrefixPolicy n hn k =
      (switchTrace (blandMDP n hn) (canonicalPolicy n hn 0 (by positivity))
        (blandFullSwitches n hn))[k]'hlt := by
    rw [blandPrefixPolicy, switchTrace_getElem _ _ _ k hk]
  rw [heq]; exact List.getElem_mem hlt

/-- Every prefix policy `blandPrefixPolicy n hn k` (`k ≤ len`) is weak unichain. -/
theorem blandPrefixPolicy_isWeakUnichain {n : ℕ} {hn : 1 ≤ n} {k : ℕ}
    (hk : k ≤ (blandFullSwitches n hn).length) :
    (blandMDP n hn).IsWeakUnichain (blandPrefixPolicy n hn k) :=
  ((blandMDP n hn).policyIteration_visits_weakUnichain_and_optimal (pi0_isWeakUnichain n hn)
    ⟨optBlandPolicy n hn, optBlandPolicy_isWeakUnichain n hn, optBlandPolicy_isOptimalPolicy n hn⟩
    (blandFullTrace_isPIRun n hn)).1 _ (blandPrefixPolicy_mem_blandFullTrace hk)

/-- Single-step Bland transition from `blandPrefixPolicy n hn k` to `k + 1`. -/
theorem blandPrefixPolicy_step {n : ℕ} {hn : 1 ≤ n} {k : ℕ}
    (hk : k < (blandFullSwitches n hn).length) :
    let e := toNonSinkEdge (blandFullSwitches n hn)[k]
      (blandFullSwitches_src_ne_s (List.getElem_mem hk))
    (blandMDP n hn).IsBlandStep (blandOrder n hn)
      (blandPrefixPolicy n hn k) (blandPrefixPolicy n hn (k + 1)) ∧
    blandPrefixPolicy n hn (k + 1) =
      (blandMDP n hn).applySwitch (blandPrefixPolicy n hn k)
        e.src (Sum.inl e.dst) e.mem_agentEdges_src_dst ∧
    (blandMDP n hn).IsImprovingSwitch (blandPrefixPolicy n hn k) e.src (Sum.inl e.dst) := by
  dsimp only
  let B := blandMDP n hn
  let e := toNonSinkEdge (blandFullSwitches n hn)[k]
    (blandFullSwitches_src_ne_s (List.getElem_mem hk))
  have hsp : blandFullSwitches n hn =
      (blandFullSwitches n hn).take k ++
        e.1 :: (blandFullSwitches n hn).drop (k + 1) := by
    have h1 := List.cons_getElem_drop_succ (h := hk)
    rw [toNonSinkEdge_val]
    conv_lhs => rw [← List.take_append_drop k (blandFullSwitches n hn), ← h1]
  have hspec := (blandFullStepSpec_iff _ _ _ _ _).mp
    (traceStepAll_elim (blandFullSwitches_traceStepAll n hn)
      ((blandFullSwitches n hn).take k) e.1 ((blandFullSwitches n hn).drop (k + 1)) hsp)
  have happ : blandPrefixPolicy n hn (k + 1) =
      B.applySwitch (blandPrefixPolicy n hn k) e.src (Sum.inl e.dst) e.mem_agentEdges_src_dst := by
    rw [blandPrefixPolicy, List.take_succ_eq_append_getElem hk, applySwitchList_append,
      applySwitchList_cons, applySwitchList_nil]
    simp only [B, blandPrefixPolicy_def, e, toNonSinkEdge_src, toNonSinkEdge_sum_inl_dst]
  have happ_e : (blandMDP n hn).applySwitch (blandPrefixPolicy n hn k)
      e.1.1.1 e.1.1.2 e.1.2 = blandPrefixPolicy n hn (k + 1) := by
    rw [happ]; simp only [B, BlandNonSinkEdge.src_def, ← e.sum_inl_dst]
  have hbl : B.IsBlandStep (blandOrder n hn) (blandPrefixPolicy n hn k)
      (blandPrefixPolicy n hn (k + 1)) := by
    dsimp only [B]; rw [← happ_e]; exact hspec.1
  have himp := (isImprovingSwitch_of_isBlandStep_applySwitch
    (blandPrefixPolicy_isWeakUnichain hk.le) hspec.1).1
  exact ⟨hbl, happ, by simpa only [BlandNonSinkEdge.src_def, ← e.sum_inl_dst] using himp⟩

/-- A policy `σ` on `dantzigMDP` is **quasi-twin** to `π` when it projects cleanly onto `π` and
every active `x_{v,w} → y_{v,w}` edge is either active in `π` or has an improving `x_{v,w} → v`
cleanup switch. -/
def IsQuasiTwin {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1}
    (σ : Policy (dantzigMDP n hn p hp)) (π : Policy (blandMDP n hn)) : Prop :=
  ProjectsTo σ π ∧
    ∀ e : BlandNonSinkEdge n hn, σ (.x e) = Sum.inr e →
      e = activeNonSinkEdge π e.src_ne_s ∨
        (dantzigMDP n hn p hp).IsImprovingSwitch σ (.x e) (Sum.inl (.base e.src))

/-- Definitional equality for `IsQuasiTwin`. -/
theorem isQuasiTwin_def {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1}
    (σ : Policy (dantzigMDP n hn p hp)) (π : Policy (blandMDP n hn)) :
    IsQuasiTwin σ π = (ProjectsTo σ π ∧
      ∀ e : BlandNonSinkEdge n hn, σ (.x e) = Sum.inr e →
        e = activeNonSinkEdge π e.src_ne_s ∨
          (dantzigMDP n hn p hp).IsImprovingSwitch σ (.x e) (Sum.inl (.base e.src))) := by rfl

/-- Every twin policy `twinPolicy π` is quasi-twin to `π`. -/
theorem isQuasiTwin_twinPolicy {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1} (π : Policy (blandMDP n hn)) :
    IsQuasiTwin (twinPolicy (p := p) (hp := hp) π) π := by
  refine ⟨projectsTo_twin π, fun e he ↦ Or.inl ?_⟩
  rw [twinPolicy_x] at he; split_ifs at he with hact
  exact ((activeNonSinkEdge_eq_iff π e.src_ne_s e).mpr ⟨rfl, hact⟩).symm

/-- No `baseToX` switch can be improving under a quasi-twin policy `σ`. -/
theorem isQuasiTwin_not_isImprovingSwitch_base {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1} {σ : Policy (dantzigMDP n hn p hp)}
    {π : Policy (blandMDP n hn)} (hπ : (blandMDP n hn).IsWeakUnichain π)
    (hqt : IsQuasiTwin σ π) (v : BlandVertex n)
    (w : DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn) :
    ¬ (dantzigMDP n hn p hp).IsImprovingSwitch σ (.base v) w := by
  intro himp; have hwu := projectsTo_isWeakUnichain hπ hqt.1
  by_cases hvs : v = .s
  · subst hvs; exact (dantzigMDP n hn p hp).not_isImprovingSwitch_sink hwu
      (isSink_dantzigMDP n hn p hp) w himp
  · obtain ⟨e, hes, rfl⟩ := (mem_agentEdges_base_iff hvs w).mp himp.mem_agentEdges
    rcases (mem_agentEdges_x_iff e (σ (.x e))).mp (σ.mem_agentEdges (.x e)) with hx | hy
    · have hbell := ((dantzigMDP n hn p hp).satisfiesBellman_policyValue hwu).agent_eq (.x e)
      rw [hx, reward_x_eq_zero, zero_add, hes] at hbell
      have hrc := himp.reducedCost_pos
      rw [MDP.reducedCost_def, reward_base_eq_zero, zero_add, hbell] at hrc; linarith
    · rcases hqt.2 e hy with heq | himp_x
      · have hproj := ((projectsTo_def _ _).mp hqt.1 v hvs).1
        have ha : activeNonSinkEdge π hvs = e := by
          have h1 : activeNonSinkEdge π hvs = activeNonSinkEdge π e.src_ne_s := by
            subst hes; rfl
          exact h1.trans heq.symm
        rw [ha] at hproj
        exact dantzig_not_isImprovingSwitch_of_active hwu hproj himp
      · have hrc1 := himp.reducedCost_pos; have hrc2 := himp_x.reducedCost_pos
        rw [MDP.reducedCost_def, reward_base_eq_zero, zero_add] at hrc1
        rw [MDP.reducedCost_def, reward_x_eq_zero, zero_add, hes] at hrc2; linarith

/-- Under `IsQuasiTwin σ π` and `B.IsImprovingSwitch π e.src (Sum.inl e.dst)`, `σ (.x e)` is at
`.base e.src` and `(.x e, y_e)` is improving for `σ`. -/
theorem isQuasiTwin_x_eq_base_of_improving {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1} {σ : Policy (dantzigMDP n hn p hp)}
    {π : Policy (blandMDP n hn)} (hπ : (blandMDP n hn).IsWeakUnichain π)
    (hqt : IsQuasiTwin σ π) {e : BlandNonSinkEdge n hn}
    (himp : (blandMDP n hn).IsImprovingSwitch π e.src (Sum.inl e.dst)) :
    σ (.x e) = Sum.inl (.base e.src) ∧
      (dantzigMDP n hn p hp).IsImprovingSwitch σ (.x e) (Sum.inr e) := by
  have hx : σ (.x e) = Sum.inl (.base e.src) := by
    rcases (mem_agentEdges_x_iff e (σ (.x e))).mp (σ.mem_agentEdges (.x e)) with h | h
    · exact h
    · exfalso; rcases hqt.2 e h with heq | himp_x
      · have hact : π e.src = Sum.inl e.dst :=
          ((activeNonSinkEdge_eq_iff π e.src_ne_s e).mp heq.symm).2
        exact not_isImprovingSwitch_of_active hπ hact himp
      · have hneg := ((projectsTo_isImp_xToBase_iff hπ hqt.1 e).mp himp_x).2
        linarith [himp.reducedCost_pos]
  refine ⟨hx, ((dantzigMDP n hn p hp).isImprovingSwitch_iff _ _ _).mpr
    ⟨xToY_mem_agentEdges e, ?_⟩⟩
  rw [projectsTo_rc_xToY hπ hqt.1 e hx]
  exact mul_pos (hp e.src e.src_ne_s).1 himp.reducedCost_pos

/-- Any improving switch at a quasi-twin policy `σ` is either `xToBase e_p` or `xToY e'` with
`e'` improving in `π`. -/
theorem isQuasiTwin_improving_cases {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1} {σ : Policy (dantzigMDP n hn p hp)}
    {π : Policy (blandMDP n hn)} (hπ : (blandMDP n hn).IsWeakUnichain π)
    (hqt : IsQuasiTwin σ π) {u : DantzigAgentVertex n hn}
    {v : DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn}
    (himp : (dantzigMDP n hn p hp).IsImprovingSwitch σ u v) :
    (∃ e_p : BlandNonSinkEdge n hn, u = .x e_p ∧ v = Sum.inl (.base e_p.src)) ∨
    (∃ e' : BlandNonSinkEdge n hn, u = .x e' ∧ v = Sum.inr e' ∧
      (blandMDP n hn).IsImprovingSwitch π e'.src (Sum.inl e'.dst)) := by
  have hwu := projectsTo_isWeakUnichain hπ hqt.1
  cases u with
  | base z => exact absurd himp (isQuasiTwin_not_isImprovingSwitch_base hπ hqt z v)
  | z ez =>
    have hz := (mem_agentEdges_z_iff ez v).mp himp.mem_agentEdges
    exact absurd himp (dantzig_not_isImprovingSwitch_of_active hwu
      (((mem_agentEdges_z_iff ez (σ (.z ez))).mp (σ.mem_agentEdges (.z ez))).trans hz.symm))
  | x e =>
    rcases (mem_agentEdges_x_iff e v).mp himp.mem_agentEdges with rfl | rfl
    · exact Or.inl ⟨e, rfl, rfl⟩
    · have hx : σ (.x e) = Sum.inl (.base e.src) := by
        rcases (mem_agentEdges_x_iff e (σ (.x e))).mp (σ.mem_agentEdges (.x e)) with h | h
        · exact h
        · exact absurd himp (dantzig_not_isImprovingSwitch_of_active hwu h)
      have hrc := himp.reducedCost_pos; rw [projectsTo_rc_xToY hπ hqt.1 e hx] at hrc
      have hpos : 0 < (blandMDP n hn).reducedCost π e.src (Sum.inl e.dst) :=
        (mul_pos_iff_of_pos_left (hp e.src e.src_ne_s).1).mp hrc
      exact Or.inr ⟨e, rfl, rfl, ((blandMDP n hn).isImprovingSwitch_iff _ _ _).mpr
        ⟨e.mem_agentEdges_src_dst, hpos⟩⟩

/-- Every pending `(x_e, .base e.src)` switch at prefix step `k` originated at an earlier switch
`k₁ < k` at `e.src`, with no strictly higher vertex switched in between. -/
def PendingOriginInv (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (e : BlandNonSinkEdge n hn) : Prop :=
  ∃ (k₁ : ℕ) (_ : k₁ < k) (hk₁ : k₁ < (blandFullSwitches n hn).length),
    e = activeNonSinkEdge (blandPrefixPolicy n hn k₁)
      (blandFullSwitches_src_ne_s (List.getElem_mem hk₁)) ∧
    (blandFullSwitches n hn)[k₁].1.1 = e.src ∧
    ∀ j, k₁ < j → j < k → ∃ hj : j < (blandFullSwitches n hn).length,
      blandVertexOrder n (blandFullSwitches n hn)[j].1.1 ≤ blandVertexOrder n e.src

/-- Definitional equality for `PendingOriginInv`. -/
theorem pendingOriginInv_def (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (e : BlandNonSinkEdge n hn) :
    PendingOriginInv n hn k e =
      ∃ (k₁ : ℕ) (_ : k₁ < k) (hk₁ : k₁ < (blandFullSwitches n hn).length),
        e = activeNonSinkEdge (blandPrefixPolicy n hn k₁)
          (blandFullSwitches_src_ne_s (List.getElem_mem hk₁)) ∧
        (blandFullSwitches n hn)[k₁].1.1 = e.src ∧
        ∀ j, k₁ < j → j < k → ∃ hj : j < (blandFullSwitches n hn).length,
          blandVertexOrder n (blandFullSwitches n hn)[j].1.1 ≤ blandVertexOrder n e.src := by rfl

private lemma blandFullSwitches_no_same_src_of_le {n : ℕ} {hn : 1 ≤ n} {k₁ k_hi : ℕ}
    (hlt : k₁ < k_hi) (hk_hi : k_hi < (blandFullSwitches n hn).length)
    (hle : ∀ j, k₁ < j → j < k_hi → ∃ hj : j < (blandFullSwitches n hn).length,
      blandVertexOrder n (blandFullSwitches n hn)[j].1.1 ≤
        blandVertexOrder n (blandFullSwitches n hn)[k₁].1.1) :
    (blandFullSwitches n hn)[k_hi].1.1 ≠ (blandFullSwitches n hn)[k₁].1.1 := by
  intro heq
  let l := blandFullSwitches n hn
  let l₁ := l.take k₁; let l₂ := (l.drop (k₁ + 1)).take (k_hi - (k₁ + 1))
  let l₃ := l.drop (k_hi + 1)
  have htake : l.take k_hi = l₁ ++ l[k₁] :: l₂ := by
    have hadd : k_hi = (k₁ + 1) + (k_hi - (k₁ + 1)) := by omega
    conv_lhs => rw [hadd, List.take_add]
    rw [List.take_succ_eq_append_getElem (show k₁ < l.length from by dsimp only [l]; omega)]
    rw [List.append_assoc]; rfl
  have hsplit : l = l₁ ++ l[k₁] :: l₂ ++ l[k_hi] :: l₃ := by
    conv_lhs =>
      rw [← List.take_append_drop k_hi l, ← List.cons_getElem_drop_succ (h := hk_hi), htake]
  obtain ⟨e', he', hgt⟩ := blandFullSwitches_revisit_higher_vertex hsplit heq.symm
  obtain ⟨m, hm_len, rfl⟩ := List.mem_iff_getElem.mp he'
  have hm_lt : m < k_hi - (k₁ + 1) := by
    have := List.length_take_le (k_hi - (k₁ + 1)) (l.drop (k₁ + 1))
    dsimp only [l₂] at hm_len ⊢; omega
  have hj_lt : k₁ + 1 + m < l.length := by dsimp only [l]; omega
  have he_eq : l₂[m] = l[k₁ + 1 + m] := by simp [l₂, l]
  obtain ⟨_, hle_m⟩ := hle (k₁ + 1 + m) (by omega) (by omega)
  rw [he_eq] at hgt; dsimp only [l] at hgt hle_m; omega

/-- Consequences of `PendingOriginInv n hn k e` for `k ≤ (blandFullSwitches n hn).length`:
1. `e` has strictly negative reduced cost at `blandPrefixPolicy n hn k`;
2. `e` is not the active edge of `blandPrefixPolicy n hn k`;
3. if `k < len`, the `k`-th switch does not originate at `e.src`. -/
theorem pendingOriginInv_props {n : ℕ} {hn : 1 ≤ n} {k : ℕ}
    (hk : k ≤ (blandFullSwitches n hn).length) {e : BlandNonSinkEdge n hn}
    (hpend : PendingOriginInv n hn k e) :
    (blandMDP n hn).reducedCost (blandPrefixPolicy n hn k) e.src (Sum.inl e.dst) < 0 ∧
    e ≠ activeNonSinkEdge (blandPrefixPolicy n hn k) e.src_ne_s ∧
    ∀ hlt : k < (blandFullSwitches n hn).length, (blandFullSwitches n hn)[k].1.1 ≠ e.src := by
  let B := blandMDP n hn; let π₀ := canonicalPolicy n hn 0 (by positivity)
  let l := blandFullSwitches n hn
  obtain ⟨k₁, hk₁k, hk₁, he_act, hk₁_src, hle⟩ := hpend
  have hle' : ∀ j, k₁ < j → j < k → ∃ hj : j < l.length,
      blandVertexOrder n l[j].1.1 ≤ blandVertexOrder n l[k₁].1.1 := fun j h1 h2 ↦ by
    obtain ⟨hj, h⟩ := hle j h1 h2; exact ⟨hj, hk₁_src ▸ h⟩
  have hmid_ne : ∀ j, k₁ < j → j < k → ∃ hj : j < l.length, l[j].1.1 ≠ e.src := fun j h1 h2 ↦
    ⟨by dsimp only [l]; omega, hk₁_src ▸ blandFullSwitches_no_same_src_of_le h1
      (by omega) fun r hr1 hr2 ↦ hle' r hr1 (by omega)⟩
  have hmid_lt : ∀ j, k₁ < j → j < k → ∃ hj : j < l.length,
      blandVertexOrder n l[j].1.1 < blandVertexOrder n e.src := fun j h1 h2 ↦ by
    obtain ⟨hj, hle_j⟩ := hle j h1 h2; obtain ⟨_, hne_j⟩ := hmid_ne j h1 h2
    exact ⟨hj, lt_of_le_of_ne hle_j fun h ↦ hne_j (blandVertexOrder_injective n h)⟩
  let l₁ := l.take k₁; let l_mid := (l.drop (k₁ + 1)).take (k - (k₁ + 1))
  let l₂ := l_mid ++ l.drop k
  have hsplit : l = l₁ ++ l[k₁] :: l₂ := by
    have h1 : l.take k = l₁ ++ l[k₁] :: l_mid := by
      have hadd : k = (k₁ + 1) + (k - (k₁ + 1)) := by omega
      conv_lhs => rw [hadd, List.take_add]
      rw [List.take_succ_eq_append_getElem (show k₁ < l.length from hk₁), List.append_assoc]
      rfl
    have h2 : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
    conv_lhs => rw [h2, h1]
    rw [List.append_assoc, List.cons_append]
  have hag : ∀ z : BlandVertex n, blandVertexOrder n l[k₁].1.1 ≤ blandVertexOrder n z →
      blandPrefixPolicy n hn k z = applySwitchList B π₀ (l₁ ++ [l[k₁]]) z := by
    intro z hz
    have htake_k : l.take k = (l₁ ++ [l[k₁]]) ++ l_mid := by
      have hadd : k = (k₁ + 1) + (k - (k₁ + 1)) := by omega
      conv_lhs => rw [hadd, List.take_add]
      rw [List.take_succ_eq_append_getElem (show k₁ < l.length from hk₁)]
    rw [blandPrefixPolicy, htake_k, applySwitchList_append]
    refine applySwitchList_eq_of_forall_ne B _ l_mid fun e' he' hsrc ↦ ?_
    obtain ⟨m, hm_len, rfl⟩ := List.mem_iff_getElem.mp he'
    have hm_lt : m < k - (k₁ + 1) := by
      have := List.length_take_le (k - (k₁ + 1)) (l.drop (k₁ + 1))
      dsimp only [l_mid] at hm_len ⊢; omega
    have he_eq : l_mid[m]'hm_len = l[k₁ + 1 + m]'(by dsimp only [l]; omega) := by simp [l_mid]
    obtain ⟨_, hlt_m⟩ := hmid_lt (k₁ + 1 + m) (by omega) (by omega)
    rw [he_eq] at hsrc; dsimp only [l] at hsrc hlt_m
    rw [hsrc] at hlt_m; dsimp only [l] at hz; rw [hk₁_src] at hz; omega
  have ht_ge : B.policyValue (applySwitchList B π₀ (l₁ ++ [l[k₁]])) (Sum.inl .t) ≤
      B.policyValue (blandPrefixPolicy n hn k) (Sum.inl .t) := by
    have hstep_le : ∀ d m, k₁ + 1 + d = m → m ≤ k →
        B.policyValue (blandPrefixPolicy n hn (k₁ + 1)) (Sum.inl .t) ≤
          B.policyValue (blandPrefixPolicy n hn m) (Sum.inl .t) := by
      intro d; induction d with
      | zero => intro m hm _; subst hm; rfl
      | succ d ih =>
        intro m hm hmk
        have hlt_m : k₁ + 1 + d < l.length := by dsimp only [l]; omega
        obtain ⟨_, happ_d, himp_d⟩ := blandPrefixPolicy_step hlt_m
        have hle_d := ih (k₁ + 1 + d) rfl (by omega)
        have hwu1 := blandPrefixPolicy_isWeakUnichain hlt_m.le
        have hwu2 := blandPrefixPolicy_isWeakUnichain (n := n) (hn := hn) (k := k₁ + 1 + d + 1)
          (by dsimp only [l] at hlt_m; omega)
        have hle_step := B.policyValue_le_applySwitch hwu1 himp_d
          (by dsimp only [B] at happ_d ⊢; exact happ_d ▸ hwu2) (Sum.inl .t)
        rw [← happ_d] at hle_step; rw [← hm]; exact hle_d.trans hle_step
    have h1 : blandPrefixPolicy n hn (k₁ + 1) = applySwitchList B π₀ (l₁ ++ [l[k₁]]) := by
      rw [blandPrefixPolicy, List.take_succ_eq_append_getElem hk₁]
    rw [← h1]; exact hstep_le (k - (k₁ + 1)) k (by omega) le_rfl
  have hne_dst : Sum.inl e.dst ≠ applySwitchList B π₀ (l₁ ++ [l[k₁]]) l[k₁].1.1 := by
    rw [applySwitchList_append, applySwitchList_cons, applySwitchList_nil, MDP.applySwitch_apply,
      ite_eq_left rfl]
    have hst := (blandPrefixPolicy_step hk₁).2.2
    have hwu_k1 := blandPrefixPolicy_isWeakUnichain hk₁.le
    intro heq
    have hact_k1 : blandPrefixPolicy n hn k₁ e.src = Sum.inl e.dst := by
      have h := ((activeNonSinkEdge_eq_iff (blandPrefixPolicy n hn k₁)
        (blandFullSwitches_src_ne_s (List.getElem_mem hk₁)) e).mp he_act.symm).2
      rwa [hk₁_src] at h
    have hst_e : B.IsImprovingSwitch (blandPrefixPolicy n hn k₁)
        (blandFullSwitches n hn)[k₁].1.1 (blandFullSwitches n hn)[k₁].1.2 := by
      simpa only [toNonSinkEdge_src, toNonSinkEdge_sum_inl_dst] using hst
    have hl_eq : (blandFullSwitches n hn)[k₁].1.2 = Sum.inl e.dst := heq.symm
    rw [hl_eq, hk₁_src] at hst_e
    exact not_isImprovingSwitch_of_active hwu_k1 hact_k1 hst_e
  have hrc_neg := blandPostSwitch_reducedCost_neg hsplit (blandPrefixPolicy_isWeakUnichain hk)
    hag ht_ge (Sum.inl e.dst) (by rw [hk₁_src]; exact e.mem_agentEdges_src_dst) hne_dst
  rw [hk₁_src] at hrc_neg
  refine ⟨hrc_neg, fun heq ↦ ?_, fun hlt ↦ ?_⟩
  · have hact : blandPrefixPolicy n hn k e.src = Sum.inl e.dst :=
      ((activeNonSinkEdge_eq_iff (blandPrefixPolicy n hn k) e.src_ne_s e).mp heq.symm).2
    have hself := B.reducedCost_self (blandPrefixPolicy_isWeakUnichain hk) e.src
    rw [hact] at hself; linarith
  · exact hk₁_src ▸ blandFullSwitches_no_same_src_of_le hk₁k hlt hle'

/-- Repaired conditions `(a)` and `(b)` of Lemma `\label{pr conditions}` for a PolicyIteration
step relation `step` on `dantzigMDP n hn p hp`. -/
def SatisfiesRepairedPRConditions (n : ℕ) (hn : 1 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1)
    (step : Policy (dantzigMDP n hn p hp) → Policy (dantzigMDP n hn p hp) → Prop) : Prop :=
  let G := dantzigMDP n hn p hp; let B := blandMDP n hn
  (∀ (π π' : Policy B) (e : BlandNonSinkEdge n hn),
    π ∈ blandFullTrace n hn → B.IsBlandStep (blandOrder n hn) π π' →
    π' = B.applySwitch π e.src (Sum.inl e.dst) e.mem_agentEdges_src_dst →
    B.IsImprovingSwitch π e.src (Sum.inl e.dst) →
    ∀ σ : Policy G, IsQuasiTwin σ π →
      (∀ σ' : Policy G, G.IsPIStep σ σ' → step σ σ' →
        (∃ e_p : BlandNonSinkEdge n hn,
          G.IsImprovingSwitch σ (.x e_p) (Sum.inl (.base e_p.src)) ∧
          σ' = G.applySwitch σ (.x e_p) (Sum.inl (.base e_p.src))
            (xToBase_mem_agentEdges e_p)) ∨
        σ' = G.applySwitch σ (.x e) (Sum.inr e) (xToY_mem_agentEdges e)) ∧
      ((∀ e_p : BlandNonSinkEdge n hn,
          G.IsImprovingSwitch σ (.x e_p) (Sum.inl (.base e_p.src)) →
          blandVertexOrder n e.src < blandVertexOrder n e_p.src) →
        let σ_half := G.applySwitch σ (.x e) (Sum.inr e) (xToY_mem_agentEdges e)
        ∀ σ' : Policy G, G.IsPIStep σ_half σ' → step σ_half σ' →
          (∃ e_p : BlandNonSinkEdge n hn,
            G.IsImprovingSwitch σ_half (.x e_p) (Sum.inl (.base e_p.src)) ∧
            σ' = G.applySwitch σ_half (.x e_p) (Sum.inl (.base e_p.src))
              (xToBase_mem_agentEdges e_p)) ∨
          σ' = G.applySwitch σ_half (.base e.src) (Sum.inl (.x e)) (baseToX_mem_agentEdges e))) ∧
  (∀ σ : Policy G, G.IsWeakUnichain σ →
    (∀ u : BlandVertex n, 0 ≤ G.policyValue σ (Sum.inl (.base u))) →
    ∀ (σ' : Policy G) (e_u : BlandNonSinkEdge n hn),
      G.IsPIStep σ σ' → step σ σ' →
      σ' = G.applySwitch σ (.x e_u) (Sum.inr e_u) (xToY_mem_agentEdges e_u) →
      G.IsImprovingSwitch σ (.x e_u) (Sum.inr e_u) →
      ∀ e_v : BlandNonSinkEdge n hn,
        G.IsImprovingSwitch σ (.x e_v) (Sum.inl (.base e_v.src)) →
        blandVertexOrder n e_u.src ≤ blandVertexOrder n e_v.src)

/-- Definitional equality for `SatisfiesRepairedPRConditions`. -/
theorem satisfiesRepairedPRConditions_def (n : ℕ) (hn : 1 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1)
    (step : Policy (dantzigMDP n hn p hp) → Policy (dantzigMDP n hn p hp) → Prop) :
    SatisfiesRepairedPRConditions n hn p hp step =
      (let G := dantzigMDP n hn p hp; let B := blandMDP n hn
      (∀ (π π' : Policy B) (e : BlandNonSinkEdge n hn),
        π ∈ blandFullTrace n hn → B.IsBlandStep (blandOrder n hn) π π' →
        π' = B.applySwitch π e.src (Sum.inl e.dst) e.mem_agentEdges_src_dst →
        B.IsImprovingSwitch π e.src (Sum.inl e.dst) →
        ∀ σ : Policy G, IsQuasiTwin σ π →
          (∀ σ' : Policy G, G.IsPIStep σ σ' → step σ σ' →
            (∃ e_p : BlandNonSinkEdge n hn,
              G.IsImprovingSwitch σ (.x e_p) (Sum.inl (.base e_p.src)) ∧
              σ' = G.applySwitch σ (.x e_p) (Sum.inl (.base e_p.src))
                (xToBase_mem_agentEdges e_p)) ∨
            σ' = G.applySwitch σ (.x e) (Sum.inr e) (xToY_mem_agentEdges e)) ∧
          ((∀ e_p : BlandNonSinkEdge n hn,
              G.IsImprovingSwitch σ (.x e_p) (Sum.inl (.base e_p.src)) →
              blandVertexOrder n e.src < blandVertexOrder n e_p.src) →
            let σ_half := G.applySwitch σ (.x e) (Sum.inr e) (xToY_mem_agentEdges e)
            ∀ σ' : Policy G, G.IsPIStep σ_half σ' → step σ_half σ' →
              (∃ e_p : BlandNonSinkEdge n hn,
                G.IsImprovingSwitch σ_half (.x e_p) (Sum.inl (.base e_p.src)) ∧
                σ' = G.applySwitch σ_half (.x e_p) (Sum.inl (.base e_p.src))
                  (xToBase_mem_agentEdges e_p)) ∨
              σ' = G.applySwitch σ_half (.base e.src) (Sum.inl (.x e))
                (baseToX_mem_agentEdges e))) ∧
      (∀ σ : Policy G, G.IsWeakUnichain σ →
        (∀ u : BlandVertex n, 0 ≤ G.policyValue σ (Sum.inl (.base u))) →
        ∀ (σ' : Policy G) (e_u : BlandNonSinkEdge n hn),
          G.IsPIStep σ σ' → step σ σ' →
          σ' = G.applySwitch σ (.x e_u) (Sum.inr e_u) (xToY_mem_agentEdges e_u) →
          G.IsImprovingSwitch σ (.x e_u) (Sum.inr e_u) →
          ∀ e_v : BlandNonSinkEdge n hn,
            G.IsImprovingSwitch σ (.x e_v) (Sum.inl (.base e_v.src)) →
            blandVertexOrder n e_u.src ≤ blandVertexOrder n e_v.src)) := by rfl

private lemma applySwitch_xToBase_isQuasiTwin {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1} {σ : Policy (dantzigMDP n hn p hp)}
    {π : Policy (blandMDP n hn)} (hπ : (blandMDP n hn).IsWeakUnichain π)
    (hqt : IsQuasiTwin σ π) {e_p : BlandNonSinkEdge n hn}
    (hne : e_p ≠ activeNonSinkEdge π e_p.src_ne_s) :
    let G := dantzigMDP n hn p hp
    let σ' := G.applySwitch σ (.x e_p) (Sum.inl (.base e_p.src)) (xToBase_mem_agentEdges e_p)
    IsQuasiTwin σ' π ∧ ∀ e : BlandNonSinkEdge n hn,
      (G.IsImprovingSwitch σ' (.x e) (Sum.inl (.base e.src)) ↔
        e ≠ e_p ∧ G.IsImprovingSwitch σ (.x e) (Sum.inl (.base e.src))) := by
  dsimp only; let G := dantzigMDP n hn p hp
  let σ' := G.applySwitch σ (.x e_p) (Sum.inl (.base e_p.src)) (xToBase_mem_agentEdges e_p)
  have hproj' : ProjectsTo σ' π := projectsTo_applySwitch_x hqt.1 (xToBase_mem_agentEdges e_p)
    fun v hv h ↦ hne (by
      have hv_eq : v = e_p.src := (activeNonSinkEdge_src π hv).symm.trans
        (congrArg BlandNonSinkEdge.src h)
      subst hv_eq; exact h.symm)
  have himp_iff : ∀ e : BlandNonSinkEdge n hn,
      G.IsImprovingSwitch σ' (.x e) (Sum.inl (.base e.src)) ↔
        e ≠ e_p ∧ G.IsImprovingSwitch σ (.x e) (Sum.inl (.base e.src)) := by
    intro e
    rw [projectsTo_isImp_xToBase_iff hπ hproj' e, projectsTo_isImp_xToBase_iff hπ hqt.1 e]
    by_cases he : e = e_p
    · subst he; simp [σ']
    · simp [σ', he]
  refine ⟨⟨hproj', fun e he ↦ ?_⟩, himp_iff⟩
  have he_ne : e ≠ e_p := fun h ↦ by subst h; simp at he
  have hσe : σ (.x e) = Sum.inr e := by simpa [σ', he_ne] using he
  rcases hqt.2 e hσe with h1 | h2
  · exact Or.inl h1
  · exact Or.inr ((himp_iff e).mpr ⟨he_ne, h2⟩)

/-- **Repaired Lemma 25 (`repaired_pr_conditions`)**: every terminating
PolicyIteration run on `dantzigMDP` starting at `twinPolicy π₀` under a pivot rule satisfying
`SatisfiesRepairedPRConditions` takes exactly `3 * (blandFullSwitches n hn).length` improving
switches, hence at least `3 * 2 ^ n` switches. -/
theorem repaired_pr_conditions {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1}
    {step : Policy (dantzigMDP n hn p hp) → Policy (dantzigMDP n hn p hp) → Prop}
    (hpr : SatisfiesRepairedPRConditions n hn p hp step)
    {trace : List (Policy (dantzigMDP n hn p hp))}
    (hrun : (dantzigMDP n hn p hp).IsPIRun step
      (twinPolicy (p := p) (hp := hp) (canonicalPolicy n hn 0 (by positivity))) trace) :
    trace.length - 1 = 3 * (blandFullSwitches n hn).length ∧ 3 * 2 ^ n ≤ trace.length - 1 := by
  classical
  let G := dantzigMDP n hn p hp; let B := blandMDP n hn
  let len := (blandFullSwitches n hn).length
  let pending (σ : Policy G) : Finset (BlandNonSinkEdge n hn) :=
    Finset.univ.filter fun e ↦ G.IsImprovingSwitch σ (.x e) (Sum.inl (.base e.src))
  let Inv (m : ℕ) (σ : Policy G) : Prop :=
    ∃ (k : ℕ) (hk : k ≤ len) (half : Bool),
      m + (pending σ).card = 3 * k + (if half then 1 else 0) ∧
      (∀ e_p ∈ pending σ, PendingOriginInv n hn k e_p) ∧
      (match half with
      | false => IsQuasiTwin σ (blandPrefixPolicy n hn k)
      | true => ∃ hlt : k < len,
          let e_k := toNonSinkEdge (blandFullSwitches n hn)[k]
            (blandFullSwitches_src_ne_s (List.getElem_mem hlt))
          let σ_pre := G.applySwitch σ (.x e_k) (Sum.inl (.base e_k.src))
            (xToBase_mem_agentEdges e_k)
          σ (.x e_k) = Sum.inr e_k ∧
          IsQuasiTwin σ_pre (blandPrefixPolicy n hn k) ∧
          ∀ e_p, G.IsImprovingSwitch σ_pre (.x e_p) (Sum.inl (.base e_p.src)) →
            blandVertexOrder n e_k.src < blandVertexOrder n e_p.src)
  obtain ⟨hne, hhead, hchain, hlast⟩ := (G.isPIRun_iff _ _ _).mp hrun
  have hinv : ∀ (m : ℕ) (hm : m < trace.length), Inv m (trace)[m] := by
    intro m; induction m with
    | zero =>
      intro _; have h0 : (trace)[0] = twinPolicy (p := p) (hp := hp)
          (canonicalPolicy n hn 0 (by positivity)) :=
        (List.head_eq_getElem_zero hne).symm.trans hhead
      rw [h0]
      have hemp : pending (twinPolicy (p := p) (hp := hp)
          (canonicalPolicy n hn 0 (by positivity))) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro e he
        rw [Finset.mem_filter] at he
        obtain ⟨_, _, hxy⟩ := only_xy_improving_for_twin (pi0_isWeakUnichain n hn) he.2
        cases hxy
      refine ⟨0, Nat.zero_le _, false, by simp [hemp], fun e he ↦ by simp [hemp] at he,
        blandPrefixPolicy_zero n hn ▸
          isQuasiTwin_twinPolicy (p := p) (hp := hp) (canonicalPolicy n hn 0 (by positivity))⟩
    | succ m ih =>
      intro hm
      obtain ⟨k, hk, half, hcnt, hpend, hst⟩ := ih (by omega)
      have ⟨hpi, hstep⟩ := (List.isChain_iff_getElem.mp hchain) m hm
      have ⟨hwu_m, hnn_m⟩ := isWeakUnichain_and_base_nonneg_of_isPIRun hrun
        (List.getElem_mem (show m < trace.length by omega))
      cases half with
      | false =>
        dsimp only at hst
        by_cases hlt : k < len
        · let e_k := toNonSinkEdge (blandFullSwitches n hn)[k]
            (blandFullSwitches_src_ne_s (List.getElem_mem hlt))
          obtain ⟨hbl_k, happ_k, himp_k⟩ := blandPrefixPolicy_step hlt
          have ha1 := (hpr.1 (blandPrefixPolicy n hn k) (blandPrefixPolicy n hn (k + 1)) e_k
            (blandPrefixPolicy_mem_blandFullTrace hk) hbl_k happ_k himp_k (trace)[m] hst).1
            (trace)[m + 1] hpi hstep
          rcases ha1 with ⟨e_p, himp_p, happ_p⟩ | happ_y
          · have hpi_p : PendingOriginInv n hn k e_p :=
              hpend e_p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, himp_p⟩)
            have hne_p := (pendingOriginInv_props hk hpi_p).2.1
            obtain ⟨hqt', himp_iff⟩ :=
              applySwitch_xToBase_isQuasiTwin (blandPrefixPolicy_isWeakUnichain hk) hst hne_p
            have hpend_eq : pending (trace)[m + 1] = (pending (trace)[m]).erase e_p := by
              ext e; simp only [pending, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_erase, happ_p]; exact himp_iff e
            have hcard : (pending (trace)[m + 1]).card = (pending (trace)[m]).card - 1 := by
              rw [hpend_eq]; exact Finset.card_erase_of_mem
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, himp_p⟩)
            have hpos : 1 ≤ (pending (trace)[m]).card := Finset.card_pos.mpr
              ⟨e_p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, himp_p⟩⟩
            refine ⟨k, hk, false,
              by simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hcnt ⊢; omega,
              fun e he ↦ ?_, by rw [happ_p]; exact hqt'⟩
            rw [hpend_eq, Finset.mem_erase] at he; exact hpend e he.2
          · obtain ⟨hx_k, himp_xk⟩ := isQuasiTwin_x_eq_base_of_improving
              (blandPrefixPolicy_isWeakUnichain hk) hst himp_k
            have h_b := hpr.2 (trace)[m] hwu_m hnn_m (trace)[m + 1] e_k hpi hstep happ_y himp_xk
            have hpre_eq : G.applySwitch (trace)[m + 1] (.x e_k) (Sum.inl (.base e_k.src))
                (xToBase_mem_agentEdges e_k) = (trace)[m] := by
              ext u; by_cases hu : u = .x e_k
              · subst hu; rw [MDP.applySwitch_apply, ite_eq_left rfl, hx_k]
              · rw [MDP.applySwitch_apply, ite_eq_right hu, happ_y, MDP.applySwitch_apply,
                  ite_eq_right hu]
            have hlt_all : ∀ e_p, G.IsImprovingSwitch (trace)[m] (.x e_p)
                (Sum.inl (.base e_p.src)) →
                blandVertexOrder n e_k.src < blandVertexOrder n e_p.src := fun e_p hp_imp ↦ by
              have hle := h_b e_p hp_imp
              have hne_s := (pendingOriginInv_props hk
                (hpend e_p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_imp⟩))).2.2 hlt
              exact lt_of_le_of_ne hle fun h ↦
                hne_s ((toNonSinkEdge_src _ _).symm.trans (blandVertexOrder_injective n h))
            have hne_act : activeNonSinkEdge (blandPrefixPolicy n hn k) e_k.src_ne_s ≠ e_k := by
              intro h
              have hact : blandPrefixPolicy n hn k e_k.src = Sum.inl e_k.dst :=
                ((activeNonSinkEdge_eq_iff _ e_k.src_ne_s e_k).mp h).2
              exact not_isImprovingSwitch_of_active
                (blandPrefixPolicy_isWeakUnichain hk) hact himp_k
            have hproj_next : ProjectsTo (trace)[m + 1] (blandPrefixPolicy n hn k) := by
              rw [happ_y]; exact projectsTo_applySwitch_x hst.1 (xToY_mem_agentEdges e_k)
                fun v hv h ↦ hne_act (by
                  have hv_eq : v = e_k.src := (activeNonSinkEdge_src _ hv).symm.trans
                    (congrArg BlandNonSinkEdge.src h)
                  subst hv_eq; exact h)
            have hpend_eq : pending (trace)[m + 1] = pending (trace)[m] := by
              ext e; simp only [pending, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [projectsTo_isImp_xToBase_iff (blandPrefixPolicy_isWeakUnichain hk) hproj_next e,
                projectsTo_isImp_xToBase_iff (blandPrefixPolicy_isWeakUnichain hk) hst.1 e]
              by_cases he : e = e_k
              · subst he; have hpos := himp_k.reducedCost_pos; constructor <;> intro ⟨_, hneg⟩ <;>
                  linarith
              · simp [happ_y, he]
            refine ⟨k, hk, true, by
              rw [hpend_eq]
              simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hcnt
              simp only [↓reduceIte]
              omega,
              fun e he ↦ hpend e (hpend_eq ▸ he),
              ⟨hlt, by rw [happ_y, MDP.applySwitch_apply, ite_eq_left rfl],
                by rwa [hpre_eq], by rwa [hpre_eq]⟩⟩
        · have hk_eq : k = len := by omega
          subst hk_eq; rw [blandPrefixPolicy_length] at hst
          obtain ⟨u, v, himp_uv, happ_uv⟩ := (G.isPIStep_iff _ _).mp hpi
          rcases isQuasiTwin_improving_cases (optBlandPolicy_isWeakUnichain n hn) hst himp_uv with
            ⟨e_p, rfl, rfl⟩ | ⟨e', rfl, rfl, himp_b⟩
          · have hpi_p : PendingOriginInv n hn len e_p :=
              hpend e_p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, himp_uv⟩)
            have hne_p := (pendingOriginInv_props hk hpi_p).2.1
            rw [blandPrefixPolicy_length] at hne_p
            obtain ⟨hqt', himp_iff⟩ :=
              applySwitch_xToBase_isQuasiTwin (optBlandPolicy_isWeakUnichain n hn) hst hne_p
            have hpend_eq : pending (trace)[m + 1] = (pending (trace)[m]).erase e_p := by
              ext e; simp only [pending, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_erase, happ_uv]; exact himp_iff e
            have hcard : (pending (trace)[m + 1]).card = (pending (trace)[m]).card - 1 := by
              rw [hpend_eq]; exact Finset.card_erase_of_mem
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, himp_uv⟩)
            have hpos : 1 ≤ (pending (trace)[m]).card := Finset.card_pos.mpr
              ⟨e_p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, himp_uv⟩⟩
            refine ⟨len, le_rfl, false,
              by simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hcnt ⊢; omega,
              fun e he ↦ ?_, by dsimp only; rw [happ_uv, blandPrefixPolicy_length]; exact hqt'⟩
            rw [hpend_eq, Finset.mem_erase] at he; exact hpend e he.2
          · exact absurd ⟨e'.src, Sum.inl e'.dst, himp_b⟩
              (optBlandPolicy_not_exists_isImprovingSwitch n hn)
      | true =>
        obtain ⟨hlt, hx_k, hqt_pre, hlt_pre⟩ := hst
        let e_k := toNonSinkEdge (blandFullSwitches n hn)[k]
          (blandFullSwitches_src_ne_s (List.getElem_mem hlt))
        let σ_pre := G.applySwitch (trace)[m] (.x e_k) (Sum.inl (.base e_k.src))
          (xToBase_mem_agentEdges e_k)
        have hm_eq_half : (trace)[m] =
            G.applySwitch σ_pre (.x e_k) (Sum.inr e_k) (xToY_mem_agentEdges e_k) := by
          ext u; by_cases hu : u = .x e_k
          · subst hu; rw [MDP.applySwitch_apply, ite_eq_left rfl]; dsimp only [e_k]; exact hx_k
          · simp [σ_pre, hu]
        obtain ⟨hbl_k, happ_k, himp_k⟩ := blandPrefixPolicy_step hlt
        have happ_k' : blandPrefixPolicy n hn (k + 1) =
            B.applySwitch (blandPrefixPolicy n hn k) e_k.src (Sum.inl e_k.dst)
              e_k.mem_agentEdges_src_dst := happ_k
        have ha2 := (hpr.1 (blandPrefixPolicy n hn k) (blandPrefixPolicy n hn (k + 1)) e_k
          (blandPrefixPolicy_mem_blandFullTrace hk) hbl_k happ_k himp_k σ_pre hqt_pre).2
          hlt_pre (trace)[m + 1] (by rwa [← hm_eq_half]) (by rwa [← hm_eq_half])
        rw [← hm_eq_half] at ha2
        have hne_act : activeNonSinkEdge (blandPrefixPolicy n hn k) e_k.src_ne_s ≠ e_k := by
          intro h
          have hact : blandPrefixPolicy n hn k e_k.src = Sum.inl e_k.dst :=
            ((activeNonSinkEdge_eq_iff _ e_k.src_ne_s e_k).mp h).2
          exact not_isImprovingSwitch_of_active (blandPrefixPolicy_isWeakUnichain hk) hact himp_k
        have hproj_m : ProjectsTo (trace)[m] (blandPrefixPolicy n hn k) := by
          rw [hm_eq_half]; exact projectsTo_applySwitch_x hqt_pre.1 (xToY_mem_agentEdges e_k)
            fun v hv h ↦ hne_act (by
              have hv_eq : v = e_k.src := (activeNonSinkEdge_src _ hv).symm.trans
                (congrArg BlandNonSinkEdge.src h)
              subst hv_eq; exact h)
        rcases ha2 with ⟨e_p, himp_p, happ_p⟩ | happ_b
        · have hne_pk : e_p ≠ e_k := by
            intro h; subst h
            have hneg := ((projectsTo_isImp_xToBase_iff (blandPrefixPolicy_isWeakUnichain hk)
              hproj_m e_k).mp himp_p).2
            linarith [himp_k.reducedCost_pos]
          have hpi_p : PendingOriginInv n hn k e_p :=
            hpend e_p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, himp_p⟩)
          have hne_p := (pendingOriginInv_props hk hpi_p).2.1
          let σ'_pre := G.applySwitch (trace)[m + 1] (.x e_k) (Sum.inl (.base e_k.src))
            (xToBase_mem_agentEdges e_k)
          have hpre_sw : σ'_pre =
              G.applySwitch σ_pre (.x e_p) (Sum.inl (.base e_p.src))
                (xToBase_mem_agentEdges e_p) := by
            ext u; by_cases h1 : u = .x e_k <;> by_cases h2 : u = .x e_p
            · exact absurd (DantzigAgentVertex.x.inj (h1.symm.trans h2)).symm hne_pk
            · simp [σ'_pre, happ_p, σ_pre, h1, hne_pk.symm]
            · simp [σ'_pre, happ_p, σ_pre, h2, hne_pk]
            · simp [σ'_pre, happ_p, σ_pre, h1, h2]
          obtain ⟨hqt'_pre, himp_iff⟩ :=
            applySwitch_xToBase_isQuasiTwin (blandPrefixPolicy_isWeakUnichain hk) hqt_pre hne_p
          rw [← hpre_sw] at hqt'_pre
          have hlt'_pre : ∀ e_q, G.IsImprovingSwitch σ'_pre (.x e_q) (Sum.inl (.base e_q.src)) →
              blandVertexOrder n e_k.src < blandVertexOrder n e_q.src := fun e_q hq ↦ by
            rw [hpre_sw] at hq; exact hlt_pre e_q ((himp_iff e_q).mp hq).2
          have hproj_next : ProjectsTo (trace)[m + 1] (blandPrefixPolicy n hn k) := by
            rw [happ_p]; exact projectsTo_applySwitch_x hproj_m (xToBase_mem_agentEdges e_p)
              fun v hv h ↦ hne_p (by
                have hv_eq : v = e_p.src := (activeNonSinkEdge_src _ hv).symm.trans
                  (congrArg BlandNonSinkEdge.src h)
                subst hv_eq; exact h.symm)
          have hpend_eq : pending (trace)[m + 1] = (pending (trace)[m]).erase e_p := by
            ext e; simp only [pending, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_erase]
            rw [projectsTo_isImp_xToBase_iff (blandPrefixPolicy_isWeakUnichain hk) hproj_next e,
              projectsTo_isImp_xToBase_iff (blandPrefixPolicy_isWeakUnichain hk) hproj_m e]
            by_cases he : e = e_p
            · subst he; simp [happ_p]
            · simp [happ_p, he]
          have hcard : (pending (trace)[m + 1]).card = (pending (trace)[m]).card - 1 := by
            rw [hpend_eq]; exact Finset.card_erase_of_mem
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, himp_p⟩)
          have hpos : 1 ≤ (pending (trace)[m]).card := Finset.card_pos.mpr
            ⟨e_p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, himp_p⟩⟩
          have hxk_next : (trace)[m + 1] (.x e_k) = Sum.inr e_k := by
            rw [happ_p, MDP.applySwitch_apply,
              ite_eq_right (fun h ↦ hne_pk (DantzigAgentVertex.x.inj h).symm)]
            dsimp only [e_k]; exact hx_k
          refine ⟨k, hk, true,
            by simp only [↓reduceIte] at hcnt ⊢; omega,
            fun e he ↦ ?_, ⟨hlt, by dsimp only [e_k] at hxk_next; exact hxk_next,
              hqt'_pre, hlt'_pre⟩⟩
          rw [hpend_eq, Finset.mem_erase] at he; exact hpend e he.2
        · let e₀ := activeNonSinkEdge (blandPrefixPolicy n hn k) e_k.src_ne_s
          have hwu_k1 := blandPrefixPolicy_isWeakUnichain hlt
          have hproj_k1 : ProjectsTo (trace)[m + 1] (blandPrefixPolicy n hn (k + 1)) := by
            rw [projectsTo_def]; intro v hv; by_cases hve : v = e_k.src
            · subst hve
              have ha : activeNonSinkEdge (blandPrefixPolicy n hn (k + 1)) hv = e_k :=
                (activeNonSinkEdge_eq_iff _ hv _).mpr ⟨rfl, by simp [happ_k']⟩
              rw [ha]; refine ⟨by simp [happ_b], ?_⟩
              rw [happ_b, MDP.applySwitch_apply, ite_eq_right (by simp)]
              dsimp only [e_k]; exact hx_k
            · have ha : activeNonSinkEdge (blandPrefixPolicy n hn (k + 1)) hv =
                  activeNonSinkEdge (blandPrefixPolicy n hn k) hv :=
                (activeNonSinkEdge_eq_iff _ hv _).mpr ⟨activeNonSinkEdge_src _ hv, by
                  rw [happ_k', MDP.applySwitch_apply, ite_eq_right hve, activeNonSinkEdge_dst,
                    sum_inl_policyNext]⟩
              rw [ha, happ_b, MDP.applySwitch_apply,
                ite_eq_right (mt DantzigAgentVertex.base.inj hve),
                MDP.applySwitch_apply, ite_eq_right (by simp)]
              exact (projectsTo_def _ _).mp hproj_m v hv
          have hpo_e0 : PendingOriginInv n hn (k + 1) e₀ := by
            refine ⟨k, Nat.lt_succ_self k, hlt, ?_, ?_, fun j h1 h2 ↦ by omega⟩
            · exact ((activeNonSinkEdge_eq_iff _ _ e₀).mpr
                ⟨(activeNonSinkEdge_src _ _).trans (toNonSinkEdge_src _ _), by
                  rw [← toNonSinkEdge_src (blandFullSwitches n hn)[k] _, activeNonSinkEdge_dst,
                    sum_inl_policyNext]⟩).symm
            · exact ((activeNonSinkEdge_src _ _).trans (toNonSinkEdge_src _ _)).symm
          have hneg₀ := (pendingOriginInv_props hlt hpo_e0).1
          have hx0 : (trace)[m + 1] (.x e₀) = Sum.inr e₀ := by
            have h1 := ((projectsTo_def _ _).mp hproj_m e_k.src e_k.src_ne_s).2
            change (trace)[m] (.x e₀) = Sum.inr e₀ at h1; simp [happ_b, h1]
          have himp₀ : G.IsImprovingSwitch (trace)[m + 1] (.x e₀) (Sum.inl (.base e₀.src)) :=
            (projectsTo_isImp_xToBase_iff hwu_k1 hproj_k1 e₀).mpr ⟨hx0, hneg₀⟩
          have he₀_not : e₀ ∉ pending (trace)[m] := by
            intro h; dsimp only [pending] at h; rw [Finset.mem_filter] at h
            have hneg := ((projectsTo_isImp_xToBase_iff (blandPrefixPolicy_isWeakUnichain hk)
              hproj_m e₀).mp h.2).2
            rw [activeNonSinkEdge_src] at hneg
            have hself := B.reducedCost_self (blandPrefixPolicy_isWeakUnichain hk) e_k.src
            have hact : blandPrefixPolicy n hn k e_k.src = Sum.inl e₀.dst := by
              rw [activeNonSinkEdge_dst, sum_inl_policyNext]
            rw [hact] at hself; linarith
          have hpend_next : ∀ e ∈ pending (trace)[m], PendingOriginInv n hn (k + 1) e := by
            intro e he; dsimp only [pending] at he; rw [Finset.mem_filter] at he
            have himp_pre : G.IsImprovingSwitch σ_pre (.x e) (Sum.inl (.base e.src)) := by
              have hne_ek : e ≠ e_k := by
                intro h; subst h
                have hneg := ((projectsTo_isImp_xToBase_iff (blandPrefixPolicy_isWeakUnichain hk)
                  hproj_m e_k).mp he.2).2
                linarith [himp_k.reducedCost_pos]
              rw [projectsTo_isImp_xToBase_iff (blandPrefixPolicy_isWeakUnichain hk) hqt_pre.1 e]
              have h1 := (projectsTo_isImp_xToBase_iff (blandPrefixPolicy_isWeakUnichain hk)
                hproj_m e).mp he.2
              refine ⟨?_, h1.2⟩
              rw [MDP.applySwitch_apply, ite_eq_right (mt DantzigAgentVertex.x.inj hne_ek)]
              exact h1.1
            have hlt_ek := hlt_pre e himp_pre
            obtain ⟨k₁, hk₁k, hk₁, he_act, hk₁_src, hle⟩ := hpend e (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, he.2⟩)
            refine ⟨k₁, by omega, hk₁, he_act, hk₁_src, fun j h1 h2 ↦ ?_⟩
            by_cases hjk : j < k
            · exact hle j h1 hjk
            · obtain rfl : j = k := by omega
              rw [toNonSinkEdge_src] at hlt_ek
              exact ⟨hlt, hlt_ek.le⟩
          have hpend_eq : pending (trace)[m + 1] = insert e₀ (pending (trace)[m]) := by
            ext e; simp only [pending, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert]
            rw [projectsTo_isImp_xToBase_iff hwu_k1 hproj_k1 e,
              projectsTo_isImp_xToBase_iff (blandPrefixPolicy_isWeakUnichain hk) hproj_m e]
            constructor
            · rintro ⟨hxe', hneg'⟩
              by_cases hee₀ : e = e₀
              · exact Or.inl hee₀
              · right; have hne_ek : e ≠ e_k := by
                  intro h; subst h
                  have hact : blandPrefixPolicy n hn (k + 1) e_k.src = Sum.inl e_k.dst := by
                    simp [happ_k']
                  have hself := B.reducedCost_self hwu_k1 e_k.src
                  rw [hact] at hself; linarith
                have hxe : (trace)[m] (.x e) = Sum.inr e := by simpa [happ_b] using hxe'
                have hxe_pre : σ_pre (.x e) = Sum.inr e := by simpa [σ_pre, hne_ek] using hxe
                rcases hqt_pre.2 e hxe_pre with hact | himp_pre
                · exfalso
                  have hsrc_ne : e.src ≠ e_k.src := fun h ↦ hee₀ ((BlandNonSinkEdge.eq_iff _ _).mpr
                    ⟨h.trans (activeNonSinkEdge_src _ _).symm, Sum.inl.inj (by
                      have h1 := ((activeNonSinkEdge_eq_iff _ e.src_ne_s e).mp hact.symm).2
                      have h2 : blandPrefixPolicy n hn k e_k.src = Sum.inl e₀.dst := by
                        rw [activeNonSinkEdge_dst, sum_inl_policyNext]
                      rw [← h, h1] at h2; exact h2)⟩)
                  have hact' : e = activeNonSinkEdge (blandPrefixPolicy n hn (k + 1)) e.src_ne_s :=
                    ((activeNonSinkEdge_eq_iff _ e.src_ne_s e).mpr ⟨rfl, by
                      rw [happ_k', MDP.applySwitch_apply, ite_eq_right hsrc_ne]
                      exact ((activeNonSinkEdge_eq_iff _ e.src_ne_s e).mp hact.symm).2⟩).symm
                  have hself := B.reducedCost_self hwu_k1 e.src
                  have hd : blandPrefixPolicy n hn (k + 1) e.src = Sum.inl e.dst :=
                    ((activeNonSinkEdge_eq_iff _ e.src_ne_s e).mp hact'.symm).2
                  rw [hd] at hself; linarith
                · exact ⟨hxe, ((projectsTo_isImp_xToBase_iff (blandPrefixPolicy_isWeakUnichain hk)
                    hqt_pre.1 e).mp himp_pre).2⟩
            · rintro (rfl | ⟨hxe, hneg⟩)
              · exact ⟨hx0, hneg₀⟩
              · have he_mem : e ∈ pending (trace)[m] := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (projectsTo_isImp_xToBase_iff (blandPrefixPolicy_isWeakUnichain hk) hproj_m e).mpr
                    ⟨hxe, hneg⟩⟩
                exact ⟨by simpa [happ_b] using hxe, (pendingOriginInv_props hlt
                  (hpend_next e he_mem)).1⟩
          have hqt_next : IsQuasiTwin (trace)[m + 1] (blandPrefixPolicy n hn (k + 1)) := by
            refine ⟨hproj_k1, fun e hxe' ↦ ?_⟩
            by_cases hee₀ : e = e₀
            · subst hee₀; exact Or.inr himp₀
            · by_cases hek : e = e_k
              · subst hek
                exact Or.inl ((activeNonSinkEdge_eq_iff _ e_k.src_ne_s e_k).mpr
                  ⟨rfl, by simp [happ_k']⟩).symm
              · have hxe : (trace)[m] (.x e) = Sum.inr e := by simpa [happ_b] using hxe'
                have hxe_pre : σ_pre (.x e) = Sum.inr e := by simpa [σ_pre, hek] using hxe
                rcases hqt_pre.2 e hxe_pre with hact | himp_pre
                · have hsrc_ne : e.src ≠ e_k.src := fun h ↦ hee₀ ((BlandNonSinkEdge.eq_iff _ _).mpr
                    ⟨h.trans (activeNonSinkEdge_src _ _).symm, Sum.inl.inj (by
                      have h1 := ((activeNonSinkEdge_eq_iff _ e.src_ne_s e).mp hact.symm).2
                      have h2 : blandPrefixPolicy n hn k e_k.src = Sum.inl e₀.dst := by
                        rw [activeNonSinkEdge_dst, sum_inl_policyNext]
                      rw [← h, h1] at h2; exact h2)⟩)
                  exact Or.inl ((activeNonSinkEdge_eq_iff _ e.src_ne_s e).mpr ⟨rfl, by
                    rw [happ_k', MDP.applySwitch_apply, ite_eq_right hsrc_ne]
                    exact ((activeNonSinkEdge_eq_iff _ e.src_ne_s e).mp hact.symm).2⟩).symm
                · have he_imp_m : G.IsImprovingSwitch (trace)[m] (.x e) (Sum.inl (.base e.src)) :=
                    (projectsTo_isImp_xToBase_iff (blandPrefixPolicy_isWeakUnichain hk)
                      hproj_m e).mpr ⟨hxe, ((projectsTo_isImp_xToBase_iff
                        (blandPrefixPolicy_isWeakUnichain hk) hqt_pre.1 e).mp himp_pre).2⟩
                  have hpo := hpend_next e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_imp_m⟩)
                  exact Or.inr ((projectsTo_isImp_xToBase_iff hwu_k1 hproj_k1 e).mpr
                    ⟨hxe', (pendingOriginInv_props hlt hpo).1⟩)
          have hcard : (pending (trace)[m + 1]).card = (pending (trace)[m]).card + 1 := by
            rw [hpend_eq, Finset.card_insert_of_notMem he₀_not]
          refine ⟨k + 1, hlt, false, by
            simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at ⊢
            simp only [↓reduceIte] at hcnt
            omega,
            fun e he ↦ ?_, hqt_next⟩
          rw [hpend_eq, Finset.mem_insert] at he
          rcases he with rfl | he
          · exact hpo_e0
          · exact hpend_next e he
  have hlen_pos : 0 < trace.length := List.length_pos_of_ne_nil hne
  have hm_lt : trace.length - 1 < trace.length := Nat.sub_lt hlen_pos Nat.one_pos
  obtain ⟨k, hk, half, hcnt, _, hst⟩ := hinv (trace.length - 1) hm_lt
  have hlast' : ¬ ∃ u v, G.IsImprovingSwitch (trace)[trace.length - 1] u v := by
    rwa [← List.getLast_eq_getElem hne]
  have hemp : pending (trace)[trace.length - 1] = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦
      hlast' ⟨.x e, Sum.inl (.base e.src), (Finset.mem_filter.mp he).2⟩
  have hhalf_f : half = false := by
    cases half
    · rfl
    · exfalso; obtain ⟨hlt, hx_k, hqt_pre, _⟩ := hst
      let e_k := toNonSinkEdge (blandFullSwitches n hn)[k]
        (blandFullSwitches_src_ne_s (List.getElem_mem hlt))
      let σ_pre := G.applySwitch (trace)[trace.length - 1] (.x e_k) (Sum.inl (.base e_k.src))
        (xToBase_mem_agentEdges e_k)
      have h_eq : (trace)[trace.length - 1] =
          G.applySwitch σ_pre (.x e_k) (Sum.inr e_k) (xToY_mem_agentEdges e_k) := by
        ext u; by_cases hu : u = .x e_k
        · subst hu; rw [MDP.applySwitch_apply, ite_eq_left rfl]; dsimp only [e_k]; exact hx_k
        · simp [σ_pre, hu]
      obtain ⟨_, _, himp_k⟩ := blandPrefixPolicy_step hlt
      have hne_act : activeNonSinkEdge (blandPrefixPolicy n hn k) e_k.src_ne_s ≠ e_k := by
        intro h
        have hact : blandPrefixPolicy n hn k e_k.src = Sum.inl e_k.dst :=
          ((activeNonSinkEdge_eq_iff _ e_k.src_ne_s e_k).mp h).2
        exact not_isImprovingSwitch_of_active (blandPrefixPolicy_isWeakUnichain hk) hact himp_k
      have hproj_end : ProjectsTo (trace)[trace.length - 1] (blandPrefixPolicy n hn k) := by
        rw [h_eq]; exact projectsTo_applySwitch_x hqt_pre.1 (xToY_mem_agentEdges e_k)
          fun v hv h ↦ hne_act (by
            have hv_eq : v = e_k.src := (activeNonSinkEdge_src _ hv).symm.trans
              (congrArg BlandNonSinkEdge.src h)
            subst hv_eq; exact h)
      have hrc := projectsTo_rc_baseToX (blandPrefixPolicy_isWeakUnichain hk) hproj_end e_k hx_k
      have hpos :
          0 < G.reducedCost (trace)[trace.length - 1] (.base e_k.src) (Sum.inl (.x e_k)) := by
        rw [hrc]; exact mul_pos (hp e_k.src e_k.src_ne_s).1 himp_k.reducedCost_pos
      exact hlast' ⟨.base e_k.src, Sum.inl (.x e_k),
        (G.isImprovingSwitch_iff _ _ _).mpr ⟨baseToX_mem_agentEdges e_k, hpos⟩⟩
  subst hhalf_f; dsimp only at hst
  have hk_eq : k = len := by
    by_contra hne_k; have hlt : k < len := lt_of_le_of_ne hk hne_k
    let e_k := toNonSinkEdge (blandFullSwitches n hn)[k]
      (blandFullSwitches_src_ne_s (List.getElem_mem hlt))
    obtain ⟨_, _, himp_k⟩ := blandPrefixPolicy_step hlt
    exact hlast' ⟨.x e_k, Sum.inr e_k, (isQuasiTwin_x_eq_base_of_improving
      (blandPrefixPolicy_isWeakUnichain hk) hst himp_k).2⟩
  rw [hk_eq, hemp, Finset.card_empty] at hcnt
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hcnt
  exact ⟨hcnt, by have := two_pow_le_blandFullSwitches_length n hn; omega⟩

end RepairedPRConditions

end Papers.arxiv_2309_14034
