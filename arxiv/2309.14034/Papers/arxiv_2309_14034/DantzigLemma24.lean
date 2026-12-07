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

public import Papers.arxiv_2309_14034.BlandPostSwitch
public import Papers.arxiv_2309_14034.ErrataGadgets

/-!
# Projection Helpers, Value Modification, and Lemma 24 (`xv before succeeding`)

This module formalizes general `dantzigMDP` projection and value-modification helpers, split lemmas
along `blandFullSwitches`, weak-unichain value nonnegativity along `dantzigMDP` PolicyIteration
runs starting at `twinPolicy π₀`, and Lemma 24 (`xv_before_succeeding`) from Disser and Mosis
(`arXiv:2309.14034v2`, Section 4), under standard Lean axioms.

## Main declarations

* `toNonSinkEdge`, `dantzig_not_isImprovingSwitch_of_active`,
  `split_blandFullSwitches_of_mem_isBlandStep`, `projectsTo_inducedBlandPolicy`,
  `inducedBlandPolicy_eq_of_projectsTo`, `dantzig_policyValue_modify_x`,
  `applySwitch_x_no_incoming`, `sum_policyValue_sub_eq_reducedCost_x`,
  `isWeakUnichain_and_base_nonneg_of_isPIRun`.
* `xv_before_succeeding`: Lemma 24.

## Source correspondence

* `main_arXiv.tex`: Lemma 24 (`\label{xv before succeeding}`,
  lines 1693–1743 of `arXiv:2309.14034v2`).

## Formalization Notes

None (see `Papers/arxiv_2309_14034/Errata.lean` and `DantzigInvariant.lean` for Lemma
`\label{pr conditions}`).
-/

public section

namespace Papers.arxiv_2309_14034

/-! ### Part 1: General Projection, Value Modification, and No-Incoming Helpers -/

section GeneralHelpers

/-- View an agent edge of `blandMDP n hn` whose source is not `.s` as a `BlandNonSinkEdge`. -/
def toNonSinkEdge {n : ℕ} {hn : 1 ≤ n} (e : (blandMDP n hn).AgentEdge) (hne : e.1.1 ≠ .s) :
    BlandNonSinkEdge n hn :=
  ⟨e, hne⟩

/-- Underlying `AgentEdge` of `toNonSinkEdge`. -/
@[simp] theorem toNonSinkEdge_val {n : ℕ} {hn : 1 ≤ n} (e : (blandMDP n hn).AgentEdge)
    (hne : e.1.1 ≠ .s) : (toNonSinkEdge e hne).1 = e := by rfl

/-- Source vertex of `toNonSinkEdge`. -/
@[simp] theorem toNonSinkEdge_src {n : ℕ} {hn : 1 ≤ n} (e : (blandMDP n hn).AgentEdge)
    (hne : e.1.1 ≠ .s) : (toNonSinkEdge e hne).src = e.1.1 := by
  rw [BlandNonSinkEdge.src_def]; rfl

/-- Destination vertex of `toNonSinkEdge`. -/
@[simp] theorem toNonSinkEdge_sum_inl_dst {n : ℕ} {hn : 1 ≤ n} (e : (blandMDP n hn).AgentEdge)
    (hne : e.1.1 ≠ .s) : Sum.inl (toNonSinkEdge e hne).dst = e.1.2 :=
  (toNonSinkEdge e hne).sum_inl_dst

/-- No active edge `(u, σ u)` can be an improving switch in `dantzigMDP` under weak unichain `σ`.
-/
theorem dantzig_not_isImprovingSwitch_of_active {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1} {σ : Policy (dantzigMDP n hn p hp)}
    (hσ : (dantzigMDP n hn p hp).IsWeakUnichain σ) {u : DantzigAgentVertex n hn}
    {v : DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn} (hact : σ u = v) :
    ¬ (dantzigMDP n hn p hp).IsImprovingSwitch σ u v := fun h ↦ by
  linarith [h.reducedCost_pos, hact ▸ (dantzigMDP n hn p hp).reducedCost_self hσ u]

/-- Splitting `blandFullSwitches` at a Bland step executed from `π ∈ blandFullTrace n hn`. -/
theorem split_blandFullSwitches_of_mem_isBlandStep {n : ℕ} {hn : 1 ≤ n}
    {π π' : Policy (blandMDP n hn)} (hmem : π ∈ blandFullTrace n hn)
    (hbl : (blandMDP n hn).IsBlandStep (blandOrder n hn) π π')
    {e : BlandNonSinkEdge n hn}
    (happ : π' = (blandMDP n hn).applySwitch π e.src (Sum.inl e.dst) e.mem_agentEdges_src_dst) :
    ∃ l₁ l₂ : List (blandMDP n hn).AgentEdge,
      blandFullSwitches n hn = l₁ ++ e.1 :: l₂ ∧
      π = applySwitchList (blandMDP n hn) (canonicalPolicy n hn 0 (by positivity)) l₁ := by
  let B := blandMDP n hn; let π₀ := canonicalPolicy n hn 0 (by positivity)
  rw [blandFullTrace_def, mem_switchTrace_iff] at hmem
  rcases hmem with ⟨l₁, e', l₂, hsp, rfl⟩ | rfl
  · have hspec := (blandFullStepSpec_iff _ _ _ _ _).mp
      (traceStepAll_elim (blandFullSwitches_traceStepAll n hn) l₁ e' l₂ hsp)
    have hbl' := hspec.1; have hwu := hspec.2.1
    have heq : B.applySwitch (applySwitchList B π₀ l₁) e'.1.1 e'.1.2 e'.2 = π' :=
      hbl'.unique (blandOrder_injective n hn) hbl
    rw [happ] at heq
    have himp' := (isImprovingSwitch_of_isBlandStep_applySwitch hwu hbl').1
    obtain ⟨u, v, himp, happ', _⟩ := (B.isBlandStep_iff _ _ _).mp hbl
    have he_ne : Sum.inl e.dst ≠ (applySwitchList B π₀ l₁) e.src := by
      intro hact
      have hu : u = e.src := by
        by_contra hne
        have h1 : π' u = (applySwitchList B π₀ l₁) u := by
          rw [happ, MDP.applySwitch_apply, ite_eq_right hne]
        have h2 : π' u = v := by
          rw [happ', MDP.applySwitch_apply, ite_eq_left rfl]
        exact not_isImprovingSwitch_of_active hwu (h1.symm.trans h2) himp
      subst hu
      have hv : v = Sum.inl e.dst := by
        have h1 : π' e.src = v := by rw [happ', MDP.applySwitch_apply, ite_eq_left rfl]
        have h2 : π' e.src = Sum.inl e.dst := by rw [happ, MDP.applySwitch_apply, ite_eq_left rfl]
        exact h1.symm.trans h2
      subst hv
      exact not_isImprovingSwitch_of_active hwu hact.symm himp
    have hee' : e' = e.1 := by
      have hs : e'.1.1 = e.src := by
        by_contra hne
        have h1 := congrFun (congrArg Policy.toFun heq) e.src
        rw [MDP.applySwitch_apply, ite_eq_right (Ne.symm hne), MDP.applySwitch_apply,
          ite_eq_left rfl] at h1
        exact he_ne h1.symm
      have hd : e'.1.2 = Sum.inl e.dst := by
        have h1 := congrFun (congrArg Policy.toFun heq) e.src
        rw [MDP.applySwitch_apply, hs, ite_eq_left rfl, MDP.applySwitch_apply,
          ite_eq_left rfl] at h1
        exact h1
      exact Subtype.ext (Prod.ext (hs.trans (BlandNonSinkEdge.src_def e))
        (hd.trans e.sum_inl_dst))
    subst hee'; exact ⟨l₁, l₂, hsp, rfl⟩
  · have hlast : applySwitchList (blandMDP n hn) π₀ (blandFullSwitches n hn) =
        optBlandPolicy n hn := by
      have h1 := switchTrace_getLast (blandMDP n hn) π₀ (blandFullSwitches n hn)
      have h2 : (switchTrace (blandMDP n hn) π₀ (blandFullSwitches n hn)).getLast
          (switchTrace_ne_nil _ _ _) = optBlandPolicy n hn := by
        simpa only [blandFullTrace_def] using blandFullTrace_getLast n hn
      exact h1.symm.trans h2
    rw [hlast] at hbl; obtain ⟨u, v, himp, _⟩ := (B.isBlandStep_iff _ _ _).mp hbl
    exact absurd ⟨u, v, himp⟩ (optBlandPolicy_not_exists_isImprovingSwitch n hn)

/-- Every weak unichain policy `σ` on `dantzigMDP` satisfies `ProjectsTo σ (inducedBlandPolicy σ)`.
-/
theorem projectsTo_inducedBlandPolicy {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1} {σ : Policy (dantzigMDP n hn p hp)}
    (hσ : (dantzigMDP n hn p hp).IsWeakUnichain σ) : ProjectsTo σ (inducedBlandPolicy σ) := by
  let G := dantzigMDP n hn p hp; let π := inducedBlandPolicy σ
  rw [projectsTo_def]; intro v hv
  obtain ⟨e, he_src, he_base⟩ := (mem_agentEdges_base_iff hv (σ (.base v))).mp
    (σ.mem_agentEdges (.base v))
  have hact : activeNonSinkEdge π hv = e := (activeNonSinkEdge_eq_iff π hv e).mpr
    ⟨he_src, inducedBlandPolicy_eq_of_base σ hv he_base⟩
  rw [hact]; refine ⟨he_base, ?_⟩
  rcases (mem_agentEdges_x_iff e (σ (.x e))).mp (σ.mem_agentEdges (.x e)) with hx | hy
  · exfalso; rw [he_src] at hx
    obtain ⟨s', hs', hreach⟩ := (G.isWeakUnichain_iff_exists_sink_pow_pos σ).mp hσ
    cases hs'.eq (isSink_dantzigMDP n hn p hp); obtain ⟨m, hm⟩ := hreach (Sum.inl (.base v))
    let C : Set (DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn) :=
      {Sum.inl (.base v), Sum.inl (.x e)}
    have hclosed : ∀ a ∈ C, ∀ b ∉ C, G.policyMatrix σ a b = 0 := by
      intro a ha b hb; rcases ha with rfl | rfl <;> rw [MDP.policyMatrix_inl]
      · rw [he_base]; split_ifs with h
        · exact absurd h fun h' ↦ hb (by simp [C, h'])
        · rfl
      · rw [hx]; split_ifs with h
        · exact absurd h fun h' ↦ hb (by simp [C, h'])
        · rfl
    have hpow0 : ∀ (t : ℕ) (a : DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn),
        a ∈ C → ∀ b ∉ C, ((G.policyMatrix σ) ^ t) a b = 0 := by
      intro t; induction t with
      | zero =>
        intro a ha b hb; have hne : a ≠ b := fun h ↦ hb (h ▸ ha)
        simp [hne]
      | succ t ih =>
        intro a ha b hb; rw [pow_succ', Matrix.mul_apply]; refine Finset.sum_eq_zero fun w _ ↦ ?_
        by_cases hw : w ∈ C
        · rw [ih w hw b hb, mul_zero]
        · rw [hclosed a ha w hw, zero_mul]
    have hns : (Sum.inl (.base .s) : DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn) ∉ C := by
      rintro (h | h)
      · exact hv (DantzigAgentVertex.base.inj (Sum.inl.inj h)).symm
      · cases Sum.inl.inj (Set.mem_singleton_iff.mp h)
    linarith [hpow0 m (Sum.inl (.base v)) (Or.inl rfl) (Sum.inl (.base .s)) hns]
  · exact hy

/-- If `ProjectsTo σ π`, then `inducedBlandPolicy σ = π`. -/
theorem inducedBlandPolicy_eq_of_projectsTo {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1} {σ : Policy (dantzigMDP n hn p hp)}
    {π : Policy (blandMDP n hn)} (hproj : ProjectsTo σ π) : inducedBlandPolicy σ = π := by
  ext v; by_cases hv : v = .s
  · subst hv; rw [inducedBlandPolicy_s, π.apply_sink (isSink_blandMDP n hn)]
  · rw [inducedBlandPolicy_eq_of_base σ hv ((projectsTo_def _ _).mp hproj v hv).1,
      activeNonSinkEdge_dst, sum_inl_policyNext]

/-- Value-change formula when modifying only `.x e₀` to `Sum.inr e₀` and no edge enters `.x e₀`.
-/
theorem dantzig_policyValue_modify_x {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1} {σ π : Policy (dantzigMDP n hn p hp)}
    (hσ : (dantzigMDP n hn p hp).IsWeakUnichain σ)
    (hπ : (dantzigMDP n hn p hp).IsWeakUnichain π) (e₀ : BlandNonSinkEdge n hn)
    (h_off : ∀ u : DantzigAgentVertex n hn, u ≠ .x e₀ → σ u = π u)
    (h_at : σ (.x e₀) = Sum.inr e₀)
    (h_no_in : ∀ u : DantzigAgentVertex n hn, u ≠ .x e₀ → π u ≠ Sum.inl (.x e₀)) :
    (dantzigMDP n hn p hp).policyValue σ = fun u ↦
      if u = Sum.inl (.x e₀) then (dantzigMDP n hn p hp).policyValue π (Sum.inr e₀)
      else (dantzigMDP n hn p hp).policyValue π u := by
  let G := dantzigMDP n hn p hp; refine (MDP.eq_policyValue_of_satisfiesBellman hσ ?_).symm
  have hbell := G.satisfiesBellman_policyValue hπ
  rw [MDP.satisfiesBellman_iff]; refine ⟨fun u ↦ ?_, fun r ↦ ?_, fun s' hs' ↦ ?_⟩
  · by_cases hu : u = .x e₀
    · subst hu; simp [h_at]
    · simp only [show Sum.inl u ≠ Sum.inl (.x e₀) from by simp [hu], ↓reduceIte, h_off u hu,
        h_no_in u hu]; exact hbell.agent_eq u
  · simp only [reduceCtorEq, ↓reduceIte]; rw [hbell.rand_eq r]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [MDP.mem_outNeighbors_inr, mem_randEdges_dantzigMDP_iff] at hy
    rcases hy with rfl | ⟨rfl, _⟩ <;> simp [G]
  · cases hs'.eq (isSink_dantzigMDP n hn p hp); simp [isSink_dantzigMDP n hn p hp]

/-- No active agent or randomization edge enters `.x e` after applying an improving switch out of
`.x e` under any weak unichain policy `σ`. -/
theorem applySwitch_x_no_incoming {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1} {σ : Policy (dantzigMDP n hn p hp)}
    (hσ : (dantzigMDP n hn p hp).IsWeakUnichain σ) {e : BlandNonSinkEdge n hn} {dst}
    (himp : (dantzigMDP n hn p hp).IsImprovingSwitch σ (.x e) dst) :
    (∀ w : DantzigAgentVertex n hn,
      (dantzigMDP n hn p hp).applySwitch σ (.x e) dst himp.mem_agentEdges w ≠ Sum.inl (.x e)) ∧
    (∀ r : DantzigRandVertex n hn, (dantzigMDP n hn p hp).prob r (Sum.inl (.x e)) = 0) := by
  let G := dantzigMDP n hn p hp
  refine ⟨fun w hw ↦ ?_, fun r ↦ prob_eq_zero_of_ne r (by simp) (by simp)⟩
  have hne : w ≠ .x e := by
    intro h; subst h; rw [MDP.applySwitch_apply, ite_eq_left rfl] at hw
    rcases (mem_agentEdges_x_iff e dst).mp himp.mem_agentEdges with h | h <;> simp [h] at hw
  rw [MDP.applySwitch_apply, ite_eq_right hne] at hw
  cases w with
  | x e' =>
    rcases (mem_agentEdges_x_iff e' _).mp (hw ▸ σ.mem_agentEdges (.x e')) with h | h <;>
      simp at h
  | z e' =>
    have hz := (mem_agentEdges_z_iff e' _).mp (hw ▸ σ.mem_agentEdges (.z e'))
    cases Sum.inl.inj hz
  | base v =>
    by_cases hvs : v = .s
    · subst hvs; rw [σ.apply_sink (isSink_dantzigMDP n hn p hp)] at hw; simp at hw
    · have hproj := (projectsTo_def _ _).mp (projectsTo_inducedBlandPolicy hσ) v hvs
      have he_eq : activeNonSinkEdge (inducedBlandPolicy σ) hvs = e :=
        DantzigAgentVertex.x.inj (Sum.inl.inj (hproj.1.symm.trans hw))
      have hx_y : σ (.x e) = Sum.inr e := he_eq ▸ hproj.2
      have hbell := (G.satisfiesBellman_policyValue hσ).agent_eq (.base v)
      rw [hw, reward_base_eq_zero, zero_add] at hbell
      rcases (mem_agentEdges_x_iff e dst).mp himp.mem_agentEdges with rfl | rfl
      · have hsrc : e.src = v := by rw [← he_eq, activeNonSinkEdge_src]
        have hrc := himp.reducedCost_pos
        rw [MDP.reducedCost_def, reward_x_eq_zero, zero_add, hsrc, hbell] at hrc; linarith
      · exact dantzig_not_isImprovingSwitch_of_active hσ hx_y himp

/-- For any improving switch out of `.x e` at weak unichain `σ`, the increase in total agent
value equals its reduced cost. -/
theorem sum_policyValue_sub_eq_reducedCost_x {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1} {σ : Policy (dantzigMDP n hn p hp)}
    (hσ : (dantzigMDP n hn p hp).IsWeakUnichain σ) {e : BlandNonSinkEdge n hn} {dst}
    (himp : (dantzigMDP n hn p hp).IsImprovingSwitch σ (.x e) dst)
    (hσ' : (dantzigMDP n hn p hp).IsWeakUnichain
      ((dantzigMDP n hn p hp).applySwitch σ (.x e) dst himp.mem_agentEdges)) :
    (∑ w : DantzigAgentVertex n hn,
        (dantzigMDP n hn p hp).policyValue
          ((dantzigMDP n hn p hp).applySwitch σ (.x e) dst himp.mem_agentEdges) (Sum.inl w)) -
      (∑ w : DantzigAgentVertex n hn, (dantzigMDP n hn p hp).policyValue σ (Sum.inl w)) =
      (dantzigMDP n hn p hp).reducedCost σ (.x e) dst :=
  let hno := applySwitch_x_no_incoming hσ himp
  MDP.sum_policyValue_sub_eq_reducedCost hσ himp hσ' hno.1 hno.2

/-- Every policy in a `dantzigMDP` PolicyIteration run starting at `twinPolicy π₀` is weak
unichain and has nonnegative policy values at all vertices. -/
theorem isWeakUnichain_and_base_nonneg_of_isPIRun {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1}
    {step : Policy (dantzigMDP n hn p hp) → Policy (dantzigMDP n hn p hp) → Prop}
    {trace : List (Policy (dantzigMDP n hn p hp))}
    (hrun : (dantzigMDP n hn p hp).IsPIRun step
      (twinPolicy (p := p) (hp := hp) (canonicalPolicy n hn 0 (by positivity))) trace)
    {σ : Policy (dantzigMDP n hn p hp)} (hmem : σ ∈ trace) :
    (dantzigMDP n hn p hp).IsWeakUnichain σ ∧
      ∀ u : BlandVertex n, 0 ≤ (dantzigMDP n hn p hp).policyValue σ (Sum.inl (.base u)) := by
  let G := dantzigMDP n hn p hp
  have hwu := (G.policyIteration_visits_weakUnichain_and_optimal
    (twinPolicy_isWeakUnichain (pi0_isWeakUnichain n hn))
    (exists_weakUnichain_optimal_dantzigMDP n hn p hp) hrun).1
  obtain ⟨hne, hhead, hchain, _⟩ := (G.isPIRun_iff _ _ _).mp hrun
  have hnn : ∀ m (hm : m < trace.length) (u : BlandVertex n),
      0 ≤ G.policyValue (trace)[m] (Sum.inl (.base u)) := by
    intro m; induction m with
    | zero =>
      intro _; have h0 : (trace)[0] = trace.head hne := (List.head_eq_getElem_zero hne).symm
      rw [h0, hhead]; intro u; rw [policyValue_twinPolicy_pi0_base]
    | succ m ih =>
      intro hm; have hprev := ih (by omega)
      have hwu_m := hwu (trace)[m] (List.getElem_mem (by omega))
      have hwu_s := hwu (trace)[m + 1] (List.getElem_mem hm)
      have hpi_step := ((List.isChain_iff_getElem.mp hchain) m hm).1
      obtain ⟨u, v, himp, heq⟩ := (G.isPIStep_iff _ _).mp hpi_step
      intro w
      have hle := G.policyValue_le_applySwitch hwu_m himp (heq ▸ hwu_s) (Sum.inl (.base w))
      rw [← heq] at hle; exact (hprev w).trans hle
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hmem
  exact ⟨hwu _ (List.getElem_mem hm), hnn m hm⟩

end GeneralHelpers

/-! ### Part 2: Lemma 24 (`xv before succeeding`) -/

section Lemma24

private lemma not_isImprovingSwitch_base_of_agree_gt {n : ℕ} {hn : 1 ≤ n}
    {p : BlandVertex n → ℝ} {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1}
    {σ : Policy (dantzigMDP n hn p hp)} (hσ : (dantzigMDP n hn p hp).IsWeakUnichain σ)
    {π' : Policy (blandMDP n hn)} {v : BlandVertex n}
    (hagree : ∀ z : BlandVertex n, blandVertexOrder n v < blandVertexOrder n z →
      σ (.base z) = twinPolicy (p := p) (hp := hp) π' (.base z) ∧
      ∀ e : BlandNonSinkEdge n hn, e.src = z →
        σ (.x e) = twinPolicy (p := p) (hp := hp) π' (.x e))
    {z : BlandVertex n} (hz : blandVertexOrder n v < blandVertexOrder n z)
    (w : DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn) :
    ¬ (dantzigMDP n hn p hp).IsImprovingSwitch σ (.base z) w := by
  intro himp; by_cases hzs : z = .s
  · subst hzs; exact (dantzigMDP n hn p hp).not_isImprovingSwitch_sink hσ
      (isSink_dantzigMDP n hn p hp) w himp
  · obtain ⟨e, hes, rfl⟩ := (mem_agentEdges_base_iff hzs w).mp himp.mem_agentEdges
    by_cases hact : π' e.src = Sum.inl e.dst
    · have hbase : σ (.base z) = Sum.inl (.x e) := by
        rw [(hagree z hz).1, twinPolicy_base_ne π' hzs]
        exact congrArg (Sum.inl ∘ DantzigAgentVertex.x)
          ((activeNonSinkEdge_eq_iff π' hzs e).mpr ⟨hes, hes ▸ hact⟩)
      exact dantzig_not_isImprovingSwitch_of_active hσ hbase himp
    · have hx : σ (.x e) = Sum.inl (.base z) := by
        rw [(hagree z hz).2 e hes, twinPolicy_x_of_inactive hact, hes]
      have hbell := ((dantzigMDP n hn p hp).satisfiesBellman_policyValue hσ).agent_eq (.x e)
      rw [hx, reward_x_eq_zero, zero_add] at hbell
      have hrc := himp.reducedCost_pos
      rw [MDP.reducedCost_def, reward_base_eq_zero, zero_add, hbell] at hrc; linarith

/-- **Lemma 24 (`\label{xv before succeeding}`, `main_arXiv.tex:1693-1697`)**: after applying
`(x_{v,w}, y_{v,w})` and `(v, x_{v,w})` to the twin policy of a Bland-trace policy `π`, the edge
`(x_{v,π(v)}, v)` becomes improving and stays improving until either it is applied or an edge
`(x_{u,·}, y_{u,·})` with `N_V(u) > N_V(v)` is applied. -/
theorem xv_before_succeeding {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1}
    {π π' : Policy (blandMDP n hn)} (hmem : π ∈ blandFullTrace n hn)
    (hbl : (blandMDP n hn).IsBlandStep (blandOrder n hn) π π')
    {e : BlandNonSinkEdge n hn}
    (happ : π' = (blandMDP n hn).applySwitch π e.src (Sum.inl e.dst) e.mem_agentEdges_src_dst)
    (himp : (blandMDP n hn).IsImprovingSwitch π e.src (Sum.inl e.dst)) :
    let G := dantzigMDP n hn p hp
    let e₀ := activeNonSinkEdge π e.src_ne_s
    let barPi' := G.applySwitch
      (G.applySwitch (twinPolicy (p := p) (hp := hp) π) (.x e) (Sum.inr e)
        (xToY_mem_agentEdges e))
      (.base e.src) (Sum.inl (.x e)) (baseToX_mem_agentEdges e)
    G.IsWeakUnichain barPi' ∧
      G.IsImprovingSwitch barPi' (.x e₀) (Sum.inl (.base e.src)) ∧
      ∀ (trace : List (Policy G)) (hne : trace ≠ []),
        trace.head hne = barPi' → trace.IsChain G.IsPIStep →
        ∀ (m : ℕ) (hm : m < trace.length),
          (∀ (j : ℕ) (hj : j < m),
            (trace)[j + 1]'(by omega) ≠ G.applySwitch (trace)[j] (.x e₀) (Sum.inl (.base e.src))
              (activeNonSinkEdge_src π e.src_ne_s ▸ xToBase_mem_agentEdges e₀) ∧
            ∀ e_u : BlandNonSinkEdge n hn, blandVertexOrder n e.src < blandVertexOrder n e_u.src →
              (trace)[j + 1]'(by omega) ≠
                G.applySwitch (trace)[j] (.x e_u) (Sum.inr e_u) (xToY_mem_agentEdges e_u)) →
          G.IsImprovingSwitch (trace)[m] (.x e₀) (Sum.inl (.base e.src)) := by
  dsimp only; let B := blandMDP n hn; let G := dantzigMDP n hn p hp
  let π₀ := canonicalPolicy n hn 0 (by positivity)
  set e₀ := activeNonSinkEdge π e.src_ne_s
  let p1 := G.applySwitch (twinPolicy (p := p) (hp := hp) π) (.x e) (Sum.inr e)
    (xToY_mem_agentEdges e)
  let barPi' := G.applySwitch p1 (.base e.src) (Sum.inl (.x e)) (baseToX_mem_agentEdges e)
  obtain ⟨l₁, l₂, hsplit, rfl⟩ := split_blandFullSwitches_of_mem_isBlandStep hmem hbl happ
  have hspec := (blandFullStepSpec_iff _ _ _ _ _).mp
    (traceStepAll_elim (blandFullSwitches_traceStepAll n hn) l₁ e.1 l₂ hsplit)
  have hwu_π : B.IsWeakUnichain (applySwitchList B π₀ l₁) := hspec.2.1
  have hpi'_eq : applySwitchList B π₀ (l₁ ++ [e.1]) = π' := by
    dsimp only [B, π₀]
    rw [applySwitchList_append, applySwitchList_cons, applySwitchList_nil, happ]
    simp only [← e.src_def, ← e.sum_inl_dst]
  have hwu_π' : B.IsWeakUnichain π' := by
    have h1 := hspec.2.2.1
    have heq' : (blandMDP n hn).applySwitch (applySwitchList B π₀ l₁) e.1.1.1 e.1.1.2 e.1.2 =
        π' := by
      simpa only [← e.src_def, ← e.sum_inl_dst] using happ.symm
    exact heq' ▸ h1
  have hee₀ : e ≠ e₀ := fun heq ↦ by
    have hact : applySwitchList B π₀ l₁ e.src = Sum.inl e.dst := by
      have h1 := ((activeNonSinkEdge_eq_iff _ e.src_ne_s e₀).mp rfl).2
      rwa [← heq] at h1
    exact not_isImprovingSwitch_of_active hwu_π hact himp
  have himp₀ : G.IsImprovingSwitch (twinPolicy (p := p) (hp := hp) (applySwitchList B π₀ l₁))
      (.x e) (Sum.inr e) := (isImprovingSwitch_twinPolicy_xy_iff hwu_π e).mpr himp
  have hrc3 := reducedCost_three_step_chain (p := p) (hp := hp) hwu_π himp₀
  have hwu_p1 := G.isWeakUnichain_applySwitch_of_exists_optimal (twinPolicy_isWeakUnichain hwu_π)
    (exists_weakUnichain_optimal_dantzigMDP n hn p hp) himp₀
  have himp₁ : G.IsImprovingSwitch p1 (.base e.src) (Sum.inl (.x e)) :=
    (G.isImprovingSwitch_iff _ _ _).mpr
      ⟨baseToX_mem_agentEdges e, by dsimp at hrc3; linarith [hrc3.1, himp₀.reducedCost_pos]⟩
  have hwu_bar := G.isWeakUnichain_applySwitch_of_exists_optimal hwu_p1
    (exists_weakUnichain_optimal_dantzigMDP n hn p hp) himp₁
  have hmem_x0 : (.x e₀, Sum.inl (.base e.src)) ∈ G.agentEdges :=
    activeNonSinkEdge_src (applySwitchList B π₀ l₁) e.src_ne_s ▸ xToBase_mem_agentEdges e₀
  have himp_bar : G.IsImprovingSwitch barPi' (.x e₀) (Sum.inl (.base e.src)) :=
    (G.isImprovingSwitch_iff _ _ _).mpr
      ⟨hmem_x0, by dsimp at hrc3; linarith [hrc3.2, himp₀.reducedCost_pos]⟩
  have hbar_tw : ∀ z : BlandVertex n, z ≠ e.src →
      barPi' (.base z) = twinPolicy (p := p) (hp := hp) π' (.base z) ∧
      ∀ ez : BlandNonSinkEdge n hn, ez.src = z →
        barPi' (.x ez) = twinPolicy (p := p) (hp := hp) π' (.x ez) := fun z hz ↦ by
    refine ⟨?_, fun ez hez ↦ ?_⟩
    · by_cases hzs : z = .s
      · subst hzs; simp [barPi', p1, e.src_ne_s.symm]
      · have hact : activeNonSinkEdge π' hzs = activeNonSinkEdge (applySwitchList B π₀ l₁) hzs :=
          (activeNonSinkEdge_eq_iff π' hzs _).mpr ⟨activeNonSinkEdge_src _ hzs, by
            rw [happ, MDP.applySwitch_apply, ite_eq_right hz]; simp [B, π₀, sum_inl_policyNext]⟩
        simp only [barPi', p1, MDP.applySwitch_apply, DantzigAgentVertex.base.injEq, hz,
          ↓reduceIte, reduceCtorEq]
        rw [twinPolicy_base_ne _ hzs, twinPolicy_base_ne π' hzs, hact]
    · have hne_e : ez ≠ e := fun h ↦ hz (by rw [← hez, h])
      have hne_π : π' ez.src = applySwitchList B π₀ l₁ ez.src := by
        rw [happ, MDP.applySwitch_apply, ite_eq_right (by rw [hez]; exact hz)]
      simp [barPi', p1, hne_e, hne_π, B, π₀]
  have hsrc_e0 : e₀.src = e.src := activeNonSinkEdge_src _ e.src_ne_s
  have hact_e0 : applySwitchList (blandMDP n hn) (canonicalPolicy n hn 0 (by positivity)) l₁
      e₀.src = Sum.inl e₀.dst := by
    rw [hsrc_e0]; exact ((activeNonSinkEdge_eq_iff _ e.src_ne_s e₀).mp rfl).2
  have hbar_val_t : G.policyValue barPi' (Sum.inl (.base .t)) =
      B.policyValue π' (Sum.inl .t) := by
    have h_off : ∀ u : DantzigAgentVertex n hn, u ≠ .x e₀ →
        barPi' u = twinPolicy (p := p) (hp := hp) π' u := fun u hu ↦ by
      cases u with
      | base z =>
        by_cases hz : z = e.src
        · subst hz; have ha : activeNonSinkEdge π' e.src_ne_s = e :=
            (activeNonSinkEdge_eq_iff π' e.src_ne_s e).mpr ⟨rfl, by simp [happ]⟩
          simp [barPi', p1, twinPolicy_base_ne π' e.src_ne_s, ha]
        · exact (hbar_tw z hz).1
      | z _ => simp [barPi', p1]
      | x ez =>
        by_cases hz : ez.src = e.src
        · by_cases hze : ez = e
          · subst hze; simp [barPi', p1, happ]
          · have he0_ne : ez ≠ e₀ := fun h ↦ hu (by rw [h])
            have hinact : applySwitchList B π₀ l₁ ez.src ≠ Sum.inl ez.dst := fun h ↦ he0_ne
              ((activeNonSinkEdge_eq_iff _ e.src_ne_s ez).mpr ⟨hz, by rw [← hz]; exact h⟩).symm
            have hinact' : π' ez.src ≠ Sum.inl ez.dst := by
              rw [happ, hz, MDP.applySwitch_apply, ite_eq_left rfl]
              exact fun hd ↦ hze ((BlandNonSinkEdge.eq_iff _ _).mpr ⟨hz, Sum.inl.inj hd.symm⟩)
            dsimp only [B, π₀] at hinact
            simp [barPi', p1, hze, twinPolicy_x_of_inactive hinact,
              twinPolicy_x_of_inactive hinact']
        · exact (hbar_tw ez.src hz).2 ez rfl
    have h_at : barPi' (.x e₀) = Sum.inr e₀ := by
      simp [barPi', p1, hee₀.symm, twinPolicy_x_of_active hact_e0]
    have h_in : ∀ u : DantzigAgentVertex n hn, u ≠ .x e₀ →
        twinPolicy (p := p) (hp := hp) π' u ≠ Sum.inl (.x e₀) := fun u _ ↦ by
      cases u with
      | base w =>
        by_cases hws : w = .s
        · subst hws; simp
        · rw [twinPolicy_base_ne π' hws]; intro h
          have heq := DantzigAgentVertex.x.inj (Sum.inl.inj h)
          have hsrc : w = e.src := by
            simpa [e₀] using
              (activeNonSinkEdge_src π' hws).symm.trans (congrArg BlandNonSinkEdge.src heq)
          subst hsrc; have hd := ((activeNonSinkEdge_eq_iff π' hws e₀).mp heq).2
          have hd' : π' e.src = Sum.inl e.dst := by simp [happ]
          exact hee₀ ((BlandNonSinkEdge.eq_iff _ _).mpr
            ⟨hsrc_e0.symm, Sum.inl.inj (hd'.symm.trans (hsrc_e0 ▸ hd))⟩)
      | x _ => simp only [twinPolicy_x]; split_ifs <;> simp
      | z _ => simp
    have hmod := dantzig_policyValue_modify_x hwu_bar (twinPolicy_isWeakUnichain hwu_π') e₀
      h_off h_at h_in
    have heq_t := congrFun hmod (Sum.inl (.base .t))
    simpa [twinPolicy_policyValue_base] using heq_t
  refine ⟨hwu_bar, himp_bar, fun trace hne hhead hchain m hm hno ↦ ?_⟩
  have hinv : ∀ (m : ℕ) (hm_m : m < trace.length),
      (∀ (j : ℕ) (hj : j < m),
        (trace)[j + 1]'(by omega) ≠ G.applySwitch (trace)[j] (.x e₀) (Sum.inl (.base e.src))
          (activeNonSinkEdge_src (applySwitchList B π₀ l₁) e.src_ne_s ▸
            xToBase_mem_agentEdges e₀) ∧
        ∀ e_u : BlandNonSinkEdge n hn, blandVertexOrder n e.src < blandVertexOrder n e_u.src →
          (trace)[j + 1]'(by omega) ≠
            G.applySwitch (trace)[j] (.x e_u) (Sum.inr e_u) (xToY_mem_agentEdges e_u)) →
      G.IsWeakUnichain (trace)[m] ∧
      B.policyValue π' (Sum.inl .t) ≤ G.policyValue (trace)[m] (Sum.inl (.base .t)) ∧
      (∀ z : BlandVertex n, blandVertexOrder n e.src < blandVertexOrder n z →
        (trace)[m] (.base z) = twinPolicy (p := p) (hp := hp) π' (.base z) ∧
        ∀ ez : BlandNonSinkEdge n hn, ez.src = z →
          (trace)[m] (.x ez) = twinPolicy (p := p) (hp := hp) π' (.x ez)) ∧
      ((trace)[m] (.base e.src) = Sum.inl (.x e) ∧ (trace)[m] (.x e) = Sum.inr e ∧
        (trace)[m] (.x e₀) = Sum.inr e₀ ∧
        ∀ ez : BlandNonSinkEdge n hn, ez.src = e.src → ez ≠ e → ez ≠ e₀ →
          (trace)[m] (.x ez) = Sum.inl (.base e.src)) ∧
      G.IsImprovingSwitch (trace)[m] (.x e₀) (Sum.inl (.base e.src)) := by
    intro m; induction m with
    | zero =>
      intro hm _; have h0 : (trace)[0] = barPi' := (List.head_eq_getElem_zero hne).symm.trans hhead
      rw [h0]; refine ⟨hwu_bar, hbar_val_t.ge, fun z hz ↦ hbar_tw z fun h ↦ by
        rw [h] at hz; exact lt_irrefl _ hz, ⟨?_, ?_, ?_, ?_⟩, himp_bar⟩
      · simp [barPi']
      · simp [barPi', p1]
      · simp [barPi', p1, hee₀.symm, twinPolicy_x_of_active hact_e0]
      · intro ez hez h1 h2
        have hinact : applySwitchList (blandMDP n hn) (canonicalPolicy n hn 0 (by positivity)) l₁
            ez.src ≠ Sum.inl ez.dst := fun h ↦
          h2 ((activeNonSinkEdge_eq_iff _ e.src_ne_s ez).mpr ⟨hez, by rw [← hez]; exact h⟩).symm
        simp [barPi', p1, h1, twinPolicy_x_of_inactive hinact, hez]
    | succ m ih =>
      intro hm hno_s
      obtain ⟨hwu_m, htm, hag_m, ⟨hm_base, hm_xe, hm_x0, hm_xo⟩, himp_m⟩ :=
        ih (by omega) fun j hj ↦ hno_s j (by omega)
      obtain ⟨u, v, himp_uv, happ_uv⟩ := (G.isPIStep_iff _ _).mp
        ((List.isChain_iff_getElem.mp hchain) m hm)
      have hwu_next : G.IsWeakUnichain (trace)[m + 1] := by
        rw [happ_uv]; exact G.isWeakUnichain_applySwitch_of_exists_optimal hwu_m
          (exists_weakUnichain_optimal_dantzigMDP n hn p hp) himp_uv
      have ht_next : B.policyValue π' (Sum.inl .t) ≤
          G.policyValue (trace)[m + 1] (Sum.inl (.base .t)) := htm.trans (by
        have hle := G.policyValue_le_applySwitch hwu_m himp_uv (happ_uv ▸ hwu_next)
          (Sum.inl (.base .t))
        rwa [← happ_uv] at hle)
      let τ := inducedBlandPolicy (trace)[m]
      have hproj_m : ProjectsTo (trace)[m] τ := projectsTo_inducedBlandPolicy hwu_m
      have hwu_τ : B.IsWeakUnichain τ := inducedBlandPolicy_isWeakUnichain hwu_m
      have hag_τ : ∀ z : BlandVertex n, blandVertexOrder n e.src ≤ blandVertexOrder n z →
          τ z = π' z := fun z hz ↦ by
        rcases eq_or_lt_of_le hz with heq | hgt
        · obtain rfl := blandVertexOrder_injective n heq.symm
          rw [inducedBlandPolicy_eq_of_base _ e.src_ne_s hm_base, happ]
          simp
        · by_cases hzs : z = .s
          · subst hzs; rw [inducedBlandPolicy_s, π'.apply_sink (isSink_blandMDP n hn)]
          · rw [inducedBlandPolicy_eq_of_base _ hzs
                ((hag_m z hgt).1.trans (twinPolicy_base_ne π' hzs)),
              activeNonSinkEdge_dst, sum_inl_policyNext]
      have hvt_τ : B.policyValue π' (Sum.inl .t) ≤ B.policyValue τ (Sum.inl .t) := by
        rwa [← policyValue_base_eq_inducedBlandPolicy hwu_m .t]
      have hu_lt : (∃ z, u = .base z ∧ blandVertexOrder n z < blandVertexOrder n e.src) ∨
          (∃ ez : BlandNonSinkEdge n hn, u = .x ez ∧
            blandVertexOrder n ez.src < blandVertexOrder n e.src) := by
        cases u with
        | z ez =>
          have hz := (mem_agentEdges_z_iff ez v).mp himp_uv.mem_agentEdges
          exact absurd himp_uv (dantzig_not_isImprovingSwitch_of_active hwu_m
            (((mem_agentEdges_z_iff ez ((trace)[m] (.z ez))).mp
              ((trace)[m].mem_agentEdges (.z ez))).trans hz.symm))
        | base z =>
          rcases lt_trichotomy (blandVertexOrder n z) (blandVertexOrder n e.src) with
              hlt | heq | hgt
          · exact Or.inl ⟨z, rfl, hlt⟩
          · exfalso; obtain rfl := blandVertexOrder_injective n heq
            obtain ⟨ez, hez, rfl⟩ := (mem_agentEdges_base_iff e.src_ne_s v).mp
              himp_uv.mem_agentEdges
            by_cases h1 : ez = e
            · subst h1; exact dantzig_not_isImprovingSwitch_of_active hwu_m hm_base himp_uv
            · by_cases h2 : ez = e₀
              · subst h2
                have hrc := himp_m.reducedCost_pos
                have hrc' := himp_uv.reducedCost_pos
                rw [MDP.reducedCost_def, reward_x_eq_zero, zero_add] at hrc
                rw [MDP.reducedCost_def, reward_base_eq_zero, zero_add] at hrc'
                linarith
              · have hbell := (G.satisfiesBellman_policyValue hwu_m).agent_eq (.x ez)
                rw [hm_xo ez hez h1 h2, reward_x_eq_zero, zero_add] at hbell
                have hrc' := himp_uv.reducedCost_pos
                rw [MDP.reducedCost_def, reward_base_eq_zero, zero_add, hbell] at hrc'
                linarith
          · exact absurd himp_uv (not_isImprovingSwitch_base_of_agree_gt hwu_m
              (fun w hw ↦ hag_m w hw) hgt v)
        | x ez =>
          rcases lt_trichotomy (blandVertexOrder n ez.src) (blandVertexOrder n e.src) with
              hlt | heq | hgt
          · exact Or.inr ⟨ez, rfl, hlt⟩
          · exfalso; have hsrc : ez.src = e.src := blandVertexOrder_injective n heq
            by_cases h1 : ez = e
            · subst h1
              rcases (mem_agentEdges_x_iff ez v).mp himp_uv.mem_agentEdges with rfl | rfl
              · have hbell := (G.satisfiesBellman_policyValue hwu_m).agent_eq (.base ez.src)
                rw [hm_base, reward_base_eq_zero, zero_add] at hbell
                have hrc := himp_uv.reducedCost_pos
                rw [MDP.reducedCost_def, reward_x_eq_zero, zero_add, hbell] at hrc; linarith
              · exact dantzig_not_isImprovingSwitch_of_active hwu_m hm_xe himp_uv
            · by_cases h2 : ez = e₀
              · subst h2
                rcases (mem_agentEdges_x_iff e₀ v).mp himp_uv.mem_agentEdges with rfl | rfl
                · have hno_j := (hno_s m (by omega)).1
                  rw [happ_uv] at hno_j
                  exact hno_j (Policy.ext (funext fun w ↦ by
                    by_cases hw : w = DantzigAgentVertex.x e₀ <;> simp [hw, hsrc_e0]))
                · exact dantzig_not_isImprovingSwitch_of_active hwu_m hm_x0 himp_uv
              · rcases (mem_agentEdges_x_iff ez v).mp himp_uv.mem_agentEdges with rfl | rfl
                · have hact_ez := hm_xo ez hsrc h1 h2
                  rw [← hsrc] at hact_ez
                  exact dantzig_not_isImprovingSwitch_of_active hwu_m hact_ez himp_uv
                · have hact_ez := hm_xo ez hsrc h1 h2
                  rw [← hsrc] at hact_ez
                  have hrc := projectsTo_rc_xToY hwu_τ hproj_m ez hact_ez
                  have hneg := blandPostSwitch_reducedCost_neg hsplit hwu_τ
                    (fun w hw ↦ by rw [hpi'_eq]; exact hag_τ w (e.src_def ▸ hw))
                    (by rw [hpi'_eq]; exact hvt_τ) (Sum.inl ez.dst)
                    (by rw [← e.src_def, ← hsrc]; exact ez.mem_agentEdges_src_dst)
                    (by
                      rw [hpi'_eq, happ, ← e.src_def, MDP.applySwitch_apply, ite_eq_left rfl]
                      intro hd
                      exact h1 ((BlandNonSinkEdge.eq_iff _ _).mpr ⟨hsrc, Sum.inl.inj hd⟩))
                  have hrc' := himp_uv.reducedCost_pos
                  rw [← e.src_def, ← hsrc] at hneg
                  nlinarith [(hp ez.src ez.src_ne_s).1]
          · exfalso; rcases (mem_agentEdges_x_iff ez v).mp himp_uv.mem_agentEdges with rfl | rfl
            · by_cases hact : π' ez.src = Sum.inl ez.dst
              · have hbell := (G.satisfiesBellman_policyValue hwu_m).agent_eq (.base ez.src)
                have hbase : (trace)[m] (.base ez.src) = Sum.inl (.x ez) := by
                  rw [(hag_m ez.src hgt).1, twinPolicy_base_ne π' ez.src_ne_s]
                  exact congrArg (Sum.inl ∘ DantzigAgentVertex.x)
                    ((activeNonSinkEdge_eq_iff π' ez.src_ne_s ez).mpr ⟨rfl, hact⟩)
                rw [hbase, reward_base_eq_zero, zero_add] at hbell
                have hrc := himp_uv.reducedCost_pos
                rw [MDP.reducedCost_def, reward_x_eq_zero, zero_add, hbell] at hrc; linarith
              · exact dantzig_not_isImprovingSwitch_of_active hwu_m
                  (by rw [(hag_m ez.src hgt).2 ez rfl, twinPolicy_x_of_inactive hact]) himp_uv
            · exact absurd happ_uv ((hno_s m (by omega)).2 ez hgt)
      have hno_touch_ge : ∀ z : BlandVertex n, blandVertexOrder n e.src ≤ blandVertexOrder n z →
          DantzigAgentVertex.base z ≠ u ∧
          ∀ ez : BlandNonSinkEdge n hn, ez.src = z → DantzigAgentVertex.x ez ≠ u := by
        intro z hz; refine ⟨fun h ↦ ?_, fun ez hez h ↦ ?_⟩
        · rcases hu_lt with ⟨w, rfl, hlt⟩ | ⟨ew, rfl, hlt⟩
          · cases DantzigAgentVertex.base.inj h; omega
          · cases h
        · rcases hu_lt with ⟨w, rfl, hlt⟩ | ⟨ew, rfl, hlt⟩
          · cases h
          · cases DantzigAgentVertex.x.inj h; rw [← hez] at hz; omega
      have hag_next : ∀ z : BlandVertex n, blandVertexOrder n e.src < blandVertexOrder n z →
          (trace)[m + 1] (.base z) = twinPolicy (p := p) (hp := hp) π' (.base z) ∧
          ∀ ez : BlandNonSinkEdge n hn, ez.src = z →
            (trace)[m + 1] (.x ez) = twinPolicy (p := p) (hp := hp) π' (.x ez) := by
        intro z hz
        have hnt := hno_touch_ge z hz.le
        refine ⟨?_, fun ez hez ↦ ?_⟩
        · rw [happ_uv, MDP.applySwitch_apply, ite_eq_right hnt.1]; exact (hag_m z hz).1
        · rw [happ_uv, MDP.applySwitch_apply, ite_eq_right (hnt.2 ez hez)]
          exact (hag_m z hz).2 ez hez
      have hm1_base : (trace)[m + 1] (.base e.src) = Sum.inl (.x e) := by
        rw [happ_uv, MDP.applySwitch_apply, ite_eq_right (hno_touch_ge e.src le_rfl).1, hm_base]
      have hm1_xe : (trace)[m + 1] (.x e) = Sum.inr e := by
        rw [happ_uv, MDP.applySwitch_apply, ite_eq_right ((hno_touch_ge e.src le_rfl).2 e rfl),
          hm_xe]
      have hm1_x0 : (trace)[m + 1] (.x e₀) = Sum.inr e₀ := by
        rw [happ_uv, MDP.applySwitch_apply,
          ite_eq_right ((hno_touch_ge e.src le_rfl).2 e₀ hsrc_e0), hm_x0]
      have hm1_xo : ∀ ez : BlandNonSinkEdge n hn, ez.src = e.src → ez ≠ e → ez ≠ e₀ →
          (trace)[m + 1] (.x ez) = Sum.inl (.base e.src) := fun ez hez h1 h2 ↦ by
        rw [happ_uv, MDP.applySwitch_apply, ite_eq_right ((hno_touch_ge e.src le_rfl).2 ez hez),
          hm_xo ez hez h1 h2]
      let τ' := inducedBlandPolicy (trace)[m + 1]
      have hproj' : ProjectsTo (trace)[m + 1] τ' := projectsTo_inducedBlandPolicy hwu_next
      have hwu_τ' : B.IsWeakUnichain τ' := inducedBlandPolicy_isWeakUnichain hwu_next
      have hag_τ' : ∀ z : BlandVertex n, blandVertexOrder n e.src ≤ blandVertexOrder n z →
          τ' z = π' z := fun z hz ↦ by
        rcases eq_or_lt_of_le hz with heq | hgt
        · obtain rfl := blandVertexOrder_injective n heq.symm
          rw [inducedBlandPolicy_eq_of_base _ e.src_ne_s hm1_base, happ]; simp
        · by_cases hzs : z = .s
          · subst hzs; rw [inducedBlandPolicy_s, π'.apply_sink (isSink_blandMDP n hn)]
          · rw [inducedBlandPolicy_eq_of_base _ hzs
                ((hag_next z hgt).1.trans (twinPolicy_base_ne π' hzs)),
              activeNonSinkEdge_dst, sum_inl_policyNext]
      have hvt_τ' : B.policyValue π' (Sum.inl .t) ≤ B.policyValue τ' (Sum.inl .t) := by
        rwa [← policyValue_base_eq_inducedBlandPolicy hwu_next .t]
      have hneg₀ : B.reducedCost τ' e₀.src (Sum.inl e₀.dst) < 0 := by
        have h1 := blandPostSwitch_reducedCost_neg hsplit hwu_τ'
          (fun w hw ↦ by rw [hpi'_eq]; exact hag_τ' w (e.src_def ▸ hw))
          (by rw [hpi'_eq]; exact hvt_τ') (Sum.inl e₀.dst)
          (by rw [← e.src_def, ← hsrc_e0]; exact e₀.mem_agentEdges_src_dst)
          (by
            rw [hpi'_eq, happ, ← e.src_def, MDP.applySwitch_apply, ite_eq_left rfl]
            intro hd
            exact hee₀ ((BlandNonSinkEdge.eq_iff _ _).mpr ⟨hsrc_e0.symm, (Sum.inl.inj hd).symm⟩))
        rwa [← e.src_def, ← hsrc_e0] at h1
      have himp_next : G.IsImprovingSwitch (trace)[m + 1] (.x e₀) (Sum.inl (.base e.src)) := by
        simpa only [hsrc_e0] using
          (projectsTo_isImp_xToBase_iff hwu_τ' hproj' e₀).mpr ⟨hm1_x0, hneg₀⟩
      exact ⟨hwu_next, ht_next, hag_next, ⟨hm1_base, hm1_xe, hm1_x0, hm1_xo⟩, himp_next⟩
  exact (hinv m hm hno).2.2.2.2

end Lemma24

end Papers.arxiv_2309_14034
