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

public import Papers.arxiv_2309_14034.BlandExpBound

/-!
# Edge-Order Monotonicity and Superharmonic Stability Helpers on `\mathcal{B}_n`

This module establishes the vertex-numbering vs. Bland edge-numbering monotonicity lemmas and the
path-transfer and superharmonic policy-value upper bounds used to prove post-switch non-improving
stability along `blandFullTrace` in `BlandPostSwitch.lean`.

## Main declarations

* `blandOrder_lt_of_blandVertexOrder_lt`, `blandVertexOrder_le_of_blandOrder_le`,
  `isImprovingSwitch_of_isBlandStep_applySwitch`: monotonicity between `blandVertexOrder` and
  `blandOrder`.
* `abovePotential`, `abovePotential_of_not_reaches`, `abovePotential_le_C`,
  `policyValue_t_le_of_prefix_superharmonic`: superharmonic value upper bounds on `t` under
  suffix agreement in `blandVertexOrder`.
* `AboveLuz`, `aboveLuz_def`, `ge_a_of_aboveLuz`, `oddAfterPhase2_b_luz_not_reaches_t`,
  `oddAfterPhase2_b_luz_value_eq_of_agree`, `canonicalPolicy_nonBoarding_above_not_reaches_t`,
  `policyValue_eq_canon_of_agree_gt_nonBoarding`, `not_reaches_t_of_agree_aboveLuz`,
  `oddPhase_a_luz_value_eq_of_agree`, `oddPhase_above_values_of_agree`, `oddAfterPhase3_val_a_lt_t`.

## Source correspondence

* `main_arXiv.tex`: supporting vertex-order and value-stability
  lemmas for Lemma `\label{xv before succeeding}` (lines 1693–1743) and Lemma
  `\label{pr conditions}` (lines 1747–1772 of `arXiv:2309.14034v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_14034

/-! ### Part 1: Monotonicity Between Vertex Numbering and Bland Edge Numbering -/

section OrderMonotonicity

/-- Strictly smaller vertex number implies strictly smaller Bland edge number on `blandMDP`. -/
theorem blandOrder_lt_of_blandVertexOrder_lt {n : ℕ} {hn : 1 ≤ n}
    {e₁ e₂ : (blandMDP n hn).AgentEdge}
    (h : blandVertexOrder n e₁.1.1 < blandVertexOrder n e₂.1.1) :
    blandOrder n hn e₁ < blandOrder n hn e₂ := by
  rcases e₁ with ⟨⟨u₁, v₁⟩, he₁⟩
  rcases e₂ with ⟨⟨u₂, v₂⟩, he₂⟩
  dsimp only at h ⊢
  cases u₁ with
  | t =>
    obtain ⟨i, rfl⟩ := (mem_agentEdges_t_iff v₁).mp he₁
    rw [blandOrder_travel i he₁]
    have hi := i.isLt
    cases u₂ with
    | t => simp at h
    | a j => have := (blandOrder_a_bounds he₂).1; omega
    | b j => have := (blandOrder_b_bounds he₂).1; omega
    | d => obtain rfl := (mem_agentEdges_d_iff v₂).mp he₂; rw [blandOrder_dummy]; omega
    | s => obtain rfl := (mem_agentEdges_s_iff v₂).mp he₂; rw [blandOrder_sink]; omega
  | a i =>
    have hb₁ := (blandOrder_a_bounds he₁).2
    have hi := i.isLt
    cases u₂ with
    | t => simp at h
    | a j =>
      simp only [blandVertexOrder_a] at h
      have := (blandOrder_a_bounds he₂).1
      omega
    | b j =>
      simp only [blandVertexOrder_a, blandVertexOrder_b] at h
      have := (blandOrder_b_bounds he₂).1
      omega
    | d => obtain rfl := (mem_agentEdges_d_iff v₂).mp he₂; rw [blandOrder_dummy]; omega
    | s => obtain rfl := (mem_agentEdges_s_iff v₂).mp he₂; rw [blandOrder_sink]; omega
  | b i =>
    have hb₁ := (blandOrder_b_bounds he₁).2
    have hi := i.isLt
    cases u₂ with
    | t => simp at h
    | a j =>
      simp only [blandVertexOrder_b, blandVertexOrder_a] at h
      have := (blandOrder_a_bounds he₂).1
      omega
    | b j =>
      simp only [blandVertexOrder_b] at h
      have := (blandOrder_b_bounds he₂).1
      omega
    | d => obtain rfl := (mem_agentEdges_d_iff v₂).mp he₂; rw [blandOrder_dummy]; omega
    | s => obtain rfl := (mem_agentEdges_s_iff v₂).mp he₂; rw [blandOrder_sink]; omega
  | d =>
    obtain rfl := (mem_agentEdges_d_iff v₁).mp he₁
    rw [blandOrder_dummy]
    cases u₂ with
    | t | d => simp at h
    | a j | b j =>
      have := j.isLt
      simp only [blandVertexOrder_d, blandVertexOrder_a, blandVertexOrder_b] at h
      omega
    | s => obtain rfl := (mem_agentEdges_s_iff v₂).mp he₂; rw [blandOrder_sink]; omega
  | s =>
    have hle := blandVertexOrder_bounds n u₂
    simp only [blandVertexOrder_s] at h
    omega

/-- Monotonicity of vertex numbering from Bland edge numbering on `blandMDP`. -/
theorem blandVertexOrder_le_of_blandOrder_le {n : ℕ} {hn : 1 ≤ n}
    {e₁ e₂ : (blandMDP n hn).AgentEdge} (h : blandOrder n hn e₁ ≤ blandOrder n hn e₂) :
    blandVertexOrder n e₁.1.1 ≤ blandVertexOrder n e₂.1.1 := by
  by_contra hlt
  exact absurd (blandOrder_lt_of_blandVertexOrder_lt (lt_of_not_ge hlt)) (not_lt_of_ge h)

/-- If a weak unichain policy `π` steps via `applySwitch π e` under Bland's rule, then `e` is
an improving switch for `π` and every improving switch `(w, dst)` has `blandVertexOrder n e.1.1 ≤
blandVertexOrder n w`. -/
theorem isImprovingSwitch_of_isBlandStep_applySwitch {n : ℕ} {hn : 1 ≤ n}
    {π : Policy (blandMDP n hn)} (hπ : (blandMDP n hn).IsWeakUnichain π)
    {e : (blandMDP n hn).AgentEdge}
    (hbl : (blandMDP n hn).IsBlandStep (blandOrder n hn) π
      ((blandMDP n hn).applySwitch π e.1.1 e.1.2 e.2)) :
    (blandMDP n hn).IsImprovingSwitch π e.1.1 e.1.2 ∧
      ∀ (w : BlandVertex n) (dst : BlandVertex n ⊕ Empty),
        (blandMDP n hn).IsImprovingSwitch π w dst →
          blandVertexOrder n e.1.1 ≤ blandVertexOrder n w := by
  obtain ⟨u₀, v₀, himp₀, heq, hmin⟩ := ((blandMDP n hn).isBlandStep_iff _ _ _).mp hbl
  have hu₀ : u₀ = e.1.1 := by
    by_contra hne
    have hval := congrFun (congrArg Policy.toFun heq) u₀
    simp only [MDP.applySwitch_apply, ite_eq_right (fun h ↦ absurd h hne), ↓reduceIte] at hval
    exact not_isImprovingSwitch_of_active hπ hval himp₀
  subst hu₀
  have hv₀ : v₀ = e.1.2 := by
    have hval := congrFun (congrArg Policy.toFun heq) e.1.1
    simp only [MDP.applySwitch_apply, ↓reduceIte] at hval
    exact hval.symm
  subst hv₀
  refine ⟨himp₀, fun w dst hw ↦ ?_⟩
  exact blandVertexOrder_le_of_blandOrder_le (hmin w dst hw)

end OrderMonotonicity

/-! ### Part 2: Bland Trace Helpers and Superharmonic Bounds -/

section StabilityHelpers

private lemma bland_reaches_s_of_wu {n : ℕ} {hn : 1 ≤ n} {π : Policy (blandMDP n hn)}
    (hπ : (blandMDP n hn).IsWeakUnichain π) (v : BlandVertex n) :
    ∃ t : ℕ, (policyNext π)^[t] v = .s := by
  obtain ⟨s', hs', hreach⟩ := ((blandMDP n hn).isWeakUnichain_iff_exists_sink_pow_pos π).mp hπ
  cases hs'.eq (isSink_blandMDP n hn)
  obtain ⟨t, ht⟩ := hreach (Sum.inl v)
  rw [policyMatrix_pow_blandMDP] at ht
  exact ⟨t, by by_contra hne; simp [hne] at ht⟩

private lemma not_reach_self_of_wu {n : ℕ} {hn : 1 ≤ n} {π : Policy (blandMDP n hn)}
    (hπ : (blandMDP n hn).IsWeakUnichain π) {v : BlandVertex n} (hv : v ≠ .s) (t : ℕ) :
    (policyNext π)^[t + 1] v ≠ v := by
  intro heq
  obtain ⟨m, hm⟩ := bland_reaches_s_of_wu hπ v
  have hcy : ∀ q : ℕ, (policyNext π)^[q * (t + 1)] v = v := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, heq, ih]
  have hs : ∀ k : ℕ, (policyNext π)^[m + k] v = .s := fun k ↦ by
    induction k with
    | zero => exact hm
    | succ k ih =>
      rw [Nat.add_succ, Function.iterate_succ_apply', ih]
      exact policyNext_eq_of_eq_inl (π.apply_sink (isSink_blandMDP n hn))
  have h1 := hcy (m + 1)
  rw [show (m + 1) * (t + 1) = m + (m * t + t + 1) by ring, hs] at h1
  exact hv h1.symm

private lemma policyValue_le_of_superharmonic {n : ℕ} {hn : 1 ≤ n}
    {τ : Policy (blandMDP n hn)} (hτ : (blandMDP n hn).IsWeakUnichain τ)
    (M : BlandVertex n → ℝ) (hMs : M .s = 0)
    (hstep : ∀ w : BlandVertex n,
      (blandMDP n hn).reward w (τ w) + M (policyNext τ w) ≤ M w)
    (w : BlandVertex n) :
    (blandMDP n hn).policyValue τ (Sum.inl w) ≤ M w := by
  obtain ⟨t, ht⟩ := bland_reaches_s_of_wu hτ w
  have hbell := (blandMDP n hn).satisfiesBellman_policyValue hτ
  induction t generalizing w with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at ht
    subst ht
    rw [(blandMDP n hn).policyValue_sink τ (isSink_blandMDP n hn), hMs]
  | succ t ih =>
    rw [Function.iterate_succ_apply] at ht
    have hb := hbell.agent_eq w
    have hle := hstep w
    rw [← sum_inl_policyNext τ w] at hb hle
    have hrec := ih _ ht
    linarith

private lemma policyValue_eq_of_reach_agree {n : ℕ} {hn : 1 ≤ n}
    {π' τ : Policy (blandMDP n hn)} (hπ' : (blandMDP n hn).IsWeakUnichain π')
    (hτ : (blandMDP n hn).IsWeakUnichain τ) (S : BlandVertex n → Prop)
    (hS : ∀ w : BlandVertex n, S w → τ w = π' w ∧ S (policyNext π' w))
    {w : BlandVertex n} (hw : S w) :
    (blandMDP n hn).policyValue τ (Sum.inl w) = (blandMDP n hn).policyValue π' (Sum.inl w) := by
  obtain ⟨t, ht⟩ := bland_reaches_s_of_wu hπ' w
  have hb_π := (blandMDP n hn).satisfiesBellman_policyValue hπ'
  have hb_τ := (blandMDP n hn).satisfiesBellman_policyValue hτ
  induction t generalizing w with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at ht
    subst ht
    rw [(blandMDP n hn).policyValue_sink τ (isSink_blandMDP n hn),
      (blandMDP n hn).policyValue_sink π' (isSink_blandMDP n hn)]
  | succ t ih =>
    rw [Function.iterate_succ_apply] at ht
    obtain ⟨heq, hnxt⟩ := hS w hw
    have h1 := hb_τ.agent_eq w
    have h2 := hb_π.agent_eq w
    rw [heq] at h1
    rw [← sum_inl_policyNext π' w] at h1 h2
    rw [h1, h2, ih hnxt ht]

/-- Superharmonic reference potential shifted to assign value `C` on vertices reaching `.t`
under `π_ref`. -/
noncomputable def abovePotential {n : ℕ} {hn : 1 ≤ n}
    (π_ref : Policy (blandMDP n hn)) (C : ℝ) (w : BlandVertex n) : ℝ := by
  classical
  exact if ∃ t : ℕ, (policyNext π_ref)^[t] w = .t then
    (blandMDP n hn).policyValue π_ref (Sum.inl w) -
      (blandMDP n hn).policyValue π_ref (Sum.inl .t) + C
  else (blandMDP n hn).policyValue π_ref (Sum.inl w)

/-- Definitional equality for `abovePotential`. -/
theorem abovePotential_def {n : ℕ} {hn : 1 ≤ n}
    (π_ref : Policy (blandMDP n hn)) (C : ℝ) (w : BlandVertex n)
    [Decidable (∃ t : ℕ, (policyNext π_ref)^[t] w = .t)] :
    abovePotential π_ref C w =
      if ∃ t : ℕ, (policyNext π_ref)^[t] w = .t then
        (blandMDP n hn).policyValue π_ref (Sum.inl w) -
          (blandMDP n hn).policyValue π_ref (Sum.inl .t) + C
      else (blandMDP n hn).policyValue π_ref (Sum.inl w) := by
  classical
  dsimp only [abovePotential]
  split_ifs <;> rfl

private lemma abovePotential_t {n : ℕ} {hn : 1 ≤ n} (π_ref : Policy (blandMDP n hn)) (C : ℝ) :
    abovePotential π_ref C .t = C := by
  classical
  have h : ∃ t : ℕ, (policyNext π_ref)^[t] .t = .t := ⟨0, rfl⟩
  simp [abovePotential, h]

/-- Evaluation of `abovePotential` at vertices that never reach `.t` under `π_ref`. -/
lemma abovePotential_of_not_reaches {n : ℕ} {hn : 1 ≤ n} (π_ref : Policy (blandMDP n hn))
    (C : ℝ) {w : BlandVertex n} (hnr : ∀ t : ℕ, (policyNext π_ref)^[t] w ≠ .t) :
    abovePotential π_ref C w = (blandMDP n hn).policyValue π_ref (Sum.inl w) := by
  classical
  have h : ¬ ∃ t : ℕ, (policyNext π_ref)^[t] w = .t := fun ⟨t, ht⟩ ↦ hnr t ht
  simp [abovePotential, h]

private lemma abovePotential_s {n : ℕ} {hn : 1 ≤ n} (π_ref : Policy (blandMDP n hn)) (C : ℝ) :
    abovePotential π_ref C .s = 0 := by
  have hs : ∀ t : ℕ, (policyNext π_ref)^[t] .s = .s := fun t ↦ by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih]
      exact policyNext_eq_of_eq_inl (π_ref.apply_sink (isSink_blandMDP n hn))
  rw [abovePotential_of_not_reaches π_ref C (fun t ↦ by rw [hs t]; simp),
    (blandMDP n hn).policyValue_sink π_ref (isSink_blandMDP n hn)]

private lemma abovePotential_bellman_eq {n : ℕ} {hn : 1 ≤ n}
    {π_ref : Policy (blandMDP n hn)} (hπ : (blandMDP n hn).IsWeakUnichain π_ref)
    (C : ℝ) {w : BlandVertex n} (hwt : w ≠ .t) :
    (blandMDP n hn).reward w (π_ref w) + abovePotential π_ref C (policyNext π_ref w) =
      abovePotential π_ref C w := by
  classical
  have hbell := ((blandMDP n hn).satisfiesBellman_policyValue hπ).agent_eq w
  rw [← sum_inl_policyNext π_ref w] at hbell ⊢
  have hequiv : (∃ t : ℕ, (policyNext π_ref)^[t] w = .t) ↔
      ∃ t : ℕ, (policyNext π_ref)^[t] (policyNext π_ref w) = .t := by
    constructor
    · rintro ⟨t, ht⟩
      rcases t with _ | t
      · exact absurd ht hwt
      · exact ⟨t, by simpa [Function.iterate_succ_apply] using ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩
  dsimp only [abovePotential]
  split_ifs with h1 h2 h2
  · linarith
  · exact absurd (hequiv.mpr h1) h2
  · exact absurd (hequiv.mp h2) h1
  · linarith

/-- Upper bound `abovePotential π_ref C w ≤ C` when `Val_{π_ref}(w) ≤ Val_{π_ref}(t) ≤ C`. -/
lemma abovePotential_le_C {n : ℕ} {hn : 1 ≤ n} {π_ref : Policy (blandMDP n hn)}
    {C : ℝ} {w : BlandVertex n}
    (hle : (blandMDP n hn).policyValue π_ref (Sum.inl w) ≤
      (blandMDP n hn).policyValue π_ref (Sum.inl .t))
    (htC : (blandMDP n hn).policyValue π_ref (Sum.inl .t) ≤ C) :
    abovePotential π_ref C w ≤ C := by
  classical
  dsimp only [abovePotential]
  split_ifs <;> linarith

/-- Vertices strictly above `.a ℓ` in `blandVertexOrder` (plus `.b ℓ`, `.d`, `.s`). -/
def AboveLuz (ℓ : ℕ) {n : ℕ} : BlandVertex n → Prop
  | .d | .s => True
  | .t => False
  | .a i => ℓ < i.1
  | .b i => ℓ ≤ i.1

/-- Definitional characterization of `AboveLuz`. -/
theorem aboveLuz_def (ℓ : ℕ) {n : ℕ} (w : BlandVertex n) :
    AboveLuz ℓ w = match w with
      | .d | .s => True | .t => False | .a i => ℓ < i.1 | .b i => ℓ ≤ i.1 := by
  cases w <;> rfl

/-- Any vertex satisfying `AboveLuz ℓ` has `blandVertexOrder` at least `.a k` when `k ≤ ℓ`. -/
lemma ge_a_of_aboveLuz {n : ℕ} {ℓ k : ℕ} (hk : k ≤ ℓ) (hkn : k < n)
    {w : BlandVertex n} (hw : AboveLuz ℓ w) :
    blandVertexOrder n (.a ⟨k, hkn⟩) ≤ blandVertexOrder n w := by
  cases w with
  | t => exact False.elim hw
  | a i => change ℓ < i.1 at hw; simp only [blandVertexOrder_a]; omega
  | b i => change ℓ ≤ i.1 at hw; simp only [blandVertexOrder_a, blandVertexOrder_b]; omega
  | d => simp only [blandVertexOrder_a, blandVertexOrder_d]; omega
  | s => simp only [blandVertexOrder_a, blandVertexOrder_s]; omega

private lemma aboveLuz_step_of_phase2 {n : ℕ} {hn : 1 ≤ n} {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) {w : BlandVertex n} (hw : AboveLuz (luz x) w)
    (hne : policyNext (oddAfterPhase2 n hn x hx1 hodd) w ≠ .t) :
    AboveLuz (luz x) (policyNext (oddAfterPhase2 n hn x hx1 hodd) w) := by
  let π₂ := oddAfterPhase2 n hn x hx1 hodd
  have hnext := sum_inl_policyNext π₂ w
  cases w with
  | t => exact False.elim hw
  | d =>
    have hd : π₂ .d = Sum.inl .s := by
      rw [oddAfterPhase2_eq_canon_of_ne hx1 hodd (by simp) (by simp)]; simp
    rw [hd, Sum.inl.injEq] at hnext; rw [hnext]; trivial
  | s =>
    rw [π₂.apply_sink (isSink_blandMDP n hn), Sum.inl.injEq] at hnext; rw [hnext]; trivial
  | a i =>
    change luz x < i.1 at hw
    have hmem := π₂.mem_agentEdges (.a i); rw [← hnext] at hmem
    rcases (mem_agentEdges_a_iff i _).mp hmem with h | h | h
    · rw [Sum.inl.inj h]; exact hw.le
    · rw [Sum.inl.inj h, aNext_def]; split_ifs
      · change luz x < i.1 + 1; omega
      · trivial
    · exact absurd (Sum.inl.inj h) hne
  | b i =>
    change luz x ≤ i.1 at hw
    have hmem := π₂.mem_agentEdges (.b i); rw [← hnext] at hmem
    rcases (mem_agentEdges_b_iff i _).mp hmem with h | h
    · rw [Sum.inl.inj h, bNext_def]; split_ifs
      · change luz x ≤ i.1 + 1; omega
      · trivial
    · rw [Sum.inl.inj h, aNext_def]; split_ifs
      · change luz x < i.1 + 1; omega
      · trivial

/-- Under `oddAfterPhase2`, `.b (luz x)` never reaches `.t`. -/
lemma oddAfterPhase2_b_luz_not_reaches_t {n : ℕ} (hn : 1 ≤ n) {x : ℕ}
    (hx1 : x + 1 < 2 ^ n) (hodd : x % 2 = 1) :
    ∀ k : ℕ, (policyNext (oddAfterPhase2 n hn x hx1 hodd))^[k]
      (.b ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩) ≠ .t := by
  classical
  have hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
  let π₂ := oddAfterPhase2 n hn x hx1 hodd
  let π₃ := oddAfterPhase3 n hn x hx1 hodd
  have hwu₃ := oddAfterPhase3_isWeakUnichain hn hx1 hodd
  intro _ hex
  have hex' : ∃ k, (policyNext π₂)^[k] (.b ⟨luz x, hln⟩) = .t := ⟨_, hex⟩
  let k := Nat.find hex'
  have hkt : (policyNext π₂)^[k] (.b ⟨luz x, hln⟩) = .t := Nat.find_spec hex'
  have hkmin : ∀ r < k, (policyNext π₂)^[r] (.b ⟨luz x, hln⟩) ≠ .t :=
    fun r hr ↦ Nat.find_min hex' hr
  have ha_all : ∀ r < k, AboveLuz (luz x) ((policyNext π₂)^[r] (.b ⟨luz x, hln⟩)) := by
    intro r hr; induction r with
    | zero => exact le_rfl
    | succ r' ihr =>
      rw [Function.iterate_succ_apply']
      exact aboveLuz_step_of_phase2 hx1 hodd (ihr (by omega))
        (by simpa [Function.iterate_succ_apply'] using hkmin (r' + 1) hr)
  have hagree_above : ∀ w : BlandVertex n, AboveLuz (luz x) w → π₃ w = π₂ w := fun w hw ↦ by
    rw [oddAfterPhase3_eq, ite_eq_right (by rintro rfl; exact False.elim hw), ite_eq_right]
    rintro rfl
    change luz x < luz x at hw
    omega
  have hrun : ∀ r ≤ k, (policyNext π₃)^[r] (.b ⟨luz x, hln⟩) =
      (policyNext π₂)^[r] (.b ⟨luz x, hln⟩) := by
    intro r hr; induction r with
    | zero => rfl
    | succ r ihr =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihr (by omega)]
      exact policyNext_eq_of_eq_inl
        (by rw [sum_inl_policyNext]; exact hagree_above _ (ha_all r hr))
  have ht_eq : π₃ .t = Sum.inl (.a ⟨luz x, hln⟩) := by rw [oddAfterPhase3_eq]; simp
  have ha_eq : π₃ (.a ⟨luz x, hln⟩) = Sum.inl (.b ⟨luz x, hln⟩) := by rw [oddAfterPhase3_eq]; simp
  have hcyc : (policyNext π₃)^[k + 2] (.b ⟨luz x, hln⟩) = .b ⟨luz x, hln⟩ := by
    rw [show k + 2 = (k + 1) + 1 by omega, Function.iterate_succ_apply',
      Function.iterate_succ_apply', hrun k le_rfl, hkt,
      policyNext_eq_of_eq_inl ht_eq, policyNext_eq_of_eq_inl ha_eq]
  exact not_reach_self_of_wu hwu₃ (by simp) (k + 1) hcyc

/-- Any weak unichain policy agreeing with `oddAfterPhase2` on `AboveLuz (luz x)` has the same
value at `.b (luz x)` as `oddAfterPhase2`. -/
lemma oddAfterPhase2_b_luz_value_eq_of_agree {n : ℕ} (hn : 1 ≤ n) {x : ℕ}
    (hx1 : x + 1 < 2 ^ n) (hodd : x % 2 = 1) {τ : Policy (blandMDP n hn)}
    (hτ : (blandMDP n hn).IsWeakUnichain τ)
    (hagree : ∀ w : BlandVertex n, AboveLuz (luz x) w →
      τ w = oddAfterPhase2 n hn x hx1 hodd w) :
    let hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
    (blandMDP n hn).policyValue τ (Sum.inl (.b ⟨luz x, hln⟩)) =
      (blandMDP n hn).policyValue (oddAfterPhase2 n hn x hx1 hodd)
        (Sum.inl (.b ⟨luz x, hln⟩)) := by
  intro hln
  let π₂ := oddAfterPhase2 n hn x hx1 hodd
  have hwu₂ := oddAfterPhase2_isWeakUnichain hn hx1 hodd
  have hbnr := oddAfterPhase2_b_luz_not_reaches_t hn hx1 hodd
  refine policyValue_eq_of_reach_agree hwu₂ hτ
    (fun w ↦ AboveLuz (luz x) w ∧ ∀ k : ℕ, (policyNext π₂)^[k] w ≠ .t)
    (fun w ⟨hw_ab, hw_nt⟩ ↦ ?_) ⟨le_rfl, hbnr⟩
  have hnt1 : policyNext π₂ w ≠ .t := by
    simpa [Function.iterate_one] using hw_nt 1
  exact ⟨hagree w hw_ab, aboveLuz_step_of_phase2 hx1 hodd hw_ab hnt1, fun k hk ↦
    hw_nt (k + 1) (by rw [Function.iterate_succ_apply]; exact hk)⟩

/-- Starting from any non-boarding vertex strictly above `v` under a policy agreeing with `π_x`
above `v`, iteration follows `π_x`, stays above `v`, and never reaches `.t`. -/
lemma canonicalPolicy_nonBoarding_above_not_reaches_t {n : ℕ} (hn : 1 ≤ n) {x : ℕ}
    (hx : x < 2 ^ n) (v : BlandVertex n) {π' : Policy (blandMDP n hn)}
    (hag : ∀ z : BlandVertex n, blandVertexOrder n v < blandVertexOrder n z →
      π' z = canonicalPolicy n hn x hx z)
    {w : BlandVertex n} (hw_gt : blandVertexOrder n v < blandVertexOrder n w)
    (hnb : w ≠ .t ∧ ∀ i : Fin n, w = .a i →
      canonicalPolicy n hn x hx (.a i) ≠ Sum.inl .t) :
    ∀ k : ℕ, (policyNext π')^[k] w = (policyNext (canonicalPolicy n hn x hx))^[k] w ∧
      blandVertexOrder n v < blandVertexOrder n ((policyNext π')^[k] w) ∧
      (policyNext π')^[k] w ≠ .t := by
  let π := canonicalPolicy n hn x hx
  have hstep : ∀ z : BlandVertex n,
      blandVertexOrder n v < blandVertexOrder n z →
      (z ≠ .t ∧ ∀ i : Fin n, z = .a i → π (.a i) ≠ Sum.inl .t) →
      (z ≠ .s → blandVertexOrder n z < blandVertexOrder n (policyNext π z)) ∧
      ((policyNext π z) ≠ .t ∧ ∀ i : Fin n, policyNext π z = .a i → π (.a i) ≠ Sum.inl .t) := by
    intro z _ ⟨hzt, hz_nb⟩
    have hnext := sum_inl_policyNext π z
    cases z with
    | t => exact absurd rfl hzt
    | s =>
      rw [canonicalPolicy_s, Sum.inl.injEq] at hnext
      exact ⟨fun h ↦ absurd rfl h, by rw [hnext]; exact ⟨by simp, fun i h ↦ by cases h⟩⟩
    | d =>
      rw [canonicalPolicy_d, Sum.inl.injEq] at hnext
      exact ⟨fun _ ↦ by rw [hnext]; simp, by rw [hnext]; exact ⟨by simp, fun i h ↦ by cases h⟩⟩
    | a i =>
      have hnot := hz_nb i rfl
      rw [canonicalPolicy_a] at hnext hnot
      split_ifs at hnext hnot with h1 h2
      · rw [Sum.inl.inj hnext]
        exact ⟨fun _ ↦ by simp, by simp, fun j hj ↦ by cases hj⟩
      · rw [Sum.inl.inj hnext]
        refine ⟨fun _ ↦ blandVertexOrder_a_lt_aNext i, aNext_ne_t i, fun j hj ↦ ?_⟩
        rw [aNext_def] at hj
        split_ifs at hj with hlt
        · obtain rfl := BlandVertex.a.inj hj
          rcases h2 with hmsb | hsucc
          · exact fun ht ↦ absurd ht (by
              rw [canonicalPolicy_a_skip_of_msb_le (bitOf_eq_false_of_msb_lt (by dsimp; omega))
                (by dsimp; omega)]; simp)
          · exact fun ht ↦ absurd ht (by
              rw [canonicalPolicy_a_enter (by simpa using hsucc)]; simp)
      · exact absurd rfl hnot
    | b i =>
      rw [canonicalPolicy_b] at hnext
      split_ifs at hnext with h1
      · rw [Sum.inl.inj hnext]
        exact ⟨fun _ ↦ blandVertexOrder_b_lt_bNext i, bNext_ne_t i,
          fun j hj ↦ absurd hj (bNext_ne_a i j)⟩
      · rw [Sum.inl.inj hnext]
        refine ⟨fun _ ↦ blandVertexOrder_b_lt_aNext i, aNext_ne_t i, fun j hj ↦ ?_⟩
        rw [aNext_def] at hj
        split_ifs at hj with hlt
        · obtain rfl := BlandVertex.a.inj hj
          by_cases hmsb : msb x ≤ i.1
          · exact fun ht ↦ absurd ht (by
              rw [canonicalPolicy_a_skip_of_msb_le (bitOf_eq_false_of_msb_lt (by dsimp; omega))
                (by dsimp; omega)]; simp)
          · have himsb : i.1 < msb x := Nat.lt_of_not_ge hmsb
            by_cases hbit1 : bitOf x (i.1 + 1) = true
            · exact fun ht ↦ absurd ht (by
                rw [canonicalPolicy_a_enter (by simpa using hbit1)]; simp)
            · have hf1 : bitOf x (i.1 + 1) = false := by cases h : bitOf x (i.1 + 1) <;> simp_all
              have hbit2 : bitOf x (i.1 + 2) = true := by
                by_contra hnt
                have hf2 : bitOf x (i.1 + 2) = false := by
                  cases h : bitOf x (i.1 + 2) <;> simp_all
                exact h1 ⟨himsb, Or.inr ⟨hf1, hf2⟩⟩
              exact fun ht ↦ absurd ht (by
                rw [canonicalPolicy_a_skip_of_succ (by simpa using hf1)
                  (by simpa [Nat.add_assoc] using hbit2)]
                simp)
  have hinv : ∀ k : ℕ,
      (policyNext π')^[k] w = (policyNext π)^[k] w ∧
      blandVertexOrder n v < blandVertexOrder n ((policyNext π)^[k] w) ∧
      ((policyNext π)^[k] w ≠ .t ∧
        ∀ i : Fin n, (policyNext π)^[k] w = .a i → π (.a i) ≠ Sum.inl .t) := by
    intro k; induction k with
    | zero => exact ⟨rfl, hw_gt, hnb⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      obtain ⟨heq, hk_gt, hk_nb⟩ := ih
      have hs := hstep _ hk_gt hk_nb
      have hnxt : policyNext π' ((policyNext π')^[k] w) = policyNext π ((policyNext π)^[k] w) := by
        rw [heq]
        exact policyNext_eq_of_eq_inl (by rw [sum_inl_policyNext]; exact hag _ hk_gt)
      refine ⟨hnxt, ?_, hs.2⟩
      by_cases hzs : (policyNext π)^[k] w = .s
      · rw [hzs, policyNext_eq_of_eq_inl (π.apply_sink (isSink_blandMDP n hn))]
        rw [hzs] at hk_gt; exact hk_gt
      · exact lt_trans hk_gt (hs.1 hzs)
  exact fun k ↦ ⟨(hinv k).1, by rw [(hinv k).1]; exact (hinv k).2.1,
    by rw [(hinv k).1]; exact (hinv k).2.2.1⟩

private def StrictlyAboveLuz (ℓ : ℕ) {n : ℕ} : BlandVertex n → Prop
  | .d | .s => True
  | .t => False
  | .a i => ℓ < i.1
  | .b i => ℓ < i.1

private lemma strictlyAboveLuz_step_of_canon {n : ℕ} {hn : 1 ≤ n} {x : ℕ} (hx : x < 2 ^ n)
    (ℓ : ℕ) {w : BlandVertex n} (hw : StrictlyAboveLuz ℓ w)
    (hne : policyNext (canonicalPolicy n hn x hx) w ≠ .t) :
    StrictlyAboveLuz ℓ (policyNext (canonicalPolicy n hn x hx) w) := by
  let π := canonicalPolicy n hn x hx
  have hnext := sum_inl_policyNext π w
  cases w with
  | t => exact False.elim hw
  | d => rw [canonicalPolicy_d, Sum.inl.injEq] at hnext; rw [hnext]; trivial
  | s => rw [canonicalPolicy_s, Sum.inl.injEq] at hnext; rw [hnext]; trivial
  | a i =>
    change ℓ < i.1 at hw
    have hmem := π.mem_agentEdges (.a i); rw [← hnext] at hmem
    rcases (mem_agentEdges_a_iff i _).mp hmem with h | h | h
    · rw [Sum.inl.inj h]; exact hw
    · rw [Sum.inl.inj h, aNext_def]; split_ifs
      · change ℓ < i.1 + 1; omega
      · trivial
    · exact absurd (Sum.inl.inj h) hne
  | b i =>
    change ℓ < i.1 at hw
    have hmem := π.mem_agentEdges (.b i); rw [← hnext] at hmem
    rcases (mem_agentEdges_b_iff i _).mp hmem with h | h
    · rw [Sum.inl.inj h, bNext_def]; split_ifs
      · change ℓ < i.1 + 1; omega
      · trivial
    · rw [Sum.inl.inj h, aNext_def]; split_ifs
      · change ℓ < i.1 + 1; omega
      · trivial

private lemma policyValue_transfer_above_t {n : ℕ} {hn : 1 ≤ n}
    {σ π_ref : Policy (blandMDP n hn)}
    (hσ : (blandMDP n hn).IsWeakUnichain σ)
    (hπ : (blandMDP n hn).IsWeakUnichain π_ref)
    (S : BlandVertex n → Prop) (hSt : ¬ S .t)
    (hagree : ∀ w : BlandVertex n, S w → σ w = π_ref w)
    (hclosed : ∀ w : BlandVertex n, S w → policyNext π_ref w ≠ .t → S (policyNext π_ref w))
    {w : BlandVertex n} (hw : S w) :
    ((∀ t : ℕ, (policyNext π_ref)^[t] w ≠ .t) →
      (blandMDP n hn).policyValue σ (Sum.inl w) =
        (blandMDP n hn).policyValue π_ref (Sum.inl w)) ∧
    (∀ k : ℕ, (policyNext π_ref)^[k] w = .t → (∀ r < k, (policyNext π_ref)^[r] w ≠ .t) →
      (blandMDP n hn).policyValue σ (Sum.inl w) -
          (blandMDP n hn).policyValue σ (Sum.inl .t) =
        (blandMDP n hn).policyValue π_ref (Sum.inl w) -
          (blandMDP n hn).policyValue π_ref (Sum.inl .t)) := by
  obtain ⟨m, hm⟩ := bland_reaches_s_of_wu hπ w
  have hb_σ := (blandMDP n hn).satisfiesBellman_policyValue hσ
  have hb_π := (blandMDP n hn).satisfiesBellman_policyValue hπ
  induction m generalizing w with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at hm; subst hm
    exact ⟨fun _ ↦ by simp [isSink_blandMDP n hn], fun k hk _ ↦ by
      have hs : ∀ r, (policyNext π_ref)^[r] .s = .s := fun r ↦ by
        induction r with
        | zero => rfl
        | succ r ih =>
          rw [Function.iterate_succ_apply', ih]
          exact policyNext_eq_of_eq_inl (π_ref.apply_sink (isSink_blandMDP n hn))
      rw [hs] at hk; exact absurd hk (by simp)⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply] at hm
    have hw1 := hb_σ.agent_eq w; have hw2 := hb_π.agent_eq w
    rw [hagree w hw] at hw1
    rw [← sum_inl_policyNext π_ref w] at hw1 hw2
    by_cases hnt : policyNext π_ref w = .t
    · refine ⟨fun hno ↦ absurd hnt (hno 1), fun k hk hmin ↦ ?_⟩
      rcases k with _ | k
      · rw [Function.iterate_zero, id_eq] at hk; subst hk; exact absurd hw hSt
      · rcases k with _ | k
        · rw [hnt] at hw1 hw2; linarith
        · exact absurd hnt (hmin 1 (by omega))
    · have ih' := ih (hclosed w hw hnt) hm
      refine ⟨fun hno ↦ ?_, fun k hk hmin ↦ ?_⟩
      · have hno' : ∀ t, (policyNext π_ref)^[t] (policyNext π_ref w) ≠ .t := fun t ↦ by
          simpa [Function.iterate_succ_apply] using hno (t + 1)
        rw [hw1, hw2, ih'.1 hno']
      · rcases k with _ | k
        · rw [Function.iterate_zero, id_eq] at hk; subst hk; exact absurd hw hSt
        · have hmin' : ∀ r < k, (policyNext π_ref)^[r] (policyNext π_ref w) ≠ .t := fun r hr ↦ by
            simpa [Function.iterate_succ_apply] using hmin (r + 1) (by omega)
          rw [Function.iterate_succ_apply] at hk
          linarith [ih'.2 k hk hmin']

private lemma oddAfterPhase2_val_t_pos_lt_a_gt {n : ℕ} (hn : 1 ≤ n) {x : ℕ}
    (hx1 : x + 1 < 2 ^ n) (hodd : x % 2 = 1) (i : Fin n) (hi : luz x < i.1) :
    (blandMDP n hn).policyValue (oddAfterPhase2 n hn x hx1 hodd) (Sum.inl (.a i)) <
      (blandMDP n hn).policyValue (oddAfterPhase2 n hn x hx1 hodd) (Sum.inl .t) := by
  have hx : x < 2 ^ n := by omega
  have hx0 : 0 < x := by omega
  have hlpos := luz_pos_of_odd hodd
  let π := canonicalPolicy n hn x hx
  let π₁ := oddAfterPhase1 n hn x hx1
  let π₂ := oddAfterPhase2 n hn x hx1 hodd
  have hwu := canonicalPolicy_isWeakUnichain n hn x hx
  have hwu₂ := oddAfterPhase2_isWeakUnichain hn hx1 hodd
  have hcan_lt : (blandMDP n hn).policyValue π (Sum.inl (.a i)) ≤
      (blandMDP n hn).policyValue π (Sum.inl .t) - 3 / 4 := by
    have ht_eq : (blandMDP n hn).policyValue π (Sum.inl .t) =
        (blandMDP n hn).policyValue π (Sum.inl (.a ⟨0, hn⟩)) := by
      rw [policyValue_canonicalPolicy_t hn hx,
        show (⟨lsb x, lsb_lt_of_lt_two_pow hn hx⟩ : Fin n) = ⟨0, hn⟩ from
          Fin.ext (lsb_eq_zero_of_odd hodd)]
    by_cases hbi : bitOf x i.1 = true
    · let S : Finset ℕ := (Finset.range n).filter fun r ↦ 0 < r ∧ bitOf x r = true
      have hS : S.Nonempty := ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt,
        by omega, hbi⟩⟩
      let m : Fin n :=
        ⟨S.min' hS, Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem S hS)).1⟩
      have hmf := Finset.mem_filter.mp (Finset.min'_mem S hS)
      have hbet : ∀ r, 0 < r → r < m.1 → bitOf x r = false := fun r hr1 hr2 ↦ by
        by_contra hnt
        have hrt : bitOf x r = true := by cases h : bitOf x r <;> simp_all
        have hle := S.min'_le r (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (lt_trans hr2 m.isLt), hr1, hrt⟩)
        change m.1 ≤ r at hle; omega
      have hns := (policyValue_canonicalPolicy_next_set hn hx (k := ⟨0, hn⟩) (l := m)
        hmf.2.1 (bitOf_of_lt_luz (j := 0) hlpos) hmf.2.2 hbet).2
      have hmi : m.1 ≤ i.1 := S.min'_le i.1 (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr i.isLt, by omega, hbi⟩)
      have hle_mi := policyValue_canonicalPolicy_a_le_of_bitOf hn hx (k := m) (l := i)
        hmi hmf.2.2 hbi
      have hnn : (0 : ℝ) ≤ (3 / 4 : ℝ) * ((m.1 - 0 - 2 : ℕ) : ℝ) := by positivity
      rw [ht_eq]; dsimp at hns; linarith
    · have hbf : bitOf x i.1 = false := by cases h : bitOf x i.1 <;> simp_all
      by_cases hmsb : msb x ≤ i.1
      · rw [policyValue_canonicalPolicy_a_skip_of_msb_le hn hx hbf hmsb, ht_eq]
        have he0 := policyValue_canonicalPolicy_a_enter hn hx
          (i := ⟨0, hn⟩) (bitOf_of_lt_luz (j := 0) hlpos)
        have hnn := policyValue_canonicalPolicy_nonneg hn hx (Sum.inl (.b ⟨0, hn⟩))
        norm_num at he0; linarith
      · have hilt : i.1 < msb x := Nat.lt_of_not_ge hmsb
        by_cases hsucc : bitOf x (i.1 + 1) = true
        · have hin : i.1 + 1 < n :=
            lt_of_le_of_lt (le_msb_of_bitOf hsucc) (msb_lt_of_lt_two_pow hx0 hx)
          rw [policyValue_canonicalPolicy_a_skip_of_succ hn hx hbf hsucc, aNext_of_lt hin, ht_eq]
          let S : Finset ℕ := (Finset.range n).filter fun r ↦ 0 < r ∧ bitOf x r = true
          have hS : S.Nonempty := ⟨i.1 + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin,
            by omega, hsucc⟩⟩
          let m : Fin n :=
            ⟨S.min' hS, Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem S hS)).1⟩
          have hmf := Finset.mem_filter.mp (Finset.min'_mem S hS)
          have hbet : ∀ r, 0 < r → r < m.1 → bitOf x r = false := fun r hr1 hr2 ↦ by
            by_contra hnt
            have hrt : bitOf x r = true := by cases h : bitOf x r <;> simp_all
            have hle := S.min'_le r (Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (lt_trans hr2 m.isLt), hr1, hrt⟩)
            change m.1 ≤ r at hle; omega
          have hns := (policyValue_canonicalPolicy_next_set hn hx (k := ⟨0, hn⟩) (l := m)
            hmf.2.1 (bitOf_of_lt_luz (j := 0) hlpos) hmf.2.2 hbet).2
          have hmi : m.1 ≤ i.1 + 1 := S.min'_le (i.1 + 1) (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hin, by omega, hsucc⟩)
          have hle_mi := policyValue_canonicalPolicy_a_le_of_bitOf hn hx
            (k := m) (l := ⟨i.1 + 1, hin⟩) hmi hmf.2.2 hsucc
          have hnn : (0 : ℝ) ≤ (3 / 4 : ℝ) * ((m.1 - 0 - 2 : ℕ) : ℝ) := by positivity
          dsimp at hns; linarith
        · have hsf : bitOf x (i.1 + 1) = false := by cases h : bitOf x (i.1 + 1) <;> simp_all
          rw [policyValue_canonicalPolicy_a_board hn hx hbf hilt hsf]
          have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (i.1 + 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          norm_num at hpow; linarith
  have ht_le_t₂ : (blandMDP n hn).policyValue π (Sum.inl .t) ≤
      (blandMDP n hn).policyValue π₂ (Sum.inl .t) := by
    have hwu₁ := oddAfterPhase1_isWeakUnichain hn hx1 hodd
    have ht01 : (blandMDP n hn).policyValue π (Sum.inl .t) ≤
        (blandMDP n hn).policyValue π₁ (Sum.inl .t) := by
      by_cases hb : bitOf x (luz x + 1) = true
      · have hbl := oddAfterPhase1_isBlandStep_of_bit hn hx1 hodd hb
        rw [oddAfterPhase1_eq_applySwitch n hn x hx1 hb] at hbl
        obtain ⟨u, v, himp, heq, _⟩ := ((blandMDP n hn).isBlandStep_iff _ _ _).mp hbl
        have hle := (blandMDP n hn).policyValue_le_applySwitch hwu himp
          (heq ▸ oddAfterPhase1_eq_applySwitch n hn x hx1 hb ▸ hwu₁) (Sum.inl .t)
        rwa [← heq, ← oddAfterPhase1_eq_applySwitch n hn x hx1 hb] at hle
      · have hbf : bitOf x (luz x + 1) = false := by cases h : bitOf x (luz x + 1) <;> simp_all
        rw [show π₁ = π from oddAfterPhase1_eq_canon n hn x hx1 hbf]
    refine ht01.trans ?_
    by_cases hc : bitOf x (luz x + 1) = true ∨ msb x < luz x
    · have hbl := oddAfterPhase2_isBlandStep_of_cond hn hx1 hodd hc
      rw [oddAfterPhase2_eq_applySwitch n hn x hx1 hodd hc] at hbl
      obtain ⟨u, v, himp, heq, _⟩ := ((blandMDP n hn).isBlandStep_iff _ _ _).mp hbl
      have hle := (blandMDP n hn).policyValue_le_applySwitch hwu₁ himp
        (heq ▸ oddAfterPhase2_eq_applySwitch n hn x hx1 hodd hc ▸ hwu₂) (Sum.inl .t)
      rwa [← heq, ← oddAfterPhase2_eq_applySwitch n hn x hx1 hodd hc] at hle
    · rw [show π₂ = π₁ from oddAfterPhase2_eq_phase1 n hn x hx1 hodd hc]
  have hag_str : ∀ w : BlandVertex n, StrictlyAboveLuz (luz x) w → π₂ w = π w := fun w hw ↦ by
    refine oddAfterPhase2_eq_canon_of_ne hx1 hodd ?_ ?_
    · rintro rfl; change luz x < luz x at hw; omega
    · rintro rfl; change luz x < luz x - 1 at hw; omega
  have htr := policyValue_transfer_above_t hwu₂ hwu (StrictlyAboveLuz (luz x)) (fun h ↦ h)
    hag_str (fun _ hw hnt ↦ strictlyAboveLuz_step_of_canon hx (luz x) hw hnt) (w := .a i) hi
  by_cases hhit : ∃ k, (policyNext π)^[k] (.a i) = .t
  · classical let k := Nat.find hhit
    have hdiff := htr.2 k (Nat.find_spec hhit) fun r hr ↦ Nat.find_min hhit hr
    linarith
  · push Not at hhit
    have heq := htr.1 hhit
    linarith

/-- After Phase 3 of the odd canonical sequence, `.t` strictly dominates every other `.a i`. -/
lemma oddAfterPhase3_val_a_lt_t {n : ℕ} (hn : 1 ≤ n) {x : ℕ}
    (hx1 : x + 1 < 2 ^ n) (hodd : x % 2 = 1) (i : Fin n)
    (hi : i ≠ ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩) :
    (blandMDP n hn).policyValue (oddAfterPhase3 n hn x hx1 hodd) (Sum.inl (.a i)) <
      (blandMDP n hn).policyValue (oddAfterPhase3 n hn x hx1 hodd) (Sum.inl .t) := by
  have hlpos := luz_pos_of_odd hodd
  have hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
  let π₂ := oddAfterPhase2 n hn x hx1 hodd
  let π₃ := oddAfterPhase3 n hn x hx1 hodd
  have hwu₂ := oddAfterPhase2_isWeakUnichain hn hx1 hodd
  have hwu₃ := oddAfterPhase3_isWeakUnichain hn hx1 hodd
  let B₀ := (blandMDP n hn).policyValue π₂ (Sum.inl (.b ⟨luz x, hln⟩))
  have hab : ∀ w : BlandVertex n, AboveLuz (luz x) w → π₃ w = π₂ w := fun w hw ↦ by
    rw [oddAfterPhase3_eq, ite_eq_right (by rintro rfl; exact False.elim hw),
      ite_eq_right (by rintro rfl; change luz x < luz x at hw; omega)]
  have hvt₃ : (blandMDP n hn).policyValue π₃ (Sum.inl .t) = (2 : ℝ) ^ (luz x + 1) + B₀ := by
    have h1 := ((blandMDP n hn).satisfiesBellman_policyValue hwu₃).agent_eq .t
    have ht3 : π₃ .t = Sum.inl (.a ⟨luz x, hln⟩) := by rw [oddAfterPhase3_eq]; simp
    have ha3 : π₃ (.a ⟨luz x, hln⟩) = Sum.inl (.b ⟨luz x, hln⟩) := by rw [oddAfterPhase3_eq]; simp
    have h2 := ((blandMDP n hn).satisfiesBellman_policyValue hwu₃).agent_eq (.a ⟨luz x, hln⟩)
    rw [ht3, reward_travel, zero_add] at h1
    rw [ha3, reward_enter, oddAfterPhase2_b_luz_value_eq_of_agree hn hx1 hodd hwu₃ hab] at h2
    linarith
  rcases lt_or_gt_of_ne (fun h ↦ hi (Fin.ext h)) with hlt | hgt
  · have hval_lt : ∀ d : ℕ, ∀ j : Fin n, luz x - j.1 = d → j.1 < luz x →
        (blandMDP n hn).policyValue π₃ (Sum.inl (.a j)) =
          (2 : ℝ) ^ (luz x + 1) - (2 : ℝ) ^ (j.1 + 1) + 3 / 4 + B₀ := by
      intro d; induction d with
      | zero => intro j hj hjl; omega
      | succ d ih =>
        intro j hjd hjl
        have hba : π₃ (.a j) = Sum.inl (.b j) := by
          rw [oddAfterPhase3_eq, ite_eq_right (by simp),
            ite_eq_right (by simp [Fin.ext_iff]; omega),
            oddAfterPhase2_eq_canon_of_ne hx1 hodd (by simp) (by simp)]
          exact canonicalPolicy_a_enter (bitOf_of_lt_luz hjl)
        have hb_a := ((blandMDP n hn).satisfiesBellman_policyValue hwu₃).agent_eq (.a j)
        rw [hba, reward_enter] at hb_a
        by_cases hj_last : j.1 = luz x - 1
        · have hbb : π₃ (.b j) = Sum.inl (bNext j) := by
            rw [oddAfterPhase3_eq, ite_eq_right (by simp), ite_eq_right (by simp),
              show j = ⟨luz x - 1, by omega⟩ from Fin.ext hj_last]
            exact oddAfterPhase2_b_pred n hn x hx1 hodd
          have hb_b := ((blandMDP n hn).satisfiesBellman_policyValue hwu₃).agent_eq (.b j)
          rw [hbb, reward_stay, bNext_of_lt (by omega),
            show (⟨j.1 + 1, by omega⟩ : Fin n) = ⟨luz x, hln⟩ from Fin.ext (by dsimp; omega),
            oddAfterPhase2_b_luz_value_eq_of_agree hn hx1 hodd hwu₃ hab] at hb_b
          have hp2 : (2 : ℝ) ^ (luz x + 1) = 2 * (2 : ℝ) ^ (j.1 + 1) := by
            rw [← show j.1 + 1 = luz x by omega, pow_succ]; ring
          linarith
        · have hbb : π₃ (.b j) = Sum.inl (aNext j) := by
            rw [oddAfterPhase3_eq, ite_eq_right (by simp), ite_eq_right (by simp),
              oddAfterPhase2_eq_canon_of_ne hx1 hodd
                (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
            exact (odd_canon_prefix_vals hn hx1 hodd).2.2.2 j (by omega) |>.2
          have hb_b := ((blandMDP n hn).satisfiesBellman_policyValue hwu₃).agent_eq (.b j)
          rw [hbb, reward_leave, zero_add, aNext_of_lt (by omega)] at hb_b
          have hrec := ih ⟨j.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          have hp2 : (2 : ℝ) ^ (j.1 + 2) = 2 * (2 : ℝ) ^ (j.1 + 1) := by
            rw [show j.1 + 2 = (j.1 + 1) + 1 by omega, pow_succ]; ring
          dsimp at hrec; linarith
    rw [hval_lt (luz x - i.1) i rfl hlt, hvt₃]
    have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (i.1 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at hpow; linarith
  · have htr := policyValue_transfer_above_t hwu₃ hwu₂ (AboveLuz (luz x)) (fun h ↦ h) hab
      (fun _ hw hnt ↦ aboveLuz_step_of_phase2 hx1 hodd hw hnt) (w := .a i) hgt
    have hlt₂ := oddAfterPhase2_val_t_pos_lt_a_gt hn hx1 hodd i hgt
    by_cases hhit : ∃ k, (policyNext π₂)^[k] (.a i) = .t
    · classical let k := Nat.find hhit
      have hdiff := htr.2 k (Nat.find_spec hhit) fun r hr ↦ Nat.find_min hhit hr
      linarith
    · push Not at hhit
      have heq := htr.1 hhit
      have ht₂ := (oddAfterPhase2_val_spec hn hx1 hodd).2.2.2.1
      linarith

/-- Any weak unichain policy agreeing with `π_x` strictly above `v` assigns the canonical value
to every non-boarding vertex `w` strictly above `v`. -/
lemma policyValue_eq_canon_of_agree_gt_nonBoarding {n : ℕ} (hn : 1 ≤ n) {x : ℕ}
    (hx : x < 2 ^ n) (v : BlandVertex n) {τ : Policy (blandMDP n hn)}
    (hagree : ∀ z : BlandVertex n, blandVertexOrder n v < blandVertexOrder n z →
      τ z = canonicalPolicy n hn x hx z)
    {w : BlandVertex n} (hw_gt : blandVertexOrder n v < blandVertexOrder n w)
    (hnb : w ≠ .t ∧ ∀ i : Fin n, w = .a i →
      canonicalPolicy n hn x hx (.a i) ≠ Sum.inl .t)
    (hτ : (blandMDP n hn).IsWeakUnichain τ) :
    (blandMDP n hn).policyValue τ (Sum.inl w) =
      (blandMDP n hn).policyValue (canonicalPolicy n hn x hx) (Sum.inl w) := by
  let π := canonicalPolicy n hn x hx
  have hwu := canonicalPolicy_isWeakUnichain n hn x hx
  obtain ⟨t, ht⟩ := bland_reaches_s_of_wu hwu w
  have hbτ := (blandMDP n hn).satisfiesBellman_policyValue hτ
  have hbπ := (blandMDP n hn).satisfiesBellman_policyValue hwu
  have hspec := canonicalPolicy_nonBoarding_above_not_reaches_t hn hx v hagree hw_gt hnb
  have hval : ∀ r ≤ t,
      (blandMDP n hn).policyValue τ (Sum.inl ((policyNext π)^[t - r] w)) =
        (blandMDP n hn).policyValue π (Sum.inl ((policyNext π)^[t - r] w)) := by
    intro r hr
    induction r with
    | zero =>
      rw [Nat.sub_zero, ht]
      simp [isSink_blandMDP n hn]
    | succ r ih =>
      have hk : t - (r + 1) < t := by omega
      let z := (policyNext π)^[t - (r + 1)] w
      have hz_eq : (policyNext π)^[t - r] w = policyNext π z := by
        rw [show t - r = (t - (r + 1)) + 1 by omega, Function.iterate_succ_apply']
      have hz_gt : blandVertexOrder n v < blandVertexOrder n z := by
        have h1 := (hspec (t - (r + 1))).2.1
        rwa [(hspec (t - (r + 1))).1] at h1
      have h1 := hbτ.agent_eq z
      have h2 := hbπ.agent_eq z
      rw [hagree z hz_gt] at h1
      rw [← sum_inl_policyNext π z] at h1 h2
      rw [h1, h2, ← hz_eq, ih (by omega)]
  simpa using hval t le_rfl

private noncomputable def prefixSuperharmonic {n : ℕ} {hn : 1 ≤ n}
    (π_ref : Policy (blandMDP n hn)) (m : ℕ) (C : ℝ) (w : BlandVertex n) : ℝ :=
  match w with
  | .t => C
  | .a j =>
    if j.1 < m then C + 2 - (2 : ℝ) ^ (j.1 + 1) else abovePotential π_ref C (.a j)
  | .b j =>
    if j.1 < m then C + 2 - (2 : ℝ) ^ (j.1 + 2) else abovePotential π_ref C (.b j)
  | .d => abovePotential π_ref C .d
  | .s => abovePotential π_ref C .s

private lemma prefixSuperharmonic_eq_abovePotential_of_ge {n : ℕ} {hn : 1 ≤ n}
    (π_ref : Policy (blandMDP n hn)) {m : ℕ} (hm : m < n) (C : ℝ) {w : BlandVertex n}
    (hw : blandVertexOrder n (.a ⟨m, hm⟩) ≤ blandVertexOrder n w) :
    prefixSuperharmonic π_ref m C w = abovePotential π_ref C w := by
  cases w with
  | t => simp only [blandVertexOrder_a, blandVertexOrder_t] at hw; omega
  | a j =>
    simp only [blandVertexOrder_a] at hw
    simp [prefixSuperharmonic, show ¬ j.1 < m by omega]
  | b j =>
    simp only [blandVertexOrder_a, blandVertexOrder_b] at hw
    simp [prefixSuperharmonic, show ¬ j.1 < m by omega]
  | d => rfl
  | s => rfl

/-- Superharmonic upper bound on `Val_τ(t)` when `τ` agrees with weak unichain `π_ref` on
`{w | blandVertexOrder n (.a ⟨m, hm⟩) ≤ blandVertexOrder n w}`. -/
lemma policyValue_t_le_of_prefix_superharmonic {n : ℕ} {hn : 1 ≤ n}
    (π_ref : Policy (blandMDP n hn)) (hπ_ref : (blandMDP n hn).IsWeakUnichain π_ref)
    {τ : Policy (blandMDP n hn)} (hτ : (blandMDP n hn).IsWeakUnichain τ)
    (m : ℕ) (hm : m < n) (C : ℝ)
    (hagree : ∀ w : BlandVertex n,
      blandVertexOrder n (.a ⟨m, hm⟩) ≤ blandVertexOrder n w → τ w = π_ref w)
    (h_ai_le : ∀ j : Fin n, m ≤ j.1 → abovePotential π_ref C (.a j) ≤ C)
    (ha_m : 0 < m → abovePotential π_ref C (.a ⟨m, hm⟩) ≤ C + 2 - (2 : ℝ) ^ (m + 1))
    (hb_m : 0 < m → 3 / 4 + abovePotential π_ref C (.b ⟨m, hm⟩) ≤ C + 2 - (2 : ℝ) ^ (m + 1)) :
    (blandMDP n hn).policyValue τ (Sum.inl .t) ≤ C := by
  let M := prefixSuperharmonic π_ref m C
  have hMs : M .s = 0 := by simp [M, prefixSuperharmonic, abovePotential_s]
  have hsup : ∀ w : BlandVertex n,
      (blandMDP n hn).reward w (τ w) + M (policyNext τ w) ≤ M w := by
    intro w
    cases w with
    | t =>
      obtain ⟨j, hj⟩ := (mem_agentEdges_t_iff (τ .t)).mp (τ.mem_agentEdges .t)
      have hnxt := policyNext_eq_of_eq_inl hj
      rw [hj, reward_travel, zero_add, hnxt]
      simp only [M, prefixSuperharmonic]
      split_ifs with hjm
      · have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (j.1 + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        norm_num at h2; linarith
      · exact h_ai_le j (Nat.le_of_not_lt hjm)
    | a j =>
      by_cases hjm : j.1 < m
      · have hm_pos : 0 < m := by omega
        have hMw : M (.a j) = C + 2 - (2 : ℝ) ^ (j.1 + 1) := by
          simp [M, prefixSuperharmonic, hjm]
        rw [hMw]
        rcases (mem_agentEdges_a_iff j (τ (.a j))).mp (τ.mem_agentEdges (.a j)) with h | h | h
        · have hnxt := policyNext_eq_of_eq_inl h
          rw [h, reward_enter, hnxt]
          simp only [M, prefixSuperharmonic, hjm, ↓reduceIte]
          have hp2 : (2 : ℝ) ^ (j.1 + 2) = 2 * (2 : ℝ) ^ (j.1 + 1) := by
            rw [show j.1 + 2 = (j.1 + 1) + 1 by omega, pow_succ]; ring
          linarith
        · have hnxt := policyNext_eq_of_eq_inl h
          rw [h, reward_skip, zero_add, hnxt, aNext_of_lt (by omega)]
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (j.1 + 1) := by positivity
          have hp2 : (2 : ℝ) ^ (j.1 + 2) = 2 * (2 : ℝ) ^ (j.1 + 1) := by
            rw [show j.1 + 2 = (j.1 + 1) + 1 by omega, pow_succ]; ring
          by_cases hlt : j.1 + 1 < m
          · simp only [M, prefixSuperharmonic, hlt, ↓reduceIte]; linarith
          · have hjeq : (⟨j.1 + 1, by omega⟩ : Fin n) = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
            rw [hjeq]
            simp only [M, prefixSuperharmonic, lt_irrefl, ↓reduceIte]
            have := ha_m hm_pos
            have hm_eq : m + 1 = j.1 + 2 := by omega
            rw [hm_eq] at this; linarith
        · have hnxt := policyNext_eq_of_eq_inl h
          rw [h, reward_board, hnxt]
          simp only [M, prefixSuperharmonic]; linarith
      · have hge : blandVertexOrder n (.a ⟨m, hm⟩) ≤ blandVertexOrder n (.a j) := by
          simp only [blandVertexOrder_a]; omega
        have hag := hagree (.a j) hge
        have hnxt := policyNext_eq_of_eq_inl (hag.trans (sum_inl_policyNext π_ref _).symm)
        have hnxt_eq : M (policyNext π_ref (.a j)) =
            abovePotential π_ref C (policyNext π_ref (.a j)) := by
          have hmem := π_ref.mem_agentEdges (.a j)
          rw [← sum_inl_policyNext π_ref (.a j)] at hmem
          rcases (mem_agentEdges_a_iff j _).mp hmem with h | h | h
          · rw [Sum.inl.inj h]; exact prefixSuperharmonic_eq_abovePotential_of_ge π_ref hm C
              (by simp only [blandVertexOrder_a, blandVertexOrder_b]; omega)
          · rw [Sum.inl.inj h, aNext_def]; split_ifs
            · exact prefixSuperharmonic_eq_abovePotential_of_ge π_ref hm C
                (by simp only [blandVertexOrder_a]; omega)
            · rfl
          · rw [Sum.inl.inj h]; exact (abovePotential_t π_ref C).symm
        rw [hag, hnxt, hnxt_eq]
        dsimp only [M]
        rw [prefixSuperharmonic_eq_abovePotential_of_ge π_ref hm C hge,
          abovePotential_bellman_eq hπ_ref C (by simp)]
    | b j =>
      by_cases hjm : j.1 < m
      · have hm_pos : 0 < m := by omega
        have hMw : M (.b j) = C + 2 - (2 : ℝ) ^ (j.1 + 2) := by
          simp [M, prefixSuperharmonic, hjm]
        rw [hMw]
        rcases (mem_agentEdges_b_iff j (τ (.b j))).mp (τ.mem_agentEdges (.b j)) with h | h
        · have hnxt := policyNext_eq_of_eq_inl h
          rw [h, reward_stay, hnxt, bNext_of_lt (by omega)]
          have hp2 : (2 : ℝ) ^ (j.1 + 2) ≥ (4 : ℝ) := by
            have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 2 ≤ j.1 + 2 by omega)
            norm_num at this; exact this
          have hp3 : (2 : ℝ) ^ (j.1 + 3) = 2 * (2 : ℝ) ^ (j.1 + 2) := by
            rw [show j.1 + 3 = (j.1 + 2) + 1 by omega, pow_succ]; ring
          by_cases hlt : j.1 + 1 < m
          · simp only [M, prefixSuperharmonic, hlt, ↓reduceIte]; linarith
          · have hjeq : (⟨j.1 + 1, by omega⟩ : Fin n) = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
            rw [hjeq]
            simp only [M, prefixSuperharmonic, lt_irrefl, ↓reduceIte]
            have := hb_m hm_pos
            have hm_eq : m + 1 = j.1 + 2 := by omega
            rw [hm_eq] at this; linarith
        · have hnxt := policyNext_eq_of_eq_inl h
          rw [h, reward_leave, zero_add, hnxt, aNext_of_lt (by omega)]
          by_cases hlt : j.1 + 1 < m
          · simp only [M, prefixSuperharmonic, hlt, ↓reduceIte]; linarith
          · have hjeq : (⟨j.1 + 1, by omega⟩ : Fin n) = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
            rw [hjeq]
            simp only [M, prefixSuperharmonic, lt_irrefl, ↓reduceIte]
            have := ha_m hm_pos
            have hm_eq : m + 1 = j.1 + 2 := by omega
            rw [hm_eq] at this; linarith
      · have hge : blandVertexOrder n (.a ⟨m, hm⟩) ≤ blandVertexOrder n (.b j) := by
          simp only [blandVertexOrder_a, blandVertexOrder_b]; omega
        have hag := hagree (.b j) hge
        have hnxt := policyNext_eq_of_eq_inl (hag.trans (sum_inl_policyNext π_ref _).symm)
        have hnxt_eq : M (policyNext π_ref (.b j)) =
            abovePotential π_ref C (policyNext π_ref (.b j)) := by
          have hmem := π_ref.mem_agentEdges (.b j)
          rw [← sum_inl_policyNext π_ref (.b j)] at hmem
          rcases (mem_agentEdges_b_iff j _).mp hmem with h | h
          · rw [Sum.inl.inj h, bNext_def]; split_ifs
            · exact prefixSuperharmonic_eq_abovePotential_of_ge π_ref hm C
                (by simp only [blandVertexOrder_a, blandVertexOrder_b]; omega)
            · rfl
          · rw [Sum.inl.inj h, aNext_def]; split_ifs
            · exact prefixSuperharmonic_eq_abovePotential_of_ge π_ref hm C
                (by simp only [blandVertexOrder_a]; omega)
            · rfl
        rw [hag, hnxt, hnxt_eq]
        dsimp only [M]
        rw [prefixSuperharmonic_eq_abovePotential_of_ge π_ref hm C hge,
          abovePotential_bellman_eq hπ_ref C (by simp)]
    | d =>
      have hge : blandVertexOrder n (.a ⟨m, hm⟩) ≤ blandVertexOrder n .d := by
        simp only [blandVertexOrder_a, blandVertexOrder_d]; omega
      have hag := hagree .d hge
      have hnxt := policyNext_eq_of_eq_inl (hag.trans (sum_inl_policyNext π_ref _).symm)
      have hds : policyNext π_ref .d = .s :=
        policyNext_eq_of_eq_inl ((mem_agentEdges_d_iff _).mp (π_ref.mem_agentEdges .d))
      have hMs' : M .s = abovePotential π_ref C .s := rfl
      rw [hag, hnxt, hds, hMs']
      dsimp only [M]
      rw [prefixSuperharmonic_eq_abovePotential_of_ge π_ref hm C hge,
        ← hds, abovePotential_bellman_eq hπ_ref C (by simp)]
    | s =>
      have hge : blandVertexOrder n (.a ⟨m, hm⟩) ≤ blandVertexOrder n .s := by
        simp only [blandVertexOrder_a, blandVertexOrder_s]; omega
      have hag := hagree .s hge
      have hnxt := policyNext_eq_of_eq_inl (hag.trans (sum_inl_policyNext π_ref _).symm)
      have hss : policyNext π_ref .s = .s :=
        policyNext_eq_of_eq_inl (π_ref.apply_sink (isSink_blandMDP n hn))
      have hnxt_eq : M (policyNext π_ref .s) = abovePotential π_ref C (policyNext π_ref .s) := by
        rw [hss]; rfl
      have hMs' : M .s = abovePotential π_ref C .s := rfl
      rw [hag, hnxt, hnxt_eq, hMs', abovePotential_bellman_eq hπ_ref C (by simp)]
  have hbound := policyValue_le_of_superharmonic hτ M hMs hsup .t
  simpa [M, prefixSuperharmonic] using hbound

/-- Any policy agreeing with `oddAfterPhase2` on `AboveLuz (luz x)` never reaches `.t` from
`.b (luz x)`. -/
lemma not_reaches_t_of_agree_aboveLuz {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) {σ : Policy (blandMDP n hn)}
    (hag : ∀ w : BlandVertex n, AboveLuz (luz x) w →
      σ w = oddAfterPhase2 n hn x hx1 hodd w) :
    ∀ k : ℕ, (policyNext σ)^[k]
      (.b ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩) ≠ .t := by
  classical
  have hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
  let π₂ := oddAfterPhase2 n hn x hx1 hodd
  intro _ hex
  have hex' : ∃ k, (policyNext σ)^[k] (.b ⟨luz x, hln⟩) = .t := ⟨_, hex⟩
  let k := Nat.find hex'
  have hkt : (policyNext σ)^[k] (.b ⟨luz x, hln⟩) = .t := Nat.find_spec hex'
  have hkmin : ∀ r < k, (policyNext σ)^[r] (.b ⟨luz x, hln⟩) ≠ .t :=
    fun r hr ↦ Nat.find_min hex' hr
  have hrun : ∀ r ≤ k, (policyNext σ)^[r] (.b ⟨luz x, hln⟩) =
      (policyNext π₂)^[r] (.b ⟨luz x, hln⟩) ∧
      (r < k → AboveLuz (luz x) ((policyNext π₂)^[r] (.b ⟨luz x, hln⟩))) := by
    intro r hr; induction r with
    | zero => exact ⟨rfl, fun _ ↦ le_rfl⟩
    | succ r ihr =>
      obtain ⟨heq, hab⟩ := ihr (by omega)
      have hab_r := hab hr
      have hstep : policyNext σ ((policyNext σ)^[r] (.b ⟨luz x, hln⟩)) =
          policyNext π₂ ((policyNext π₂)^[r] (.b ⟨luz x, hln⟩)) := by
        rw [heq]; exact policyNext_eq_of_eq_inl (by rw [sum_inl_policyNext]; exact hag _ hab_r)
      refine ⟨by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep],
        fun hr1 ↦ ?_⟩
      rw [Function.iterate_succ_apply']
      refine aboveLuz_step_of_phase2 hx1 hodd hab_r ?_
      have hnt := hkmin (r + 1) hr1
      rw [Function.iterate_succ_apply', hstep] at hnt; exact hnt
  have heq : (policyNext π₂)^[k] (.b ⟨luz x, hln⟩) = .t := (hrun k le_rfl).1.symm.trans hkt
  exact oddAfterPhase2_b_luz_not_reaches_t hn hx1 hodd k heq

/-- Value equations for `.b (luz x)` and `.a (luz x)` under any weak unichain policy agreeing
with `oddAfterPhase2` on `AboveLuz (luz x)` and setting `σ (.a (luz x)) = Sum.inl (.b (luz x))`
(without needing `σ .t`). -/
lemma oddPhase_a_luz_value_eq_of_agree {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) {σ : Policy (blandMDP n hn)} (hσ : (blandMDP n hn).IsWeakUnichain σ)
    (hag : ∀ w : BlandVertex n, AboveLuz (luz x) w →
      σ w = oddAfterPhase2 n hn x hx1 hodd w)
    (ha_eq : σ (.a ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩) =
      Sum.inl (.b ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩)) :
    let hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
    let π₂ := oddAfterPhase2 n hn x hx1 hodd
    let B₀ := (blandMDP n hn).policyValue π₂ (Sum.inl (.b ⟨luz x, hln⟩))
    (blandMDP n hn).policyValue σ (Sum.inl (.b ⟨luz x, hln⟩)) = B₀ ∧
      (blandMDP n hn).policyValue σ (Sum.inl (.a ⟨luz x, hln⟩)) =
        (2 : ℝ) ^ (luz x + 1) + B₀ := by
  intro hln π₂ B₀
  have hvb := oddAfterPhase2_b_luz_value_eq_of_agree hn hx1 hodd hσ hag
  have hb_σ := (blandMDP n hn).satisfiesBellman_policyValue hσ
  have hva := hb_σ.agent_eq (.a ⟨luz x, hln⟩)
  rw [ha_eq, reward_enter, hvb] at hva
  exact ⟨hvb, hva⟩

/-- Full above-threshold values (including `Val_σ(t)` and `Val_σ(a_i) ≤ Val_σ(t)` for
`luz x < i.1`) when `σ` also routes `.t` to `.a (luz x)`. -/
lemma oddPhase_above_values_of_agree {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) {σ : Policy (blandMDP n hn)} (hσ : (blandMDP n hn).IsWeakUnichain σ)
    (hag : ∀ w : BlandVertex n, AboveLuz (luz x) w →
      σ w = oddAfterPhase2 n hn x hx1 hodd w)
    (ha_eq : σ (.a ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩) =
      Sum.inl (.b ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩))
    (ht_eq : σ .t = Sum.inl (.a ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩)) :
    let hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
    let π₂ := oddAfterPhase2 n hn x hx1 hodd
    let B₀ := (blandMDP n hn).policyValue π₂ (Sum.inl (.b ⟨luz x, hln⟩))
    (blandMDP n hn).policyValue σ (Sum.inl (.b ⟨luz x, hln⟩)) = B₀ ∧
      (blandMDP n hn).policyValue σ (Sum.inl (.a ⟨luz x, hln⟩)) = (2 : ℝ) ^ (luz x + 1) + B₀ ∧
      (blandMDP n hn).policyValue σ (Sum.inl .t) = (2 : ℝ) ^ (luz x + 1) + B₀ ∧
      (∀ i : Fin n, luz x < i.1 →
        (blandMDP n hn).policyValue σ (Sum.inl (.a i)) ≤
          (blandMDP n hn).policyValue σ (Sum.inl .t)) := by
  intro hln π₂ B₀
  have hwu₂ := oddAfterPhase2_isWeakUnichain hn hx1 hodd
  have hgt_le := (oddAfterPhase2_val_spec hn hx1 hodd).2.2.2.2.2.2.1
  obtain ⟨hvb, hva⟩ := oddPhase_a_luz_value_eq_of_agree hn hx1 hodd hσ hag ha_eq
  have hb_σ := (blandMDP n hn).satisfiesBellman_policyValue hσ
  have hvt := hb_σ.agent_eq .t
  rw [ht_eq, reward_travel, zero_add, hva] at hvt
  refine ⟨hvb, hva, hvt, fun i hi ↦ ?_⟩
  have htr := policyValue_transfer_above_t hσ hwu₂ (AboveLuz (luz x)) (fun h ↦ h) hag
    (fun _ hw hnt ↦ aboveLuz_step_of_phase2 hx1 hodd hw hnt) (w := .a i) hi
  by_cases hhit : ∃ k, (policyNext π₂)^[k] (.a i) = .t
  · classical let k := Nat.find hhit
    have hdiff := htr.2 k (Nat.find_spec hhit) fun r hr ↦ Nat.find_min hhit hr
    linarith [hgt_le i hi]
  · push Not at hhit
    have heq := htr.1 hhit
    have ht₂ := (oddAfterPhase2_val_spec hn hx1 hodd).2.2.2.1
    linarith [hgt_le i hi, ht₂]

end StabilityHelpers

end Papers.arxiv_2309_14034
