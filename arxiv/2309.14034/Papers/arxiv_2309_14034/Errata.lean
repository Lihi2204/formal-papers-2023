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

public import Papers.arxiv_2309_14034.ErrataGadgets

/-!
# Polynomial-Length Counterexample to the Literal Statement of Lemma `pr conditions`

This module formalizes an explicit `9 * n - 3`-switch PolicyIteration execution (`errataTrace`)
and total deterministic pivot rule (`errataStep`) on `dantzigMDP` (`n ≥ 2`, any transition
probabilities `p v ∈ (0, 1]`) satisfying the literal wording of conditions `(a)` and `(b)` of
Lemma `pr conditions` (`main_arXiv.tex`, lines 1747–1754 of
`arXiv:2309.14034v1`) while reaching the optimal policy `twinPolicy (optBlandPolicy)` in linear
length `9 * n - 3` (`15` switches at `n = 2`).

## Main declarations

* `SatisfiesLiteralPRConditions`, `satisfiesLiteralPRConditions_def`.
* `errataTrace`, `errataTrace_length`, `errataTrace_head`, `errataTrace_getLast`,
  `errataStep`, `errataStep_def`, `errataStep_isPIStep`, `errataStep_total`, `errataTrace_isPIRun`.
* `errataTrace_satisfiesLiteralPRConditions`, `exists_literalPRConditions_counterexample`,
  `errataTrace_counterexample_n2`.

## Source correspondence

* `main_arXiv.tex`: Lemma `\label{pr conditions}` (lines
  1747–1772 of `arXiv:2309.14034v1`).

## Formalization Notes

The literal wording of Lemma `\label{pr conditions}` omits the condition that `(a)` also governs
quasi-twin policies (where `(x_{v, \pi(v)}, v)` cleanups may still be pending) and that no vertex
`v` is re-switched while an older `(x_{v, \cdot}, v)` cleanup remains pending. Consequently, for
every `n ≥ 2` and valid `p`, `errataTrace` satisfies both literal `(a)` and `(b)` in `9 * n - 3`
switches (`< 3 * (2 ^ n - 1)` for `n ≥ 5`, `< 2 ^ n - 1` for `n ≥ 6`, `15` switches at `n = 2`).
-/

public section

namespace Papers.arxiv_2309_14034

open Filter Set
open scoped BigOperators Matrix

/-! ### Part 1: Literal PR Conditions (Lemma `pr conditions`, `main_arXiv.tex:1747-1752`) -/

section LiteralConditions

/-- Literal wording of conditions `(a)` and `(b)` of Lemma `pr conditions`
(`main_arXiv.tex:1748-1752`) for a PolicyIteration trace `trace` on
`dantzigMDP n (Nat.le_of_succ_le hn) p hp` paired with a Bland trace `blandTrace` on `blandMDP`. -/
def SatisfiesLiteralPRConditions (n : ℕ) (hn : 2 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1)
    (blandTrace : List (Policy (blandMDP n (Nat.le_of_succ_le hn))))
    (trace : List (Policy (dantzigMDP n (Nat.le_of_succ_le hn) p hp))) : Prop :=
  (∀ (j : ℕ) (hj : j + 1 < blandTrace.length)
      (e : BlandNonSinkEdge n (Nat.le_of_succ_le hn)),
    (blandMDP n (Nat.le_of_succ_le hn)).IsBlandStep (blandOrder n _)
      blandTrace[j] blandTrace[j + 1] →
    blandTrace[j + 1] = (blandMDP n _).applySwitch blandTrace[j] e.src
      (Sum.inl e.dst) e.mem_agentEdges_src_dst →
    (blandMDP n _).IsImprovingSwitch blandTrace[j] e.src (Sum.inl e.dst) →
    ∀ (i : ℕ) (hi : i < trace.length),
      (trace)[i] = twinPolicy (p := p) (hp := hp) blandTrace[j] →
      ∃ (_ : i + 2 < trace.length),
        (trace)[i + 1] = (dantzigMDP n _ p hp).applySwitch (trace)[i]
          (.x e) (Sum.inr e) (xToY_mem_agentEdges e) ∧
        (trace)[i + 2] = (dantzigMDP n _ p hp).applySwitch (trace)[i + 1]
          (.base e.src) (Sum.inl (.x e)) (baseToX_mem_agentEdges e)) ∧
  (∀ (i : ℕ) (hi : i + 1 < trace.length) (e_u : BlandNonSinkEdge n (Nat.le_of_succ_le hn)),
    (trace)[i + 1] = (dantzigMDP n _ p hp).applySwitch (trace)[i]
      (.x e_u) (Sum.inr e_u) (xToY_mem_agentEdges e_u) →
    (dantzigMDP n _ p hp).IsImprovingSwitch (trace)[i] (.x e_u) (Sum.inr e_u) →
    ∀ (e_v : BlandNonSinkEdge n (Nat.le_of_succ_le hn)),
      (dantzigMDP n _ p hp).IsImprovingSwitch (trace)[i]
        (.x e_v) (Sum.inl (.base e_v.src)) →
      blandVertexOrder n e_u.src ≤ blandVertexOrder n e_v.src)

/-- Definitional equality for `SatisfiesLiteralPRConditions`. -/
theorem satisfiesLiteralPRConditions_def (n : ℕ) (hn : 2 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1)
    (blandTrace : List (Policy (blandMDP n (Nat.le_of_succ_le hn))))
    (trace : List (Policy (dantzigMDP n (Nat.le_of_succ_le hn) p hp))) :
    SatisfiesLiteralPRConditions n hn p hp blandTrace trace =
      ((∀ (j : ℕ) (hj : j + 1 < blandTrace.length)
          (e : BlandNonSinkEdge n (Nat.le_of_succ_le hn)),
        (blandMDP n (Nat.le_of_succ_le hn)).IsBlandStep (blandOrder n _)
          blandTrace[j] blandTrace[j + 1] →
        blandTrace[j + 1] = (blandMDP n _).applySwitch blandTrace[j] e.src
          (Sum.inl e.dst) e.mem_agentEdges_src_dst →
        (blandMDP n _).IsImprovingSwitch blandTrace[j] e.src (Sum.inl e.dst) →
        ∀ (i : ℕ) (hi : i < trace.length),
          (trace)[i] = twinPolicy (p := p) (hp := hp) blandTrace[j] →
          ∃ (_ : i + 2 < trace.length),
            (trace)[i + 1] = (dantzigMDP n _ p hp).applySwitch (trace)[i]
              (.x e) (Sum.inr e) (xToY_mem_agentEdges e) ∧
            (trace)[i + 2] = (dantzigMDP n _ p hp).applySwitch (trace)[i + 1]
              (.base e.src) (Sum.inl (.x e)) (baseToX_mem_agentEdges e)) ∧
      (∀ (i : ℕ) (hi : i + 1 < trace.length) (e_u : BlandNonSinkEdge n (Nat.le_of_succ_le hn)),
        (trace)[i + 1] = (dantzigMDP n _ p hp).applySwitch (trace)[i]
          (.x e_u) (Sum.inr e_u) (xToY_mem_agentEdges e_u) →
        (dantzigMDP n _ p hp).IsImprovingSwitch (trace)[i] (.x e_u) (Sum.inr e_u) →
        ∀ (e_v : BlandNonSinkEdge n (Nat.le_of_succ_le hn)),
          (dantzigMDP n _ p hp).IsImprovingSwitch (trace)[i]
            (.x e_v) (Sum.inl (.base e_v.src)) →
          blandVertexOrder n e_u.src ≤ blandVertexOrder n e_v.src)) := by rfl

end LiteralConditions

/-! ### Part 2: 9-Step Gadget, `errataTrace`, and `errataStep` -/

section DantzigGadget

private noncomputable def threeStepPolicies {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1}
    (π : Policy (blandMDP n hn)) (e : BlandNonSinkEdge n hn) :
    List (Policy (dantzigMDP n hn p hp)) :=
  let G := dantzigMDP n hn p hp; let p0 := twinPolicy (p := p) (hp := hp) π
  let p1 := G.applySwitch p0 (.x e) (Sum.inr e) (xToY_mem_agentEdges e)
  [p0, p1, G.applySwitch p1 (.base e.src) (Sum.inl (.x e)) (baseToX_mem_agentEdges e)]

private noncomputable def gadgetP5 (n : ℕ) (hn : 2 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    Policy (dantzigMDP n (Nat.le_of_succ_le hn) p hp) :=
  let hn1 := Nat.le_of_succ_le hn; let G := dantzigMDP n hn1 p hp; let e := enterNSE hn1 ⟨k, hkn⟩
  let p3 := twinPolicy (p := p) (hp := hp) (sigmaPolicy n k hn1 hk1 hkn)
  G.applySwitch (G.applySwitch p3 (.x e) (Sum.inr e) (xToY_mem_agentEdges e))
    (.base e.src) (Sum.inl (.x e)) (baseToX_mem_agentEdges e)

private noncomputable def gadgetP6 (n : ℕ) (hn : 2 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    Policy (dantzigMDP n (Nat.le_of_succ_le hn) p hp) :=
  let e := leaveNSE (Nat.le_of_succ_le hn) ⟨k - 1, by omega⟩
  (dantzigMDP n _ p hp).applySwitch (gadgetP5 n hn p hp k hk1 hkn)
    (.x e) (Sum.inr e) (xToY_mem_agentEdges e)

private noncomputable def gadgetP7 (n : ℕ) (hn : 2 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    Policy (dantzigMDP n (Nat.le_of_succ_le hn) p hp) :=
  let e := leaveNSE (Nat.le_of_succ_le hn) ⟨k - 1, by omega⟩
  (dantzigMDP n _ p hp).applySwitch (gadgetP6 n hn p hp k hk1 hkn)
    (.base e.src) (Sum.inl (.x e)) (baseToX_mem_agentEdges e)

private noncomputable def gadgetP8 (n : ℕ) (hn : 2 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    Policy (dantzigMDP n (Nat.le_of_succ_le hn) p hp) :=
  let e := stayNSE (Nat.le_of_succ_le hn) ⟨k - 1, by omega⟩
  (dantzigMDP n _ p hp).applySwitch (gadgetP7 n hn p hp k hk1 hkn)
    (.x e) (Sum.inl (.base e.src)) (xToBase_mem_agentEdges e)

private lemma src_eq_of_active_eq {n : ℕ} {hn : 1 ≤ n} {π : Policy (blandMDP n hn)}
    {v : BlandVertex n} (hv : v ≠ .s) {e : BlandNonSinkEdge n hn} (h : activeNonSinkEdge π hv = e) :
    v = e.src := (activeNonSinkEdge_src π hv).symm.trans (congrArg BlandNonSinkEdge.src h)

private lemma dst_eq_of_active_eq {n : ℕ} {hn : 1 ≤ n} {π : Policy (blandMDP n hn)}
    {v : BlandVertex n} (hv : v ≠ .s) {e : BlandNonSinkEdge n hn} (h : activeNonSinkEdge π hv = e) :
    policyNext π v = e.dst :=
  (activeNonSinkEdge_dst π hv).symm.trans (congrArg BlandNonSinkEdge.dst h)

private lemma gadgetP9_eq_twin (n : ℕ) (hn : 2 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    let e_sk := skipNSE (Nat.le_of_succ_le hn) ⟨k, hkn⟩
    (dantzigMDP n (Nat.le_of_succ_le hn) p hp).applySwitch (gadgetP8 n hn p hp k hk1 hkn)
        (.x e_sk) (Sum.inl (.base e_sk.src)) (xToBase_mem_agentEdges e_sk) =
      twinPolicy (p := p) (hp := hp) (powTwoSubOnePolicy n (k + 1) _ hkn) := by
  let hn1 := Nat.le_of_succ_le hn; let σ_k := sigmaPolicy n k hn1 hk1 hkn
  let π_next := powTwoSubOnePolicy n (k + 1) hn1 hkn
  let e_sk := skipNSE hn1 ⟨k, hkn⟩; let e_st := stayNSE hn1 ⟨k - 1, by omega⟩
  let e_lv := leaveNSE hn1 ⟨k - 1, by omega⟩; let e_en := enterNSE hn1 ⟨k, hkn⟩
  have hpi_b : powTwoSubOnePolicy n (k + 1) hn1 hkn (.b ⟨k - 1, by omega⟩) =
      Sum.inl (aNext ⟨k - 1, by omega⟩) := powTwoSubOnePolicy_b (by omega) hkn _
  have hpi_a : powTwoSubOnePolicy n (k + 1) hn1 hkn (.a ⟨k, hkn⟩) = Sum.inl (.b ⟨k, hkn⟩) := by
    simp [powTwoSubOnePolicy_a (by omega) hkn]
  have hsig : ∀ v, v ≠ .b ⟨k - 1, by omega⟩ → v ≠ .a ⟨k, hkn⟩ →
      powTwoSubOnePolicy n (k + 1) hn1 hkn v = sigmaPolicy n k hn1 hk1 hkn v := by
    intro v hvb hva; cases v with
    | t => simp [sigmaPolicy_apply, powTwoSubOnePolicy_t (by omega) hkn,
        powTwoSubOnePolicy_t hk1 hkn.le]
    | a i =>
      have hne : i.1 ≠ k := fun h ↦ hva (congrArg BlandVertex.a (Fin.ext h))
      simp only [powTwoSubOnePolicy_a (by omega) hkn i, sigmaPolicy_apply,
        reduceCtorEq, ↓reduceIte, powTwoSubOnePolicy_a hk1 hkn.le i]
      by_cases h1 : i.1 < k <;> simp [h1, show i.1 < k + 1 ↔ i.1 < k by omega]
    | b i =>
      have hne : i ≠ ⟨k - 1, by omega⟩ := fun h ↦ hvb (congrArg BlandVertex.b h)
      simp [powTwoSubOnePolicy_b (by omega) hkn i, sigmaPolicy_apply, hne,
        powTwoSubOnePolicy_b hk1 hkn.le i]
    | d | s => simp [sigmaPolicy_apply]
  ext u; cases u with
  | base v =>
    by_cases hvs : v = .s
    · subst hvs; simp [gadgetP8, gadgetP7, gadgetP6, gadgetP5]
    · rw [twinPolicy_base_ne π_next hvs]; by_cases hvb : v = .b ⟨k - 1, by omega⟩
      · subst hvb
        rw [(activeNonSinkEdge_eq_iff π_next hvs e_lv).mpr ⟨by simp [e_lv],
          by simp only [e_lv, leaveNSE_dst]; exact hpi_b⟩]
        simp [gadgetP8, gadgetP7]; rfl
      · by_cases hva : v = .a ⟨k, hkn⟩
        · subst hva
          rw [(activeNonSinkEdge_eq_iff π_next hvs e_en).mpr ⟨by simp [e_en],
            by simp only [e_en, enterNSE_dst]; exact hpi_a⟩]
          simp [gadgetP8, gadgetP7, gadgetP6, gadgetP5, hvb]; rfl
        · have ha : activeNonSinkEdge π_next hvs = activeNonSinkEdge σ_k hvs :=
            (activeNonSinkEdge_eq_iff π_next hvs _).mpr ⟨activeNonSinkEdge_src σ_k hvs, by
              rw [hsig v hvb hva, activeNonSinkEdge_dst σ_k hvs, sum_inl_policyNext]⟩
          rw [ha, ← twinPolicy_base_ne (p := p) (hp := hp) σ_k hvs]
          simp [gadgetP8, gadgetP7, gadgetP6, gadgetP5, hvb, hva]; rfl
  | x e =>
    simp only [gadgetP8, gadgetP7, gadgetP6, gadgetP5, MDP.applySwitch_apply, reduceCtorEq,
      ↓reduceIte]
    split_ifs with h1 h2 h3 h4
    · obtain rfl : e = e_sk := DantzigAgentVertex.x.inj h1; rw [twinPolicy_x]
      simp only [e_sk, skipNSE_src, skipNSE_dst, hpi_a]
      simp [(aNext_ne_b ⟨k, hkn⟩ ⟨k, hkn⟩).symm]
    · obtain rfl : e = e_st := DantzigAgentVertex.x.inj h2; rw [twinPolicy_x]
      simp only [e_st, stayNSE_src, stayNSE_dst, hpi_b]; simp
    · obtain rfl : e = e_lv := DantzigAgentVertex.x.inj h3; rw [twinPolicy_x]
      simp only [e_lv, leaveNSE_src, leaveNSE_dst, hpi_b]; simp
    · obtain rfl : e = e_en := DantzigAgentVertex.x.inj h4; rw [twinPolicy_x]
      simp only [e_en, enterNSE_src, enterNSE_dst, hpi_a]; simp
    · rw [twinPolicy_x, twinPolicy_x]
      have hne1 : e ≠ e_sk := mt (congrArg DantzigAgentVertex.x) h1
      have hne2 : e ≠ e_st := mt (congrArg DantzigAgentVertex.x) h2
      have hne3 : e ≠ e_lv := mt (congrArg DantzigAgentVertex.x) h3
      have hne4 : e ≠ e_en := mt (congrArg DantzigAgentVertex.x) h4
      by_cases hsb : e.src = .b ⟨k - 1, by omega⟩
      · have hm := e.mem_agentEdges_src_dst; rw [hsb] at hm
        rcases (mem_agentEdges_b_iff _ _).mp hm with h | h <;>
          [exact absurd ((BlandNonSinkEdge.eq_iff _ _).mpr ⟨by simp [e_st, hsb],
             by simp [e_st, Sum.inl.inj h]⟩) hne2;
           exact absurd ((BlandNonSinkEdge.eq_iff _ _).mpr ⟨by simp [e_lv, hsb],
             by simp [e_lv, Sum.inl.inj h]⟩) hne3]
      · by_cases hsa : e.src = .a ⟨k, hkn⟩
        · have hm := e.mem_agentEdges_src_dst; rw [hsa] at hm
          rcases (mem_agentEdges_a_iff _ _).mp hm with h | h | h
          · exact absurd ((BlandNonSinkEdge.eq_iff _ _).mpr ⟨by simp [e_en, hsa],
              by simp [e_en, Sum.inl.inj h]⟩) hne4
          · exact absurd ((BlandNonSinkEdge.eq_iff _ _).mpr ⟨by simp [e_sk, hsa],
              by simp [e_sk, Sum.inl.inj h]⟩) hne1
          · have hσ : sigmaPolicy n k hn1 hk1 hkn e.src = Sum.inl (aNext ⟨k, hkn⟩) := by
              rw [hsa]; simp [sigmaPolicy_apply, powTwoSubOnePolicy_a hk1 hkn.le]
            have hπ : powTwoSubOnePolicy n (k + 1) hn1 hkn e.src = Sum.inl (.b ⟨k, hkn⟩) := by
              rw [hsa]; exact hpi_a
            rw [Sum.inl.inj h, hσ, hπ]; simp
        · rw [hsig _ hsb hsa]
  | z e => simp [gadgetP8, gadgetP7, gadgetP6, gadgetP5]

private lemma projectsTo_gadgetP5678 {n : ℕ} {hn : 2 ≤ n} {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1} {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ProjectsTo (gadgetP5 n hn p hp k hk1 hkn) (sigmaPrimePolicy n k _ hk1 hkn) ∧
    ProjectsTo (gadgetP6 n hn p hp k hk1 hkn) (sigmaPrimePolicy n k _ hk1 hkn) ∧
    ProjectsTo (gadgetP7 n hn p hp k hk1 hkn) (powTwoSubOnePolicy n (k + 1) _ hkn) ∧
    ProjectsTo (gadgetP8 n hn p hp k hk1 hkn) (powTwoSubOnePolicy n (k + 1) _ hkn) := by
  let hn1 := Nat.le_of_succ_le hn; let σ_k := sigmaPolicy n k hn1 hk1 hkn
  let σ'_k := sigmaPrimePolicy n k hn1 hk1 hkn; let π_next := powTwoSubOnePolicy n (k + 1) hn1 hkn
  have hp5 : ProjectsTo (gadgetP5 n hn p hp k hk1 hkn) σ'_k := by
    rw [projectsTo_def]; intro v hv; by_cases hva : v = .a ⟨k, hkn⟩
    · subst hva; have ha : activeNonSinkEdge σ'_k hv = enterNSE hn1 ⟨k, hkn⟩ :=
        (activeNonSinkEdge_eq_iff σ'_k hv _).mpr
          ⟨by simp, by simp [σ'_k, sigmaPrimePolicy_apply]⟩
      rw [ha]; simp [gadgetP5]
    · have ha : activeNonSinkEdge σ'_k hv = activeNonSinkEdge σ_k hv :=
        (activeNonSinkEdge_eq_iff σ'_k hv _).mpr ⟨activeNonSinkEdge_src σ_k hv, by
          simp only [σ'_k, sigmaPrimePolicy_apply, hva, ↓reduceIte]
          rw [activeNonSinkEdge_dst σ_k hv, sum_inl_policyNext]⟩
      have hne : activeNonSinkEdge σ_k hv ≠ enterNSE hn1 ⟨k, hkn⟩ := fun h ↦
        hva (by simpa using src_eq_of_active_eq hv h)
      have hne' : DantzigAgentVertex.x (activeNonSinkEdge σ_k hv) ≠
          .x (enterNSE hn1 ⟨k, hkn⟩) := fun h ↦ hne (DantzigAgentVertex.x.inj h)
      rw [ha]; refine ⟨?_, ?_⟩
      · simp only [gadgetP5, MDP.applySwitch_apply, enterNSE_src, hva,
          DantzigAgentVertex.base.injEq, reduceCtorEq, ↓reduceIte]
        rw [twinPolicy_base_ne σ_k hv]
      · simp only [gadgetP5, MDP.applySwitch_apply, reduceCtorEq, ↓reduceIte, hne']
        exact twinPolicy_x_of_active
          (by rw [activeNonSinkEdge_src σ_k hv, activeNonSinkEdge_dst σ_k hv, sum_inl_policyNext])
  have hp6 : ProjectsTo (gadgetP6 n hn p hp k hk1 hkn) σ'_k := by
    refine projectsTo_applySwitch_x hp5 (xToY_mem_agentEdges _) fun v hv h ↦ ?_
    have hs : v = .b ⟨k - 1, by omega⟩ := by simpa using src_eq_of_active_eq hv h
    subst hs; have hact : σ'_k (.b ⟨k - 1, by omega⟩) = Sum.inl (bNext ⟨k - 1, by omega⟩) := by
      simp [σ'_k, sigmaPrimePolicy_apply, sigmaPolicy_apply]
    have hd : policyNext σ'_k (.b ⟨k - 1, by omega⟩) = aNext ⟨k - 1, by omega⟩ := by
      simpa using dst_eq_of_active_eq hv h
    rw [← sum_inl_policyNext σ'_k (.b ⟨k - 1, by omega⟩), hd] at hact
    exact aNext_ne_bNext _ (Sum.inl.inj hact)
  have hp7 : ProjectsTo (gadgetP7 n hn p hp k hk1 hkn) π_next := by
    rw [projectsTo_def]; intro v hv; by_cases hvb : v = .b ⟨k - 1, by omega⟩
    · subst hvb
      rw [(activeNonSinkEdge_eq_iff π_next hv (leaveNSE hn1 ⟨k - 1, by omega⟩)).mpr
        ⟨by simp, by rw [leaveNSE_dst]; exact powTwoSubOnePolicy_b (by omega) hkn _⟩]
      simp [gadgetP7, gadgetP6]
    · have hne_sk : activeNonSinkEdge π_next hv ≠ skipNSE hn1 ⟨k, hkn⟩ := fun h ↦ by
        have hs : v = .a ⟨k, hkn⟩ := by simpa using src_eq_of_active_eq hv h
        subst hs; have hd : policyNext π_next (.a ⟨k, hkn⟩) = aNext ⟨k, hkn⟩ := by
          simpa using dst_eq_of_active_eq hv h
        have ha : π_next (.a ⟨k, hkn⟩) = Sum.inl (.b ⟨k, hkn⟩) := by
          simp [π_next, powTwoSubOnePolicy_a (by omega) hkn]
        rw [← sum_inl_policyNext π_next (.a ⟨k, hkn⟩), hd] at ha
        exact aNext_ne_b _ _ (Sum.inl.inj ha)
      have hne_st : activeNonSinkEdge π_next hv ≠ stayNSE hn1 ⟨k - 1, by omega⟩ := fun h ↦
        hvb (by simpa using src_eq_of_active_eq hv h)
      have htw := gadgetP9_eq_twin n hn p hp k hk1 hkn
      have h9b : gadgetP7 n hn p hp k hk1 hkn (.base v) =
          twinPolicy (p := p) (hp := hp) π_next (.base v) := by rw [← htw]; simp [gadgetP8]
      have h9x : gadgetP7 n hn p hp k hk1 hkn (.x (activeNonSinkEdge π_next hv)) =
          twinPolicy (p := p) (hp := hp) π_next (.x (activeNonSinkEdge π_next hv)) := by
        rw [← htw]; simp [gadgetP8, hne_sk, hne_st]
      rw [h9b, h9x]; exact (projectsTo_def _ _).mp (projectsTo_twin π_next) v hv
  have hp8 : ProjectsTo (gadgetP8 n hn p hp k hk1 hkn) π_next := by
    refine projectsTo_applySwitch_x hp7 (xToBase_mem_agentEdges _) fun v hv h ↦ ?_
    have hs : v = .b ⟨k - 1, by omega⟩ := by simpa using src_eq_of_active_eq hv h
    subst hs; have hb : π_next (.b ⟨k - 1, by omega⟩) = Sum.inl (aNext ⟨k - 1, by omega⟩) :=
      powTwoSubOnePolicy_b (by omega) hkn _
    have hd : policyNext π_next (.b ⟨k - 1, by omega⟩) = bNext ⟨k - 1, by omega⟩ := by
      simpa using dst_eq_of_active_eq hv h
    rw [← sum_inl_policyNext π_next (.b ⟨k - 1, by omega⟩), hd] at hb
    exact aNext_ne_bNext _ (Sum.inl.inj hb).symm
  exact ⟨hp5, hp6, hp7, hp8⟩

private noncomputable def gadgetBlock9 (n : ℕ) (hn : 2 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    List (Policy (dantzigMDP n (Nat.le_of_succ_le hn) p hp)) :=
  let hn1 := Nat.le_of_succ_le hn
  threeStepPolicies (p := p) (hp := hp) (powTwoSubOnePolicy n k hn1 hkn.le)
    (stayNSE hn1 ⟨k - 1, by omega⟩) ++
  threeStepPolicies (p := p) (hp := hp) (sigmaPolicy n k hn1 hk1 hkn) (enterNSE hn1 ⟨k, hkn⟩) ++
  [gadgetP6 n hn p hp k hk1 hkn, gadgetP7 n hn p hp k hk1 hkn, gadgetP8 n hn p hp k hk1 hkn]

private noncomputable def errataMidTrace (n : ℕ) (hn : 2 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1) :
    (k : ℕ) → 1 ≤ k → k ≤ n → List (Policy (dantzigMDP n (Nat.le_of_succ_le hn) p hp))
  | k, hk1, _ => if hlt : k < n then
      gadgetBlock9 n hn p hp k hk1 hlt ++ errataMidTrace n hn p hp (k + 1) (by omega) hlt else []
termination_by k => n - k

/-- Explicit `9 * n - 3`-switch PolicyIteration trace on `dantzigMDP n (Nat.le_of_succ_le hn) p hp`
starting at `twinPolicy π₀` and ending at `twinPolicy (optBlandPolicy)`. -/
noncomputable def errataTrace (n : ℕ) (hn : 2 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1) :
    List (Policy (dantzigMDP n (Nat.le_of_succ_le hn) p hp)) :=
  let hn1 := Nat.le_of_succ_le hn
  threeStepPolicies (p := p) (hp := hp) (canonicalPolicy n hn1 0 (by positivity))
      (enterNSE hn1 ⟨0, by omega⟩) ++
    errataMidTrace n hn p hp 1 (le_refl 1) (by omega) ++
    threeStepPolicies (p := p) (hp := hp) (powTwoSubOnePolicy n n hn1 le_rfl)
      (stayNSE hn1 ⟨n - 1, by omega⟩) ++
    [twinPolicy (p := p) (hp := hp) (optBlandPolicy n hn1)]

private lemma errataMidTrace_length (n : ℕ) (hn : 2 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (errataMidTrace n hn p hp k hk1 hkn).length = 9 * (n - k) := by
  suffices h : ∀ (d k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n), n - k = d →
      (errataMidTrace n hn p hp k hk1 hkn).length = 9 * d from h (n - k) k hk1 hkn rfl
  intro d; induction d with
  | zero => intro k hk1 hkn hd; rw [errataMidTrace]; simp [show ¬ k < n by omega]
  | succ d ih =>
    intro k hk1 hkn hd; have hlt : k < n := by omega
    rw [errataMidTrace]; simp only [hlt, ↓reduceDIte, List.length_append]
    rw [ih (k + 1) (by omega) hlt (by omega)]; simp [gadgetBlock9, threeStepPolicies]; omega

/-- `errataTrace n hn p hp` has length `9 * n - 2` (`9 * n - 3` improving switches). -/
theorem errataTrace_length (n : ℕ) (hn : 2 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1) :
    (errataTrace n hn p hp).length = 9 * n - 2 := by
  rw [errataTrace, List.length_append, List.length_append, List.length_append,
    errataMidTrace_length]
  simp only [threeStepPolicies, List.length_cons, List.length_nil]; omega

/-- Deterministic, total pivot rule on `dantzigMDP` following `errataTrace` on its visited
policies and falling back to Bland's rule (`dantzigOrder`) off `errataTrace`. -/
def errataStep (n : ℕ) (hn : 2 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1)
    (σ σ' : Policy (dantzigMDP n (Nat.le_of_succ_le hn) p hp)) : Prop :=
  (∃ (i : ℕ) (hi : i + 1 < (errataTrace n hn p hp).length),
    σ = (errataTrace n hn p hp)[i] ∧ σ' = (errataTrace n hn p hp)[i + 1]) ∨
  ((∀ (i : ℕ) (_ : i + 1 < (errataTrace n hn p hp).length), σ ≠ (errataTrace n hn p hp)[i]) ∧
    (dantzigMDP n _ p hp).IsBlandStep (dantzigOrder n _ p hp) σ σ')

/-- Definitional equality for `errataStep`. -/
theorem errataStep_def (n : ℕ) (hn : 2 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1)
    (σ σ' : Policy (dantzigMDP n (Nat.le_of_succ_le hn) p hp)) :
    errataStep n hn p hp σ σ' =
      ((∃ (i : ℕ) (hi : i + 1 < (errataTrace n hn p hp).length),
        σ = (errataTrace n hn p hp)[i] ∧ σ' = (errataTrace n hn p hp)[i + 1]) ∨
      ((∀ (i : ℕ) (_ : i + 1 < (errataTrace n hn p hp).length),
          σ ≠ (errataTrace n hn p hp)[i]) ∧
        (dantzigMDP n _ p hp).IsBlandStep (dantzigOrder n _ p hp) σ σ')) := by rfl

end DantzigGadget

/-! ### Part 3: `GoodStep`, `TwinOK`, `IsPIRun`, Literal `(a)`/`(b)`, and Counterexample -/

section Counterexample

private def GoodStep {n : ℕ} (hn : 2 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1)
    (σ σ' : Policy (dantzigMDP n (Nat.le_of_succ_le hn) p hp)) : Prop :=
  let G := dantzigMDP n (Nat.le_of_succ_le hn) p hp
  G.IsPIStep σ σ' ∧ ∀ e_u : BlandNonSinkEdge n (Nat.le_of_succ_le hn),
    σ' = G.applySwitch σ (.x e_u) (Sum.inr e_u) (xToY_mem_agentEdges e_u) →
    G.IsImprovingSwitch σ (.x e_u) (Sum.inr e_u) →
    ∀ e_v, G.IsImprovingSwitch σ (.x e_v) (Sum.inl (.base e_v.src)) →
      blandVertexOrder n e_u.src ≤ blandVertexOrder n e_v.src

private def TwinOK {n : ℕ} (hn : 2 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1)
    (blandTrace : List (Policy (blandMDP n (Nat.le_of_succ_le hn))))
    (l : List (Policy (dantzigMDP n (Nat.le_of_succ_le hn) p hp))) : Prop :=
  3 ≤ l.length ∧
  (∀ (j : ℕ) (_ : j + 1 < blandTrace.length) (e : BlandNonSinkEdge n (Nat.le_of_succ_le hn)),
    (blandMDP n (Nat.le_of_succ_le hn)).IsBlandStep (blandOrder n _)
      blandTrace[j] blandTrace[j + 1] →
    blandTrace[j + 1] = (blandMDP n _).applySwitch blandTrace[j] e.src
      (Sum.inl e.dst) e.mem_agentEdges_src_dst →
    (blandMDP n _).IsImprovingSwitch blandTrace[j] e.src (Sum.inl e.dst) →
    ∀ (i : ℕ) (hi : i < l.length),
      (l)[i] = twinPolicy (p := p) (hp := hp) blandTrace[j] →
      ∃ (_ : i + 2 < l.length),
        (l)[i + 1] = (dantzigMDP n _ p hp).applySwitch (l)[i]
          (.x e) (Sum.inr e) (xToY_mem_agentEdges e) ∧
        (l)[i + 2] = (dantzigMDP n _ p hp).applySwitch (l)[i + 1]
          (.base e.src) (Sum.inl (.x e)) (baseToX_mem_agentEdges e)) ∧
  (∀ (i : ℕ) (hi : i < l.length), l.length ≤ i + 2 →
    ∀ π', (l)[i] ≠ twinPolicy (p := p) (hp := hp) π')

private lemma isChain_append_of_getLast_head {α : Type*} {R : α → α → Prop}
    {l₁ l₂ : List α} (hne1 : l₁ ≠ []) (hne2 : l₂ ≠ []) (h1 : l₁.IsChain R) (h2 : l₂.IsChain R)
    (hbridge : R (l₁.getLast hne1) (l₂.head hne2)) : (l₁ ++ l₂).IsChain R := by
  rw [List.isChain_iff_getElem] at h1 h2 ⊢; intro i hi; rw [List.length_append] at hi
  by_cases hlt : i + 1 < l₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]; exact h1 i hlt
  · by_cases heq : i + 1 = l₁.length
    · rw [show (l₁ ++ l₂)[i] = l₁.getLast hne1 by
          rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]; congr 1; omega,
        show (l₁ ++ l₂)[i + 1] = l₂.head hne2 by
          rw [List.getElem_append_right (by omega), List.head_eq_getElem_zero]; congr 1; omega]
      exact hbridge
    · rw [List.getElem_append_right (by omega), show (l₁ ++ l₂)[i + 1] =
          l₂[i - l₁.length + 1]'(by omega) by
            rw [List.getElem_append_right (by omega)]; congr 1; omega]
      exact h2 (i - l₁.length) (by omega)

private lemma twinOK_append {n : ℕ} {hn : 2 ≤ n} {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1}
    {blandTrace : List (Policy (blandMDP n (Nat.le_of_succ_le hn)))}
    {l₁ l₂ : List (Policy (dantzigMDP n (Nat.le_of_succ_le hn) p hp))}
    (h1 : TwinOK hn p hp blandTrace l₁) (h2 : TwinOK hn p hp blandTrace l₂) :
    TwinOK hn p hp blandTrace (l₁ ++ l₂) := by
  rcases h1 with ⟨hl1, ha1, hnt1⟩; rcases h2 with ⟨hl2, ha2, hnt2⟩
  refine ⟨by rw [List.length_append]; omega, fun j hj e hbl happ himp i hi htw ↦ ?_,
    fun i hi hge π' ↦ ?_⟩
  · have hlen : (l₁ ++ l₂).length = l₁.length + l₂.length := List.length_append
    by_cases hlt : i < l₁.length
    · rw [List.getElem_append_left hlt] at htw
      have hi2 : i + 2 < l₁.length := by by_contra hge; exact hnt1 i hlt (by omega) _ htw
      obtain ⟨_, hs1, hs2⟩ := ha1 j hj e hbl happ himp i hlt htw
      refine ⟨by rw [hlen]; omega,
        by rw [List.getElem_append_left (by omega : i + 1 < l₁.length),
             List.getElem_append_left hlt]; exact hs1,
        by rw [List.getElem_append_left hi2,
             List.getElem_append_left (by omega : i + 1 < l₁.length)]; exact hs2⟩
    · rw [List.getElem_append_right (by omega)] at htw
      obtain ⟨hi2, hs1, hs2⟩ := ha2 j hj e hbl happ himp (i - l₁.length) (by omega) htw
      have h1' : (l₁ ++ l₂)[i + 1] = l₂[i - l₁.length + 1]'(by omega) := by
        rw [List.getElem_append_right (by omega)]; congr 1; omega
      refine ⟨by rw [hlen]; omega, by rw [h1', List.getElem_append_right (by omega)]; exact hs1,
        by rw [h1', show (l₁ ++ l₂)[i + 2] = l₂[i - l₁.length + 2]'hi2 by
             rw [List.getElem_append_right (by omega)]; congr 1; omega]; exact hs2⟩
  · rw [List.length_append] at hi hge; rw [List.getElem_append_right (by omega)]
    exact hnt2 (i - l₁.length) (by omega) (by omega) π'

private lemma not_xToY_of_applySwitch {n : ℕ} {hn : 1 ≤ n} {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1}
    {σ : Policy (dantzigMDP n hn p hp)} (hwu : (dantzigMDP n hn p hp).IsWeakUnichain σ)
    {u : DantzigAgentVertex n hn} {w : DantzigAgentVertex n hn ⊕ DantzigRandVertex n hn}
    (hw : (u, w) ∈ (dantzigMDP n hn p hp).agentEdges) {e_u : BlandNonSinkEdge n hn}
    (hneq : u = .x e_u → w ≠ Sum.inr e_u)
    (happ : (dantzigMDP n hn p hp).applySwitch σ u w hw =
      (dantzigMDP n hn p hp).applySwitch σ (.x e_u) (Sum.inr e_u) (xToY_mem_agentEdges e_u))
    (himp : (dantzigMDP n hn p hp).IsImprovingSwitch σ (.x e_u) (Sum.inr e_u)) : False := by
  have h1 := congrFun (congrArg Policy.toFun happ) (.x e_u)
  simp only [MDP.applySwitch_apply, ↓reduceIte] at h1
  by_cases heq : DantzigAgentVertex.x e_u = u
  · simp only [heq, ↓reduceIte] at h1; exact hneq heq.symm h1
  · simp only [heq, ↓reduceIte] at h1
    have hrc := (dantzigMDP n hn p hp).reducedCost_self hwu (.x e_u)
    rw [h1] at hrc; linarith [himp.reducedCost_pos]

private lemma goodStep_baseToX {n : ℕ} (hn : 2 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1)
    {σ : Policy (dantzigMDP n (Nat.le_of_succ_le hn) p hp)}
    (hwu : (dantzigMDP n (Nat.le_of_succ_le hn) p hp).IsWeakUnichain σ)
    {e : BlandNonSinkEdge n (Nat.le_of_succ_le hn)}
    (himp : (dantzigMDP n _ p hp).IsImprovingSwitch σ (.base e.src) (Sum.inl (.x e))) :
    GoodStep hn p hp σ ((dantzigMDP n _ p hp).applySwitch
      σ (.base e.src) (Sum.inl (.x e)) (baseToX_mem_agentEdges e)) :=
  ⟨((dantzigMDP n _ p hp).isPIStep_iff _ _).mpr ⟨_, _, himp, rfl⟩, fun _ ha hu _ _ ↦
    absurd ha fun h ↦ not_xToY_of_applySwitch hwu (baseToX_mem_agentEdges e) (by simp) h hu⟩

private lemma goodStep_xToBase {n : ℕ} (hn : 2 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1)
    {σ : Policy (dantzigMDP n (Nat.le_of_succ_le hn) p hp)}
    (hwu : (dantzigMDP n (Nat.le_of_succ_le hn) p hp).IsWeakUnichain σ)
    {e : BlandNonSinkEdge n (Nat.le_of_succ_le hn)} {v : BlandVertex n}
    (hmem : (.x e, Sum.inl (.base v)) ∈ (dantzigMDP n _ p hp).agentEdges)
    (himp : (dantzigMDP n _ p hp).IsImprovingSwitch σ (.x e) (Sum.inl (.base v))) :
    GoodStep hn p hp σ ((dantzigMDP n _ p hp).applySwitch σ (.x e) (Sum.inl (.base v)) hmem) :=
  ⟨((dantzigMDP n _ p hp).isPIStep_iff _ _).mpr ⟨_, _, himp, rfl⟩, fun _ ha hu _ _ ↦
    absurd ha fun h ↦ not_xToY_of_applySwitch hwu hmem (fun _ ↦ by simp) h hu⟩

private lemma not_isImprovingSwitch_of_optimal {VA VR : Type*} [Fintype VA] [Fintype VR]
    [DecidableEq VA] [DecidableEq VR] {G : MDP VA VR} {π : Policy G} (hwu : G.IsWeakUnichain π)
    (hopt : G.IsOptimalPolicy π) {u : VA} {v : VA ⊕ VR} (himp : G.IsImprovingSwitch π u v) :
    False := by
  have hwu' := G.isWeakUnichain_applySwitch_of_exists_optimal hwu ⟨π, hwu, hopt⟩ himp
  have hlt := G.policyValue_lt_applySwitch hwu himp hwu'
  have hle := (MDP.isOptimalPolicy_iff G π).mp hopt (G.applySwitch π u v himp.mem_agentEdges) u
  rw [G.expectedTotalReward_eq_policyValue hwu, G.expectedTotalReward_eq_policyValue hwu',
    EReal.coe_le_coe_iff] at hle; linarith

private lemma threeStep_props {n : ℕ} (hn : 2 ≤ n) {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1}
    (blandTrace : List (Policy (blandMDP n (Nat.le_of_succ_le hn))))
    {π π_next : Policy (blandMDP n (Nat.le_of_succ_le hn))}
    (hπ : (blandMDP n (Nat.le_of_succ_le hn)).IsWeakUnichain π)
    (hbl : (blandMDP n (Nat.le_of_succ_le hn)).IsBlandStep (blandOrder n _) π π_next)
    {e : BlandNonSinkEdge n (Nat.le_of_succ_le hn)}
    (himp : (blandMDP n _).IsImprovingSwitch π e.src (Sum.inl e.dst))
    (happ : π_next = (blandMDP n _).applySwitch π e.src (Sum.inl e.dst) e.mem_agentEdges_src_dst) :
    let l := threeStepPolicies (p := p) (hp := hp) π e
    l.IsChain (GoodStep hn p hp) ∧ TwinOK hn p hp blandTrace l ∧ ∃ (hne : l ≠ []),
      GoodStep hn p hp (l.getLast hne) (twinPolicy (p := p) (hp := hp) π_next) := by
  let hn1 := Nat.le_of_succ_le hn; let G := dantzigMDP n hn1 p hp; let B := blandMDP n hn1
  let p0 := twinPolicy (p := p) (hp := hp) π
  let p1 := G.applySwitch p0 (.x e) (Sum.inr e) (xToY_mem_agentEdges e)
  let p2 := G.applySwitch p1 (.base e.src) (Sum.inl (.x e)) (baseToX_mem_agentEdges e)
  let e₀ := activeNonSinkEdge π e.src_ne_s
  have hene : π e.src ≠ Sum.inl e.dst := fun hact ↦ by
    have hrc := B.reducedCost_self hπ e.src; rw [hact] at hrc; linarith [himp.reducedCost_pos]
  have hne0 : e ≠ e₀ := fun h ↦ hene ((activeNonSinkEdge_eq_iff π e.src_ne_s e).mp h.symm).2
  have himp0 : G.IsImprovingSwitch p0 (.x e) (Sum.inr e) :=
    (isImprovingSwitch_twinPolicy_xy_iff hπ e).mpr himp
  have hrc3 := reducedCost_three_step_chain (p := p) (hp := hp) hπ himp0
  have himp1 : G.IsImprovingSwitch p1 (.base e.src) (Sum.inl (.x e)) :=
    (G.isImprovingSwitch_iff _ _ _).mpr
      ⟨baseToX_mem_agentEdges e, by dsimp at hrc3; linarith [hrc3.1, himp0.reducedCost_pos]⟩
  have hmem2 : (.x e₀, Sum.inl (.base e.src)) ∈ G.agentEdges :=
    activeNonSinkEdge_src π e.src_ne_s ▸ xToBase_mem_agentEdges e₀
  have himp2 : G.IsImprovingSwitch p2 (.x e₀) (Sum.inl (.base e.src)) :=
    (G.isImprovingSwitch_iff _ _ _).mpr
      ⟨hmem2, by dsimp at hrc3; linarith [hrc3.2, himp0.reducedCost_pos]⟩
  have htw : G.applySwitch p2 (.x e₀) (Sum.inl (.base e.src)) hmem2 = twinPolicy π_next := by
    rw [happ]; exact applySwitch_three_step_eq_twinPolicy hene
  have hwu0 := twinPolicy_isWeakUnichain (p := p) (hp := hp) hπ
  have hwu1 := G.isWeakUnichain_applySwitch_of_exists_optimal hwu0
    (exists_weakUnichain_optimal_dantzigMDP n hn1 p hp) himp0
  have gs01 : GoodStep hn p hp p0 p1 := ⟨(G.isPIStep_iff _ _).mpr ⟨_, _, himp0, rfl⟩,
    fun _ _ _ _ hv ↦ by obtain ⟨_, _, heq⟩ := only_xy_improving_for_twin hπ hv; cases heq⟩
  have gs12 := goodStep_baseToX hn p hp hwu1 himp1
  have gs23 : GoodStep hn p hp p2 (twinPolicy π_next) := by
    rw [← htw]; exact goodStep_xToBase hn p hp (G.isWeakUnichain_applySwitch_of_exists_optimal
      hwu1 (exists_weakUnichain_optimal_dantzigMDP n hn1 p hp) himp1) hmem2 himp2
  have hact0 : p0 (.x e₀) = Sum.inr e₀ :=
    twinPolicy_x_of_active (by simp [e₀, activeNonSinkEdge_src, activeNonSinkEdge_dst])
  have hp1_nt : ∀ π', p1 ≠ twinPolicy (p := p) (hp := hp) π' := not_twin_of_two_x_y hne0
    (activeNonSinkEdge_src π e.src_ne_s).symm (by simp [p1]) (by simp [p1, p0, hne0.symm, hact0])
  have hp2_nt : ∀ π', p2 ≠ twinPolicy (p := p) (hp := hp) π' := not_twin_of_two_x_y hne0
    (activeNonSinkEdge_src π e.src_ne_s).symm (by simp [p2, p1])
    (by simp [p2, p1, p0, hne0.symm, hact0])
  refine ⟨List.isChain_cons_cons.mpr ⟨gs01, List.isChain_cons_cons.mpr ⟨gs12,
    List.isChain_singleton _⟩⟩, ⟨by simp [threeStepPolicies], ?_, ?_⟩,
    ⟨by simp [threeStepPolicies], by simpa [threeStepPolicies] using gs23⟩⟩
  · intro j _ e' hbl' happ' himp' i hi htwin
    rcases (by simp [threeStepPolicies] at hi; omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · have hπeq : blandTrace[j] = π := twinPolicy_injective htwin.symm; rw [hπeq] at hbl' happ'
      have heq_next : blandTrace[j + 1] = π_next := hbl'.unique (blandOrder_injective n hn1) hbl
      have he_eq : e' = e := by
        rw [happ] at heq_next
        have hval := congrFun (congrArg Policy.toFun (happ'.symm.trans heq_next)) e.src
        simp only [MDP.applySwitch_apply, ↓reduceIte] at hval
        by_cases hsrc : e.src = e'.src
        · simp only [hsrc, ↓reduceIte] at hval
          exact (BlandNonSinkEdge.eq_iff _ _).mpr ⟨hsrc.symm, Sum.inl.inj hval⟩
        · simp only [hsrc, ↓reduceIte] at hval; exact absurd hval hene
      subst he_eq; exact ⟨by simp [threeStepPolicies], rfl, rfl⟩
    · exact absurd htwin (by simpa [threeStepPolicies] using hp1_nt _)
    · exact absurd htwin (by simpa [threeStepPolicies] using hp2_nt _)
  · intro i hi hge π'
    rcases (by simp [threeStepPolicies] at hi hge; omega : i = 1 ∨ i = 2) with rfl | rfl
    · simpa [threeStepPolicies] using hp1_nt π'
    · simpa [threeStepPolicies] using hp2_nt π'

private lemma gadget9_props {n : ℕ} (hn : 2 ≤ n) {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1}
    (blandTrace : List (Policy (blandMDP n (Nat.le_of_succ_le hn))))
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    let hn1 := Nat.le_of_succ_le hn; let l := gadgetBlock9 n hn p hp k hk1 hkn
    l.IsChain (GoodStep hn p hp) ∧ TwinOK hn p hp blandTrace l ∧ ∃ (hne : l ≠ []),
      GoodStep hn p hp (l.getLast hne)
        (twinPolicy (p := p) (hp := hp) (powTwoSubOnePolicy n (k + 1) hn1 hkn)) := by
  let hn1 := Nat.le_of_succ_le hn; let G := dantzigMDP n hn1 p hp; let B := blandMDP n hn1
  let π_k := powTwoSubOnePolicy n k hn1 hkn.le; let σ_k := sigmaPolicy n k hn1 hk1 hkn
  let σ'_k := sigmaPrimePolicy n k hn1 hk1 hkn; let π_next := powTwoSubOnePolicy n (k + 1) hn1 hkn
  let e_st := stayNSE hn1 ⟨k - 1, by omega⟩; let e_en := enterNSE hn1 ⟨k, hkn⟩
  let e_lv := leaveNSE hn1 ⟨k - 1, by omega⟩; let e_sk := skipNSE hn1 ⟨k, hkn⟩
  have hwu_k := isWeakUnichain_blandMDP_of_vertexOrder_lt
    (powTwoSubOnePolicy_order_lt (n := n) (hn := hn1) hk1 hkn.le)
  have hwu_s := isWeakUnichain_blandMDP_of_vertexOrder_lt
    (sigmaPolicy_order_lt (n := n) (hn := hn1) hk1 hkn)
  have hwu_sp := isWeakUnichain_blandMDP_of_vertexOrder_lt
    (sigmaPrimePolicy_order_lt (n := n) (hn := hn1) hk1 hkn)
  have hwu_nx := isWeakUnichain_blandMDP_of_vertexOrder_lt
    (powTwoSubOnePolicy_order_lt (n := n) (hn := hn1) (k := k + 1) (by omega) hkn)
  obtain ⟨hbl1, himp1, happ1⟩ := blandStep_powTwo (n := n) (hn := hn1) hk1 hkn
  obtain ⟨hbl2, himp2, happ2⟩ := blandStep_sigma (n := n) (hn := hn1) hk1 hkn
  obtain ⟨hc1, htw1, hne1, hb1⟩ := threeStep_props hn blandTrace hwu_k hbl1 himp1 happ1
  obtain ⟨hc2, htw2, hne2, _⟩ := threeStep_props hn blandTrace hwu_s hbl2 himp2 happ2
  have hpr := projectsTo_gadgetP5678 (n := n) (hn := hn) (p := p) (hp := hp) hk1 hkn
  have hwu5 := projectsTo_isWeakUnichain hwu_sp hpr.1
  have hwu6 := projectsTo_isWeakUnichain hwu_sp hpr.2.1
  have hwu7 := projectsTo_isWeakUnichain hwu_nx hpr.2.2.1
  have hwu8 := projectsTo_isWeakUnichain hwu_nx hpr.2.2.2
  have xne {a b : BlandNonSinkEdge n hn1} (h : a ≠ b) : DantzigAgentVertex.x a ≠ .x b :=
    mt DantzigAgentVertex.x.inj h
  have hne_es : e_en ≠ e_sk := enterNSE_ne_skipNSE ⟨k, hkn⟩ ⟨k, hkn⟩
  have h_st_lv : e_st ≠ e_lv := stayNSE_ne_leaveNSE ⟨k - 1, by omega⟩ ⟨k - 1, by omega⟩
  have hs_en : e_en.src = .a ⟨k, hkn⟩ := by simp [e_en]
  have hs_sk : e_sk.src = .a ⟨k, hkn⟩ := by simp [e_sk]
  have hs_st : e_st.src = .b ⟨k - 1, by omega⟩ := by simp [e_st]
  have hs_lv : e_lv.src = .b ⟨k - 1, by omega⟩ := by simp [e_lv]
  have h_en_lv := aNSE_ne_bNSE e_en e_lv hs_en hs_lv
  have h_sk_lv := aNSE_ne_bNSE e_sk e_lv hs_sk hs_lv
  have h_en_st := aNSE_ne_bNSE e_en e_st hs_en hs_st
  have h_sk_st := aNSE_ne_bNSE e_sk e_st hs_sk hs_st
  have hact_sk : twinPolicy (p := p) (hp := hp) σ_k (.x e_sk) = Sum.inr e_sk :=
    twinPolicy_x_of_active
      (by simp [e_sk, σ_k, sigmaPolicy_apply, powTwoSubOnePolicy_a hk1 hkn.le])
  have hrc_lv : B.reducedCost σ'_k e_lv.src (Sum.inl e_lv.dst) = (2 : ℝ) ^ (k + 1) - 3 / 4 := by
    dsimp only [B]; rw [MDP.reducedCost_def, policyValue_sigmaPrime hk1 hkn]
    simp only [e_lv, leaveNSE_src, leaveNSE_dst, reward_leave, zero_add]
    rw [aNext_of_lt (by dsimp; omega),
      show (⟨(⟨k - 1, by omega⟩ : Fin n).1 + 1, by dsimp; omega⟩ : Fin n) = ⟨k, hkn⟩ from
        Fin.ext (by dsimp; omega)]
    simp [show k - 1 < k by omega, show k - 1 + 2 = k + 1 by omega]
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 2 ≤ k + 1 by omega)
    norm_num at hp; exact hp
  have hi5 : G.IsImprovingSwitch (gadgetP5 n hn p hp k hk1 hkn) (.x e_lv) (Sum.inr e_lv) := by
    refine (G.isImprovingSwitch_iff _ _ _).mpr ⟨xToY_mem_agentEdges _, ?_⟩
    have hx5 : gadgetP5 n hn p hp k hk1 hkn (.x e_lv) = Sum.inl (.base e_lv.src) := by
      rw [gadgetP5, MDP.applySwitch_apply, ite_eq_right (by simp),
        MDP.applySwitch_apply, ite_eq_right (xne h_en_lv.symm)]
      simp [twinPolicy_x, e_lv, sigmaPolicy_apply,
        (aNext_ne_bNext (n := n) ⟨k - 1, by omega⟩).symm]
    rw [projectsTo_rc_xToY hwu_sp hpr.1 e_lv hx5, hrc_lv]
    exact mul_pos (hp _ e_lv.src_ne_s).1 (by linarith)
  have hi6 : G.IsImprovingSwitch (gadgetP6 n hn p hp k hk1 hkn) (.base e_lv.src)
      (Sum.inl (.x e_lv)) := (G.isImprovingSwitch_iff _ _ _).mpr ⟨baseToX_mem_agentEdges _, by
    rw [projectsTo_rc_baseToX hwu_sp hpr.2.1 e_lv (by dsimp only [e_lv]; simp [gadgetP6]), hrc_lv]
    exact mul_pos (hp _ e_lv.src_ne_s).1 (by linarith)⟩
  have hi7 : G.IsImprovingSwitch (gadgetP7 n hn p hp k hk1 hkn) (.x e_st)
      (Sum.inl (.base e_st.src)) := by
    refine (projectsTo_isImp_xToBase_iff hwu_nx hpr.2.2.1 e_st).mpr ⟨?_, ?_⟩
    · simp only [gadgetP7, gadgetP6, gadgetP5, MDP.applySwitch_apply, reduceCtorEq, ↓reduceIte]
      rw [ite_eq_right (xne h_st_lv), ite_eq_right (xne h_en_st.symm)]
      exact twinPolicy_x_of_active (by simp [e_st, sigmaPolicy_apply])
    · rw [MDP.reducedCost_def, policyValue_powTwo (by omega) hkn]
      simp only [e_st, stayNSE_src, stayNSE_dst, reward_stay]
      rw [bNext_of_lt (by dsimp; omega)]
      simp only [stepVal_b, show k - 1 < k + 1 by omega, show (⟨k - 1, by omega⟩ : Fin n).1 + 1
        < k + 1 by dsimp; omega, ↓reduceIte, Bool.false_eq_true, add_zero,
        show (⟨k - 1, by omega⟩ : Fin n).1 + 1 + 2 = k + 2 by dsimp; omega,
        show (⟨k - 1, by omega⟩ : Fin n).1 + 2 = k + 1 by dsimp; omega]
      have hpow : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by
        rw [show k + 2 = k + 1 + 1 by omega, pow_succ]; ring
      linarith
  have hi8 : G.IsImprovingSwitch (gadgetP8 n hn p hp k hk1 hkn) (.x e_sk)
      (Sum.inl (.base e_sk.src)) := by
    refine (projectsTo_isImp_xToBase_iff hwu_nx hpr.2.2.2 e_sk).mpr ⟨?_, ?_⟩
    · simp only [gadgetP8, gadgetP7, gadgetP6, gadgetP5, MDP.applySwitch_apply, reduceCtorEq,
        ↓reduceIte]
      rw [ite_eq_right (xne h_sk_st), ite_eq_right (xne h_sk_lv), ite_eq_right (xne hne_es.symm)]
      exact hact_sk
    · rw [MDP.reducedCost_def, policyValue_powTwo (by omega) hkn]
      simpa [e_sk] using stepVal_skip_neg (k := k + 1) ⟨k, hkn⟩ (by dsimp; omega)
  have gs56 : GoodStep hn p hp (gadgetP5 n hn p hp k hk1 hkn) (gadgetP6 n hn p hp k hk1 hkn) := by
    refine ⟨(G.isPIStep_iff _ _).mpr ⟨_, _, hi5, rfl⟩, fun e_u happ hu e_v hv ↦ ?_⟩
    have heu : e_u = e_lv := by
      by_contra hne; have h1 := congrFun (congrArg Policy.toFun happ) (.x e_u)
      dsimp only [gadgetP6] at h1
      rw [MDP.applySwitch_apply, MDP.applySwitch_apply,
        ite_eq_right (xne hne), ite_eq_left rfl] at h1
      have hrc := G.reducedCost_self hwu5 (.x e_u); rw [h1] at hrc; linarith [hu.reducedCost_pos]
    have hev : e_v.src = .a ⟨k, hkn⟩ := by
      obtain ⟨hxy, _⟩ := (projectsTo_isImp_xToBase_iff hwu_sp hpr.1 e_v).mp hv
      by_contra hna; have hne_en : e_v ≠ e_en := fun h ↦ hna (by simp [h, hs_en])
      have htw : twinPolicy (p := p) (hp := hp) σ_k (.x e_v) = Sum.inr e_v := by
        dsimp only [gadgetP5] at hxy
        rw [MDP.applySwitch_apply, ite_eq_right (by simp),
          MDP.applySwitch_apply, ite_eq_right (xne hne_en)] at hxy
        exact hxy
      rw [twinPolicy_x] at htw; by_cases hact : σ_k e_v.src = Sum.inl e_v.dst
      · have hact' : σ'_k e_v.src = Sum.inl e_v.dst := by
          rw [sigmaPrimePolicy_apply, ite_eq_right hna]; exact hact
        have hrc := B.reducedCost_self hwu_sp e_v.src; rw [hact'] at hrc; linarith
      · simp [hact] at htw
    rw [heu, hev, hs_lv]; simp [blandVertexOrder_b, blandVertexOrder_a]; omega
  have gs67 := goodStep_baseToX hn p hp hwu6 hi6
  have gs78 := goodStep_xToBase hn p hp hwu7 (xToBase_mem_agentEdges e_st) hi7
  have gs89 : GoodStep hn p hp (gadgetP8 n hn p hp k hk1 hkn) (twinPolicy π_next) := by
    rw [← gadgetP9_eq_twin n hn p hp k hk1 hkn]
    exact goodStep_xToBase hn p hp hwu8 (xToBase_mem_agentEdges e_sk) hi8
  have hnt678 : ∀ σ ∈ [gadgetP6 n hn p hp k hk1 hkn, gadgetP7 n hn p hp k hk1 hkn,
      gadgetP8 n hn p hp k hk1 hkn], ∀ π', σ ≠ twinPolicy (p := p) (hp := hp) π' := by
    have hp6 : gadgetP6 n hn p hp k hk1 hkn (.x e_en) = Sum.inr e_en ∧
        gadgetP6 n hn p hp k hk1 hkn (.x e_sk) = Sum.inr e_sk := by
      simp only [gadgetP6, gadgetP5, MDP.applySwitch_apply, reduceCtorEq, ↓reduceIte]
      exact ⟨by rw [ite_eq_right (xne h_en_lv), ite_eq_left rfl],
        by rw [ite_eq_right (xne h_sk_lv), ite_eq_right (xne hne_es.symm)]; exact hact_sk⟩
    have hp7 : gadgetP7 n hn p hp k hk1 hkn (.x e_en) = Sum.inr e_en ∧
        gadgetP7 n hn p hp k hk1 hkn (.x e_sk) = Sum.inr e_sk :=
      ⟨by simp [gadgetP7, hp6.1], by simp [gadgetP7, hp6.2]⟩
    have hp8 : gadgetP8 n hn p hp k hk1 hkn (.x e_en) = Sum.inr e_en ∧
        gadgetP8 n hn p hp k hk1 hkn (.x e_sk) = Sum.inr e_sk := by
      simp only [gadgetP8, MDP.applySwitch_apply]
      exact ⟨by rw [ite_eq_right (xne h_en_st)]; exact hp7.1,
        by rw [ite_eq_right (xne h_sk_st)]; exact hp7.2⟩
    intro σ hm π'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    have hxy : σ (.x e_en) = Sum.inr e_en ∧ σ (.x e_sk) = Sum.inr e_sk := by
      rcases hm with rfl | rfl | rfl <;> first | exact hp6 | exact hp7 | exact hp8
    exact not_twin_of_two_x_y hne_es (hs_en.trans hs_sk.symm) hxy.1 hxy.2 π'
  have htw678 : TwinOK hn p hp blandTrace [gadgetP6 n hn p hp k hk1 hkn,
      gadgetP7 n hn p hp k hk1 hkn, gadgetP8 n hn p hp k hk1 hkn] :=
    ⟨by simp, fun _ _ _ _ _ _ i hi htw ↦ absurd htw (hnt678 _ (List.getElem_mem hi) _),
      fun i hi _ π' ↦ hnt678 _ (List.getElem_mem hi) π'⟩
  have hc678 : [gadgetP6 n hn p hp k hk1 hkn, gadgetP7 n hn p hp k hk1 hkn,
      gadgetP8 n hn p hp k hk1 hkn].IsChain (GoodStep hn p hp) :=
    List.isChain_cons_cons.mpr ⟨gs67, List.isChain_cons_cons.mpr ⟨gs78, List.isChain_singleton _⟩⟩
  have hc12 : (threeStepPolicies (p := p) (hp := hp) π_k e_st ++
      threeStepPolicies (p := p) (hp := hp) σ_k e_en).IsChain (GoodStep hn p hp) :=
    isChain_append_of_getLast_head hne1 hne2 hc1 hc2 (by
      rw [show (threeStepPolicies (p := p) (hp := hp) σ_k e_en).head hne2 =
        twinPolicy (p := p) (hp := hp) σ_k from rfl]
      exact hb1)
  rw [gadgetBlock9]
  refine ⟨isChain_append_of_getLast_head (by simp [threeStepPolicies]) (by simp) hc12 hc678 ?_,
    twinOK_append (twinOK_append htw1 htw2) htw678, ⟨by simp [threeStepPolicies], ?_⟩⟩
  · rw [List.getLast_append_of_right_ne_nil _ _ hne2]; exact gs56
  · rw [List.getLast_append_of_right_ne_nil _ _ (by simp), List.getLast_cons_cons]; exact gs89

private lemma errataTrace_props (n : ℕ) (hn : 2 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1)
    (blandTrace : List (Policy (blandMDP n (Nat.le_of_succ_le hn)))) :
    ∃ hne : errataTrace n hn p hp ≠ [],
      (errataTrace n hn p hp).head hne = twinPolicy (p := p) (hp := hp)
        (canonicalPolicy n (Nat.le_of_succ_le hn) 0 (by positivity)) ∧
      (errataTrace n hn p hp).getLast hne =
        twinPolicy (p := p) (hp := hp) (optBlandPolicy n (Nat.le_of_succ_le hn)) ∧
      (errataTrace n hn p hp).IsChain (GoodStep hn p hp) ∧
      SatisfiesLiteralPRConditions n hn p hp blandTrace (errataTrace n hn p hp) := by
  let hn1 := Nat.le_of_succ_le hn
  let tail := threeStepPolicies (p := p) (hp := hp) (powTwoSubOnePolicy n n hn1 le_rfl)
    (stayNSE hn1 ⟨n - 1, by omega⟩)
  let optD := twinPolicy (p := p) (hp := hp) (optBlandPolicy n hn1)
  obtain ⟨hbl_n, himp_n, happ_n⟩ := blandStep_powTwo_full n hn1
  obtain ⟨hc_n, htw_n, hne_n, hb_n⟩ := threeStep_props hn (p := p) (hp := hp) blandTrace
    (isWeakUnichain_blandMDP_of_vertexOrder_lt (powTwoSubOnePolicy_order_lt hn1 le_rfl))
    hbl_n himp_n happ_n
  have hmid : ∀ (d k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n), n - k = d →
      ∃ hne : errataMidTrace n hn p hp k hk1 hkn ++ tail ≠ [],
        (errataMidTrace n hn p hp k hk1 hkn ++ tail).head hne =
          twinPolicy (p := p) (hp := hp) (powTwoSubOnePolicy n k hn1 hkn) ∧
        (errataMidTrace n hn p hp k hk1 hkn ++ tail).IsChain (GoodStep hn p hp) ∧
        TwinOK hn p hp blandTrace (errataMidTrace n hn p hp k hk1 hkn ++ tail) ∧
        GoodStep hn p hp ((errataMidTrace n hn p hp k hk1 hkn ++ tail).getLast hne) optD := by
    intro d; induction d with
    | zero =>
      intro k hk1 hkn hd; have hkn_eq : k = n := by omega
      subst hkn_eq; rw [errataMidTrace]; simp only [lt_self_iff_false, ↓reduceDIte, List.nil_append]
      exact ⟨hne_n, by simp [tail, threeStepPolicies], hc_n, htw_n, hb_n⟩
    | succ d ih =>
      intro k hk1 hkn hd; have hlt : k < n := by omega
      obtain ⟨hne_r, hhd_r, hc_r, htw_r, hb_r⟩ := ih (k + 1) (by omega) hlt (by omega)
      obtain ⟨hc9, htw9, hne9, hb9⟩ := gadget9_props hn (p := p) (hp := hp) blandTrace hk1 hlt
      rw [errataMidTrace]; simp only [hlt, ↓reduceDIte, List.append_assoc]
      refine ⟨by simp [gadgetBlock9, threeStepPolicies], by simp [gadgetBlock9, threeStepPolicies],
        isChain_append_of_getLast_head hne9 hne_r hc9 hc_r (by rwa [hhd_r]),
        twinOK_append htw9 htw_r, ?_⟩
      rw [List.getLast_append_of_right_ne_nil _ _ hne_r]; exact hb_r
  obtain ⟨hne_m, hhd_m, hc_m, htw_m, hb_m⟩ := hmid (n - 1) 1 le_rfl (by omega) rfl
  obtain ⟨hbl0, himp0, happ0⟩ := blandStep_pi0 n hn1
  obtain ⟨hc0, htw0, hne0, hb0⟩ := threeStep_props hn (p := p) (hp := hp) blandTrace
    (pi0_isWeakUnichain n hn1) hbl0 himp0 happ0
  let core := threeStepPolicies (p := p) (hp := hp) (canonicalPolicy n hn1 0 (by positivity))
      (enterNSE hn1 ⟨0, by omega⟩) ++ (errataMidTrace n hn p hp 1 le_rfl (by omega) ++ tail)
  have hne_c : core ≠ [] := by simp [core, threeStepPolicies]
  have hhd_c : core.head hne_c = twinPolicy (p := p) (hp := hp)
      (canonicalPolicy n hn1 0 (by positivity)) := by simp [core, threeStepPolicies]
  have hc_c : core.IsChain (GoodStep hn p hp) :=
    isChain_append_of_getLast_head hne0 hne_m hc0 hc_m (by rwa [hhd_m])
  have htw_c : TwinOK hn p hp blandTrace core := twinOK_append htw0 htw_m
  have hb_c : GoodStep hn p hp (core.getLast hne_c) optD := by
    dsimp only [core]; rw [List.getLast_append_of_right_ne_nil _ _ hne_m]; exact hb_m
  have heq_trace : errataTrace n hn p hp = core ++ [optD] := by
    simp [errataTrace, core, tail, optD, List.append_assoc]
  rw [heq_trace]
  have hne_t : core ++ [optD] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hc_t : (core ++ [optD]).IsChain (GoodStep hn p hp) :=
    isChain_append_of_getLast_head hne_c (List.cons_ne_nil _ _) hc_c (List.isChain_singleton _) hb_c
  refine ⟨hne_t, (List.head_append_of_ne_nil hne_c).trans hhd_c, List.getLast_append_singleton _,
    hc_t, ?_, fun i hi e_u happ hu e_v hv ↦
      ((List.isChain_iff_getElem).mp hc_t i hi).2 e_u happ hu e_v hv⟩
  rcases htw_c with ⟨_, ha_c, hnt_c⟩
  intro j hj e hbl happ himp i hi htw
  have hlen : (core ++ [optD]).length = core.length + 1 := by simp
  by_cases hlt : i < core.length
  · rw [List.getElem_append_left hlt] at htw
    have hi2 : i + 2 < core.length := by by_contra hge; exact hnt_c i hlt (by omega) _ htw
    obtain ⟨_, hs1, hs2⟩ := ha_c j hj e hbl happ himp i hlt htw
    refine ⟨by rw [hlen]; omega,
      by rw [List.getElem_append_left (by omega : i + 1 < core.length),
           List.getElem_append_left hlt]; exact hs1,
      by rw [List.getElem_append_left hi2,
           List.getElem_append_left (by omega : i + 1 < core.length)]; exact hs2⟩
  · have h0 : (core ++ [optD])[i] = optD := by
      rw [List.getElem_append_right (by omega), List.getElem_singleton]
    rw [h0] at htw
    have hopt : blandTrace[j] = optBlandPolicy n hn1 := twinPolicy_injective htw.symm
    obtain ⟨u, v, himp_o, _⟩ := ((blandMDP n hn1).isBlandStep_iff _ _ _).mp hbl; rw [hopt] at himp_o
    exact absurd himp_o (not_isImprovingSwitch_of_optimal
      (optBlandPolicy_isWeakUnichain n hn1) (optBlandPolicy_isOptimalPolicy n hn1))

/-- `errataTrace n hn p hp` starts at `twinPolicy (canonicalPolicy n _ 0 _)`. -/
theorem errataTrace_head (n : ℕ) (hn : 2 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1) :
    ∃ hne : errataTrace n hn p hp ≠ [],
      (errataTrace n hn p hp).head hne = twinPolicy (p := p) (hp := hp)
        (canonicalPolicy n (Nat.le_of_succ_le hn) 0 (by positivity)) :=
  let ⟨hne, hhd, _⟩ := errataTrace_props n hn p hp []; ⟨hne, hhd⟩

/-- Every transition allowed by `errataStep` is a valid single-switch PolicyIteration step. -/
theorem errataStep_isPIStep {n : ℕ} {hn : 2 ≤ n} {p : BlandVertex n → ℝ}
    {hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1}
    {σ σ' : Policy (dantzigMDP n (Nat.le_of_succ_le hn) p hp)} (h : errataStep n hn p hp σ σ') :
    (dantzigMDP n (Nat.le_of_succ_le hn) p hp).IsPIStep σ σ' := by
  rcases h with ⟨i, hi, rfl, rfl⟩ | ⟨_, hbl⟩
  · exact ((List.isChain_iff_getElem).mp (errataTrace_props n hn p hp []).2.2.2.1 i hi).1
  · exact hbl.isPIStep

/-- `errataStep` selects a valid improving switch whenever any improving switch exists. -/
theorem errataStep_total (n : ℕ) (hn : 2 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1)
    (σ : Policy (dantzigMDP n (Nat.le_of_succ_le hn) p hp))
    (hex : ∃ u v, (dantzigMDP n (Nat.le_of_succ_le hn) p hp).IsImprovingSwitch σ u v) :
    ∃ σ', (dantzigMDP n (Nat.le_of_succ_le hn) p hp).IsPIStep σ σ' ∧
      errataStep n hn p hp σ σ' := by
  by_cases hmem : ∃ (i : ℕ) (hi : i + 1 < (errataTrace n hn p hp).length),
      σ = (errataTrace n hn p hp)[i]
  · obtain ⟨i, hi, rfl⟩ := hmem
    have hes : errataStep n hn p hp (errataTrace n hn p hp)[i] (errataTrace n hn p hp)[i + 1] :=
      Or.inl ⟨i, hi, rfl, rfl⟩
    exact ⟨_, errataStep_isPIStep hes, hes⟩
  · push Not at hmem; obtain ⟨σ', hpi, hbl⟩ :=
      (dantzigMDP n _ p hp).exists_isBlandStep (dantzigOrder n _ p hp) hex
    exact ⟨σ', hpi, Or.inr ⟨hmem, hbl⟩⟩

/-- `errataTrace` is a complete terminating PolicyIteration run under `errataStep`. -/
theorem errataTrace_isPIRun (n : ℕ) (hn : 2 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1) :
    (dantzigMDP n (Nat.le_of_succ_le hn) p hp).IsPIRun (errataStep n hn p hp)
      (twinPolicy (p := p) (hp := hp) (canonicalPolicy n (Nat.le_of_succ_le hn) 0 (by positivity)))
      (errataTrace n hn p hp) := by
  obtain ⟨hne, hhd, hlast, hch, _⟩ := errataTrace_props n hn p hp []
  rw [MDP.isPIRun_iff]
  refine ⟨hne, hhd, (List.isChain_iff_getElem).mpr fun i hi ↦
    ⟨((List.isChain_iff_getElem).mp hch i hi).1, Or.inl ⟨i, hi, rfl, rfl⟩⟩, ?_⟩
  rw [hlast]; rintro ⟨u, v, himp⟩
  exact not_isImprovingSwitch_of_optimal
    (twinPolicy_isWeakUnichain (optBlandPolicy_isWeakUnichain n _))
    (twinPolicy_optBlandPolicy_isOptimalPolicy n _ p hp) himp

/-- `errataTrace n hn p hp` terminates at `twinPolicy (optBlandPolicy n _)`. -/
theorem errataTrace_getLast (n : ℕ) (hn : 2 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1) :
    ∃ hne : errataTrace n hn p hp ≠ [],
      (errataTrace n hn p hp).getLast hne =
        twinPolicy (p := p) (hp := hp) (optBlandPolicy n (Nat.le_of_succ_le hn)) :=
  let ⟨hne, _, hlast, _⟩ := errataTrace_props n hn p hp []; ⟨hne, hlast⟩

/-- `errataTrace n hn p hp` satisfies literal conditions `(a)` and `(b)` of Lemma `pr conditions`
(`main_arXiv.tex:1748-1752`) relative to any execution `blandTrace` on `blandMDP`. -/
theorem errataTrace_satisfiesLiteralPRConditions (n : ℕ) (hn : 2 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1)
    (blandTrace : List (Policy (blandMDP n (Nat.le_of_succ_le hn)))) :
    SatisfiesLiteralPRConditions n hn p hp blandTrace (errataTrace n hn p hp) :=
  (errataTrace_props n hn p hp blandTrace).2.2.2.2

/-- For every `n ≥ 2` and valid probabilities `p`, there exist a terminating Bland execution
`blandTrace` on `blandMDP` from `π₀` and a terminating PolicyIteration execution
`trace = errataTrace n hn p hp` on `dantzigMDP` from `twinPolicy π₀` (under `errataStep`) that
satisfies literal `(a)` and `(b)` while terminating in `9 * n - 3` improving switches (`< 3*(2^n-1)`
for `n ≥ 5`, and `< 2^n - 1` for `n ≥ 6`). -/
theorem exists_literalPRConditions_counterexample (n : ℕ) (hn : 2 ≤ n) (p : BlandVertex n → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1) :
    ∃ (blandTrace : List (Policy (blandMDP n (Nat.le_of_succ_le hn))))
      (trace : List (Policy (dantzigMDP n (Nat.le_of_succ_le hn) p hp))),
      (blandMDP n _).IsPIRun ((blandMDP n _).IsBlandStep
        (blandOrder n _)) (canonicalPolicy n _ 0 (by positivity)) blandTrace ∧
      (dantzigMDP n _ p hp).IsPIRun (errataStep n hn p hp)
        (twinPolicy (p := p) (hp := hp) (canonicalPolicy n _ 0 (by positivity))) trace ∧
      SatisfiesLiteralPRConditions n hn p hp blandTrace trace ∧
      trace.length - 1 = 9 * n - 3 ∧
      (5 ≤ n → trace.length - 1 < 3 * (2 ^ n - 1)) ∧
      (6 ≤ n → trace.length - 1 < 2 ^ n - 1) := by
  let hn1 := Nat.le_of_succ_le hn; let B := blandMDP n hn1
  obtain ⟨blandTrace, hbland⟩ := B.exists_isPIRun
    (fun _ hex ↦ B.exists_isBlandStep (blandOrder n hn1) hex)
    ⟨optBlandPolicy n hn1, optBlandPolicy_isWeakUnichain n hn1,
      optBlandPolicy_isOptimalPolicy n hn1⟩
    (canonicalPolicy n hn1 0 (by positivity)) (pi0_isWeakUnichain n hn1)
  have hlt6 : ∀ m, 6 ≤ m → 9 * m - 3 < 2 ^ m - 1 := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have h64 : 64 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
      rw [pow_succ']; omega
  refine ⟨blandTrace, errataTrace n hn p hp, hbland, errataTrace_isPIRun n hn p hp,
    errataTrace_satisfiesLiteralPRConditions n hn p hp blandTrace,
    by rw [errataTrace_length]; omega, fun hn5 ↦ ?_, fun hn6 ↦ ?_⟩
  · rw [errataTrace_length]
    rcases show n = 5 ∨ 6 ≤ n by omega with rfl | hn6 <;> [decide; (have := hlt6 n hn6; omega)]
  · rw [errataTrace_length]; have := hlt6 n hn6; omega

/-- Concrete `n = 2` check: `errataTrace` performs `15` improving switches and satisfies literal
conditions `(a)` and `(b)` for any valid `p`. -/
theorem errataTrace_counterexample_n2 (p : BlandVertex 2 → ℝ)
    (hp : ∀ v, v ≠ .s → 0 < p v ∧ p v ≤ 1)
    (blandTrace : List (Policy (blandMDP 2 (Nat.le_of_succ_le (le_refl 2))))) :
    (dantzigMDP 2 (Nat.le_of_succ_le (le_refl 2)) p hp).IsPIRun (errataStep 2 (le_refl 2) p hp)
      (twinPolicy (p := p) (hp := hp) (canonicalPolicy 2 _ 0 (by positivity)))
      (errataTrace 2 (le_refl 2) p hp) ∧
    SatisfiesLiteralPRConditions 2 (le_refl 2) p hp blandTrace
      (errataTrace 2 (le_refl 2) p hp) ∧
    (errataTrace 2 (le_refl 2) p hp).length - 1 = 15 :=
  ⟨errataTrace_isPIRun 2 (le_refl 2) p hp,
    errataTrace_satisfiesLiteralPRConditions 2 (le_refl 2) p hp blandTrace,
    by rw [errataTrace_length]⟩

end Counterexample

end Papers.arxiv_2309_14034
