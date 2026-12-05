module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvador Pineda, Juan Miguel Morales,
   Álvaro Porras, Concepción Domínguez, "Tight Big-Ms for Optimal Transmission Switching",
   arXiv:2306.02784, https://arxiv.org/abs/2306.02784v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02784.CostBounds

/-!
# Greedy Switching Heuristic Suboptimality Witness

Concrete 4-bus, 5-line DC transmission network (`greedySuboptGrid`) establishing strict
suboptimality of single-line greedy deactivation heuristics (Section III-C of Pineda, Morales,
Porras, and Domínguez, `arXiv:2306.02784v1`) under standard Lean axioms: disconnecting either
parallel switchable line `0` or `1` individually raises the fixed-topology DC-OPF cost from `19`
to `28`, whereas disconnecting both lines simultaneously reduces the optimal DC-OTS cost to `4`.

## Main declarations

- `greedySuboptGrid`, `greedySuboptGrid_switchable`,
  `greedySuboptGrid_nonSwitchableGraph_connected`.
- `greedySuboptGrid_allConnectedOPFCost`, `greedySuboptGrid_opfCost_erase_one`,
  `greedySuboptGrid_opfCost_erase_zero`, `greedySuboptGrid_no_improving_single_erase`.
- `greedySuboptGrid_fullerGreedySet_eq`, `greedySuboptGrid_greedyCostBound`,
  `greedySuboptGrid_fullerGreedySet_ne_singleton`, `greedySuboptGrid_otsOptCost`,
  `greedySuboptGrid_strict_greedy_suboptimality`.

## Source correspondence

Compiled source `template.tex` (`arXiv:2306.02784v1`, Section III-C):
- Greedy switching heuristic upper bound `\overline{C}^H` vs. global DC-OTS optimum `z^*`:
  `greedySuboptGrid`, `greedySuboptGrid_no_improving_single_erase`,
  `greedySuboptGrid_strict_greedy_suboptimality`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_02784

open scoped BigOperators

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (i : Fin 4) : P i := by fin_cases i <;> assumption

private lemma fin5_cases {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (i : Fin 5) : P i := by fin_cases i <;> assumption

section GreedyHeuristicSuboptimality

/-- Concrete 4-bus power network with two parallel switchable lines `0, 1` (`0 → 1`, capacity `1`)
and a non-switchable path `0 → 2 → 3 → 1` (edges `2, 3, 4`, capacity `10`), demonstrating that
disconnecting either single switchable line worsens DC-OPF cost (`19 → 28`) whereas opening both
simultaneously reduces cost to `4`. -/
def greedySuboptGrid : PowerGrid (Fin 4) (Fin 5) where
  src := ![0, 0, 0, 2, 3]; dst := ![1, 1, 2, 3, 1]; switchable := {0, 1}
  pMin := ![0, 0, 0, 0]; pMax := ![10, 10, 0, 0]; cost := ![1, 10, 5, 5]; load := ![0, 4, 0, 0]
  susceptance := ![1, 1, 1, 1, 1]; cap := DirectionalCap.symm ![1, 1, 10, 10, 10]; slack := 0
  src_ne_dst := fin5_cases (by decide) (by decide) (by decide) (by decide) (by decide)
  susceptance_pos :=
    fin5_cases (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  pMin_le_pMax := fin4_cases (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  cap_nonneg := ⟨fin5_cases (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    fin5_cases (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

@[simp] lemma greedySuboptGrid_switchable :
    greedySuboptGrid.switchable = ({0, 1} : Finset (Fin 5)) := by simp only [greedySuboptGrid]
@[simp] private lemma greedySuboptGrid_cost (n : Fin 4) :
    greedySuboptGrid.cost n = (![1, 10, 5, 5] : Fin 4 → ℝ) n := by simp only [greedySuboptGrid]

/-- The non-switchable path `0 — 2 — 3 — 1` connects all four buses of `greedySuboptGrid`. -/
theorem greedySuboptGrid_nonSwitchableGraph_connected :
    greedySuboptGrid.nonSwitchableGraph.Connected := by
  have hadj02 : greedySuboptGrid.nonSwitchableGraph.Adj 0 2 :=
    (nonSwitchableGraph_adj greedySuboptGrid 0 2).mpr ⟨2, by decide, Or.inl ⟨rfl, rfl⟩⟩
  have hadj23 : greedySuboptGrid.nonSwitchableGraph.Adj 2 3 :=
    (nonSwitchableGraph_adj greedySuboptGrid 2 3).mpr ⟨3, by decide, Or.inl ⟨rfl, rfl⟩⟩
  have hadj31 : greedySuboptGrid.nonSwitchableGraph.Adj 3 1 :=
    (nonSwitchableGraph_adj greedySuboptGrid 3 1).mpr ⟨4, by decide, Or.inl ⟨rfl, rfl⟩⟩
  have hreach0 : ∀ u : Fin 4, greedySuboptGrid.nonSwitchableGraph.Reachable 0 u :=
    fin4_cases (SimpleGraph.Reachable.refl 0)
      ((hadj02.reachable.trans hadj23.reachable).trans hadj31.reachable)
      hadj02.reachable (hadj02.reachable.trans hadj23.reachable)
  exact SimpleGraph.Connected.mk fun u v ↦ (hreach0 u).symm.trans (hreach0 v)

private lemma greedySuboptGrid_filters :
    (Finset.univ.filter (fun e : Fin 5 ↦ greedySuboptGrid.src e = 0) = {0, 1, 2} ∧
      Finset.univ.filter (fun e : Fin 5 ↦ greedySuboptGrid.dst e = 0) = ∅) ∧
    (Finset.univ.filter (fun e : Fin 5 ↦ greedySuboptGrid.src e = 1) = ∅ ∧
      Finset.univ.filter (fun e : Fin 5 ↦ greedySuboptGrid.dst e = 1) = {0, 1, 4}) ∧
    (Finset.univ.filter (fun e : Fin 5 ↦ greedySuboptGrid.src e = 2) = {3} ∧
      Finset.univ.filter (fun e : Fin 5 ↦ greedySuboptGrid.dst e = 2) = {2}) ∧
    (Finset.univ.filter (fun e : Fin 5 ↦ greedySuboptGrid.src e = 3) = {4} ∧
      Finset.univ.filter (fun e : Fin 5 ↦ greedySuboptGrid.dst e = 3) = {3}) := by decide

private lemma greedySuboptGrid_minlp_relations {pt : SwitchingDispatch (Fin 4) (Fin 5)}
    (hpt : pt ∈ minlpFeasibleSet greedySuboptGrid greedySuboptGrid.cap) :
    pt.theta 0 - pt.theta 1 = 3 * pt.f 2 ∧ pt.p 0 = pt.f 0 + pt.f 1 + pt.f 2 ∧
    genCost greedySuboptGrid pt = 40 - 9 * pt.p 0 ∧
    (0 : ℝ) ≤ pt.p 0 ∧ (0 : ℝ) ≤ pt.p 1 ∧ (0 : ℝ) ≤ pt.p 2 ∧ (0 : ℝ) ≤ pt.p 3 := by
  have hc := (satisfiesCoreConstraints_def greedySuboptGrid greedySuboptGrid.cap pt).mp
    ((mem_minlpFeasibleSet_iff greedySuboptGrid greedySuboptGrid.cap pt).mp hpt).1
  have hfl := hc.1; simp only [greedySuboptGrid] at hfl
  have hfl2 : pt.f 2 = pt.theta 0 - pt.theta 2 := by simpa using hfl 2 (by decide)
  have hfl3 : pt.f 3 = pt.theta 2 - pt.theta 3 := by simpa using hfl 3 (by decide)
  have hfl4 : pt.f 4 = pt.theta 3 - pt.theta 1 := by simpa using hfl 4 (by decide)
  obtain ⟨⟨hf0, hg0⟩, ⟨hf1, hg1⟩, ⟨hf2, hg2⟩, ⟨hf3, hg3⟩⟩ := greedySuboptGrid_filters
  have hb0 := hc.2.1 0
  rw [hf0, hg0, Finset.sum_insert (by decide), Finset.sum_pair (by decide), Finset.sum_empty] at hb0
  have hb1 := hc.2.1 1
  rw [hf1, hg1, Finset.sum_insert (by decide), Finset.sum_pair (by decide), Finset.sum_empty] at hb1
  have hb2 := hc.2.1 2; rw [hf2, hg2, Finset.sum_singleton, Finset.sum_singleton] at hb2
  have hb3 := hc.2.1 3; rw [hf3, hg3, Finset.sum_singleton, Finset.sum_singleton] at hb3
  simp only [greedySuboptGrid] at hb0 hb1 hb2 hb3; norm_num at hb0 hb1 hb2 hb3
  have hlim := hc.2.2.1; simp only [greedySuboptGrid] at hlim
  have hp2 : pt.p 2 = 0 := le_antisymm (by simpa using (hlim 2).2) (by simpa using (hlim 2).1)
  have hp3 : pt.p 3 = 0 := le_antisymm (by simpa using (hlim 3).2) (by simpa using (hlim 3).1)
  rw [genCost_def, Fin.sum_univ_four, greedySuboptGrid_cost]
  change pt.theta 0 - pt.theta 1 = 3 * pt.f 2 ∧ pt.p 0 = pt.f 0 + pt.f 1 + pt.f 2 ∧
    1 * pt.p 0 + 10 * pt.p 1 + 5 * pt.p 2 + 5 * pt.p 3 = 40 - 9 * pt.p 0 ∧
    (0 : ℝ) ≤ pt.p 0 ∧ (0 : ℝ) ≤ pt.p 1 ∧ (0 : ℝ) ≤ pt.p 2 ∧ (0 : ℝ) ≤ pt.p 3
  exact ⟨by linarith, by linarith, by linarith,
    by simpa using (hlim 0).1, by simpa using (hlim 1).1,
    by simpa using (hlim 2).1, by simpa using (hlim 3).1⟩

private noncomputable def greedyDispatch (S : Finset (Fin 5)) :
    SwitchingDispatch (Fin 4) (Fin 5) :=
  if 0 ∈ S ∧ 1 ∈ S then
    ⟨![7 / 3, 5 / 3, 0, 0], ![0, -1, -1 / 3, -2 / 3],
      ![1, 1, 1 / 3, 1 / 3, 1 / 3], ![1, 1, 1, 1, 1]⟩
  else if 0 ∈ S then
    ⟨![4 / 3, 8 / 3, 0, 0], ![0, -1, -1 / 3, -2 / 3],
      ![1, 0, 1 / 3, 1 / 3, 1 / 3], ![1, 0, 1, 1, 1]⟩
  else if 1 ∈ S then
    ⟨![4 / 3, 8 / 3, 0, 0], ![0, -1, -1 / 3, -2 / 3],
      ![0, 1, 1 / 3, 1 / 3, 1 / 3], ![0, 1, 1, 1, 1]⟩
  else ⟨![4, 0, 0, 0], ![0, -12, -4, -8], ![0, 0, 4, 4, 4], ![0, 0, 1, 1, 1]⟩

private lemma greedyDispatch_mem_opf_of_vec (p θ : Fin 4 → ℝ) (f' x' : Fin 5 → ℝ)
    (S : Finset (Fin 5))
    (hfl : f' 2 = 1 * (θ 0 - θ 2) ∧ f' 3 = 1 * (θ 2 - θ 3) ∧ f' 4 = 1 * (θ 3 - θ 1) ∧
      f' 0 = x' 0 * 1 * (θ 0 - θ 1) ∧ f' 1 = x' 1 * 1 * (θ 0 - θ 1) ∧ θ 0 = 0)
    (hb : f' 0 + f' 1 + f' 2 = p 0 - 0 ∧ 0 - (f' 0 + f' 1 + f' 4) = p 1 - 4 ∧
      f' 3 - f' 2 = p 2 - 0 ∧ f' 4 - f' 3 = p 3 - 0)
    (hp : (0 ≤ p 0 ∧ p 0 ≤ 10) ∧ (0 ≤ p 1 ∧ p 1 ≤ 10) ∧ (0 ≤ p 2 ∧ p 2 ≤ 0) ∧ (0 ≤ p 3 ∧ p 3 ≤ 0))
    (hcap : (-x' 0 * 1 ≤ f' 0 ∧ f' 0 ≤ x' 0 * 1) ∧ (-x' 1 * 1 ≤ f' 1 ∧ f' 1 ≤ x' 1 * 1) ∧
      (-10 ≤ f' 2 ∧ f' 2 ≤ 10) ∧ (-10 ≤ f' 3 ∧ f' 3 ≤ 10) ∧ (-10 ≤ f' 4 ∧ f' 4 ≤ 10))
    (hx0 : x' 0 = fixedSwitchVec greedySuboptGrid S 0)
    (hx1 : x' 1 = fixedSwitchVec greedySuboptGrid S 1)
    (hx2 : x' 2 = 1) (hx3 : x' 3 = 1) (hx4 : x' 4 = 1) :
    (⟨p, θ, f', x'⟩ : SwitchingDispatch (Fin 4) (Fin 5)) ∈
      opfFeasibleSet greedySuboptGrid greedySuboptGrid.cap S := by
  have hx : x' = fixedSwitchVec greedySuboptGrid S :=
    funext (fin5_cases hx0 hx1 (hx2.trans (by rw [fixedSwitchVec_apply]; simp))
      (hx3.trans (by rw [fixedSwitchVec_apply]; simp))
      (hx4.trans (by rw [fixedSwitchVec_apply]; simp)))
  obtain ⟨⟨hf0, hg0⟩, ⟨hf1, hg1⟩, ⟨hf2, hg2⟩, ⟨hf3, hg3⟩⟩ := greedySuboptGrid_filters
  rw [mem_opfFeasibleSet_iff, mem_minlpFeasibleSet_iff, satisfiesCoreConstraints_def]
  refine ⟨⟨⟨fin5_cases (fun h ↦ absurd (by decide) h) (fun h ↦ absurd (by decide) h)
      (fun _ ↦ hfl.1) (fun _ ↦ hfl.2.1) (fun _ ↦ hfl.2.2.1),
    fin4_cases ?_ ?_ ?_ ?_, fin4_cases (by simpa [greedySuboptGrid] using hp.1)
      (by simpa [greedySuboptGrid] using hp.2.1) (by simpa [greedySuboptGrid] using hp.2.2.1)
      (by simpa [greedySuboptGrid] using hp.2.2.2),
    fin5_cases (fun _ ↦ by simpa [greedySuboptGrid, DirectionalCap.symm_fwd] using hcap.1)
      (fun _ ↦ by simpa [greedySuboptGrid, DirectionalCap.symm_fwd] using hcap.2.1)
      (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide)),
    fin5_cases (fun h ↦ absurd (by decide) h) (fun h ↦ absurd (by decide) h)
      (fun _ ↦ by simpa [greedySuboptGrid, DirectionalCap.symm_fwd] using hcap.2.2.1)
      (fun _ ↦ by simpa [greedySuboptGrid, DirectionalCap.symm_fwd] using hcap.2.2.2.1)
      (fun _ ↦ by simpa [greedySuboptGrid, DirectionalCap.symm_fwd] using hcap.2.2.2.2),
    hfl.2.2.2.2.2⟩,
    fin5_cases (fun _ ↦ hfl.2.2.2.1) (fun _ ↦ hfl.2.2.2.2.1)
      (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide)),
    hx ▸ isBinarySwitch_fixedSwitchVec greedySuboptGrid S⟩, hx⟩
  · rw [hf0, hg0, Finset.sum_empty]; simp [Finset.sum_insert, greedySuboptGrid]; linarith [hb.1]
  · rw [hf1, hg1, Finset.sum_empty]; simp [Finset.sum_insert, greedySuboptGrid]; linarith [hb.2.1]
  · rw [hf2, hg2, Finset.sum_singleton, Finset.sum_singleton]
    simpa [greedySuboptGrid] using hb.2.2.1
  · rw [hf3, hg3, Finset.sum_singleton, Finset.sum_singleton]
    simpa [greedySuboptGrid] using hb.2.2.2

private lemma greedyDispatch_mem_opf (S : Finset (Fin 5)) :
    greedyDispatch S ∈ opfFeasibleSet greedySuboptGrid greedySuboptGrid.cap S := by
  by_cases h0 : (0 : Fin 5) ∈ S <;> by_cases h1 : (1 : Fin 5) ∈ S <;>
    simp only [greedyDispatch, h0, h1, and_self, and_false, false_and, ↓reduceIte] <;>
    exact greedyDispatch_mem_opf_of_vec _ _ _ _ S (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by rw [fixedSwitchVec_apply]; simp [h0])
      (by rw [fixedSwitchVec_apply]; simp [h1]) rfl rfl rfl

private lemma greedySuboptGrid_opfCost_eq {S : Finset (Fin 5)} {c : ℝ}
    (hwc : genCost greedySuboptGrid (greedyDispatch S) = c)
    (hlb : ∀ pt ∈ opfFeasibleSet greedySuboptGrid greedySuboptGrid.cap S,
      c ≤ genCost greedySuboptGrid pt) :
    opfCost greedySuboptGrid greedySuboptGrid.cap S = c := by
  rw [opfCost_def]
  apply le_antisymm
  · rw [← hwc]; refine csInf_le ⟨0, ?_⟩ ⟨greedyDispatch S, greedyDispatch_mem_opf S, rfl⟩
    rintro _ ⟨pt, hpt, rfl⟩
    have hrel := greedySuboptGrid_minlp_relations (opfFeasibleSet_subset_minlp _ _ _ hpt)
    rw [genCost_def, Fin.sum_univ_four, greedySuboptGrid_cost]
    change 0 ≤ 1 * pt.p 0 + 10 * pt.p 1 + 5 * pt.p 2 + 5 * pt.p 3
    linarith [hrel.2.2.2.1, hrel.2.2.2.2.1, hrel.2.2.2.2.2.1, hrel.2.2.2.2.2.2]
  · refine le_csInf ⟨c, greedyDispatch S, greedyDispatch_mem_opf S, hwc⟩ ?_
    rintro _ ⟨pt, hpt, rfl⟩; exact hlb pt hpt

private lemma greedySuboptGrid_switch_branch {pt : SwitchingDispatch (Fin 4) (Fin 5)}
    {S : Finset (Fin 5)} (hpt : pt ∈ opfFeasibleSet greedySuboptGrid greedySuboptGrid.cap S)
    {e : Fin 5} (he : e ∈ greedySuboptGrid.switchable) :
    (e ∈ S → pt.f e = greedySuboptGrid.susceptance e *
      (pt.theta (greedySuboptGrid.src e) - pt.theta (greedySuboptGrid.dst e)) ∧
      pt.f e ≤ greedySuboptGrid.cap.fwd e) ∧ (e ∉ S → pt.f e = 0) := by
  rw [mem_opfFeasibleSet_iff] at hpt
  have hminlp := (mem_minlpFeasibleSet_iff greedySuboptGrid greedySuboptGrid.cap pt).mp hpt.1
  have hc := (satisfiesCoreConstraints_def greedySuboptGrid greedySuboptGrid.cap pt).mp hminlp.1
  have he' : e ∈ ({0, 1} : Finset (Fin 5)) := by simpa [greedySuboptGrid] using he
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hx : pt.x e = 1 := by rw [congrFun hpt.2 e, fixedSwitchVec_apply]; simp [he', h]
    exact ⟨by have hfl := hminlp.2.1 e he; rw [hx] at hfl; simpa using hfl,
      by have hcap := (hc.2.2.2.1 e he).2; rw [hx] at hcap; simpa using hcap⟩
  · have hx : pt.x e = 0 := by rw [congrFun hpt.2 e, fixedSwitchVec_apply]; simp [he', h]
    have hfl := hminlp.2.1 e he; rw [hx] at hfl; simpa [greedySuboptGrid] using hfl

/-- All-connected DC-OPF cost on `greedySuboptGrid` is `19`. -/
theorem greedySuboptGrid_allConnectedOPFCost :
    allConnectedOPFCost greedySuboptGrid greedySuboptGrid.cap = 19 := by
  rw [allConnectedOPFCost_def]; refine greedySuboptGrid_opfCost_eq
    (by rw [genCost_def, Fin.sum_univ_four]; simp [greedyDispatch]; norm_num) fun pt hpt ↦ ?_
  have hrel := greedySuboptGrid_minlp_relations (opfFeasibleSet_subset_minlp _ _ _ hpt)
  have hf0 := (greedySuboptGrid_switch_branch hpt (by decide : (0 : Fin 5) ∈ _)).1 (by decide)
  have hf1 := (greedySuboptGrid_switch_branch hpt (by decide : (1 : Fin 5) ∈ _)).1 (by decide)
  simp only [greedySuboptGrid, DirectionalCap.symm_fwd] at hf0 hf1; norm_num at hf0 hf1
  linarith [hrel.1, hrel.2.1, hrel.2.2.1, hf0.1, hf0.2, hf1.1, hf1.2]

/-- Disconnecting switchable line `1` alone raises the fixed-topology DC-OPF cost on
`greedySuboptGrid` to `28`. -/
theorem greedySuboptGrid_opfCost_erase_one :
    opfCost greedySuboptGrid greedySuboptGrid.cap (greedySuboptGrid.switchable.erase 1) = 28 := by
  refine greedySuboptGrid_opfCost_eq
    (by rw [genCost_def, Fin.sum_univ_four]; simp [greedyDispatch]; norm_num) fun pt hpt ↦ ?_
  have hrel := greedySuboptGrid_minlp_relations (opfFeasibleSet_subset_minlp _ _ _ hpt)
  have hf0 := (greedySuboptGrid_switch_branch hpt (by decide : (0 : Fin 5) ∈ _)).1 (by decide)
  have hf1 := (greedySuboptGrid_switch_branch hpt (by decide : (1 : Fin 5) ∈ _)).2 (by decide)
  simp only [greedySuboptGrid, DirectionalCap.symm_fwd] at hf0; norm_num at hf0
  linarith [hrel.1, hrel.2.1, hrel.2.2.1, hf0.1, hf0.2, hf1]

/-- Disconnecting switchable line `0` alone raises the fixed-topology DC-OPF cost on
`greedySuboptGrid` to `28`. -/
theorem greedySuboptGrid_opfCost_erase_zero :
    opfCost greedySuboptGrid greedySuboptGrid.cap (greedySuboptGrid.switchable.erase 0) = 28 := by
  refine greedySuboptGrid_opfCost_eq
    (by rw [genCost_def, Fin.sum_univ_four]; simp [greedyDispatch]; norm_num) fun pt hpt ↦ ?_
  have hrel := greedySuboptGrid_minlp_relations (opfFeasibleSet_subset_minlp _ _ _ hpt)
  have hf0 := (greedySuboptGrid_switch_branch hpt (by decide : (0 : Fin 5) ∈ _)).2 (by decide)
  have hf1 := (greedySuboptGrid_switch_branch hpt (by decide : (1 : Fin 5) ∈ _)).1 (by decide)
  simp only [greedySuboptGrid, DirectionalCap.symm_fwd] at hf1; norm_num at hf1
  linarith [hrel.1, hrel.2.1, hrel.2.2.1, hf0, hf1.1, hf1.2]

/-- Starting from `greedySuboptGrid.switchable = {0, 1}`, every single-line disconnection is
OPF-feasible yet strictly increases the DC-OPF objective from `19` to `28`. -/
theorem greedySuboptGrid_no_improving_single_erase (e : Fin 5)
    (he : e ∈ greedySuboptGrid.switchable) :
    (opfFeasibleSet greedySuboptGrid greedySuboptGrid.cap
      (greedySuboptGrid.switchable.erase e)).Nonempty ∧
    allConnectedOPFCost greedySuboptGrid greedySuboptGrid.cap <
      opfCost greedySuboptGrid greedySuboptGrid.cap (greedySuboptGrid.switchable.erase e) := by
  rw [greedySuboptGrid_allConnectedOPFCost]
  refine fin5_cases (P := fun e ↦ e ∈ greedySuboptGrid.switchable →
      (opfFeasibleSet greedySuboptGrid greedySuboptGrid.cap
        (greedySuboptGrid.switchable.erase e)).Nonempty ∧
      19 < opfCost greedySuboptGrid greedySuboptGrid.cap (greedySuboptGrid.switchable.erase e))
    (fun _ ↦ ⟨⟨_, greedyDispatch_mem_opf _⟩, by rw [greedySuboptGrid_opfCost_erase_zero]; norm_num⟩)
    (fun _ ↦ ⟨⟨_, greedyDispatch_mem_opf _⟩, by rw [greedySuboptGrid_opfCost_erase_one]; norm_num⟩)
    (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide)) e
    he

/-- Since neither single-line disconnection improves cost (`19 < 28`), Fuller's greedy switching
heuristic starting from `greedySuboptGrid.switchable` terminates immediately at `{0, 1}`. -/
theorem greedySuboptGrid_fullerGreedySet_eq :
    fullerGreedySet greedySuboptGrid greedySuboptGrid.cap greedySuboptGrid.switchable =
      greedySuboptGrid.switchable :=
  fullerGreedySet_eq_self_of_no_improving greedySuboptGrid greedySuboptGrid.cap
    greedySuboptGrid.switchable fun e he _ ↦ by
      rw [← allConnectedOPFCost_def]
      exact le_of_lt (greedySuboptGrid_no_improving_single_erase e he).2

/-- Fuller's greedy switching heuristic cost bound `\overline{C}^H` on `greedySuboptGrid` equals
`19`. -/
theorem greedySuboptGrid_greedyCostBound :
    greedyCostBound greedySuboptGrid greedySuboptGrid.cap = 19 := by
  rw [greedyCostBound_def, greedySuboptGrid_fullerGreedySet_eq, ← allConnectedOPFCost_def,
    greedySuboptGrid_allConnectedOPFCost]

/-- Fuller's greedy switching heuristic starting from `greedySuboptGrid.switchable` never outputs
either single-line disconnection `{0}` or `{1}`, and satisfies `greedyCostBound ≤ 19`. -/
theorem greedySuboptGrid_fullerGreedySet_ne_singleton :
    fullerGreedySet greedySuboptGrid greedySuboptGrid.cap greedySuboptGrid.switchable ≠ {0} ∧
    fullerGreedySet greedySuboptGrid greedySuboptGrid.cap greedySuboptGrid.switchable ≠ {1} ∧
    greedyCostBound greedySuboptGrid greedySuboptGrid.cap ≤ 19 := by
  rw [greedySuboptGrid_fullerGreedySet_eq, greedySuboptGrid_switchable,
    greedySuboptGrid_greedyCostBound]
  refine ⟨by decide, by decide, by norm_num⟩

/-- The optimal DC-OTS generation cost on `greedySuboptGrid` (achieved by opening both switchable
lines `0` and `1` simultaneously) is `4`. -/
theorem greedySuboptGrid_otsOptCost :
    otsOptCost greedySuboptGrid greedySuboptGrid.cap = 4 := by
  have hmem := opfFeasibleSet_subset_minlp greedySuboptGrid greedySuboptGrid.cap ∅
    (greedyDispatch_mem_opf ∅)
  have hcostW : genCost greedySuboptGrid (greedyDispatch ∅) = 4 := by
    rw [genCost_def, Fin.sum_univ_four]; simp [greedyDispatch]
  apply le_antisymm (hcostW ▸ otsOptCost_le greedySuboptGrid_nonSwitchableGraph_connected hmem)
  rw [otsOptCost_def]; refine le_csInf ⟨4, greedyDispatch ∅, hmem, hcostW⟩ ?_
  rintro _ ⟨pt, hpt, rfl⟩
  have hrel := greedySuboptGrid_minlp_relations hpt
  have hcore := ((mem_minlpFeasibleSet_iff greedySuboptGrid greedySuboptGrid.cap pt).mp hpt).1
  have hp0 : pt.p 0 ≤ 4 := by
    have h := sum_p_eq_sum_load hcore; simp only [Fin.sum_univ_four, greedySuboptGrid] at h
    norm_num at h; linarith [hrel.2.2.2.2.1, hrel.2.2.2.2.2.1, hrel.2.2.2.2.2.2]
  linarith [hrel.2.2.1]

/-- Strict local-minimum barrier against single-line greedy switching on `greedySuboptGrid`:
every single-line disconnection strictly worsens cost (`19 < 28`), so Fuller's greedy heuristic
terminates with `greedyCostBound = 19`, strictly above the global DC-OTS optimum `otsOptCost = 4`.
-/
theorem greedySuboptGrid_strict_greedy_suboptimality :
    otsOptCost greedySuboptGrid greedySuboptGrid.cap = 4 ∧
    otsOptCost greedySuboptGrid greedySuboptGrid.cap <
      greedyCostBound greedySuboptGrid greedySuboptGrid.cap ∧
    greedyCostBound greedySuboptGrid greedySuboptGrid.cap = 19 ∧
    allConnectedOPFCost greedySuboptGrid greedySuboptGrid.cap = 19 ∧
    (∀ e ∈ greedySuboptGrid.switchable,
      (opfFeasibleSet greedySuboptGrid greedySuboptGrid.cap
        (greedySuboptGrid.switchable.erase e)).Nonempty ∧
      allConnectedOPFCost greedySuboptGrid greedySuboptGrid.cap <
        opfCost greedySuboptGrid greedySuboptGrid.cap (greedySuboptGrid.switchable.erase e)) :=
  ⟨greedySuboptGrid_otsOptCost, by
      rw [greedySuboptGrid_otsOptCost, greedySuboptGrid_greedyCostBound]; norm_num,
    greedySuboptGrid_greedyCostBound, greedySuboptGrid_allConnectedOPFCost,
    greedySuboptGrid_no_improving_single_erase⟩

end GreedyHeuristicSuboptimality

end Papers.arxiv_2306_02784
