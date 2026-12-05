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

public import Papers.arxiv_2306_02784.Algorithm
public import Papers.arxiv_2306_02784.BoundTightening
public import Papers.arxiv_2306_02784.CostBounds

/-!
# Non-Degenerate Power Network Witnesses and Tightening Separation

Concrete 3-bus DC transmission network (`triangleGrid`) proving joint satisfiability of all
standing assumptions and establishing the qualitative phenomena in Sections II–III of Pineda,
Morales, Porras, and Domínguez (`arXiv:2306.02784v1`) under standard Lean axioms:

- **Three-bus triangle network (`triangleGrid`)**: connected non-switchable tree (`0 — 2 — 1`)
  with switchable line `0` (`0 → 1`), symmetric positive capacities, nonempty all-connected
  DC-OPF feasible region, nonempty `costSublevelMINLP triangleGrid 4`, strict cost hierarchy
  `otsOptCost = 3 < allConnectedOPFCost = 15 < naiveCostBound = 30`, asymmetric tightened
  big-Ms `9 / 2 ≠ -13 / 3` (`relBigMRange` reduced from `100` to `5 / 9`) from symmetric
  shortest-path bounds `(spBounds ...).fwd 0 = .bwd 0 = 15`, and joint satisfiability of all
  algorithmic hypotheses (`triangleGrid_alg_joint_hypotheses`).

## Main declarations

- `triangleGrid`, `triangleGrid_nonSwitchableGraph_connected`, `triangleGrid_spBounds_zero`,
  `triangleGrid_naiveCostBound`, `triangleGrid_allConnectedOPFCost`, `triangleGrid_otsOptCost`,
  `triangleGrid_strict_cost_hierarchy`, `triangleGrid_joint_standing_hypotheses`,
  `triangleGrid_alg_joint_hypotheses`.
- `triangleGrid_bmUpdate_fwd_zero`, `triangleGrid_bmUpdate_bwd_zero`,
  `triangleGrid_bmUpdate_asymmetric`, `triangleGrid_bmUpdate_strict_tightening`,
  `triangleGrid_relBigMRange_bmUpdate`, `triangleGrid_avgRelBigMRange_strict_lt`.

## Source correspondence

Compiled source `template.tex` (`arXiv:2306.02784v1`):
- Sections II & III-C: `triangleGrid`, `triangleGrid_strict_cost_hierarchy`,
  `triangleGrid_joint_standing_hypotheses`, `triangleGrid_alg_joint_hypotheses`.
- Section III-A: `triangleGrid_bmUpdate_asymmetric`, `triangleGrid_bmUpdate_strict_tightening`,
  `triangleGrid_avgRelBigMRange_strict_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_02784

open scoped BigOperators

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) :
    P i := by fin_cases i <;> assumption

section TriangleNetwork

/-- Concrete 3-bus triangle power network with slack bus `0`, switchable line `0` (`0 → 1`),
non-switchable tree `1` (`0 → 2`) and `2` (`1 → 2`), cheap generator at `0`, expensive at `1`,
and load `3` at `1`. -/
def triangleGrid : PowerGrid (Fin 3) (Fin 3) where
  src := ![0, 0, 1]; dst := ![1, 2, 2]; switchable := {0}
  pMin := ![0, 0, 0]; pMax := ![10, 10, 0]; cost := ![1, 10, 5]; load := ![0, 3, 0]
  susceptance := ![1, 1, 2]; cap := DirectionalCap.symm ![1, 10, 10]; slack := 0
  src_ne_dst := fin3_cases (by decide) (by decide) (by decide)
  susceptance_pos := fin3_cases (by norm_num) (by norm_num) (by norm_num)
  pMin_le_pMax := fin3_cases (by norm_num) (by norm_num) (by norm_num)
  cap_nonneg := ⟨fin3_cases (by norm_num) (by norm_num) (by norm_num),
    fin3_cases (by norm_num) (by norm_num) (by norm_num)⟩

@[simp] private lemma triangleGrid_src (e : Fin 3) :
    triangleGrid.src e = (![0, 0, 1] : Fin 3 → Fin 3) e := by simp only [triangleGrid]
@[simp] private lemma triangleGrid_dst (e : Fin 3) :
    triangleGrid.dst e = (![1, 2, 2] : Fin 3 → Fin 3) e := by simp only [triangleGrid]
@[simp] lemma triangleGrid_switchable :
    triangleGrid.switchable = ({0} : Finset (Fin 3)) := by simp only [triangleGrid]
@[simp] private lemma triangleGrid_pMin (n : Fin 3) :
    triangleGrid.pMin n = (![0, 0, 0] : Fin 3 → ℝ) n := by simp only [triangleGrid]
@[simp] private lemma triangleGrid_pMax (n : Fin 3) :
    triangleGrid.pMax n = (![10, 10, 0] : Fin 3 → ℝ) n := by simp only [triangleGrid]
@[simp] private lemma triangleGrid_cost (n : Fin 3) :
    triangleGrid.cost n = (![1, 10, 5] : Fin 3 → ℝ) n := by simp only [triangleGrid]
@[simp] private lemma triangleGrid_load (n : Fin 3) :
    triangleGrid.load n = (![0, 3, 0] : Fin 3 → ℝ) n := by simp only [triangleGrid]
@[simp] private lemma triangleGrid_susceptance (e : Fin 3) :
    triangleGrid.susceptance e = (![1, 1, 2] : Fin 3 → ℝ) e := by simp only [triangleGrid]
@[simp] private lemma triangleGrid_cap_fwd (e : Fin 3) :
    triangleGrid.cap.fwd e = (![1, 10, 10] : Fin 3 → ℝ) e := by
  simp only [triangleGrid, DirectionalCap.symm_fwd]
@[simp] private lemma triangleGrid_cap_bwd (e : Fin 3) :
    triangleGrid.cap.bwd e = (![1, 10, 10] : Fin 3 → ℝ) e := by
  simp only [triangleGrid, DirectionalCap.symm_bwd]

/-- Non-switchable lines `1` (`0 — 2`) and `2` (`1 — 2`) connect all buses of `triangleGrid`. -/
theorem triangleGrid_nonSwitchableGraph_connected : triangleGrid.nonSwitchableGraph.Connected := by
  have hadj02 : triangleGrid.nonSwitchableGraph.Adj 0 2 :=
    (nonSwitchableGraph_adj triangleGrid 0 2).mpr ⟨1, by decide, Or.inl ⟨rfl, rfl⟩⟩
  have hadj12 : triangleGrid.nonSwitchableGraph.Adj 1 2 :=
    (nonSwitchableGraph_adj triangleGrid 1 2).mpr ⟨2, by decide, Or.inl ⟨rfl, rfl⟩⟩
  have hreach0 : ∀ u : Fin 3, triangleGrid.nonSwitchableGraph.Reachable 0 u :=
    fin3_cases (SimpleGraph.Reachable.refl 0)
      (hadj02.reachable.trans hadj12.symm.reachable) hadj02.reachable
  exact SimpleGraph.Connected.mk fun u v ↦ (hreach0 u).symm.trans (hreach0 v)

/-- `triangleGrid` has symmetric baseline line capacities. -/
theorem triangleGrid_cap_symm : triangleGrid.cap.fwd = triangleGrid.cap.bwd :=
  funext (fin3_cases (P := fun e ↦ triangleGrid.cap.fwd e = triangleGrid.cap.bwd e)
    (by simp) (by simp) (by simp))

/-- Every line in `triangleGrid` has strictly positive baseline forward capacity. -/
theorem triangleGrid_cap_fwd_pos (e : Fin 3) : 0 < triangleGrid.cap.fwd e :=
  fin3_cases (P := fun e ↦ 0 < triangleGrid.cap.fwd e) (by simp) (by simp) (by simp) e

private def triangleWalk01 : DirectedLineWalk triangleGrid 0 1 :=
  .consFwd (v := 2) 1 (by decide) (by simp only [triangleGrid_src]; rfl)
    (by simp only [triangleGrid_dst]; rfl)
    (.consBwd (v := 1) 2 (by decide) (by simp only [triangleGrid_dst]; rfl)
      (by simp only [triangleGrid_src]; rfl) (.nil 1))

private lemma walkCost_triangleWalk01 :
    walkCost triangleGrid triangleGrid.cap triangleWalk01 = 15 := by
  rw [triangleWalk01, walkCost_consFwd, walkCost_consBwd, walkCost_nil]
  simp only [triangleGrid_cap_fwd, triangleGrid_cap_bwd, triangleGrid_susceptance]; norm_num

private lemma trianglePotential_le_walkCost :
    ∀ {u v : Fin 3} (w : DirectedLineWalk triangleGrid u v),
      (![0, 15, 10] : Fin 3 → ℝ) v - (![0, 15, 10] : Fin 3 → ℝ) u ≤
        walkCost triangleGrid triangleGrid.cap w
  | _, _, .nil _ => by simp
  | u, _, .consFwd (v := v') e he hsrc hdst tail => by
      have htail := trianglePotential_le_walkCost tail
      fin_cases e
      · exact absurd (by decide : (0 : Fin 3) ∈ triangleGrid.switchable) he
      all_goals
        subst u; subst v'
        simp only [walkCost_consFwd, triangleGrid_src, triangleGrid_dst, triangleGrid_cap_fwd,
          triangleGrid_susceptance] at htail ⊢; norm_num at htail ⊢; linarith
  | u, _, .consBwd (v := v') e he hdst hsrc tail => by
      have htail := trianglePotential_le_walkCost tail
      fin_cases e
      · exact absurd (by decide : (0 : Fin 3) ∈ triangleGrid.switchable) he
      all_goals
        subst u; subst v'
        simp only [walkCost_consBwd, triangleGrid_src, triangleGrid_dst, triangleGrid_cap_bwd,
          triangleGrid_susceptance] at htail ⊢; norm_num at htail ⊢; linarith

/-- The non-switchable shortest-path distance from bus `0` to bus `1` in `triangleGrid` is `15`. -/
theorem triangleGrid_shortestPathDist_zero_one :
    shortestPathDist triangleGrid triangleGrid.cap 0 1 = 15 :=
  le_antisymm
    (walkCost_triangleWalk01 ▸ shortestPathDist_le_walkCost triangleGrid.cap_nonneg triangleWalk01)
    (le_shortestPathDist triangleGrid_nonSwitchableGraph_connected triangleGrid.cap fun w ↦ by
      simpa using trianglePotential_le_walkCost w)

/-- Shortest-path big-M bounds on switchable line `0` of `triangleGrid` equal `15` in both
directions. -/
theorem triangleGrid_spBounds_zero :
    (spBounds triangleGrid triangleGrid.cap).fwd 0 = 15 ∧
    (spBounds triangleGrid triangleGrid.cap).bwd 0 = 15 := by
  have hfwd : (spBounds triangleGrid triangleGrid.cap).fwd 0 = 15 := by
    rw [spBounds_fwd, triangleGrid_src, triangleGrid_dst, triangleGrid_susceptance]
    change (1 : ℝ) * shortestPathDist triangleGrid triangleGrid.cap 0 1 = 15
    rw [one_mul]; exact triangleGrid_shortestPathDist_zero_one
  exact ⟨hfwd, (congrFun (spBounds_symm triangleGrid_nonSwitchableGraph_connected
    triangleGrid.cap_nonneg triangleGrid_cap_symm) 0).symm.trans hfwd⟩

/-- The naive generation cost upper bound on `triangleGrid` is `10 * 3 = 30`. -/
theorem triangleGrid_naiveCostBound : naiveCostBound triangleGrid = 30 := by
  rw [naiveCostBound_def]
  have hwMem : (![0, 3, 0] : Fin 3 → ℝ) ∈ naiveCostSet triangleGrid :=
    (mem_naiveCostSet_iff _ _).mpr ⟨by simp only [Fin.sum_univ_three, triangleGrid_load],
      fin3_cases (by simp) (by simp; norm_num) (by simp)⟩
  have hwObj : (∑ n : Fin 3, triangleGrid.cost n * (![0, 3, 0] : Fin 3 → ℝ) n) = 30 := by
    rw [Fin.sum_univ_three]; simp only [triangleGrid_cost]; norm_num
  refine le_antisymm (csSup_le ⟨30, ![0, 3, 0], hwMem, hwObj⟩ ?_)
    (le_csSup (bddAbove_naiveCost triangleGrid) ⟨![0, 3, 0], hwMem, hwObj⟩)
  rintro _ ⟨p, hp, rfl⟩; rw [mem_naiveCostSet_iff] at hp
  have hsum : p 0 + p 1 + p 2 = 3 := by
    have h := hp.1; simp only [Fin.sum_univ_three, triangleGrid_load] at h; norm_num at h; linarith
  have hp0 : (0 : ℝ) ≤ p 0 := (hp.2 0).1; have hp1 : (0 : ℝ) ≤ p 1 := (hp.2 1).1
  have hp2_lo : (0 : ℝ) ≤ p 2 := (hp.2 2).1; have hp2_hi : p 2 ≤ (0 : ℝ) := (hp.2 2).2
  simp only [Fin.sum_univ_three, triangleGrid_cost]
  change 1 * p 0 + 10 * p 1 + 5 * p 2 ≤ 30; linarith [hp0, hp1, hp2_lo, hp2_hi]

private lemma triangleGrid_filters :
    Finset.univ.filter (fun e : Fin 3 ↦ triangleGrid.src e = 0) = {0, 1} ∧
    Finset.univ.filter (fun e : Fin 3 ↦ triangleGrid.dst e = 0) = ∅ ∧
    Finset.univ.filter (fun e : Fin 3 ↦ triangleGrid.src e = 1) = {2} ∧
    Finset.univ.filter (fun e : Fin 3 ↦ triangleGrid.dst e = 1) = {0} ∧
    Finset.univ.filter (fun e : Fin 3 ↦ triangleGrid.src e = 2) = ∅ ∧
    Finset.univ.filter (fun e : Fin 3 ↦ triangleGrid.dst e = 2) = {1, 2} := by decide

private lemma triangleGrid_core_equations {pt : SwitchingDispatch (Fin 3) (Fin 3)}
    (hcore : SatisfiesCoreConstraints triangleGrid triangleGrid.cap pt) :
    pt.f 1 = pt.theta 0 - pt.theta 2 ∧ pt.f 2 = 2 * (pt.theta 1 - pt.theta 2) ∧
    pt.f 0 + pt.f 1 = pt.p 0 ∧ pt.f 2 - pt.f 0 = pt.p 1 - 3 ∧ -(pt.f 1 + pt.f 2) = pt.p 2 ∧
    (0 : ℝ) ≤ pt.p 0 ∧ (0 : ℝ) ≤ pt.p 1 ∧ (0 : ℝ) ≤ pt.p 2 ∧ pt.p 2 ≤ (0 : ℝ) := by
  have hc := (satisfiesCoreConstraints_def triangleGrid triangleGrid.cap pt).mp hcore
  obtain ⟨hf0, hg0, hf1, hg1, hf2, hg2⟩ := triangleGrid_filters
  have hb0 := hc.2.1 0; rw [hf0, hg0, Finset.sum_pair (by decide), Finset.sum_empty] at hb0
  have hb1 := hc.2.1 1; rw [hf1, hg1, Finset.sum_singleton, Finset.sum_singleton] at hb1
  have hb2 := hc.2.1 2; rw [hf2, hg2, Finset.sum_empty, Finset.sum_pair (by decide)] at hb2
  exact ⟨by simpa using hc.1 1 (by decide), by simpa using hc.1 2 (by decide),
    by simpa using hb0, by simpa using hb1, by simpa using hb2,
    by simpa using (hc.2.2.1 0).1, by simpa using (hc.2.2.1 1).1,
    by simpa using (hc.2.2.1 2).1, by simpa using (hc.2.2.1 2).2⟩

private lemma triangleGrid_opf_of_vec (p θ f x : Fin 3 → ℝ) (S : Finset (Fin 3))
    (hfl : f 1 = 1 * (θ 0 - θ 2) ∧ f 2 = 2 * (θ 1 - θ 2) ∧ f 0 = x 0 * 1 * (θ 0 - θ 1) ∧ θ 0 = 0)
    (hb : f 0 + f 1 - 0 = p 0 - 0 ∧ f 2 - f 0 = p 1 - 3 ∧ 0 - (f 1 + f 2) = p 2 - 0)
    (hp : (0 ≤ p 0 ∧ p 0 ≤ 10) ∧ (0 ≤ p 1 ∧ p 1 ≤ 10) ∧ (0 ≤ p 2 ∧ p 2 ≤ 0))
    (hcap : (-x 0 * 1 ≤ f 0 ∧ f 0 ≤ x 0 * 1) ∧ (-10 ≤ f 1 ∧ f 1 ≤ 10) ∧ (-10 ≤ f 2 ∧ f 2 ≤ 10))
    (hx0 : x 0 = fixedSwitchVec triangleGrid S 0) (hx1 : x 1 = 1) (hx2 : x 2 = 1) :
    (⟨p, θ, f, x⟩ : SwitchingDispatch (Fin 3) (Fin 3)) ∈
      opfFeasibleSet triangleGrid triangleGrid.cap S := by
  have hx : x = fixedSwitchVec triangleGrid S :=
    funext (fin3_cases hx0 (hx1.trans (by rw [fixedSwitchVec_apply]; simp))
      (hx2.trans (by rw [fixedSwitchVec_apply]; simp)))
  obtain ⟨hf0, hg0, hf1, hg1, hf2, hg2⟩ := triangleGrid_filters
  rw [mem_opfFeasibleSet_iff, mem_minlpFeasibleSet_iff, satisfiesCoreConstraints_def]
  refine ⟨⟨⟨fin3_cases (fun h ↦ absurd (by decide) h) (fun _ ↦ hfl.1) (fun _ ↦ hfl.2.1),
    fin3_cases ?_ ?_ ?_, fin3_cases (by simpa using hp.1) (by simpa using hp.2.1)
      (by simpa using hp.2.2),
    fin3_cases (fun _ ↦ by simpa using hcap.1)
      (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide)),
    fin3_cases (fun h ↦ absurd (by decide) h)
      (fun _ ↦ by simpa using hcap.2.1) (fun _ ↦ by simpa using hcap.2.2), hfl.2.2.2⟩,
    fin3_cases (fun _ ↦ hfl.2.2.1) (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide)),
    hx ▸ isBinarySwitch_fixedSwitchVec triangleGrid S⟩, hx⟩
  · rw [hf0, hg0, Finset.sum_pair (by decide), Finset.sum_empty]; simpa using hb.1
  · rw [hf1, hg1, Finset.sum_singleton, Finset.sum_singleton]; simpa using hb.2.1
  · rw [hf2, hg2, Finset.sum_empty, Finset.sum_pair (by decide)]; simpa using hb.2.2

/-- Optimal all-connected DC-OPF dispatch on `triangleGrid` (`x = (1, 1, 1)`, cost `15`). -/
noncomputable def triangleConnectedDispatch : SwitchingDispatch (Fin 3) (Fin 3) :=
  ⟨![5 / 3, 4 / 3, 0], ![0, -1, -2 / 3], ![1, 2 / 3, -2 / 3], ![1, 1, 1]⟩

/-- Optimal DC-OTS dispatch on `triangleGrid` with switchable line `0` open (`cost = 3`). -/
noncomputable def triangleOptimalDispatch : SwitchingDispatch (Fin 3) (Fin 3) :=
  ⟨![3, 0, 0], ![0, -9 / 2, -3], ![0, 3, -3], ![0, 1, 1]⟩

/-- Boundary MINLP dispatch on `triangleGrid` achieving cost `4` with switchable line `0` open. -/
noncomputable def triangleTightBwdDispatch : SwitchingDispatch (Fin 3) (Fin 3) :=
  ⟨![26 / 9, 1 / 9, 0], ![0, -13 / 3, -26 / 9], ![0, 26 / 9, -26 / 9], ![0, 1, 1]⟩

/-- `triangleConnectedDispatch` is feasible for the all-connected DC-OPF problem on
`triangleGrid`. -/
theorem triangleConnectedDispatch_mem_opf :
    triangleConnectedDispatch ∈
      opfFeasibleSet triangleGrid triangleGrid.cap triangleGrid.switchable :=
  triangleGrid_opf_of_vec _ _ _ _ triangleGrid.switchable (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [fixedSwitchVec_apply]; simp) rfl rfl

/-- `triangleConnectedDispatch` incurs generation cost `15`. -/
theorem triangleConnectedDispatch_genCost :
    genCost triangleGrid triangleConnectedDispatch = 15 := by
  rw [genCost_def, Fin.sum_univ_three]; simp [triangleConnectedDispatch]; norm_num

/-- `triangleOptimalDispatch` is feasible for the nonconvex MINLP DC-OTS problem on
`triangleGrid`. -/
theorem triangleOptimalDispatch_mem_minlp :
    triangleOptimalDispatch ∈ minlpFeasibleSet triangleGrid triangleGrid.cap :=
  opfFeasibleSet_subset_minlp _ _ ∅ <| triangleGrid_opf_of_vec _ _ _ _ ∅ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by rw [fixedSwitchVec_apply]; simp) rfl rfl

/-- `triangleOptimalDispatch` achieves total generation cost `3`. -/
theorem triangleOptimalDispatch_genCost :
    genCost triangleGrid triangleOptimalDispatch = 3 := by
  rw [genCost_def, Fin.sum_univ_three]; simp [triangleOptimalDispatch]

private lemma triangleTightBwdDispatch_mem_minlp :
    triangleTightBwdDispatch ∈ minlpFeasibleSet triangleGrid triangleGrid.cap :=
  opfFeasibleSet_subset_minlp _ _ ∅ <| triangleGrid_opf_of_vec _ _ _ _ ∅ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by rw [fixedSwitchVec_apply]; simp) rfl rfl

/-- The all-connected DC-OPF cost on `triangleGrid` is `15`. -/
theorem triangleGrid_allConnectedOPFCost :
    allConnectedOPFCost triangleGrid triangleGrid.cap = 15 := by
  rw [allConnectedOPFCost_def, opfCost_def]
  apply le_antisymm
  · rw [← triangleConnectedDispatch_genCost]
    refine csInf_le ⟨0, ?_⟩ ⟨triangleConnectedDispatch, triangleConnectedDispatch_mem_opf, rfl⟩
    rintro _ ⟨pt, hpt, rfl⟩
    have heq := triangleGrid_core_equations ((mem_minlpFeasibleSet_iff _ _ pt).mp
      ((mem_opfFeasibleSet_iff _ _ _ pt).mp hpt).1).1
    rw [genCost_def, Fin.sum_univ_three, triangleGrid_cost]
    change 0 ≤ 1 * pt.p 0 + 10 * pt.p 1 + 5 * pt.p 2
    linarith [heq.2.2.2.2.2.1, heq.2.2.2.2.2.2.1, heq.2.2.2.2.2.2.2.1]
  · refine le_csInf ⟨15, triangleConnectedDispatch, triangleConnectedDispatch_mem_opf,
      triangleConnectedDispatch_genCost⟩ ?_
    rintro _ ⟨pt, hpt, rfl⟩; rw [mem_opfFeasibleSet_iff, mem_minlpFeasibleSet_iff] at hpt
    rcases hpt with ⟨⟨hcore, hflowS, _⟩, hx⟩
    have hc := (satisfiesCoreConstraints_def triangleGrid triangleGrid.cap pt).mp hcore
    have heq := triangleGrid_core_equations hcore
    have hx0 : pt.x 0 = 1 := by rw [congrFun hx 0, fixedSwitchVec_apply]; simp
    have hfl0 : pt.f 0 = pt.theta 0 - pt.theta 1 := by
      have h := hflowS 0 (by decide); rw [hx0] at h; simpa using h
    have hcap0 : pt.f 0 ≤ 1 := by
      have h := (hc.2.2.2.1 0 (by decide)).2; rw [hx0] at h; simpa using h
    rw [genCost_def, Fin.sum_univ_three, triangleGrid_cost]
    change 15 ≤ 1 * pt.p 0 + 10 * pt.p 1 + 5 * pt.p 2
    linarith [heq.1, heq.2.1, heq.2.2.1, heq.2.2.2.1, heq.2.2.2.2.1,
      heq.2.2.2.2.2.2.2.1, heq.2.2.2.2.2.2.2.2]

/-- The optimal DC-OTS generation cost on `triangleGrid` is `3`. -/
theorem triangleGrid_otsOptCost : otsOptCost triangleGrid triangleGrid.cap = 3 := by
  apply le_antisymm
  · rw [← triangleOptimalDispatch_genCost]
    exact otsOptCost_le triangleGrid_nonSwitchableGraph_connected triangleOptimalDispatch_mem_minlp
  · rw [otsOptCost_def]
    refine le_csInf ⟨3, triangleOptimalDispatch, triangleOptimalDispatch_mem_minlp,
      triangleOptimalDispatch_genCost⟩ ?_
    rintro _ ⟨pt, hpt, rfl⟩
    have hcore := ((mem_minlpFeasibleSet_iff triangleGrid triangleGrid.cap pt).mp hpt).1
    have heq := triangleGrid_core_equations hcore
    have hsum : pt.p 0 + pt.p 1 + pt.p 2 = 3 := by
      have h := sum_p_eq_sum_load hcore
      simp only [Fin.sum_univ_three, triangleGrid_load] at h; norm_num at h; linarith
    rw [genCost_def, Fin.sum_univ_three, triangleGrid_cost]
    change 3 ≤ 1 * pt.p 0 + 10 * pt.p 1 + 5 * pt.p 2
    linarith [heq.2.2.2.2.2.2.1, heq.2.2.2.2.2.2.2.1, heq.2.2.2.2.2.2.2.2]

/-- Strict separation between optimal DC-OTS cost, all-connected DC-OPF cost, and naive cost
bound on `triangleGrid`: `3 < 15 < 30`. -/
theorem triangleGrid_strict_cost_hierarchy :
    otsOptCost triangleGrid triangleGrid.cap <
      allConnectedOPFCost triangleGrid triangleGrid.cap ∧
    allConnectedOPFCost triangleGrid triangleGrid.cap < naiveCostBound triangleGrid := by
  rw [triangleGrid_otsOptCost, triangleGrid_allConnectedOPFCost, triangleGrid_naiveCostBound]
  norm_num

/-- Joint satisfiability of all standing hypotheses on `triangleGrid` with `cBar = 4`. -/
theorem triangleGrid_joint_standing_hypotheses :
    triangleGrid.nonSwitchableGraph.Connected ∧
    triangleGrid.cap.fwd = triangleGrid.cap.bwd ∧
    (∀ e : Fin 3, 0 < triangleGrid.cap.fwd e) ∧
    (opfFeasibleSet triangleGrid triangleGrid.cap triangleGrid.switchable).Nonempty ∧
    (costSublevelMINLP triangleGrid 4).Nonempty :=
  ⟨triangleGrid_nonSwitchableGraph_connected, triangleGrid_cap_symm, triangleGrid_cap_fwd_pos,
    ⟨triangleConnectedDispatch, triangleConnectedDispatch_mem_opf⟩,
    ⟨triangleOptimalDispatch, (mem_costSublevelMINLP_iff triangleGrid 4 _).mpr
      ⟨triangleOptimalDispatch_mem_minlp, by rw [triangleOptimalDispatch_genCost]; norm_num⟩⟩⟩

private noncomputable abbrev triangleBmSlice : Set (SwitchingDispatch (Fin 3) (Fin 3)) :=
  relaxedSet triangleGrid triangleGrid.cap (spBounds triangleGrid triangleGrid.cap) ∩
    switchOffSet triangleGrid 0 ∩ costSet triangleGrid 4

private lemma triangleGrid_mem_bmSlice {pt : SwitchingDispatch (Fin 3) (Fin 3)}
    (hminlp : pt ∈ minlpFeasibleSet triangleGrid triangleGrid.cap) (hx0 : pt.x 0 = 0)
    (hcost : genCost triangleGrid pt ≤ 4) : pt ∈ triangleBmSlice :=
  ⟨⟨minlpFeasibleSet_subset_relaxedSet
      (isValidBigM_spBounds triangleGrid_nonSwitchableGraph_connected triangleGrid.cap) hminlp,
    (mem_switchOffSet_iff triangleGrid 0 pt).mpr hx0⟩,
    (mem_costSet_iff triangleGrid 4 pt).mpr hcost⟩

private lemma triangleOptimalDispatch_mem_bmSlice : triangleOptimalDispatch ∈ triangleBmSlice :=
  triangleGrid_mem_bmSlice triangleOptimalDispatch_mem_minlp rfl
    (by rw [triangleOptimalDispatch_genCost]; norm_num)

private lemma triangleTightBwdDispatch_mem_bmSlice : triangleTightBwdDispatch ∈ triangleBmSlice :=
  triangleGrid_mem_bmSlice triangleTightBwdDispatch_mem_minlp rfl
    (by rw [genCost_def, Fin.sum_univ_three]; simp [triangleTightBwdDispatch]; norm_num)

private lemma triangleGrid_bmSlice_angle_bounds {pt : SwitchingDispatch (Fin 3) (Fin 3)}
    (hpt : pt ∈ triangleBmSlice) :
    pt.theta 0 - pt.theta 1 ≤ 9 / 2 ∧ pt.theta 1 - pt.theta 0 ≤ -13 / 3 := by
  have hrel := (mem_relaxedSet_iff triangleGrid triangleGrid.cap
    (spBounds triangleGrid triangleGrid.cap) pt).mp hpt.1.1
  have hc := (satisfiesCoreConstraints_def triangleGrid triangleGrid.cap pt).mp hrel.1
  have heq := triangleGrid_core_equations hrel.1
  have hx0 : pt.x 0 = 0 := (mem_switchOffSet_iff triangleGrid 0 pt).mp hpt.1.2
  have hcost : genCost triangleGrid pt ≤ 4 := (mem_costSet_iff triangleGrid 4 pt).mp hpt.2
  have hf0_zero : pt.f 0 = 0 := by
    have h := hc.2.2.2.1 0 (by decide); rw [hx0] at h; linarith [h.1, h.2]
  rw [genCost_def, Fin.sum_univ_three, triangleGrid_cost] at hcost
  change 1 * pt.p 0 + 10 * pt.p 1 + 5 * pt.p 2 ≤ 4 at hcost
  constructor <;>
    linarith [heq.1, heq.2.1, heq.2.2.1, heq.2.2.2.1, heq.2.2.2.2.1,
      heq.2.2.2.2.2.2.1, heq.2.2.2.2.2.2.2.1, heq.2.2.2.2.2.2.2.2]

private lemma triangleGrid_bmUpdate_sSup (dir : SwitchingDispatch (Fin 3) (Fin 3) → ℝ)
    (w : SwitchingDispatch (Fin 3) (Fin 3)) (v : ℝ) (hw : w ∈ triangleBmSlice)
    (hval : dir w = v) (hub : ∀ pt ∈ triangleBmSlice, dir pt ≤ v)
    (hbdd : BddAbove (dir '' triangleBmSlice)) : sSup (dir '' triangleBmSlice) = v :=
  le_antisymm (csSup_le ⟨v, w, hw, hval⟩ (by rintro _ ⟨pt, hpt, rfl⟩; exact hub pt hpt))
    (hval ▸ le_csSup hbdd ⟨w, hw, rfl⟩)

/-- Forward cost-tightened big-M bound on switchable line `0` of `triangleGrid` at `cBar = 4`:
`ℬℳ(F^0, 𝒮𝒫(F^0), 4)_{01} = 9 / 2`. -/
theorem triangleGrid_bmUpdate_fwd_zero :
    (bmUpdate triangleGrid triangleGrid.cap (spBounds triangleGrid triangleGrid.cap) 4).fwd 0 =
      9 / 2 := by
  have hbdd := bddAbove_bmUpdate_fwd triangleGrid_nonSwitchableGraph_connected triangleGrid.cap
    (spBounds triangleGrid triangleGrid.cap) 0 4
  simp only [triangleGrid_src, triangleGrid_dst] at hbdd
  rw [bmUpdate_fwd, triangleGrid_src, triangleGrid_dst, triangleGrid_susceptance]
  change (1 : ℝ) *
    sSup ((fun pt : SwitchingDispatch (Fin 3) (Fin 3) ↦ pt.theta 0 - pt.theta 1) '' _) = 9 / 2
  rw [one_mul]; exact triangleGrid_bmUpdate_sSup _ triangleOptimalDispatch (9 / 2)
    triangleOptimalDispatch_mem_bmSlice (by simp [triangleOptimalDispatch]; norm_num)
    (fun _ h ↦ (triangleGrid_bmSlice_angle_bounds h).1) hbdd

/-- Backward cost-tightened big-M bound on switchable line `0` of `triangleGrid` at `cBar = 4`:
`ℬℳ(F^0, 𝒮𝒫(F^0), 4)_{10} = -13 / 3`. -/
theorem triangleGrid_bmUpdate_bwd_zero :
    (bmUpdate triangleGrid triangleGrid.cap (spBounds triangleGrid triangleGrid.cap) 4).bwd 0 =
      -13 / 3 := by
  have hbdd := bddAbove_bmUpdate_bwd triangleGrid_nonSwitchableGraph_connected triangleGrid.cap
    (spBounds triangleGrid triangleGrid.cap) 0 4
  simp only [triangleGrid_src, triangleGrid_dst] at hbdd
  rw [bmUpdate_bwd, triangleGrid_src, triangleGrid_dst, triangleGrid_susceptance]
  change (1 : ℝ) *
    sSup ((fun pt : SwitchingDispatch (Fin 3) (Fin 3) ↦ pt.theta 1 - pt.theta 0) '' _) = -13 / 3
  rw [one_mul]; exact triangleGrid_bmUpdate_sSup _ triangleTightBwdDispatch (-13 / 3)
    triangleTightBwdDispatch_mem_bmSlice (by simp [triangleTightBwdDispatch])
    (fun _ h ↦ (triangleGrid_bmSlice_angle_bounds h).2) hbdd

/-- Cost-driven bound tightening `ℬℳ` yields strictly asymmetric directional big-Ms
(`9 / 2 ≠ -13 / 3`) from symmetric capacities and shortest-path big-Ms. -/
theorem triangleGrid_bmUpdate_asymmetric :
    (bmUpdate triangleGrid triangleGrid.cap
        (spBounds triangleGrid triangleGrid.cap) 4).fwd 0 ≠
      (bmUpdate triangleGrid triangleGrid.cap
        (spBounds triangleGrid triangleGrid.cap) 4).bwd 0 := by
  rw [triangleGrid_bmUpdate_fwd_zero, triangleGrid_bmUpdate_bwd_zero]; norm_num

/-- `ℬℳ(F^0, 𝒮𝒫(F^0), 4)` strictly tightens both directional big-M bounds on switchable line `0`
compared to Fattahi et al.'s shortest-path bounds (`9/2 < 15` and `-13/3 < 15`). -/
theorem triangleGrid_bmUpdate_strict_tightening :
    (bmUpdate triangleGrid triangleGrid.cap (spBounds triangleGrid triangleGrid.cap) 4).fwd 0 <
      (spBounds triangleGrid triangleGrid.cap).fwd 0 ∧
    (bmUpdate triangleGrid triangleGrid.cap (spBounds triangleGrid triangleGrid.cap) 4).bwd 0 <
      (spBounds triangleGrid triangleGrid.cap).bwd 0 := by
  rw [triangleGrid_bmUpdate_fwd_zero, triangleGrid_bmUpdate_bwd_zero,
    triangleGrid_spBounds_zero.1, triangleGrid_spBounds_zero.2]; norm_num

/-- Relative big-M range `\delta^M_0` of `ℬℳ(F^0, 𝒮𝒫(F^0), 4)` on `triangleGrid` is `5 / 9 %`,
down from `100%` for `𝒮𝒫(F^0)`. -/
theorem triangleGrid_relBigMRange_bmUpdate :
    relBigMRange triangleGrid
      (bmUpdate triangleGrid triangleGrid.cap (spBounds triangleGrid triangleGrid.cap) 4) 0 =
      5 / 9 := by
  rw [relBigMRange_apply, triangleGrid_bmUpdate_fwd_zero, triangleGrid_bmUpdate_bwd_zero,
    triangleGrid_spBounds_zero.1]; norm_num

/-- Average relative big-M range `\Delta^M` strictly decreases under cost-driven tightening on
`triangleGrid` (`5 / 9 < 100`). -/
theorem triangleGrid_avgRelBigMRange_strict_lt :
    avgRelBigMRange triangleGrid
      (bmUpdate triangleGrid triangleGrid.cap (spBounds triangleGrid triangleGrid.cap) 4) <
      avgRelBigMRange triangleGrid (spBounds triangleGrid triangleGrid.cap) := by
  have hbase : avgRelBigMRange triangleGrid (spBounds triangleGrid triangleGrid.cap) = 100 :=
    avgRelBigMRange_spBounds_eq_hundred triangleGrid_nonSwitchableGraph_connected
      triangleGrid_cap_symm ⟨0, by decide⟩
      (fin3_cases (fun _ ↦ by rw [triangleGrid_spBounds_zero.1]; norm_num)
        (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide)))
  rw [hbase, avgRelBigMRange_def, triangleGrid_switchable, Finset.sum_singleton,
    Finset.card_singleton, Nat.cast_one, div_one, triangleGrid_relBigMRange_bmUpdate]; norm_num

end TriangleNetwork

section AlgorithmJointWitness

/-- Joint satisfiability on `triangleGrid` (with `cBar = allConnectedOPFCost = 15`) of every
slice-nonemptiness, positivity, and cost-sublevel hypothesis required by `algIter_antitone`,
`btRC_le_spRC`, `btRC_le_btOC`, `btRC_avgRelBigMRange_le_spRC`, `algIter_optCost_eq`, and
`seqBTRCIter_optCost_eq`, for all variants `v` and all iterations `k, K : ℕ`. -/
theorem triangleGrid_alg_joint_hypotheses :
    let cBar := allConnectedOPFCost triangleGrid triangleGrid.cap
    (costSublevelMINLP triangleGrid cBar).Nonempty ∧
    (∀ e ∈ triangleGrid.switchable, 0 < (spBounds triangleGrid triangleGrid.cap).fwd e) ∧
    (∀ (v : TighteningVariant) (k : ℕ) (e : Fin 3), e ∈ triangleGrid.switchable →
      (relaxedSet triangleGrid (algIter triangleGrid cBar v k).1
          (algIter triangleGrid cBar v k).2 ∩
        switchOffSet triangleGrid e ∩ costSet triangleGrid cBar).Nonempty) ∧
    (∀ (v : TighteningVariant) (k : ℕ) (e : Fin 3),
      (relaxedSet triangleGrid (algIter triangleGrid cBar v k).1
          (algIter triangleGrid cBar v k).2 ∩
        switchOnSet triangleGrid e ∩ costSet triangleGrid cBar).Nonempty) ∧
    (∀ (v : TighteningVariant) (K : ℕ),
      sInf (genCost triangleGrid '' mipFeasibleSet triangleGrid
          (algIter triangleGrid cBar v K).1 (algIter triangleGrid cBar v K).2) = 3) ∧
    (∀ K : ℕ,
      sInf (genCost triangleGrid '' mipFeasibleSet triangleGrid
          (seqBTRCIter triangleGrid cBar [0, 1, 2] [0] K).1
          (seqBTRCIter triangleGrid cBar [0, 1, 2] [0] K).2) = 3) := by
  intro cBar
  have hcBar : cBar = 15 := triangleGrid_allConnectedOPFCost
  have hopt : triangleOptimalDispatch ∈ costSublevelMINLP triangleGrid cBar :=
    (mem_costSublevelMINLP_iff _ _ _).mpr
      ⟨triangleOptimalDispatch_mem_minlp, by rw [triangleOptimalDispatch_genCost, hcBar]; norm_num⟩
  have hcon : triangleConnectedDispatch ∈ costSublevelMINLP triangleGrid cBar :=
    (mem_costSublevelMINLP_iff _ _ _).mpr
      ⟨opfFeasibleSet_subset_minlp _ _ _ triangleConnectedDispatch_mem_opf,
        by rw [triangleConnectedDispatch_genCost, hcBar]⟩
  have hne : (costSublevelMINLP triangleGrid cBar).Nonempty := ⟨triangleOptimalDispatch, hopt⟩
  refine ⟨hne, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    have he0 : e = 0 := by
      rw [triangleGrid_switchable, Finset.mem_singleton] at he; exact he
    rw [he0, triangleGrid_spBounds_zero.1]; norm_num
  · intro v k e he
    have he0 : e = 0 := by
      rw [triangleGrid_switchable, Finset.mem_singleton] at he; exact he
    have hmip := (algIter_preserves_costSublevel
      triangleGrid_nonSwitchableGraph_connected cBar v k).2 hopt
    refine ⟨triangleOptimalDispatch,
      ⟨((mem_mipFeasibleSet_iff _ _ _ _).mp hmip).1,
        (mem_switchOffSet_iff _ _ _).mpr (by rw [he0]; rfl)⟩,
      (mem_costSet_iff _ _ _).mpr ((mem_costSublevelMINLP_iff _ _ _).mp hopt).2⟩
  · intro v k e
    have hmip := (algIter_preserves_costSublevel
      triangleGrid_nonSwitchableGraph_connected cBar v k).2 hcon
    refine ⟨triangleConnectedDispatch,
      ⟨((mem_mipFeasibleSet_iff _ _ _ _).mp hmip).1,
        (mem_switchOnSet_iff _ _ _).mpr fun he ↦ ?_⟩,
      (mem_costSet_iff _ _ _).mpr ((mem_costSublevelMINLP_iff _ _ _).mp hcon).2⟩
    have he0 : e = 0 := by
      rw [triangleGrid_switchable, Finset.mem_singleton] at he; exact he
    rw [he0]; rfl
  · intro v K
    rw [algIter_optCost_eq triangleGrid_nonSwitchableGraph_connected hne v K,
      triangleGrid_otsOptCost]
  · intro K
    rw [seqBTRCIter_optCost_eq triangleGrid_nonSwitchableGraph_connected hne [0, 1, 2] [0] K,
      triangleGrid_otsOptCost]

end AlgorithmJointWitness

end Papers.arxiv_2306_02784
