module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel M. Müller, Henry W. J. Reeve,
   Timothy I. Cannings, Richard J. Samworth, "Isotonic subgroup selection", arXiv:2305.04852
   (v1), https://arxiv.org/abs/2305.04852. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04852.Defs
public import Papers.arxiv_2305_04852.LowerBoundBase
public import Papers.arxiv_2305_04852.Validity

/-!
# Meijer–Goeman DAG Testing Procedure, Order Invariance, and Type I Validity

This module formalizes Appendix C.1 of Müller, Reeve, Cannings, and Samworth (`arXiv:2305.04852`),
proved under standard Lean axioms:

1. The iterative one-way logical-relation DAG multiple-testing procedure of Meijer and Goeman
   (Algorithm 3, `\label{algo:MG}`) in both its all-parent (`ω = 0`) and any-parent (`ω = 1`)
   variants, together with order-free DAG inflow recursion (`mgInFlow`) and reverse-topological
   order invariance of inner budget propagation (`mgInnerBudgetWithOrder_eq_of_isReverseTopoOrder`).
2. Nonnegativity and exact total budget conservation (`sum_mgBudget_eq`, `sum_mgBudget_le`),
   Goeman–Solari monotonicity on `G`-lower true-null sets (`mgInFlow_le_of_isGLower`,
   `mgBudget_le_of_isGLower`), FWER validity (`fwer_rMG_of_isDAG`, `controlsFWEROnDAG_rMG`), Borel
   measurability (`isBorelSelectionRule_mgSelectionSet`), conditional/marginal Type I error control
   (`condSampleMeasure_mgSelectionSet_subset_superLevelSet_ge`,
   `sampleMeasure_mgSelectionSet_subset_superLevelSet_ge`), and membership in
   `upperHullControlSets n m hm τ α (classMon d σ)`
   (`mgSelectionSet_mem_upperHullControlSets_classMon`).

## Main declarations

* `Papers.«arxiv-2305.04852».mgLeafBudget`, `Papers.«arxiv-2305.04852».mgInnerStep`,
  `Papers.«arxiv-2305.04852».mgInnerBudgetAtStep`,
  `Papers.«arxiv-2305.04852».mgInnerBudgetWithOrder`,
  `Papers.«arxiv-2305.04852».mgInFlow`,
  `Papers.«arxiv-2305.04852».mgInnerBudgetWithOrder_eq_of_isReverseTopoOrder`:
  initial leaf budget allocation, inner propagation step, order-free DAG inflow recursion, and
  reverse-topological-order invariance of Algorithm 3.
* `Papers.«arxiv-2305.04852».mgBudget`, `Papers.«arxiv-2305.04852».mgOuterStep`,
  `Papers.«arxiv-2305.04852».rMG`, `Papers.«arxiv-2305.04852».mgSelectionSet`:
  Meijer–Goeman node budgets, outer rejection iteration, DAG testing procedure
  `\mathcal{R}^{\mathrm{MG}, \omega, \bm{v}}_\alpha`, and selection set
  `\hat{A}^{\mathrm{ISS}, \omega, \bm{v}}_{\sigma, \tau, \alpha, m}`.
* `Papers.«arxiv-2305.04852».controlsFWEROnDAG_rMG`,
  `Papers.«arxiv-2305.04852».isBorelSelectionRule_mgSelectionSet`,
  `Papers.«arxiv-2305.04852».condSampleMeasure_mgSelectionSet_subset_superLevelSet_ge`,
  `Papers.«arxiv-2305.04852».mgSelectionSet_mem_upperHullControlSets_classMon`:
  FWER validity and conditional/marginal Type I error control of `rMG` and `mgSelectionSet`.
* `Papers.«arxiv-2305.04852».mgOriginA`, `Papers.«arxiv-2305.04852».mgBoxA`,
  `Papers.«arxiv-2305.04852».mgGridAtom`, `Papers.«arxiv-2305.04852».mgMarginal`,
  `Papers.«arxiv-2305.04852».mgRegFun`, `Papers.«arxiv-2305.04852».mgLaw`:
  Appendix C.2 covariate superlevel box `A`, discrete grid atoms `z_j`, marginal law `\mu_q`,
  regression function `\eta_{q, M}`, and joint law `P_{q, M}`.

## Source correspondence

* Appendix C.1 (`ISS.tex` lines 2184–2258) & Appendix C.2 (`ISS.tex` lines 2430–2448, 2692):
  - Reverse topological ordering invariance (line 2186):
    `mgInnerBudgetWithOrder_eq_of_isReverseTopoOrder`.
  - Selection set `\hat{A}^{\mathrm{ISS}, \omega, \bm{v}}` and Type I error control
    (lines 2188–2194, 2692): `mgSelectionSet`, `controlsFWEROnDAG_rMG`,
    `condSampleMeasure_mgSelectionSet_subset_superLevelSet_ge`,
    `mgSelectionSet_mem_upperHullControlSets_classMon`.
  - Algorithm 3 (`\label{algo:MG}`, lines 2204–2258): `mgLeafBudget`, `mgInnerStep`,
    `mgInnerBudgetAtStep`, `mgInnerBudgetWithOrder`, `mgBudget`, `mgOuterStep`, `rMG`.
  - Covariate marginal `\mu_q`, atoms `z_j`, box `A`, and law `P_{q, M}` (lines 2430–2448):
    `mgOriginA`, `mgBoxA`, `mgGridAtom`, `mgMarginal`, `mgRegFun`, `mgLaw`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_04852

/-! ### Section 1: Algorithm 3 (`rMG`), Order-Free Inflow, and Reverse-Topological Invariance -/

/-- Initial leaf `\alpha`-budget `\alpha_{\ell, 0}^\omega(i)` in Algorithm 3, splitting `\alpha`
across unrejected leaves `S_{\mathrm{L}} = L(G) \setminus R` proportionally to `v`. -/
noncomputable def mgLeafBudget {m : ℕ} (α : ℝ) (v : Fin m → ℝ) (G : WeightedDigraph m)
    (R : Finset (Fin m)) (i : Fin m) : ℝ :=
  let S_L := G.leaves \ R
  if i ∈ S_L then α * v i / ∑ i' ∈ S_L, v i' else 0

lemma mgLeafBudget_def {m : ℕ} (α : ℝ) (v : Fin m → ℝ) (G : WeightedDigraph m)
    (R : Finset (Fin m)) (i : Fin m) :
    mgLeafBudget α v G R i =
      let S_L := G.leaves \ R
      if i ∈ S_L then α * v i / ∑ i' ∈ S_L, v i' else 0 := by rfl

/-- Single inner budget-propagation step of Algorithm 3 at node `i : Fin m` for variant
`ω : Fin 2` (`0` = all-parent variant, `1` = any-parent variant). -/
noncomputable def mgInnerStep {m : ℕ} (ω : Fin 2) (G : WeightedDigraph m) (R : Finset (Fin m))
    (i : Fin m) (b : Fin m → ℝ) (j : Fin m) : ℝ :=
  let R_P := G.parents i ∩ R
  let S_P := G.parents i \ R
  if S_P.Nonempty then
    if j = i then
      if ω = 0 then 0 else (R_P.card : ℝ) * (b i / ((G.parents i).card : ℝ))
    else if j ∈ S_P then
      if ω = 0 then b j + b i / (S_P.card : ℝ)
      else b j + b i / ((G.parents i).card : ℝ)
    else b j
  else b j

lemma mgInnerStep_def {m : ℕ} (ω : Fin 2) (G : WeightedDigraph m) (R : Finset (Fin m))
    (i : Fin m) (b : Fin m → ℝ) (j : Fin m) :
    mgInnerStep ω G R i b j =
      let R_P := G.parents i ∩ R
      let S_P := G.parents i \ R
      if S_P.Nonempty then
        if j = i then
          if ω = 0 then 0 else (R_P.card : ℝ) * (b i / ((G.parents i).card : ℝ))
        else if j ∈ S_P then
          if ω = 0 then b j + b i / (S_P.card : ℝ)
          else b j + b i / ((G.parents i).card : ℝ)
        else b j
      else b j := by rfl

/-- Intermediate inner-loop budget vector `\alpha_{\ell, k}^\omega` after `k` steps along `π`. -/
noncomputable def mgInnerBudgetAtStep {m : ℕ} (ω : Fin 2) (α : ℝ) (v : Fin m → ℝ)
    (G : WeightedDigraph m) (R : Finset (Fin m)) (π : Equiv.Perm (Fin m)) : ℕ → Fin m → ℝ
  | 0 => mgLeafBudget α v G R
  | k + 1 =>
    if hk : k < m then
      mgInnerStep ω G R (π.symm ⟨k, hk⟩) (mgInnerBudgetAtStep ω α v G R π k)
    else
      mgInnerBudgetAtStep ω α v G R π k

@[simp]
lemma mgInnerBudgetAtStep_zero {m : ℕ} (ω : Fin 2) (α : ℝ) (v : Fin m → ℝ)
    (G : WeightedDigraph m) (R : Finset (Fin m)) (π : Equiv.Perm (Fin m)) :
    mgInnerBudgetAtStep ω α v G R π 0 = mgLeafBudget α v G R := by rfl

lemma mgInnerBudgetAtStep_succ_of_lt {m : ℕ} (ω : Fin 2) (α : ℝ) (v : Fin m → ℝ)
    (G : WeightedDigraph m) (R : Finset (Fin m)) (π : Equiv.Perm (Fin m)) {k : ℕ} (hk : k < m) :
    mgInnerBudgetAtStep ω α v G R π (k + 1) =
      mgInnerStep ω G R (π.symm ⟨k, hk⟩) (mgInnerBudgetAtStep ω α v G R π k) := by
  simp [mgInnerBudgetAtStep, hk]

/-- Terminal inner-loop budget vector `\alpha_\ell^\omega = \alpha_{\ell, m}^\omega` along `π`. -/
noncomputable def mgInnerBudgetWithOrder {m : ℕ} (ω : Fin 2) (α : ℝ) (v : Fin m → ℝ)
    (G : WeightedDigraph m) (R : Finset (Fin m)) (π : Equiv.Perm (Fin m)) : Fin m → ℝ :=
  mgInnerBudgetAtStep ω α v G R π m

lemma mgInnerBudgetWithOrder_def {m : ℕ} (ω : Fin 2) (α : ℝ) (v : Fin m → ℝ)
    (G : WeightedDigraph m) (R : Finset (Fin m)) (π : Equiv.Perm (Fin m)) :
    mgInnerBudgetWithOrder ω α v G R π = mgInnerBudgetAtStep ω α v G R π m := by rfl

/-- Fraction of a child node `c`'s budget transmitted to each unrejected parent of `c`. -/
noncomputable def mgEdgeShare {m : ℕ} (ω : Fin 2) (G : WeightedDigraph m) (R : Finset (Fin m))
    (c : Fin m) : ℝ :=
  if ω = 0 then 1 / (((G.parents c \ R).card : ℝ))
  else 1 / (((G.parents c).card : ℝ))

lemma mgEdgeShare_def {m : ℕ} (ω : Fin 2) (G : WeightedDigraph m) (R : Finset (Fin m))
    (c : Fin m) :
    mgEdgeShare ω G R c =
      if ω = 0 then 1 / (((G.parents c \ R).card : ℝ))
      else 1 / (((G.parents c).card : ℝ)) := by rfl

private lemma card_descendants_lt_of_mem_children {m : ℕ} {G : WeightedDigraph m} (hG : IsDAG G)
    {u c : Fin m} (hc : c ∈ G.children u) :
    (G.descendants c).card < (G.descendants u).card := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ?_)
  · exact fun _ hw ↦ WeightedDigraph.descendants_trans (G.children_subset_descendants u hc) hw
  · exact ⟨c, G.children_subset_descendants u hc, hG.not_mem_descendants_self c⟩

/-- Order-free cumulative budget reaching node `u` in a DAG `G` prior to `u` distributing its own
budget to its parents (zero when `¬IsDAG G`). -/
noncomputable def mgInFlow {m : ℕ} (ω : Fin 2) (α : ℝ) (v : Fin m → ℝ) (G : WeightedDigraph m)
    (R : Finset (Fin m)) (u : Fin m) : ℝ := by
  classical
  exact if hG : IsDAG G then
    WellFounded.fix (measure (fun i : Fin m ↦ (G.descendants i).card)).wf
      (fun i rec ↦
        mgLeafBudget α v G R i +
          if i ∈ R then 0
          else ∑ c : {c // c ∈ G.children i},
            mgEdgeShare ω G R c.1 * rec c.1 (card_descendants_lt_of_mem_children hG c.2)) u
  else 0

/-- Unfolding equation for `mgInFlow` on any DAG `G`. -/
lemma mgInFlow_eq {m : ℕ} (ω : Fin 2) (α : ℝ) (v : Fin m → ℝ) {G : WeightedDigraph m}
    (hG : IsDAG G) (R : Finset (Fin m)) (u : Fin m) :
    mgInFlow ω α v G R u =
      mgLeafBudget α v G R u +
        if u ∈ R then 0
        else ∑ c ∈ G.children u, mgEdgeShare ω G R c * mgInFlow ω α v G R c := by
  classical
  let F : ∀ i : Fin m, (∀ c : Fin m, (G.descendants c).card < (G.descendants i).card → ℝ) → ℝ :=
    fun i rec ↦
      mgLeafBudget α v G R i +
        if i ∈ R then 0
        else ∑ c : {c // c ∈ G.children i},
          mgEdgeShare ω G R c.1 * rec c.1 (card_descendants_lt_of_mem_children hG c.2)
  have hdef : ∀ x : Fin m,
      mgInFlow ω α v G R x =
        WellFounded.fix (measure (fun i : Fin m ↦ (G.descendants i).card)).wf F x := fun x ↦ by
    unfold mgInFlow
    exact dite_eq_left_of_eq_true (eq_true hG)
  rw [hdef u, WellFounded.fix_eq _ F u]
  dsimp only [F]
  congr 1
  split_ifs
  · rfl
  · rw [← Finset.sum_coe_sort (G.children u)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hdef c.1]

private noncomputable def mgPostFlow {m : ℕ} (ω : Fin 2) (α : ℝ) (v : Fin m → ℝ)
    (G : WeightedDigraph m) (R : Finset (Fin m)) (u : Fin m) : ℝ :=
  let R_P := G.parents u ∩ R
  let S_P := G.parents u \ R
  if S_P.Nonempty then
    if ω = 0 then 0
    else (R_P.card : ℝ) * (mgInFlow ω α v G R u / ((G.parents u).card : ℝ))
  else mgInFlow ω α v G R u

private lemma mgInnerBudgetAtStep_characterization {m : ℕ} (ω : Fin 2) (α : ℝ) (v : Fin m → ℝ)
    {G : WeightedDigraph m} (hG : IsDAG G) (R : Finset (Fin m)) {π : Equiv.Perm (Fin m)}
    (hπ : IsReverseTopoOrder G π) :
    (∀ u : Fin m, mgInnerBudgetAtStep ω α v G R π (π u).val u = mgInFlow ω α v G R u) ∧
      ∀ u : Fin m, ∀ k : ℕ, (π u).val < k → k ≤ m →
        mgInnerBudgetAtStep ω α v G R π k u = mgPostFlow ω α v G R u := by
  classical
  have hπ' := (isReverseTopoOrder_def G π).mp hπ
  have hpartial : ∀ (r : ℕ) (u : Fin m), (π u).val = r →
      (∀ k ≤ (π u).val,
        mgInnerBudgetAtStep ω α v G R π k u =
          mgLeafBudget α v G R u +
            if u ∈ R then 0
            else ∑ c ∈ (G.children u).filter (fun c ↦ (π c).val < k),
              mgEdgeShare ω G R c * mgInFlow ω α v G R c) ∧
      mgInnerBudgetAtStep ω α v G R π (π u).val u = mgInFlow ω α v G R u := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro u hur
      have hk_step : ∀ k ≤ (π u).val,
          mgInnerBudgetAtStep ω α v G R π k u =
            mgLeafBudget α v G R u +
              if u ∈ R then 0
              else ∑ c ∈ (G.children u).filter (fun c ↦ (π c).val < k),
                mgEdgeShare ω G R c * mgInFlow ω α v G R c := by
        intro k hk_le
        induction k with
        | zero => simp
        | succ k ihk =>
          have hk_lt_u : k < (π u).val := Nat.lt_of_succ_le hk_le
          have hk_lt_m : k < m := hk_lt_u.trans (π u).isLt
          let w := π.symm ⟨k, hk_lt_m⟩
          have hπw : (π w).val = k := by simp [w]
          have hwu : u ≠ w := fun h ↦ by subst h; omega
          have hstep_eq : mgInnerBudgetAtStep ω α v G R π (k + 1) u =
              mgInnerStep ω G R w (mgInnerBudgetAtStep ω α v G R π k) u := by
            rw [mgInnerBudgetAtStep_succ_of_lt ω α v G R π hk_lt_m]
          rw [hstep_eq]
          by_cases huR : u ∈ R
          · have hnot_SP : u ∉ G.parents w \ R := fun hm ↦ (Finset.mem_sdiff.mp hm).2 huR
            have hinner : mgInnerStep ω G R w (mgInnerBudgetAtStep ω α v G R π k) u =
                mgInnerBudgetAtStep ω α v G R π k u := by
              rw [mgInnerStep_def]; dsimp only
              split_ifs <;> simp_all
            rw [hinner, ihk hk_lt_u.le]
            simp [huR]
          · by_cases hwc : w ∈ G.children u
            · have hu_SP : u ∈ G.parents w \ R :=
                Finset.mem_sdiff.mpr ⟨WeightedDigraph.mem_parents_iff.mpr
                  (WeightedDigraph.mem_children_iff.mp hwc), huR⟩
              have hSP_ne : (G.parents w \ R).Nonempty := ⟨u, hu_SP⟩
              have hw_inflow : mgInnerBudgetAtStep ω α v G R π k w = mgInFlow ω α v G R w := by
                rw [← hπw]; exact (ih k (hur ▸ hk_lt_u) w hπw).2
              have hfilt : (G.children u).filter (fun c ↦ (π c).val < k + 1) =
                  insert w ((G.children u).filter (fun c ↦ (π c).val < k)) := by
                ext c; simp only [Finset.mem_filter, Finset.mem_insert]
                refine ⟨fun ⟨hc, hlt⟩ ↦ ?_, ?_⟩
                · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with heq | hlt'
                  · exact Or.inl (π.injective (Fin.ext (by omega)))
                  · exact Or.inr ⟨hc, hlt'⟩
                · rintro (rfl | ⟨hc, hlt⟩)
                  · exact ⟨hwc, by omega⟩
                  · exact ⟨hc, Nat.lt_succ_of_lt hlt⟩
              have hw_notMem : w ∉ (G.children u).filter (fun c ↦ (π c).val < k) := by
                simp [hπw]
              simp only [huR, ↓reduceIte, hfilt, Finset.sum_insert hw_notMem]
              rw [mgInnerStep_def]
              simp only [hSP_ne, ↓reduceIte, hwu, hu_SP]
              rw [ihk hk_lt_u.le, hw_inflow]
              simp only [huR, ↓reduceIte, mgEdgeShare_def]
              split_ifs with hω
              · simp [hω]; ring
              · simp; ring
            · have hu_not_par : u ∉ G.parents w := fun hp ↦
                hwc (WeightedDigraph.mem_children_iff.mpr
                  (WeightedDigraph.mem_parents_iff.mp hp))
              have hu_not_SP : u ∉ G.parents w \ R := fun hm ↦
                hu_not_par (Finset.mem_sdiff.mp hm).1
              have hfilt : (G.children u).filter (fun c ↦ (π c).val < k + 1) =
                  (G.children u).filter (fun c ↦ (π c).val < k) := by
                ext c; simp only [Finset.mem_filter]
                refine ⟨fun ⟨hc, hlt⟩ ↦ ⟨hc, ?_⟩, fun ⟨hc, hlt⟩ ↦ ⟨hc, Nat.lt_succ_of_lt hlt⟩⟩
                rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with heq | hlt'
                · have hcw : c = w := π.injective (Fin.ext (by omega))
                  exact False.elim (hwc (hcw ▸ hc))
                · exact hlt'
              have hinner : mgInnerStep ω G R w (mgInnerBudgetAtStep ω α v G R π k) u =
                  mgInnerBudgetAtStep ω α v G R π k u := by
                rw [mgInnerStep_def]; dsimp only
                split_ifs <;> simp_all
              rw [hfilt, hinner, ihk hk_lt_u.le]
      refine ⟨hk_step, ?_⟩
      rw [hk_step (π u).val le_rfl, mgInFlow_eq ω α v hG R u]
      have hall_ch : (G.children u).filter (fun c ↦ (π c).val < (π u).val) = G.children u :=
        Finset.filter_true_of_mem fun c hc ↦ Fin.lt_def.mp (hπ' c u
          (G.parents_subset_ancestors c (WeightedDigraph.mem_parents_iff.mpr
            (WeightedDigraph.mem_children_iff.mp hc))))
      rw [hall_ch]
  have hinflow : ∀ u : Fin m, mgInnerBudgetAtStep ω α v G R π (π u).val u = mgInFlow ω α v G R u :=
    fun u ↦ (hpartial (π u).val u rfl).2
  refine ⟨hinflow, fun u k hgt hkm ↦ ?_⟩
  have hafter : ∀ d : ℕ, (π u).val + 1 + d ≤ m →
      mgInnerBudgetAtStep ω α v G R π ((π u).val + 1 + d) u = mgPostFlow ω α v G R u := by
    intro d
    induction d with
    | zero =>
      intro _
      have hstep0 : mgInnerBudgetAtStep ω α v G R π ((π u).val + 1) u =
          mgInnerStep ω G R (π.symm ⟨(π u).val, (π u).isLt⟩)
            (mgInnerBudgetAtStep ω α v G R π (π u).val) u := by
        rw [mgInnerBudgetAtStep_succ_of_lt ω α v G R π (π u).isLt]
      rw [Nat.add_zero, hstep0]
      have hsymm : π.symm ⟨(π u).val, (π u).isLt⟩ = u := by simp
      rw [hsymm, mgInnerStep_def]
      simp only [↓reduceIte, hinflow u, mgPostFlow]
    | succ d ihd =>
      intro hle_m
      have hlt_m : (π u).val + 1 + d < m := by omega
      let w := π.symm ⟨(π u).val + 1 + d, hlt_m⟩
      have hπw : π u < π w := Fin.lt_def.mpr (by simp [w]; omega)
      have hwu : u ≠ w := fun h ↦ ne_of_lt hπw (congrArg π h)
      have hu_not_par : u ∉ G.parents w := fun hp ↦
        lt_asymm hπw (hπ' w u (G.parents_subset_ancestors w hp))
      have hu_not_SP : u ∉ G.parents w \ R := fun hm ↦ hu_not_par (Finset.mem_sdiff.mp hm).1
      have hstep_d : mgInnerBudgetAtStep ω α v G R π ((π u).val + 1 + (d + 1)) u =
          mgInnerStep ω G R w (mgInnerBudgetAtStep ω α v G R π ((π u).val + 1 + d)) u := by
        rw [show (π u).val + 1 + (d + 1) = ((π u).val + 1 + d) + 1 by omega,
          mgInnerBudgetAtStep_succ_of_lt ω α v G R π hlt_m]
      rw [hstep_d]
      have hinner : mgInnerStep ω G R w
          (mgInnerBudgetAtStep ω α v G R π ((π u).val + 1 + d)) u =
          mgInnerBudgetAtStep ω α v G R π ((π u).val + 1 + d) u := by
        rw [mgInnerStep_def]; dsimp only
        split_ifs <;> simp_all
      rw [hinner, ihd hlt_m.le]
  have hk_eq : k = (π u).val + 1 + (k - ((π u).val + 1)) := by omega
  rw [hk_eq]
  exact hafter _ (by omega)

/-- Reverse topological ordering invariance of Algorithm 3 (`ISS.tex` line 2186): for any DAG `G`
and any two reverse topological orderings `π₁, π₂` of `G`, `mgInnerBudgetWithOrder` produces
identical node budgets. -/
theorem mgInnerBudgetWithOrder_eq_of_isReverseTopoOrder {m : ℕ} (ω : Fin 2) (α : ℝ)
    (v : Fin m → ℝ) {G : WeightedDigraph m} (hG : IsDAG G) (R : Finset (Fin m))
    {π₁ π₂ : Equiv.Perm (Fin m)} (hπ₁ : IsReverseTopoOrder G π₁)
    (hπ₂ : IsReverseTopoOrder G π₂) :
    mgInnerBudgetWithOrder ω α v G R π₁ = mgInnerBudgetWithOrder ω α v G R π₂ := by
  ext u
  rw [mgInnerBudgetWithOrder_def, mgInnerBudgetWithOrder_def,
    (mgInnerBudgetAtStep_characterization ω α v hG R hπ₁).2 u m (π₁ u).isLt le_rfl,
    (mgInnerBudgetAtStep_characterization ω α v hG R hπ₂).2 u m (π₂ u).isLt le_rfl]

/-- Order-invariant node `\alpha`-budget `\alpha^\omega(i)` of the Meijer–Goeman procedure on a
DAG `G` (returning `0` if `G` is not acyclic). -/
noncomputable def mgBudget {m : ℕ} (ω : Fin 2) (α : ℝ) (v : Fin m → ℝ) (G : WeightedDigraph m)
    (R : Finset (Fin m)) : Fin m → ℝ := by
  classical
  exact if hG : IsDAG G then
    mgInnerBudgetWithOrder ω α v G R
      ((isDAG_iff_exists_isReverseTopoOrder G).mp hG).choose
  else 0

lemma mgBudget_def {m : ℕ} (ω : Fin 2) (α : ℝ) (v : Fin m → ℝ) (G : WeightedDigraph m)
    (R : Finset (Fin m)) :
    mgBudget ω α v G R =
      @dite (Fin m → ℝ) (IsDAG G) (Classical.propDecidable _)
        (fun hG ↦ mgInnerBudgetWithOrder ω α v G R
          ((isDAG_iff_exists_isReverseTopoOrder G).mp hG).choose)
        (fun _ ↦ 0) := by
  classical rfl

/-- On any DAG `G`, `mgBudget` agrees with `mgInnerBudgetWithOrder` for every reverse topological
ordering `π` of `G`. -/
theorem mgBudget_eq_mgInnerBudgetWithOrder {m : ℕ} (ω : Fin 2) (α : ℝ) (v : Fin m → ℝ)
    {G : WeightedDigraph m} (hG : IsDAG G) (R : Finset (Fin m)) {π : Equiv.Perm (Fin m)}
    (hπ : IsReverseTopoOrder G π) :
    mgBudget ω α v G R = mgInnerBudgetWithOrder ω α v G R π := by
  classical
  unfold mgBudget
  rw [dite_eq_left_of_eq_true (eq_true hG)]
  exact mgInnerBudgetWithOrder_eq_of_isReverseTopoOrder ω α v hG R
    ((isDAG_iff_exists_isReverseTopoOrder G).mp hG).choose_spec hπ

lemma mgBudget_eq_postFlow {m : ℕ} (ω : Fin 2) (α : ℝ) (v : Fin m → ℝ) {G : WeightedDigraph m}
    (hG : IsDAG G) (R : Finset (Fin m)) (u : Fin m) :
    mgBudget ω α v G R u =
      let R_P := G.parents u ∩ R
      let S_P := G.parents u \ R
      if S_P.Nonempty then
        if ω = 0 then 0
        else (R_P.card : ℝ) * (mgInFlow ω α v G R u / ((G.parents u).card : ℝ))
      else mgInFlow ω α v G R u := by
  obtain ⟨π, hπ⟩ := (isDAG_iff_exists_isReverseTopoOrder G).mp hG
  rw [mgBudget_eq_mgInnerBudgetWithOrder ω α v hG R hπ, mgInnerBudgetWithOrder_def,
    (mgInnerBudgetAtStep_characterization ω α v hG R hπ).2 u m (π u).isLt le_rfl]
  rfl

/-- Single outer iteration of Algorithm 3 (`\label{algo:MG}`, lines 2245–2253). -/
noncomputable def mgOuterStep {m : ℕ} (ω : Fin 2) (α : ℝ) (v : Fin m → ℝ) (G : WeightedDigraph m)
    (p : Fin m → ℝ) (R : Finset (Fin m)) : Finset (Fin m) := by
  classical
  let N₀ := Finset.univ.filter fun i ↦ p i ≤ mgBudget ω α v G R i
  let N := if ω = 1 then N₀ ∪ N₀.biUnion G.ancestors else N₀
  exact if N = ∅ then R else R ∪ N

lemma mgOuterStep_def {m : ℕ} (ω : Fin 2) (α : ℝ) (v : Fin m → ℝ) (G : WeightedDigraph m)
    (p : Fin m → ℝ) (R : Finset (Fin m)) :
    mgOuterStep ω α v G p R =
      let N₀ := @Finset.filter (Fin m) (fun i ↦ p i ≤ mgBudget ω α v G R i)
        (Classical.decPred _) Finset.univ
      let N := if ω = 1 then N₀ ∪ N₀.biUnion G.ancestors else N₀
      if N = ∅ then R else R ∪ N := by rfl

lemma mgOuterStep_eq_union {m : ℕ} (ω : Fin 2) (α : ℝ) (v : Fin m → ℝ) (G : WeightedDigraph m)
    (p : Fin m → ℝ) (R : Finset (Fin m)) :
    mgOuterStep ω α v G p R =
      let N₀ := @Finset.filter (Fin m) (fun i ↦ p i ≤ mgBudget ω α v G R i)
        (Classical.decPred _) Finset.univ
      R ∪ (if ω = 1 then N₀ ∪ N₀.biUnion G.ancestors else N₀) := by
  classical
  unfold mgOuterStep
  set N := if ω = 1 then
      (Finset.univ.filter fun i ↦ p i ≤ mgBudget ω α v G R i) ∪
        (Finset.univ.filter fun i ↦ p i ≤ mgBudget ω α v G R i).biUnion G.ancestors
    else Finset.univ.filter fun i ↦ p i ≤ mgBudget ω α v G R i
  change (if N = ∅ then R else R ∪ N) = R ∪ N
  split_ifs with h
  · rw [h, Finset.union_empty]
  · rfl

lemma subset_mgOuterStep {m : ℕ} (ω : Fin 2) (α : ℝ) (v : Fin m → ℝ) (G : WeightedDigraph m)
    (p : Fin m → ℝ) (R : Finset (Fin m)) :
    R ⊆ mgOuterStep ω α v G p R := by
  rw [mgOuterStep_eq_union]; exact Finset.subset_union_left

/-- Meijer–Goeman one-way logical-relation DAG testing procedure
`\mathcal{R}^{\mathrm{MG}, \omega, \bm{v}}_\alpha(G, \bm{p})` (Algorithm 3). -/
noncomputable def rMG {m : ℕ} (ω : Fin 2) (α : ℝ) (v : Fin m → ℝ) (G : WeightedDigraph m)
    (p : Fin m → ℝ) : Finset (Fin m) :=
  (mgOuterStep ω α v G p)^[m] ∅

lemma rMG_def {m : ℕ} (ω : Fin 2) (α : ℝ) (v : Fin m → ℝ) (G : WeightedDigraph m)
    (p : Fin m → ℝ) :
    rMG ω α v G p = (mgOuterStep ω α v G p)^[m] ∅ := by rfl

lemma mgBudget_congr_edges {m : ℕ} (ω : Fin 2) (α : ℝ) (v : Fin m → ℝ)
    {G₁ G₂ : WeightedDigraph m} (hE : G₁.edges = G₂.edges) (R : Finset (Fin m)) :
    mgBudget ω α v G₁ R = mgBudget ω α v G₂ R := by
  have hpar : ∀ i, G₁.parents i = G₂.parents i := fun i ↦ by ext j; simp [hE]
  have hch : ∀ i, G₁.children i = G₂.children i := fun i ↦ by ext j; simp [hE]
  have hleaves : G₁.leaves = G₂.leaves := by ext i; simp [hch i]
  have hanc : ∀ i, G₁.ancestors i = G₂.ancestors i := fun i ↦
    Finset.Subset.antisymm (WeightedDigraph.ancestors_mono_edges hE.le i)
      (WeightedDigraph.ancestors_mono_edges hE.ge i)
  have hdag : IsDAG G₁ ↔ IsDAG G₂ := by simp only [isDAG_def, hanc]
  by_cases hG₁ : IsDAG G₁
  · have hG₂ : IsDAG G₂ := hdag.mp hG₁
    obtain ⟨π, hπ₁⟩ := (isDAG_iff_exists_isReverseTopoOrder G₁).mp hG₁
    have hπ₂ : IsReverseTopoOrder G₂ π := (isReverseTopoOrder_def G₂ π).mpr fun i j hij ↦
      (isReverseTopoOrder_def G₁ π).mp hπ₁ i j (by rwa [hanc])
    rw [mgBudget_eq_mgInnerBudgetWithOrder ω α v hG₁ R hπ₁,
      mgBudget_eq_mgInnerBudgetWithOrder ω α v hG₂ R hπ₂,
      mgInnerBudgetWithOrder_def, mgInnerBudgetWithOrder_def]
    suffices ∀ k : ℕ, mgInnerBudgetAtStep ω α v G₁ R π k = mgInnerBudgetAtStep ω α v G₂ R π k from
      this m
    intro k; induction k with
    | zero => ext i; simp [mgLeafBudget, hleaves]
    | succ k ih =>
      by_cases hk : k < m
      · ext j
        simp only [mgInnerBudgetAtStep_succ_of_lt _ _ _ _ _ _ hk, mgInnerStep_def, hpar, ih]
      · simp [mgInnerBudgetAtStep, hk, ih]
  · have hG₂ : ¬IsDAG G₂ := fun h ↦ hG₁ (hdag.mpr h)
    classical simp [mgBudget, hG₁, hG₂]

lemma rMG_congr_edges {m : ℕ} (ω : Fin 2) (α : ℝ) (v : Fin m → ℝ)
    {G₁ G₂ : WeightedDigraph m} (hE : G₁.edges = G₂.edges) (p : Fin m → ℝ) :
    rMG ω α v G₁ p = rMG ω α v G₂ p := by
  have hanc : G₁.ancestors = G₂.ancestors := funext fun i ↦
    Finset.Subset.antisymm (WeightedDigraph.ancestors_mono_edges hE.le i)
      (WeightedDigraph.ancestors_mono_edges hE.ge i)
  have hstep : mgOuterStep ω α v G₁ p = mgOuterStep ω α v G₂ p := by
    ext R j
    simp only [mgOuterStep_eq_union, mgBudget_congr_edges ω α v hE R, hanc]
  simp only [rMG_def, hstep]

/-- Subgroup selection set `\hat{A}^{\mathrm{ISS}, \omega, \bm{v}}_{\sigma, \tau, \alpha, m}`
formed by the upper hull of covariates rejected by `rMG` (`ISS.tex` line 2192). -/
noncomputable def mgSelectionSet {d n m : ℕ} (ω : Fin 2) (σ τ α : ℝ) (hm : m ≤ n)
    (v : Fin m → ℝ) (𝒟 : Sample d n) : Set (Fin d → ℝ) :=
  {x : Fin d → ℝ |
    ∃ i ∈ rMG ω α v (inducedWeightedDAG (fun j : Fin m ↦ (𝒟 (Fin.castLE hm j)).1))
      (fun j : Fin m ↦ pHat ((𝒟 (Fin.castLE hm j)).1) σ τ 𝒟),
      (𝒟 (Fin.castLE hm i)).1 ≤ x}

lemma mgSelectionSet_def {d n m : ℕ} (ω : Fin 2) (σ τ α : ℝ) (hm : m ≤ n)
    (v : Fin m → ℝ) (𝒟 : Sample d n) :
    mgSelectionSet ω σ τ α hm v 𝒟 =
      {x : Fin d → ℝ |
        ∃ i ∈ rMG ω α v (inducedWeightedDAG (fun j : Fin m ↦ (𝒟 (Fin.castLE hm j)).1))
          (fun j : Fin m ↦ pHat ((𝒟 (Fin.castLE hm j)).1) σ τ 𝒟),
          (𝒟 (Fin.castLE hm i)).1 ≤ x} := by rfl

@[simp]
lemma mem_mgSelectionSet_iff {d n m : ℕ} {ω : Fin 2} {σ τ α : ℝ} {hm : m ≤ n}
    {v : Fin m → ℝ} {𝒟 : Sample d n} {x : Fin d → ℝ} :
    x ∈ mgSelectionSet ω σ τ α hm v 𝒟 ↔
      ∃ i ∈ rMG ω α v (inducedWeightedDAG (fun j : Fin m ↦ (𝒟 (Fin.castLE hm j)).1))
        (fun j : Fin m ↦ pHat ((𝒟 (Fin.castLE hm j)).1) σ τ 𝒟),
        (𝒟 (Fin.castLE hm i)).1 ≤ x := by rfl

/-! ### Section 2: Budget Conservation, Goeman–Solari Monotonicity, FWER & Type I Validity -/

lemma mgLeafBudget_nonneg {m : ℕ} {α : ℝ} {v : Fin m → ℝ} (hα : 0 ≤ α)
    (hv : ∀ i : Fin m, 0 < v i) (G : WeightedDigraph m) (R : Finset (Fin m)) (i : Fin m) :
    0 ≤ mgLeafBudget α v G R i := by
  rw [mgLeafBudget_def]; dsimp only
  split_ifs
  · exact div_nonneg (mul_nonneg hα (hv i).le) (Finset.sum_nonneg fun j _ ↦ (hv j).le)
  · exact le_rfl

lemma sum_mgLeafBudget_eq {m : ℕ} (α : ℝ) {v : Fin m → ℝ} (hv : ∀ i : Fin m, 0 < v i)
    (G : WeightedDigraph m) (R : Finset (Fin m)) :
    ∑ i : Fin m, mgLeafBudget α v G R i = if (G.leaves \ R).Nonempty then α else 0 := by
  classical
  have hsum : ∑ i : Fin m, mgLeafBudget α v G R i =
      ∑ i ∈ G.leaves \ R, α * v i / ∑ i' ∈ G.leaves \ R, v i' := by
    rw [← Finset.sum_subset (Finset.subset_univ (G.leaves \ R))]
    · exact Finset.sum_congr rfl fun i hi ↦ by simp [mgLeafBudget, hi]
    · exact fun i _ hi ↦ by simp [mgLeafBudget, hi]
  rw [hsum]
  split_ifs with hne
  · have hpos : 0 < ∑ i' ∈ G.leaves \ R, v i' := Finset.sum_pos (fun j _ ↦ hv j) hne
    rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_cancel_right₀ α hpos.ne']
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]

private lemma mgInnerStep_nonneg {m : ℕ} (ω : Fin 2) (G : WeightedDigraph m) (R : Finset (Fin m))
    (i : Fin m) {b : Fin m → ℝ} (hb : ∀ j, 0 ≤ b j) (j : Fin m) :
    0 ≤ mgInnerStep ω G R i b j := by
  rw [mgInnerStep_def]; dsimp only
  have hbi : 0 ≤ b i := hb i
  have hbj : 0 ≤ b j := hb j
  split_ifs <;> positivity

private lemma sum_mgInnerStep_eq {m : ℕ} (ω : Fin 2) {G : WeightedDigraph m} (hG : IsDAG G)
    (R : Finset (Fin m)) (i : Fin m) (b : Fin m → ℝ) :
    ∑ j : Fin m, mgInnerStep ω G R i b j = ∑ j : Fin m, b j := by
  classical
  let R_P := G.parents i ∩ R
  let S_P := G.parents i \ R
  have hi_not_par : i ∉ G.parents i := fun hp ↦
    hG.not_mem_ancestors_self i (G.parents_subset_ancestors i hp)
  have hi_not_SP : i ∉ S_P := fun hm ↦ hi_not_par (Finset.mem_sdiff.mp hm).1
  by_cases hSP : S_P.Nonempty
  · have hSP_pos : (0 : ℝ) < (S_P.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hSP
    have hpar_ne : (G.parents i).Nonempty := ⟨hSP.choose, (Finset.mem_sdiff.mp hSP.choose_spec).1⟩
    have hpar_pos : (0 : ℝ) < ((G.parents i).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hpar_ne
    have hcard_part : (R_P.card : ℝ) + (S_P.card : ℝ) = ((G.parents i).card : ℝ) := by
      exact_mod_cast Finset.card_inter_add_card_sdiff (G.parents i) R
    let new_i : ℝ := if ω = 0 then 0 else (R_P.card : ℝ) * (b i / ((G.parents i).card : ℝ))
    let add_p : ℝ := if ω = 0 then b i / (S_P.card : ℝ) else b i / ((G.parents i).card : ℝ)
    have hpt : ∀ j : Fin m, mgInnerStep ω G R i b j =
        b j + (if j = i then new_i - b i else 0) + (if j ∈ S_P then add_p else 0) := by
      intro j
      rw [mgInnerStep_def]
      dsimp only [new_i, add_p]
      rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hSP)]
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte, hi_not_SP]; ring
      · by_cases hjSP : j ∈ S_P
        · have hj_mem : j ∈ G.parents i \ R := hjSP
          simp only [hji, ↓reduceIte, hj_mem, hjSP]; split_ifs <;> ring
        · have hj_notMem : j ∉ G.parents i \ R := hjSP
          simp only [hji, ↓reduceIte, hj_notMem, hjSP]; ring
    simp_rw [hpt, Finset.sum_add_distrib]
    have hs1 : (∑ j : Fin m, if j = i then new_i - b i else 0) = new_i - b i := by simp
    have hs2 : (∑ j : Fin m, if j ∈ S_P then add_p else 0) = (S_P.card : ℝ) * add_p := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [hs1, hs2]
    dsimp only [new_i, add_p]
    split_ifs with hω
    · linarith [mul_div_cancel₀ (b i) hSP_pos.ne']
    · have hsum_share : (R_P.card : ℝ) * (b i / ((G.parents i).card : ℝ)) +
          (S_P.card : ℝ) * (b i / ((G.parents i).card : ℝ)) = b i := by
        rw [← add_mul, hcard_part, mul_div_cancel₀ (b i) hpar_pos.ne']
      linarith
  · simp [mgInnerStep_def, S_P, hSP]

lemma mgInFlow_nonneg {m : ℕ} (ω : Fin 2) {α : ℝ} {v : Fin m → ℝ} (hα : 0 ≤ α)
    (hv : ∀ i : Fin m, 0 < v i) (G : WeightedDigraph m) (R : Finset (Fin m)) (u : Fin m) :
    0 ≤ mgInFlow ω α v G R u := by
  by_cases hG : IsDAG G
  · obtain ⟨π, hπ⟩ := (isDAG_iff_exists_isReverseTopoOrder G).mp hG
    rw [← (mgInnerBudgetAtStep_characterization ω α v hG R hπ).1 u]
    suffices ∀ (k : ℕ) (j : Fin m), 0 ≤ mgInnerBudgetAtStep ω α v G R π k j from
      this (π u).val u
    intro k; induction k with
    | zero => exact fun j ↦ mgLeafBudget_nonneg hα hv G R j
    | succ k ih =>
      intro j
      by_cases hk : k < m
      · rw [mgInnerBudgetAtStep_succ_of_lt _ _ _ _ _ _ hk]
        exact mgInnerStep_nonneg ω G R _ ih j
      · simp [mgInnerBudgetAtStep, hk, ih j]
  · classical simp [mgInFlow, hG]

/-- Nonnegativity of node budgets `mgBudget` whenever `0 ≤ α` and `v > 0`. -/
theorem mgBudget_nonneg {m : ℕ} (ω : Fin 2) {α : ℝ} {v : Fin m → ℝ} (hα : 0 ≤ α)
    (hv : ∀ i : Fin m, 0 < v i) (G : WeightedDigraph m) (R : Finset (Fin m)) (i : Fin m) :
    0 ≤ mgBudget ω α v G R i := by
  by_cases hG : IsDAG G
  · rw [mgBudget_eq_postFlow ω α v hG R i]
    have hin : 0 ≤ mgInFlow ω α v G R i := mgInFlow_nonneg ω hα hv G R i
    dsimp only; split_ifs <;> positivity
  · classical simp [mgBudget, hG]

/-- Exact total budget identity on a DAG `G`. -/
theorem sum_mgBudget_eq {m : ℕ} (ω : Fin 2) (α : ℝ) {v : Fin m → ℝ} (hv : ∀ i : Fin m, 0 < v i)
    {G : WeightedDigraph m} (hG : IsDAG G) (R : Finset (Fin m)) :
    ∑ i : Fin m, mgBudget ω α v G R i = if (G.leaves \ R).Nonempty then α else 0 := by
  obtain ⟨π, hπ⟩ := (isDAG_iff_exists_isReverseTopoOrder G).mp hG
  rw [mgBudget_eq_mgInnerBudgetWithOrder ω α v hG R hπ, mgInnerBudgetWithOrder_def]
  have hinv : ∀ k ≤ m,
      ∑ i : Fin m, mgInnerBudgetAtStep ω α v G R π k i = ∑ i : Fin m, mgLeafBudget α v G R i := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
      have hk_lt : k < m := Nat.lt_of_succ_le hk
      rw [mgInnerBudgetAtStep_succ_of_lt _ _ _ _ _ _ hk_lt,
        sum_mgInnerStep_eq ω hG R _ _, ih hk_lt.le]
  rw [hinv m le_rfl, sum_mgLeafBudget_eq α hv G R]

/-- Total budget upper bound `∑ i, mgBudget ω α v G R i ≤ α` for `0 ≤ α` and `v > 0`. -/
theorem sum_mgBudget_le {m : ℕ} (ω : Fin 2) {α : ℝ} (hα : 0 ≤ α) {v : Fin m → ℝ}
    (hv : ∀ i : Fin m, 0 < v i) (G : WeightedDigraph m) (R : Finset (Fin m)) :
    ∑ i : Fin m, mgBudget ω α v G R i ≤ α := by
  by_cases hG : IsDAG G
  · rw [sum_mgBudget_eq ω α hv hG R]; split_ifs <;> linarith
  · classical simp [mgBudget, hG, hα]

/-- Goeman–Solari monotonicity of `mgInFlow` on any `G`-lower set `I₀`. -/
theorem mgInFlow_le_of_isGLower {m : ℕ} (ω : Fin 2) {α : ℝ} (hα : 0 ≤ α) {v : Fin m → ℝ}
    (hv : ∀ i : Fin m, 0 < v i) {G : WeightedDigraph m} (hG : IsDAG G)
    {I₀ R : Finset (Fin m)} (hI₀ : IsGLower G I₀) (hR : R ⊆ Finset.univ \ I₀) :
    ∀ u ∈ I₀, mgInFlow ω α v G R u ≤ mgInFlow ω α v G (Finset.univ \ I₀) u := by
  classical
  let I₁ := Finset.univ \ I₀
  suffices ∀ (d_card : ℕ) (u : Fin m), (G.descendants u).card = d_card → u ∈ I₀ →
      mgInFlow ω α v G R u ≤ mgInFlow ω α v G I₁ u by
    exact fun u hu ↦ this (G.descendants u).card u rfl hu
  intro d_card
  induction d_card using Nat.strong_induction_on with
  | ind d_card ih =>
    intro u hcard huI₀
    have hu_not_I₁ : u ∉ I₁ := fun hm ↦ (Finset.mem_sdiff.mp hm).2 huI₀
    have hu_not_R : u ∉ R := fun hm ↦ hu_not_I₁ (hR hm)
    have hleaf_le : mgLeafBudget α v G R u ≤ mgLeafBudget α v G I₁ u := by
      simp only [mgLeafBudget_def]
      by_cases huL : u ∈ G.leaves
      · have huSL_R : u ∈ G.leaves \ R := Finset.mem_sdiff.mpr ⟨huL, hu_not_R⟩
        have huSL_I₁ : u ∈ G.leaves \ I₁ := Finset.mem_sdiff.mpr ⟨huL, hu_not_I₁⟩
        simp only [huSL_R, huSL_I₁, ↓reduceIte]
        have hpos_I₁ : 0 < ∑ j ∈ G.leaves \ I₁, v j :=
          Finset.sum_pos (fun j _ ↦ hv j) ⟨u, huSL_I₁⟩
        exact div_le_div_of_nonneg_left (mul_nonneg hα (hv u).le) hpos_I₁
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset_sdiff le_rfl hR)
            fun j _ _ ↦ (hv j).le)
      · have h1 : u ∉ G.leaves \ R := fun hm ↦ huL (Finset.mem_sdiff.mp hm).1
        have h2 : u ∉ G.leaves \ I₁ := fun hm ↦ huL (Finset.mem_sdiff.mp hm).1
        simp [h1, h2]
    rw [mgInFlow_eq ω α v hG R u, mgInFlow_eq ω α v hG I₁ u]
    simp only [hu_not_R, hu_not_I₁, ↓reduceIte]
    refine add_le_add hleaf_le (Finset.sum_le_sum fun c hc ↦ ?_)
    have hcI₀ : c ∈ I₀ := (isGLower_def G I₀).mp hI₀ u huI₀ (G.children_subset_descendants u hc)
    have hc_inflow_le := ih (G.descendants c).card
      (hcard ▸ card_descendants_lt_of_mem_children hG hc) c rfl hcI₀
    have hu_SP_I₁ : u ∈ G.parents c \ I₁ := Finset.mem_sdiff.mpr
      ⟨WeightedDigraph.mem_parents_iff.mpr (WeightedDigraph.mem_children_iff.mp hc), hu_not_I₁⟩
    have hshare_le : mgEdgeShare ω G R c ≤ mgEdgeShare ω G I₁ c := by
      rw [mgEdgeShare_def, mgEdgeShare_def]
      split_ifs with hω
      · have hpos : (0 : ℝ) < ((G.parents c \ I₁).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨u, hu_SP_I₁⟩
        have hle_card : ((G.parents c \ I₁).card : ℝ) ≤ ((G.parents c \ R).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.sdiff_subset_sdiff le_rfl hR)
        exact one_div_le_one_div_of_le hpos hle_card
      · exact le_rfl
    have hshare_I₁_nn : 0 ≤ mgEdgeShare ω G I₁ c := by
      rw [mgEdgeShare_def]; split_ifs <;> positivity
    exact mul_le_mul hshare_le hc_inflow_le (mgInFlow_nonneg ω hα hv G R c) hshare_I₁_nn

/-- Goeman–Solari monotonicity of terminal node budgets `mgBudget` on any `G`-lower set `I₀`. -/
theorem mgBudget_le_of_isGLower {m : ℕ} (ω : Fin 2) {α : ℝ} (hα : 0 ≤ α) {v : Fin m → ℝ}
    (hv : ∀ i : Fin m, 0 < v i) {G : WeightedDigraph m} (hG : IsDAG G)
    {I₀ R : Finset (Fin m)} (hI₀ : IsGLower G I₀) (hR : R ⊆ Finset.univ \ I₀) :
    ∀ u ∈ I₀, mgBudget ω α v G R u ≤ mgBudget ω α v G (Finset.univ \ I₀) u := by
  classical
  let I₁ := Finset.univ \ I₀
  intro u huI₀
  have hin_le := mgInFlow_le_of_isGLower ω hα hv hG hI₀ hR u huI₀
  have hin_nn := mgInFlow_nonneg ω hα hv G R u
  rw [mgBudget_eq_postFlow ω α v hG R u, mgBudget_eq_postFlow ω α v hG I₁ u]
  dsimp only
  have hSP_sub : G.parents u \ I₁ ⊆ G.parents u \ R := Finset.sdiff_subset_sdiff le_rfl hR
  by_cases hω : ω = 0
  · subst hω
    simp only [↓reduceIte]
    by_cases hI₁_ne : (G.parents u \ I₁).Nonempty
    · simp [hI₁_ne, hI₁_ne.mono hSP_sub]
    · simp only [hI₁_ne, ↓reduceIte]
      split_ifs
      · exact hin_nn.trans hin_le
      · exact hin_le
  · simp only [hω, ↓reduceIte]
    by_cases hpar_ne : (G.parents u).Nonempty
    · have hpar_pos : (0 : ℝ) < ((G.parents u).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr hpar_ne
      have hunify : ∀ S : Finset (Fin m),
          (if (G.parents u \ S).Nonempty then
            (((G.parents u ∩ S).card : ℝ) * (mgInFlow ω α v G S u / ((G.parents u).card : ℝ)))
          else mgInFlow ω α v G S u) =
            ((G.parents u ∩ S).card : ℝ) * (mgInFlow ω α v G S u / ((G.parents u).card : ℝ)) := by
        intro S; split_ifs with hne
        · rfl
        · have hsub : G.parents u ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp
            (Finset.not_nonempty_iff_eq_empty.mp hne)
          rw [Finset.inter_eq_left.mpr hsub, mul_div_cancel₀ _ hpar_pos.ne']
      rw [hunify R, hunify I₁]
      have hcard_le : ((G.parents u ∩ R).card : ℝ) ≤ ((G.parents u ∩ I₁).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_left hR)
      exact mul_le_mul hcard_le (div_le_div_of_nonneg_right hin_le hpar_pos.le)
        (div_nonneg hin_nn hpar_pos.le) (Nat.cast_nonneg _)
    · have hemp : G.parents u = ∅ := Finset.not_nonempty_iff_eq_empty.mp hpar_ne
      have h1 : ¬(G.parents u \ R).Nonempty := by simp [hemp]
      have h2 : ¬(G.parents u \ I₁).Nonempty := by simp [hemp]
      simp only [h1, h2, ↓reduceIte]; exact hin_le

/-- General FWER control of `rMG` on any acyclic graph `G'` (`IsDAG G'`). -/
theorem fwer_rMG_of_isDAG {m : ℕ} (ω : Fin 2) {v : Fin m → ℝ} (hv : ∀ i : Fin m, 0 < v i)
    (Qset : Set (Measure (Fin m → ℝ)))
    (hQset : ∀ Q ∈ Qset, IsProbabilityMeasure Q ∧ ∀ᵐ p ∂Q, ∀ i : Fin m, p i ∈ Set.Ioc (0 : ℝ) 1)
    (H : Fin m → Set (Measure (Fin m → ℝ)))
    (hH : ∀ i : Fin m, H i ⊆ {Q ∈ Qset | ∀ t ∈ Set.Ioc (0 : ℝ) 1, Q.real {p | p i ≤ t} ≤ t})
    {G' : WeightedDigraph m} (hG' : IsDAG G') (hcons : G'.edges ⊆ (hypothesisGraph H).edges)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {Q : Measure (Fin m → ℝ)} (hQ : Q ∈ Qset) :
    Q.real {p : Fin m → ℝ | (rMG ω α v G' p ∩ trueNullIndices H Q).Nonempty} ≤ α := by
  classical
  obtain ⟨hQ_prob, hp_ae⟩ := hQset Q hQ
  let _ : IsProbabilityMeasure Q := hQ_prob
  let I₀ := trueNullIndices H Q
  let I₁ := Finset.univ \ I₀
  have hI₀_low : IsGLower G' I₀ := (isGLower_trueNullIndices H Q).mono_edges hcons
  have hI₁_upp : IsGUpper G' I₁ := by
    rw [isGUpper_def, Finset.sdiff_sdiff_eq_self (Finset.subset_univ I₀)]; exact hI₀_low
  let E_pos : Set (Fin m → ℝ) := {p : Fin m → ℝ | ∀ i : Fin m, p i ∈ Set.Ioc (0 : ℝ) 1}
  have hE_pos_meas : MeasurableSet E_pos := by
    have heq : E_pos = ⋂ i : Fin m,
        ({p : Fin m → ℝ | 0 < p i} ∩ {p : Fin m → ℝ | p i ≤ 1}) := by
      ext p; simp [E_pos, Set.mem_Ioc]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
        (measurableSet_le (measurable_pi_apply i) measurable_const)
  have hE_compl_zero : Q E_posᶜ = 0 := ae_iff.mp hp_ae
  let A : Set (Fin m → ℝ) := {p : Fin m → ℝ | (rMG ω α v G' p ∩ I₀).Nonempty}
  have hA_eq_inter : Q A = Q (A ∩ E_pos) := le_antisymm
    ((measure_inter_add_sdiff A hE_pos_meas).symm.trans_le
      ((add_le_add_right (measure_mono (sdiff_subset_compl A E_pos)) _).trans_eq
        (by rw [hE_compl_zero, add_zero])))
    (measure_mono Set.inter_subset_left)
  have hA_sub : A ∩ E_pos ⊆
      ⋃ i ∈ I₀, ({p : Fin m → ℝ | p i ≤ mgBudget ω α v G' I₁ i} ∩ E_pos) := by
    rintro p ⟨hpA, hpE⟩
    by_contra hnone
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, hpE, and_true,
      not_exists, not_le] at hnone
    have hind : ∀ k : ℕ, (mgOuterStep ω α v G' p)^[k] ∅ ⊆ I₁ := fun k ↦ by
      induction k with
      | zero => exact Finset.empty_subset I₁
      | succ k ih =>
        rw [Function.iterate_succ_apply', mgOuterStep_eq_union]
        have hN₀_sub : (Finset.univ.filter
            fun i ↦ p i ≤ mgBudget ω α v G' ((mgOuterStep ω α v G' p)^[k] ∅) i) ⊆ I₁ := by
          intro i hi
          by_contra hi_not
          have hiI₀ : i ∈ I₀ := by
            by_contra h0; exact hi_not (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h0⟩)
          exact (hnone i hiI₀).not_ge ((Finset.mem_filter.mp hi).2.trans
            (mgBudget_le_of_isGLower ω hα.1.le hv hG' hI₀_low ih i hiI₀))
        refine Finset.union_subset ih ?_
        split_ifs
        · exact Finset.union_subset hN₀_sub
            (Finset.biUnion_subset.mpr fun u hu ↦ isGUpper_iff.mp hI₁_upp u (hN₀_sub hu))
        · exact hN₀_sub
    obtain ⟨u, hu⟩ := hpA
    obtain ⟨huR, huI₀⟩ := Finset.mem_inter.mp hu
    rw [rMG_def] at huR
    exact (Finset.mem_sdiff.mp (hind m huR)).2 huI₀
  have hQA_le : Q.real A ≤
      ∑ i ∈ I₀, Q.real ({p : Fin m → ℝ | p i ≤ mgBudget ω α v G' I₁ i} ∩ E_pos) := by
    have hreal_eq : Q.real A = Q.real (A ∩ E_pos) := by simp only [Measure.real, hA_eq_inter]
    rw [hreal_eq]
    exact (measureReal_mono hA_sub (measure_ne_top Q _)).trans
      (measureReal_biUnion_finset_le I₀ _)
  have hsum_all := sum_mgBudget_le ω hα.1.le hv G' I₁
  have hterm_le : ∀ i ∈ I₀,
      Q.real ({p : Fin m → ℝ | p i ≤ mgBudget ω α v G' I₁ i} ∩ E_pos) ≤
        mgBudget ω α v G' I₁ i := by
    intro i hiI₀
    let β := mgBudget ω α v G' I₁ i
    rcases eq_or_lt_of_le (mgBudget_nonneg ω hα.1.le hv G' I₁ i) with hβ0 | hβ_pos
    · have hemp_i : ({p : Fin m → ℝ | p i ≤ β} ∩ E_pos) = ∅ := by
        ext p; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]
        exact fun hple hpE ↦ ((hpE i).1).not_ge (hple.trans_eq hβ0.symm)
      change Q.real ({p : Fin m → ℝ | p i ≤ β} ∩ E_pos) ≤ β
      rw [hemp_i, measureReal_empty]
      exact hβ0.le
    · have hβ_le_α : β ≤ α :=
        (Finset.single_le_sum (fun j _ ↦ mgBudget_nonneg ω hα.1.le hv G' I₁ j)
          (Finset.mem_univ i)).trans hsum_all
      exact (measureReal_mono Set.inter_subset_left).trans
        ((hH i (mem_trueNullIndices_iff.mp hiI₀)).2 β ⟨hβ_pos, hβ_le_α.trans hα.2.le⟩)
  exact hQA_le.trans ((Finset.sum_le_sum hterm_le).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I₀)
      fun j _ _ ↦ mgBudget_nonneg ω hα.1.le hv G' I₁ j).trans hsum_all))

/-- FWER control of `rMG ω · v` on polyforest-weighted DAGs (`ISS.tex` line 2188). -/
theorem controlsFWEROnDAG_rMG {m : ℕ} (ω : Fin 2) {v : Fin m → ℝ}
    (hv : ∀ i : Fin m, 0 < v i) :
    ControlsFWEROnDAG (fun α G p ↦ rMG ω α v G p) := by
  rw [controlsFWEROnDAG_def]
  intro Qset hQset H hH G' hG' hcons α hα Q hQ
  exact fwer_rMG_of_isDAG ω hv Qset hQset H hH
    ((isPolyforestWeightedDAG_def G').mp hG').1 hcons hα hQ

private lemma measurableSet_rMG_fixedGraph_eq {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ω : Fin 2) (α : ℝ) (v : Fin m → ℝ) (G : WeightedDigraph m) {fp : Ω → Fin m → ℝ}
    (hfp : Measurable fp) (S : Finset (Fin m)) :
    MeasurableSet {w : Ω | rMG ω α v G (fp w) = S} := by
  simp_rw [rMG_def]
  suffices ∀ (k : ℕ) (T : Finset (Fin m)),
      MeasurableSet {w : Ω | (mgOuterStep ω α v G (fp w))^[k] ∅ = T} from this m S
  intro k; induction k with
  | zero => intro T; exact MeasurableSet.const (∅ = T)
  | succ k ih =>
    intro T
    have hstep : ∀ R_prev : Finset (Fin m),
        MeasurableSet {w : Ω | mgOuterStep ω α v G (fp w) R_prev = T} := fun R_prev ↦ by
      have heq : {w : Ω | mgOuterStep ω α v G (fp w) R_prev = T} =
          ⋃ N₀ : Finset (Fin m),
            ((⋂ i : Fin m, {w : Ω | i ∈ N₀ ↔ fp w i ≤ mgBudget ω α v G R_prev i}) ∩
              {_w : Ω |
                (R_prev ∪ (if ω = 1 then N₀ ∪ N₀.biUnion G.ancestors else N₀)) = T}) := by
        classical
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
          mgOuterStep_eq_union]
        refine ⟨fun h ↦ ⟨Finset.univ.filter (fun i ↦ fp w i ≤ mgBudget ω α v G R_prev i),
            fun i ↦ by simp, h⟩, ?_⟩
        rintro ⟨N₀, hN₀, hT⟩
        have hfilt : @Finset.filter (Fin m) (fun i ↦ fp w i ≤ mgBudget ω α v G R_prev i)
            (Classical.decPred _) Finset.univ = N₀ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hN₀ i]
        simpa [hfilt] using hT
      rw [heq]
      refine MeasurableSet.iUnion fun N₀ ↦ (MeasurableSet.iInter fun i ↦ ?_).inter
        (MeasurableSet.const _)
      have hle : MeasurableSet {w : Ω | fp w i ≤ mgBudget ω α v G R_prev i} :=
        measurableSet_le ((measurable_pi_apply i).comp hfp)
          (measurable_const (a := mgBudget ω α v G R_prev i))
      by_cases hi : i ∈ N₀
      · have hset : {w : Ω | i ∈ N₀ ↔ fp w i ≤ mgBudget ω α v G R_prev i} =
            {w : Ω | fp w i ≤ mgBudget ω α v G R_prev i} := by ext w; simp [hi]
        rw [hset]; exact hle
      · have hset : {w : Ω | i ∈ N₀ ↔ fp w i ≤ mgBudget ω α v G R_prev i} =
            ({w : Ω | fp w i ≤ mgBudget ω α v G R_prev i})ᶜ := by ext w; simp [hi]
        rw [hset]; exact hle.compl
    have hunion : {w : Ω | (mgOuterStep ω α v G (fp w))^[k + 1] ∅ = T} =
        ⋃ R_prev : Finset (Fin m),
          ({w : Ω | (mgOuterStep ω α v G (fp w))^[k] ∅ = R_prev} ∩
            {w : Ω | mgOuterStep ω α v G (fp w) R_prev = T}) := by
      ext w; simp [Function.iterate_succ_apply']
    rw [hunion]; exact MeasurableSet.iUnion fun R_prev ↦ (ih R_prev).inter (hstep R_prev)

private lemma measurableSet_inducedEdges_eq {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {fz : Ω → Fin m → (Fin d → ℝ)} (hfz : Measurable fz) (E : Finset (Fin m × Fin m)) :
    MeasurableSet {w : Ω | inducedEdges (fz w) = E} := by
  have hcov_meas : ∀ a b : Fin m, MeasurableSet {w : Ω | covLexLt (fz w) a b} := fun a b ↦ by
    have hle : MeasurableSet {w : Ω | fz w a ≤ fz w b} := by
      have hp : {w : Ω | fz w a ≤ fz w b} = ⋂ j : Fin d, {w : Ω | fz w a j ≤ fz w b j} := by
        ext w; simp [Pi.le_def]
      rw [hp]; exact MeasurableSet.iInter fun j ↦ measurableSet_le
        ((measurable_pi_apply j).comp ((measurable_pi_apply a).comp hfz))
        ((measurable_pi_apply j).comp ((measurable_pi_apply b).comp hfz))
    have heq := measurableSet_eq_fun ((measurable_pi_apply a).comp hfz)
      ((measurable_pi_apply b).comp hfz)
    have hdef : {w : Ω | covLexLt (fz w) a b} =
        ({w : Ω | fz w a ≤ fz w b} \ {w : Ω | fz w a = fz w b}) ∪
        ({w : Ω | fz w a = fz w b} ∩ {w : Ω | a < b}) := by ext w; simp [covLexLt_def]
    rw [hdef]; exact (hle.diff heq).union (heq.inter (MeasurableSet.const (a < b)))
  have hmem_E : ∀ e : Fin m × Fin m, MeasurableSet {w : Ω | e ∈ inducedEdges (fz w)} := fun e ↦ by
    have h1 : {w : Ω | e ∈ inducedEdges (fz w)} =
        {w : Ω | covLexLt (fz w) e.2 e.1} ∩
        ⋂ i₂ : Fin m, ({w : Ω | covLexLt (fz w) e.2 i₂} ∩
          {w : Ω | covLexLt (fz w) i₂ e.1})ᶜ := by
      ext w
      change (e.1, e.2) ∈ inducedEdges (fz w) ↔ _
      rw [mem_inducedEdges_iff]
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and]
    rw [h1]; exact (hcov_meas e.2 e.1).inter (MeasurableSet.iInter fun i₂ ↦
      ((hcov_meas e.2 i₂).inter (hcov_meas i₂ e.1)).compl)
  have hall : {w : Ω | inducedEdges (fz w) = E} =
      ⋂ e : Fin m × Fin m, {w : Ω | e ∈ inducedEdges (fz w) ↔ e ∈ E} := by
    ext w; simp [Finset.ext_iff]
  rw [hall]; refine MeasurableSet.iInter fun e ↦ ?_
  by_cases he : e ∈ E
  · have hset : {w : Ω | e ∈ inducedEdges (fz w) ↔ e ∈ E} =
        {w : Ω | e ∈ inducedEdges (fz w)} := by ext w; simp [he]
    rw [hset]; exact hmem_E e
  · have hset : {w : Ω | e ∈ inducedEdges (fz w) ↔ e ∈ E} =
        ({w : Ω | e ∈ inducedEdges (fz w)})ᶜ := by ext w; simp [he]
    rw [hset]; exact (hmem_E e).compl

lemma measurableSet_rMG_subsample_eq {d n m : ℕ} (ω : Fin 2) (σ τ α : ℝ) (hm : m ≤ n)
    (v : Fin m → ℝ) (S : Finset (Fin m)) :
    MeasurableSet {𝒟 : Sample d n |
      rMG ω α v (inducedWeightedDAG (fun j : Fin m ↦ (𝒟 (Fin.castLE hm j)).1))
        (fun j : Fin m ↦ pHat ((𝒟 (Fin.castLE hm j)).1) σ τ 𝒟) = S} := by
  let fz : Sample d n → Fin m → (Fin d → ℝ) := fun 𝒟 j ↦ (𝒟 (Fin.castLE hm j)).1
  let fp : Sample d n → Fin m → ℝ := fun 𝒟 j ↦ pHat ((𝒟 (Fin.castLE hm j)).1) σ τ 𝒟
  have hfz : Measurable fz :=
    measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply (Fin.castLE hm j))
  have hfp : Measurable fp :=
    measurable_pi_iff.mpr fun j ↦ measurable_pHat_samplePoint (Fin.castLE hm j) σ τ
  have hpart : {𝒟 : Sample d n | rMG ω α v (inducedWeightedDAG (fz 𝒟)) (fp 𝒟) = S} =
      ⋃ E : Finset (Fin m × Fin m),
        ({𝒟 : Sample d n | inducedEdges (fz 𝒟) = E} ∩
          {𝒟 : Sample d n | rMG ω α v ⟨E, fun _ ↦ 0⟩ (fp 𝒟) = S}) := by
    ext 𝒟; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨inducedEdges (fz 𝒟), rfl, by
        rwa [← rMG_congr_edges ω α v (inducedWeightedDAG_edges (fz 𝒟))]⟩,
      fun ⟨E, hE, h⟩ ↦ by
        let G₀ : WeightedDigraph m := ⟨E, fun _ ↦ 0⟩
        have hE' : (inducedWeightedDAG (fz 𝒟)).edges = G₀.edges :=
          (inducedWeightedDAG_edges (fz 𝒟)).trans hE
        rwa [rMG_congr_edges ω α v hE']⟩
  rw [hpart]
  exact MeasurableSet.iUnion fun E ↦
    (measurableSet_inducedEdges_eq hfz E).inter (measurableSet_rMG_fixedGraph_eq ω α v _ hfp S)

lemma measurableSet_mgSelectionSet {d n m : ℕ} (ω : Fin 2) (σ τ α : ℝ) (hm : m ≤ n)
    (v : Fin m → ℝ) (𝒟 : Sample d n) :
    MeasurableSet (mgSelectionSet ω σ τ α hm v 𝒟) := by
  classical
  let R := rMG ω α v (inducedWeightedDAG (fun j : Fin m ↦ (𝒟 (Fin.castLE hm j)).1))
    (fun j : Fin m ↦ pHat ((𝒟 (Fin.castLE hm j)).1) σ τ 𝒟)
  have heq : mgSelectionSet ω σ τ α hm v 𝒟 =
      {x : Fin d → ℝ | ∃ z ∈ R.image (fun i : Fin m ↦ (𝒟 (Fin.castLE hm i)).1), z ≤ x} := by
    ext x; simp [mgSelectionSet, R]
  rw [heq]; exact measurableSet_upperClosure_finite _

/-- `mgSelectionSet` satisfies `IsBorelSelectionRule` for all parameters `ω, σ, τ, α, v`. -/
theorem isBorelSelectionRule_mgSelectionSet {d n m : ℕ} (ω : Fin 2) (σ τ α : ℝ) (hm : m ≤ n)
    (v : Fin m → ℝ) :
    IsBorelSelectionRule (mgSelectionSet (d := d) (n := n) (m := m) ω σ τ α hm v) := by
  rw [isBorelSelectionRule_def]
  refine ⟨measurableSet_mgSelectionSet ω σ τ α hm v, ?_, fun K hK ↦ ?_⟩
  · have heq : {q : Sample d n × (Fin d → ℝ) | q.2 ∈ mgSelectionSet ω σ τ α hm v q.1} =
        ⋃ S : Finset (Fin m),
          ((Prod.fst ⁻¹' {𝒟 : Sample d n |
            rMG ω α v (inducedWeightedDAG (fun j : Fin m ↦ (𝒟 (Fin.castLE hm j)).1))
              (fun j : Fin m ↦ pHat ((𝒟 (Fin.castLE hm j)).1) σ τ 𝒟) = S}) ∩
            ⋃ i ∈ S, {q : Sample d n × (Fin d → ℝ) | (q.1 (Fin.castLE hm i)).1 ≤ q.2}) := by
      ext ⟨𝒟, x⟩; simp [mgSelectionSet]
    rw [heq]
    refine MeasurableSet.iUnion fun S ↦
      ((measurableSet_rMG_subsample_eq ω σ τ α hm v S).preimage measurable_fst).inter
        (Finset.measurableSet_biUnion S fun i _ ↦ ?_)
    have hp : {q : Sample d n × (Fin d → ℝ) | (q.1 (Fin.castLE hm i)).1 ≤ q.2} =
        ⋂ c : Fin d, {q : Sample d n × (Fin d → ℝ) | (q.1 (Fin.castLE hm i)).1 c ≤ q.2 c} := by
      ext q; simp [Pi.le_def]
    rw [hp]; exact MeasurableSet.iInter fun c ↦ measurableSet_le
      ((measurable_pi_apply c).comp (measurable_fst.comp
        ((measurable_pi_apply (Fin.castLE hm i)).comp measurable_fst)))
      ((measurable_pi_apply c).comp measurable_snd)
  · let shadow := {z : Fin d → ℝ | ∃ x ∈ K, z ≤ x}
    have hshadow : MeasurableSet shadow := (isClosed_lowerShadow_of_isCompact hK).measurableSet
    have heq : {𝒟 : Sample d n | (mgSelectionSet ω σ τ α hm v 𝒟 ∩ K).Nonempty} =
        ⋃ S : Finset (Fin m),
          ({𝒟 : Sample d n |
            rMG ω α v (inducedWeightedDAG (fun j : Fin m ↦ (𝒟 (Fin.castLE hm j)).1))
              (fun j : Fin m ↦ pHat ((𝒟 (Fin.castLE hm j)).1) σ τ 𝒟) = S} ∩
            ⋃ i ∈ S, {𝒟 : Sample d n | (𝒟 (Fin.castLE hm i)).1 ∈ shadow}) := by
      ext 𝒟
      simp only [Set.Nonempty, Set.mem_inter_iff, mem_mgSelectionSet_iff, Set.mem_ofPred_eq,
        Set.mem_iUnion, shadow]
      exact ⟨fun ⟨x, ⟨i, hi, hix⟩, hxK⟩ ↦ ⟨_, rfl, i, hi, x, hxK, hix⟩,
        fun ⟨_, rfl, i, hi, x, hxK, hix⟩ ↦ ⟨x, ⟨i, hi, hix⟩, hxK⟩⟩
    rw [heq]
    exact MeasurableSet.iUnion fun S ↦ (measurableSet_rMG_subsample_eq ω σ τ α hm v S).inter
      (Finset.measurableSet_biUnion S fun i _ ↦
        hshadow.preimage (measurable_fst.comp (measurable_pi_apply (Fin.castLE hm i))))

private lemma measurableSet_mgSelectionSet_subset_superLevelSet {d n m : ℕ} (ω : Fin 2)
    (σ τ α : ℝ) (hm : m ≤ n) (v : Fin m → ℝ) {P : CovariateResponseLaw d}
    (hU : IsUpperSet (superLevelSet τ P.regFun)) :
    MeasurableSet
      {𝒟 : Sample d n | mgSelectionSet ω σ τ α hm v 𝒟 ⊆ superLevelSet τ P.regFun} := by
  have heq : {𝒟 : Sample d n | mgSelectionSet ω σ τ α hm v 𝒟 ⊆ superLevelSet τ P.regFun} =
      ⋃ S : Finset (Fin m),
        ({𝒟 : Sample d n |
          rMG ω α v (inducedWeightedDAG (fun j : Fin m ↦ (𝒟 (Fin.castLE hm j)).1))
            (fun j : Fin m ↦ pHat ((𝒟 (Fin.castLE hm j)).1) σ τ 𝒟) = S} ∩
          ⋂ i ∈ S, {𝒟 : Sample d n | τ ≤ P.regFun ((𝒟 (Fin.castLE hm i)).1)}) := by
    ext 𝒟; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun hsub ↦ ⟨_, rfl, fun i hi ↦ mem_superLevelSet_iff.mp
        (hsub (mem_mgSelectionSet_iff.mpr ⟨i, hi, le_rfl⟩))⟩,
      fun ⟨S, hS, hall⟩ x hx ↦ by
        rw [mem_mgSelectionSet_iff, hS] at hx
        obtain ⟨i, hiS, hix⟩ := hx
        exact hU hix (mem_superLevelSet_iff.mpr (hall i hiS))⟩
  rw [heq]
  exact MeasurableSet.iUnion fun S ↦
    (measurableSet_rMG_subsample_eq ω σ τ α hm v S).inter
      (MeasurableSet.biInter S.countable_toSet fun i _ ↦ measurableSet_le measurable_const
        ((measurable_regFun P).comp
          (measurable_fst.comp (measurable_pi_apply (Fin.castLE hm i)))))

/-- Conditional Type I error control of `mgSelectionSet` over `classUpp d τ σ`. -/
theorem condSampleMeasure_mgSelectionSet_subset_superLevelSet_ge_of_mem_classUpp
    {d n m : ℕ} (ω : Fin 2) (hm : m ≤ n) {σ τ α : ℝ} (hσ : 0 < σ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {v : Fin m → ℝ} (hv : ∀ i : Fin m, 0 < v i)
    {P : CovariateResponseLaw d} (hP : P ∈ classUpp d τ σ) (X : Fin n → (Fin d → ℝ)) :
    1 - α ≤ (P.condSampleMeasure X).real
      {𝒟 : Sample d n | mgSelectionSet ω σ τ α hm v 𝒟 ⊆ superLevelSet τ P.regFun} := by
  classical
  obtain ⟨hP_prob, hP_upp, _⟩ := mem_classUpp_iff.mp hP
  let _ := hP_prob.isProbabilityMeasure_condSampleMeasure X
  let X_sub : Fin m → (Fin d → ℝ) := fun j ↦ X (Fin.castLE hm j)
  let fp : Sample d n → (Fin m → ℝ) := fun 𝒟 j ↦ pHat (X_sub j) σ τ 𝒟
  have hfp_meas : Measurable fp := measurable_pi_iff.mpr fun j ↦ measurable_pHat (X_sub j) σ τ
  let Qset : Set (Measure (Fin m → ℝ)) :=
    {Q | ∃ P' ∈ classUpp d τ σ, Q = (P'.condSampleMeasure X).map fp}
  let H : Fin m → Set (Measure (Fin m → ℝ)) :=
    fun i ↦ {Q | ∃ P' ∈ classUpp d τ σ, P'.regFun (X_sub i) < τ ∧
      Q = (P'.condSampleMeasure X).map fp}
  have hQset_valid :
      ∀ Q ∈ Qset, IsProbabilityMeasure Q ∧ ∀ᵐ p ∂Q, ∀ i : Fin m, p i ∈ Set.Ioc (0 : ℝ) 1 := by
    rintro _ ⟨P', hP', rfl⟩
    let _ := (mem_classUpp_iff.mp hP').1.isProbabilityMeasure_condSampleMeasure X
    refine ⟨(Measure.isProbabilityMeasure_map_iff hfp_meas.aemeasurable).mpr inferInstance, ?_⟩
    have hE_meas : MeasurableSet {p : Fin m → ℝ | ∀ i : Fin m, p i ∈ Set.Ioc (0 : ℝ) 1} := by
      have heq : {p : Fin m → ℝ | ∀ i : Fin m, p i ∈ Set.Ioc (0 : ℝ) 1} =
          ⋂ i : Fin m, ({p : Fin m → ℝ | 0 < p i} ∩ {p : Fin m → ℝ | p i ≤ 1}) := by
        ext p; simp [Set.mem_Ioc]
      rw [heq]; exact MeasurableSet.iInter fun i ↦
        (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
          (measurableSet_le (measurable_pi_apply i) measurable_const)
    rw [ae_iff]; change (P'.condSampleMeasure X).map fp
        {p : Fin m → ℝ | ∀ i : Fin m, p i ∈ Set.Ioc (0 : ℝ) 1}ᶜ = 0
    rw [Measure.map_apply hfp_meas hE_meas.compl]
    have hpre : fp ⁻¹' {p : Fin m → ℝ | ∀ i : Fin m, p i ∈ Set.Ioc (0 : ℝ) 1}ᶜ = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun 𝒟 h ↦ h fun j ↦ pHat_mem_Ioc (X_sub j) σ τ 𝒟
    rw [hpre, measure_empty]
  have hH_valid :
      ∀ i : Fin m, H i ⊆ {Q ∈ Qset | ∀ t ∈ Set.Ioc (0 : ℝ) 1, Q.real {p | p i ≤ t} ≤ t} := by
    rintro i _ ⟨P', hP'_upp, hP'_lt, rfl⟩
    refine ⟨⟨P', hP'_upp, rfl⟩, fun t ht ↦ ?_⟩
    rw [map_measureReal_apply hfp_meas (measurableSet_le (measurable_pi_apply i) measurable_const)]
    exact condSampleMeasure_pHat_le_le_of_mem_classUpp_Ioc (X_sub i) hσ ht hP'_upp hP'_lt X
  let G' := inducedWeightedDAG X_sub
  have hG'_cons : G'.edges ⊆ (hypothesisGraph H).edges := by
    intro e he; rw [inducedWeightedDAG_edges] at he
    have hle_X : X_sub e.2 ≤ X_sub e.1 := covLexLt_le (mem_inducedEdges_iff.mp he).1
    rw [mem_hypothesisGraph_edges_iff]; rintro _ ⟨P', hP'_upp, hP'_lt, rfl⟩
    refine ⟨P', hP'_upp, ?_, rfl⟩; by_contra hge; push Not at hge
    exact hP'_lt.not_ge (mem_superLevelSet_iff.mp
      ((mem_classUpp_iff.mp hP'_upp).2.1 hle_X (mem_superLevelSet_iff.mpr hge)))
  let Q₀ : Measure (Fin m → ℝ) := (P.condSampleMeasure X).map fp
  have hfwer := (controlsFWEROnDAG_def _).mp (controlsFWEROnDAG_rMG ω hv)
    Qset hQset_valid H hH_valid G' (isPolyforestWeightedDAG_inducedWeightedDAG X_sub)
    hG'_cons α hα Q₀ ⟨P, hP, rfl⟩
  let E_err : Set (Fin m → ℝ) := {p : Fin m → ℝ | (rMG ω α v G' p ∩ trueNullIndices H Q₀).Nonempty}
  have hE_err_meas : MeasurableSet E_err := by
    have heq : E_err = ⋃ S : Finset (Fin m),
        ({p : Fin m → ℝ | rMG ω α v G' p = S} ∩
          {_p : Fin m → ℝ | (S ∩ trueNullIndices H Q₀).Nonempty}) := by ext p; simp [E_err]
    rw [heq]; exact MeasurableSet.iUnion fun S ↦
      (measurableSet_rMG_fixedGraph_eq ω α v G' measurable_id S).inter (MeasurableSet.const _)
  have hpull_err : (P.condSampleMeasure X).real (fp ⁻¹' E_err) ≤ α := by
    rwa [← map_measureReal_apply hfp_meas hE_err_meas]
  have hsub_meas := measurableSet_mgSelectionSet_subset_superLevelSet ω σ τ α hm v hP_upp
  have hcompl_le :
      (P.condSampleMeasure X).real
        ({𝒟 : Sample d n | mgSelectionSet ω σ τ α hm v 𝒟 ⊆ superLevelSet τ P.regFun})ᶜ ≤
      (P.condSampleMeasure X).real (fp ⁻¹' E_err) := by
    let _ : ∀ i : Fin n, IsProbabilityMeasure (P.cond (X i)) :=
      fun i ↦ hP_prob.isProbabilityMeasure_cond (X i)
    rw [P.condSampleMeasure_real_apply X hsub_meas.compl,
      P.condSampleMeasure_real_apply X (hE_err_meas.preimage hfp_meas)]
    refine measureReal_mono fun y hy ↦ ?_
    obtain ⟨z, hz_mem, hz_not⟩ := Set.not_subset.mp hy
    obtain ⟨i, hi_rMG, hXi_le_z⟩ := mem_mgSelectionSet_iff.mp hz_mem
    have hXi_lt : P.regFun (X_sub i) < τ := by
      by_contra hge; push Not at hge
      exact hz_not (hP_upp hXi_le_z (mem_superLevelSet_iff.mpr hge))
    exact ⟨i, Finset.mem_inter.mpr ⟨by simpa [G', fp, X_sub] using hi_rMG,
      mem_trueNullIndices_iff.mpr ⟨P, hP, hXi_lt, rfl⟩⟩⟩
  linarith [probReal_compl_eq_one_sub (μ := P.condSampleMeasure X) hsub_meas,
    hcompl_le.trans hpull_err]

/-- Conditional Type I error control of `mgSelectionSet` over `classMon d σ` (`ISS.tex:2194`). -/
theorem condSampleMeasure_mgSelectionSet_subset_superLevelSet_ge
    {d n m : ℕ} (ω : Fin 2) (hm : m ≤ n) {σ τ α : ℝ} (hσ : 0 < σ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {v : Fin m → ℝ} (hv : ∀ i : Fin m, 0 < v i)
    {P : CovariateResponseLaw d} (hP : P ∈ classMon d σ) (X : Fin n → (Fin d → ℝ)) :
    1 - α ≤ (P.condSampleMeasure X).real
      {𝒟 : Sample d n | mgSelectionSet ω σ τ α hm v 𝒟 ⊆ superLevelSet τ P.regFun} :=
  condSampleMeasure_mgSelectionSet_subset_superLevelSet_ge_of_mem_classUpp ω hm hσ hα hv
    (classMon_subset_classUpp τ σ hP) X

/-- Marginal Type I error control of `mgSelectionSet` over `classMon d σ`. -/
theorem sampleMeasure_mgSelectionSet_subset_superLevelSet_ge
    {d n m : ℕ} (ω : Fin 2) (hm : m ≤ n) {σ τ α : ℝ} (hσ : 0 < σ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {v : Fin m → ℝ} (hv : ∀ i : Fin m, 0 < v i)
    {P : CovariateResponseLaw d} (hP : P ∈ classMon d σ) :
    1 - α ≤ (P.sampleMeasure n).real
      {𝒟 : Sample d n | mgSelectionSet ω σ τ α hm v 𝒟 ⊆ superLevelSet τ P.regFun} := by
  obtain ⟨hP_prob, hP_upp, _⟩ := mem_classUpp_iff.mp (classMon_subset_classUpp τ σ hP)
  exact hP_prob.sampleMeasure_real_ge_of_condSampleMeasure_ge
    (measurableSet_mgSelectionSet_subset_superLevelSet ω σ τ α hm v hP_upp)
    (Eventually.of_forall fun X ↦
      condSampleMeasure_mgSelectionSet_subset_superLevelSet_ge ω hm hσ hα hv hP X)

/-- Membership of `mgSelectionSet` in `upperHullControlSets` (`ISS.tex` line 2692). -/
theorem mgSelectionSet_mem_upperHullControlSets_classMon
    {d n m : ℕ} (ω : Fin 2) (hm : m ≤ n) {σ τ α : ℝ} (hσ : 0 < σ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {v : Fin m → ℝ} (hv : ∀ i : Fin m, 0 < v i) :
    mgSelectionSet (d := d) (n := n) (m := m) ω σ τ α hm v ∈
      upperHullControlSets n m hm τ α (classMon d σ) :=
  mem_upperHullControlSets_iff.mpr
    ⟨mem_typeIControlSets_iff.mpr ⟨isBorelSelectionRule_mgSelectionSet ω σ τ α hm v,
        fun _ hP ↦ sampleMeasure_mgSelectionSet_subset_superLevelSet_ge ω hm hσ hα hv hP⟩,
      fun _ _ ↦ Eventually.of_forall fun 𝒟 ↦ ⟨_, mgSelectionSet_def ω σ τ α hm v 𝒟⟩⟩

lemma upperHullControlSets_antitone {d n m : ℕ} (hm : m ≤ n) (τ α : ℝ)
    {Fam₁ Fam₂ : Set (CovariateResponseLaw d)} (hsub : Fam₁ ⊆ Fam₂) :
    upperHullControlSets n m hm τ α Fam₂ ⊆ upperHullControlSets n m hm τ α Fam₁ :=
  fun _ h ↦ mem_upperHullControlSets_iff.mpr
    ⟨typeIControlSets_antitone τ α hsub (mem_upperHullControlSets_iff.mp h).1,
      fun P hP ↦ (mem_upperHullControlSets_iff.mp h).2 P (hsub hP)⟩

/-! ### Section 5: Appendix C.2 Covariate Box, Grid Atoms, Marginal, and Law `P_{q, M}` -/

/-- Lower-left corner `x_A = (0, 1/2, 0, \dots, 0)^\top \in \mathbb{R}^d` (`ISS.tex:2440`). -/
noncomputable def mgOriginA (d : ℕ) : Fin d → ℝ :=
  fun l ↦ if l.val = 1 then (1 / 2 : ℝ) else 0

@[simp]
lemma mgOriginA_apply (d : ℕ) (l : Fin d) :
    mgOriginA d l = if l.val = 1 then (1 / 2 : ℝ) else 0 := by rfl

/-- Superlevel box `A = [0, 1/2] \times [1/2, 1] \times [0, 1/2]^{d - 2}` (`ISS.tex:2430`). -/
noncomputable def mgBoxA (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun l : Fin d ↦
    if l.val = 1 then Set.Icc (1 / 2 : ℝ) 1 else Set.Icc (0 : ℝ) (1 / 2)

lemma mgBoxA_def (d : ℕ) :
    mgBoxA d = Set.pi Set.univ (fun l : Fin d ↦
      if l.val = 1 then Set.Icc (1 / 2 : ℝ) 1 else Set.Icc (0 : ℝ) (1 / 2)) := by rfl

lemma mem_mgBoxA_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ mgBoxA d ↔ ∀ l : Fin d, mgOriginA d l ≤ x l ∧ x l ≤ mgOriginA d l + 1 / 2 := by
  simp only [mgBoxA, Set.mem_pi, Set.mem_univ, forall_true_left, mgOriginA_apply]
  exact forall_congr' fun _ ↦ by split_ifs <;> simp only [Set.mem_Icc] <;> norm_num

lemma mgOriginA_le_of_mem_mgBoxA {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ mgBoxA d) :
    mgOriginA d ≤ x := fun l ↦ (mem_mgBoxA_iff.mp hx l).1

lemma isClosed_mgBoxA (d : ℕ) : IsClosed (mgBoxA d) := by
  rw [mgBoxA_def]; exact isClosed_set_pi fun _ _ ↦ by split_ifs <;> exact isClosed_Icc

lemma measurableSet_mgBoxA (d : ℕ) : MeasurableSet (mgBoxA d) := (isClosed_mgBoxA d).measurableSet

lemma mg_volume_pi_Icc {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ l : Fin d, a l ≤ b l) :
    (volume : Measure (Fin d → ℝ)) (Set.pi Set.univ fun l : Fin d ↦ Set.Icc (a l) (b l)) =
      ENNReal.ofReal (∏ l : Fin d, (b l - a l)) := by
  rw [volume_pi, Measure.pi_pi]; simp_rw [Real.volume_Icc]
  rw [← ENNReal.ofReal_prod_of_nonneg fun l _ ↦ sub_nonneg.mpr (hab l)]

lemma volume_mgBoxA (d : ℕ) :
    (volume : Measure (Fin d → ℝ)) (mgBoxA d) = ENNReal.ofReal (1 / (2 : ℝ) ^ d) := by
  have heq : mgBoxA d =
      Set.pi Set.univ (fun l : Fin d ↦ Set.Icc (mgOriginA d l) (mgOriginA d l + 1 / 2)) := by
    ext x; simp only [mem_mgBoxA_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]
  rw [heq, mg_volume_pi_Icc _ _ fun _ ↦ by linarith]; simp

/-- Discrete grid atom `z_{\bm{j}} = (j_1 - 1, \frac{j_2}{2q} - 1, 0, \dots, 0)^\top` (`ISS.tex`).
-/
noncomputable def mgGridAtom (d q : ℕ) (j : Fin 2 × Fin q) : Fin d → ℝ :=
  fun l ↦ if l.val = 0 then (j.1.val : ℝ)
    else if l.val = 1 then ((j.2.val : ℝ) + 1) / (2 * (q : ℝ)) - 1 else 0

@[simp]
lemma mgGridAtom_apply (d q : ℕ) (j : Fin 2 × Fin q) (l : Fin d) :
    mgGridAtom d q j l = if l.val = 0 then (j.1.val : ℝ)
      else if l.val = 1 then ((j.2.val : ℝ) + 1) / (2 * (q : ℝ)) - 1 else 0 := by rfl

lemma mgGridAtom_coord_one_le_neg_half {d q : ℕ} (hd : 2 ≤ d) (j : Fin 2 × Fin q) :
    mgGridAtom d q j ⟨1, by omega⟩ ≤ -(1 / 2 : ℝ) := by
  simp only [mgGridAtom_apply, one_ne_zero, ↓reduceIte]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.2.isLt
  have hj_le : (j.2.val : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2.isLt
  have hdiv : ((j.2.val : ℝ) + 1) / (2 * (q : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
  linarith

lemma mgGridAtom_injective {d q : ℕ} (hd : 2 ≤ d) : Function.Injective (mgGridAtom d q) := by
  intro j₁ j₂ heq
  have h0 := congrFun heq ⟨0, by omega⟩; have h1 := congrFun heq ⟨1, by omega⟩
  simp only [mgGridAtom_apply, ↓reduceIte, one_ne_zero] at h0 h1
  have hq_pos : (0 : ℝ) < 2 * (q : ℝ) := by
    have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j₁.2.isLt
    positivity
  have hj2_real : (j₁.2.val : ℝ) + 1 = (j₂.2.val : ℝ) + 1 :=
    (div_left_inj₀ hq_pos.ne').mp (by linarith)
  exact Prod.ext (Fin.ext (by exact_mod_cast h0))
    (Fin.ext (by exact_mod_cast (by linarith : (j₁.2.val : ℝ) = j₂.2.val)))

lemma mgGridAtom_notMem_mgBoxA {d q : ℕ} (hd : 2 ≤ d) (j : Fin 2 × Fin q) :
    mgGridAtom d q j ∉ mgBoxA d := fun hmem ↦ by
  have h1 : (1 / 2 : ℝ) ≤ mgGridAtom d q j ⟨1, by omega⟩ := by
    simpa using (mem_mgBoxA_iff.mp hmem ⟨1, by omega⟩).1
  linarith [mgGridAtom_coord_one_le_neg_half hd j]

lemma mgGridAtom_le_mgGridAtom_iff {d q : ℕ} (hd : 2 ≤ d) (j₁ j₂ : Fin 2 × Fin q) :
    mgGridAtom d q j₁ ≤ mgGridAtom d q j₂ ↔ j₁.1 ≤ j₂.1 ∧ j₁.2 ≤ j₂.2 := by
  have hq_pos : (0 : ℝ) < 2 * (q : ℝ) := by
    have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j₁.2.isLt
    positivity
  constructor
  · intro hle
    have h0 := hle ⟨0, by omega⟩; have h1 := hle ⟨1, by omega⟩
    simp only [mgGridAtom_apply, ↓reduceIte, one_ne_zero] at h0 h1
    have h1' : (j₁.2.val : ℝ) + 1 ≤ (j₂.2.val : ℝ) + 1 :=
      (div_le_div_iff_of_pos_right hq_pos).mp (by linarith)
    exact ⟨Fin.le_iff_val_le_val.mpr (by exact_mod_cast h0),
      Fin.le_iff_val_le_val.mpr (by exact_mod_cast (by linarith : (j₁.2.val : ℝ) ≤ j₂.2.val))⟩
  · rintro ⟨hc, hr⟩ l; simp only [mgGridAtom_apply]; split_ifs
    · exact_mod_cast Fin.le_iff_val_le_val.mp hc
    · have hr' : (j₁.2.val : ℝ) + 1 ≤ (j₂.2.val : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (Fin.le_iff_val_le_val.mp hr) 1
      linarith [div_le_div_of_nonneg_right hr' hq_pos.le]
    · exact le_rfl

lemma mgGridAtom_le_of_mem_mgBoxA_iff {d q : ℕ} (hd : 2 ≤ d) (j : Fin 2 × Fin q)
    {x : Fin d → ℝ} (hx : x ∈ mgBoxA d) :
    mgGridAtom d q j ≤ x ↔ j.1 = 0 := by
  constructor
  · intro hle
    have h0 := hle ⟨0, by omega⟩; have hx0 := (mem_mgBoxA_iff.mp hx ⟨0, by omega⟩).2
    simp only [mgGridAtom_apply, ↓reduceIte, mgOriginA_apply, zero_ne_one] at h0 hx0
    have hnat : j.1.val < 1 := by exact_mod_cast (by linarith : (j.1.val : ℝ) < 1)
    exact Fin.ext (by omega)
  · intro hj0 l
    have hxl := (mem_mgBoxA_iff.mp hx l).1
    by_cases hl0 : l.val = 0
    · simp [mgGridAtom_apply, hl0, hj0]; simpa [mgOriginA_apply, show l.val ≠ 1 by omega] using hxl
    · by_cases hl1 : l.val = 1
      · have hxl1 : (1 / 2 : ℝ) ≤ x l := by simpa [mgOriginA_apply, hl1] using hxl
        have hj1 : mgGridAtom d q j l ≤ -(1 / 2 : ℝ) := by
          simpa [show l = ⟨1, by omega⟩ from Fin.ext hl1] using
            mgGridAtom_coord_one_le_neg_half hd j
        linarith
      · simp [mgGridAtom_apply, hl0, hl1]; simpa [mgOriginA_apply, hl1] using hxl

lemma not_le_mgGridAtom_of_mem_mgBoxA {d q : ℕ} (hd : 2 ≤ d) (j : Fin 2 × Fin q)
    {x : Fin d → ℝ} (hx : x ∈ mgBoxA d) :
    ¬(x ≤ mgGridAtom d q j) := fun hle ↦ by
  have hx1 : (1 / 2 : ℝ) ≤ x ⟨1, by omega⟩ := by simpa using (mem_mgBoxA_iff.mp hx ⟨1, by omega⟩).1
  linarith [hle ⟨1, by omega⟩, mgGridAtom_coord_one_le_neg_half hd j]

/-- Covariate marginal distribution `\mu_q` (`ISS.tex` lines 2434–2440). -/
noncomputable def mgMarginal (d q : ℕ) : Measure (Fin d → ℝ) :=
  if 2 ≤ d ∧ 1 ≤ q then
    ENNReal.ofReal (((2 : ℝ) ^ d - 1) / ((2 : ℝ) ^ (d + 1) * (q : ℝ))) •
        (∑ j : Fin 2 × Fin q, Measure.dirac (mgGridAtom d q j)) +
      (volume : Measure (Fin d → ℝ)).restrict (mgBoxA d)
  else unitCubeUnif d

lemma mgMarginal_of_valid {d q : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q) :
    mgMarginal d q =
      ENNReal.ofReal (((2 : ℝ) ^ d - 1) / ((2 : ℝ) ^ (d + 1) * (q : ℝ))) •
          (∑ j : Fin 2 × Fin q, Measure.dirac (mgGridAtom d q j)) +
        (volume : Measure (Fin d → ℝ)).restrict (mgBoxA d) := by simp [mgMarginal, hd, hq]

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (B : Set α) : (∑ i ∈ s, μ i) B = ∑ i ∈ s, μ i B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

instance instIsProbabilityMeasureMgMarginal (d q : ℕ) :
    IsProbabilityMeasure (mgMarginal d q) := by
  by_cases h : 2 ≤ d ∧ 1 ≤ q
  · obtain ⟨hd, hq⟩ := h; refine ⟨?_⟩
    rw [mgMarginal_of_valid hd hq, add_apply, smul_apply, finset_sum_measure_apply,
      Measure.restrict_apply_univ, volume_mgBoxA, smul_eq_mul]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hc_nn : 0 ≤ ((2 : ℝ) ^ d - 1) / ((2 : ℝ) ^ (d + 1) * (q : ℝ)) :=
      div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by positivity)
    have hcast : (∑ j : Fin 2 × Fin q, Measure.dirac (mgGridAtom d q j) Set.univ) =
        ENNReal.ofReal (2 * (q : ℝ)) := by
      simp [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_natCast]
    rw [hcast, ← ENNReal.ofReal_mul hc_nn,
      ← ENNReal.ofReal_add (mul_nonneg hc_nn (by positivity)) (by positivity)]
    have hsum1 : ((2 : ℝ) ^ d - 1) / ((2 : ℝ) ^ (d + 1) * (q : ℝ)) * (2 * (q : ℝ)) +
        1 / (2 : ℝ) ^ d = 1 := by rw [pow_succ]; field_simp [hq_pos.ne']; ring
    rw [hsum1, ENNReal.ofReal_one]
  · simp only [mgMarginal, h, ↓reduceIte]; infer_instance

lemma mgMarginal_real_singleton_atom {d q : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q)
    (j : Fin 2 × Fin q) :
    (mgMarginal d q).real {mgGridAtom d q j} =
      ((2 : ℝ) ^ d - 1) / ((2 : ℝ) ^ (d + 1) * (q : ℝ)) := by
  have hc_nn : 0 ≤ ((2 : ℝ) ^ d - 1) / ((2 : ℝ) ^ (d + 1) * (q : ℝ)) :=
    div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by positivity)
  have hmeas_s : MeasurableSet ({mgGridAtom d q j} : Set (Fin d → ℝ)) := measurableSet_singleton _
  have hvol0 : (volume : Measure (Fin d → ℝ)).restrict (mgBoxA d) {mgGridAtom d q j} = 0 := by
    rw [Measure.restrict_apply hmeas_s]
    have hemp : {mgGridAtom d q j} ∩ mgBoxA d = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun x hx ↦ mgGridAtom_notMem_mgBoxA hd j (hx.1 ▸ hx.2)
    rw [hemp, measure_empty]
  have hdirac_sum : (∑ k : Fin 2 × Fin q, Measure.dirac (mgGridAtom d q k))
      {mgGridAtom d q j} = 1 := by
    rw [finset_sum_measure_apply, Finset.sum_eq_single j]
    · simp [Measure.dirac_apply' _ hmeas_s]
    · intro k _ hkj
      have hne : mgGridAtom d q k ≠ mgGridAtom d q j := fun h ↦ hkj (mgGridAtom_injective hd h)
      simp [Measure.dirac_apply' _ hmeas_s, Set.indicator_of_notMem, hne]
    · exact fun habs ↦ absurd (Finset.mem_univ j) habs
  rw [Measure.real, mgMarginal_of_valid hd hq, add_apply, hvol0, add_zero, smul_apply,
    hdirac_sum, smul_eq_mul, mul_one, ENNReal.toReal_ofReal hc_nn]

lemma mgMarginal_apply_of_subset_compl_atoms {d q : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q)
    {B : Set (Fin d → ℝ)} (hB : MeasurableSet B)
    (hdisj : ∀ j : Fin 2 × Fin q, mgGridAtom d q j ∉ B) :
    mgMarginal d q B = (volume : Measure (Fin d → ℝ)) (B ∩ mgBoxA d) := by
  rw [mgMarginal_of_valid hd hq, add_apply, Measure.restrict_apply hB]
  have hsum0 : (∑ j : Fin 2 × Fin q, Measure.dirac (mgGridAtom d q j)) B = 0 := by
    rw [finset_sum_measure_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [Measure.dirac_apply' _ hB, Set.indicator_of_notMem (hdisj j)]
  simp [hsum0]

lemma mgMarginal_real_of_subset_mgBoxA {d q : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q)
    {B : Set (Fin d → ℝ)} (hB : MeasurableSet B) (hsub : B ⊆ mgBoxA d) :
    (mgMarginal d q).real B = (volume : Measure (Fin d → ℝ)).real B := by
  rw [Measure.real, mgMarginal_apply_of_subset_compl_atoms hd hq hB
      (fun j hj ↦ mgGridAtom_notMem_mgBoxA hd j (hsub hj)),
    Set.inter_eq_left.mpr hsub, ← Measure.real]

lemma mgMarginal_real_mgBoxA {d q : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q) :
    (mgMarginal d q).real (mgBoxA d) = 1 / (2 : ℝ) ^ d := by
  rw [mgMarginal_real_of_subset_mgBoxA hd hq (measurableSet_mgBoxA d) Set.Subset.rfl,
    Measure.real, volume_mgBoxA, ENNReal.toReal_ofReal (by positivity)]

lemma mg_fin_univ_nonempty {d : ℕ} (hd : 1 ≤ d) :
    (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩

/-- Regression function `\eta_{q, M}` on `ℝ^d` (`ISS.tex` lines 2441–2447). -/
noncomputable def mgRegFun (d : ℕ) (τ γ lam M : ℝ) (x : Fin d → ℝ) : ℝ := by
  classical
  exact if hd : 1 ≤ d then
    if mgOriginA d ≤ x then
      τ + lam * Finset.univ.inf' (mg_fin_univ_nonempty hd)
        (fun l : Fin d ↦ (x l - mgOriginA d l) ^ γ)
    else τ - M
  else τ - M

lemma mgRegFun_of_le {d : ℕ} (hd : 1 ≤ d) (τ γ lam M : ℝ) {x : Fin d → ℝ}
    (hx : mgOriginA d ≤ x) :
    mgRegFun d τ γ lam M x =
      τ + lam * Finset.univ.inf' (mg_fin_univ_nonempty hd)
        (fun l : Fin d ↦ (x l - mgOriginA d l) ^ γ) := by
  classical unfold mgRegFun; rw [dite_eq_left_of_eq_true (eq_true hd)]; simp [hx]

lemma mgRegFun_of_not_le (d : ℕ) (τ γ lam M : ℝ) {x : Fin d → ℝ}
    (hx : ¬(mgOriginA d ≤ x)) : mgRegFun d τ γ lam M x = τ - M := by
  classical simp [mgRegFun, hx]

lemma measurable_mgRegFun (d : ℕ) (τ γ lam M : ℝ) : Measurable (mgRegFun d τ γ lam M) := by
  classical
  by_cases hd : 1 ≤ d
  · have hle_meas : MeasurableSet {x : Fin d → ℝ | mgOriginA d ≤ x} :=
      (isClosed_upperOrthant (mgOriginA d)).measurableSet
    have hind : ∀ (s : Finset (Fin d)) (hs : s.Nonempty) (g : Fin d → (Fin d → ℝ) → ℝ),
        (∀ l ∈ s, Measurable (g l)) → Measurable (fun x ↦ s.inf' hs (fun l ↦ g l x)) := by
      intro s hs g hg
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a => simpa using hg a (Finset.mem_singleton_self a)
      | cons a t _ hne' ih =>
        simp_rw [Finset.inf'_cons hne']
        exact (hg a (Finset.mem_cons_self a t)).inf
          (ih fun l hl ↦ hg l (Finset.mem_cons_of_mem hl))
    have hinf_meas := hind _ (mg_fin_univ_nonempty hd) (fun l x ↦ (x l - mgOriginA d l) ^ γ)
      fun l _ ↦ (((measurable_pi_apply l).sub measurable_const).pow_const γ)
    have heq : mgRegFun d τ γ lam M = fun x ↦
        if x ∈ {z : Fin d → ℝ | mgOriginA d ≤ z} then
          τ + lam * Finset.univ.inf' (mg_fin_univ_nonempty hd)
            (fun l : Fin d ↦ (x l - mgOriginA d l) ^ γ)
        else τ - M := by ext x; simp [mgRegFun, hd]
    rw [heq]; exact Measurable.ite hle_meas (measurable_const.add (measurable_const.mul hinf_meas))
      measurable_const
  · have heq : mgRegFun d τ γ lam M = fun _ ↦ τ - M := by ext x; simp [mgRegFun, hd]
    rw [heq]; exact measurable_const

/-- Joint covariate-response distribution `P_{q, M}` (`ISS.tex` line 2448). -/
noncomputable def mgLaw (d q : ℕ) (σ τ γ lam M : ℝ) : CovariateResponseLaw d where
  marginal := mgMarginal d q
  cond := gaussianKernel (mgRegFun d τ γ lam M) σ

@[simp]
lemma mgLaw_marginal (d q : ℕ) (σ τ γ lam M : ℝ) :
    (mgLaw d q σ τ γ lam M).marginal = mgMarginal d q := by rfl

@[simp]
lemma mgLaw_cond_apply (d q : ℕ) (σ τ γ lam M : ℝ) (x : Fin d → ℝ) :
    (mgLaw d q σ τ γ lam M).cond x =
      gaussianReal (mgRegFun d τ γ lam M x) (.mk (σ ^ 2) (sq_nonneg σ)) :=
  gaussianKernel_apply (measurable_mgRegFun d τ γ lam M) σ x

@[simp]
lemma mgLaw_regFun (d q : ℕ) (σ τ γ lam M : ℝ) :
    (mgLaw d q σ τ γ lam M).regFun = mgRegFun d τ γ lam M := by
  ext x; rw [CovariateResponseLaw.regFun_def, mgLaw_cond_apply, integral_id_gaussianReal]

lemma isJointProbLaw_mgLaw (d q : ℕ) (σ τ γ lam M : ℝ) :
    IsJointProbLaw (mgLaw d q σ τ γ lam M) :=
  (isJointProbLaw_def _).mpr
    ⟨by rw [mgLaw_marginal]; infer_instance, by rw [mgLaw]; infer_instance⟩

end Papers.arxiv_2305_04852
