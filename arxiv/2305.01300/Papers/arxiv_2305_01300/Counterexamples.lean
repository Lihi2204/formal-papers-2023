module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Adriani, Alberto G. Setti, "The
   L^1-Liouville property on graphs", arXiv:2305.01300, https://arxiv.org/abs/2305.01300, DOI:
   https://doi.org/10.1007/s00041-023-10025-3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01300.Antitrees
public import Papers.arxiv_2305_01300.ComparisonTheorems
public import Papers.arxiv_2305_01300.EndsCharacterization

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Sharpness Counterexamples and Joint-Hypothesis Witnesses

This module formalizes sharpness counterexamples for Section 5 (Theorem 5.4 and Theorem 5.6) and
unconditional non-degenerate joint-hypothesis witnesses for the main predicates of Andrea Adriani
and Alberto G. Setti, *The $L^1$-Liouville property on graphs* (`arXiv:2305.01300v1`). All results
are proved under standard Lean axioms.

## Main declarations

- **Section 5 sharpness counterexamples**:
  - `Papers.arxiv_2305_01300.counterexample_theorem56_parabolic`
  - `Papers.arxiv_2305_01300.counterexample_theorem54_and_56_disconnected`
- **Unconditional joint-hypothesis witnesses**:
  - `Papers.arxiv_2305_01300.witness_nonParabolic_isL1Liouville_ends_and_dirichlet`
  - `Papers.arxiv_2305_01300.witness_isAntitree_isModelGraph_not_isL1Liouville`
  - `Papers.arxiv_2305_01300.witness_hasWeakerCurvature_isL1Liouville`
  - `Papers.arxiv_2305_01300.witness_hasStrongerCurvature_not_isL1Liouville`
-/

public section

open Filter WeightedGraph
open scoped ENNReal

namespace Papers.arxiv_2305_01300

/-! ### Private Half-Line Helpers -/

section NatRayHelpers

private lemma supportGraph_eq_natRayGraph {b : ℕ → ℕ → ℝ} (hb : IsGraphWeight b)
    (hiff : ∀ i j, 0 < b i j ↔ j = i + 1 ∨ i = j + 1) :
    supportGraph b hb = SimpleGraph.natRayGraph := by
  ext i j; rw [supportGraph_adj, hiff, SimpleGraph.natRayGraph_adj]; omega

private lemma supportGraph_pathWeight :
    supportGraph pathWeight isGraphWeight_pathWeight = SimpleGraph.natRayGraph :=
  supportGraph_eq_natRayGraph _ fun i j ↦ by
    rw [pathWeight_def]; split_ifs with h
    · simp only [zero_lt_one, true_iff]; omega
    · simp only [lt_self_iff_false, false_iff]; omega

private lemma supportGraph_natExplosiveWeight :
    supportGraph natExplosiveWeight isGraphWeight_natExplosiveWeight = SimpleGraph.natRayGraph :=
  supportGraph_eq_natRayGraph _ fun i j ↦ by
    rw [natExplosiveWeight_apply]; split_ifs with h <;> simp [h]

private lemma natRayGraph_dist_zero (r : ℕ) : SimpleGraph.natRayGraph.dist 0 r = r := by
  have hle : SimpleGraph.natRayGraph.dist 0 r ≤ r := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hadj : SimpleGraph.natRayGraph.Adj r (r + 1) := Or.inl rfl
      have htri := SimpleGraph.natRayGraph_connected.dist_triangle (u := 0) (v := r) (w := r + 1)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at htri; omega
  have hge : r ≤ SimpleGraph.natRayGraph.dist 0 r := by
    obtain ⟨p, hp⟩ := SimpleGraph.natRayGraph_connected.exists_walk_length_eq_dist 0 r
    rw [← hp]
    have hwalk : ∀ {a c : ℕ} (q : SimpleGraph.natRayGraph.Walk a c), c ≤ a + q.length := by
      intro a c q; induction q with
      | nil => simp
      | @cons x y _ hxy _ ih =>
        rw [SimpleGraph.natRayGraph_adj] at hxy; simp only [SimpleGraph.Walk.length_cons]; omega
    simpa using hwalk p
  exact le_antisymm hle hge

private lemma natRay_graphSphere {b : ℕ → ℕ → ℝ} (hb : IsGraphWeight b)
    (hsupp : supportGraph b hb = SimpleGraph.natRayGraph) (r : ℕ) :
    graphSphere b hb 0 r = {r} := by
  ext n; rw [mem_graphSphere_iff, hsupp, natRayGraph_dist_zero, Set.mem_singleton_iff]

private lemma natRay_isModelGraph {b : ℕ → ℕ → ℝ} (hb : IsGraphWeight b)
    (hsupp : supportGraph b hb = SimpleGraph.natRayGraph) (m : ℕ → ℝ) :
    IsModelGraph b hb m 0 := by
  rw [isModelGraph_iff]; intro r x hx x' hx'
  rw [natRay_graphSphere hb hsupp, Set.mem_singleton_iff] at hx hx'
  subst hx; subst hx'; exact ⟨rfl, rfl⟩

private lemma natRay_sphereBoundaryFlux {b : ℕ → ℕ → ℝ} (hb : IsGraphWeight b)
    (hsupp : supportGraph b hb = SimpleGraph.natRayGraph) (r : ℕ) :
    sphereBoundaryFlux b hb 0 r = b r (r + 1) := by
  classical
  have hS : ∀ k, (graphSphere b hb 0 k).Finite := fun k ↦ by
    rw [natRay_graphSphere hb hsupp]; exact Set.finite_singleton k
  have hto : ∀ k, (hS k).toFinset = {k} := fun k ↦ by
    ext n; rw [(hS k).mem_toFinset, natRay_graphSphere hb hsupp, Set.mem_singleton_iff,
      Finset.mem_singleton]
  rw [sphereBoundaryFlux_eq_sum hb 0 r (hS r) (hS (r + 1)), hto r, hto (r + 1),
    Finset.sum_singleton, Finset.sum_singleton]

private lemma natRay_tail_connected {b : ℕ → ℕ → ℝ} (hb : IsGraphWeight b)
    (hsupp : supportGraph b hb = SimpleGraph.natRayGraph) :
    ((supportGraph b hb).induce ({n : ℕ | 2 ≤ n})).Connected := by
  let U : Set ℕ := {n : ℕ | 2 ≤ n}
  have h2U : (2 : ℕ) ∈ U := show 2 ≤ 2 from le_rfl
  have hbase : ∀ k : ℕ, ((supportGraph b hb).induce U).Reachable
      ⟨2, h2U⟩ ⟨2 + k, show 2 ≤ 2 + k from Nat.le_add_right 2 k⟩ := by
    intro k; induction k with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ k ih =>
      refine ih.trans (SimpleGraph.Adj.reachable ?_)
      change (supportGraph b hb).Adj (2 + k) (2 + (k + 1))
      rw [hsupp, SimpleGraph.natRayGraph_adj]; exact Or.inl (by omega)
  have : Nonempty U := ⟨⟨2, h2U⟩⟩
  have hto : ∀ w : U, ((supportGraph b hb).induce U).Reachable ⟨2, h2U⟩ w := fun w ↦ by
    have heq : (⟨2 + (w.1 - 2), show 2 ≤ 2 + (w.1 - 2) from Nat.le_add_right 2 _⟩ : U) = w := by
      apply Subtype.ext; dsimp only; have : 2 ≤ w.1 := w.2; omega
    exact heq ▸ hbase (w.1 - 2)
  exact SimpleGraph.Connected.mk fun u v ↦ (hto u).symm.trans (hto v)

private lemma natRay_subgraphInterior_ge_one {b : ℕ → ℕ → ℝ} (hb : IsGraphWeight b)
    (hsupp : supportGraph b hb = SimpleGraph.natRayGraph) :
    subgraphInterior b {n : ℕ | 1 ≤ n} = {n : ℕ | 2 ≤ n} := by
  ext n; simp only [mem_subgraphInterior_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hn1, h0⟩ ↦ ?_, fun hn2 ↦ ⟨by omega, fun x hx ↦ ?_⟩⟩
  · by_contra hlt
    have hn : n = 1 := by omega
    subst hn
    have hadj : 0 < b 0 1 := by
      rw [← supportGraph_adj b hb, hsupp, SimpleGraph.natRayGraph_adj]; exact Or.inl rfl
    linarith [h0 0 (by omega)]
  · have hx0 : x = 0 := by omega
    subst hx0
    by_contra hne
    have hadj : SimpleGraph.natRayGraph.Adj 0 n := by
      rw [← hsupp, supportGraph_adj]; exact lt_of_le_of_ne (hb.nonneg 0 n) (Ne.symm hne)
    rw [SimpleGraph.natRayGraph_adj] at hadj; omega

private lemma not_isL1Liouville_natExplosiveWeight :
    ¬ IsL1Liouville natExplosiveWeight (fun _ ↦ 1) := by
  rw [isL1Liouville_iff_isStochasticallyComplete_of_isModelGraph isGraphWeight_natExplosiveWeight
    isLocallyFiniteWeight_natExplosiveWeight connected_supportGraph_natExplosiveWeight
    (fun _ ↦ zero_lt_one)
    (natRay_isModelGraph isGraphWeight_natExplosiveWeight supportGraph_natExplosiveWeight _)]
  exact not_isStochasticallyComplete_natExplosiveWeight

private lemma curvature_self_of_isModelGraph {X : Type*} {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {x₀ : X} (hmod : IsModelGraph b hb m x₀) :
    HasWeakerCurvatureFrom b hb m x₀ b hb m x₀ 0 ∧
      HasStrongerCurvatureFrom b hb m x₀ b hb m x₀ 0 := by
  have h : ∀ r : ℕ, ∀ x ∈ graphSphere b hb x₀ r,
      outerCurvature b hb m x₀ x = modelOuterCurvature b hb m x₀ r ∧
        innerCurvature b hb m x₀ x = modelInnerCurvature b hb m x₀ r := fun _ _ hx ↦
    ⟨outerCurvature_eq_modelOuterCurvature hb hfin hconn hm hmod hx,
      innerCurvature_eq_modelInnerCurvature hb hfin hconn hm hmod hx⟩
  exact ⟨(hasWeakerCurvatureFrom_iff ..).mpr fun r _ x hx ↦ by
      rw [(h r x hx).1, (h r x hx).2]; exact ⟨le_rfl, le_rfl⟩,
    (hasStrongerCurvatureFrom_iff ..).mpr fun r _ x hx ↦ by
      rw [(h r x hx).1, (h r x hx).2]; exact ⟨le_rfl, le_rfl⟩⟩

end NatRayHelpers

/-! ### Sharpness Counterexample 1: Parabolicity in Theorem 5.6 -/

section ParabolicCounterexample

/-- **Sharpness counterexample to literal Theorem 5.6(1) and Theorem 5.6(2)**:
On the half-line `(ℕ, pathWeight)` endowed with the finite positive measure
$m(n) = (1/2)^n$, the graph is parabolic and hence $L^1$-Liouville, yet the cofinite proper
subgraph $W = \{n \ge 1\}$ has nonempty connected interior and fails the
$\mathcal{D}$-$L^1$-Liouville property, and no end of the graph is $\mathcal{D}$-$L^1$-Liouville.
This shows that the non-parabolicity hypothesis `IsNonParabolic` in Theorem 5.6 is sharp. -/
theorem counterexample_theorem56_parabolic :
    ∃ (b : ℕ → ℕ → ℝ) (hb : IsGraphWeight b) (m : ℕ → ℝ) (W : Set ℕ),
      IsLocallyFiniteWeight b ∧ (supportGraph b hb).Connected ∧ (∀ n, 0 < m n) ∧
        Wᶜ.Finite ∧ W ≠ Set.univ ∧ (subgraphInterior b W).Nonempty ∧
        ((supportGraph b hb).induce (subgraphInterior b W)).Connected ∧
        IsL1Liouville b m ∧ ¬ IsDirichletL1Liouville b m W ∧
        ∀ e : (supportGraph b hb).end, ¬ IsEndDirichletL1Liouville b hb m e := by
  let b := pathWeight
  have hb : IsGraphWeight b := isGraphWeight_pathWeight
  have hfin : IsLocallyFiniteWeight b := isLocallyFiniteWeight_pathWeight
  have hconn : (supportGraph b hb).Connected := connected_supportGraph_pathWeight
  let m : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
  have hm : ∀ n, 0 < m n := fun n ↦ by dsimp [m]; positivity
  let W : Set ℕ := {n : ℕ | 1 ≤ n}
  have hWfin : Wᶜ.Finite := by
    have hEq : Wᶜ = {0} := by
      ext n; simp only [W, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]; omega
    rw [hEq]; exact Set.finite_singleton 0
  have hWne_univ : W ≠ Set.univ := fun h ↦ by
    have h0 : (0 : ℕ) ∈ W := h ▸ Set.mem_univ 0; simp [W] at h0
  have hWint : subgraphInterior b W = {n : ℕ | 2 ≤ n} :=
    natRay_subgraphInterior_ge_one hb supportGraph_pathWeight
  have hWbdry : subgraphBoundary b W = {1} := by
    ext n; rw [subgraphBoundary_def, Set.mem_sdiff, hWint]
    simp only [W, Set.mem_ofPred_eq, Set.mem_singleton_iff]; omega
  have hWint_ne : (subgraphInterior b W).Nonempty := by
    rw [hWint]; exact ⟨2, show 2 ≤ 2 from le_rfl⟩
  have hWint_conn : ((supportGraph b hb).induce (subgraphInterior b W)).Connected := by
    rw [hWint]; exact natRay_tail_connected hb supportGraph_pathWeight
  have hpar : ¬ IsNonParabolic b m := by
    intro hnp
    have hlt := (isNonParabolic_iff b m).mp hnp 0 0
    have hmod : IsModelGraph b hb m 0 := natRay_isModelGraph hb supportGraph_pathWeight m
    rw [greenKernel_modelGraph hb hfin hconn hm hmod 0] at hlt
    have hterm : ∀ k : ℕ, (if (supportGraph b hb).dist 0 0 ≤ k then
        ENNReal.ofReal (sphereBoundaryFlux b hb 0 k)⁻¹ else 0) = (1 : ℝ≥0∞) := fun k ↦ by
      simp only [SimpleGraph.dist_self, Nat.zero_le, ↓reduceIte]
      rw [natRay_sphereBoundaryFlux hb supportGraph_pathWeight k]
      simp [b, pathWeight_def]
    simp_rw [hterm] at hlt
    rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero] at hlt
    exact lt_irrefl ⊤ hlt
  have hliouv : IsL1Liouville b m := isL1Liouville_of_not_isNonParabolic hb hfin hconn hm hpar
  have hnotDL : ¬ IsDirichletL1Liouville b m W := by
    rw [isDirichletL1Liouville_iff]; push Not
    let u : ℕ → ℝ := fun n ↦ if 2 ≤ n then 1 else 0
    have hu_le1 : ∀ n, u n ≤ 1 := fun n ↦ by dsimp [u]; split_ifs <;> norm_num
    refine ⟨u, fun n _ ↦ by dsimp [u]; split_ifs <;> norm_num, fun n hn ↦ ?_,
      fun n hn ↦ by rw [hWbdry, Set.mem_singleton_iff] at hn; subst hn; simp [u], ?_,
      2, by simp [W], by simp [u]⟩
    · rw [hWint, Set.mem_ofPred_eq] at hn
      have hun : u n = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hn h
      rw [weightedFormalLaplacian_apply, formalLaplacian_def]
      exact mul_nonneg (inv_nonneg.mpr (hm n).le)
        (tsum_nonneg fun j ↦ mul_nonneg (hb.nonneg n j) (by linarith [hu_le1 j]))
    · have hgeom : Summable m := summable_geometric_of_lt_one (by norm_num) (by norm_num)
      exact (Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by dsimp [u]; split_ifs <;> norm_num)
        (hm n).le) (fun n ↦ by nlinarith [hu_le1 n, hm n]) hgeom).subtype (· ∈ W)
  have hno_end : ∀ e : (supportGraph b hb).end, ¬ IsEndDirichletL1Liouville b hb m e := by
    intro e he
    let K : Finset ℕ := {0, 1}
    have hDL := (isEndDirichletL1Liouville_iff b hb m e).mp he K ⟨0, by simp [K]⟩
    let C : (supportGraph b hb).ComponentCompl (K : Set ℕ) := e.val (Opposite.op K)
    have hK_iff : ∀ k : ℕ, k ∉ (K : Set ℕ) ↔ 2 ≤ k := fun k ↦ by
      simp only [K, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]; omega
    have hCsupp : C.supp = {n : ℕ | 2 ≤ n} := by
      ext n; constructor
      · exact fun hn ↦ (hK_iff n).mp (SimpleGraph.ComponentCompl.notMem_of_mem hn)
      · intro hn
        obtain ⟨x₀, hx₀⟩ := C.nonempty
        obtain ⟨p⟩ := natRay_tail_connected hb supportGraph_pathWeight
          ⟨x₀, (hK_iff x₀).mp (SimpleGraph.ComponentCompl.notMem_of_mem hx₀)⟩ ⟨n, hn⟩
        have hwalk : ∀ {a c : {k : ℕ | 2 ≤ k}},
            ((supportGraph b hb).induce ({k : ℕ | 2 ≤ k})).Walk a c → a.1 ∈ C → c.1 ∈ C := by
          intro a c q; induction q with
          | nil => exact id
          | @cons x y _ hxy _ ih =>
            exact fun hxC ↦ ih (SimpleGraph.ComponentCompl.mem_of_adj x.1 y.1 hxC
              ((hK_iff y.1).mpr y.2) hxy)
        exact hwalk p hx₀
    have hclos : subgraphClosure b C.supp = W := by
      rw [hCsupp]; ext z; simp only [mem_subgraphClosure_iff, Set.mem_ofPred_eq, W]
      constructor
      · rintro (hz2 | ⟨y, hy2, hne⟩)
        · omega
        · simp only [b, pathWeight_def] at hne
          have hc : y + 1 = z ∨ z + 1 = y := by by_contra h; exact hne (by simp [h])
          omega
      · intro hz1
        by_cases hz2 : 2 ≤ z
        · exact Or.inl hz2
        · have hz : z = 1 := by omega
          subst hz; exact Or.inr ⟨2, le_rfl, by simp [b, pathWeight_def]⟩
    rw [hclos] at hDL; exact hnotDL hDL
  exact ⟨b, hb, m, W, hfin, hconn, hm, hWfin, hWne_univ, hWint_ne, hWint_conn,
    hliouv, hnotDL, hno_end⟩

end ParabolicCounterexample

/-! ### Sharpness Counterexample 2: Disconnected Interior in Theorems 5.4 and 5.6(1) -/

section DisconnectedInteriorCounterexample

private noncomputable def optionPathWeight : Option ℕ → Option ℕ → ℝ
  | none, none => 0
  | none, some j => if j = 0 then 1 else 0
  | some i, none => if i = 0 then 1 else 0
  | some i, some j => pathWeight i j

private lemma isLocallyFiniteWeight_optionPathWeight :
    IsLocallyFiniteWeight optionPathWeight := by
  rintro (_ | i)
  · refine (Set.finite_singleton (some 0)).subset fun y hy ↦ ?_
    cases y with
    | none => exact absurd rfl hy
    | some j =>
      cases j with
      | zero => exact Set.mem_singleton _
      | succ _ => exact absurd (by simp [optionPathWeight]) hy
  · refine ((Set.finite_singleton none).union
        ((isLocallyFiniteWeight_pathWeight i).image some)).subset fun y hy ↦ ?_
    cases y with
    | none => exact Or.inl (Set.mem_singleton _)
    | some j => exact Or.inr ⟨j, hy, rfl⟩

private lemma isGraphWeight_optionPathWeight : IsGraphWeight optionPathWeight := by
  refine ⟨?_, ?_, ?_, fun x ↦ summable_of_ne_finset_zero
      (s := (isLocallyFiniteWeight_optionPathWeight x).toFinset) fun y hy ↦ by
        by_contra hne
        exact hy ((isLocallyFiniteWeight_optionPathWeight x).mem_toFinset.mpr hne)⟩
  · rintro (_ | i) (_ | j)
    · exact le_rfl
    · dsimp [optionPathWeight]; split_ifs <;> norm_num
    · dsimp [optionPathWeight]; split_ifs <;> norm_num
    · exact isGraphWeight_pathWeight.nonneg i j
  · rintro (_ | i) (_ | j)
    · rfl
    · rfl
    · rfl
    · exact isGraphWeight_pathWeight.symm i j
  · rintro (_ | i)
    · rfl
    · exact isGraphWeight_pathWeight.diag i

private lemma connected_supportGraph_optionPathWeight :
    (supportGraph optionPathWeight isGraphWeight_optionPathWeight).Connected := by
  let G := supportGraph optionPathWeight isGraphWeight_optionPathWeight
  let f : supportGraph pathWeight isGraphWeight_pathWeight →g G :=
    { toFun := some, map_rel' := fun h ↦ h }
  have hto0 : ∀ x : Option ℕ, G.Reachable x (some 0) := by
    rintro (_ | n)
    · exact SimpleGraph.Adj.reachable (show 0 < optionPathWeight none (some 0) by
        simp [optionPathWeight])
    · obtain ⟨p⟩ := connected_supportGraph_pathWeight n 0
      exact ⟨p.map f⟩
  have : Nonempty (Option ℕ) := ⟨none⟩
  exact SimpleGraph.Connected.mk fun a b ↦ (hto0 a).trans (hto0 b).symm

/-- **Sharpness counterexample to literal Theorem 5.4 and Theorem 5.6(1) when $W$ is connected
but $\mathrm{int}\, W$ is disconnected**: on the non-parabolic, infinite, connected, locally
finite, $L^1$-Liouville glued graph obtained from `optionPathWeight` on `Option ℕ` and
`natExplosiveWeight` on `ℕ` joined by a unit bridge between `some 0` and `0` with conformal
measure `example36Measure`, the cofinite proper infinite connected subgraph
$W = \{\mathrm{inl}\, \mathrm{none}\}^c$ has disconnected interior
$\mathrm{int}\, W = \{\mathrm{inl}(\mathrm{some}\, n) \mid n \ge 1\} \cup \{\mathrm{inr}\, k\}$,
fails the $\mathcal{D}$-$L^1$-Liouville property, yet possesses interior vertices with
${}^{\mathcal{D}}\!E_W(x) = \infty$ and non-integrable ${}^{\mathcal{D}}\!g_W(x, \cdot)$. -/
theorem counterexample_theorem54_and_56_disconnected :
    ∃ (V : Type) (_ : Infinite V) (b : V → V → ℝ) (hb : IsGraphWeight b) (m : V → ℝ) (W : Set V),
      IsLocallyFiniteWeight b ∧ (supportGraph b hb).Connected ∧ (∀ z, 0 < m z) ∧
        IsNonParabolic b m ∧ IsL1Liouville b m ∧
        Wᶜ.Finite ∧ W ≠ Set.univ ∧ W.Infinite ∧
        ((supportGraph b hb).induce W).Connected ∧
        (subgraphInterior b W).Nonempty ∧
        ¬ ((supportGraph b hb).induce (subgraphInterior b W)).Connected ∧
        ¬ IsDirichletL1Liouville b m W ∧
        (∃ x ∈ subgraphInterior b W, subgraphMeanExitTime b m W x = ⊤) ∧
        (¬ ∀ x ∈ W, Summable (fun y : W ↦ (subgraphGreenKernel b m W x y).toReal * m y)) ∧
        (¬ ∀ x ∈ W, subgraphMeanExitTime b m W x < ⊤) := by
  have hb₁ := isGraphWeight_optionPathWeight
  have hf₁ := isLocallyFiniteWeight_optionPathWeight
  have hc₁ := connected_supportGraph_optionPathWeight
  have hb₂ := isGraphWeight_natExplosiveWeight
  have hf₂ := isLocallyFiniteWeight_natExplosiveWeight
  have hc₂ := connected_supportGraph_natExplosiveWeight
  have hm₁ : ∀ u : Option ℕ, (0 : ℝ) < (fun _ ↦ 1) u := fun _ ↦ zero_lt_one
  have hm₂ : ∀ n : ℕ, (0 : ℝ) < (fun _ ↦ 1) n := fun _ ↦ zero_lt_one
  let b := gluedWeight optionPathWeight natExplosiveWeight (some 0) 0 1
  have hb : IsGraphWeight b := isGraphWeight_gluedWeight hb₁ hb₂ (some 0) 0 zero_le_one
  have hfin : IsLocallyFiniteWeight b := isLocallyFiniteWeight_gluedWeight hf₁ hf₂ (some 0) 0 1
  have hconn : (supportGraph b hb).Connected :=
    connected_supportGraph_gluedWeight hb₁ hb₂ hc₁ hc₂ (some 0) 0 zero_lt_one
  let m := example36Measure optionPathWeight natExplosiveWeight
    (fun _ ↦ 1) (fun _ ↦ 1) (some 0) 0 1 (Sum.inl (some 0))
  have hm : ∀ z, 0 < m z := example36Measure_pos hm₁ hm₂ (some 0) 0 1 (Sum.inl (some 0))
  have hvol₁ : (∑' _ : Option ℕ, ENNReal.ofReal (1 : ℝ)) = ⊤ := by simp
  have hex36 := example36_not_isStochasticallyComplete_and_isL1Liouville hb₁ hb₂ hf₁ hf₂ hc₁ hc₂
    hm₁ hm₂ hvol₁ not_isStochasticallyComplete_natExplosiveWeight (some 0) 0 zero_lt_one
    (Sum.inl (some 0))
  have hliouv : IsL1Liouville b m := hex36.2
  have hnp : IsNonParabolic b m := by
    by_contra hpar
    exact hex36.1 (isStochasticallyComplete_of_not_isNonParabolic hb hfin hm hconn hpar)
  let W : Set (Option ℕ ⊕ ℕ) := ({Sum.inl none} : Set (Option ℕ ⊕ ℕ))ᶜ
  have hWfin : Wᶜ.Finite := by rw [compl_compl]; exact Set.finite_singleton _
  have hWne_univ : W ≠ Set.univ := fun h ↦ by
    have h0 : Sum.inl (none : Option ℕ) ∈ W := h ▸ Set.mem_univ _; simp [W] at h0
  have hWinf : W.Infinite := by have := hWfin.infinite_compl; rwa [compl_compl] at this
  have hWconn : ((supportGraph b hb).induce W).Connected := by
    let GW := (supportGraph b hb).induce W
    let v0 : W := ⟨Sum.inl (some 0), by simp [W]⟩
    let w0 : W := ⟨Sum.inr 0, by simp [W]⟩
    let f₁ : supportGraph pathWeight isGraphWeight_pathWeight →g GW :=
      { toFun := fun n ↦ ⟨Sum.inl (some n), by simp [W]⟩
        map_rel' := fun {a c} h ↦ by
          change 0 < b (Sum.inl (some a)) (Sum.inl (some c))
          dsimp only [b]; rw [gluedWeight_inl_inl]; exact h }
    let f₂ : supportGraph natExplosiveWeight hb₂ →g GW :=
      { toFun := fun n ↦ ⟨Sum.inr n, by simp [W]⟩
        map_rel' := fun {a c} h ↦ by
          change 0 < b (Sum.inr a) (Sum.inr c)
          dsimp only [b]; rw [gluedWeight_inr_inr]; exact h }
    have hbridge : GW.Adj v0 w0 := by
      change 0 < b (Sum.inl (some 0)) (Sum.inr 0)
      simp [b]
    have hto : ∀ z : W, GW.Reachable z v0 := by
      rintro ⟨(_ | n) | n, hz⟩
      · exfalso; simp [W] at hz
      · obtain ⟨p⟩ := connected_supportGraph_pathWeight n 0
        exact ⟨p.map f₁⟩
      · obtain ⟨p⟩ := hc₂ n 0
        have hp : GW.Reachable ⟨Sum.inr n, hz⟩ w0 := ⟨p.map f₂⟩
        exact hp.trans hbridge.symm.reachable
    have : Nonempty W := ⟨v0⟩
    exact SimpleGraph.Connected.mk fun a c ↦ (hto a).trans (hto c).symm
  have hWint_iff : ∀ z : Option ℕ ⊕ ℕ, z ∈ subgraphInterior b W ↔
      match z with
      | Sum.inl none => False
      | Sum.inl (some n) => 1 ≤ n
      | Sum.inr _ => True := by
    rintro ((_ | n) | n)
    · simp [mem_subgraphInterior_iff, W]
    · simp only [mem_subgraphInterior_iff, W, Set.mem_compl_iff, Set.mem_singleton_iff,
        Sum.inl.injEq, reduceCtorEq, not_false_eq_true, true_and, not_not]
      refine ⟨fun hall ↦ ?_, fun hn1 x hx ↦ ?_⟩
      · have h0 := hall (Sum.inl none) rfl
        by_contra hlt
        have hn0 : n = 0 := by omega
        subst hn0
        dsimp only [b] at h0
        rw [gluedWeight_inl_inl] at h0
        simp [optionPathWeight] at h0
      · subst hx
        dsimp only [b]
        rw [gluedWeight_inl_inl]
        dsimp [optionPathWeight]
        exact ite_eq_right_iff.mpr fun h ↦ by omega
    · simp only [mem_subgraphInterior_iff, W, Set.mem_compl_iff, Set.mem_singleton_iff,
        reduceCtorEq, not_false_eq_true, true_and, not_not, iff_true]
      intro x hx; subst hx
      exact gluedWeight_inl_inr_of_ne optionPathWeight natExplosiveWeight (some 0) 0 1
        (Or.inl (by simp))
  have hinl1_int : Sum.inl (some 1) ∈ subgraphInterior b W :=
    (hWint_iff (Sum.inl (some 1))).mpr le_rfl
  have hinr0_int : Sum.inr 0 ∈ subgraphInterior b W := (hWint_iff (Sum.inr 0)).mpr trivial
  have hWint_not_conn : ¬ ((supportGraph b hb).induce (subgraphInterior b W)).Connected := by
    intro hWc; obtain ⟨p⟩ := hWc ⟨Sum.inl (some 1), hinl1_int⟩ ⟨Sum.inr 0, hinr0_int⟩
    have hstay : ∀ {u v : subgraphInterior b W},
        ((supportGraph b hb).induce (subgraphInterior b W)).Walk u v →
        u.1.isLeft → v.1.isLeft := by
      intro u v q; induction q with
      | nil => exact id
      | @cons x y _ hxy _ ih =>
        intro hxL; refine ih ?_
        cases hx : x.1 with
        | inr _ => simp [hx] at hxL
        | inl o =>
          cases hy : y.1 with
          | inl _ => simp
          | inr j =>
            have ho : o ≠ some 0 := by
              have hmem := (hWint_iff x.1).mp x.2
              rw [hx] at hmem
              cases o with
              | none => exact False.elim hmem
              | some k => simp only [ne_eq, Option.some.injEq]; omega
            have hpos : 0 < b (Sum.inl o) (Sum.inr j) := by
              have h' : 0 < b x.1 y.1 := hxy; rwa [hx, hy] at h'
            linarith [gluedWeight_inl_inr_of_ne optionPathWeight natExplosiveWeight (some 0) 0 1
              (u := o) (v := j) (Or.inl ho)]
    have := hstay p rfl; simp at this
  let g₂ : ℕ → ℝ := fun n ↦ (greenKernel natExplosiveWeight (fun _ ↦ 1) 0 n).toReal
  let u : Option ℕ ⊕ ℕ → ℝ := Sum.elim (fun _ ↦ 0) g₂
  have hg₂_sum : Summable g₂ := by
    have h := not_isL1Liouville_natExplosiveWeight
    rw [isL1Liouville_iff_not_summable_greenKernel hb₂ hf₂ hc₂ hm₂
      isNonParabolic_natExplosiveWeight 0, not_not] at h
    exact h.congr fun n ↦ mul_one (g₂ n)
  have hnotDL : ¬ IsDirichletL1Liouville b m W := by
    rw [isDirichletL1Liouville_iff]; push Not
    refine ⟨u, fun z _ ↦ by cases z <;> [exact le_rfl; exact ENNReal.toReal_nonneg],
      ?_, ?_, ?_, Sum.inr 0, subgraphInterior_subset b W hinr0_int, ?_⟩
    · rintro ((_ | n) | n) hz
      · exact False.elim ((hWint_iff (Sum.inl none)).mp hz)
      · have hn1 : 1 ≤ n := (hWint_iff (Sum.inl (some n))).mp hz
        have hfl : formalLaplacian b u (Sum.inl (some n)) = 0 := by
          rw [formalLaplacian_def, tsum_congr (g := fun _ ↦ (0 : ℝ)) fun z ↦ ?_, tsum_zero]
          cases z with
          | inl _ => simp [u]
          | inr _ =>
            dsimp only [b]
            rw [gluedWeight_inl_inr_of_ne _ _ (some 0) 0 1 (Or.inl (by simp; omega)), zero_mul]
        rw [weightedFormalLaplacian_apply, hfl, mul_zero]
      · by_cases hn0 : n = 0
        · subst hn0
          have hm0 : m (Sum.inr 0) = 1 :=
            example36Measure_inr _ _ _ _ (some 0) 0 1 (Sum.inl (some 0)) 0
          rw [weightedFormalLaplacian_apply, hm0, inv_one, one_mul]
          have hfl_inr0 : formalLaplacian b u (Sum.inr 0) =
              g₂ 0 + formalLaplacian natExplosiveWeight g₂ 0 := by
            rw [formalLaplacian_def, formalLaplacian_def,
              tsum_eq_sum (s := ({Sum.inl (some 0), Sum.inr 1} : Finset (Option ℕ ⊕ ℕ))),
              tsum_eq_sum (s := ({1} : Finset ℕ))]
            · rw [Finset.sum_pair (by decide), Finset.sum_singleton]
              simp [b, u]
            · intro k hk
              rw [Finset.mem_singleton] at hk
              rw [natExplosiveWeight_apply, ite_eq_right_iff.mpr fun h ↦ by omega, zero_mul]
            · rintro (v | k) hw
              · simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
                  reduceCtorEq, or_false] at hw
                dsimp only [b]
                rw [gluedWeight_inr_inl_of_ne _ _ (some 0) 0 1 (Or.inr hw), zero_mul]
              · simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
                  Sum.inr.injEq, false_or] at hw
                dsimp only [b]
                rw [gluedWeight_inr_inr, natExplosiveWeight_apply,
                  ite_eq_right_iff.mpr fun h ↦ by omega, zero_mul]
          have hfl_g₂ : formalLaplacian natExplosiveWeight g₂ 0 = 1 := by
            have h := weightedFormalLaplacian_greenKernel_toReal hb₂ hf₂ hm₂ hc₂
              isNonParabolic_natExplosiveWeight 0 0
            simpa [g₂, weightedFormalLaplacian_apply] using h
          have hg0 : 0 ≤ g₂ 0 := ENNReal.toReal_nonneg
          linarith
        · have hm_eq : m (Sum.inr n) = 1 :=
            example36Measure_inr _ _ _ _ (some 0) 0 1 (Sum.inl (some 0)) n
          rw [laplacian_gluedWeight_inr_of_ne _ _ (fun _ ↦ 1) m (some 0) 0 1 u hn0 hm_eq]
          change 0 ≤ weightedFormalLaplacian natExplosiveWeight (fun _ ↦ 1) g₂ n
          rw [weightedFormalLaplacian_greenKernel_toReal hb₂ hf₂ hm₂ hc₂
            isNonParabolic_natExplosiveWeight 0 n]
          split_ifs <;> norm_num
    · rintro (_ | n) hz
      · rfl
      · rw [subgraphBoundary_def, Set.mem_sdiff] at hz
        exact False.elim (hz.2 ((hWint_iff (Sum.inr n)).mpr trivial))
    · refine ((Function.Injective.summable_iff (f := fun z : Option ℕ ⊕ ℕ ↦ u z * m z)
        Sum.inr_injective fun z hz ↦ by
          cases z with | inl _ => simp [u] | inr n => exact absurd ⟨n, rfl⟩ hz).mp
        (hg₂_sum.congr fun n ↦ by
          have hm_eq : m (Sum.inr n) = 1 :=
            example36Measure_inr _ _ _ _ (some 0) 0 1 (Sum.inl (some 0)) n
          simp [u, hm_eq])).subtype (· ∈ W)
    · dsimp [u, g₂]
      exact (greenKernel_toReal_pos hb₂ hf₂ hm₂ hc₂ isNonParabolic_natExplosiveWeight 0 0).ne'
  obtain ⟨x_top, hx_top_int, hx_top_eq⟩ :=
    (isL1Liouville_iff_exists_subgraphMeanExitTime_eq_top_of_finite_compl hb hfin hconn hm hnp
      hWfin).mp hliouv
  refine ⟨Option ℕ ⊕ ℕ, inferInstance, b, hb, m, W, hfin, hconn, hm, hnp, hliouv, hWfin,
    hWne_univ, hWinf, hWconn, ⟨Sum.inl (some 1), hinl1_int⟩, hWint_not_conn, hnotDL,
    ⟨x_top, hx_top_int, hx_top_eq⟩, fun hall ↦ ?_,
    fun hall ↦ (hall x_top (subgraphInterior_subset b W hx_top_int)).ne hx_top_eq⟩
  exact ((subgraphMeanExitTime_lt_top_iff_summable hb hfin hconn hm hWne_univ x_top).mpr
    (hall x_top (subgraphInterior_subset b W hx_top_int))).ne hx_top_eq

end DisconnectedInteriorCounterexample

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

section JointHypothesisWitnesses

/-- Unconditional joint-hypothesis witness for `IsNonParabolic`, `IsL1Liouville`,
`IsDirichletL1Liouville` (on a proper cofinite subgraph with connected interior), and
`IsEndDirichletL1Liouville`, realized on the one-ended conformal cubic antitree of Example 3.9. -/
theorem witness_nonParabolic_isL1Liouville_ends_and_dirichlet :
    ∃ (V : Type) (_ : Infinite V) (b : V → V → ℝ) (hb : IsGraphWeight b) (m : V → ℝ)
      (W : Set V) (e : (supportGraph b hb).end),
      IsLocallyFiniteWeight b ∧ (supportGraph b hb).Connected ∧ (∀ x, 0 < m x) ∧
        IsNonParabolic b m ∧ ¬ IsStochasticallyComplete b m ∧ IsL1Liouville b m ∧
        Wᶜ.Finite ∧ W ≠ Set.univ ∧ (subgraphInterior b W).Nonempty ∧
        ((supportGraph b hb).induce (subgraphInterior b W)).Connected ∧
        IsDirichletL1Liouville b m W ∧ IsEndDirichletL1Liouville b hb m e := by
  have hb := isGraphWeight_cubicAntitree
  have hfin := isLocallyFiniteWeight_cubicAntitree
  have hconn := connected_cubicAntitree
  obtain ⟨γ, hγ, _⟩ := isAntitree_cubicAntitree.exists_geodesic_ray hfin hconn
  let m' := example39Measure cubicAntitreeWeight (fun _ ↦ 1) cubicAntitreeRoot γ
  have hm' : ∀ x, 0 < m' x := example39Measure_pos (fun _ ↦ zero_lt_one) cubicAntitreeRoot γ
  have hmain := example39_not_isStochasticallyComplete_and_isL1Liouville_and_oneEnded hb hfin hconn
    isAntitree_cubicAntitree hasNoSphereEdges_cubicAntitree
    not_isStochasticallyComplete_cubicAntitree hγ
  have hnp : IsNonParabolic cubicAntitreeWeight m' := by
    by_contra hpar
    exact hmain.1 (isStochasticallyComplete_of_not_isNonParabolic hb hfin hm' hconn hpar)
  let W : Set CubicAntitreeVert := ({cubicAntitreeRoot} : Set CubicAntitreeVert)ᶜ
  have hWfin : Wᶜ.Finite := by rw [compl_compl]; exact Set.finite_singleton _
  have hWne_univ : W ≠ Set.univ := fun h ↦ by
    have h0 : cubicAntitreeRoot ∈ W := h ▸ Set.mem_univ _; simp [W] at h0
  have hWint : subgraphInterior cubicAntitreeWeight W = {v : CubicAntitreeVert | 2 ≤ v.1} := by
    ext v; simp only [mem_subgraphInterior_iff, W, Set.mem_compl_iff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]
    refine ⟨fun ⟨hvne, hall⟩ ↦ ?_, fun hv2 ↦ ⟨fun h ↦ by
      subst h; rw [cubicAntitreeRoot_fst] at hv2; omega, fun x hx ↦ ?_⟩⟩
    · have h0 := hall cubicAntitreeRoot (by simp)
      rw [cubicAntitreeWeight_def, cubicAntitreeRoot_fst] at h0
      have hv0 : v.1 ≠ 0 := fun h ↦ hvne <| by
        have hm0 : v ∈ graphSphere cubicAntitreeWeight hb cubicAntitreeRoot 0 := by
          rw [graphSphere_cubicAntitree]; exact h
        rwa [graphSphere_zero_of_connected hb hconn, Set.mem_singleton_iff] at hm0
      by_contra hlt; have hv1 : v.1 = 1 := by omega
      simp [hv1] at h0
    · rw [not_not] at hx; subst hx
      rw [cubicAntitreeWeight_def, cubicAntitreeRoot_fst]
      simp [show (1 : ℕ) ≠ v.1 by omega]
  let v2 : CubicAntitreeVert := ⟨2, ⟨0, by norm_num⟩⟩
  let v3 : CubicAntitreeVert := ⟨3, ⟨0, by norm_num⟩⟩
  have hv2_mem : v2 ∈ {v : CubicAntitreeVert | 2 ≤ v.1} := show 2 ≤ v2.1 from le_rfl
  have hWint_ne : (subgraphInterior cubicAntitreeWeight W).Nonempty := by
    rw [hWint]; exact ⟨v2, hv2_mem⟩
  have hWint_conn : ((supportGraph cubicAntitreeWeight hb).induce
      (subgraphInterior cubicAntitreeWeight W)).Connected := by
    rw [hWint]
    let U : Set CubicAntitreeVert := {v : CubicAntitreeVert | 2 ≤ v.1}
    have hstep : ∀ (u w : U), u.1.1 + 1 = w.1.1 →
        ((supportGraph cubicAntitreeWeight hb).induce U).Adj u w := fun u w h ↦ by
      change 0 < cubicAntitreeWeight u.1 w.1; rw [cubicAntitreeWeight_def]; simp [h]
    have hto : ∀ (k : ℕ) (u : U), u.1.1 = 2 + k →
        ((supportGraph cubicAntitreeWeight hb).induce U).Reachable ⟨v2, hv2_mem⟩ u := by
      intro k; induction k with
      | zero =>
        intro u hu; have hv3U : v3 ∈ U := show 2 ≤ v3.1 by decide
        exact (hstep ⟨v2, hv2_mem⟩ ⟨v3, hv3U⟩ rfl).reachable.trans
          (hstep u ⟨v3, hv3U⟩ (by simp [v3, hu])).symm.reachable
      | succ k ih =>
        intro u hu
        let w : U := ⟨⟨2 + k, ⟨0, by positivity⟩⟩, show 2 ≤ 2 + k from Nat.le_add_right 2 k⟩
        exact (ih w rfl).trans (hstep w u (by simp [w, hu]; omega)).reachable
    have : Nonempty U := ⟨⟨v2, hv2_mem⟩⟩
    refine SimpleGraph.Connected.mk fun u w ↦
      (hto (u.1.1 - 2) u (by have := u.2; dsimp [U] at this; omega)).symm.trans
        (hto (w.1.1 - 2) w (by have := w.2; dsimp [U] at this; omega))
  have hDL := (isL1Liouville_iff_isDirichletL1Liouville_of_finite_compl hb hfin hconn hm' hnp
    hWfin hWne_univ hWint_ne hWint_conn).mp hmain.2.1
  obtain ⟨e, he⟩ := (isL1Liouville_iff_exists_isEndDirichletL1Liouville hb hfin hconn hm' hnp).mp
    hmain.2.1
  exact ⟨CubicAntitreeVert, instInfiniteCubicAntitreeVert, cubicAntitreeWeight, hb, m', W, e,
    hfin, hconn, hm', hnp, hmain.1, hmain.2.1, hWfin, hWne_univ, hWint_ne, hWint_conn, hDL, he⟩

/-- Unconditional joint-hypothesis witness for `IsAntitree`, `HasNoSphereEdges`, and
`IsModelGraph` on a stochastically incomplete, non-$L^1$-Liouville cubic antitree. -/
theorem witness_isAntitree_isModelGraph_not_isL1Liouville :
    ∃ (V : Type) (_ : Infinite V) (b : V → V → ℝ) (hb : IsGraphWeight b) (m : V → ℝ) (x₀ : V),
      IsLocallyFiniteWeight b ∧ (supportGraph b hb).Connected ∧ (∀ x, 0 < m x) ∧
        IsAntitree b hb m x₀ ∧ HasNoSphereEdges b hb x₀ ∧ IsModelGraph b hb m x₀ ∧
        ¬ IsStochasticallyComplete b m ∧ ¬ IsL1Liouville b m := by
  have hb := isGraphWeight_cubicAntitree
  have hfin := isLocallyFiniteWeight_cubicAntitree
  have hconn := connected_cubicAntitree
  have hmod := isAntitree_cubicAntitree.isModelGraph hfin hconn
  have hnotL1 : ¬ IsL1Liouville cubicAntitreeWeight (fun _ ↦ 1) := by
    rw [isL1Liouville_iff_isStochasticallyComplete_of_isModelGraph hb hfin hconn
      (fun _ ↦ zero_lt_one) hmod]
    exact not_isStochasticallyComplete_cubicAntitree
  exact ⟨CubicAntitreeVert, instInfiniteCubicAntitreeVert, cubicAntitreeWeight, hb, fun _ ↦ 1,
    cubicAntitreeRoot, hfin, hconn, fun _ ↦ zero_lt_one, isAntitree_cubicAntitree,
    hasNoSphereEdges_cubicAntitree, hmod, not_isStochasticallyComplete_cubicAntitree, hnotL1⟩

/-- Unconditional joint-hypothesis witness for `HasWeakerCurvature`, `HasWeakerCurvatureOutside`,
and `IsModelGraph` with a stochastically complete $L^1$-Liouville model graph, realized on the
half-line `(ℕ, pathWeight, 1)`. -/
theorem witness_hasWeakerCurvature_isL1Liouville :
    ∃ (b : ℕ → ℕ → ℝ) (hb : IsGraphWeight b) (m : ℕ → ℝ)
      (b' : ℕ → ℕ → ℝ) (hb' : IsGraphWeight b') (m' : ℕ → ℝ),
      IsLocallyFiniteWeight b ∧ (supportGraph b hb).Connected ∧ (∀ n, 0 < m n) ∧
        IsLocallyFiniteWeight b' ∧ (supportGraph b' hb').Connected ∧ (∀ n, 0 < m' n) ∧
        IsModelGraph b' hb' m' 0 ∧
        HasWeakerCurvature b hb m b' hb' m' 0 ∧
        HasWeakerCurvatureOutside b hb m b' hb' m' 0 ∧
        IsStochasticallyComplete b' m' ∧ IsL1Liouville b' m' ∧
        IsStochasticallyComplete b m ∧ IsL1Liouville b m := by
  have hb := isGraphWeight_pathWeight
  have hfin := isLocallyFiniteWeight_pathWeight
  have hconn := connected_supportGraph_pathWeight
  have hm : ∀ n : ℕ, (0 : ℝ) < (fun _ ↦ 1) n := fun _ ↦ zero_lt_one
  have hmod := natRay_isModelGraph hb supportGraph_pathWeight (fun _ ↦ 1)
  have hliouv := isL1Liouville_of_isStochasticallyComplete hb hfin hconn hm
    isStochasticallyComplete_pathWeight
  have hfrom := (curvature_self_of_isModelGraph hb hfin hconn hm hmod).1
  exact ⟨pathWeight, hb, fun _ ↦ 1, pathWeight, hb, fun _ ↦ 1, hfin, hconn, hm,
    hfin, hconn, hm, hmod, (hasWeakerCurvature_iff ..).mpr ⟨0, hfrom⟩,
    (hasWeakerCurvatureOutside_iff ..).mpr ⟨0, 0, hfrom⟩,
    isStochasticallyComplete_pathWeight, hliouv,
    isStochasticallyComplete_pathWeight, hliouv⟩

/-- Unconditional joint-hypothesis witness for `HasStrongerCurvature` ($R = 0$),
`HasStrongerCurvatureOutside`, and `IsModelGraph` with a non-$L^1$-Liouville model graph, realized
on the explosive half-line `(ℕ, natExplosiveWeight, 1)`. -/
theorem witness_hasStrongerCurvature_not_isL1Liouville :
    ∃ (b : ℕ → ℕ → ℝ) (hb : IsGraphWeight b) (m : ℕ → ℝ)
      (b' : ℕ → ℕ → ℝ) (hb' : IsGraphWeight b') (m' : ℕ → ℝ),
      IsLocallyFiniteWeight b ∧ (supportGraph b hb).Connected ∧ (∀ n, 0 < m n) ∧
        IsLocallyFiniteWeight b' ∧ (supportGraph b' hb').Connected ∧ (∀ n, 0 < m' n) ∧
        IsModelGraph b' hb' m' 0 ∧
        HasStrongerCurvature b hb m b' hb' m' 0 ∧
        HasStrongerCurvatureOutside b hb m b' hb' m' 0 ∧
        ¬ IsStochasticallyComplete b' m' ∧ ¬ IsL1Liouville b' m' ∧
        ¬ IsStochasticallyComplete b m ∧ ¬ IsL1Liouville b m := by
  have hb := isGraphWeight_natExplosiveWeight
  have hfin := isLocallyFiniteWeight_natExplosiveWeight
  have hconn := connected_supportGraph_natExplosiveWeight
  have hm : ∀ n : ℕ, (0 : ℝ) < (fun _ ↦ 1) n := fun _ ↦ zero_lt_one
  have hmod := natRay_isModelGraph hb supportGraph_natExplosiveWeight (fun _ ↦ 1)
  have hfrom := (curvature_self_of_isModelGraph hb hfin hconn hm hmod).2
  exact ⟨natExplosiveWeight, hb, fun _ ↦ 1, natExplosiveWeight, hb, fun _ ↦ 1, hfin, hconn, hm,
    hfin, hconn, hm, hmod, (hasStrongerCurvature_iff ..).mpr ⟨0, hfrom⟩,
    (hasStrongerCurvatureOutside_iff ..).mpr ⟨0, 0, hfrom⟩,
    not_isStochasticallyComplete_natExplosiveWeight, not_isL1Liouville_natExplosiveWeight,
    not_isStochasticallyComplete_natExplosiveWeight, not_isL1Liouville_natExplosiveWeight⟩

end JointHypothesisWitnesses

end Papers.arxiv_2305_01300
