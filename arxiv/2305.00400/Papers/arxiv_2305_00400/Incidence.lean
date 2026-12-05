module

/- Source paper attribution (adapted work): Shourya Bose, Kejun Chen, and Yu Zhang,
"On LinDistFlow Model Congestion Pricing: Bounding the Changes in Power Tariffs",
arXiv:2305.00400 (2023-04-30), https://arxiv.org/abs/2305.00400.
Copyright © 2023 Shourya Bose, Kejun Chen, and Yu Zhang.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (Section 5).
AI-generated Lean 4 adaptation with no author endorsement. -/

public import Papers.arxiv_2305_00400.Defs

/-!
# Reduced Incidence Matrix Inverse, Flow Matrix, and Branch Sensitivity Norms

This module establishes the combinatorial and linear-algebraic structure of the reduced branch-bus
incidence matrix `N.reducedIncidence` and the flow sensitivity matrix `N.flowMatrix` for any radial
distribution network `N : RadialNetwork n`:

1. **Explicit inverse of the reduced incidence matrix**:
   constructs `N.reducedIncidenceInv` with `(i, j)`-entry `-1` whenever non-slack bus `i.succ` is
   reachable from `j.succ` along directed arcs of `N.digraph` and `0` otherwise, proves both
   matrix-product identities `N.reducedIncidence * N.reducedIncidenceInv = 1` and
   `N.reducedIncidenceInv * N.reducedIncidence = 1`, deduces invertibility of `N.reducedIncidence`
   and its determinant, identifies `N.reducedIncidence⁻¹ = N.reducedIncidenceInv`, and derives
   explicit formulas for `N.flowMatrix` in terms of reachability and `N.downstreamSet`.
2. **Branch sensitivity vector norms and congestion multiplier**:
   defines `N.genBusFinset` and `N.loadBusFinset` in `Fin (n + 1)`, expresses `‖N.rVec j‖`,
   `‖N.sVec j‖`, `‖N.tVec j‖`, `N.sVecNonzeroCount j`, and `‖WithLp.toLp 2 (N.sVec j, N.tVec j)‖`
   via cardinalities of intersections with `N.downstreamSet j.succ`, simplifies
   `congestionBoundConst N I` to `√2` times the maximum downstream load count over `j ∈ I`, and
   verifies the closed forms on `case4baNetwork` at branch `1`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2305_00400`:
- `RadialNetwork.reducedIncidenceInv`, `RadialNetwork.reducedIncidence_mul_reducedIncidenceInv`,
  `RadialNetwork.reducedIncidenceInv_mul_reducedIncidence`,
  `RadialNetwork.isUnit_reducedIncidence_det`, `RadialNetwork.isUnit_reducedIncidence`,
  `RadialNetwork.reducedIncidence_inv_eq`, `RadialNetwork.flowMatrix_apply_eq_ite`,
  `RadialNetwork.flowMatrix_apply_eq_ite_mem`.
- `RadialNetwork.genBusFinset`, `RadialNetwork.loadBusFinset`, `RadialNetwork.norm_sq_rVec_eq`,
  `RadialNetwork.norm_rVec_eq`, `RadialNetwork.norm_sq_sVec_eq`, `RadialNetwork.norm_sVec_eq`,
  `RadialNetwork.norm_sq_tVec_eq`, `RadialNetwork.norm_tVec_eq`,
  `RadialNetwork.norm_sVec_eq_norm_tVec`, `RadialNetwork.sVecNonzeroCount_eq`,
  `RadialNetwork.norm_prod_sVec_tVec_eq`.
- `congestionBoundConst_nonneg`, `congestionBoundConst_eq_sqrt_two_mul_sup'`,
  `congestionBoundConst_pos_iff`, `case4baNetwork_norms_branch_one`.

## Source correspondence

`ISIECameraReady.tex` (`arXiv:2305.00400v1`, compiled text before
`\end{document}`):
- Section II.A: invertibility and explicit inverse of `A`, and entrywise
  downstream-set description of `F = A⁻ᵀ`.
- Section II.C: norms of `r_j`, `s_j`, `t_j`, nonzero count `n_nz^(j)`, and
  branch `2` (indexed `1 : Fin 3`) sanity check on `case4ba`.
- Section III (line 407, substituting `\label{lem:sjtj}` into `K_{\bar{f}_1}`): closed form of
  `congestionBoundConst`.

## Formalization notes

- In the prose proof of `\label{lem:sjtj}` (line 288 of `ISIECameraReady.tex`), the text cites
  `\label{lem:sd}` where `\label{th:matf}` (`F = A⁻ᵀ`) is used.
- In line 394 of `ISIECameraReady.tex`, `K_{\bar{f}_1}` prints `(n_{nz}^{(j)})^{1/2}` outside
  `\max_{j \in \mathcal{I}(\bar{f}_1)}`; `congestionBoundConst` in `Defs.lean` places it inside
  the supremum over `j ∈ I` to match the proof step at line 402.
-/

@[expose] public section

namespace Papers.arxiv_2305_00400

open Finset Matrix Relation
open scoped BigOperators

/-! ### 1. Explicit inverse of `N.reducedIncidence` and `N.flowMatrix` entries -/

section IncidenceInverse

variable {n : ℕ} (N : RadialNetwork n)

/-- Explicit inverse `A⁻¹` of the reduced branch-bus incidence matrix `N.reducedIncidence`: entry
`(i, j)` equals `-1` if `i.succ` is reachable from `j.succ` in `N.digraph`, and `0` otherwise. -/
noncomputable def RadialNetwork.reducedIncidenceInv : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    @ite ℝ (ReflTransGen N.digraph.Adj j.succ i.succ) (Classical.propDecidable _) (-1 : ℝ) 0

theorem RadialNetwork.reducedIncidenceInv_def :
    N.reducedIncidenceInv =
      Matrix.of fun i j ↦
        @ite ℝ (ReflTransGen N.digraph.Adj j.succ i.succ) (Classical.propDecidable _) (-1 : ℝ) 0 :=
  rfl

@[simp, grind =]
theorem RadialNetwork.reducedIncidenceInv_apply (i j : Fin n) :
    N.reducedIncidenceInv i j =
      @ite ℝ (ReflTransGen N.digraph.Adj j.succ i.succ) (Classical.propDecidable _) (-1 : ℝ) 0 :=
  rfl

/-- Right inverse identity `A * A⁻¹ = 1` for the reduced branch-bus incidence matrix of a radial
network. -/
@[simp]
theorem RadialNetwork.reducedIncidence_mul_reducedIncidenceInv :
    N.reducedIncidence * N.reducedIncidenceInv = 1 := by
  classical
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  let f : Fin n → ℝ := fun j ↦
    @ite ℝ (ReflTransGen N.digraph.Adj k.succ j.succ) (Classical.propDecidable _) (-1 : ℝ) 0
  have hsum :
      ∑ j : Fin n, N.reducedIncidence i j * N.reducedIncidenceInv j k =
        (∑ j : Fin n, (if j.succ = N.parent i then (1 : ℝ) else 0) * f j) -
          ∑ j : Fin n, (if j.succ = i.succ then (1 : ℝ) else 0) * f j := by
    simp only [N.reducedIncidence_apply, N.signedIncidence_apply, N.reducedIncidenceInv_apply,
      sub_mul, Finset.sum_sub_distrib]
    rfl
  have hterm2 : ∑ j : Fin n, (if j.succ = i.succ then (1 : ℝ) else 0) * f j = f i := by
    simp [Fin.succ_inj]
  rw [hsum, hterm2]
  rcases Fin.eq_zero_or_eq_succ (N.parent i) with hp0 | ⟨p, hp⟩
  · have hterm1 : ∑ j : Fin n, (if j.succ = N.parent i then (1 : ℝ) else 0) * f j = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hp0, ite_eq_right (Fin.succ_ne_zero j), zero_mul]
    rw [hterm1, zero_sub]
    by_cases hik : i = k
    · subst hik
      simp [f, ReflTransGen.refl]
    · rw [ite_eq_right hik]
      have hnot : ¬ ReflTransGen N.digraph.Adj k.succ i.succ := by
        intro hki
        rcases hki.cases_tail with h_eq | ⟨u, hku, hui⟩
        · exact hik (Fin.succ_inj.mp h_eq)
        · have hu0 : u = 0 := (N.eq_parent_of_adj hui).trans hp0
          have hk0 : k.succ = 0 := N.slack_isSource.eq_of_reflTransGen (hu0 ▸ hku)
          exact Fin.succ_ne_zero k hk0
      simp [f, hnot]
  · have hterm1 : ∑ j : Fin n, (if j.succ = N.parent i then (1 : ℝ) else 0) * f j = f p := by
      simp [hp, Fin.succ_inj]
    rw [hterm1]
    by_cases hik : i = k
    · subst hik
      rw [ite_eq_left rfl]
      have hnot : ¬ ReflTransGen N.digraph.Adj i.succ p.succ := by
        intro hip
        have hadj : N.digraph.Adj p.succ i.succ := hp ▸ N.parent_adj i
        exact N.isRootedTree.isAcyclic i.succ (TransGen.tail' hip hadj)
      simp [f, hnot, ReflTransGen.refl]
    · rw [ite_eq_right hik]
      have hiff : ReflTransGen N.digraph.Adj k.succ p.succ ↔
          ReflTransGen N.digraph.Adj k.succ i.succ := by
        constructor
        · intro hkp
          exact hkp.tail (hp ▸ N.parent_adj i)
        · intro hki
          rcases hki.cases_tail with h_eq | ⟨u, hku, hui⟩
          · exact False.elim (hik (Fin.succ_inj.mp h_eq))
          · have hup : u = p.succ := (N.eq_parent_of_adj hui).trans hp
            exact hup ▸ hku
      simp [f, hiff]

/-- Left inverse identity `A⁻¹ * A = 1` for the reduced branch-bus incidence matrix of a radial
network. -/
@[simp]
theorem RadialNetwork.reducedIncidenceInv_mul_reducedIncidence :
    N.reducedIncidenceInv * N.reducedIncidence = 1 :=
  mul_eq_one_comm.mp N.reducedIncidence_mul_reducedIncidenceInv

/-- The reduced branch-bus incidence matrix `N.reducedIncidence` is invertible (`IsUnit`). -/
theorem RadialNetwork.isUnit_reducedIncidence : IsUnit N.reducedIncidence :=
  ⟨⟨N.reducedIncidence, N.reducedIncidenceInv,
    N.reducedIncidence_mul_reducedIncidenceInv,
    N.reducedIncidenceInv_mul_reducedIncidence⟩, rfl⟩

/-- The determinant of `N.reducedIncidence` is a unit in `ℝ`. -/
theorem RadialNetwork.isUnit_reducedIncidence_det : IsUnit N.reducedIncidence.det :=
  (Matrix.isUnit_iff_isUnit_det N.reducedIncidence).mp N.isUnit_reducedIncidence

/-- The matrix inverse `N.reducedIncidence⁻¹` equals `N.reducedIncidenceInv`. -/
@[simp]
theorem RadialNetwork.reducedIncidence_inv_eq :
    N.reducedIncidence⁻¹ = N.reducedIncidenceInv :=
  Matrix.inv_eq_right_inv N.reducedIncidence_mul_reducedIncidenceInv

/-- Entrywise characterization of `N.flowMatrix = N.reducedIncidence⁻ᵀ` via directed reachability
in `N.digraph`. -/
theorem RadialNetwork.flowMatrix_apply_eq_ite (i j : Fin n) :
    N.flowMatrix i j =
      @ite ℝ (ReflTransGen N.digraph.Adj i.succ j.succ) (Classical.propDecidable _) (-1 : ℝ) 0 := by
  rw [N.flowMatrix_def, Matrix.transpose_apply, N.reducedIncidence_inv_eq,
    N.reducedIncidenceInv_apply]

/-- Entrywise characterization of `N.flowMatrix` via membership in the inclusive downstream bus set
`N.downstreamSet i.succ`. -/
@[simp, grind =]
theorem RadialNetwork.flowMatrix_apply_eq_ite_mem (i j : Fin n) :
    N.flowMatrix i j = if j.succ ∈ N.downstreamSet i.succ then (-1 : ℝ) else 0 := by
  rw [N.flowMatrix_apply_eq_ite]
  by_cases h : ReflTransGen N.digraph.Adj i.succ j.succ
  · rw [ite_eq_left h, ite_eq_left (N.mem_downstreamSet_iff.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (mt N.mem_downstreamSet_iff.mp h)]

end IncidenceInverse

/-! ### 2. Generator/load bus finsets, sensitivity vector norms, and `congestionBoundConst` -/

section BranchSensitivityNorms

variable {n : ℕ} (N : RadialNetwork n)

/-- Finset of generator bus indices in `Fin (n + 1)` embedded via `g.1.succ`. -/
noncomputable def RadialNetwork.genBusFinset : Finset (Fin (n + 1)) :=
  Finset.univ.image fun g : GenBus N ↦ g.1.succ

theorem RadialNetwork.genBusFinset_def :
    N.genBusFinset = Finset.univ.image fun g : GenBus N ↦ g.1.succ :=
  rfl

@[simp, grind =]
theorem RadialNetwork.mem_genBusFinset_iff {v : Fin (n + 1)} :
    v ∈ N.genBusFinset ↔ ∃ g : GenBus N, g.1.succ = v := by
  simp [genBusFinset_def]

/-- Finset of load bus indices in `Fin (n + 1)` embedded via `l.1.succ`. -/
noncomputable def RadialNetwork.loadBusFinset : Finset (Fin (n + 1)) :=
  Finset.univ.image fun l : LoadBus N ↦ l.1.succ

theorem RadialNetwork.loadBusFinset_def :
    N.loadBusFinset = Finset.univ.image fun l : LoadBus N ↦ l.1.succ :=
  rfl

@[simp, grind =]
theorem RadialNetwork.mem_loadBusFinset_iff {v : Fin (n + 1)} :
    v ∈ N.loadBusFinset ↔ ∃ l : LoadBus N, l.1.succ = v := by
  simp [loadBusFinset_def]

private lemma card_inter_image_succ_eq_sum {P : Fin n → Prop} [DecidablePred P] (j : Fin n) :
    ((N.downstreamSet j.succ ∩
        Finset.univ.image (fun x : { i : Fin n // P i } ↦ x.1.succ)).card : ℝ) =
      ∑ x : { i : Fin n // P i },
        (if x.1.succ ∈ N.downstreamSet j.succ then (-1 : ℝ) else 0) ^ 2 := by
  let S := Finset.univ.filter fun x : { i : Fin n // P i } ↦ x.1.succ ∈ N.downstreamSet j.succ
  have hcard :
      (N.downstreamSet j.succ ∩
          Finset.univ.image (fun x : { i : Fin n // P i } ↦ x.1.succ)).card = S.card := by
    refine (Finset.card_bij (fun x _ ↦ x.1.succ) ?_ ?_ ?_).symm
    · intro x hx
      rw [Finset.mem_inter, Finset.mem_image]
      exact ⟨(Finset.mem_filter.mp hx).2, x, Finset.mem_univ x, rfl⟩
    · intro x₁ _ x₂ _ h
      exact Subtype.ext (Fin.succ_inj.mp h)
    · intro v hv
      rw [Finset.mem_inter, Finset.mem_image] at hv
      obtain ⟨hv_down, x, _, rfl⟩ := hv
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hv_down⟩, rfl⟩
  rw [hcard, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x.1.succ ∈ N.downstreamSet j.succ <;> simp [hx]

/-- Squared Euclidean norm of `N.rVec j` equals the number of downstream generator buses. -/
theorem RadialNetwork.norm_sq_rVec_eq (j : Fin n) :
    ‖N.rVec j‖ ^ 2 = ((N.downstreamSet j.succ ∩ N.genBusFinset).card : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq, N.genBusFinset_def, card_inter_image_succ_eq_sum N j]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [N.rVec_apply, N.flowMatrix_apply_eq_ite_mem]

/-- Euclidean norm of `N.rVec j` equals `√|H_{j+1} ∩ N_g|`. -/
theorem RadialNetwork.norm_rVec_eq (j : Fin n) :
    ‖N.rVec j‖ = Real.sqrt ((N.downstreamSet j.succ ∩ N.genBusFinset).card) := by
  rw [← Real.sqrt_sq (norm_nonneg (N.rVec j)), N.norm_sq_rVec_eq]

/-- Squared Euclidean norm of `N.sVec j` equals the number of downstream load buses. -/
theorem RadialNetwork.norm_sq_sVec_eq (j : Fin n) :
    ‖N.sVec j‖ ^ 2 = ((N.downstreamSet j.succ ∩ N.loadBusFinset).card : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, N.loadBusFinset_def,
    card_inter_image_succ_eq_sum N j]
  have hinr : ∑ l : LoadBus N, (N.sVec j).ofLp (.inr l) ^ 2 = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by simp [N.sVec_apply_inr]
  rw [hinr, add_zero]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [N.sVec_apply_inl, N.flowMatrix_apply_eq_ite_mem]

/-- Euclidean norm of `N.sVec j` equals `√|H_{j+1} ∩ N_l|`. -/
theorem RadialNetwork.norm_sVec_eq (j : Fin n) :
    ‖N.sVec j‖ = Real.sqrt ((N.downstreamSet j.succ ∩ N.loadBusFinset).card) := by
  rw [← Real.sqrt_sq (norm_nonneg (N.sVec j)), N.norm_sq_sVec_eq]

/-- Squared Euclidean norm of `N.tVec j` equals the number of downstream load buses. -/
theorem RadialNetwork.norm_sq_tVec_eq (j : Fin n) :
    ‖N.tVec j‖ ^ 2 = ((N.downstreamSet j.succ ∩ N.loadBusFinset).card : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, N.loadBusFinset_def,
    card_inter_image_succ_eq_sum N j]
  have hinl : ∑ l : LoadBus N, (N.tVec j).ofLp (.inl l) ^ 2 = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by simp [N.tVec_apply_inl]
  rw [hinl, zero_add]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [N.tVec_apply_inr, N.flowMatrix_apply_eq_ite_mem]

/-- Euclidean norm of `N.tVec j` equals `√|H_{j+1} ∩ N_l|`. -/
theorem RadialNetwork.norm_tVec_eq (j : Fin n) :
    ‖N.tVec j‖ = Real.sqrt ((N.downstreamSet j.succ ∩ N.loadBusFinset).card) := by
  rw [← Real.sqrt_sq (norm_nonneg (N.tVec j)), N.norm_sq_tVec_eq]

/-- The real and reactive load sensitivity vectors `N.sVec j` and `N.tVec j` have equal norms. -/
theorem RadialNetwork.norm_sVec_eq_norm_tVec (j : Fin n) :
    ‖N.sVec j‖ = ‖N.tVec j‖ := by
  rw [N.norm_sVec_eq, N.norm_tVec_eq]

/-- The number of nonzero entries in `N.sVec j` equals `|H_{j+1} ∩ N_l|`. -/
theorem RadialNetwork.sVecNonzeroCount_eq (j : Fin n) :
    N.sVecNonzeroCount j = (N.downstreamSet j.succ ∩ N.loadBusFinset).card := by
  rw [N.sVecNonzeroCount_def]
  have hmem : ∀ u, u ∈ @Finset.filter (LoadBus N ⊕ LoadBus N)
      (fun u ↦ (N.sVec j).ofLp u ≠ 0) (Classical.decPred _) Finset.univ ↔
      (N.sVec j).ofLp u ≠ 0 := fun u ↦ by
    rw [@Finset.mem_filter _ (fun u ↦ (N.sVec j).ofLp u ≠ 0) (Classical.decPred _)]
    exact and_iff_right (Finset.mem_univ u)
  refine Finset.card_bij
    (fun u _ ↦ (Sum.elim Subtype.val Subtype.val u).succ) ?_ ?_ ?_
  · intro u hu
    have hne : (N.sVec j).ofLp u ≠ 0 := (hmem u).mp hu
    rcases u with l | l
    · rw [N.sVec_apply_inl, N.flowMatrix_apply_eq_ite_mem] at hne
      have hl : l.1.succ ∈ N.downstreamSet j.succ := by
        by_contra hnot
        simp [hnot] at hne
      exact Finset.mem_inter.mpr ⟨hl, N.mem_loadBusFinset_iff.mpr ⟨l, rfl⟩⟩
    · rw [N.sVec_apply_inr] at hne
      exact False.elim (hne rfl)
  · intro u₁ hu₁ u₂ hu₂ heq
    have hne₁ : (N.sVec j).ofLp u₁ ≠ 0 := (hmem u₁).mp hu₁
    have hne₂ : (N.sVec j).ofLp u₂ ≠ 0 := (hmem u₂).mp hu₂
    rcases u₁ with l₁ | l₁
    · rcases u₂ with l₂ | l₂
      · exact congrArg Sum.inl (Subtype.ext (Fin.succ_inj.mp heq))
      · rw [N.sVec_apply_inr] at hne₂
        exact False.elim (hne₂ rfl)
    · rw [N.sVec_apply_inr] at hne₁
      exact False.elim (hne₁ rfl)
  · intro v hv
    rw [Finset.mem_inter, N.mem_loadBusFinset_iff] at hv
    obtain ⟨hv_down, l, rfl⟩ := hv
    refine ⟨.inl l, (hmem (.inl l)).mpr ?_, rfl⟩
    rw [N.sVec_apply_inl, N.flowMatrix_apply_eq_ite_mem, ite_eq_left hv_down]
    norm_num

/-- Euclidean norm of the stacked load sensitivity vector `(N.sVec j, N.tVec j)` equals
`√(2 * |H_{j+1} ∩ N_l|)`. -/
theorem RadialNetwork.norm_prod_sVec_tVec_eq (j : Fin n) :
    ‖WithLp.toLp 2 (N.sVec j, N.tVec j)‖ =
      Real.sqrt (2 * (N.downstreamSet j.succ ∩ N.loadBusFinset).card) := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  rw [N.norm_sq_sVec_eq, N.norm_sq_tVec_eq, ← two_mul]

/-- The congestion bound multiplier `congestionBoundConst N I` is always nonnegative. -/
theorem congestionBoundConst_nonneg (I : Finset (Fin n)) :
    0 ≤ congestionBoundConst N I := by
  rw [congestionBoundConst_def]
  split_ifs with hI
  · obtain ⟨j, hj⟩ := hI
    exact le_trans (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (Finset.le_sup'
        (fun i ↦ Real.sqrt (N.sVecNonzeroCount i) * ‖WithLp.toLp 2 (N.sVec i, N.tVec i)‖) hj)
  · exact le_rfl

/-- Closed-form expression for `congestionBoundConst N I` on a nonempty branch set `I`, obtained
by substituting the branch sensitivity norm formulas. -/
theorem congestionBoundConst_eq_sqrt_two_mul_sup' {I : Finset (Fin n)} (hI : I.Nonempty) :
    congestionBoundConst N I =
      Real.sqrt 2 * I.sup' hI fun j ↦ ((N.downstreamSet j.succ ∩ N.loadBusFinset).card : ℝ) := by
  rw [congestionBoundConst_def, dite_eq_left hI]
  have hterm :
      ∀ j : Fin n,
        Real.sqrt (N.sVecNonzeroCount j) * ‖WithLp.toLp 2 (N.sVec j, N.tVec j)‖ =
          Real.sqrt 2 * ((N.downstreamSet j.succ ∩ N.loadBusFinset).card : ℝ) := by
    intro j
    rw [N.sVecNonzeroCount_eq j, N.norm_prod_sVec_tVec_eq j,
      Real.sqrt_mul zero_le_two, mul_left_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp_rw [hterm]
  exact (Finset.apply_sup'_eq_sup'_comp hI (fun x : ℝ ↦ Real.sqrt 2 * x)
    (monotone_mul_left_of_nonneg (Real.sqrt_nonneg 2)).map_sup).symm

/-- Sharp positivity characterization for `congestionBoundConst N I`: it is strictly positive
if and only if some branch `j ∈ I` has at least one downstream load bus. -/
theorem congestionBoundConst_pos_iff (I : Finset (Fin n)) :
    0 < congestionBoundConst N I ↔
      ∃ j ∈ I, (N.downstreamSet j.succ ∩ N.loadBusFinset).Nonempty := by
  by_cases hI : I.Nonempty
  · rw [congestionBoundConst_eq_sqrt_two_mul_sup' N hI,
      mul_pos_iff_of_pos_left (Real.sqrt_pos.mpr zero_lt_two), Finset.lt_sup'_iff]
    simp only [Nat.cast_pos, Finset.card_pos]
  · rw [congestionBoundConst_def, dite_eq_right hI]
    exact ⟨fun h ↦ (lt_irrefl 0 h).elim, fun ⟨j, hj, _⟩ ↦ (hI ⟨j, hj⟩).elim⟩

end BranchSensitivityNorms

/-! ### 3. Concrete verification on `case4baNetwork` -/

/-- Branch `1` (connecting bus `0` to bus `2`) of `case4baNetwork` satisfies `‖r_1‖ = 1`,
`‖s_1‖ = 1`, and `n_nz^(1) = 1`. -/
theorem case4baNetwork_norms_branch_one :
    ‖case4baNetwork.rVec 1‖ = 1 ∧
      ‖case4baNetwork.sVec 1‖ = 1 ∧
      case4baNetwork.sVecNonzeroCount 1 = 1 := by
  have hdigraph : case4baNetwork.digraph = case4baDigraph := by
    rw [case4baNetwork_def]
  have hdown : case4baNetwork.downstreamSet (1 : Fin 3).succ = {1, 2} := by
    ext v
    rw [case4baNetwork.mem_downstreamSet_iff, hdigraph]
    change ReflTransGen case4baDigraph.Adj 2 v ↔ v ∈ ({1, 2} : Finset (Fin 4))
    constructor
    · intro h
      have h0 : ¬ ReflTransGen case4baDigraph.Adj 2 0 := by
        intro h20
        have hsrc : case4baDigraph.IsSource 0 := hdigraph ▸ case4baNetwork.slack_isSource
        have heq := hsrc.eq_of_reflTransGen h20
        revert heq; decide
      rcases h.cases_tail with h_eq | ⟨u, h2u, huv⟩
      · subst h_eq; simp
      · rw [case4baDigraph_adj] at huv
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact False.elim (h0 h2u)
        · simp
        · exact False.elim (h0 h2u)
    · intro hv
      fin_cases v
      · simp at hv
      · exact ReflTransGen.single (by simp)
      · exact ReflTransGen.refl
      · simp at hv
  have hgen : case4baNetwork.genBusFinset = {1} := by
    ext v
    rw [case4baNetwork.mem_genBusFinset_iff]
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      rw [case4baNetwork_isGen] at hi
      fin_cases i
      · simp
      · simp at hi
      · simp at hi
    · intro hv
      rw [Finset.mem_singleton] at hv
      subst hv
      exact ⟨⟨0, by rw [case4baNetwork_isGen]; rfl⟩, rfl⟩
  have hload : case4baNetwork.loadBusFinset = {2, 3} := by
    ext v
    rw [case4baNetwork.mem_loadBusFinset_iff]
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      rw [case4baNetwork_isGen] at hi
      fin_cases i <;> simp at hi ⊢
    · intro hv
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact ⟨⟨1, by rw [case4baNetwork_isGen]; rfl⟩, rfl⟩
      · rw [Finset.mem_singleton] at hv'
        subst hv'
        exact ⟨⟨2, by rw [case4baNetwork_isGen]; rfl⟩, rfl⟩
  have hcard_gen :
      (case4baNetwork.downstreamSet (1 : Fin 3).succ ∩ case4baNetwork.genBusFinset).card = 1 := by
    rw [hdown, hgen]
    decide
  have hcard_load :
      (case4baNetwork.downstreamSet (1 : Fin 3).succ ∩ case4baNetwork.loadBusFinset).card = 1 := by
    rw [hdown, hload]
    decide
  refine ⟨?_, ?_, ?_⟩
  · rw [case4baNetwork.norm_rVec_eq 1, hcard_gen, Nat.cast_one, Real.sqrt_one]
  · rw [case4baNetwork.norm_sVec_eq 1, hcard_load, Nat.cast_one, Real.sqrt_one]
  · rw [case4baNetwork.sVecNonzeroCount_eq 1, hcard_load]

end Papers.arxiv_2305_00400
