module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Krivelevich,
"Crowns in pseudo-random graphs and Hamilton cycles in their squares",
arXiv:2305.08442 (v1), https://arxiv.org/abs/2305.08442.
Original paper copyright (c) 2023 Michael Krivelevich, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2305_08442/README.md.
-/

public import Papers.arxiv_2305_08442.DoubleBroom
public import Papers.arxiv_2305_08442.ExpansionTools

/-!
# Spanning Crowns in `(n, d, λ)`-Graphs and Hamilton Cycles in Their Squares

This module completes Stages 1–6 of Section 4, proves **Theorem 2** and
**Theorem 1**, establishes the Section 5 `⌊ε n⌋`-spike generalization for
`0 < ε ≤ 1 / 2` together with a non-complete sharpness counterexample for `ε > 1 / 2`, and
constructs a non-complete intended-domain witness satisfying all main theorem hypotheses and
conclusions simultaneously, for Michael Krivelevich, *Crowns in pseudo-random graphs and Hamilton
cycles in their squares* (`arXiv:2305.08442v1`).

## Main declarations

* **Degree thresholds**: `Papers.arxiv_2305_08442.crownDegreeThresholdFor`,
  `Papers.arxiv_2305_08442.crownDegreeThresholdFor_def`,
  `Papers.arxiv_2305_08442.crownDegreeThresholdFor_pos`,
  `Papers.arxiv_2305_08442.crownDegreeThreshold`,
  `Papers.arxiv_2305_08442.crownDegreeThreshold_def`,
  `Papers.arxiv_2305_08442.crownDegreeThreshold_pos`.
* **Stages 2–6 crown-embedding engine**: `Papers.arxiv_2305_08442.exists_stage2_serpent`,
  `Papers.arxiv_2305_08442.exists_stage3_doubleBroom`,
  `Papers.arxiv_2305_08442.hasCrownWithSpikes_of_spectralRatio`.
* **Theorem 2**: `Papers.arxiv_2305_08442.hasCrownWithSpikes_half`,
  `Papers.arxiv_2305_08442.exists_degree_threshold_hasCrownWithSpikes_half`.
* **Theorem 1**: `Papers.arxiv_2305_08442.isHamiltonian_graphPower_two`,
  `Papers.arxiv_2305_08442.exists_isHamiltonianCycle_graphPower_two`,
  `Papers.arxiv_2305_08442.exists_degree_threshold_isHamiltonian_graphPower_two`,
  `Papers.arxiv_2305_08442.exists_degree_threshold_exists_isHamiltonianCycle_graphPower_two`,
  `Papers.arxiv_2305_08442.exists_degree_threshold_cycleGraph_isContained_graphPower_two`.
* **Section 5 linear-spike generalization, sharpness, and non-complete witness**:
  `Papers.arxiv_2305_08442.exists_spectralRatio_hasCrownWithSpikes_floor_mul`,
  `Papers.arxiv_2305_08442.not_exists_spectralRatio_hasCrownWithSpikes_of_half_lt`,
  `Papers.arxiv_2305_08442.exists_noncomplete_isNDLambdaGraph_not_hasCrownWithSpikes_of_half_lt`,
  `Papers.arxiv_2305_08442.exists_noncomplete_intended_domain_crown_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.08442v1`):

* Section 1 (`\label{s1}`, lines 107–119) & Section 4 (`\label{s-proof}`, Stages 1–6,
  lines 250–318):
  - **Theorem 2**: `Papers.arxiv_2305_08442.hasCrownWithSpikes_half`,
    `Papers.arxiv_2305_08442.exists_degree_threshold_hasCrownWithSpikes_half`.
  - **Theorem 1**: `Papers.arxiv_2305_08442.isHamiltonian_graphPower_two`,
    `Papers.arxiv_2305_08442.exists_isHamiltonianCycle_graphPower_two`,
    `Papers.arxiv_2305_08442.exists_degree_threshold_isHamiltonian_graphPower_two`,
    `Papers.arxiv_2305_08442.exists_degree_threshold_exists_isHamiltonianCycle_graphPower_two`,
    `Papers.arxiv_2305_08442.exists_degree_threshold_cycleGraph_isContained_graphPower_two`.
* Section 5 (`\label{s-concl}`, line 323, linear-spike crowns):
  `Papers.arxiv_2305_08442.exists_spectralRatio_hasCrownWithSpikes_floor_mul`,
  `Papers.arxiv_2305_08442.not_exists_spectralRatio_hasCrownWithSpikes_of_half_lt`,
  `Papers.arxiv_2305_08442.exists_noncomplete_isNDLambdaGraph_not_hasCrownWithSpikes_of_half_lt`.

## Formalization Notes

* **Statement discrepancy / formalization note (`arXiv:2305.08442v1`, Section 5, line 323)**:
  Section 5 states that for any $\varepsilon > 0$ there exists $C > 0$ such that every
  $(n, d, \lambda)$-graph with $d / \lambda \ge C$ contains a crown on $n$ vertices with
  $\lfloor \varepsilon n \rfloor$ spikes. Every $n$-vertex crown with $k$ spikes has cycle length
  $n - k \ge k$ (`Papers.arxiv_2305_08442.CrownWithSpikes.le_length_cycle`,
  `Papers.arxiv_2305_08442.HasCrownWithSpikes.spikes_le_div_two`), so
  $k \le \lfloor n / 2 \rfloor$ and the claim holds strictly for $0 < \varepsilon \le 1 / 2$
  (`Papers.arxiv_2305_08442.exists_spectralRatio_hasCrownWithSpikes_floor_mul`), while failing for
  $\varepsilon > 1 / 2$
  (`Papers.arxiv_2305_08442.not_exists_spectralRatio_hasCrownWithSpikes_of_half_lt`,
  `Papers.arxiv_2305_08442.exists_noncomplete_isNDLambdaGraph_not_hasCrownWithSpikes_of_half_lt`).
-/

public section

open Finset Function SimpleGraph

namespace Papers.arxiv_2305_08442

/-! ### 1. Explicit Degree Thresholds and Parameter Estimates -/

section DegreeThresholds

/-- Explicit universe-independent degree threshold parameterized by the spectral-ratio bound `δ`,
ensuring both Lovász Local Lemma matchmaker splitting at density `48 * δ` and the large-degree
bound `1000 ≤ δ * d`. -/
noncomputable def crownDegreeThresholdFor (δ : ℝ) : ℕ :=
  max (matchmakerDegreeThreshold (48 * δ)) (Nat.ceil (1000 / δ) + 1000)

/-- Definitional unfolding of `Papers.arxiv_2305_08442.crownDegreeThresholdFor`. -/
theorem crownDegreeThresholdFor_def (δ : ℝ) :
    crownDegreeThresholdFor δ =
      max (matchmakerDegreeThreshold (48 * δ)) (Nat.ceil (1000 / δ) + 1000) := by rfl

/-- Strict positivity of `Papers.arxiv_2305_08442.crownDegreeThresholdFor δ` for every `δ : ℝ`. -/
theorem crownDegreeThresholdFor_pos (δ : ℝ) : 0 < crownDegreeThresholdFor δ :=
  (matchmakerDegreeThreshold_pos (48 * δ)).trans_le (le_max_left _ _)

/-- Explicit universe-independent degree threshold at `δ = 0.001`
(`Papers.arxiv_2305_08442.krivelevichDelta`) for the existence of spanning crowns with
`⌊n / 2⌋` spikes and square Hamiltonicity. -/
noncomputable def crownDegreeThreshold : ℕ := crownDegreeThresholdFor krivelevichDelta

/-- Definitional unfolding of `Papers.arxiv_2305_08442.crownDegreeThreshold`. -/
theorem crownDegreeThreshold_def :
    crownDegreeThreshold = crownDegreeThresholdFor krivelevichDelta := by rfl

/-- Strict positivity of `Papers.arxiv_2305_08442.crownDegreeThreshold`. -/
theorem crownDegreeThreshold_pos : 0 < crownDegreeThreshold :=
  crownDegreeThresholdFor_pos krivelevichDelta

private lemma threshold_estimates {V : Type*} [Fintype V] {G : SimpleGraph V} {n d : ℕ}
    {lam δ : ℝ} (hG : G.IsNDLambdaGraph n d lam) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 1000)
    (hd : crownDegreeThresholdFor δ ≤ d) :
    matchmakerDegreeThreshold (48 * δ) ≤ d ∧ 0 < d ∧
      1000 ≤ δ * (d : ℝ) ∧ 1000 ≤ δ * (n : ℝ) ∧ (1000000 : ℝ) ≤ (n : ℝ) ∧
      76 * δ * (n : ℝ) + 1 ≤ (sStage2 δ n : ℝ) := by
  have hmm : matchmakerDegreeThreshold (48 * δ) ≤ d := (le_max_left _ _).trans hd
  have hceil : Nat.ceil (1000 / δ) + 1000 ≤ d := (le_max_right _ _).trans hd
  have hd_pos : 0 < d := by omega
  have h1000_div : 1000 / δ ≤ (d : ℝ) := by
    have hc1 : 1000 / δ ≤ (Nat.ceil (1000 / δ) : ℝ) := Nat.le_ceil _
    have hc2 : (Nat.ceil (1000 / δ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : _ ≤ d)
    exact hc1.trans hc2
  have hδd : 1000 ≤ δ * (d : ℝ) := by
    have := mul_le_mul_of_nonneg_left h1000_div hδ_pos.le
    rwa [mul_div_cancel₀ 1000 hδ_pos.ne'] at this
  have hd_lt_n : (d : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hG.d_lt_n
  have hδn : 1000 ≤ δ * (n : ℝ) := hδd.trans (mul_le_mul_of_nonneg_left hd_lt_n.le hδ_pos.le)
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hδn_upper : δ * (n : ℝ) ≤ (n : ℝ) / 1000 := by nlinarith
  have hn_big : (1000000 : ℝ) ≤ (n : ℝ) := by linarith
  have hs_lt : (1 - 49 * δ) * (n : ℝ) / 12 < (sStage2 δ n : ℝ) + 1 :=
    sStage2_def δ n ▸ Nat.lt_floor_add_one _
  have hs_bound : 76 * δ * (n : ℝ) + 1 ≤ (sStage2 δ n : ℝ) := by linarith
  exact ⟨hmm, hd_pos, hδd, hδn, hn_big, hs_bound⟩

private lemma two_mul_le_two_pow_succ_sub_two (t : ℕ) : 2 * t ≤ 2 ^ (t + 1) - 2 := by
  induction t with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hge : 2 ≤ 2 ^ (k + 1) := by
        simpa using Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ k + 1 by omega)
      have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
      omega

end DegreeThresholds

/-! ### 2. Stage 2: Iterative Path-Merging via Friedman–Pippenger and Rollbacks -/

section Stage2And3

private lemma isChain_append_of_getLast_head {α : Type*} {R : α → α → Prop} {A B : List α}
    (hA : A.IsChain R) (hB : B.IsChain R)
    (hlink : ∀ (hA_ne : A ≠ []) (hB_ne : B ≠ []), R (A.getLast hA_ne) (B.head hB_ne)) :
    (A ++ B).IsChain R := by
  induction A with
  | nil => simpa using hB
  | cons a as ih =>
    cases as with
    | nil =>
      cases B with
      | nil => exact List.IsChain.singleton a
      | cons b bs =>
        rw [List.singleton_append, List.isChain_cons_cons]
        exact ⟨hlink (by simp) (by simp), hB⟩
    | cons a' as' =>
      rw [List.cons_append, List.cons_append, List.isChain_cons_cons]
      rw [List.isChain_cons_cons] at hA
      exact ⟨hA.1, ih hA.2 fun _ hB_ne ↦ by simpa using hlink (by simp) hB_ne⟩

private lemma isChain_append_tail {α : Type*} {R : α → α → Prop} {A B : List α}
    (hA_ne : A ≠ []) (hB_ne : B ≠ []) (hglue : A.getLast hA_ne = B.head hB_ne)
    (hA : A.IsChain R) (hB : B.IsChain R) : (A ++ B.tail).IsChain R := by
  cases B with
  | nil => exact (hB_ne rfl).elim
  | cons b bs =>
    cases bs with
    | nil => simpa using hA
    | cons c cs =>
      rw [List.tail_cons]; rw [List.head_cons] at hglue; rw [List.isChain_cons_cons] at hB
      exact isChain_append_of_getLast_head hA hB.2 fun _ _ ↦ hglue ▸ hB.1

private lemma isChain_reverse_of_symm {α : Type*} {R : α → α → Prop}
    (hsym : ∀ {a b}, R a b → R b a) {L : List α} (hL : L.IsChain R) : L.reverse.IsChain R := by
  induction L with
  | nil => exact List.IsChain.nil
  | cons a as ih =>
    rw [List.reverse_cons]
    cases as with
    | nil => exact List.IsChain.singleton a
    | cons b bs =>
      rw [List.isChain_cons_cons] at hL
      refine isChain_append_of_getLast_head (ih hL.2) (List.IsChain.singleton a) fun h1 _ ↦ ?_
      have hlast : (b :: bs).reverse.getLast h1 = b := by simp
      rw [hlast]; exact hsym hL.1

private lemma getLast_append_tail {α : Type*} {A B : List α}
    (hA_ne : A ≠ []) (hB_ne : B ≠ []) (hglue : A.getLast hA_ne = B.head hB_ne) :
    (A ++ B.tail).getLast (List.append_ne_nil_of_left_ne_nil hA_ne _) = B.getLast hB_ne := by
  cases B with
  | nil => exact (hB_ne rfl).elim
  | cons b bs => cases bs with | nil => simpa using hglue | cons c cs => simp

private lemma head_ne_getLast_of_nodup {α : Type*} {L : List α} (hne : L ≠ [])
    (hnodup : L.Nodup) (hlen : 2 ≤ L.length) : L.head hne ≠ L.getLast hne := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons a as =>
    cases as with
    | nil => simp at hlen
    | cons b bs =>
      rw [List.nodup_cons] at hnodup; intro heq; rw [List.head_cons] at heq
      exact hnodup.1 (heq ▸ List.getLast_mem (by simp : b :: bs ≠ []))

private lemma mem_tail_rootToLeafWalk_iff {W : Type*} (F : SimpleGraph W) (roots : Finset W)
    (t : ℕ) (r : roots) {z : GrowBinaryTreesVert W roots t} (hz : z ∈ treeLeavesAt r)
    (v : GrowBinaryTreesVert W roots t) :
    v ∈ (rootToLeafWalk F roots t r z hz).support.tail ↔ v ∈ branchFinset r z := by
  set W_walk := rootToLeafWalk F roots t r z hz
  have hcons : W_walk.support = .inl r.1 :: W_walk.support.tail := by
    conv_lhs => rw [← List.cons_head_tail (Walk.support_ne_nil W_walk), Walk.head_support]
  have hnodup : W_walk.support.Nodup := (isPath_rootToLeafWalk F roots t r hz).support_nodup
  rw [hcons, List.nodup_cons] at hnodup
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · have hmem : v ∈ W_walk.support := by rw [hcons]; exact List.mem_cons_of_mem _ hv
    exact (mem_support_rootToLeafWalk F roots t r hz).mp hmem |>.resolve_left fun heq ↦
      hnodup.1 (heq ▸ hv)
  · have hmem : v ∈ W_walk.support := (mem_support_rootToLeafWalk F roots t r hz).mpr (Or.inr hv)
    rw [hcons, List.mem_cons] at hmem
    exact hmem.resolve_left fun heq ↦ notMem_branchFinset_inl r z r.1 (heq ▸ hv)

private def mergedBranchList {W : Type*} (F : SimpleGraph W) (roots : Finset W) (t : ℕ)
    (L₁ L₂ : List W) (r₁ r₂ : roots) {z₁ z₂ : GrowBinaryTreesVert W roots t}
    (hz₁ : z₁ ∈ treeLeavesAt r₁) (hz₂ : z₂ ∈ treeLeavesAt r₂) :
    List (GrowBinaryTreesVert W roots t) :=
  (L₁.map Sum.inl ++ (rootToLeafWalk F roots t r₁ z₁ hz₁).support.tail) ++
    (L₂.map Sum.inl ++ (rootToLeafWalk F roots t r₂ z₂ hz₂).support.tail).reverse

private lemma mergedBranchList_props {W U : Type*} {F : SimpleGraph W}
    {H : SimpleGraph U} {roots : Finset W} {t : ℕ} {L₁ L₂ : List W}
    (hL₁_ne : L₁ ≠ []) (hL₂_ne : L₂ ≠ []) (hL₁_nodup : L₁.Nodup) (hL₂_nodup : L₂.Nodup)
    (hdisj : List.Disjoint L₁ L₂) {r₁ r₂ : roots} (hr₁₂ : r₁ ≠ r₂)
    (hr₁ : L₁.getLast hL₁_ne = r₁.1) (hr₂ : L₂.getLast hL₂_ne = r₂.1)
    {z₁ z₂ : GrowBinaryTreesVert W roots t}
    (hz₁ : z₁ ∈ treeLeavesAt r₁) (hz₂ : z₂ ∈ treeLeavesAt r₂)
    (φ' : (growBinaryTrees F roots t).Copy H) (hadj : H.Adj (φ' z₁) (φ' z₂))
    (hch₁ : L₁.IsChain (fun a b ↦ H.Adj (φ' (.inl a)) (φ' (.inl b))))
    (hch₂ : L₂.IsChain (fun a b ↦ H.Adj (φ' (.inl a)) (φ' (.inl b)))) :
    let M := mergedBranchList F roots t L₁ L₂ r₁ r₂ hz₁ hz₂
    2 ≤ M.length ∧ M.Nodup ∧ M.IsChain (fun a b ↦ H.Adj (φ' a) (φ' b)) ∧
      (∀ z : GrowBinaryTreesVert W roots t,
        z ∈ M ↔ (∃ x ∈ L₁, z = .inl x) ∨ z ∈ branchFinset r₁ z₁ ∨
          (∃ x ∈ L₂, z = .inl x) ∨ z ∈ branchFinset r₂ z₂) ∧
      (∀ hne : M ≠ [], M.head hne = .inl (L₁.head hL₁_ne) ∧
        M.getLast hne = .inl (L₂.head hL₂_ne)) := by
  set W₁ := (rootToLeafWalk F roots t r₁ z₁ hz₁).support
  set W₂ := (rootToLeafWalk F roots t r₂ z₂ hz₂).support
  have hW₁_ne : W₁ ≠ [] := Walk.support_ne_nil _
  have hW₂_ne : W₂ ≠ [] := Walk.support_ne_nil _
  set P₁ := L₁.map Sum.inl
  set P₂ := L₂.map Sum.inl
  have hP₁_ne : P₁ ≠ [] := by simp [P₁, hL₁_ne]
  have hP₂_ne : P₂ ≠ [] := by simp [P₂, hL₂_ne]
  have hglue₁ : P₁.getLast hP₁_ne = W₁.head hW₁_ne := by
    rw [List.getLast_map, hr₁, Walk.head_support]
  have hglue₂ : P₂.getLast hP₂_ne = W₂.head hW₂_ne := by
    rw [List.getLast_map, hr₂, Walk.head_support]
  set H₁ := P₁ ++ W₁.tail
  set H₂ := P₂ ++ W₂.tail
  have hH₁_ne : H₁ ≠ [] := List.append_ne_nil_of_left_ne_nil hP₁_ne _
  have hH₂_ne : H₂ ≠ [] := List.append_ne_nil_of_left_ne_nil hP₂_ne _
  have hH₁_ch : H₁.IsChain (fun a b ↦ H.Adj (φ' a) (φ' b)) :=
    isChain_append_tail hP₁_ne hW₁_ne hglue₁ (by rw [List.isChain_map]; exact hch₁)
      ((Walk.isChain_adj_support _).imp fun {_ _} h ↦ φ'.toHom.map_adj h)
  have hH₂_ch : H₂.IsChain (fun a b ↦ H.Adj (φ' a) (φ' b)) :=
    isChain_append_tail hP₂_ne hW₂_ne hglue₂ (by rw [List.isChain_map]; exact hch₂)
      ((Walk.isChain_adj_support _).imp fun {_ _} h ↦ φ'.toHom.map_adj h)
  have hM_ch : (H₁ ++ H₂.reverse).IsChain (fun a b ↦ H.Adj (φ' a) (φ' b)) := by
    refine isChain_append_of_getLast_head hH₁_ch
      (isChain_reverse_of_symm (fun h ↦ h.symm) hH₂_ch) fun _ hrev_ne ↦ ?_
    have hl₁ : H₁.getLast hH₁_ne = z₁ :=
      (getLast_append_tail hP₁_ne hW₁_ne hglue₁).trans (Walk.getLast_support _)
    have hh₂ : H₂.reverse.head hrev_ne = z₂ :=
      (List.head_reverse hrev_ne).trans
        ((getLast_append_tail hP₂_ne hW₂_ne hglue₂).trans (Walk.getLast_support _))
    rw [hl₁, hh₂]; exact hadj
  have hH₁_nd : H₁.Nodup := List.nodup_append.mpr ⟨hL₁_nodup.map Sum.inl_injective,
    (isPath_rootToLeafWalk F roots t r₁ hz₁).support_nodup.tail, fun a ha _ hb heq ↦ by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha; subst heq
      exact notMem_branchFinset_inl r₁ z₁ x ((mem_tail_rootToLeafWalk_iff _ _ _ _ hz₁ _).mp hb)⟩
  have hH₂_nd : H₂.Nodup := List.nodup_append.mpr ⟨hL₂_nodup.map Sum.inl_injective,
    (isPath_rootToLeafWalk F roots t r₂ hz₂).support_nodup.tail, fun a ha _ hb heq ↦ by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha; subst heq
      exact notMem_branchFinset_inl r₂ z₂ x ((mem_tail_rootToLeafWalk_iff _ _ _ _ hz₂ _).mp hb)⟩
  have hM_nd : (H₁ ++ H₂.reverse).Nodup := by
    refine List.nodup_append.mpr ⟨hH₁_nd, List.nodup_reverse.mpr hH₂_nd, fun a ha _ hb heq ↦ ?_⟩
    subst heq; rw [List.mem_reverse] at hb
    rcases List.mem_append.mp ha with haP | haB <;> rcases List.mem_append.mp hb with hbP | hbB
    · obtain ⟨x₁, hx₁, rfl⟩ := List.mem_map.mp haP
      obtain ⟨x₂, hx₂, hxeq⟩ := List.mem_map.mp hbP
      exact hdisj hx₁ (Sum.inl.inj hxeq ▸ hx₂)
    · obtain ⟨x₁, -, rfl⟩ := List.mem_map.mp haP
      exact notMem_branchFinset_inl r₂ z₂ x₁ ((mem_tail_rootToLeafWalk_iff _ _ _ _ hz₂ _).mp hbB)
    · obtain ⟨x₂, -, rfl⟩ := List.mem_map.mp hbP
      exact notMem_branchFinset_inl r₁ z₁ x₂ ((mem_tail_rootToLeafWalk_iff _ _ _ _ hz₁ _).mp haB)
    · exact Finset.disjoint_left.mp (disjoint_branchFinset hr₁₂ z₁ z₂)
        ((mem_tail_rootToLeafWalk_iff _ _ _ _ hz₁ _).mp haB)
        ((mem_tail_rootToLeafWalk_iff _ _ _ _ hz₂ _).mp hbB)
  have hlen : 2 ≤ (H₁ ++ H₂.reverse).length := by
    rw [List.length_append, List.length_reverse]
    have := List.length_pos_iff.mpr hH₁_ne; have := List.length_pos_iff.mpr hH₂_ne; omega
  refine ⟨hlen, hM_nd, hM_ch, fun z ↦ ?_, fun hne ↦ ⟨?_, ?_⟩⟩
  · simp only [mergedBranchList, List.mem_append, List.mem_reverse, List.mem_map,
      mem_tail_rootToLeafWalk_iff, eq_comm (b := z), or_assoc]
  · dsimp only [mergedBranchList] at hne ⊢
    change (H₁ ++ H₂.reverse).head hne = .inl (L₁.head hL₁_ne)
    rw [List.head_append_of_ne_nil hH₁_ne, List.head_append_of_ne_nil hP₁_ne, List.head_map]
  · dsimp only [mergedBranchList] at hne ⊢
    change (H₁ ++ H₂.reverse).getLast hne = .inl (L₂.head hL₂_ne)
    rw [List.getLast_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr hH₂_ne),
      List.getLast_reverse, List.head_append_of_ne_nil hP₂_ne, List.head_map]

private structure SerpentMergeStep {V : Type*} [Fintype V] (G : SimpleGraph V)
    (V₁ S₂ : Finset V) (n s₂ i : ℕ) (δ : ℝ) where
  m : ℕ
  card_le : (m : ℝ) ≤ (s₂ : ℝ) +
    2 * ((∑ j ∈ Finset.Icc (i + 1) s₂, stage2TreeDepth n j δ : ℕ) : ℝ)
  F : SimpleGraph (Fin m)
  φ : F.Copy (G.induce (V₁ : Set V))
  isGood : φ.IsGood (2 * sStage2 δ n - 2) 3
  s₂_sub : S₂ ⊆ φ.imageFinset.map (Function.Embedding.subtype _)
  paths : Fin i → List (Fin m)
  ne_nil : ∀ p : Fin i, paths p ≠ []
  nodup : ∀ p : Fin i, (paths p).Nodup
  disjoint : ∀ {p q : Fin i}, p ≠ q → List.Disjoint (paths p) (paths q)
  cover : ∀ x : Fin m, ∃ p : Fin i, x ∈ paths p
  isChain : ∀ p : Fin i, (paths p).IsChain
    (fun u w ↦ (G.induce (V₁ : Set V)).Adj (φ u) (φ w))
  deg_le_three : ∀ x : Fin m, (F.neighborSet x).ncard ≤ 3
  deg_head_le_one : ∀ p : Fin i, (F.neighborSet ((paths p).head (ne_nil p))).ncard ≤ 1
  deg_last_le_one : ∀ p : Fin i, (F.neighborSet ((paths p).getLast (ne_nil p))).ncard ≤ 1
  deg_singleton_eq_zero : ∀ p : Fin i, (paths p).length = 1 →
    (F.neighborSet ((paths p).head (ne_nil p))).ncard = 0

private lemma serpentMergeStep_exists_leaf_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n d : ℕ} {lam δ : ℝ} (hG : G.IsNDLambdaGraph n d lam) (hd_pos : 0 < d) (hδ_pos : 0 < δ)
    (hratio : lam / (d : ℝ) ≤ δ) {V₁ S₂ : Finset V} (hs₂_le : (#S₂ : ℝ) ≤ 48 * δ * (n : ℝ))
    (hexp : (G.induce (V₁ : Set V)).IsVertexExpanding (2 * sStage2 δ n - 2) 5)
    (hs_cap : 76 * δ * (n : ℝ) + 1 ≤ (sStage2 δ n : ℝ)) {k : ℕ}
    (st : SerpentMergeStep G V₁ S₂ n #S₂ (k + 2) δ) :
    ∃ (roots : Finset (Fin st.m))
      (φ' : (growBinaryTrees st.F roots (stage2TreeDepth n (k + 2) δ)).Copy
        (G.induce (V₁ : Set V)))
      (p₁ p₂ : Fin (k + 2)) (r₁ r₂ : roots)
      (z₁ z₂ : GrowBinaryTreesVert (Fin st.m) roots (stage2TreeDepth n (k + 2) δ)),
      (∀ r ∈ roots, (st.F.neighborSet r).ncard ≤ 1) ∧
      φ'.IsGood (2 * sStage2 δ n - 2) 3 ∧
      (∀ x : Fin st.m, φ' (.inl x) = st.φ x) ∧
      p₁ ≠ p₂ ∧ r₁ ≠ r₂ ∧
      r₁.1 = (st.paths p₁).getLast (st.ne_nil p₁) ∧
      r₂.1 = (st.paths p₂).getLast (st.ne_nil p₂) ∧
      z₁ ∈ treeLeavesAt r₁ ∧ z₂ ∈ treeLeavesAt r₂ ∧
      (G.induce (V₁ : Set V)).Adj (φ' z₁) (φ' z₂) := by
  classical
  let i := k + 2; have hi2 : 2 ≤ i := by omega
  let endPt : Fin i → Fin st.m := fun p ↦ (st.paths p).getLast (st.ne_nil p)
  have hendPt_inj : Injective endPt := fun p q heq ↦ by
    by_contra hne
    have hmem_p : endPt p ∈ st.paths p := List.getLast_mem (st.ne_nil p)
    rw [heq] at hmem_p
    exact st.disjoint hne hmem_p (List.getLast_mem (st.ne_nil q))
  set h := i / 2
  let idxL : Fin h ↪ Fin i := ⟨fun j ↦ ⟨j.1, by omega⟩, fun a b heq ↦ Fin.ext (Fin.mk.inj heq)⟩
  let idxR : Fin h ↪ Fin i :=
    ⟨fun j ↦ ⟨h + j.1, by omega⟩, fun a b heq ↦ Fin.ext (by have := Fin.mk.inj heq; omega)⟩
  let X₁ : Finset (Fin st.m) := Finset.univ.map (idxL.trans ⟨endPt, hendPt_inj⟩)
  let X₂ : Finset (Fin st.m) := Finset.univ.map (idxR.trans ⟨endPt, hendPt_inj⟩)
  have hdisj_X : Disjoint X₁ X₂ := Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
    obtain ⟨j₁, -, rfl⟩ := Finset.mem_map.mp hx₁
    obtain ⟨j₂, -, heq⟩ := Finset.mem_map.mp hx₂
    have hidx : h + j₂.1 = j₁.1 := Fin.mk.inj (hendPt_inj heq); omega
  let roots : Finset (Fin st.m) := X₁ ∪ X₂
  have hcard_roots : #roots = 2 * h := by
    rw [Finset.card_union_of_disjoint hdisj_X, Finset.card_map, Finset.card_map,
      Finset.card_univ, Fintype.card_fin]; omega
  set t_i := stage2TreeDepth n i δ
  have hm_bound : (st.m : ℝ) ≤ 68 * δ * (n : ℝ) := by
    have hsum_le : ∑ j ∈ Finset.Icc (i + 1) #S₂, stage2TreeDepth n j δ ≤
        ∑ j ∈ Finset.Icc 2 #S₂, stage2TreeDepth n j δ :=
      Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_left (by omega))
    have h68 := add_two_mul_sum_binaryTreeDepth_le hδ_pos.le hs₂_le
    have hsum_R : ((∑ j ∈ Finset.Icc (i + 1) #S₂, stage2TreeDepth n j δ : ℕ) : ℝ) ≤
        ((∑ j ∈ Finset.Icc 2 #S₂, stage2TreeDepth n j δ : ℕ) : ℝ) := Nat.cast_le.mpr hsum_le
    linarith [st.card_le]
  have hcard_F' : Fintype.card (GrowBinaryTreesVert (Fin st.m) roots t_i) ≤ sStage2 δ n := by
    rw [card_growBinaryTreesVert, Fintype.card_fin, hcard_roots]
    have hge2 : 2 ≤ 2 ^ (t_i + 1) := by
      simpa using Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ t_i + 1 by omega)
    have hdiv := div_two_mul_two_pow_stage2TreeDepth_le (n := n) hi2 hδ_pos.le
    have hcast : ((st.m + 2 * h * (2 ^ (t_i + 1) - 2) : ℕ) : ℝ) ≤ (sStage2 δ n : ℝ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hge2]; push_cast; linarith
    exact_mod_cast hcast
  have hdeg_roots : ∀ r ∈ roots, (st.F.neighborSet r).ncard ≤ 1 := fun r hr ↦ by
    rcases Finset.mem_union.mp hr with hr₁ | hr₂
    · obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hr₁; exact st.deg_last_le_one (idxL j)
    · obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hr₂; exact st.deg_last_le_one (idxR j)
  have hdeg_F' : ∀ z : GrowBinaryTreesVert (Fin st.m) roots t_i,
      (growBinaryTrees st.F roots t_i).degree z ≤ 3 :=
    degree_growBinaryTrees_le_three
      (fun w ↦ by rw [← ncard_neighborSet]; exact st.deg_le_three w)
      (fun r hr ↦ by rw [← ncard_neighborSet]; exact hdeg_roots r hr)
  have hexp3 : (G.induce (V₁ : Set V)).IsVertexExpanding (2 * sStage2 δ n - 2) ((3 : ℕ) + 2) := by
    norm_num; exact hexp
  obtain ⟨φ', hφ'_good, hφ'_ext⟩ :=
    (isSuccessiveLeafExtension_growBinaryTreesInl st.F roots t_i).exists_isGood_copy
      hcard_F' hdeg_F' hexp3 st.isGood
  let rL : Fin h → roots := fun j ↦
    ⟨endPt (idxL j), Finset.mem_union_left X₂ (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩)⟩
  let rR : Fin h → roots := fun j ↦
    ⟨endPt (idxR j), Finset.mem_union_right X₁ (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩)⟩
  have hrL_inj : Injective rL := fun _ _ heq ↦ idxL.injective (hendPt_inj (Subtype.mk.inj heq))
  have hrR_inj : Injective rR := fun _ _ heq ↦ idxR.injective (hendPt_inj (Subtype.mk.inj heq))
  have hrLR_ne : ∀ j₁ j₂ : Fin h, rL j₁ ≠ rR j₂ := fun j₁ j₂ heq ↦ by
    have hidx : j₁.1 = h + j₂.1 := Fin.mk.inj (hendPt_inj (Subtype.mk.inj heq)); omega
  let leavesL := Finset.univ.biUnion fun j : Fin h ↦ treeLeavesAt (t := t_i) (rL j)
  let leavesR := Finset.univ.biUnion fun j : Fin h ↦ treeLeavesAt (t := t_i) (rR j)
  have hcard_LL : #leavesL = h * 2 ^ t_i := by
    rw [Finset.card_biUnion (fun _ _ _ _ hne ↦ disjoint_treeLeavesAt (hrL_inj.ne hne))]; simp
  have hcard_LR : #leavesR = h * 2 ^ t_i := by
    rw [Finset.card_biUnion (fun _ _ _ _ hne ↦ disjoint_treeLeavesAt (hrR_inj.ne hne))]; simp
  have hdisj_LLR : Disjoint leavesL leavesR := Finset.disjoint_left.mpr fun _ hzL hzR ↦ by
    obtain ⟨j₁, -, hz₁⟩ := Finset.mem_biUnion.mp hzL
    obtain ⟨j₂, -, hz₂⟩ := Finset.mem_biUnion.mp hzR
    exact Finset.disjoint_left.mp (disjoint_treeLeavesAt (hrLR_ne j₁ j₂)) hz₁ hz₂
  let toV : GrowBinaryTreesVert (Fin st.m) roots t_i ↪ V :=
    φ'.toEmbedding.trans (Function.Embedding.subtype _)
  have hL_ge : δ * (n : ℝ) ≤ ((h * 2 ^ t_i : ℕ) : ℝ) := by
    simpa [h] using le_mul_two_pow_stage2TreeDepth hi2 δ
  obtain ⟨u₁, hu₁, u₂, hu₂, hadj_V⟩ := exists_adj_of_disjoint_card_ge hG hd_pos hδ_pos hratio
    (Finset.disjoint_map toV |>.mpr hdisj_LLR)
    (by rw [Finset.card_map, hcard_LL]; exact hL_ge)
    (by rw [Finset.card_map, hcard_LR]; exact hL_ge)
  obtain ⟨z₁, hz₁_LL, rfl⟩ := Finset.mem_map.mp hu₁
  obtain ⟨z₂, hz₂_LR, rfl⟩ := Finset.mem_map.mp hu₂
  obtain ⟨j₁, -, hz₁⟩ := Finset.mem_biUnion.mp hz₁_LL
  obtain ⟨j₂, -, hz₂⟩ := Finset.mem_biUnion.mp hz₂_LR
  exact ⟨roots, φ', idxL j₁, idxR j₂, rL j₁, rR j₂, z₁, z₂, hdeg_roots, hφ'_good,
    fun x ↦ by
      have h1 := DFunLike.congr_fun hφ'_ext x
      change φ' (growBinaryTreesInl st.F roots t_i x) = st.φ x at h1
      rwa [growBinaryTreesInl_apply] at h1,
    fun heq ↦ by have hval : j₁.1 = h + j₂.1 := Fin.mk.inj heq; omega,
    hrLR_ne j₁ j₂, rfl, rfl, hz₁, hz₂, hadj_V⟩

private lemma serpentMergeStep_deg_endpt {V : Type*} [Fintype V] {G : SimpleGraph V}
    {V₁ S₂ : Finset V} {n s₂ k t_i : ℕ} {δ : ℝ}
    (st : SerpentMergeStep G V₁ S₂ n s₂ (k + 2) δ)
    {roots : Finset (Fin st.m)} {p₁ p₂ : Fin (k + 2)} {r₁ r₂ : roots}
    {z₁ z₂ : GrowBinaryTreesVert (Fin st.m) roots t_i}
    (hp₁₂ : p₁ ≠ p₂) (hr₁₂ : r₁ ≠ r₂)
    (hr₁_eq : r₁.1 = (st.paths p₁).getLast (st.ne_nil p₁))
    (hr₂_eq : r₂.1 = (st.paths p₂).getLast (st.ne_nil p₂))
    (hz₁ : z₁ ∈ treeLeavesAt (t := t_i) r₁)
    (hz₂ : z₂ ∈ treeLeavesAt (t := t_i) r₂)
    {p : Fin (k + 2)} (hp_or : p = p₁ ∨ p = p₂) :
    let x₀ := (st.paths p).head (st.ne_nil p)
    (((growBinaryTrees st.F roots t_i).induce
      (keepTwoBranchesFinset r₁ r₂ z₁ z₂ : Set _)).neighborSet
      ⟨Sum.inl x₀, mem_keepTwoBranchesFinset.mpr (Or.inl ⟨x₀, rfl⟩)⟩).ncard ≤ 1 := by
  classical
  intro x₀
  let Keep := keepTwoBranchesFinset r₁ r₂ z₁ z₂
  rw [ncard_neighborSet]
  by_cases hlen1 : (st.paths p).length = 1
  · have hx₀_last : x₀ = (st.paths p).getLast (st.ne_nil p) := by
      dsimp only [x₀]; rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]; congr 1; omega
    have hdeg0 : st.F.degree x₀ = 0 := by
      rw [← ncard_neighborSet]; exact st.deg_singleton_eq_zero p hlen1
    rcases hp_or with rfl | rfl
    · have heq₁ : x₀ = r₁.1 := hx₀_last.trans hr₁_eq.symm
      have hsub₁ : (⟨Sum.inl x₀, mem_keepTwoBranchesFinset.mpr (Or.inl ⟨x₀, rfl⟩)⟩ :
          (Keep : Set (GrowBinaryTreesVert (Fin st.m) roots t_i))) =
          ⟨Sum.inl r₁.1, mem_keepTwoBranchesFinset.mpr (Or.inl ⟨r₁.1, rfl⟩)⟩ :=
        Subtype.ext (congrArg Sum.inl heq₁)
      rw [heq₁] at hdeg0
      rw [hsub₁, degree_induce_keepTwoBranches_inl_left st.F hr₁₂ hz₁ z₂, hdeg0]
      split_ifs <;> omega
    · have heq₂ : x₀ = r₂.1 := hx₀_last.trans hr₂_eq.symm
      have hsub₂ : (⟨Sum.inl x₀, mem_keepTwoBranchesFinset.mpr (Or.inl ⟨x₀, rfl⟩)⟩ :
          (Keep : Set (GrowBinaryTreesVert (Fin st.m) roots t_i))) =
          ⟨Sum.inl r₂.1, mem_keepTwoBranchesFinset.mpr (Or.inl ⟨r₂.1, rfl⟩)⟩ :=
        Subtype.ext (congrArg Sum.inl heq₂)
      rw [heq₂] at hdeg0
      rw [hsub₂, degree_induce_keepTwoBranches_inl_right st.F hr₁₂ z₁ hz₂, hdeg0]
      split_ifs <;> omega
  · have hlen2 : 2 ≤ (st.paths p).length := by
      have := List.length_pos_iff.mpr (st.ne_nil p); omega
    have hne_self : x₀ ≠ (st.paths p).getLast (st.ne_nil p) :=
      head_ne_getLast_of_nodup (st.ne_nil p) (st.nodup p) hlen2
    have hmem_x₀ : x₀ ∈ st.paths p := List.head_mem (st.ne_nil p)
    have hx₀_ne₁ : x₀ ≠ r₁.1 := by
      rcases hp_or with rfl | rfl
      · exact hr₁_eq ▸ hne_self
      · intro heq
        have hm : (st.paths p₁).getLast (st.ne_nil p₁) ∈ st.paths p := by
          rw [← hr₁_eq, ← heq]; exact hmem_x₀
        exact st.disjoint hp₁₂ (List.getLast_mem (st.ne_nil p₁)) hm
    have hx₀_ne₂ : x₀ ≠ r₂.1 := by
      rcases hp_or with rfl | rfl
      · intro heq
        have hm : (st.paths p₂).getLast (st.ne_nil p₂) ∈ st.paths p := by
          rw [← hr₂_eq, ← heq]; exact hmem_x₀
        exact st.disjoint hp₁₂ hm (List.getLast_mem (st.ne_nil p₂))
      · exact hr₂_eq ▸ hne_self
    rw [degree_induce_keepTwoBranches_inl_of_ne st.F r₁ r₂ z₁ z₂ hx₀_ne₁ hx₀_ne₂,
      ← ncard_neighborSet]
    exact st.deg_head_le_one p

private lemma serpentMergeStep_newPaths_props {V : Type*} [Fintype V] {G : SimpleGraph V}
    {V₁ S₂ : Finset V} {n s₂ k t_i m' : ℕ} {δ : ℝ}
    (st : SerpentMergeStep G V₁ S₂ n s₂ (k + 2) δ)
    {roots : Finset (Fin st.m)} {p₁ p₂ : Fin (k + 2)} {q₁ : Fin (k + 1)}
    (hq₁ : p₂.succAbove q₁ = p₁) {r₁ r₂ : roots}
    {z₁ z₂ : GrowBinaryTreesVert (Fin st.m) roots t_i}
    (ev : (keepTwoBranchesFinset r₁ r₂ z₁ z₂ : Set _) ≃ Fin m')
    {M_raw : List (GrowBinaryTreesVert (Fin st.m) roots t_i)}
    (hM_mem : ∀ z, z ∈ M_raw ↔
      (∃ x ∈ st.paths p₁, z = Sum.inl x) ∨ z ∈ branchFinset r₁ z₁ ∨
      (∃ x ∈ st.paths p₂, z = Sum.inl x) ∨ z ∈ branchFinset r₂ z₂)
    {M_fin : List (Fin m')} (hmem_M_fin : ∀ u : Fin m', u ∈ M_fin ↔ (ev.symm u).1 ∈ M_raw)
    (inlFin : Fin st.m ↪ Fin m') (hinlFin_val : ∀ x, (ev.symm (inlFin x)).1 = Sum.inl x) :
    let newPaths : Fin (k + 1) → List (Fin m') := fun q ↦
      if q = q₁ then M_fin else (st.paths (p₂.succAbove q)).map inlFin
    (∀ {qa qb : Fin (k + 1)}, qa ≠ qb → List.Disjoint (newPaths qa) (newPaths qb)) ∧
      (∀ u : Fin m', ∃ q : Fin (k + 1), u ∈ newPaths q) := by
  intro newPaths
  have hdisj_M : ∀ {q : Fin (k + 1)}, q ≠ q₁ →
      List.Disjoint M_fin ((st.paths (p₂.succAbove q)).map inlFin) := fun {q} hne_q u huM huP ↦ by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp huP
    have hraw : Sum.inl x ∈ M_raw := hinlFin_val x ▸ (hmem_M_fin (inlFin x)).mp huM
    have hp_ne₁ : p₂.succAbove q ≠ p₁ := fun heq ↦
      hne_q (Fin.succAbove_right_injective (heq.trans hq₁.symm))
    rcases (hM_mem _).mp hraw with ⟨y, hy, hxy⟩ | hb₁ | ⟨y, hy, hxy⟩ | hb₂
    · exact st.disjoint hp_ne₁ hx (Sum.inl.inj hxy ▸ hy)
    · exact notMem_branchFinset_inl r₁ z₁ x hb₁
    · exact st.disjoint (Fin.succAbove_ne p₂ q) hx (Sum.inl.inj hxy ▸ hy)
    · exact notMem_branchFinset_inl r₂ z₂ x hb₂
  refine ⟨fun {qa qb} hne_ab ↦ ?_, fun u ↦ ?_⟩
  · dsimp only [newPaths]; split_ifs with ha hb
    · exact (hne_ab (ha.trans hb.symm)).elim
    · exact hdisj_M hb
    · exact (hdisj_M ha).symm
    · intro u hua hub
      obtain ⟨x₁, hx₁, rfl⟩ := List.mem_map.mp hua
      obtain ⟨x₂, hx₂, heq⟩ := List.mem_map.mp hub
      exact st.disjoint (Fin.succAbove_right_injective.ne hne_ab) hx₁ (inlFin.injective heq ▸ hx₂)
  · rcases mem_keepTwoBranchesFinset.mp (ev.symm u).2 with ⟨x, hx⟩ | hb₁ | hb₂
    · obtain ⟨p, hp⟩ := st.cover x
      by_cases hp₂ : p = p₂
      · refine ⟨q₁, ?_⟩; simp only [newPaths, ↓reduceIte, hmem_M_fin]
        exact (hM_mem _).mpr (hx ▸ Or.inr (Or.inr (Or.inl ⟨x, hp₂ ▸ hp, rfl⟩)))
      · obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hp₂
        by_cases hqq₁ : q = q₁
        · have hp₁ : p = p₁ := hq.symm.trans (hqq₁ ▸ hq₁)
          refine ⟨q₁, ?_⟩; simp only [newPaths, ↓reduceIte, hmem_M_fin]
          exact (hM_mem _).mpr (hx ▸ Or.inl ⟨x, hp₁ ▸ hp, rfl⟩)
        · refine ⟨q, ?_⟩; simp only [newPaths, hqq₁, ↓reduceIte, hq, List.mem_map]
          exact ⟨x, hp, ev.symm.injective (Subtype.ext ((hinlFin_val x).trans hx.symm))⟩
    · refine ⟨q₁, ?_⟩; simp only [newPaths, ↓reduceIte, hmem_M_fin]
      exact (hM_mem _).mpr (Or.inr (Or.inl hb₁))
    · refine ⟨q₁, ?_⟩; simp only [newPaths, ↓reduceIte, hmem_M_fin]
      exact (hM_mem _).mpr (Or.inr (Or.inr (Or.inr hb₂)))

private lemma serpentMergeStep_pred {V : Type*} [Fintype V] {G : SimpleGraph V} {n d : ℕ}
    {lam δ : ℝ} (hG : G.IsNDLambdaGraph n d lam) (hd_pos : 0 < d) (hδ_pos : 0 < δ)
    (hratio : lam / (d : ℝ) ≤ δ) {V₁ S₂ : Finset V} (hs₂_le : (#S₂ : ℝ) ≤ 48 * δ * (n : ℝ))
    (hexp : (G.induce (V₁ : Set V)).IsVertexExpanding (2 * sStage2 δ n - 2) 5)
    (hs_cap : 76 * δ * (n : ℝ) + 1 ≤ (sStage2 δ n : ℝ))
    {k : ℕ} (hi_le : k + 2 ≤ #S₂)
    (st : SerpentMergeStep G V₁ S₂ n #S₂ (k + 2) δ) :
    Nonempty (SerpentMergeStep G V₁ S₂ n #S₂ (k + 1) δ) := by
  classical
  let G₁ := G.induce (V₁ : Set V)
  let t_i := stage2TreeDepth n (k + 2) δ
  obtain ⟨roots, φ', p₁, p₂, r₁, r₂, z₁, z₂, hdeg_roots, hφ'_good, hφ'_inl,
      hp₁₂, hr₁₂, hr₁_eq, hr₂_eq, hz₁, hz₂, hadj_G₁⟩ :=
    serpentMergeStep_exists_leaf_adj hG hd_pos hδ_pos hratio hs₂_le hexp hs_cap st
  let F' := growBinaryTrees st.F roots t_i
  let Keep := keepTwoBranchesFinset r₁ r₂ z₁ z₂
  let m' := st.m + 2 * t_i
  let ev : (Keep : Set (GrowBinaryTreesVert (Fin st.m) roots t_i)) ≃ Fin m' :=
    Fintype.equivFinOfCardEq ((Fintype.card_coe Keep).trans
      (by simpa [m'] using card_keepTwoBranchesFinset hr₁₂ hz₁ hz₂))
  let F_next : SimpleGraph (Fin m') := (F'.induce (Keep : Set _)).comap ev.symm.toEmbedding
  let isoKeep : F_next ≃g F'.induce (Keep : Set _) :=
    { toEquiv := ev.symm, map_rel_iff' := Iff.rfl }
  let ι_next : F_next ↪g F' :=
    { toFun := fun x ↦ (ev.symm x).1
      inj' := fun _ _ heq ↦ ev.symm.injective (Subtype.ext heq)
      map_rel_iff' := Iff.rfl }
  have hι_leaf : IsSuccessiveLeafExtension ι_next := by
    rw [isSuccessiveLeafExtension_iff]
    have hmap : Finset.univ.map ι_next.toEmbedding = Keep := by
      ext z; simp only [Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (ev.symm x).2, fun hz ↦
        ⟨ev ⟨z, hz⟩, by change (ev.symm (ev ⟨z, hz⟩)).1 = z; rw [ev.symm_apply_apply]⟩⟩
    rw [hmap]; exact canGrowByLeaves_keepTwoBranches st.F roots t_i r₁ r₂ z₁ z₂
  let φ_next : F_next.Copy G₁ := φ'.comp ι_next.toCopy
  have hS₂_next : S₂ ⊆ φ_next.imageFinset.map (Function.Embedding.subtype _) :=
    st.s₂_sub.trans fun v hv ↦ by
      obtain ⟨u, hu_img, rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨x, hx⟩ := Copy.mem_imageFinset.mp hu_img
      have hx_k : Sum.inl x ∈ Keep := mem_keepTwoBranchesFinset.mpr (Or.inl ⟨x, rfl⟩)
      refine Finset.mem_map.mpr ⟨u, Copy.mem_imageFinset.mpr ⟨ev ⟨Sum.inl x, hx_k⟩, ?_⟩, rfl⟩
      change φ' (ev.symm (ev ⟨Sum.inl x, hx_k⟩)).1 = u
      rw [ev.symm_apply_apply, hφ'_inl x, hx]
  obtain ⟨hM_len, hM_nd, hM_ch, hM_mem, hM_ends⟩ := mergedBranchList_props
    (st.ne_nil p₁) (st.ne_nil p₂) (st.nodup p₁) (st.nodup p₂) (st.disjoint hp₁₂)
    hr₁₂ hr₁_eq.symm hr₂_eq.symm hz₁ hz₂ φ' hadj_G₁
    (by simpa [hφ'_inl] using st.isChain p₁) (by simpa [hφ'_inl] using st.isChain p₂)
  let M_raw := mergedBranchList st.F roots t_i (st.paths p₁) (st.paths p₂) r₁ r₂ hz₁ hz₂
  change 2 ≤ M_raw.length at hM_len
  have hM_sub : ∀ z ∈ M_raw, z ∈ Keep := fun z hz ↦ by
    rcases (hM_mem z).mp hz with ⟨x, -, rfl⟩ | hb₁ | ⟨x, -, rfl⟩ | hb₂
    · exact mem_keepTwoBranchesFinset.mpr (Or.inl ⟨x, rfl⟩)
    · exact mem_keepTwoBranchesFinset.mpr (Or.inr (Or.inl hb₁))
    · exact mem_keepTwoBranchesFinset.mpr (Or.inl ⟨x, rfl⟩)
    · exact mem_keepTwoBranchesFinset.mpr (Or.inr (Or.inr hb₂))
  let M_fin : List (Fin m') := M_raw.attach.map fun z ↦ ev ⟨z.1, hM_sub z.1 z.2⟩
  have hM_fin_len : M_fin.length = M_raw.length := by simp [M_fin]
  have hM_fin_ne : M_fin ≠ [] := List.length_pos_iff.mp (by omega)
  have hM_raw_ne : M_raw ≠ [] := List.length_pos_iff.mp (by omega)
  let inlFin : Fin st.m ↪ Fin m' :=
    ⟨fun x ↦ ev ⟨.inl x, mem_keepTwoBranchesFinset.mpr (Or.inl ⟨x, rfl⟩)⟩,
      fun _ _ heq ↦ Sum.inl.inj (Subtype.mk.inj (ev.injective heq))⟩
  have hinlFin_val : ∀ x : Fin st.m, (ev.symm (inlFin x)).1 = Sum.inl x := fun x ↦
    congrArg Subtype.val (ev.symm_apply_apply _)
  obtain ⟨q₁, hq₁⟩ := Fin.exists_succAbove_eq hp₁₂
  let newPaths : Fin (k + 1) → List (Fin m') := fun q ↦
    if q = q₁ then M_fin else (st.paths (p₂.succAbove q)).map inlFin
  have hmem_M_fin : ∀ u : Fin m', u ∈ M_fin ↔ (ev.symm u).1 ∈ M_raw := fun u ↦ by
    simp only [M_fin, List.mem_map, List.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨z, hz, heq⟩ ↦ by subst heq; rw [ev.symm_apply_apply]; exact hz,
      fun hz ↦ ⟨(ev.symm u).1, hz, ev.apply_symm_apply u⟩⟩
  obtain ⟨hnew_disj, hnew_cov⟩ :=
    serpentMergeStep_newPaths_props st hq₁ ev hM_mem hmem_M_fin inlFin hinlFin_val
  have hdeg_endpt : ∀ p : Fin (k + 2), p = p₁ ∨ p = p₂ →
      (F_next.neighborSet (inlFin ((st.paths p).head (st.ne_nil p)))).ncard ≤ 1 := fun p hp_or ↦ by
    rw [ncard_neighborSet, ← isoKeep.degree_eq,
      show isoKeep (inlFin _) = ⟨.inl _, mem_keepTwoBranchesFinset.mpr (Or.inl ⟨_, rfl⟩)⟩
        from ev.symm_apply_apply _, ← ncard_neighborSet]
    exact serpentMergeStep_deg_endpt st hp₁₂ hr₁₂ hr₁_eq hr₂_eq hz₁ hz₂ hp_or
  have hdeg_untouched : ∀ {q : Fin (k + 1)}, q ≠ q₁ → ∀ x ∈ st.paths (p₂.succAbove q),
      (F_next.neighborSet (inlFin x)).ncard = (st.F.neighborSet x).ncard := fun {q} hne_q x hx ↦ by
    have hp_ne₁ : p₂.succAbove q ≠ p₁ := fun heq ↦
      hne_q (Fin.succAbove_right_injective (heq.trans hq₁.symm))
    have hx_ne₁ : x ≠ r₁.1 := fun heq ↦
      st.disjoint hp_ne₁ hx ((heq.trans hr₁_eq) ▸ List.getLast_mem (st.ne_nil p₁))
    have hx_ne₂ : x ≠ r₂.1 := fun heq ↦
      st.disjoint (Fin.succAbove_ne p₂ q) hx ((heq.trans hr₂_eq) ▸ List.getLast_mem (st.ne_nil p₂))
    rw [ncard_neighborSet, ncard_neighborSet, ← isoKeep.degree_eq,
      show isoKeep (inlFin x) = ⟨.inl x, mem_keepTwoBranchesFinset.mpr (Or.inl ⟨x, rfl⟩)⟩
        from ev.symm_apply_apply _,
      degree_induce_keepTwoBranches_inl_of_ne st.F r₁ r₂ z₁ z₂ hx_ne₁ hx_ne₂]
  have hM_fin_head : M_fin.head hM_fin_ne = inlFin ((st.paths p₁).head (st.ne_nil p₁)) := by
    dsimp only [M_fin, inlFin, Function.Embedding.coeFn_mk]; rw [List.head_map, List.head_attach]
    exact congrArg ev (Subtype.ext (hM_ends hM_raw_ne).1)
  have hM_fin_last : M_fin.getLast hM_fin_ne = inlFin ((st.paths p₂).head (st.ne_nil p₂)) := by
    dsimp only [M_fin, inlFin, Function.Embedding.coeFn_mk]
    rw [List.getLast_map, List.getLast_attach]
    exact congrArg ev (Subtype.ext (hM_ends hM_raw_ne).2)
  have hcard_m' : (m' : ℝ) ≤
      (#S₂ : ℝ) + 2 * ((∑ j ∈ Finset.Icc ((k + 1) + 1) #S₂, stage2TreeDepth n j δ : ℕ) : ℝ) := by
    have hIcc_ins : Finset.Icc (k + 2) #S₂ = insert (k + 2) (Finset.Icc (k + 3) #S₂) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [show (k + 1) + 1 = k + 2 by omega, hIcc_ins, Finset.sum_insert (by simp)]
    have hprev := st.card_le; dsimp [m', t_i] at hprev ⊢; push_cast at hprev ⊢; linarith
  refine ⟨{
    m := m', card_le := hcard_m', F := F_next, φ := φ_next
    isGood := hφ'_good.comp_of_isSuccessiveLeafExtension hι_leaf, s₂_sub := hS₂_next
    paths := newPaths
    ne_nil := fun q ↦ by dsimp only [newPaths]; split_ifs; exacts [hM_fin_ne, by simp [st.ne_nil _]]
    nodup := fun q ↦ by
      dsimp only [newPaths]; split_ifs
      · exact (List.nodup_map_iff_inj_on (M_raw.nodup_attach.mpr hM_nd)).mpr fun _ _ _ _ heq ↦
          Subtype.ext (Subtype.mk.inj (ev.injective heq))
      · exact (st.nodup _).map inlFin.injective
    disjoint := hnew_disj
    cover := hnew_cov
    isChain := fun q ↦ by
      dsimp only [newPaths]; split_ifs
      · dsimp only [M_fin]; rw [List.isChain_map]
        have hch_att : M_raw.attach.IsChain (fun a b ↦ G₁.Adj (φ' a.1) (φ' b.1)) := by
          rw [← List.isChain_map (R := fun x y ↦ G₁.Adj (φ' x) (φ' y)) (f := Subtype.val),
            List.map_attach_eq_pmap, List.pmap_eq_map, List.map_id']
          exact hM_ch
        refine hch_att.imp fun {a b} hab ↦ ?_
        change G₁.Adj (φ' (ev.symm (ev _)).1) (φ' (ev.symm (ev _)).1)
        rwa [ev.symm_apply_apply, ev.symm_apply_apply]
      · rw [List.isChain_map]; refine (st.isChain _).imp fun {a b} hab ↦ ?_
        change G₁.Adj (φ' (ev.symm (inlFin a)).1) (φ' (ev.symm (inlFin b)).1)
        rwa [hinlFin_val, hinlFin_val, hφ'_inl, hφ'_inl]
    deg_le_three := fun u ↦ by
      rw [ncard_neighborSet, ← isoKeep.degree_eq u]
      exact degree_induce_keepTwoBranches_le_three
        (fun w ↦ by rw [← ncard_neighborSet]; exact st.deg_le_three w)
        (fun r hr ↦ by rw [← ncard_neighborSet]; exact hdeg_roots r hr) r₁ r₂ z₁ z₂ (ev.symm u)
    deg_head_le_one := fun q ↦ by
      dsimp only [newPaths]; split_ifs with hq
      · rw [hM_fin_head]; exact hdeg_endpt p₁ (Or.inl rfl)
      · rw [List.head_map, hdeg_untouched hq _ (List.head_mem _)]; exact st.deg_head_le_one _
    deg_last_le_one := fun q ↦ by
      dsimp only [newPaths]; split_ifs with hq
      · rw [hM_fin_last]; exact hdeg_endpt p₂ (Or.inr rfl)
      · rw [List.getLast_map, hdeg_untouched hq _ (List.getLast_mem _)]; exact st.deg_last_le_one _
    deg_singleton_eq_zero := fun q hlen1 ↦ by
      dsimp only [newPaths] at hlen1 ⊢; split_ifs at hlen1 ⊢ with hq
      · omega
      · rw [List.length_map] at hlen1
        rw [List.head_map, hdeg_untouched hq _ (List.head_mem _)]
        exact st.deg_singleton_eq_zero _ hlen1
  }⟩

/-- In an $(n, d, \lambda)$-graph on a finite vertex type with $0 < \delta \le 1/1000$,
`crownDegreeThresholdFor δ ≤ d`, and $\lambda / d \le \delta$, for pairwise disjoint subsets
$S_1, S_2, S_3 \subseteq V$ with $|S_1|, |S_2| \le 48 \delta n$ and at least $12 \delta d$
neighbors of every vertex in each of $S_2$ and $S_3$, there exist $\ell_1 \ge 1$ with
$\ell_1 + 1 \le 68 \delta n$, a spine copy
$\varphi_{\mathrm{spine}} : P_{\ell_1 + 1} \hookrightarrow G[V \setminus S_1]$ covering $S_2$, and
a spanning subgraph $F_1$ on $\mathrm{Fin}\;(\ell_1 + 1)$ of maximum degree at most $3$ (and degree
at most $1$ at $0$ and $\mathrm{last}\;\ell_1$) whose copy $\varphi_1$ agrees vertex-wise with
$\varphi_{\mathrm{spine}}$ and is $(2 \cdot \mathrm{sStage2}\;\delta\;n - 2, 3)$-good. -/
theorem exists_stage2_serpent {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n d : ℕ} {lam δ : ℝ} (hG : G.IsNDLambdaGraph n d lam)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 1000) (hd : crownDegreeThresholdFor δ ≤ d)
    (hratio : lam / (d : ℝ) ≤ δ) {S₁ S₂ S₃ : Finset V}
    (hdisj₁₂ : Disjoint S₁ S₂) (hdisj₁₃ : Disjoint S₁ S₃) (hdisj₂₃ : Disjoint S₂ S₃)
    (hS₁ : (#S₁ : ℝ) ≤ 48 * δ * (n : ℝ)) (hS₂ : (#S₂ : ℝ) ≤ 48 * δ * (n : ℝ))
    (hS₂_deg : ∀ v : V, 12 * δ * (d : ℝ) ≤ (#(G.inclusiveNeighborsIn {v} S₂) : ℝ))
    (hS₃_deg : ∀ v : V, 12 * δ * (d : ℝ) ≤ (#(G.inclusiveNeighborsIn {v} S₃) : ℝ)) :
    ∃ (ℓ₁ : ℕ) (F₁ : SimpleGraph (Fin (ℓ₁ + 1)))
      (φ_spine : (pathGraph (ℓ₁ + 1)).Copy (G.induce ((Finset.univ \ S₁ : Finset V) : Set V)))
      (φ₁ : F₁.Copy (G.induce ((Finset.univ \ S₁ : Finset V) : Set V))),
      1 ≤ ℓ₁ ∧ ((ℓ₁ + 1 : ℕ) : ℝ) ≤ 68 * δ * (n : ℝ) ∧
      φ₁.IsGood (2 * sStage2 δ n - 2) 3 ∧
      (∀ i : Fin (ℓ₁ + 1), φ₁ i = φ_spine i) ∧
      S₂ ⊆ φ_spine.imageFinset.map (Function.Embedding.subtype _) ∧
      (∀ i : Fin (ℓ₁ + 1), (F₁.neighborSet i).ncard ≤ 3) ∧
      (F₁.neighborSet 0).ncard ≤ 1 ∧
      (F₁.neighborSet (Fin.last ℓ₁)).ncard ≤ 1 := by
  obtain ⟨-, hd_pos, hδd, -, -, hs_cap⟩ := threshold_estimates hG hδ_pos hδ_le hd
  set V₁ : Finset V := Finset.univ \ S₁
  set G₁ := G.induce (V₁ : Set V)
  set s₂ := #S₂
  have hs₂_ge : 2 ≤ s₂ := by
    obtain ⟨v₀⟩ := hG.nonempty
    have hsub : G.inclusiveNeighborsIn {v₀} S₂ ⊆ S₂ :=
      fun _ hw ↦ (mem_inclusiveNeighborsIn.mp hw).1
    have hcard : (#(G.inclusiveNeighborsIn {v₀} S₂) : ℝ) ≤ (s₂ : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    have h12000 : (12000 : ℝ) ≤ (s₂ : ℝ) := by linarith [hS₂_deg v₀]
    exact_mod_cast (by linarith : (2 : ℝ) ≤ (s₂ : ℝ))
  have hexp : G₁.IsVertexExpanding (2 * sStage2 δ n - 2) 5 :=
    isVertexExpanding_sStage2 hG hd_pos hδ_pos hδ_le hratio hdisj₁₃ hS₁ hS₃_deg
  have hS₂V₁ : S₂ ⊆ V₁ := Finset.subset_sdiff.mpr ⟨Finset.subset_univ S₂, hdisj₁₂.symm⟩
  let φ₀ := stage2InitialCopy G hS₂V₁
  have hφ₀_good : φ₀.IsGood (2 * sStage2 δ n - 2) 3 :=
    isGood_stage2InitialCopy_sStage2 hG hd_pos hδ_pos hδ_le hratio hdisj₁₂ hdisj₁₃ hdisj₂₃
      hS₁ hS₂ hS₃_deg
  let ev₀ : Fin s₂ ≃ (S₂ : Set V) := (Fintype.equivFinOfCardEq (Fintype.card_coe S₂)).symm
  let iso₀ : (⊥ : SimpleGraph (Fin s₂)) ≃g (⊥ : SimpleGraph (S₂ : Set V)) :=
    { toEquiv := ev₀, map_rel_iff' := Iff.rfl }
  have hinit : Nonempty (SerpentMergeStep G V₁ S₂ n s₂ s₂ δ) := ⟨{
    m := s₂
    card_le := by rw [Finset.Icc_eq_empty (by omega)]; simp
    F := ⊥
    φ := φ₀.comp iso₀.toCopy
    isGood := (Copy.isGood_comp_iso_iff φ₀ iso₀).mpr hφ₀_good
    s₂_sub := by rw [Copy.imageFinset_comp_iso, map_subtype_imageFinset_stage2InitialCopy]
    paths := fun p ↦ [p]
    ne_nil := fun _ ↦ by simp
    nodup := fun _ ↦ List.nodup_singleton _
    disjoint := fun hne _ ha hb ↦ hne ((List.mem_singleton.mp ha).symm.trans
      (List.mem_singleton.mp hb))
    cover := fun x ↦ ⟨x, List.mem_singleton_self x⟩
    isChain := fun _ ↦ List.IsChain.singleton _
    deg_le_three := fun _ ↦ by simp
    deg_head_le_one := fun _ ↦ by simp
    deg_last_le_one := fun _ ↦ by simp
    deg_singleton_eq_zero := fun _ _ ↦ by simp
  }⟩
  have hdesc : ∀ r : ℕ, r ≤ s₂ - 1 → Nonempty (SerpentMergeStep G V₁ S₂ n s₂ (s₂ - r) δ) := by
    intro r hr; induction r with
    | zero => simpa using hinit
    | succ r ih =>
      obtain ⟨st⟩ := ih (by omega)
      rw [show s₂ - r = (s₂ - (r + 2)) + 2 by omega] at st
      rw [show s₂ - (r + 1) = (s₂ - (r + 2)) + 1 by omega]
      exact serpentMergeStep_pred hG hd_pos hδ_pos hratio hS₂ hexp hs_cap (by omega) st
  obtain ⟨st₁⟩ := by
    have h := hdesc (s₂ - 1) le_rfl
    rwa [show s₂ - (s₂ - 1) = 1 by omega] at h
  have hm_ge : 2 ≤ st₁.m := by
    have hcard := Finset.card_le_card st₁.s₂_sub
    rw [Finset.card_map, Copy.card_imageFinset, Fintype.card_fin] at hcard
    exact hs₂_ge.trans hcard
  set ℓ₁ := st₁.m - 1
  have hℓ₁_ge : 1 ≤ ℓ₁ := by omega
  have hℓ₁_add : ℓ₁ + 1 = st₁.m := by omega
  let L := st₁.paths 0
  have hL_ne : L ≠ [] := st₁.ne_nil 0
  have hL_nodup : L.Nodup := st₁.nodup 0
  have hL_mem : ∀ x : Fin st₁.m, x ∈ L := fun x ↦ by
    obtain ⟨p, hp⟩ := st₁.cover x; rwa [Fin.eq_zero p] at hp
  have hL_len : L.length = ℓ₁ + 1 := by
    have huniv : L.toFinset = Finset.univ := by ext x; simp [hL_mem x]
    rw [← List.toFinset_card_of_nodup hL_nodup, huniv, Finset.card_univ, Fintype.card_fin, hℓ₁_add]
  let f : Fin (ℓ₁ + 1) → Fin st₁.m := fun j ↦ L[j.1]'(by omega)
  have hf_inj : Injective f := fun _ _ heq ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp heq)
  let ev₁ : Fin (ℓ₁ + 1) ≃ Fin st₁.m :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, by simp [hℓ₁_add]⟩)
  let F₁ : SimpleGraph (Fin (ℓ₁ + 1)) := st₁.F.comap ev₁.toEmbedding
  let iso₁ : F₁ ≃g st₁.F := { toEquiv := ev₁, map_rel_iff' := Iff.rfl }
  let φ₁ : F₁.Copy G₁ := st₁.φ.comp iso₁.toCopy
  have hchain_elem := List.isChain_iff_getElem.mp (st₁.isChain 0)
  let φ_spine : (pathGraph (ℓ₁ + 1)).Copy G₁ :=
    { toHom :=
        { toFun := fun j ↦ st₁.φ (ev₁ j)
          map_rel' := fun {a b} hadj ↦ by
            have hev_eq : ∀ j : Fin (ℓ₁ + 1), ev₁ j = f j := fun _ ↦ rfl
            rw [hev_eq a, hev_eq b]
            rcases pathGraph_adj.mp hadj with hab | hba
            · have hk : a.1 + 1 < (st₁.paths 0).length := by change a.1 + 1 < L.length; omega
              have hstep := hchain_elem a.1 hk
              have hb_eq : f b = (st₁.paths 0)[a.1 + 1]'hk := by
                dsimp [f, L]; congr 1; exact hab.symm
              rwa [hb_eq]
            · have hk : b.1 + 1 < (st₁.paths 0).length := by change b.1 + 1 < L.length; omega
              have hstep := hchain_elem b.1 hk
              have ha_eq : f a = (st₁.paths 0)[b.1 + 1]'hk := by
                dsimp [f, L]; congr 1; exact hba.symm
              rw [ha_eq]; exact hstep.symm }
      injective' := st₁.φ.injective.comp ev₁.injective }
  have hφ_eq : ∀ j : Fin (ℓ₁ + 1), φ₁ j = φ_spine j := fun _ ↦ rfl
  have himg_eq : φ_spine.imageFinset = st₁.φ.imageFinset := by
    have heq : φ_spine.imageFinset = φ₁.imageFinset := by ext u; simp [Copy.mem_imageFinset, hφ_eq]
    rw [heq]; exact Copy.imageFinset_comp_iso st₁.φ iso₁
  have hncard_iso : ∀ j : Fin (ℓ₁ + 1),
      (F₁.neighborSet j).ncard = (st₁.F.neighborSet (ev₁ j)).ncard := fun j ↦ by
    classical rw [ncard_neighborSet, ncard_neighborSet, ← iso₁.degree_eq j]; rfl
  have hev_zero : ev₁ 0 = L.head hL_ne := (List.head_eq_getElem_zero hL_ne).symm
  have hev_last : ev₁ (Fin.last ℓ₁) = L.getLast hL_ne := by
    change L[ℓ₁]'(by omega) = L.getLast hL_ne
    rw [List.getLast_eq_getElem hL_ne]; congr 1; omega
  have h68 : ((ℓ₁ + 1 : ℕ) : ℝ) ≤ 68 * δ * (n : ℝ) := by
    rw [hℓ₁_add]; exact st₁.card_le.trans (add_two_mul_sum_binaryTreeDepth_le hδ_pos.le hS₂)
  exact ⟨ℓ₁, F₁, φ_spine, φ₁, hℓ₁_ge, h68,
    (Copy.isGood_comp_iso_iff st₁.φ iso₁).mpr st₁.isGood, hφ_eq, himg_eq ▸ st₁.s₂_sub,
    fun j ↦ (hncard_iso j).trans_le (st₁.deg_le_three (ev₁ j)),
    (hncard_iso 0).trans_le (hev_zero ▸ st₁.deg_head_le_one 0),
    (hncard_iso (Fin.last ℓ₁)).trans_le (hev_last ▸ st₁.deg_last_le_one 0)⟩

/-! ### 3. Extending the Serpent Path into a Double Broom -/

/-- In an $(n, d, \lambda)$-graph on a finite vertex type with $0 < \delta \le 1/1000$,
`crownDegreeThresholdFor δ ≤ d`, and $\lambda / d \le \delta$, for pairwise disjoint subsets
$S_1, S_2, S_3 \subseteq V$ with $|S_1|, |S_2| \le 48 \delta n$ and at least $12 \delta d$
neighbors of every vertex in each of $S_2$ and $S_3$, there exist $\ell_1 \ge 1$ with
$\ell_1 + 1 \le 68 \delta n$ and a copy $T_1$ of `doubleBroomGraph ℓ₁ (stage2TreeDepth n 2 δ)` in
$G[V \setminus S_1]$ on at most $76 \delta n$ vertices whose spine `Sum.inl` covers $S_2$. -/
theorem exists_stage3_doubleBroom {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n d : ℕ} {lam δ : ℝ} (hG : G.IsNDLambdaGraph n d lam)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 1000) (hd : crownDegreeThresholdFor δ ≤ d)
    (hratio : lam / (d : ℝ) ≤ δ) {S₁ S₂ S₃ : Finset V}
    (hdisj₁₂ : Disjoint S₁ S₂) (hdisj₁₃ : Disjoint S₁ S₃) (hdisj₂₃ : Disjoint S₂ S₃)
    (hS₁ : (#S₁ : ℝ) ≤ 48 * δ * (n : ℝ)) (hS₂ : (#S₂ : ℝ) ≤ 48 * δ * (n : ℝ))
    (hS₂_deg : ∀ v : V, 12 * δ * (d : ℝ) ≤ (#(G.inclusiveNeighborsIn {v} S₂) : ℝ))
    (hS₃_deg : ∀ v : V, 12 * δ * (d : ℝ) ≤ (#(G.inclusiveNeighborsIn {v} S₃) : ℝ)) :
    ∃ (ℓ₁ : ℕ)
      (T₁ : (doubleBroomGraph ℓ₁ (stage2TreeDepth n 2 δ)).Copy
        (G.induce ((Finset.univ \ S₁ : Finset V) : Set V))),
      1 ≤ ℓ₁ ∧ ((ℓ₁ + 1 : ℕ) : ℝ) ≤ 68 * δ * (n : ℝ) ∧
      (#T₁.imageFinset : ℝ) ≤ 76 * δ * (n : ℝ) ∧
      ∀ x ∈ S₂, ∃ i : Fin (ℓ₁ + 1), (T₁ (Sum.inl i) : V) = x := by
  classical
  let V₁ : Finset V := Finset.univ \ S₁
  let G₁ := G.induce (V₁ : Set V)
  let t := stage2TreeDepth n 2 δ
  obtain ⟨-, hd_pos, -, -, -, hs_cap⟩ := threshold_estimates hG hδ_pos hδ_le hd
  obtain ⟨ℓ₁, F₁, φ_spine, φ₁, hℓ₁_ge, h68, hφ₁_good, hφ_eq, hS₂_sub, hdeg₃, hd₀, hd_last⟩ :=
    exists_stage2_serpent hG hδ_pos hδ_le hd hratio hdisj₁₂ hdisj₁₃ hdisj₂₃
      hS₁ hS₂ hS₂_deg hS₃_deg
  let ends : Finset (Fin (ℓ₁ + 1)) := {0, Fin.last ℓ₁}
  have hne_ends : (0 : Fin (ℓ₁ + 1)) ≠ Fin.last ℓ₁ := by simp [Fin.ext_iff]; omega
  have hcard_raw : ((Fintype.card (GrowBinaryTreesVert (Fin (ℓ₁ + 1)) ends t) : ℕ) : ℝ) ≤
      76 * δ * (n : ℝ) := by
    rw [card_growBinaryTreesVert, Fintype.card_fin, Finset.card_pair hne_ends]
    have h4 := two_pow_stage2TreeDepth_two_sub_two_le n hδ_pos.le
    change ((ℓ₁ + 1 + 2 * (2 ^ (t + 1) - 2) : ℕ) : ℝ) ≤ 76 * δ * (n : ℝ)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; linarith
  have hcard_s : Fintype.card (GrowBinaryTreesVert (Fin (ℓ₁ + 1)) ends t) ≤ sStage2 δ n :=
    Nat.cast_le.mp (by linarith :
      ((Fintype.card (GrowBinaryTreesVert (Fin (ℓ₁ + 1)) ends t) : ℕ) : ℝ) ≤ (sStage2 δ n : ℝ))
  have hdeg_grow : ∀ z : GrowBinaryTreesVert (Fin (ℓ₁ + 1)) ends t,
      (growBinaryTrees F₁ ends t).degree z ≤ 3 := by
    refine degree_growBinaryTrees_le_three
      (fun j ↦ by rw [← ncard_neighborSet]; exact hdeg₃ j) (fun r hr ↦ ?_)
    rw [← ncard_neighborSet]
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact hd₀
    · rw [Finset.mem_singleton.mp hr']; exact hd_last
  have hexp : G₁.IsVertexExpanding (2 * sStage2 δ n - 2) ((3 : ℕ) + 2) := by
    norm_num; exact isVertexExpanding_sStage2 hG hd_pos hδ_pos hδ_le hratio hdisj₁₃ hS₁ hS₃_deg
  obtain ⟨ψ, -, hψ_ext⟩ :=
    (isSuccessiveLeafExtension_growBinaryTreesInl F₁ ends t).exists_isGood_copy
      hcard_s hdeg_grow hexp hφ₁_good
  have hagree : ∀ i : Fin (ℓ₁ + 1), ψ (Sum.inl i) = φ_spine i := fun i ↦ by
    have h1 := DFunLike.congr_fun hψ_ext i
    change ψ (growBinaryTreesInl F₁ ends t i) = φ₁ i at h1
    rw [growBinaryTreesInl_apply] at h1; exact h1.trans (hφ_eq i)
  let T₁ := doubleBroomCopyOfBaseCopy φ_spine ψ hagree
  refine ⟨ℓ₁, T₁, hℓ₁_ge, h68, ?_, fun x hx ↦ ?_⟩
  · rw [Copy.card_imageFinset]; exact hcard_raw
  · obtain ⟨u, hu_img, rfl⟩ := Finset.mem_map.mp (hS₂_sub hx)
    obtain ⟨i, rfl⟩ := Copy.mem_imageFinset.mp hu_img
    exact ⟨i, (congrArg Subtype.val (doubleBroomCopyOfBaseCopy_apply φ_spine ψ hagree _)).trans
      (congrArg Subtype.val (hagree i))⟩

end Stage2And3

/-! ### 4. Stages 4–6: Second Double Broom, Cycle Construction, and Crown Completion -/

section Stages4To6

private lemma exists_stage4_doubleBroom {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n d : ℕ} {lam δ : ℝ} (hG : G.IsNDLambdaGraph n d lam)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 1000) (hd : crownDegreeThresholdFor δ ≤ d)
    (hratio : lam / (d : ℝ) ≤ δ) {U : Finset V} (hU : (n : ℝ) - 124 * δ * (n : ℝ) ≤ (#U : ℝ))
    {ℓ₂ : ℕ}
    (hL_upper : (ℓ₂ : ℝ) + 4 * ((2 : ℝ) ^ stage2TreeDepth n 2 δ) ≤
      (1 - 492 * δ + 8 * δ) * (n : ℝ) + 4) :
    ∃ (U₀ : Finset V)
      (_ : (doubleBroomGraph ℓ₂ (stage2TreeDepth n 2 δ)).Copy (G.induce (U₀ : Set V))),
      U₀ ⊆ U := by
  classical
  obtain ⟨-, hd_pos, -, hδn, -, -⟩ := threshold_estimates hG hδ_pos hδ_le hd
  have hU_half : (n : ℝ) / 2 ≤ (#U : ℝ) := by
    have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith
  obtain ⟨U₀, hU₀_sub, hU₀_card, hU₀_exp⟩ :=
    exists_expanding_subset hG hd_pos hδ_pos (by linarith) hratio hU_half
  have hU₀_ne_real : (0 : ℝ) < (#U₀ : ℝ) := by
    have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith
  have : Nonempty (U₀ : Set V) :=
    ⟨⟨(Finset.card_pos.mp (Nat.cast_pos.mp hU₀_ne_real)).choose,
      (Finset.card_pos.mp (Nat.cast_pos.mp hU₀_ne_real)).choose_spec⟩⟩
  set m := Nat.floor (δ * (n : ℝ))
  have hm_pos : 0 < m := Nat.floor_pos.mpr (by linarith)
  have hm_le : (m : ℝ) ≤ δ * (n : ℝ) := Nat.floor_le (by positivity)
  have hδn_lt_m : δ * (n : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  set t := stage2TreeDepth n 2 δ
  set M := Fintype.card (DoubleBroomVert ℓ₂ t)
  have hM_le : (M : ℝ) ≤ (ℓ₂ : ℝ) + 4 * ((2 : ℝ) ^ t) := by
    exact_mod_cast card_doubleBroomVert_le ℓ₂ t
  have hexp₁ : ∀ X : Finset (U₀ : Set V), 0 < #X → #X ≤ m →
      3 * #X + 1 ≤ #((G.induce (U₀ : Set V)).externalNeighbors X) := by
    intro X hX_pos hXm
    let X' : Finset V := X.map (Function.Embedding.subtype _)
    have hX'U₀ : X' ⊆ U₀ := fun _ hv ↦ let ⟨u, _, heq⟩ := Finset.mem_map.mp hv; heq ▸ u.2
    have hX'_card : #X' = #X := Finset.card_map _
    have hX'_le : (#X' : ℝ) ≤ δ * (n : ℝ) :=
      (Nat.cast_le.mpr (hX'_card.trans_le hXm)).trans hm_le
    have hbound := hU₀_exp X' hX'U₀ hX'_le
    rw [← card_externalNeighbors_induce G U₀ X] at hbound
    have hcoef : (3 : ℝ) + 1 ≤ (1 - 6 * δ) / (4 * δ) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hX_one : (1 : ℝ) ≤ (#X : ℝ) := by exact_mod_cast hX_pos
    have hreal : (3 : ℝ) * (#X : ℝ) + 1 ≤
        (#((G.induce (U₀ : Set V)).externalNeighbors X) : ℝ) := by
      rw [hX'_card] at hbound; nlinarith
    exact_mod_cast hreal
  have hexp₂ : ∀ X : Finset (U₀ : Set V), m < #X → #X ≤ 2 * m →
      3 * #X + M ≤ #((G.induce (U₀ : Set V)).externalNeighbors X) := by
    intro X hXm hX2m
    let X' : Finset V := X.map (Function.Embedding.subtype _)
    have hX'U₀ : X' ⊆ U₀ := fun _ hv ↦ let ⟨u, _, heq⟩ := Finset.mem_map.mp hv; heq ▸ u.2
    have hX'_card : #X' = #X := Finset.card_map _
    have hX'_ge : δ * (n : ℝ) ≤ (#X' : ℝ) := by
      have hreal : (m : ℝ) + 1 ≤ (#X' : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ #X')
      linarith
    have hgt := card_externalNeighborsIn_gt hG hd_pos hδ_pos hratio hX'U₀ hX'_ge
    rw [← card_externalNeighbors_induce G U₀ X] at hgt
    have hX_le2 : (#X : ℝ) ≤ 2 * δ * (n : ℝ) := by
      have : (#X : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hX2m
      linarith
    have h3XM : (3 : ℝ) * (#X : ℝ) + (M : ℝ) ≤ (#U₀ : ℝ) - (#X' : ℝ) - δ * (n : ℝ) := by
      rw [hX'_card]
      have hδn_nn : 0 ≤ δ * (n : ℝ) := by positivity
      have h144 : 128 * δ * (n : ℝ) + 8 * δ * (n : ℝ) + 8 * δ * (n : ℝ) ≤ 492 * δ * (n : ℝ) := by
        linarith
      linarith
    have hreal_lt : ((3 * #X + M : ℕ) : ℝ) <
        (#((G.induce (U₀ : Set V)).externalNeighbors X) : ℝ) := by
      push_cast; exact h3XM.trans_lt hgt
    exact (Nat.cast_lt.mp hreal_lt).le
  obtain ⟨T₂⟩ := nonempty_copy_of_isTree_of_bcps_expansion hm_pos hexp₁ hexp₂
    (isTree_doubleBroomGraph ℓ₂ t) rfl (degree_doubleBroomGraph_le_three ℓ₂ t)
  exact ⟨U₀, T₂, hU₀_sub⟩

private lemma isCycle_append_two_disjoint_paths {V : Type*} {G : SimpleGraph V}
    {u₁ u₂ v₁ v₂ : V} (hu : u₁ ≠ u₂) (Q₁ : G.Walk u₁ u₂) (Q₂ : G.Walk v₂ v₁)
    (hQ₁_path : Q₁.IsPath) (hQ₂_path : Q₂.IsPath) (hQ₁_pos : 1 ≤ Q₁.length)
    (hQ₂_pos : 1 ≤ Q₂.length) (hdisj : ∀ x ∈ Q₁.support, ∀ y ∈ Q₂.support, x ≠ y)
    (hadj₂ : G.Adj u₂ v₂) (hadj₁ : G.Adj u₁ v₁) :
    let c := Q₁.append (Walk.cons hadj₂ (Q₂.append (Walk.cons hadj₁.symm Walk.nil)))
    c.IsCycle ∧ c.length = Q₁.length + Q₂.length + 2 ∧
      ∀ w ∈ c.support, w ∈ Q₁.support ∨ w ∈ Q₂.support := by
  let W_tail : G.Walk u₂ u₁ := Walk.cons hadj₂ (Q₂.append (Walk.cons hadj₁.symm Walk.nil))
  have hW_tail_path : W_tail.IsPath := by
    change (Walk.cons hadj₂ (Q₂.append (Walk.cons hadj₁.symm Walk.nil))).IsPath
    rw [Walk.isPath_def, Walk.support_cons, Walk.support_append, Walk.support_cons,
      Walk.support_nil, List.tail_cons, List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, ?_⟩
    · rcases List.mem_append.mp hmem with hq | hsing
      · exact hdisj u₂ Q₁.end_mem_support u₂ hq rfl
      · exact hu (List.mem_singleton.mp hsing).symm
    · rw [List.nodup_append]
      refine ⟨hQ₂_path.support_nodup, List.nodup_singleton _, fun v hv _ hsing heq ↦ ?_⟩
      rw [List.mem_singleton] at hsing; subst hsing; subst heq
      exact hdisj v Q₁.start_mem_support v hv rfl
  let c : G.Walk u₁ u₁ := Q₁.append W_tail
  have hc_len : c.length = Q₁.length + Q₂.length + 2 := by
    dsimp only [c, W_tail]
    rw [Walk.length_append, Walk.length_cons, Walk.length_append, Walk.length_cons, Walk.length_nil]
    omega
  have hc_path_tail : c.tail.IsPath := by
    have hc_ne : ¬ c.Nil := fun hnil ↦ by
      have h0 : c.length = 0 := Walk.length_eq_zero_iff.mpr hnil; omega
    have hc_supp : c.support = u₁ :: c.tail.support := (c.cons_support_tail hc_ne).symm
    have hQ₁_supp : Q₁.support = u₁ :: Q₁.support.tail := by
      conv_lhs => rw [← List.cons_head_tail (Walk.support_ne_nil Q₁), Walk.head_support]
    have happ : c.support = Q₁.support ++ W_tail.support.tail := Walk.support_append Q₁ W_tail
    rw [hc_supp, hQ₁_supp, List.cons_append, List.cons.injEq] at happ
    rw [Walk.isPath_def, happ.2, List.nodup_append]
    refine ⟨hQ₁_path.support_nodup.tail, hW_tail_path.support_nodup.tail, fun v hv₁ _ hv₂ heq ↦ ?_⟩
    subst heq
    have hv_tail : v ∈ (Walk.cons hadj₂ (Q₂.append (Walk.cons hadj₁.symm Walk.nil))).support.tail :=
      hv₂
    rw [Walk.support_cons, List.tail_cons, Walk.support_append, Walk.support_cons,
      Walk.support_nil, List.tail_cons, List.mem_append, List.mem_singleton] at hv_tail
    rcases hv_tail with hv_Q₂ | rfl
    · exact hdisj v (List.mem_of_mem_tail hv₁) v hv_Q₂ rfl
    · have hnd := hQ₁_path.support_nodup
      rw [hQ₁_supp, List.nodup_cons] at hnd
      exact hnd.1 hv₁
  refine ⟨Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨hc_path_tail, by change 3 ≤ c.length; omega⟩, hc_len, fun w hw ↦ ?_⟩
  rcases (Walk.mem_support_append_iff Q₁ W_tail).mp hw with hq₁ | hwt
  · exact Or.inl hq₁
  · dsimp only [W_tail] at hwt
    rw [Walk.support_cons, List.mem_cons] at hwt
    rcases hwt with rfl | hwt'
    · exact Or.inl Q₁.end_mem_support
    · rcases (Walk.mem_support_append_iff _ _).mp hwt' with hq₂ | hlast
      · exact Or.inr hq₂
      · rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hlast
        rcases hlast with rfl | rfl
        · exact Or.inr Q₂.end_mem_support
        · exact Or.inl Q₁.start_mem_support

private lemma exists_cycle_of_stage3_stage4 {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n d : ℕ} {lam δ : ℝ} (hG : G.IsNDLambdaGraph n d lam)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 1000) (hd : crownDegreeThresholdFor δ ≤ d)
    (hratio : lam / (d : ℝ) ≤ δ) {S₁ S₂ S₃ : Finset V}
    (hdisj₁₂ : Disjoint S₁ S₂) (hdisj₁₃ : Disjoint S₁ S₃) (hdisj₂₃ : Disjoint S₂ S₃)
    (hS₁ : (#S₁ : ℝ) ≤ 48 * δ * (n : ℝ)) (hS₂ : (#S₂ : ℝ) ≤ 48 * δ * (n : ℝ))
    (hS₂_deg : ∀ v : V, 12 * δ * (d : ℝ) ≤ (#(G.inclusiveNeighborsIn {v} S₂) : ℝ))
    (hS₃_deg : ∀ v : V, 12 * δ * (d : ℝ) ≤ (#(G.inclusiveNeighborsIn {v} S₃) : ℝ))
    {L : ℕ} (hL_lower : (n : ℝ) / 2 ≤ (L : ℝ))
    (hL_upper : (L : ℝ) ≤ (1 - 492 * δ) * (n : ℝ) + 2) :
    ∃ (v₀ : V) (c : G.Walk v₀ v₀),
      c.IsCycle ∧ c.length = L ∧
      (∀ x ∈ S₁, x ∉ c.support) ∧ (∀ x ∈ S₂, x ∈ c.support) := by
  classical
  obtain ⟨-, hd_pos, -, hδn, hn_big, -⟩ := threshold_estimates hG hδ_pos hδ_le hd
  set V₁ : Finset V := Finset.univ \ S₁
  set t := stage2TreeDepth n 2 δ
  obtain ⟨ℓ₁, T₁, hℓ₁_ge, h68, hT₁_card, hS₂_cov⟩ :=
    exists_stage3_doubleBroom hG hδ_pos hδ_le hd hratio hdisj₁₂ hdisj₁₃ hdisj₂₃
      hS₁ hS₂ hS₂_deg hS₃_deg
  let T₁_verts : Finset V := T₁.imageFinset.map (Function.Embedding.subtype _)
  let U : Finset V := V₁ \ T₁_verts
  have hU_sub : U ⊆ V₁ := Finset.sdiff_subset
  have hU_disj : Disjoint U T₁_verts := Finset.sdiff_disjoint
  have hV₁_card : (#V₁ : ℝ) + (#S₁ : ℝ) = (n : ℝ) := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S₁)).trans
      (Finset.card_univ.trans hG.card_eq)
  have hU_card : (n : ℝ) - 124 * δ * (n : ℝ) ≤ (#U : ℝ) := by
    have hs : #V₁ ≤ #U + #T₁_verts := by
      have h1 := Finset.card_sdiff_add_card_inter V₁ T₁_verts
      have h2 : #(V₁ ∩ T₁_verts) ≤ #T₁_verts := Finset.card_le_card Finset.inter_subset_right
      change #U + #(V₁ ∩ T₁_verts) = #V₁ at h1
      omega
    have hT₁_V : (#T₁_verts : ℝ) ≤ 76 * δ * (n : ℝ) := by simpa [T₁_verts] using hT₁_card
    have hs_R : (#V₁ : ℝ) ≤ (#U : ℝ) + (#T₁_verts : ℝ) := by exact_mod_cast hs
    linarith
  have h2t_le : ((2 ^ t : ℕ) : ℝ) ≤ 2 * δ * (n : ℝ) + 1 := by
    have h4 := two_pow_stage2TreeDepth_two_sub_two_le n hδ_pos.le
    have hge : 2 ≤ 2 ^ (t + 1) := by
      simpa using Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ t + 1 by omega)
    rw [Nat.cast_sub hge] at h4
    have hpow : (2 : ℝ) ^ (t + 1) = 2 * (2 : ℝ) ^ t := by ring
    push_cast at h4 ⊢; linarith
  have ht_le : (t : ℝ) ≤ 2 * δ * (n : ℝ) + 1 :=
    (Nat.cast_le.mpr t.lt_two_pow_self.le).trans (by simpa using h2t_le)
  have hℓ₁_4t_le : (ℓ₁ : ℝ) + 4 * (t : ℝ) + 2 < (L : ℝ) := by
    have h68' : (ℓ₁ : ℝ) + 1 ≤ 68 * δ * (n : ℝ) := by exact_mod_cast h68
    have hδn_le : δ * (n : ℝ) ≤ (n : ℝ) / 1000 := by
      have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith
    linarith
  have hℓ₁_4t_nat : ℓ₁ + 4 * t + 2 < L := by exact_mod_cast hℓ₁_4t_le
  set ℓ₂ := L - ℓ₁ - 4 * t - 2
  have hℓ₂_pos : 1 ≤ ℓ₂ := by omega
  have hL_eq : L = ℓ₁ + ℓ₂ + 4 * t + 2 := by omega
  have hℓ₂_upper : (ℓ₂ : ℝ) + 4 * ((2 : ℝ) ^ t) ≤ (1 - 492 * δ + 8 * δ) * (n : ℝ) + 4 := by
    have hL_eq_R : (L : ℝ) = (ℓ₁ : ℝ) + (ℓ₂ : ℝ) + 4 * (t : ℝ) + 2 := by exact_mod_cast hL_eq
    have h2t_R : ((2 : ℝ) ^ t) = ((2 ^ t : ℕ) : ℝ) := by norm_cast
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have hℓ₁_one : (1 : ℝ) ≤ (ℓ₁ : ℝ) := by exact_mod_cast hℓ₁_ge
    linarith
  obtain ⟨U₀, T₂, hU₀_sub⟩ :=
    exists_stage4_doubleBroom hG hδ_pos hδ_le hd hratio hU_card hℓ₂_upper
  let T₁V : (doubleBroomGraph ℓ₁ t).Copy G := (Embedding.induce (V₁ : Set V)).toCopy.comp T₁
  let T₂V : (doubleBroomGraph ℓ₂ t).Copy G := (Embedding.induce (U₀ : Set V)).toCopy.comp T₂
  have hT₁V_verts : T₁V.imageFinset = T₁_verts := by
    ext v; simp only [T₁V, T₁_verts, Copy.mem_imageFinset, Finset.mem_map,
      Function.Embedding.subtype_apply, Subtype.exists]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨(T₁ x).1, (T₁ x).2, ⟨x, rfl⟩, hx⟩, fun ⟨u, _, ⟨x, hx⟩, huv⟩ ↦ ⟨x, ?_⟩⟩
    exact (congrArg Subtype.val hx).trans huv
  have hT₂V_sub : T₂V.imageFinset ⊆ U₀ := fun v hv ↦ by
    obtain ⟨x, rfl⟩ := Copy.mem_imageFinset.mp hv; exact (T₂ x).2
  have hT_disj : Disjoint T₁V.imageFinset T₂V.imageFinset :=
    hU_disj.symm.mono hT₁V_verts.le (hT₂V_sub.trans hU₀_sub)
  let L₁₁ := (doubleBroomLeftLeaves ℓ₁ t).map T₁V.toEmbedding
  let L₁₂ := (doubleBroomRightLeaves ℓ₁ t).map T₁V.toEmbedding
  let L₂₁ := (doubleBroomLeftLeaves ℓ₂ t).map T₂V.toEmbedding
  let L₂₂ := (doubleBroomRightLeaves ℓ₂ t).map T₂V.toEmbedding
  have hL₁₁_sub : L₁₁ ⊆ T₁V.imageFinset := fun _ hv ↦
    let ⟨x, _, hx⟩ := Finset.mem_map.mp hv; hx ▸ T₁V.apply_mem_imageFinset x
  have hL₁₂_sub : L₁₂ ⊆ T₁V.imageFinset := fun _ hv ↦
    let ⟨x, _, hx⟩ := Finset.mem_map.mp hv; hx ▸ T₁V.apply_mem_imageFinset x
  have hL₂₁_sub : L₂₁ ⊆ T₂V.imageFinset := fun _ hv ↦
    let ⟨x, _, hx⟩ := Finset.mem_map.mp hv; hx ▸ T₂V.apply_mem_imageFinset x
  have hL₂₂_sub : L₂₂ ⊆ T₂V.imageFinset := fun _ hv ↦
    let ⟨x, _, hx⟩ := Finset.mem_map.mp hv; hx ▸ T₂V.apply_mem_imageFinset x
  have hleaf_ge : δ * (n : ℝ) ≤ ((2 ^ t : ℕ) : ℝ) := by
    simpa using le_two_pow_stage2TreeDepth_two n δ
  obtain ⟨u₁₁, hu₁₁, u₂₁, hu₂₁, hadj₁⟩ := exists_adj_of_disjoint_card_ge hG hd_pos hδ_pos hratio
    (hT_disj.mono hL₁₁_sub hL₂₁_sub)
    (by simpa [L₁₁] using hleaf_ge) (by simpa [L₂₁] using hleaf_ge)
  obtain ⟨u₁₂, hu₁₂, u₂₂, hu₂₂, hadj₂⟩ := exists_adj_of_disjoint_card_ge hG hd_pos hδ_pos hratio
    (hT_disj.mono hL₁₂_sub hL₂₂_sub)
    (by simpa [L₁₂] using hleaf_ge) (by simpa [L₂₂] using hleaf_ge)
  obtain ⟨x₁₁, hx₁₁, rfl⟩ := Finset.mem_map.mp hu₁₁
  obtain ⟨x₁₂, hx₁₂, rfl⟩ := Finset.mem_map.mp hu₁₂
  obtain ⟨x₂₁, hx₂₁, rfl⟩ := Finset.mem_map.mp hu₂₁
  obtain ⟨x₂₂, hx₂₂, rfl⟩ := Finset.mem_map.mp hu₂₂
  obtain ⟨q₁, hq₁_path, hq₁_len, hq₁_spine⟩ :=
    exists_doubleBroom_leaf_to_leaf_path hℓ₁_ge hx₁₁ hx₁₂
  obtain ⟨q₂, hq₂_path, hq₂_len, _⟩ :=
    exists_doubleBroom_leaf_to_leaf_path hℓ₂_pos hx₂₁ hx₂₂
  let Q₁ : G.Walk (T₁V x₁₁) (T₁V x₁₂) := q₁.map T₁V.toHom
  let Q₂ : G.Walk (T₂V x₂₂) (T₂V x₂₁) := q₂.reverse.map T₂V.toHom
  have hQ₁_sub : ∀ v ∈ Q₁.support, v ∈ T₁V.imageFinset := fun v hv ↦ by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp (Walk.support_map T₁V.toHom q₁ ▸ hv)
    exact T₁V.apply_mem_imageFinset x
  have hQ₂_sub : ∀ v ∈ Q₂.support, v ∈ T₂V.imageFinset := fun v hv ↦ by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp (Walk.support_map T₂V.toHom q₂.reverse ▸ hv)
    exact T₂V.apply_mem_imageFinset x
  have hu₁₂_ne : T₁V x₁₁ ≠ T₁V x₁₂ := fun heq ↦
    Finset.disjoint_left.mp (disjoint_doubleBroomLeftLeaves_doubleBroomRightLeaves hℓ₁_ge t)
      hx₁₁ (T₁V.injective heq ▸ hx₁₂)
  have hadj₁' : G.Adj (T₁V x₁₁) (T₂V x₂₁) := hadj₁
  have hadj₂' : G.Adj (T₁V x₁₂) (T₂V x₂₂) := hadj₂
  let c : G.Walk (T₁V x₁₁) (T₁V x₁₁) :=
    Q₁.append (Walk.cons hadj₂' (Q₂.append (Walk.cons hadj₁'.symm Walk.nil)))
  obtain ⟨hc_cyc, hc_len_raw, hc_supp⟩ := isCycle_append_two_disjoint_paths hu₁₂_ne Q₁ Q₂
    (hq₁_path.map T₁V.injective) (hq₂_path.reverse.map T₂V.injective)
    (by rw [Walk.length_map, hq₁_len]; omega)
    (by rw [Walk.length_map, Walk.length_reverse, hq₂_len]; omega)
    (fun x hx y hy hxy ↦ Finset.disjoint_left.mp hT_disj (hQ₁_sub x hx) (hxy ▸ hQ₂_sub y hy))
    hadj₂' hadj₁'
  have hc_len : c.length = L := by
    dsimp only [c]
    rw [hc_len_raw, Walk.length_map, Walk.length_map, Walk.length_reverse, hq₁_len, hq₂_len]; omega
  refine ⟨T₁V x₁₁, c, hc_cyc, hc_len, fun x hxS₁ hxc ↦ ?_, fun x hxS₂ ↦ ?_⟩
  · have hxV₁ : x ∈ V₁ := by
      rcases hc_supp x hxc with hq₁ | hq₂
      · obtain ⟨u, _, huv⟩ := Finset.mem_map.mp (hT₁V_verts ▸ hQ₁_sub x hq₁)
        exact huv ▸ u.2
      · exact hU_sub (hU₀_sub (hT₂V_sub (hQ₂_sub x hq₂)))
    exact (Finset.mem_sdiff.mp hxV₁).2 hxS₁
  · obtain ⟨i, hi⟩ := hS₂_cov x hxS₂
    refine (Walk.mem_support_append_iff _ _).mpr (Or.inl ?_)
    dsimp only [Q₁]; rw [Walk.support_map, List.mem_map]
    exact ⟨.inl i, hq₁_spine i, hi⟩

/-- **Parameterized Crown Theorem (`0 < δ ≤ 1/1000`)**: for any `(n, d, λ)`-graph `G` with
`crownDegreeThresholdFor δ ≤ d` and `λ / d ≤ δ`, and any target cycle length `L` with
`n / 2 ≤ L ≤ (1 - 492 * δ) * n + 2` such that `k = n - L` satisfies `k ≤ L` and
`k = 0 ∨ 4 * δ * n + 4 ≤ k`, `G` contains a crown on `n` vertices with `k` spikes. -/
theorem hasCrownWithSpikes_of_spectralRatio {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n d k L : ℕ} {lam δ : ℝ} (hG : G.IsNDLambdaGraph n d lam)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 1000) (hd : crownDegreeThresholdFor δ ≤ d)
    (hratio : lam / (d : ℝ) ≤ δ) (hL_add : L + k = n) (hk_le : k ≤ L)
    (hL_lower : (n : ℝ) / 2 ≤ (L : ℝ)) (hL_upper : (L : ℝ) ≤ (1 - 492 * δ) * (n : ℝ) + 2)
    (hk_bound : k = 0 ∨ 4 * δ * (n : ℝ) + 4 ≤ (k : ℝ)) :
    HasCrownWithSpikes G n k := by
  classical
  obtain ⟨hmm, hd_pos, -, -, -, -⟩ := threshold_estimates hG hδ_pos hδ_le hd
  obtain ⟨S₁, S₂, S₃, hd₁₂, hd₁₃, hd₂₃, hS₁, hS₂, _, hdeg₁, hdeg₂, hdeg₃⟩ :=
    exists_three_matchmakers hG hδ_pos hδ_le hmm
  obtain ⟨v₀, c, hc_cyc, hc_len, hS₁_out, hS₂_in⟩ :=
    exists_cycle_of_stage3_stage4 hG hδ_pos hδ_le hd hratio hd₁₂ hd₁₃ hd₂₃ hS₁ hS₂
      hdeg₂ hdeg₃ hL_lower hL_upper
  exact hasCrownWithSpikes_of_cycle_and_matchmakers hG hd_pos hδ_pos hratio hdeg₁ hdeg₂ hc_cyc
    (hc_len ▸ hL_add) (hc_len ▸ hk_le) hS₁_out hS₂_in hk_bound

end Stages4To6

/-! ### 5. Main Theorems: Spanning Crowns, Square Hamiltonicity, Linear Spikes, and Witness -/

section MainTheorems

/-- If $G$ is an $(n, d, \lambda)$-graph on a finite vertex type with `crownDegreeThreshold ≤ d`
and $\lambda / d \le 0.001$, then $G$ contains a crown on $n$ vertices with $\lfloor n / 2 \rfloor$
spikes. -/
theorem hasCrownWithSpikes_half {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n d : ℕ} {lam : ℝ} (hG : G.IsNDLambdaGraph n d lam) (hd : crownDegreeThreshold ≤ d)
    (hratio : lam / (d : ℝ) ≤ (0.001 : ℝ)) : HasCrownWithSpikes G n (n / 2) := by
  have hd' : crownDegreeThresholdFor krivelevichDelta ≤ d := crownDegreeThreshold_def ▸ hd
  have hratio' : lam / (d : ℝ) ≤ krivelevichDelta := krivelevichDelta_eq_decimal ▸ hratio
  obtain ⟨-, -, -, -, hn_big, -⟩ :=
    threshold_estimates hG krivelevichDelta_pos (by rw [krivelevichDelta_def]) hd'
  set L := (n + 1) / 2
  have hL_lower : (n : ℝ) / 2 ≤ (L : ℝ) := by
    have hR : (n : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * L)
    linarith
  have hL_upper : (L : ℝ) ≤ (1 - 492 * krivelevichDelta) * (n : ℝ) + 2 := by
    have hR : 2 * (L : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 2 * L ≤ n + 1)
    rw [krivelevichDelta_eq_div]; linarith
  have hk_bound : n / 2 = 0 ∨ 4 * krivelevichDelta * (n : ℝ) + 4 ≤ ((n / 2 : ℕ) : ℝ) := by
    refine Or.inr ?_
    have hR : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
    rw [krivelevichDelta_eq_div]; linarith
  exact hasCrownWithSpikes_of_spectralRatio hG krivelevichDelta_pos (by rw [krivelevichDelta_def])
    hd' hratio' (by omega) (by omega) hL_lower hL_upper hk_bound

/-- There exists an explicit degree threshold `d₀ : ℕ` such that every $(n, d, \lambda)$-graph on a
finite vertex type in universe `Type u` with `d₀ ≤ d` and $\lambda / d \le 0.001$ contains a crown
on $n$ vertices with $\lfloor n / 2 \rfloor$ spikes. -/
theorem exists_degree_threshold_hasCrownWithSpikes_half.{u} :
    ∃ d₀ : ℕ, ∀ {V : Type u} [Fintype V] {n d : ℕ} {lam : ℝ} (G : SimpleGraph V),
      d₀ ≤ d → G.IsNDLambdaGraph n d lam → lam / (d : ℝ) ≤ (0.001 : ℝ) →
        HasCrownWithSpikes G n (n / 2) :=
  ⟨crownDegreeThreshold, fun {_} [_] {_ _ _} _ hd hG hratio ↦
    hasCrownWithSpikes_half hG hd hratio⟩

/-- If $G$ is an $(n, d, \lambda)$-graph on a finite vertex type with `crownDegreeThreshold ≤ d`
and $\lambda / d \le 0.001$, then its square $G^2 = G.\mathrm{graphPower}\;2$ is Hamiltonian. -/
theorem isHamiltonian_graphPower_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n d : ℕ} {lam : ℝ} (hG : G.IsNDLambdaGraph n d lam)
    (hd : crownDegreeThreshold ≤ d) (hratio : lam / (d : ℝ) ≤ (0.001 : ℝ)) :
    (G.graphPower 2).IsHamiltonian := by
  have hcrown := hasCrownWithSpikes_half hG hd hratio
  rw [← hG.card_eq] at hcrown
  exact hcrown.isHamiltonian_graphPower_two

/-- Every $(n, d, \lambda)$-graph on a finite vertex type with `crownDegreeThreshold ≤ d` and
$\lambda / d \le 0.001$ admits a Hamiltonian cycle walk in $G^2 = G.\mathrm{graphPower}\;2$. -/
theorem exists_isHamiltonianCycle_graphPower_two {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {n d : ℕ} {lam : ℝ} (hG : G.IsNDLambdaGraph n d lam)
    (hd : crownDegreeThreshold ≤ d) (hratio : lam / (d : ℝ) ≤ (0.001 : ℝ)) :
    ∃ v : V, ∃ p : (G.graphPower 2).Walk v v, p.IsHamiltonianCycle := by
  have hcrown := hasCrownWithSpikes_half hG hd hratio
  rw [← hG.card_eq] at hcrown
  exact hcrown.exists_isHamiltonianCycle_graphPower_two

/-- There exists an explicit degree threshold `d₀ : ℕ` such that every $(n, d, \lambda)$-graph on a
finite vertex type in universe `Type u` with `d₀ ≤ d` and $\lambda / d \le 0.001$ has a Hamiltonian
square $G^2 = G.\mathrm{graphPower}\;2$. -/
theorem exists_degree_threshold_isHamiltonian_graphPower_two.{u} :
    ∃ d₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] {n d : ℕ} {lam : ℝ} (G : SimpleGraph V),
      d₀ ≤ d → G.IsNDLambdaGraph n d lam → lam / (d : ℝ) ≤ (0.001 : ℝ) →
        (G.graphPower 2).IsHamiltonian :=
  ⟨crownDegreeThreshold, fun {_} [_] [_] {_ _ _} _ hd hG hratio ↦
    isHamiltonian_graphPower_two hG hd hratio⟩

/-- There exists an explicit degree threshold `d₀ : ℕ` such that every $(n, d, \lambda)$-graph on a
finite vertex type in universe `Type u` with `d₀ ≤ d` and $\lambda / d \le 0.001$ admits a
Hamiltonian cycle walk in $G^2 = G.\mathrm{graphPower}\;2$. -/
theorem exists_degree_threshold_exists_isHamiltonianCycle_graphPower_two.{u} :
    ∃ d₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] {n d : ℕ} {lam : ℝ} (G : SimpleGraph V),
      d₀ ≤ d → G.IsNDLambdaGraph n d lam → lam / (d : ℝ) ≤ (0.001 : ℝ) →
        ∃ v : V, ∃ p : (G.graphPower 2).Walk v v, p.IsHamiltonianCycle :=
  ⟨crownDegreeThreshold, fun {_} [_] [_] {_ _ _} _ hd hG hratio ↦
    exists_isHamiltonianCycle_graphPower_two hG hd hratio⟩

/-- There exists an explicit degree threshold `d₀ : ℕ` such that for every $(n, d, \lambda)$-graph
$G$ on a finite vertex type in universe `Type u` with `d₀ ≤ d` and $\lambda / d \le 0.001$,
`cycleGraph n` embeds into $G^2 = G.\mathrm{graphPower}\;2$ without requiring `[DecidableEq V]`. -/
theorem exists_degree_threshold_cycleGraph_isContained_graphPower_two.{u} :
    ∃ d₀ : ℕ, ∀ {V : Type u} [Fintype V] {n d : ℕ} {lam : ℝ} (G : SimpleGraph V),
      d₀ ≤ d → G.IsNDLambdaGraph n d lam → lam / (d : ℝ) ≤ (0.001 : ℝ) →
        cycleGraph n ⊑ G.graphPower 2 :=
  ⟨crownDegreeThreshold, fun {_} [_] {_ _ _} _ hd hG hratio ↦
    (hasCrownWithSpikes_half hG hd hratio).cycleGraph_isContained_graphPower_two⟩

/-- For every `0 < ε ≤ 1 / 2`, there exists a constant `C > 0` such that every
$(n, d, \lambda)$-graph $G$ on a finite vertex type in universe `Type u` satisfying `C ≤ d / λ`
contains a crown on $n$ vertices with $\lfloor \varepsilon n \rfloor$ spikes. -/
theorem exists_spectralRatio_hasCrownWithSpikes_floor_mul.{u} {ε : ℝ} (hε_pos : 0 < ε)
    (hε_le : ε ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] {n d : ℕ} {lam : ℝ} (G : SimpleGraph V),
      G.IsNDLambdaGraph n d lam → C ≤ (d : ℝ) / lam →
        HasCrownWithSpikes G n (Nat.floor (ε * (n : ℝ))) := by
  let δ := ε / 500
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 1000 := by dsimp [δ]; linarith
  let C : ℝ := max (1 / δ) (crownDegreeThresholdFor δ : ℝ) + 2
  have h1C : 1 < C := by
    have : 0 ≤ max (1 / δ) (crownDegreeThresholdFor δ : ℝ) := le_max_of_le_right (Nat.cast_nonneg _)
    linarith
  refine ⟨C, zero_lt_one.trans h1C, fun {V} _ {n d lam} G hG hdiv ↦ ?_⟩
  have hlam_pos : 0 < lam := by
    by_contra h
    have hdiv0 : (d : ℝ) / lam ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg d) (not_lt.mp h)
    linarith
  have hd_le_real : C ≤ (d : ℝ) := by
    have hClam : C * lam ≤ (d : ℝ) := (le_div_iff₀ hlam_pos).mp hdiv
    have hd1 : 1 ≤ d := Nat.succ_le_of_lt
      (Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos (zero_lt_one.trans h1C) hlam_pos) hClam))
    have h1lam : 1 ≤ lam := hG.one_le_lam hd1
    nlinarith
  have hd_thresh : crownDegreeThresholdFor δ ≤ d :=
    Nat.cast_le.mp ((le_max_right (1 / δ) (crownDegreeThresholdFor δ : ℝ)).trans
      (hd_le_real.trans' (by linarith)))
  have hd_pos : 0 < (d : ℝ) := lt_of_lt_of_le (by linarith : (0 : ℝ) < C) hd_le_real
  have h1δ_le : 1 / δ ≤ (d : ℝ) / lam :=
    (le_max_left (1 / δ) (crownDegreeThresholdFor δ : ℝ)).trans (hdiv.trans' (by linarith))
  have hratio : lam / (d : ℝ) ≤ δ := by
    rw [div_le_iff₀ hd_pos]
    have hmul : 1 * lam ≤ (d : ℝ) * δ := (div_le_div_iff₀ hδ_pos hlam_pos).mp h1δ_le
    nlinarith
  obtain ⟨-, -, -, hδn, -, -⟩ := threshold_estimates hG hδ_pos hδ_le hd_thresh
  set k := Nat.floor (ε * (n : ℝ))
  have hk_le_eps : (k : ℝ) ≤ ε * (n : ℝ) := Nat.floor_le (by positivity)
  have heps_lt_k : ε * (n : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk_le_half : (k : ℝ) ≤ (n : ℝ) / 2 := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith
  have h2k_le_n : 2 * k ≤ n := by exact_mod_cast (by linarith : 2 * (k : ℝ) ≤ (n : ℝ))
  set L := n - k
  have hL_cast : (L : ℝ) = (n : ℝ) - (k : ℝ) := by exact_mod_cast Nat.cast_sub (by omega : k ≤ n)
  have hε_eq : ε = 500 * δ := by dsimp [δ]; ring
  rw [hε_eq] at heps_lt_k
  have h8 : (0 : ℝ) ≤ 8 * δ * (n : ℝ) := by positivity
  exact hasCrownWithSpikes_of_spectralRatio hG (L := L) hδ_pos hδ_le hd_thresh hratio
    (by omega) (by omega) (by rw [hL_cast]; linarith) (by rw [hL_cast]; linarith)
    (Or.inr (by linarith))

/-- **Sharpness of `ε ≤ 1 / 2` on `completeEquipartiteGraph r 2`**: for every `1 / 2 < ε`, there
is no constant `C > 0` such that every balanced cocktail-party `(2 * r, 2 * (r - 1), 2)`-graph
(`2 ≤ r`) with `(2 * (r - 1)) / 2 ≥ C` contains a crown on `2 * r` vertices with
`⌊ε * (2 * r)⌋` spikes. -/
theorem not_exists_spectralRatio_hasCrownWithSpikes_of_half_lt {ε : ℝ} (hε : 1 / 2 < ε) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ), 2 ≤ r → C ≤ ((2 * (r - 1) : ℕ) : ℝ) / 2 →
      HasCrownWithSpikes (completeEquipartiteGraph r 2) (2 * r)
        (Nat.floor (ε * (2 * r : ℝ))) := by
  rintro ⟨C, _, hC⟩
  have hdiff_pos : 0 < 2 * ε - 1 := by linarith
  obtain ⟨r₀, hr₀⟩ := exists_nat_gt (max (max (C + 1) 2) (1 / (2 * ε - 1)))
  have hr2 : 2 ≤ r₀ := by
    have : (2 : ℝ) < (r₀ : ℝ) := (le_max_right _ _ |>.trans (le_max_left _ _)).trans_lt hr₀
    exact_mod_cast this.le
  have hrC : C ≤ ((2 * (r₀ - 1) : ℕ) : ℝ) / 2 := by
    have hC1_lt : C + 1 < (r₀ : ℝ) :=
      ((le_max_left (C + 1) 2).trans (le_max_left (max (C + 1) 2) (1 / (2 * ε - 1)))).trans_lt hr₀
    have h2 : C ≤ (r₀ : ℝ) - 1 := by linarith
    have h3 : ((2 * (r₀ - 1) : ℕ) : ℝ) / 2 = (r₀ : ℝ) - 1 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ r₀), Nat.cast_one]
      ring
    linarith
  have hcrown := hC r₀ hr2 hrC
  have hle_r := hcrown.spikes_le_div_two
  rw [Nat.mul_div_cancel_left r₀ (by norm_num : 0 < 2)] at hle_r
  have h1_lt : (1 : ℝ) < (2 * ε - 1) * (r₀ : ℝ) := by
    have hgt : 1 / (2 * ε - 1) < (r₀ : ℝ) := (le_max_right _ _).trans_lt hr₀
    rw [div_lt_iff₀ hdiff_pos] at hgt
    linarith
  have hr_lt : (r₀ : ℝ) + 1 < ε * (2 * (r₀ : ℝ)) := by linarith
  have hlt_floor : r₀ < Nat.floor (ε * (2 * r₀ : ℝ)) := by
    have := Nat.le_floor (show ((r₀ + 1 : ℕ) : ℝ) ≤ ε * (2 * r₀ : ℝ) by push_cast; linarith)
    omega
  omega

/-- **Finite-graph sharpness counterexample for `ε > 1 / 2`**: for every `ε > 1 / 2` and every
`C : ℝ`, there exist `n, d : ℕ`, `λ : ℝ`, and a non-complete `(n, d, λ)`-graph
`G : SimpleGraph (Fin n)` (`G ≠ ⊤`) satisfying `C ≤ d / λ` that has no crown on `n` vertices with
`⌊ε * n⌋` spikes. -/
theorem exists_noncomplete_isNDLambdaGraph_not_hasCrownWithSpikes_of_half_lt {ε : ℝ}
    (hε : 1 / 2 < ε) (C : ℝ) :
    ∃ (n d : ℕ) (lam : ℝ) (G : SimpleGraph (Fin n)),
      G ≠ ⊤ ∧ G.IsNDLambdaGraph n d lam ∧ C ≤ (d : ℝ) / lam ∧
        ¬ HasCrownWithSpikes G n (Nat.floor (ε * (n : ℝ))) := by
  have hnot := not_exists_spectralRatio_hasCrownWithSpikes_of_half_lt hε
  push Not at hnot
  obtain ⟨r, hr2, hrC, hno⟩ := hnot (max C 1) (by positivity)
  let ev : Fin r × Fin 2 ≃ Fin (2 * r) := Fintype.equivFinOfCardEq (by simp [mul_comm])
  let G : SimpleGraph (Fin (2 * r)) := (completeEquipartiteGraph r 2).comap ev.symm.toEmbedding
  let iso : G ≃g completeEquipartiteGraph r 2 := { toEquiv := ev.symm, map_rel_iff' := Iff.rfl }
  have hG_nd : G.IsNDLambdaGraph (2 * r) ((r - 1) * 2) 2 :=
    (PaperLib.SimpleGraph.Iso.isNDLambdaGraph_iff iso).mpr (by
      simpa [mul_comm, Nat.cast_ofNat] using
        PaperLib.SimpleGraph.isNDLambdaGraph_completeEquipartiteGraph hr2 (m := 2) (by omega))
  have hG_ne : G ≠ ⊤ := fun htop ↦ by
    apply PaperLib.SimpleGraph.completeEquipartiteGraph_ne_top (r := r) (m := 2) (by omega) le_rfl
    ext x y
    have := congrArg (fun H : SimpleGraph (Fin (2 * r)) ↦ H.Adj (ev x) (ev y)) htop
    simpa [G, ev.symm_apply_apply] using this
  have hdiv : C ≤ (((r - 1) * 2 : ℕ) : ℝ) / 2 := by
    have h1 := (le_max_left C 1).trans hrC; rwa [mul_comm 2 (r - 1)] at h1
  refine ⟨2 * r, (r - 1) * 2, 2, G, hG_ne, hG_nd, hdiv, fun hc ↦ ?_⟩
  rw [hasCrownWithSpikes_iff_of_iso iso] at hc
  exact hno (by simpa [Nat.cast_mul, Nat.cast_ofNat] using hc)

/-- **Non-complete intended-domain joint inhabitation witness**: there exist `n, d : ℕ`, `λ : ℝ`,
and a non-complete `(n, d, λ)`-graph `G : SimpleGraph (Fin n)` (`G ≠ ⊤`) simultaneously satisfying
`crownDegreeThreshold ≤ d`, `lam / d ≤ 0.001`, `HasCrownWithSpikes G n (n / 2)`, and
`(G.graphPower 2).IsHamiltonian`. -/
theorem exists_noncomplete_intended_domain_crown_witness :
    ∃ (n d : ℕ) (lam : ℝ) (G : SimpleGraph (Fin n)),
      G ≠ ⊤ ∧ crownDegreeThreshold ≤ d ∧ G.IsNDLambdaGraph n d lam ∧
      lam / (d : ℝ) ≤ (0.001 : ℝ) ∧ HasCrownWithSpikes G n (n / 2) ∧
      (G.graphPower 2).IsHamiltonian := by
  let m := max 2 crownDegreeThreshold
  let r := 1001
  have hr2 : 2 ≤ r := by omega
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := le_max_left _ _
  let ev : Fin r × Fin m ≃ Fin (r * m) := Fintype.equivFinOfCardEq (by simp)
  let G : SimpleGraph (Fin (r * m)) := (completeEquipartiteGraph r m).comap ev.symm.toEmbedding
  let iso : G ≃g completeEquipartiteGraph r m := { toEquiv := ev.symm, map_rel_iff' := Iff.rfl }
  have hG_nd : G.IsNDLambdaGraph (r * m) ((r - 1) * m) (m : ℝ) :=
    (PaperLib.SimpleGraph.Iso.isNDLambdaGraph_iff iso).mpr
      (PaperLib.SimpleGraph.isNDLambdaGraph_completeEquipartiteGraph hr2 hm1)
  have hG_ne : G ≠ ⊤ := fun htop ↦ by
    apply PaperLib.SimpleGraph.completeEquipartiteGraph_ne_top (r := r) (m := m) (by omega) hm2
    ext x y
    have := congrArg (fun H : SimpleGraph (Fin (r * m)) ↦ H.Adj (ev x) (ev y)) htop
    simpa [G, ev.symm_apply_apply] using this
  have hd_ge : crownDegreeThreshold ≤ (r - 1) * m := by
    have h1 : crownDegreeThreshold ≤ m := le_max_right _ _
    have h2 : m ≤ 1000 * m := Nat.le_mul_of_pos_left m (by omega)
    exact h1.trans (by simpa [r] using h2)
  have hratio : (m : ℝ) / (((r - 1) * m : ℕ) : ℝ) ≤ (0.001 : ℝ) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    rw [show (r - 1 : ℕ) = 1000 by rfl, Nat.cast_mul, Nat.cast_ofNat]
    have heq : (m : ℝ) / ((1000 : ℝ) * (m : ℝ)) = 1 / 1000 := by field_simp
    rw [heq]; norm_num
  exact ⟨r * m, (r - 1) * m, m, G, hG_ne, hd_ge, hG_nd, hratio,
    hasCrownWithSpikes_half hG_nd hd_ge hratio,
    isHamiltonian_graphPower_two hG_nd hd_ge hratio⟩

end MainTheorems

end Papers.arxiv_2305_08442
