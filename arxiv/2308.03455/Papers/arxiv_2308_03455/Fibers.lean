module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Masullo, Fabio Zanolin, Josep
   Bonet Avalos, "Folding Domain Functions (FDF): a Random Variable Transformation technique for
   the non-invertible case, with applications to RDEs", arXiv:2308.03455,
   https://arxiv.org/abs/2308.03455, DOI: https://doi.org/10.1016/j.cnsns.2024.107948. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03455.Unfolding
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Folding Domain Functions: Critical-Value Fibers, Layer Coordinates, and Crossing Rules

Critical-value decomposition `B = {b_0 < … < b_ℓ}`, Lemma 2.1 (branch monotonicity), Lemma 2.2
(constancy of `I(y)` on `(b_{i-1}, b_i)`), layer coordinates `u_j(y)`, branch inverses
`x_j(y) = η(u_j(y))`, layer superposition, and repaired critical-value crossing rules (`§2.1`).
-/

public section
namespace Papers.arxiv_2308_03455
open Set Filter Topology

/-! ### Critical value set `B = {b_0 < … < b_ℓ}`, midpoints, and cells `B_i` -/

/-- Midpoint `c_i = (b_i + b_{i+1}) / 2` of the `i`-th critical-value open interval. -/
noncomputable def critValMid (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ)
    (i : Fin (critValCount g nodes)) : ℝ :=
  (critValSeq g nodes i.castSucc + critValSeq g nodes i.succ) / 2

/-- Definitional expansion of `critValMid`. -/
theorem critValMid_def (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ)
    (i : Fin (critValCount g nodes)) : critValMid g nodes i =
      (critValSeq g nodes i.castSucc + critValSeq g nodes i.succ) / 2 := by rfl

/-- Pointwise evaluation of `critValMid`. -/
@[simp] theorem critValMid_apply (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ)
    (i : Fin (critValCount g nodes)) : critValMid g nodes i =
      (critValSeq g nodes i.castSucc + critValSeq g nodes i.succ) / 2 := by rfl

/-- Critical-value partition intervals `B_i` of `[g_min, g_max]`. -/
noncomputable def critValCell (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ)
    (i : Fin (critValCount g nodes)) : Set ℝ := fdfCell (critValSeq g nodes) i

/-- Definitional expansion of `critValCell`. -/
theorem critValCell_def (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ)
    (i : Fin (critValCount g nodes)) :
    critValCell g nodes i = fdfCell (critValSeq g nodes) i := by rfl

/-- For non-final `i`, `critValCell g nodes i = [b_i, b_{i+1})`. -/
@[simp] theorem critValCell_of_lt (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ)
    {i : Fin (critValCount g nodes)} (hi : i.val + 1 < critValCount g nodes) :
    critValCell g nodes i = Ico (critValSeq g nodes i.castSucc) (critValSeq g nodes i.succ) := by
  rw [critValCell_def, fdfCell_of_lt _ hi]

/-- For final `i`, `critValCell g nodes i = [b_{ℓ-1}, b_ℓ]`. -/
@[simp] theorem critValCell_of_last (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ)
    {i : Fin (critValCount g nodes)} (hi : ¬ i.val + 1 < critValCount g nodes) :
    critValCell g nodes i = Icc (critValSeq g nodes i.castSucc) (critValSeq g nodes i.succ) := by
  rw [critValCell_def, fdfCell_of_last _ hi]

/-- The critical-value sequence `critValSeq g nodes` is strictly increasing. -/
theorem critValSeq_strictMono (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) :
    StrictMono (critValSeq g nodes) := critValSeq_def g nodes ▸
  ((critValFinset g nodes).orderEmbOfFin (card_critValFinset g nodes)).strictMono

/-- Every entry of `critValSeq g nodes` lies in `critValFinset g nodes`. -/
theorem critValSeq_mem_critValFinset (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ)
    (i : Fin (critValCount g nodes + 1)) : critValSeq g nodes i ∈ critValFinset g nodes :=
  critValSeq_def g nodes ▸ Finset.orderEmbOfFin_mem _ (card_critValFinset g nodes) i

/-- Membership in `critValFinset` is equivalent to lying in the image of `critValSeq`. -/
theorem mem_critValFinset_iff_exists_critValSeq {g : ℝ → ℝ} {k : ℕ} {nodes : Fin (k + 1) → ℝ}
    {y : ℝ} : y ∈ critValFinset g nodes ↔
      ∃ i : Fin (critValCount g nodes + 1), critValSeq g nodes i = y := by
  have hr : range (critValSeq g nodes) = (critValFinset g nodes : Set ℝ) :=
    critValSeq_def g nodes ▸ Finset.range_orderEmbOfFin _ (card_critValFinset g nodes)
  rw [← Finset.mem_coe, ← hr, mem_range]

/-- `critValSeq g nodes 0 = critValMin g nodes`. -/
@[simp] theorem critValSeq_zero (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) :
    critValSeq g nodes 0 = critValMin g nodes := by
  rw [critValSeq_def, critValMin_def]
  exact Finset.orderEmbOfFin_zero (card_critValFinset g nodes) (Nat.succ_pos _)

/-- `critValSeq g nodes (Fin.last _) = critValMax g nodes`. -/
@[simp] theorem critValSeq_last (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) :
    critValSeq g nodes (Fin.last (critValCount g nodes)) = critValMax g nodes := by
  rw [critValSeq_def, critValMax_def]
  exact Finset.orderEmbOfFin_last (card_critValFinset g nodes) (Nat.succ_pos _)

/-- The ordered critical values form a strict interval subdivision of `[g_min, g_max]`. -/
theorem isStrictIntervalSubdivision_critValSeq (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) :
    Order.IsStrictIntervalSubdivision (critValSeq g nodes)
      (critValMin g nodes) (critValMax g nodes) := Order.isStrictIntervalSubdivision_iff.mpr
  ⟨critValSeq_strictMono g nodes, critValSeq_zero g nodes, critValSeq_last g nodes⟩

/-- `critValMid g nodes i ∈ (b_i, b_{i+1})`. -/
theorem critValMid_mem_Ioo (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ)
    (i : Fin (critValCount g nodes)) : critValMid g nodes i ∈
      Ioo (critValSeq g nodes i.castSucc) (critValSeq g nodes i.succ) := by
  have h := critValSeq_strictMono g nodes i.castSucc_lt_succ
  rw [critValMid_apply]; exact ⟨by linarith, by linarith⟩

/-- No point of `(b_i, b_{i+1})` belongs to `critValFinset g nodes`. -/
theorem notMem_critValFinset_of_mem_Ioo_critValSeq {g : ℝ → ℝ} {k : ℕ} {nodes : Fin (k + 1) → ℝ}
    {i : Fin (critValCount g nodes)} {y : ℝ}
    (hy : y ∈ Ioo (critValSeq g nodes i.castSucc) (critValSeq g nodes i.succ)) :
    y ∉ (critValFinset g nodes : Set ℝ) := fun hyB ↦ by
  obtain ⟨r, rfl⟩ := mem_critValFinset_iff_exists_critValSeq.mp (Finset.mem_coe.mp hyB)
  have h1 : i.val < r.val := (critValSeq_strictMono g nodes).lt_iff_lt.mp hy.1
  have h2 : r.val < i.val + 1 := (critValSeq_strictMono g nodes).lt_iff_lt.mp hy.2
  omega

/-- The midpoint `critValMid g nodes i` is never a critical value. -/
theorem critValMid_notMem_critValFinset (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ)
    (i : Fin (critValCount g nodes)) : critValMid g nodes i ∉ (critValFinset g nodes : Set ℝ) :=
  notMem_critValFinset_of_mem_Ioo_critValSeq (critValMid_mem_Ioo g nodes i)

/-- The critical-value cells `critValCell g nodes i` are pairwise disjoint. -/
theorem pairwiseDisjoint_critValCell (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) :
    (univ : Set (Fin (critValCount g nodes))).PairwiseDisjoint (critValCell g nodes) :=
  fun _ h₁ _ h₂ hij ↦ pairwiseDisjoint_fdfCell (critValSeq_strictMono g nodes).monotone h₁ h₂ hij

/-- Every open critical-value interval `(b_i, b_{i+1})` lies in `[g_min, g_max] \ B`. -/
theorem Ioo_critValSeq_subset_Icc_diff (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ)
    (i : Fin (critValCount g nodes)) :
    Ioo (critValSeq g nodes i.castSucc) (critValSeq g nodes i.succ) ⊆
      Icc (critValMin g nodes) (critValMax g nodes) \ (critValFinset g nodes : Set ℝ) :=
  fun _ hy ↦ let hs := (isStrictIntervalSubdivision_critValSeq g nodes).isIntervalSubdivision
  ⟨⟨(hs.mem_Icc i.castSucc).1.trans hy.1.le, hy.2.le.trans (hs.mem_Icc i.succ).2⟩,
    notMem_critValFinset_of_mem_Ioo_critValSeq hy⟩

/-- Every `y ∈ [g_min, g_max] \ B` lies in a unique open interval `(b_i, b_{i+1})`. -/
theorem existsUnique_Ioo_critValSeq_of_mem_Icc_diff {g : ℝ → ℝ} {k : ℕ} {nodes : Fin (k + 1) → ℝ}
    {y : ℝ} (hy : y ∈ Icc (critValMin g nodes) (critValMax g nodes) \
      (critValFinset g nodes : Set ℝ)) : ∃! i : Fin (critValCount g nodes),
      y ∈ Ioo (critValSeq g nodes i.castSucc) (critValSeq g nodes i.succ) := by
  obtain ⟨i, hi, hu⟩ := (isStrictIntervalSubdivision_critValSeq g
    nodes).isIntervalSubdivision.existsUnique_mem_Ico ⟨hy.1.1, lt_of_le_of_ne hy.1.2 fun h ↦
      hy.2 (Finset.mem_coe.mpr (h ▸ critValSeq_last g nodes ▸
        critValSeq_mem_critValFinset g nodes _))⟩
  exact ⟨i, ⟨lt_of_le_of_ne hi.1 fun h ↦ hy.2 (Finset.mem_coe.mpr
    (h ▸ critValSeq_mem_critValFinset g nodes _)), hi.2⟩, fun j hj ↦ hu j ⟨hj.1.le, hj.2⟩⟩

section FDF
variable {g : ℝ → ℝ} {k : ℕ} {a b : ℝ} {nodes : Fin (k + 1) → ℝ}

private lemma endpoints_mem_critValFinset (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ)
    (j : Fin k) : min (g (nodes j.castSucc)) (g (nodes j.succ)) ∈ critValFinset g nodes ∧
      max (g (nodes j.castSucc)) (g (nodes j.succ)) ∈ critValFinset g nodes :=
  ⟨(min_choice (g (nodes j.castSucc)) (g (nodes j.succ))).elim
      (fun h ↦ mem_critValFinset_iff.mpr ⟨_, h.symm⟩)
      (fun h ↦ mem_critValFinset_iff.mpr ⟨_, h.symm⟩),
   (max_choice (g (nodes j.castSucc)) (g (nodes j.succ))).elim
      (fun h ↦ mem_critValFinset_iff.mpr ⟨_, h.symm⟩)
      (fun h ↦ mem_critValFinset_iff.mpr ⟨_, h.symm⟩)⟩

private lemma critValSeq_succ_le_of_mem {i : Fin (critValCount g nodes)} {y : ℝ}
    (hy : y ∈ critValFinset g nodes) (hlt : critValSeq g nodes i.castSucc < y) :
    critValSeq g nodes i.succ ≤ y := by
  obtain ⟨r, rfl⟩ := mem_critValFinset_iff_exists_critValSeq.mp hy
  have h : i.val < r.val := (critValSeq_strictMono g nodes).lt_iff_lt.mp hlt
  exact (critValSeq_strictMono g nodes).monotone (by rw [Fin.le_iff_val_le_val]; simpa)

private lemma le_critValSeq_castSucc_of_mem {i : Fin (critValCount g nodes)} {y : ℝ}
    (hy : y ∈ critValFinset g nodes) (hlt : y < critValSeq g nodes i.succ) :
    y ≤ critValSeq g nodes i.castSucc := by
  obtain ⟨r, rfl⟩ := mem_critValFinset_iff_exists_critValSeq.mp hy
  have h : r.val < i.val + 1 := (critValSeq_strictMono g nodes).lt_iff_lt.mp hlt
  exact (critValSeq_strictMono g nodes).monotone
    (by rw [Fin.le_iff_val_le_val, Fin.val_castSucc]; omega)

private lemma sub_Icc_mem (hg : IsFoldingDomainFunction g a b nodes) (j : Fin k) :
    Icc (nodes j.castSucc) (nodes j.succ) ⊆ Icc a b :=
  Icc_subset_Icc (hg.isStrictIntervalSubdivision.isIntervalSubdivision.mem_Icc j.castSucc).1
    (hg.isStrictIntervalSubdivision.isIntervalSubdivision.mem_Icc j.succ).2

private lemma exists_Ioo_eq_of_between (hg : IsFoldingDomainFunction g a b nodes) (j : Fin k)
    {y : ℝ} (hlo : min (g (nodes j.castSucc)) (g (nodes j.succ)) < y)
    (hhi : y < max (g (nodes j.castSucc)) (g (nodes j.succ))) :
    ∃ x ∈ Ioo (nodes j.castSucc) (nodes j.succ), g x = y := by
  have hj := (hg.isStrictIntervalSubdivision.apply_castSucc_lt_succ j).le
  have hy : y ∈ uIcc (g (nodes j.castSucc)) (g (nodes j.succ)) := by
    rcases le_total (g (nodes j.castSucc)) (g (nodes j.succ)) with h | h
    · exact Icc_subset_uIcc ⟨(min_eq_left h ▸ hlo).le, (max_eq_right h ▸ hhi).le⟩
    · exact Icc_subset_uIcc' ⟨(min_eq_right h ▸ hlo).le, (max_eq_left h ▸ hhi).le⟩
  obtain ⟨x, hx, rfl⟩ := intermediate_value_uIcc
    ((uIcc_of_le hj).symm ▸ hg.contDiffOn.continuousOn.mono (sub_Icc_mem hg j)) hy
  rw [uIcc_of_le hj] at hx
  refine ⟨x, ⟨lt_of_le_of_ne hx.1 fun h ↦ ?_, lt_of_le_of_ne hx.2 fun h ↦ ?_⟩, rfl⟩ <;>
    rcases le_total (g (nodes j.castSucc)) (g (nodes j.succ)) with hle | hle <;>
    first | linarith [min_eq_left hle, congrArg g h] | linarith [max_eq_left hle, congrArg g h]
          | linarith [max_eq_right hle, congrArg g h] | linarith [min_eq_right hle, congrArg g h]

private lemma mem_Ioo_endpoints_iff_critValSeq_le {i : Fin (critValCount g nodes)} {y : ℝ}
    (hy : y ∈ Ioo (critValSeq g nodes i.castSucc) (critValSeq g nodes i.succ)) (j : Fin k) :
    (min (g (nodes j.castSucc)) (g (nodes j.succ)) < y ∧
        y < max (g (nodes j.castSucc)) (g (nodes j.succ))) ↔
      min (g (nodes j.castSucc)) (g (nodes j.succ)) ≤ critValSeq g nodes i.castSucc ∧
        critValSeq g nodes i.succ ≤ max (g (nodes j.castSucc)) (g (nodes j.succ)) :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨le_critValSeq_castSucc_of_mem (endpoints_mem_critValFinset g nodes j).1
      (h1.trans hy.2), critValSeq_succ_le_of_mem (endpoints_mem_critValFinset g nodes j).2
      (hy.1.trans h2)⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.trans_lt hy.1, hy.2.trans_le h2⟩⟩

private lemma mem_Ioo_endpoints_of_mem_Ioo (hg : IsFoldingDomainFunction g a b nodes) {j : Fin k}
    {x : ℝ} (hx : x ∈ Ioo (nodes j.castSucc) (nodes j.succ)) :
    min (g (nodes j.castSucc)) (g (nodes j.succ)) < g x ∧
      g x < max (g (nodes j.castSucc)) (g (nodes j.succ)) := by
  have hxI := Ioo_subset_Icc_self hx
  have hltj := (hg.isStrictIntervalSubdivision.apply_castSucc_lt_succ j).le
  exact (hg.strictMonoOn_or_strictAntiOn_cell j).elim
    (fun hm ↦ ⟨min_lt_of_left_lt (hm ⟨le_rfl, hltj⟩ hxI hx.1),
      lt_max_of_lt_right (hm hxI ⟨hltj, le_rfl⟩ hx.2)⟩)
    (fun ha ↦ ⟨min_lt_of_right_lt (ha hxI ⟨hltj, le_rfl⟩ hx.2),
      lt_max_of_lt_left (ha ⟨le_rfl, hltj⟩ hxI hx.1)⟩)

namespace IsFoldingDomainFunction

/-- Negation preserves `IsFoldingDomainFunction`. -/
theorem neg (hg : IsFoldingDomainFunction g a b nodes) : IsFoldingDomainFunction (-g) a b nodes :=
  isFoldingDomainFunction_iff.mpr ⟨hg.one_le, hg.isStrictIntervalSubdivision,
    hg.contDiffOn.neg, fun j x hx ↦ by simpa [deriv_neg] using hg.deriv_ne_zero j hx,
    fun j hj0 hjk ↦ (hg.isLocalExtr hj0 hjk).elim (fun h ↦ Or.inr h.neg) (fun h ↦ Or.inl h.neg)⟩

/-- Membership in `fdfIndexSet g nodes y` means `y ∈ g '' fdfCell nodes j`. -/
theorem mem_fdfIndexSet_iff_mem_image_cell {y : ℝ} {j : Fin k} :
    j ∈ fdfIndexSet g nodes y ↔ y ∈ g '' fdfCell nodes j := by
  rw [mem_fdfIndexSet_iff_exists, mem_image]

section WithHG
variable (hg : IsFoldingDomainFunction g a b nodes)
include hg

/-- A folding domain function has at least two distinct critical values (`1 ≤ critValCount`). -/
theorem critValCount_pos : 1 ≤ critValCount g nodes := by
  let j₀ : Fin k := ⟨0, hg.one_le⟩
  have hlt : 1 < (critValFinset g nodes).card := Finset.one_lt_card.mpr
    ⟨_, mem_critValFinset_iff.mpr ⟨j₀.castSucc, rfl⟩, _, mem_critValFinset_iff.mpr ⟨j₀.succ, rfl⟩,
      fun heq ↦ hg.fdfDelta_ne_zero j₀ (by rw [fdfDelta_apply, heq, sub_self])⟩
  rw [critValCount_def]; omega

/-- For a folding domain function, `critValMin g nodes < critValMax g nodes`. -/
theorem critValMin_lt_critValMax : critValMin g nodes < critValMax g nodes :=
  (isStrictIntervalSubdivision_critValSeq g nodes).lt_of_pos hg.critValCount_pos

/-- The critical-value cells `B_i` partition `[g_min, g_max]`. -/
theorem iUnion_critValCell_eq_Icc :
    (⋃ i : Fin (critValCount g nodes), critValCell g nodes i) =
      Icc (critValMin g nodes) (critValMax g nodes) :=
  iUnion_fdfCell_eq_Icc (isStrictIntervalSubdivision_critValSeq g nodes).isIntervalSubdivision
    hg.critValCount_pos

/-- The image of `[a, b]` under `g` equals `[critValMin g nodes, critValMax g nodes]`. -/
theorem image_Icc_eq_Icc_critVal :
    g '' Icc a b = Icc (critValMin g nodes) (critValMax g nodes) := by
  have hsub := hg.isStrictIntervalSubdivision.isIntervalSubdivision
  refine Subset.antisymm ?_ fun y hy ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩; obtain ⟨j, hj, -⟩ := existsUnique_mem_fdfCell hsub hg.one_le hx
    have hxI := fdfCell_subset_Icc j hj
    have hltj := (hg.isStrictIntervalSubdivision.apply_castSucc_lt_succ j).le
    have hB : ∀ r, critValMin g nodes ≤ g (nodes r) ∧ g (nodes r) ≤ critValMax g nodes := fun r ↦
      ⟨Finset.min'_le _ _ (mem_critValFinset_iff.mpr ⟨r, rfl⟩),
        Finset.le_max' _ _ (mem_critValFinset_iff.mpr ⟨r, rfl⟩)⟩
    rcases hg.strictMonoOn_or_strictAntiOn_cell j with hm | ha
    · exact ⟨(hB _).1.trans (hm.monotoneOn ⟨le_rfl, hltj⟩ hxI hxI.1),
        (hm.monotoneOn hxI ⟨hltj, le_rfl⟩ hxI.2).trans (hB _).2⟩
    · exact ⟨(hB _).1.trans (ha.antitoneOn hxI ⟨hltj, le_rfl⟩ hxI.2),
        (ha.antitoneOn ⟨le_rfl, hltj⟩ hxI hxI.1).trans (hB _).2⟩
  · obtain ⟨r₀, hr₀⟩ :=
      mem_critValFinset_iff.mp (Finset.min'_mem _ (critValFinset_nonempty g nodes))
    obtain ⟨r₁, hr₁⟩ :=
      mem_critValFinset_iff.mp (Finset.max'_mem _ (critValFinset_nonempty g nodes))
    have hI := ordConnected_Icc.uIcc_subset (hsub.mem_Icc r₀) (hsub.mem_Icc r₁)
    obtain ⟨x, hx, rfl⟩ := intermediate_value_uIcc (hg.contDiffOn.continuousOn.mono hI)
      (Icc_subset_uIcc (by rwa [hr₀, hr₁, ← critValMin_def, ← critValMax_def]))
    exact ⟨x, hI hx, rfl⟩

/-! ### Lemma 2.1: Strict monotonicity on open preimage intervals -/

/-- Any `x ∈ [a, b]` with `g x ∉ B` lies in an open cell `(α_j, α_{j+1})` and `deriv g x ≠ 0`. -/
theorem exists_Ioo_cell_of_notMem_critVal {x : ℝ} (hx : x ∈ Icc a b)
    (hgx : g x ∉ (critValFinset g nodes : Set ℝ)) :
    ∃ j : Fin k, x ∈ Ioo (nodes j.castSucc) (nodes j.succ) ∧ deriv g x ≠ 0 := by
  have hsub := hg.isStrictIntervalSubdivision.isIntervalSubdivision
  obtain ⟨j, hj, -⟩ := existsUnique_mem_fdfCell hsub hg.one_le hx
  have hxI := fdfCell_subset_Icc j hj
  have ho : x ∈ Ioo (nodes j.castSucc) (nodes j.succ) :=
    ⟨lt_of_le_of_ne hxI.1 fun h ↦ hgx (Finset.mem_coe.mpr (mem_critValFinset_iff.mpr
      ⟨j.castSucc, congrArg g h⟩)), lt_of_le_of_ne hxI.2 fun h ↦ hgx (Finset.mem_coe.mpr
      (mem_critValFinset_iff.mpr ⟨j.succ, congrArg g h.symm⟩))⟩
  exact ⟨j, ho, hg.deriv_ne_zero j ho⟩

/-- A nonempty interval (`OrdConnected`) `W ⊆ [a, b]` avoiding `B` lies in a single open cell. -/
theorem subset_Ioo_cell_of_ordConnected {W : Set ℝ} (hWsub : W ⊆ Icc a b)
    (hWconn : W.OrdConnected) (hWne : W.Nonempty)
    (hWdisj : ∀ x ∈ W, g x ∉ (critValFinset g nodes : Set ℝ)) :
    ∃ j : Fin k, W ⊆ Ioo (nodes j.castSucc) (nodes j.succ) := by
  obtain ⟨x₀, hx₀⟩ := hWne
  obtain ⟨j, hx₀j, -⟩ := hg.exists_Ioo_cell_of_notMem_critVal (hWsub hx₀) (hWdisj x₀ hx₀)
  refine ⟨j, fun x hx ↦ ?_⟩
  have hnot : ∀ r : Fin (k + 1), nodes r ∉ uIcc x₀ x := fun r hr ↦ hWdisj (nodes r)
    (hWconn.uIcc_subset hx₀ hx hr) (Finset.mem_coe.mpr (mem_critValFinset_iff.mpr ⟨r, rfl⟩))
  exact ⟨lt_of_not_ge fun h ↦ hnot j.castSucc (Icc_subset_uIcc' ⟨h, hx₀j.1.le⟩),
    lt_of_not_ge fun h ↦ hnot j.succ (Icc_subset_uIcc ⟨hx₀j.2.le, h⟩)⟩

/-- On an interval `W ⊆ [a, b]` avoiding `critValFinset`, `g` is strictly monotone or antitone. -/
theorem strictMonoOn_or_strictAntiOn_of_disjoint_critVal {W : Set ℝ} (hWsub : W ⊆ Icc a b)
    (hWconn : W.OrdConnected) (hWdisj : ∀ x ∈ W, g x ∉ (critValFinset g nodes : Set ℝ)) :
    StrictMonoOn g W ∨ StrictAntiOn g W := by
  rcases W.eq_empty_or_nonempty with rfl | hWne
  · exact Or.inl (fun _ hx ↦ hx.elim)
  · obtain ⟨j, hj⟩ := hg.subset_Ioo_cell_of_ordConnected hWsub hWconn hWne hWdisj
    exact (hg.strictMonoOn_or_strictAntiOn_cell j).elim
      (fun hm ↦ Or.inl (hm.mono (hj.trans Ioo_subset_Icc_self)))
      (fun ha ↦ Or.inr (ha.mono (hj.trans Ioo_subset_Icc_self)))

/-- Lemma 2.1 (subset form): if `W ⊆ [a, b]` is an interval with `g '' W ⊆ (b_i, b_{i+1})`,
then `g` is strictly monotone or strictly antitone on `W`. -/
theorem strictMonoOn_or_strictAntiOn_of_image_Ioo_subset {W : Set ℝ}
    {i : Fin (critValCount g nodes)} (hWsub : W ⊆ Icc a b) (hWconn : W.OrdConnected)
    (hWimg : g '' W ⊆ Ioo (critValSeq g nodes i.castSucc) (critValSeq g nodes i.succ)) :
    StrictMonoOn g W ∨ StrictAntiOn g W :=
  hg.strictMonoOn_or_strictAntiOn_of_disjoint_critVal hWsub hWconn fun _ hx ↦
    notMem_critValFinset_of_mem_Ioo_critValSeq (hWimg ⟨_, hx, rfl⟩)

/-- Lemma 2.1: if `W ⊆ [a, b]` is an interval with `g '' W = (b_i, b_{i+1})`,
then `g` is strictly monotone or strictly antitone on `W`. -/
theorem strictMono_or_strictAnti_of_image_Ioo_eq {W : Set ℝ}
    {i : Fin (critValCount g nodes)} (hWsub : W ⊆ Icc a b) (hWconn : W.OrdConnected)
    (hWimg : g '' W = Ioo (critValSeq g nodes i.castSucc) (critValSeq g nodes i.succ)) :
    StrictMonoOn g W ∨ StrictAntiOn g W :=
  hg.strictMonoOn_or_strictAntiOn_of_image_Ioo_subset hWsub hWconn hWimg.subset

/-! ### Lemma 2.2: Index set `I(y)` criterion `\eqref{eq-yglambda}` and interval constancy -/

/-- For `y ∉ B`, `j ∈ I(y)` iff `y` lies strictly between `g(α_j)` and `g(α_{j+1})`. -/
theorem mem_fdfIndexSet_iff_mem_Ioo_endpoints {y : ℝ} (hy : y ∉ (critValFinset g nodes : Set ℝ))
    {j : Fin k} : j ∈ fdfIndexSet g nodes y ↔
      min (g (nodes j.castSucc)) (g (nodes j.succ)) < y ∧
        y < max (g (nodes j.castSucc)) (g (nodes j.succ)) := by
  rw [mem_fdfIndexSet_iff_exists]; constructor
  · rintro ⟨x, hx, rfl⟩
    have hxI := fdfCell_subset_Icc j hx
    exact mem_Ioo_endpoints_of_mem_Ioo hg
      ⟨lt_of_le_of_ne hxI.1 fun h ↦ hy (Finset.mem_coe.mpr (mem_critValFinset_iff.mpr
        ⟨j.castSucc, congrArg g h⟩)), lt_of_le_of_ne hxI.2 fun h ↦ hy (Finset.mem_coe.mpr
        (mem_critValFinset_iff.mpr ⟨j.succ, congrArg g h.symm⟩))⟩
  · rintro ⟨hlo, hhi⟩; obtain ⟨x, hx, rfl⟩ := exists_Ioo_eq_of_between hg j hlo hhi
    exact ⟨x, Ioo_subset_fdfCell nodes j hx, rfl⟩

/-- Equation `\eqref{eq-yglambda}`: for `y ∉ B`, `j ∈ I(y)` iff
`0 < (y - g(α_j)) * sign(λ_j) < |λ_j|`. -/
theorem mem_fdfIndexSet_iff_sign {y : ℝ} (hy : y ∉ (critValFinset g nodes : Set ℝ)) {j : Fin k} :
    j ∈ fdfIndexSet g nodes y ↔
      0 < (y - g (nodes j.castSucc)) * Real.sign (fdfDelta g nodes j) ∧
        (y - g (nodes j.castSucc)) * Real.sign (fdfDelta g nodes j) < |fdfDelta g nodes j| := by
  rw [hg.mem_fdfIndexSet_iff_mem_Ioo_endpoints hy]
  rcases lt_or_gt_of_ne (hg.fdfDelta_ne_zero j) with hn | hp
  · have hlt : g (nodes j.succ) < g (nodes j.castSucc) := by rw [fdfDelta_apply] at hn; linarith
    rw [min_eq_right hlt.le, max_eq_left hlt.le, Real.sign_of_neg hn, abs_of_neg hn,
      fdfDelta_apply]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  · have hlt : g (nodes j.castSucc) < g (nodes j.succ) := by rw [fdfDelta_apply] at hp; linarith
    rw [min_eq_left hlt.le, max_eq_right hlt.le, Real.sign_of_pos hp, abs_of_pos hp,
      fdfDelta_apply]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Equation `\eqref{eq-yglambda}` specialized to `y ∈ (b_i, b_{i+1})`. -/
theorem mem_fdfIndexSet_iff_sign_of_mem_Ioo {i : Fin (critValCount g nodes)} {y : ℝ}
    (hy : y ∈ Ioo (critValSeq g nodes i.castSucc) (critValSeq g nodes i.succ)) {j : Fin k} :
    j ∈ fdfIndexSet g nodes y ↔
      0 < (y - g (nodes j.castSucc)) * Real.sign (fdfDelta g nodes j) ∧
        (y - g (nodes j.castSucc)) * Real.sign (fdfDelta g nodes j) < |fdfDelta g nodes j| :=
  hg.mem_fdfIndexSet_iff_sign (notMem_critValFinset_of_mem_Ioo_critValSeq hy)

/-- Lemma 2.2: `I(y)` is constant on `(b_i, b_{i+1})` and equals `I(c_i)`. -/
theorem fdfIndexSet_eq_of_mem_Ioo {i : Fin (critValCount g nodes)} {y : ℝ}
    (hy : y ∈ Ioo (critValSeq g nodes i.castSucc) (critValSeq g nodes i.succ)) :
    fdfIndexSet g nodes y = fdfIndexSet g nodes (critValMid g nodes i) := by
  ext j
  rw [hg.mem_fdfIndexSet_iff_mem_Ioo_endpoints (notMem_critValFinset_of_mem_Ioo_critValSeq hy),
    hg.mem_fdfIndexSet_iff_mem_Ioo_endpoints (critValMid_notMem_critValFinset g nodes i),
    mem_Ioo_endpoints_iff_critValSeq_le hy j,
    mem_Ioo_endpoints_iff_critValSeq_le (critValMid_mem_Ioo g nodes i) j]

/-- Preimage decomposition of `g ⁻¹' (b_i, b_{i+1}) ∩ [a, b]` into open intervals indexed by
`I(c_i)`. -/
theorem preimage_Ioo_critValSeq_eq_biUnion (i : Fin (critValCount g nodes)) :
    g ⁻¹' Ioo (critValSeq g nodes i.castSucc) (critValSeq g nodes i.succ) ∩ Icc a b =
      ⋃ j ∈ fdfIndexSet g nodes (critValMid g nodes i),
        (Ioo (nodes j.castSucc) (nodes j.succ) ∩
          g ⁻¹' Ioo (critValSeq g nodes i.castSucc) (critValSeq g nodes i.succ)) := by
  ext x; simp only [mem_inter_iff, mem_preimage, mem_iUnion, exists_prop]; constructor
  · rintro ⟨hgx, hxab⟩; obtain ⟨j, hxj, -⟩ := hg.exists_Ioo_cell_of_notMem_critVal hxab
      (notMem_critValFinset_of_mem_Ioo_critValSeq hgx)
    exact ⟨j, hg.fdfIndexSet_eq_of_mem_Ioo hgx ▸
      mem_fdfIndexSet_iff_exists.mpr ⟨x, Ioo_subset_fdfCell nodes j hxj, rfl⟩, hxj, hgx⟩
  · rintro ⟨j, -, hxj, hgx⟩; exact ⟨hgx, sub_Icc_mem hg j (Ioo_subset_Icc_self hxj)⟩

/-- Each open preimage component `W_j` is open, `OrdConnected`, and maps onto `(b_i, b_{i+1})`. -/
theorem preimage_Ioo_cell_props {i : Fin (critValCount g nodes)} {j : Fin k}
    (hj : j ∈ fdfIndexSet g nodes (critValMid g nodes i)) :
    let W := Ioo (nodes j.castSucc) (nodes j.succ) ∩
      g ⁻¹' Ioo (critValSeq g nodes i.castSucc) (critValSeq g nodes i.succ)
    IsOpen W ∧ W.OrdConnected ∧
      g '' W = Ioo (critValSeq g nodes i.castSucc) (critValSeq g nodes i.succ) := by
  intro W; have hsub := hg.isStrictIntervalSubdivision.isIntervalSubdivision
  refine ⟨isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_, ?_, ?_⟩
  · have hxab : x ∈ Ioo a b :=
      ⟨(hsub.mem_Icc j.castSucc).1.trans_lt hx.1.1, hx.1.2.trans_le (hsub.mem_Icc j.succ).2⟩
    exact inter_mem (isOpen_Ioo.mem_nhds hx.1) ((hg.contDiffOn.continuousOn.continuousAt
      (Icc_mem_nhds hxab.1 hxab.2)).preimage_mem_nhds (isOpen_Ioo.mem_nhds hx.2))
  · rw [Set.ordConnected_iff_uIcc_subset]; intro x₁ hx₁ x₂ hx₂ x hx
    have hxc := ordConnected_Ioo.uIcc_subset hx₁.1 hx₂.1 hx
    refine ⟨hxc, ordConnected_Ioo.uIcc_subset hx₁.2 hx₂.2 ?_⟩
    have h1 := Ioo_subset_Icc_self hx₁.1; have h2 := Ioo_subset_Icc_self hx₂.1
    have hI := Ioo_subset_Icc_self hxc
    rcases mem_uIcc.mp hx with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;>
      rcases hg.strictMonoOn_or_strictAntiOn_cell j with hm | ha
    · exact Icc_subset_uIcc ⟨hm.monotoneOn h1 hI hl, hm.monotoneOn hI h2 hr⟩
    · exact Icc_subset_uIcc' ⟨ha.antitoneOn hI h2 hr, ha.antitoneOn h1 hI hl⟩
    · exact Icc_subset_uIcc' ⟨hm.monotoneOn h2 hI hl, hm.monotoneOn hI h1 hr⟩
    · exact Icc_subset_uIcc ⟨ha.antitoneOn hI h1 hr, ha.antitoneOn h2 hI hl⟩
  · refine Subset.antisymm (by rintro _ ⟨_, hx, rfl⟩; exact hx.2) fun y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ :=
      mem_fdfIndexSet_iff_exists.mp ((hg.fdfIndexSet_eq_of_mem_Ioo hy).symm ▸ hj)
    have hxI := fdfCell_subset_Icc j hx
    have hnotB := notMem_critValFinset_of_mem_Ioo_critValSeq hy
    exact ⟨x, ⟨⟨lt_of_le_of_ne hxI.1 fun h ↦ hnotB (Finset.mem_coe.mpr (mem_critValFinset_iff.mpr
      ⟨j.castSucc, congrArg g h⟩)), lt_of_le_of_ne hxI.2 fun h ↦ hnotB (Finset.mem_coe.mpr
      (mem_critValFinset_iff.mpr ⟨j.succ, congrArg g h.symm⟩))⟩, hy⟩, rfl⟩

/-! ### Layer coordinates `u_j(y)`, inverse recovery `\eqref{form-1}`, and preimage bijection -/

/-- For any `j ∈ I(y)`, `u_j(y) ∈ [m_j, m_{j+1}]`. -/
theorem fdfLayerCoord_mem_Icc_cumVar {y : ℝ} {j : Fin k} (hj : j ∈ fdfIndexSet g nodes y) :
    fdfLayerCoord g nodes j y ∈
      Icc (fdfCumVar g nodes j.castSucc) (fdfCumVar g nodes j.succ) := by
  obtain ⟨x, hx, rfl⟩ := mem_fdfIndexSet_iff_exists.mp hj
  have hxI := fdfCell_subset_Icc j hx
  have hle : fdfCumVar g nodes j.castSucc ≤ unfoldFDF g nodes x :=
    unfoldFDF_eq_on_Icc hg hxI ▸ le_add_of_nonneg_right (abs_nonneg _)
  have hle' : unfoldFDF g nodes x ≤ fdfCumVar g nodes j.succ := by
    rw [← unfoldFDF_apply_node hg j.succ]
    exact (strictMonoOn_unfoldFDF hg).monotoneOn (sub_Icc_mem hg j hxI)
      (sub_Icc_mem hg j ⟨(hg.isStrictIntervalSubdivision.apply_castSucc_lt_succ j).le, le_rfl⟩)
      hxI.2
  rw [unfoldFDF_eq_sign_on_Icc hg hxI] at hle hle'; rw [fdfLayerCoord_apply]; exact ⟨hle, hle'⟩

/-- For non-critical `y ∉ B` and `j ∈ I(y)`, `u_j(y) ∈ (m_j, m_{j+1})`. -/
theorem fdfLayerCoord_mem_Ioo_cumVar {y : ℝ} (hy : y ∉ (critValFinset g nodes : Set ℝ))
    {j : Fin k} (hj : j ∈ fdfIndexSet g nodes y) :
    fdfLayerCoord g nodes j y ∈
      Ioo (fdfCumVar g nodes j.castSucc) (fdfCumVar g nodes j.succ) := by
  have h := (hg.mem_fdfIndexSet_iff_sign hy).mp hj
  rw [fdfLayerCoord_apply, fdfCumVar_succ]; exact ⟨by linarith, by linarith⟩

/-- For `j ∈ I(y)`, `fdfBranchInv g nodes j y ∈ [nodes j.castSucc, nodes j.succ]`. -/
theorem fdfBranchInv_mem_Icc_cell {y : ℝ} {j : Fin k} (hj : j ∈ fdfIndexSet g nodes y) :
    fdfBranchInv g nodes j y ∈ Icc (nodes j.castSucc) (nodes j.succ) := by
  have hu := hg.fdfLayerCoord_mem_Icc_cumVar hj
  have hcum := (isStrictIntervalSubdivision_fdfCumVar hg).isIntervalSubdivision
  have hI := Icc_subset_Icc (hcum.mem_Icc j.castSucc).1 (hcum.mem_Icc j.succ).2
  have hm := (strictMonoOn_invFDF hg).monotoneOn; rw [fdfBranchInv_apply]
  exact ⟨invFDF_cumVar hg j.castSucc ▸ hm (hcum.mem_Icc j.castSucc) (hI hu) hu.1,
    invFDF_cumVar hg j.succ ▸ hm (hI hu) (hcum.mem_Icc j.succ) hu.2⟩

/-- For non-critical `y ∉ B` and `j ∈ I(y)`, `x_j(y) = η(u_j(y))` lies in `(α_j, α_{j+1})`. -/
theorem unfoldFDF_mem_Ioo_of_fdfBranchInv {y : ℝ} (hy : y ∉ (critValFinset g nodes : Set ℝ))
    {j : Fin k} (hj : j ∈ fdfIndexSet g nodes y) :
    fdfBranchInv g nodes j y ∈ Ioo (nodes j.castSucc) (nodes j.succ) :=
  fdfBranchInv_apply g nodes j y ▸ invFDF_mem_Ioo_cell hg (hg.fdfLayerCoord_mem_Ioo_cumVar hy hj)

/-- Local inverse identity `g(η(u_j(y))) = y` for every `j ∈ I(y)`. -/
theorem apply_fdfBranchInv_eq {y : ℝ} {j : Fin k} (hj : j ∈ fdfIndexSet g nodes y) :
    g (fdfBranchInv g nodes j y) = y := by
  have hcum := (isStrictIntervalSubdivision_fdfCumVar hg).isIntervalSubdivision
  have hunf : unfoldFDF g nodes (fdfBranchInv g nodes j y) = fdfLayerCoord g nodes j y :=
    (fdfBranchInv_apply g nodes j y).symm ▸ unfoldFDF_invFDF hg (Icc_subset_Icc
      (hcum.mem_Icc j.castSucc).1 (hcum.mem_Icc j.succ).2 (hg.fdfLayerCoord_mem_Icc_cumVar hj))
  rw [unfoldFDF_eq_sign_on_Icc hg (hg.fdfBranchInv_mem_Icc_cell hj), fdfLayerCoord_apply] at hunf
  have hsgn : Real.sign (fdfDelta g nodes j) ≠ 0 := fun h0 ↦ by
    have := hg.abs_sign_fdfDelta j; rw [h0, abs_zero] at this; norm_num at this
  linarith [mul_right_cancel₀ hsgn (show (g (fdfBranchInv g nodes j y) - g (nodes j.castSucc)) *
    Real.sign (fdfDelta g nodes j) = (y - g (nodes j.castSucc)) * Real.sign (fdfDelta g nodes j)
    by linarith)]

/-- Uniqueness of the branch inverse on closed cells. -/
theorem fdfBranchInv_eq_of_mem_Icc {j : Fin k} {x y : ℝ}
    (hx : x ∈ Icc (nodes j.castSucc) (nodes j.succ)) (hxy : g x = y) :
    x = fdfBranchInv g nodes j y ∧ unfoldFDF g nodes x = fdfLayerCoord g nodes j y := by
  have hunf : unfoldFDF g nodes x = fdfLayerCoord g nodes j y := by
    rw [unfoldFDF_eq_sign_on_Icc hg hx, fdfLayerCoord_apply, hxy]
  exact ⟨by rw [fdfBranchInv_apply, ← hunf, invFDF_unfoldFDF hg (sub_Icc_mem hg j hx)], hunf⟩

/-- Equation `\eqref{form-1}`: if `x ∈ (α_j, α_{j+1})` and `g x = y`, then `x = x_j(y)` and
`ĝ(x) = u_j(y)`. -/
theorem fdfBranchInv_eq_inv_unique {j : Fin k} {x y : ℝ}
    (hx : x ∈ Ioo (nodes j.castSucc) (nodes j.succ)) (hxy : g x = y) :
    x = fdfBranchInv g nodes j y ∧ unfoldFDF g nodes x = fdfLayerCoord g nodes j y :=
  hg.fdfBranchInv_eq_of_mem_Icc (Ioo_subset_Icc_self hx) hxy

/-- For `y ∉ B`, the branch inverse map `j ↦ x_j(y)` is injective on `I(y)`. -/
theorem injOn_fdfBranchInv {y : ℝ} (hy : y ∉ (critValFinset g nodes : Set ℝ)) :
    InjOn (fun j ↦ fdfBranchInv g nodes j y) (fdfIndexSet g nodes y) := by
  intro j₁ hj₁ j₂ hj₂ (heq : fdfBranchInv g nodes j₁ y = fdfBranchInv g nodes j₂ y)
  by_contra hne
  exact disjoint_left.1 (pairwiseDisjoint_fdfCell
    hg.isStrictIntervalSubdivision.isIntervalSubdivision.monotone trivial trivial hne)
    (heq ▸ Ioo_subset_fdfCell nodes j₁ (hg.unfoldFDF_mem_Ioo_of_fdfBranchInv hy hj₁))
    (Ioo_subset_fdfCell nodes j₂ (hg.unfoldFDF_mem_Ioo_of_fdfBranchInv hy hj₂))

/-- For regular `y ∉ B`, `g ⁻¹' {y} ∩ [a, b]` equals the image of `I(y)` under `j ↦ x_j(y)`. -/
theorem preimage_singleton_eq_image_fdfBranchInv {y : ℝ}
    (hy : y ∉ (critValFinset g nodes : Set ℝ)) : g ⁻¹' {y} ∩ Icc a b =
      ↑((fdfIndexSet g nodes y).image (fun j ↦ fdfBranchInv g nodes j y)) := by
  ext x; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, Finset.mem_coe,
    Finset.mem_image]; constructor
  · rintro ⟨rfl, hx⟩; obtain ⟨j, hxj, -⟩ := hg.exists_Ioo_cell_of_notMem_critVal hx hy
    exact ⟨j, mem_fdfIndexSet_iff_exists.mpr ⟨x, Ioo_subset_fdfCell nodes j hxj, rfl⟩,
      (hg.fdfBranchInv_eq_inv_unique hxj rfl).1.symm⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨hg.apply_fdfBranchInv_eq hj, sub_Icc_mem hg j (hg.fdfBranchInv_mem_Icc_cell hj)⟩

/-- For every non-critical `y ∉ B`, `#(g ⁻¹' {y} ∩ [a, b]) = #(I(y))`. -/
theorem ncard_preimage_eq_card_fdfIndexSet {y : ℝ} (hy : y ∉ (critValFinset g nodes : Set ℝ)) :
    (g ⁻¹' {y} ∩ Icc a b).ncard = (fdfIndexSet g nodes y).card := by
  rw [hg.preimage_singleton_eq_image_fdfBranchInv hy, Set.ncard_coe_finset,
    Finset.card_image_of_injOn (hg.injOn_fdfBranchInv hy)]

/-- On `(b_i, b_{i+1})`, `#(g ⁻¹' {y} ∩ [a, b]) = #I(y) = #(g ⁻¹' {c_i} ∩ [a, b])`. -/
theorem ncard_preimage_eq_of_mem_Ioo {i : Fin (critValCount g nodes)} {y : ℝ}
    (hy : y ∈ Ioo (critValSeq g nodes i.castSucc) (critValSeq g nodes i.succ)) :
    (g ⁻¹' {y} ∩ Icc a b).ncard = (fdfIndexSet g nodes y).card ∧
      (g ⁻¹' {y} ∩ Icc a b).ncard = (g ⁻¹' {critValMid g nodes i} ∩ Icc a b).ncard := by
  have hyB := notMem_critValFinset_of_mem_Ioo_critValSeq hy
  rw [hg.ncard_preimage_eq_card_fdfIndexSet hyB,
    hg.ncard_preimage_eq_card_fdfIndexSet (critValMid_notMem_critValFinset g nodes i),
    hg.fdfIndexSet_eq_of_mem_Ioo hy]
  exact ⟨rfl, rfl⟩

/-- Layer superposition telescoping sum: `g(α_j) = g(a) + ∑_{r < j} λ_r`. -/
theorem apply_node_eq_add_sum_fdfDelta (j : Fin (k + 1)) : g (nodes j) = g a +
    ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.val < j.val), fdfDelta g nodes r := by
  induction j using Fin.induction with
  | zero => simp [hg.isStrictIntervalSubdivision.isIntervalSubdivision.apply_zero]
  | succ j ih =>
    have hs : Finset.univ.filter (fun r : Fin k ↦ r.val < j.succ.val) =
        insert j (Finset.univ.filter (fun r : Fin k ↦ r.val < j.castSucc.val)) := by
      ext r; simp [Fin.ext_iff]; omega
    rw [hs, Finset.sum_insert (by simp)]; simp only [Fin.val_castSucc] at ih ⊢
    rw [fdfDelta_apply]; linarith

end WithHG
end IsFoldingDomainFunction
end FDF

/-! ### Critical-value fiber partition and crossing counting rules (with errata repair) -/

/-- Interior critical nodes `α_r` (`0 < r < k`) with `g(α_r) = y` that are local minima. -/
noncomputable def critInteriorMinSet (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) (y : ℝ) :
    Finset (Fin (k + 1)) := by
  classical exact Finset.univ.filter fun r : Fin (k + 1) ↦
    0 < r.val ∧ r.val < k ∧ g (nodes r) = y ∧ IsLocalMin g (nodes r)

/-- Definitional expansion of `critInteriorMinSet`. -/
theorem critInteriorMinSet_def (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) (y : ℝ) :
    critInteriorMinSet g nodes y = by
      classical
      exact Finset.univ.filter (fun r : Fin (k + 1) ↦
        0 < r.val ∧ r.val < k ∧ g (nodes r) = y ∧ IsLocalMin g (nodes r)) := by rfl

/-- Membership characterization for `critInteriorMinSet`. -/
@[simp] theorem mem_critInteriorMinSet_iff {g : ℝ → ℝ} {k : ℕ} {nodes : Fin (k + 1) → ℝ} {y : ℝ}
    {r : Fin (k + 1)} : r ∈ critInteriorMinSet g nodes y ↔
      0 < r.val ∧ r.val < k ∧ g (nodes r) = y ∧ IsLocalMin g (nodes r) := by
  classical simp [critInteriorMinSet_def]

/-- Interior critical nodes `α_r` (`0 < r < k`) with `g(α_r) = y` that are local maxima. -/
noncomputable def critInteriorMaxSet (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) (y : ℝ) :
    Finset (Fin (k + 1)) := by
  classical exact Finset.univ.filter fun r : Fin (k + 1) ↦
    0 < r.val ∧ r.val < k ∧ g (nodes r) = y ∧ IsLocalMax g (nodes r)

/-- Definitional expansion of `critInteriorMaxSet`. -/
theorem critInteriorMaxSet_def (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) (y : ℝ) :
    critInteriorMaxSet g nodes y = by
      classical
      exact Finset.univ.filter (fun r : Fin (k + 1) ↦
        0 < r.val ∧ r.val < k ∧ g (nodes r) = y ∧ IsLocalMax g (nodes r)) := by rfl

/-- Membership characterization for `critInteriorMaxSet`. -/
@[simp] theorem mem_critInteriorMaxSet_iff {g : ℝ → ℝ} {k : ℕ} {nodes : Fin (k + 1) → ℝ} {y : ℝ}
    {r : Fin (k + 1)} : r ∈ critInteriorMaxSet g nodes y ↔
      0 < r.val ∧ r.val < k ∧ g (nodes r) = y ∧ IsLocalMax g (nodes r) := by
  classical simp [critInteriorMaxSet_def]

/-- Regular preimage points `x ∈ [α_0, α_k]` with `g(x) = y` and `x ∉ {α_0, …, α_k}`. -/
noncomputable def regularPreimageSet (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) (y : ℝ) :
    Finset ℝ := by
  classical exact if h : ({x ∈ Icc (nodes 0) (nodes (Fin.last k)) |
    g x = y ∧ ∀ r : Fin (k + 1), x ≠ nodes r}).Finite then h.toFinset else ∅

/-- Definitional expansion of `regularPreimageSet`. -/
theorem regularPreimageSet_def (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) (y : ℝ) :
    regularPreimageSet g nodes y = by
      classical
      exact if h : ({x ∈ Icc (nodes 0) (nodes (Fin.last k)) |
        g x = y ∧ ∀ r : Fin (k + 1), x ≠ nodes r}).Finite then h.toFinset else ∅ := by rfl

/-- Boundary nodes `r ∈ {0, Fin.last k}` with `g(α_r) = y` that are local minima on `[a, b]`. -/
noncomputable def endpointMinSet (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) (y : ℝ) :
    Finset (Fin (k + 1)) := by
  classical exact Finset.univ.filter fun r : Fin (k + 1) ↦
    (r = 0 ∨ r = Fin.last k) ∧ g (nodes r) = y ∧
      IsLocalMinOn g (Icc (nodes 0) (nodes (Fin.last k))) (nodes r)

/-- Definitional expansion of `endpointMinSet`. -/
theorem endpointMinSet_def (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) (y : ℝ) :
    endpointMinSet g nodes y = by
      classical
      exact Finset.univ.filter (fun r : Fin (k + 1) ↦
        (r = 0 ∨ r = Fin.last k) ∧ g (nodes r) = y ∧
          IsLocalMinOn g (Icc (nodes 0) (nodes (Fin.last k))) (nodes r)) := by rfl

/-- Membership characterization for `endpointMinSet`. -/
@[simp] theorem mem_endpointMinSet_iff {g : ℝ → ℝ} {k : ℕ} {nodes : Fin (k + 1) → ℝ} {y : ℝ}
    {r : Fin (k + 1)} : r ∈ endpointMinSet g nodes y ↔ (r = 0 ∨ r = Fin.last k) ∧
      g (nodes r) = y ∧ IsLocalMinOn g (Icc (nodes 0) (nodes (Fin.last k))) (nodes r) := by
  classical simp [endpointMinSet_def]

/-- Boundary nodes `r ∈ {0, Fin.last k}` with `g(α_r) = y` that are local maxima on `[a, b]`. -/
noncomputable def endpointMaxSet (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) (y : ℝ) :
    Finset (Fin (k + 1)) := by
  classical exact Finset.univ.filter fun r : Fin (k + 1) ↦
    (r = 0 ∨ r = Fin.last k) ∧ g (nodes r) = y ∧
      IsLocalMaxOn g (Icc (nodes 0) (nodes (Fin.last k))) (nodes r)

/-- Definitional expansion of `endpointMaxSet`. -/
theorem endpointMaxSet_def (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) (y : ℝ) :
    endpointMaxSet g nodes y = by
      classical
      exact Finset.univ.filter (fun r : Fin (k + 1) ↦
        (r = 0 ∨ r = Fin.last k) ∧ g (nodes r) = y ∧
          IsLocalMaxOn g (Icc (nodes 0) (nodes (Fin.last k))) (nodes r)) := by rfl

/-- Membership characterization for `endpointMaxSet`. -/
@[simp] theorem mem_endpointMaxSet_iff {g : ℝ → ℝ} {k : ℕ} {nodes : Fin (k + 1) → ℝ} {y : ℝ}
    {r : Fin (k + 1)} : r ∈ endpointMaxSet g nodes y ↔ (r = 0 ∨ r = Fin.last k) ∧
      g (nodes r) = y ∧ IsLocalMaxOn g (Icc (nodes 0) (nodes (Fin.last k))) (nodes r) := by
  classical simp [endpointMaxSet_def]

namespace IsFoldingDomainFunction

private lemma disjoint_of_int_end {k : ℕ} {A B : Finset (Fin (k + 1))}
    (hA : ∀ r ∈ A, 0 < r.val ∧ r.val < k) (hB : ∀ r ∈ B, r = 0 ∨ r = Fin.last k) :
    Disjoint A B := Finset.disjoint_left.mpr fun r hrA hrB ↦ by
  obtain ⟨h1, h2⟩ := hA r hrA; rcases hB r hrB with rfl | rfl <;> simp_all

section Crossing
variable {g : ℝ → ℝ} {k : ℕ} {a b : ℝ} {nodes : Fin (k + 1) → ℝ}
variable (hg : IsFoldingDomainFunction g a b nodes)
include hg

/-- Membership in `regularPreimageSet g nodes y` for a folding domain function. -/
theorem mem_regularPreimageSet_iff {y x : ℝ} : x ∈ regularPreimageSet g nodes y ↔
    x ∈ Icc a b ∧ g x = y ∧ ∀ r : Fin (k + 1), x ≠ nodes r := by
  have hIcc : Icc (nodes 0) (nodes (Fin.last k)) = Icc a b := by
    rw [hg.isStrictIntervalSubdivision.isIntervalSubdivision.apply_zero,
      hg.isStrictIntervalSubdivision.isIntervalSubdivision.apply_last]
  have hfin : ({x ∈ Icc (nodes 0) (nodes (Fin.last k)) |
      g x = y ∧ ∀ r : Fin (k + 1), x ≠ nodes r}).Finite :=
    (Dynamics.finite_fiber_inter_Icc_of_strict_laps hg.one_le
      hg.isStrictIntervalSubdivision.isIntervalSubdivision hg.strictMonoOn_or_strictAntiOn_cell
      y).subset fun z hz ↦ by rw [hIcc] at hz; exact ⟨hz.1, hz.2.1⟩
  rw [regularPreimageSet_def]; split_ifs; simp [hIcc]

private lemma not_isLocalMin_right (j : Fin k) (hp : 0 < fdfDelta g nodes j)
    (h : ∀ᶠ x in 𝓝[<] (nodes j.succ), g (nodes j.succ) ≤ g x) : False := by
  obtain ⟨x, hx, hl⟩ := (Filter.Eventually.and
    (Ioo_mem_nhdsLT (hg.isStrictIntervalSubdivision.apply_castSucc_lt_succ j)) h).exists
  exact ((hg.strictMonoOn_of_fdfDelta_pos hp) ⟨hx.1.le, hx.2.le⟩
    ⟨(hg.isStrictIntervalSubdivision.apply_castSucc_lt_succ j).le, le_rfl⟩ hx.2).not_ge hl

private lemma not_isLocalMin_left (j : Fin k) (hn : fdfDelta g nodes j < 0)
    (h : ∀ᶠ x in 𝓝[>] (nodes j.castSucc), g (nodes j.castSucc) ≤ g x) : False := by
  obtain ⟨x, hx, hl⟩ := (Filter.Eventually.and
    (Ioo_mem_nhdsGT (hg.isStrictIntervalSubdivision.apply_castSucc_lt_succ j)) h).exists
  exact ((hg.strictAntiOn_of_fdfDelta_neg hn)
    ⟨le_rfl, (hg.isStrictIntervalSubdivision.apply_castSucc_lt_succ j).le⟩
    ⟨hx.1.le, hx.2.le⟩ hx.1).not_ge hl

private lemma isLocalMin_node_iff {r : Fin (k + 1)} (hr0 : 0 < r.val) (hrk : r.val < k) :
    IsLocalMin g (nodes r) ↔ fdfDelta g nodes ⟨r.val - 1, by omega⟩ < 0 := by
  let j₀ : Fin k := ⟨r.val - 1, by omega⟩; let j₁ : Fin k := ⟨r.val, hrk⟩
  have hj₀ : j₀.succ = r := Fin.ext (by dsimp [j₀]; omega)
  constructor
  · intro hm; by_contra hn; exact hg.not_isLocalMin_right j₀
      (lt_of_le_of_ne (not_lt.mp hn) (hg.fdfDelta_ne_zero j₀).symm)
      (hj₀ ▸ hm.filter_mono nhdsWithin_le_nhds)
  · intro hn
    have heq : (⟨r.val - 1 + 1, by omega⟩ : Fin k) = j₁ := Fin.ext (by dsimp [j₁]; omega)
    have hp : 0 < fdfDelta g nodes j₁ :=
      pos_of_mul_neg_right (heq ▸ hg.fdfDelta_mul_succ_neg (j := r.val - 1) (by omega)) hn.le
    refine Filter.eventually_of_mem (Ioo_mem_nhds
      (hj₀ ▸ hg.isStrictIntervalSubdivision.apply_castSucc_lt_succ j₀)
      (hg.isStrictIntervalSubdivision.apply_castSucc_lt_succ j₁)) fun x hx ↦ ?_
    rcases le_total x (nodes r) with hl | hg'
    · rw [← hj₀] at hl ⊢
      exact (hg.strictAntiOn_of_fdfDelta_neg hn).antitoneOn ⟨hx.1.le, hl⟩
        ⟨(hg.isStrictIntervalSubdivision.apply_castSucc_lt_succ j₀).le, le_rfl⟩ hl
    · exact (hg.strictMonoOn_of_fdfDelta_pos hp).monotoneOn
        ⟨le_rfl, (hg.isStrictIntervalSubdivision.apply_castSucc_lt_succ j₁).le⟩
        ⟨hg', hx.2.le⟩ hg'

private lemma isLocalMinOn_zero_iff :
    IsLocalMinOn g (Icc (nodes 0) (nodes (Fin.last k))) (nodes 0) ↔
      0 < fdfDelta g nodes ⟨0, hg.one_le⟩ := by
  let j₀ : Fin k := ⟨0, hg.one_le⟩
  have hlt0 := hg.isStrictIntervalSubdivision.apply_castSucc_lt_succ j₀
  have hlelast := hg.isStrictIntervalSubdivision.strictMono.monotone (Fin.le_last j₀.succ)
  constructor
  · intro hm; by_contra hn; exact hg.not_isLocalMin_left j₀
      (lt_of_le_of_ne (not_lt.mp hn) (hg.fdfDelta_ne_zero j₀))
      (hm.filter_mono (nhdsWithin_le_iff.mpr
        (mem_of_superset (Ioo_mem_nhdsGT (hlt0.trans_le hlelast)) Ioo_subset_Icc_self)))
  · intro hp; exact Filter.eventually_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds hlt0)) self_mem_nhdsWithin) fun _ hx ↦
      (hg.strictMonoOn_of_fdfDelta_pos hp).monotoneOn ⟨le_rfl, hlt0.le⟩ ⟨hx.2.1, hx.1.le⟩ hx.2.1

private lemma isLocalMinOn_last_iff :
    IsLocalMinOn g (Icc (nodes 0) (nodes (Fin.last k))) (nodes (Fin.last k)) ↔
      fdfDelta g nodes ⟨k - 1, Nat.sub_lt hg.one_le zero_lt_one⟩ < 0 := by
  let jlast : Fin k := ⟨k - 1, Nat.sub_lt hg.one_le zero_lt_one⟩
  have hk1 := hg.one_le; have hjlast : jlast.succ = Fin.last k := Fin.ext (by dsimp [jlast]; omega)
  have hlt1 : nodes jlast.castSucc < nodes (Fin.last k) :=
    hjlast ▸ hg.isStrictIntervalSubdivision.apply_castSucc_lt_succ jlast
  have h0le := hg.isStrictIntervalSubdivision.strictMono.monotone (Fin.zero_le jlast.castSucc)
  constructor
  · intro hm; by_contra hn; exact hg.not_isLocalMin_right jlast
      (lt_of_le_of_ne (not_lt.mp hn) (hg.fdfDelta_ne_zero jlast).symm)
      (hjlast ▸ hm.filter_mono (nhdsWithin_le_iff.mpr
        (mem_of_superset (Ioo_mem_nhdsLT (h0le.trans_lt hlt1)) Ioo_subset_Icc_self)))
  · intro hn; refine Filter.eventually_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds hlt1)) self_mem_nhdsWithin) fun x hx ↦ ?_
    rw [← hjlast]; exact (hg.strictAntiOn_of_fdfDelta_neg hn).antitoneOn
      ⟨hx.1.le, hjlast.symm ▸ hx.2.2⟩
      ⟨(hg.isStrictIntervalSubdivision.apply_castSucc_lt_succ jlast).le, le_rfl⟩
      (hjlast.symm ▸ hx.2.2)

private lemma isLocalMax_node_iff {r : Fin (k + 1)} (hr0 : 0 < r.val) (hrk : r.val < k) :
    IsLocalMax g (nodes r) ↔ 0 < fdfDelta g nodes ⟨r.val - 1, by omega⟩ := by
  have h := hg.neg.isLocalMin_node_iff hr0 hrk; simp only [fdfDelta_apply, Pi.neg_apply] at h ⊢
  exact ⟨fun hm ↦ by linarith [h.mp hm.neg], fun hp ↦ by simpa using (h.mpr (by linarith)).neg⟩

private lemma isLocalMaxOn_zero_iff :
    IsLocalMaxOn g (Icc (nodes 0) (nodes (Fin.last k))) (nodes 0) ↔
      fdfDelta g nodes ⟨0, hg.one_le⟩ < 0 := by
  have h := hg.neg.isLocalMinOn_zero_iff; simp only [fdfDelta_apply, Pi.neg_apply] at h ⊢
  exact ⟨fun hm ↦ by linarith [h.mp hm.neg], fun hn ↦ by simpa using (h.mpr (by linarith)).neg⟩

private lemma isLocalMaxOn_last_iff :
    IsLocalMaxOn g (Icc (nodes 0) (nodes (Fin.last k))) (nodes (Fin.last k)) ↔
      0 < fdfDelta g nodes ⟨k - 1, Nat.sub_lt hg.one_le zero_lt_one⟩ := by
  have h := hg.neg.isLocalMinOn_last_iff; simp only [fdfDelta_apply, Pi.neg_apply] at h ⊢
  exact ⟨fun hm ↦ by linarith [h.mp hm.neg], fun hp ↦ by simpa using (h.mpr (by linarith)).neg⟩

/-- Partition of `g ⁻¹' {y} ∩ [a, b]` into the five disjoint sets `C_m, C_M, R, E_m, E_M`. -/
theorem preimage_eq_union_five_sets (y : ℝ) : g ⁻¹' {y} ∩ Icc a b =
    ↑((critInteriorMinSet g nodes y).image nodes) ∪
      ↑((critInteriorMaxSet g nodes y).image nodes) ∪ ↑(regularPreimageSet g nodes y) ∪
      ↑((endpointMinSet g nodes y).image nodes) ∪
      ↑((endpointMaxSet g nodes y).image nodes) := by
  ext x; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_union, Finset.mem_coe,
    Finset.mem_image, mem_critInteriorMinSet_iff, mem_critInteriorMaxSet_iff,
    hg.mem_regularPreimageSet_iff, mem_endpointMinSet_iff, mem_endpointMaxSet_iff]; constructor
  · rintro ⟨rfl, hx⟩; by_cases hnode : ∃ r : Fin (k + 1), x = nodes r
    · obtain ⟨r, rfl⟩ := hnode
      rcases eq_or_lt_of_le (Nat.zero_le r.val) with h0 | hr0
      · have hr : r = 0 := Fin.ext h0.symm
        rcases lt_or_gt_of_ne (hg.fdfDelta_ne_zero ⟨0, hg.one_le⟩) with hn | hp
        · exact Or.inr ⟨r, ⟨Or.inl hr, rfl, hr ▸ hg.isLocalMaxOn_zero_iff.mpr hn⟩, rfl⟩
        · exact Or.inl (Or.inr ⟨r, ⟨Or.inl hr, rfl, hr ▸ hg.isLocalMinOn_zero_iff.mpr hp⟩, rfl⟩)
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp r.isLt) with hk | hrk
        · have hr : r = Fin.last k := Fin.ext hk
          rcases lt_or_gt_of_ne (hg.fdfDelta_ne_zero ⟨k - 1, Nat.sub_lt hg.one_le zero_lt_one⟩)
            with hn | hp
          · exact Or.inl (Or.inr ⟨r, ⟨Or.inr hr, rfl, hr ▸ hg.isLocalMinOn_last_iff.mpr hn⟩, rfl⟩)
          · exact Or.inr ⟨r, ⟨Or.inr hr, rfl, hr ▸ hg.isLocalMaxOn_last_iff.mpr hp⟩, rfl⟩
        · rcases lt_or_gt_of_ne (hg.fdfDelta_ne_zero ⟨r.val - 1, by omega⟩) with hn | hp
          · exact Or.inl (Or.inl (Or.inl (Or.inl
              ⟨r, ⟨hr0, hrk, rfl, (hg.isLocalMin_node_iff hr0 hrk).mpr hn⟩, rfl⟩)))
          · exact Or.inl (Or.inl (Or.inl (Or.inr
              ⟨r, ⟨hr0, hrk, rfl, (hg.isLocalMax_node_iff hr0 hrk).mpr hp⟩, rfl⟩)))
    · push Not at hnode; exact Or.inl (Or.inl (Or.inr ⟨hx, rfl, hnode⟩))
  · have hsub := hg.isStrictIntervalSubdivision.isIntervalSubdivision
    rintro ((((⟨r, ⟨_, _, hgy, _⟩, rfl⟩ | ⟨r, ⟨_, _, hgy, _⟩, rfl⟩) | ⟨hx, hgx, _⟩) |
        ⟨r, ⟨_, hgy, _⟩, rfl⟩) | ⟨r, ⟨_, hgy, _⟩, rfl⟩) <;>
      first | exact ⟨hgy, hsub.mem_Icc r⟩ | exact ⟨hgx, hx⟩

/-- Fiber cardinality decomposition `#(g ⁻¹' {y} ∩ [a, b]) = #C_m + #C_M + #R + #E_m + #E_M`. -/
theorem ncard_preimage_eq_sum_five_sets (y : ℝ) : (g ⁻¹' {y} ∩ Icc a b).ncard =
    (critInteriorMinSet g nodes y).card + (critInteriorMaxSet g nodes y).card +
      (regularPreimageSet g nodes y).card + (endpointMinSet g nodes y).card +
      (endpointMaxSet g nodes y).card := by
  have hcmM : Disjoint (critInteriorMinSet g nodes y) (critInteriorMaxSet g nodes y) :=
    Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      rw [mem_critInteriorMinSet_iff] at h1; rw [mem_critInteriorMaxSet_iff] at h2
      exact ((hg.isLocalMin_node_iff h1.1 h1.2.1).mp h1.2.2.2).asymm
        ((hg.isLocalMax_node_iff h2.1 h2.2.1).mp h2.2.2.2)
  have hemM : Disjoint (endpointMinSet g nodes y) (endpointMaxSet g nodes y) :=
    Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      rw [mem_endpointMinSet_iff] at h1; rw [mem_endpointMaxSet_iff] at h2
      rcases h1.1 with rfl | rfl
      · exact (hg.isLocalMinOn_zero_iff.mp h1.2.2).asymm (hg.isLocalMaxOn_zero_iff.mp h2.2.2)
      · exact (hg.isLocalMinOn_last_iff.mp h1.2.2).asymm (hg.isLocalMaxOn_last_iff.mp h2.2.2)
  have hIE : Disjoint (critInteriorMinSet g nodes y ∪ critInteriorMaxSet g nodes y)
      (endpointMinSet g nodes y ∪ endpointMaxSet g nodes y) := disjoint_of_int_end
    (fun r h ↦ (Finset.mem_union.mp h).elim
      (fun h ↦ ⟨(mem_critInteriorMinSet_iff.mp h).1, (mem_critInteriorMinSet_iff.mp h).2.1⟩)
      (fun h ↦ ⟨(mem_critInteriorMaxSet_iff.mp h).1, (mem_critInteriorMaxSet_iff.mp h).2.1⟩))
    (fun r h ↦ (Finset.mem_union.mp h).elim
      (fun h ↦ (mem_endpointMinSet_iff.mp h).1) (fun h ↦ (mem_endpointMaxSet_iff.mp h).1))
  classical
  have hset : g ⁻¹' {y} ∩ Icc a b =
      ↑(((critInteriorMinSet g nodes y ∪ critInteriorMaxSet g nodes y) ∪
        (endpointMinSet g nodes y ∪ endpointMaxSet g nodes y)).image nodes ∪
        regularPreimageSet g nodes y) := by
    rw [hg.preimage_eq_union_five_sets]; simp only [Finset.image_union, Finset.coe_union]; ac_rfl
  have hR : Disjoint (((critInteriorMinSet g nodes y ∪ critInteriorMaxSet g nodes y) ∪
      (endpointMinSet g nodes y ∪ endpointMaxSet g nodes y)).image nodes)
      (regularPreimageSet g nodes y) := Finset.disjoint_left.mpr fun _ hxS hxR ↦ by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hxS
    exact ((hg.mem_regularPreimageSet_iff).mp hxR).2.2 r rfl
  rw [hset, Set.ncard_coe_finset, Finset.card_union_of_disjoint hR,
    Finset.card_image_of_injective _ hg.isStrictIntervalSubdivision.strictMono.injective,
    Finset.card_union_of_disjoint hIE, Finset.card_union_of_disjoint hcmM,
    Finset.card_union_of_disjoint hemM]; ring

private lemma regularPreimageSet_card_eq (bval : ℝ) : (regularPreimageSet g nodes bval).card =
    (Finset.univ.filter fun j : Fin k ↦
      min (g (nodes j.castSucc)) (g (nodes j.succ)) < bval ∧
        bval < max (g (nodes j.castSucc)) (g (nodes j.succ))).card := by
  classical
  let cells := Finset.univ.filter fun j : Fin k ↦
    min (g (nodes j.castSucc)) (g (nodes j.succ)) < bval ∧
      bval < max (g (nodes j.castSucc)) (g (nodes j.succ))
  have get_open : ∀ j : Fin k, min (g (nodes j.castSucc)) (g (nodes j.succ)) < bval →
      bval < max (g (nodes j.castSucc)) (g (nodes j.succ)) →
      fdfBranchInv g nodes j bval ∈ Ioo (nodes j.castSucc) (nodes j.succ) ∧
        g (fdfBranchInv g nodes j bval) = bval := fun j hlo hhi ↦ by
    obtain ⟨x, hx, rfl⟩ := exists_Ioo_eq_of_between hg j hlo hhi
    exact ⟨(hg.fdfBranchInv_eq_inv_unique hx rfl).1 ▸ hx,
      (hg.fdfBranchInv_eq_inv_unique hx rfl).1 ▸ rfl⟩
  have hbij : regularPreimageSet g nodes bval =
      cells.image (fun j ↦ fdfBranchInv g nodes j bval) := by
    ext x; simp only [hg.mem_regularPreimageSet_iff, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, cells]; constructor
    · rintro ⟨hx, rfl, hnot⟩; obtain ⟨j, hj, -⟩ := existsUnique_mem_fdfCell
        hg.isStrictIntervalSubdivision.isIntervalSubdivision hg.one_le hx
      have hxI := fdfCell_subset_Icc j hj
      have ho : x ∈ Ioo (nodes j.castSucc) (nodes j.succ) :=
        ⟨lt_of_le_of_ne hxI.1 fun h ↦ hnot j.castSucc h.symm,
         lt_of_le_of_ne hxI.2 fun h ↦ hnot j.succ h⟩
      exact ⟨j, mem_Ioo_endpoints_of_mem_Ioo hg ho, (hg.fdfBranchInv_eq_inv_unique ho rfl).1.symm⟩
    · rintro ⟨j, ⟨hlo, hhi⟩, rfl⟩; obtain ⟨ho, hgx⟩ := get_open j hlo hhi
      refine ⟨sub_Icc_mem hg j (Ioo_subset_Icc_self ho), hgx, fun r heq ↦ ?_⟩
      have h1 : j.val < r.val := hg.isStrictIntervalSubdivision.strictMono.lt_iff_lt.mp (heq ▸ ho.1)
      have h2 : r.val < j.val + 1 :=
        hg.isStrictIntervalSubdivision.strictMono.lt_iff_lt.mp (heq ▸ ho.2)
      omega
  rw [hbij, Finset.card_image_of_injOn]
  intro j₁ hj₁ j₂ hj₂ (heq : fdfBranchInv g nodes j₁ bval = fdfBranchInv g nodes j₂ bval)
  rw [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂; by_contra hne
  exact disjoint_left.1 (pairwiseDisjoint_fdfCell
    hg.isStrictIntervalSubdivision.isIntervalSubdivision.monotone trivial trivial hne)
    (heq ▸ Ioo_subset_fdfCell nodes j₁ (get_open j₁ hj₁.2.1 hj₁.2.2).1)
    (Ioo_subset_fdfCell nodes j₂ (get_open j₂ hj₂.2.1 hj₂.2.2).1)

private lemma mem_minNodes_iff {bval : ℝ} {r : Fin (k + 1)} :
    (r ∈ critInteriorMinSet g nodes bval ∨ r ∈ endpointMinSet g nodes bval) ↔
      g (nodes r) = bval ∧ (∀ hr : r.val < k, 0 < fdfDelta g nodes ⟨r.val, hr⟩) ∧
        (∀ hr : 0 < r.val, fdfDelta g nodes ⟨r.val - 1, by omega⟩ < 0) := by
  simp only [mem_critInteriorMinSet_iff, mem_endpointMinSet_iff]
  rcases eq_or_lt_of_le (Nat.zero_le r.val) with h0 | hr0
  · obtain rfl : r = 0 := Fin.ext h0.symm
    simp only [Fin.val_zero, lt_self_iff_false, false_and, true_or, true_and, IsEmpty.forall_iff,
      and_true, false_or, hg.isLocalMinOn_zero_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2 hg.one_le⟩⟩
  · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp r.isLt) with hk | hrk
    · obtain rfl : r = Fin.last k := Fin.ext hk
      simp only [Fin.val_last, lt_self_iff_false, and_false, false_and, or_true, true_and,
        IsEmpty.forall_iff, true_and, false_or, hg.isLocalMinOn_last_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2 hg.one_le⟩⟩
    · have hne0 : r ≠ 0 := fun h ↦ by subst h; simp at hr0
      have hnek : r ≠ Fin.last k := fun h ↦ by subst h; simp at hrk
      have heq : (⟨r.val - 1 + 1, by omega⟩ : Fin k) = ⟨r.val, hrk⟩ := Fin.ext (by simp; omega)
      have hm := heq ▸ hg.fdfDelta_mul_succ_neg (j := r.val - 1) (by omega)
      have hmin := hg.isLocalMin_node_iff hr0 hrk
      constructor
      · rintro (⟨-, -, h1, h2⟩ | ⟨h0, -⟩)
        · have h2' := hmin.mp h2
          exact ⟨h1, fun _ ↦ pos_of_mul_neg_right hm h2'.le, fun _ ↦ h2'⟩
        · exact absurd h0 (not_or.mpr ⟨hne0, hnek⟩)
      · rintro ⟨h1, _, h3⟩
        exact Or.inl ⟨hr0, hrk, h1, hmin.mpr (h3 hr0)⟩

private lemma card_min_left_cells (bval : ℝ) : (Finset.univ.filter fun j : Fin k ↦
      g (nodes j.castSucc) = bval ∧ 0 < fdfDelta g nodes j).card =
    ((critInteriorMinSet g nodes bval).filter (fun r ↦ r ≠ Fin.last k)).card +
      ((endpointMinSet g nodes bval).filter (fun r ↦ r ≠ Fin.last k)).card := by
  classical
  let L := Finset.univ.filter fun j : Fin k ↦ g (nodes j.castSucc) = bval ∧ 0 < fdfDelta g nodes j
  let R := (critInteriorMinSet g nodes bval ∪ endpointMinSet g nodes bval).filter
    (fun r : Fin (k + 1) ↦ r ≠ Fin.last k)
  have hbij : L.image Fin.castSucc = R := by
    ext r; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, L, R]
    rw [hg.mem_minNodes_iff]; constructor
    · rintro ⟨j, ⟨hgj, hp⟩, rfl⟩
      refine ⟨⟨hgj, fun _ ↦ hp, fun hr0 ↦ ?_⟩, (Fin.castSucc_lt_last j).ne⟩
      have hr0' : 0 < j.val := by simpa using hr0
      have hm := hg.fdfDelta_mul_succ_neg (j := j.val - 1) (by omega)
      have heq : (⟨j.val - 1 + 1, by omega⟩ : Fin k) = j := Fin.ext (by simp; omega)
      rw [heq] at hm
      exact neg_of_mul_neg_left hm hp.le
    · rintro ⟨⟨hgj, hp, _⟩, hne⟩
      have hrk : r.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp r.isLt) fun h ↦ hne (Fin.ext h)
      exact ⟨⟨r.val, hrk⟩, ⟨hgj, hp hrk⟩, rfl⟩
  rw [← Finset.card_image_of_injective L (Fin.castSucc_injective k), hbij]
  dsimp only [R]; rw [Finset.filter_union]
  exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (disjoint_of_int_end
    (fun r h ↦ ⟨(mem_critInteriorMinSet_iff.mp h).1, (mem_critInteriorMinSet_iff.mp h).2.1⟩)
    (fun r h ↦ (mem_endpointMinSet_iff.mp h).1)))

private lemma card_min_right_cells (bval : ℝ) : (Finset.univ.filter fun j : Fin k ↦
      g (nodes j.succ) = bval ∧ fdfDelta g nodes j < 0).card =
    ((critInteriorMinSet g nodes bval).filter (fun r ↦ r ≠ 0)).card +
      ((endpointMinSet g nodes bval).filter (fun r ↦ r ≠ 0)).card := by
  classical
  let L := Finset.univ.filter fun j : Fin k ↦ g (nodes j.succ) = bval ∧ fdfDelta g nodes j < 0
  let R := (critInteriorMinSet g nodes bval ∪ endpointMinSet g nodes bval).filter
    (fun r : Fin (k + 1) ↦ r ≠ 0)
  have hbij : L.image Fin.succ = R := by
    ext r; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, L, R]
    rw [hg.mem_minNodes_iff]; constructor
    · rintro ⟨j, ⟨hgj, hn⟩, rfl⟩
      refine ⟨⟨hgj, fun hrk ↦ ?_, fun _ ↦ by simpa using hn⟩, Fin.succ_ne_zero j⟩
      exact pos_of_mul_neg_right (hg.fdfDelta_mul_succ_neg (j := j.val) hrk) hn.le
    · rintro ⟨⟨hgj, _, hn⟩, hne⟩
      have hr0 : 0 < r.val := Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
      exact ⟨⟨r.val - 1, by omega⟩, ⟨(Fin.ext (by simp; omega) :
        (⟨r.val - 1, by omega⟩ : Fin k).succ = r).symm ▸ hgj, hn hr0⟩, Fin.ext (by simp; omega)⟩
  rw [← Finset.card_image_of_injective L (Fin.succ_injective k), hbij]
  dsimp only [R]; rw [Finset.filter_union]
  exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (disjoint_of_int_end
    (fun r h ↦ ⟨(mem_critInteriorMinSet_iff.mp h).1, (mem_critInteriorMinSet_iff.mp h).2.1⟩)
    (fun r h ↦ (mem_endpointMinSet_iff.mp h).1)))

private lemma card_fdfIndexSet_above_aux (bval y : ℝ)
    (hfilter : fdfIndexSet g nodes y = Finset.univ.filter fun j : Fin k ↦
      min (g (nodes j.castSucc)) (g (nodes j.succ)) ≤ bval ∧
        bval < max (g (nodes j.castSucc)) (g (nodes j.succ))) :
    (fdfIndexSet g nodes y).card = (regularPreimageSet g nodes bval).card +
      2 * (critInteriorMinSet g nodes bval).card + (endpointMinSet g nodes bval).card := by
  classical
  let Rc := Finset.univ.filter fun j : Fin k ↦
    min (g (nodes j.castSucc)) (g (nodes j.succ)) < bval ∧
      bval < max (g (nodes j.castSucc)) (g (nodes j.succ))
  let Lc := Finset.univ.filter fun j : Fin k ↦ g (nodes j.castSucc) = bval ∧ 0 < fdfDelta g nodes j
  let Rrc := Finset.univ.filter fun j : Fin k ↦ g (nodes j.succ) = bval ∧ fdfDelta g nodes j < 0
  have hunion : fdfIndexSet g nodes y = Rc ∪ Lc ∪ Rrc := by
    rw [hfilter]; ext j
    simp only [Finset.mem_union, Rc, Lc, Rrc, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [fdfDelta_apply]
    have hne := hg.fdfDelta_ne_zero j
    rw [fdfDelta_apply] at hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h : g (nodes j.succ) < g (nodes j.castSucc) := sub_neg.mp hlt
      rw [min_eq_right h.le, max_eq_left h.le]; constructor
      · rintro ⟨h1, h2⟩; rcases lt_or_eq_of_le h1 with h1' | h1'
        · exact Or.inl (Or.inl ⟨h1', h2⟩)
        · exact Or.inr ⟨h1', hlt⟩
      · rintro ((⟨h1, h2⟩ | ⟨rfl, _⟩) | ⟨rfl, _⟩); exacts [⟨h1.le, h2⟩, by linarith, ⟨le_rfl, h⟩]
    · have h : g (nodes j.castSucc) < g (nodes j.succ) := sub_pos.mp hgt
      rw [min_eq_left h.le, max_eq_right h.le]; constructor
      · rintro ⟨h1, h2⟩; rcases lt_or_eq_of_le h1 with h1' | h1'
        · exact Or.inl (Or.inl ⟨h1', h2⟩)
        · exact Or.inl (Or.inr ⟨h1', hgt⟩)
      · rintro ((⟨h1, h2⟩ | ⟨rfl, _⟩) | ⟨rfl, _⟩); exacts [⟨h1.le, h2⟩, ⟨le_rfl, h⟩, by linarith]
  have hRL : Disjoint Rc Lc := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    simp only [Rc, Lc, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [fdfDelta_apply] at h2
    have hlt : g (nodes j.castSucc) < g (nodes j.succ) := sub_pos.mp h2.2
    rw [min_eq_left hlt.le] at h1; linarith
  have hRLR : Disjoint (Rc ∪ Lc) Rrc := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    simp only [Finset.mem_union, Rc, Lc, Rrc, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [fdfDelta_apply] at h2
    have hlt : g (nodes j.succ) < g (nodes j.castSucc) := sub_neg.mp h2.2
    rcases h1 with h1 | h1
    · rw [min_eq_right hlt.le] at h1; linarith
    · rw [fdfDelta_apply] at h1; linarith
  rw [hunion, Finset.card_union_of_disjoint hRLR, Finset.card_union_of_disjoint hRL,
    ← hg.regularPreimageSet_card_eq bval, hg.card_min_left_cells bval, hg.card_min_right_cells bval]
  have hI1 : (critInteriorMinSet g nodes bval).filter (fun r ↦ r ≠ Fin.last k) =
      critInteriorMinSet g nodes bval := Finset.filter_true_of_mem fun r hr h ↦ by
    have := (mem_critInteriorMinSet_iff.mp hr).2.1; subst h; simp at this
  have hI2 : (critInteriorMinSet g nodes bval).filter (fun r ↦ r ≠ 0) =
      critInteriorMinSet g nodes bval := Finset.filter_true_of_mem fun r hr h ↦ by
    have := (mem_critInteriorMinSet_iff.mp hr).1; subst h; simp at this
  have hne : (0 : Fin (k + 1)) ≠ Fin.last k := fun h ↦ by
    have := congrArg Fin.val h; simp at this; have := hg.one_le; omega
  have hEE : (endpointMinSet g nodes bval).filter (fun r ↦ r ≠ Fin.last k) =
      (endpointMinSet g nodes bval).filter (fun r ↦ ¬ (r ≠ 0)) :=
    Finset.filter_congr fun r hr ↦ by
      rcases (mem_endpointMinSet_iff.mp hr).1 with rfl | rfl <;> simp [hne, hne.symm]
  have hEC :=
    Finset.card_filter_add_card_filter_not (s := endpointMinSet g nodes bval) (fun r ↦ r ≠ 0)
  rw [← hEE] at hEC; rw [hI1, hI2]; omega

private lemma neg_sets_eq (bval : ℝ) :
    critInteriorMinSet (-g) nodes (-bval) = critInteriorMaxSet g nodes bval ∧
      endpointMinSet (-g) nodes (-bval) = endpointMaxSet g nodes bval ∧
      regularPreimageSet (-g) nodes (-bval) = regularPreimageSet g nodes bval := by
  refine ⟨?_, ?_, ?_⟩
  · ext r; simp only [mem_critInteriorMinSet_iff, mem_critInteriorMaxSet_iff, Pi.neg_apply,
      neg_inj, and_congr_right_iff]
    intro _ _ _; exact ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩
  · ext r; simp only [mem_endpointMinSet_iff, mem_endpointMaxSet_iff, Pi.neg_apply, neg_inj,
      and_congr_right_iff]; intro _ _; exact ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩
  · ext x; simp only [hg.neg.mem_regularPreimageSet_iff, hg.mem_regularPreimageSet_iff,
      Pi.neg_apply, neg_inj]

/-- Right-interval fiber counting formula at `b_i` (`y ∈ (b_i, b_{i+1})`):
`#I(y) = #g⁻¹({b_i}) + #C_m^i - #C_M^i - #E_M^i`. -/
theorem card_fdfIndexSet_right_of_critValSeq {i : Fin (critValCount g nodes)} {y : ℝ}
    (hy : y ∈ Ioo (critValSeq g nodes i.castSucc) (critValSeq g nodes i.succ)) :
    ((fdfIndexSet g nodes y).card : ℤ) =
      ((g ⁻¹' {critValSeq g nodes i.castSucc} ∩ Icc a b).ncard : ℤ) +
        (critInteriorMinSet g nodes (critValSeq g nodes i.castSucc)).card -
        (critInteriorMaxSet g nodes (critValSeq g nodes i.castSucc)).card -
        (endpointMaxSet g nodes (critValSeq g nodes i.castSucc)).card := by
  have hfilter : fdfIndexSet g nodes y = Finset.univ.filter fun j : Fin k ↦
      min (g (nodes j.castSucc)) (g (nodes j.succ)) ≤ critValSeq g nodes i.castSucc ∧
        critValSeq g nodes i.castSucc < max (g (nodes j.castSucc)) (g (nodes j.succ)) := by
    ext j; rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _),
      hg.mem_fdfIndexSet_iff_mem_Ioo_endpoints (notMem_critValFinset_of_mem_Ioo_critValSeq hy),
      mem_Ioo_endpoints_iff_critValSeq_le hy j]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, (critValSeq_strictMono g nodes i.castSucc_lt_succ).trans_le h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, critValSeq_succ_le_of_mem (endpoints_mem_critValFinset g nodes j).2 h2⟩⟩
  have h1 := hg.card_fdfIndexSet_above_aux (critValSeq g nodes i.castSucc) y hfilter
  have h2 := hg.ncard_preimage_eq_sum_five_sets (critValSeq g nodes i.castSucc); omega

/-- Left-interval fiber counting formula at `b_{i+1}` (`y ∈ (b_i, b_{i+1})`):
`#I(y) = #g⁻¹({b_{i+1}}) - #C_m^{i+1} + #C_M^{i+1} - #E_m^{i+1}`. -/
theorem card_fdfIndexSet_left_of_critValSeq {i : Fin (critValCount g nodes)} {y : ℝ}
    (hy : y ∈ Ioo (critValSeq g nodes i.castSucc) (critValSeq g nodes i.succ)) :
    ((fdfIndexSet g nodes y).card : ℤ) =
      ((g ⁻¹' {critValSeq g nodes i.succ} ∩ Icc a b).ncard : ℤ) -
        (critInteriorMinSet g nodes (critValSeq g nodes i.succ)).card +
        (critInteriorMaxSet g nodes (critValSeq g nodes i.succ)).card -
        (endpointMinSet g nodes (critValSeq g nodes i.succ)).card := by
  have hIeq : fdfIndexSet (-g) nodes (-y) = fdfIndexSet g nodes y := by
    ext m; simp only [mem_fdfIndexSet_iff_exists, Pi.neg_apply, neg_inj]
  have hfilter : fdfIndexSet (-g) nodes (-y) = Finset.univ.filter fun j : Fin k ↦
      min ((-g) (nodes j.castSucc)) ((-g) (nodes j.succ)) ≤ -critValSeq g nodes i.succ ∧
        -critValSeq g nodes i.succ < max ((-g) (nodes j.castSucc)) ((-g) (nodes j.succ)) := by
    ext j; rw [hIeq, Finset.mem_filter, and_iff_right (Finset.mem_univ _),
      hg.mem_fdfIndexSet_iff_mem_Ioo_endpoints (notMem_critValFinset_of_mem_Ioo_critValSeq hy),
      mem_Ioo_endpoints_iff_critValSeq_le hy j]
    simp only [Pi.neg_apply, min_neg_neg, max_neg_neg, neg_le_neg_iff, neg_lt_neg_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1.trans_lt (critValSeq_strictMono g nodes i.castSucc_lt_succ)⟩,
      fun ⟨h2, h1⟩ ↦
        ⟨le_critValSeq_castSucc_of_mem (endpoints_mem_critValFinset g nodes j).1 h1, h2⟩⟩
  have h1 := hg.neg.card_fdfIndexSet_above_aux (-critValSeq g nodes i.succ) (-y) hfilter
  obtain ⟨hs1, hs2, hs3⟩ := hg.neg_sets_eq (critValSeq g nodes i.succ)
  rw [hIeq, hs1, hs2, hs3] at h1
  have h2 := hg.ncard_preimage_eq_sum_five_sets (critValSeq g nodes i.succ); omega

/-- Repaired step crossing formula across an interior critical value `b_i` (`0 < i < ℓ`):
`#I(y_R) = #I(y_L) + 2 #C_m^i - 2 #C_M^i + #E_m^i - #E_M^i`. -/
theorem card_fdfIndexSet_crossing {i : ℕ} (hi0 : 0 < i) (hil : i < critValCount g nodes)
    {yL yR : ℝ}
    (hyL : yL ∈ Ioo (critValSeq g nodes (⟨i - 1, by omega⟩ : Fin (critValCount g nodes)).castSucc)
      (critValSeq g nodes (⟨i - 1, by omega⟩ : Fin (critValCount g nodes)).succ))
    (hyR : yR ∈ Ioo (critValSeq g nodes (⟨i, hil⟩ : Fin (critValCount g nodes)).castSucc)
      (critValSeq g nodes (⟨i, hil⟩ : Fin (critValCount g nodes)).succ)) :
    let bval := critValSeq g nodes ⟨i, by omega⟩
    ((fdfIndexSet g nodes yR).card : ℤ) = ((fdfIndexSet g nodes yL).card : ℤ) +
      2 * (critInteriorMinSet g nodes bval).card - 2 * (critInteriorMaxSet g nodes bval).card +
      (endpointMinSet g nodes bval).card - (endpointMaxSet g nodes bval).card := by
  have hR := hg.card_fdfIndexSet_right_of_critValSeq hyR
  have hL := hg.card_fdfIndexSet_left_of_critValSeq hyL
  have hs : (⟨i - 1, by omega⟩ : Fin (critValCount g nodes)).succ = ⟨i, by omega⟩ :=
    Fin.ext (by simp; omega)
  have hsc : (⟨i, hil⟩ : Fin (critValCount g nodes)).castSucc = ⟨i, by omega⟩ := Fin.ext rfl
  rw [hs] at hL; rw [hsc] at hR; dsimp; omega

/-- Repaired step crossing formula specialized to the canonical midpoints `c_i` and `c_{i+1}`. -/
theorem card_fdfIndexSet_critValMid_succ {i : ℕ} (hi0 : 0 < i) (hil : i < critValCount g nodes) :
    let iL : Fin (critValCount g nodes) := ⟨i - 1, by omega⟩
    let iR : Fin (critValCount g nodes) := ⟨i, hil⟩
    let bval := critValSeq g nodes ⟨i, by omega⟩
    ((fdfIndexSet g nodes (critValMid g nodes iR)).card : ℤ) =
      ((fdfIndexSet g nodes (critValMid g nodes iL)).card : ℤ) +
        2 * (critInteriorMinSet g nodes bval).card - 2 * (critInteriorMaxSet g nodes bval).card +
        (endpointMinSet g nodes bval).card - (endpointMaxSet g nodes bval).card :=
  hg.card_fdfIndexSet_crossing hi0 hil (critValMid_mem_Ioo g nodes _)
    (critValMid_mem_Ioo g nodes _)

end Crossing
end IsFoldingDomainFunction
end Papers.arxiv_2308_03455
