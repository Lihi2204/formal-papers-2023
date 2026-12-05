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

public import Papers.arxiv_2308_03455.Defs
public import PaperLib.Dynamics.Interval.PiecewiseMonotone
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Topology.Separation.InvFunOn

/-!
# Folding Domain Functions: Unfolding Map and Cumulative Inverse

Partition cells, branch monotonicity and sign alternation, piecewise-monotone and $C^1$ bridges,
and regularity of `ĝ` (`unfoldFDF`) and `η = ĝ⁻¹` (`invFDF`) (`arXiv:2308.03455`, §2.1).
-/

public section
namespace Papers.arxiv_2308_03455
open Set Filter Topology

/-! ### Cell partition properties -/

private lemma fin_succ_le_castSucc {k : ℕ} {i j : Fin k} (h : i < j) : i.succ ≤ j.castSucc := by
  rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; rw [Fin.lt_def] at h; omega

/-- Every cell `fdfCell nodes j` is contained in `[nodes j.castSucc, nodes j.succ]`. -/
theorem fdfCell_subset_Icc {k : ℕ} {nodes : Fin (k + 1) → ℝ} (j : Fin k) :
    fdfCell nodes j ⊆ Icc (nodes j.castSucc) (nodes j.succ) :=
  if hj : j.val + 1 < k then (fdfCell_of_lt nodes hj).symm ▸ Ico_subset_Icc_self
  else (fdfCell_of_last nodes hj).symm ▸ Subset.rfl

/-- Every cell `fdfCell nodes j` contains `(nodes j.castSucc, nodes j.succ)`. -/
theorem Ioo_subset_fdfCell {k : ℕ} (nodes : Fin (k + 1) → ℝ) (j : Fin k) :
    Ioo (nodes j.castSucc) (nodes j.succ) ⊆ fdfCell nodes j :=
  if hj : j.val + 1 < k then (fdfCell_of_lt nodes hj).symm ▸ Ioo_subset_Ico_self
  else (fdfCell_of_last nodes hj).symm ▸ Ioo_subset_Icc_self

private lemma disjoint_fdfCell_of_lt {k : ℕ} {nodes : Fin (k + 1) → ℝ} (hmono : Monotone nodes)
    {i j : Fin k} (hlt : i < j) : Disjoint (fdfCell nodes i) (fdfCell nodes j) :=
  have hi : i.val + 1 < k := by have := j.isLt; rw [Fin.lt_def] at hlt; omega
  disjoint_left.mpr fun _ hxi hxj ↦ lt_irrefl _ (((fdfCell_of_lt nodes hi ▸ hxi).2.trans_le
    (hmono (fin_succ_le_castSucc hlt))).trans_le (fdfCell_subset_Icc j hxj).1)

/-- The cells `fdfCell nodes j` for a monotone node sequence are pairwise disjoint. -/
theorem pairwiseDisjoint_fdfCell {k : ℕ} {nodes : Fin (k + 1) → ℝ} (hmono : Monotone nodes) :
    (univ : Set (Fin k)).PairwiseDisjoint (fdfCell nodes) := fun _ _ _ _ hij ↦
  (lt_or_gt_of_ne hij).elim (disjoint_fdfCell_of_lt hmono) fun h ↦
    (disjoint_fdfCell_of_lt hmono h).symm

/-- For `1 ≤ k`, the union of all cells `fdfCell nodes j` equals `[a, b]`. -/
theorem iUnion_fdfCell_eq_Icc {k : ℕ} {nodes : Fin (k + 1) → ℝ} {a b : ℝ}
    (hsub : Order.IsIntervalSubdivision nodes a b) (hk : 1 ≤ k) :
    (⋃ j : Fin k, fdfCell nodes j) = Icc a b := by
  refine Subset.antisymm (iUnion_subset fun j ↦ (fdfCell_subset_Icc j).trans
    (Icc_subset_Icc (hsub.mem_Icc j.castSucc).1 (hsub.mem_Icc j.succ).2)) fun x hx ↦ ?_
  rcases eq_or_lt_of_le hx.2 with rfl | hxb
  · let j : Fin k := ⟨k - 1, by omega⟩
    have hlast : j.succ = Fin.last k := Fin.ext (by dsimp [j]; omega)
    exact mem_iUnion.2 ⟨j, by
      rw [fdfCell_of_last nodes (by dsimp [j]; omega), hlast, hsub.apply_last]
      exact ⟨hsub.apply_last ▸ hlast ▸ hsub.apply_castSucc_le_succ j, le_rfl⟩⟩
  · have hxI : x ∈ Ico a b := ⟨hx.1, hxb⟩
    rw [← hsub.iUnion_Ico_castSucc_succ, mem_iUnion] at hxI; obtain ⟨j, hjx⟩ := hxI
    exact mem_iUnion.2 ⟨j, if hj : j.val + 1 < k then (fdfCell_of_lt nodes hj).symm ▸ hjx
      else (fdfCell_of_last nodes hj).symm ▸ Ico_subset_Icc_self hjx⟩

/-- Every `x ∈ [a, b]` belongs to a unique cell `fdfCell nodes j` when `1 ≤ k`. -/
theorem existsUnique_mem_fdfCell {k : ℕ} {nodes : Fin (k + 1) → ℝ} {a b : ℝ}
    (hsub : Order.IsIntervalSubdivision nodes a b) (hk : 1 ≤ k) {x : ℝ} (hx : x ∈ Icc a b) :
    ∃! j : Fin k, x ∈ fdfCell nodes j :=
  let ⟨j, hj⟩ := mem_iUnion.1 ((iUnion_fdfCell_eq_Icc hsub hk).symm ▸ hx)
  ⟨j, hj, fun _ hi ↦ by_contra fun hij ↦ disjoint_left.1
    (pairwiseDisjoint_fdfCell hsub.monotone trivial trivial hij) hi hj⟩

/-- Every cell `fdfCell nodes j` is Borel measurable. -/
theorem measurableSet_fdfCell {k : ℕ} (nodes : Fin (k + 1) → ℝ) (j : Fin k) :
    MeasurableSet (fdfCell nodes j) :=
  if hj : j.val + 1 < k then (fdfCell_of_lt nodes hj).symm ▸ measurableSet_Ico
  else (fdfCell_of_last nodes hj).symm ▸ measurableSet_Icc

/-! ### Cumulative variation recurrences -/

/-- Step recurrence `m_{j+1} = m_j + |λ_j|` for `fdfCumVar`. -/
theorem fdfCumVar_succ (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) (j : Fin k) :
    fdfCumVar g nodes j.succ = fdfCumVar g nodes j.castSucc + |fdfDelta g nodes j| := by
  have hs : Finset.univ.filter (fun r : Fin k ↦ r.val < j.succ.val) =
      insert j (Finset.univ.filter (fun r : Fin k ↦ r.val < j.castSucc.val)) := by
    ext r; simp [Fin.ext_iff]; omega
  rw [fdfCumVar_def, fdfCumVar_def, hs, Finset.sum_insert (by simp), add_comm]

/-- Every cumulative variation node `fdfCumVar g nodes j` is nonnegative. -/
theorem fdfCumVar_nonneg (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) (j : Fin (k + 1)) :
    0 ≤ fdfCumVar g nodes j :=
  fdfCumVar_def g nodes j ▸ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

section FDF
variable {g : ℝ → ℝ} {k : ℕ} {a b : ℝ} {nodes : Fin (k + 1) → ℝ}

private lemma sub_Ioo_subset {s : Fin (k + 1) → ℝ} {c d : ℝ}
    (hs : Order.IsStrictIntervalSubdivision s c d) (j : Fin k) :
    Ioo (s j.castSucc) (s j.succ) ⊆ Ioo c d := Ioo_subset_Ioo
  (hs.isIntervalSubdivision.mem_Icc j.castSucc).1 (hs.isIntervalSubdivision.mem_Icc j.succ).2

private lemma sub_Icc_subset {s : Fin (k + 1) → ℝ} {c d : ℝ}
    (hs : Order.IsStrictIntervalSubdivision s c d) (j : Fin k) :
    Icc (s j.castSucc) (s j.succ) ⊆ Icc c d := Icc_subset_Icc
  (hs.isIntervalSubdivision.mem_Icc j.castSucc).1 (hs.isIntervalSubdivision.mem_Icc j.succ).2

private lemma mem_Ioo_sub {s : Fin (k + 1) → ℝ} {c d : ℝ}
    (h : Order.IsStrictIntervalSubdivision s c d) {j : ℕ} (hj0 : 0 < j) (hjk : j < k) :
    s ⟨j, by omega⟩ ∈ Ioo c d :=
  ⟨h.isIntervalSubdivision.apply_zero ▸ h.strictMono (Fin.lt_def.mpr hj0),
    h.isIntervalSubdivision.apply_last ▸ h.strictMono (Fin.lt_def.mpr hjk)⟩

private lemma not_isLocalExtr_of_mono {f : ℝ → ℝ} {u v w : ℝ} (huv : u < v) (hvw : v < w)
    (he : IsLocalExtr f v) (h1 : StrictMonoOn f (Icc u v)) (h2 : StrictMonoOn f (Icc v w)) :
    False := by
  rcases he with h | h
  · obtain ⟨x, hx, hl⟩ :=
      (Filter.Eventually.and (Ioo_mem_nhdsLT huv) (h.filter_mono nhdsWithin_le_nhds)).exists
    exact (h1 (Ioo_subset_Icc_self hx) ⟨huv.le, le_rfl⟩ hx.2).not_ge hl
  · obtain ⟨y, hy, hl⟩ :=
      (Filter.Eventually.and (Ioo_mem_nhdsGT hvw) (h.filter_mono nhdsWithin_le_nhds)).exists
    exact (h2 ⟨le_rfl, hvw.le⟩ (Ioo_subset_Icc_self hy) hy.1).not_ge hl

private lemma unfoldFDF_eq_on_fdfCell (hmono : Monotone nodes) {j : Fin k} {x : ℝ}
    (hx : x ∈ fdfCell nodes j) :
    unfoldFDF g nodes x = fdfCumVar g nodes j.castSucc + |g x - g (nodes j.castSucc)| := by
  rw [unfoldFDF_def, Finset.sum_eq_single j (fun r _ hrj ↦ by
    simp [show x ∉ fdfCell nodes r from fun hxr ↦
      disjoint_left.1 (pairwiseDisjoint_fdfCell hmono trivial trivial hrj) hxr hx]) (by simp)]
  simp [hx]

section
variable (hg : IsFoldingDomainFunction g a b nodes)
include hg

private lemma sub_lt (j : Fin k) : nodes j.castSucc < nodes j.succ :=
  hg.isStrictIntervalSubdivision.apply_castSucc_lt_succ j

private lemma sub_is : Order.IsIntervalSubdivision nodes a b :=
  hg.isStrictIntervalSubdivision.isIntervalSubdivision

/-! ### Branch strict monotonicity, sign alternation, and upstream bridges -/

namespace IsFoldingDomainFunction

/-- A folding domain function has a nondegenerate domain `a < b`. -/
theorem lt : a < b := hg.isStrictIntervalSubdivision.lt_of_pos hg.one_le

/-- On each open cell `(nodes j.castSucc, nodes j.succ)`, `deriv g` has constant strict sign. -/
theorem deriv_pos_or_neg_on_Ioo (j : Fin k) :
    (∀ x ∈ Ioo (nodes j.castSucc) (nodes j.succ), 0 < deriv g x) ∨
      (∀ x ∈ Ioo (nodes j.castSucc) (nodes j.succ), deriv g x < 0) := by
  by_contra h; push Not at h; obtain ⟨⟨x₁, hx₁, h₁⟩, ⟨x₂, hx₂, h₂⟩⟩ := h
  have hc := (hg.contDiffOn.mono ((sub_Ioo_subset hg.isStrictIntervalSubdivision j).trans
    Ioo_subset_Icc_self)).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  obtain ⟨c, hc, hc0⟩ := isPreconnected_uIcc.intermediate_value left_mem_uIcc right_mem_uIcc
    (hc.mono (ordConnected_Ioo.uIcc_subset hx₁ hx₂))
    (⟨h₁, h₂⟩ : (0 : ℝ) ∈ Icc (deriv g x₁) (deriv g x₂))
  exact hg.deriv_ne_zero j (ordConnected_Ioo.uIcc_subset hx₁ hx₂ hc) hc0

/-- On each closed cell, `g` is strictly monotone or strictly antitone. -/
theorem strictMonoOn_or_strictAntiOn_cell (j : Fin k) :
    StrictMonoOn g (Icc (nodes j.castSucc) (nodes j.succ)) ∨
      StrictAntiOn g (Icc (nodes j.castSucc) (nodes j.succ)) :=
  have hc := hg.contDiffOn.continuousOn.mono (sub_Icc_subset hg.isStrictIntervalSubdivision j)
  (hg.deriv_pos_or_neg_on_Ioo j).elim
    (fun hp ↦ Or.inl (strictMonoOn_of_deriv_pos (convex_Icc _ _) hc (by rwa [interior_Icc])))
    (fun hn ↦ Or.inr (strictAntiOn_of_deriv_neg (convex_Icc _ _) hc (by rwa [interior_Icc])))

/-- Every branch increment `fdfDelta g nodes j` is nonzero. -/
theorem fdfDelta_ne_zero (j : Fin k) : fdfDelta g nodes j ≠ 0 := by
  have h := sub_lt hg j; rw [fdfDelta_apply]
  exact (hg.strictMonoOn_or_strictAntiOn_cell j).elim
    (fun hm ↦ sub_ne_zero.mpr (hm ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩ h).ne')
    (fun ha ↦ sub_ne_zero.mpr (ha ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩ h).ne)

/-- Strict monotonicity of `g` on the closed cell implies positive branch increment. -/
theorem fdfDelta_pos_of_strictMonoOn {j : Fin k}
    (hm : StrictMonoOn g (Icc (nodes j.castSucc) (nodes j.succ))) : 0 < fdfDelta g nodes j :=
  fdfDelta_apply g nodes j ▸
    sub_pos.mpr (hm ⟨le_rfl, (sub_lt hg j).le⟩ ⟨(sub_lt hg j).le, le_rfl⟩ (sub_lt hg j))

/-- Strict antitonicity of `g` on the closed cell implies negative branch increment. -/
theorem fdfDelta_neg_of_strictAntiOn {j : Fin k}
    (ha : StrictAntiOn g (Icc (nodes j.castSucc) (nodes j.succ))) : fdfDelta g nodes j < 0 :=
  fdfDelta_apply g nodes j ▸
    sub_neg.mpr (ha ⟨le_rfl, (sub_lt hg j).le⟩ ⟨(sub_lt hg j).le, le_rfl⟩ (sub_lt hg j))

/-- Positive branch increment implies `g` is strictly increasing on the closed cell. -/
theorem strictMonoOn_of_fdfDelta_pos {j : Fin k} (hp : 0 < fdfDelta g nodes j) :
    StrictMonoOn g (Icc (nodes j.castSucc) (nodes j.succ)) :=
  (hg.strictMonoOn_or_strictAntiOn_cell j).resolve_right fun ha ↦
    hp.asymm (hg.fdfDelta_neg_of_strictAntiOn ha)

/-- Negative branch increment implies `g` is strictly decreasing on the closed cell. -/
theorem strictAntiOn_of_fdfDelta_neg {j : Fin k} (hn : fdfDelta g nodes j < 0) :
    StrictAntiOn g (Icc (nodes j.castSucc) (nodes j.succ)) :=
  (hg.strictMonoOn_or_strictAntiOn_cell j).resolve_left fun hm ↦
    hn.asymm (hg.fdfDelta_pos_of_strictMonoOn hm)

/-- `Real.sign (fdfDelta g nodes j) * fdfDelta g nodes j = |fdfDelta g nodes j|`. -/
theorem sign_fdfDelta_mul_self (j : Fin k) :
    Real.sign (fdfDelta g nodes j) * fdfDelta g nodes j = |fdfDelta g nodes j| :=
  (lt_or_gt_of_ne (hg.fdfDelta_ne_zero j)).elim
    (fun hn ↦ by rw [Real.sign_of_neg hn, abs_of_neg hn, neg_one_mul])
    (fun hp ↦ by rw [Real.sign_of_pos hp, abs_of_pos hp, one_mul])

/-- `|Real.sign (fdfDelta g nodes j)| = 1`. -/
theorem abs_sign_fdfDelta (j : Fin k) : |Real.sign (fdfDelta g nodes j)| = 1 :=
  (lt_or_gt_of_ne (hg.fdfDelta_ne_zero j)).elim
    (fun hn ↦ by rw [Real.sign_of_neg hn, abs_neg, abs_one])
    (fun hp ↦ by rw [Real.sign_of_pos hp, abs_one])

/-- Adjacent branch increments of a folding domain function strictly alternate in sign. -/
theorem fdfDelta_mul_succ_neg {j : ℕ} (hj : j + 1 < k) :
    fdfDelta g nodes ⟨j, by omega⟩ * fdfDelta g nodes ⟨j + 1, hj⟩ < 0 := by
  let j₀ : Fin k := ⟨j, by omega⟩; let j₁ : Fin k := ⟨j + 1, hj⟩
  rcases lt_or_gt_of_ne (hg.fdfDelta_ne_zero j₀) with hn0 | hp0 <;>
    rcases lt_or_gt_of_ne (hg.fdfDelta_ne_zero j₁) with hn1 | hp1
  · exact (not_isLocalExtr_of_mono (sub_lt hg j₀) (sub_lt hg j₁)
      ((hg.isLocalExtr (Nat.succ_pos j) hj).elim (fun h ↦ Or.inr h.neg) (fun h ↦ Or.inl h.neg))
      (fun _ hx _ hy h ↦ neg_lt_neg (hg.strictAntiOn_of_fdfDelta_neg hn0 hx hy h))
      (fun _ hx _ hy h ↦ neg_lt_neg (hg.strictAntiOn_of_fdfDelta_neg hn1 hx hy h))).elim
  · exact mul_neg_of_neg_of_pos hn0 hp1
  · exact mul_neg_of_pos_of_neg hp0 hn1
  · exact (not_isLocalExtr_of_mono (sub_lt hg j₀) (sub_lt hg j₁) (hg.isLocalExtr
      (Nat.succ_pos j) hj) (hg.strictMonoOn_of_fdfDelta_pos hp0)
      (hg.strictMonoOn_of_fdfDelta_pos hp1)).elim

/-- Adjacent branch signs of a folding domain function alternate. -/
theorem sign_fdfDelta_succ {j : ℕ} (hj : j + 1 < k) :
    Real.sign (fdfDelta g nodes ⟨j + 1, hj⟩) = -Real.sign (fdfDelta g nodes ⟨j, by omega⟩) :=
  (lt_or_gt_of_ne (hg.fdfDelta_ne_zero ⟨j, by omega⟩)).elim
    (fun hn ↦ by rw [Real.sign_of_neg hn,
      Real.sign_of_pos (pos_of_mul_neg_right (hg.fdfDelta_mul_succ_neg hj) hn.le), neg_neg])
    (fun hp ↦ by rw [Real.sign_of_pos hp,
      Real.sign_of_neg (neg_of_mul_neg_right (hg.fdfDelta_mul_succ_neg hj) hp.le)])

/-- A folding domain subdivision is a lap subdivision for `Dynamics.IsLapSubdivision`. -/
theorem isLapSubdivision : Dynamics.IsLapSubdivision g a b nodes :=
  ⟨sub_is hg, fun j ↦ (hg.strictMonoOn_or_strictAntiOn_cell j).elim
    (fun hm ↦ Or.inl hm.monotoneOn) (fun ha ↦ Or.inr ha.antitoneOn)⟩

/-- Every folding domain function is piecewise monotone on `[a, b]`. -/
theorem isPiecewiseMonotoneOnIcc : Dynamics.IsPiecewiseMonotoneOnIcc g a b :=
  ⟨k, hg.one_le, nodes, hg.isLapSubdivision⟩

/-- Every folding domain function is piecewise `C¹` on `[a, b]`. -/
theorem isPiecewiseC1On : TauCeti.IsPiecewiseC1On g a b :=
  TauCeti.IsPiecewiseC1On.of_contDiffOn (by rw [uIcc_of_le hg.lt.le]; exact hg.contDiffOn)

end IsFoldingDomainFunction

/-! ### Unfolding map `unfoldFDF` -/

/-- The total variation `S_Λ` of a folding domain function is strictly positive. -/
theorem fdfTotalVar_pos : 0 < fdfTotalVar g nodes :=
  fdfTotalVar_def g nodes ▸ Finset.sum_pos' (fun _ _ ↦ abs_nonneg _)
    ⟨⟨0, hg.one_le⟩, Finset.mem_univ _, abs_pos.mpr (hg.fdfDelta_ne_zero ⟨0, hg.one_le⟩)⟩

/-- Cumulative variations `m_0 < … < m_k` form a strict interval subdivision of `[0, S_Λ]`. -/
theorem isStrictIntervalSubdivision_fdfCumVar :
    Order.IsStrictIntervalSubdivision (fdfCumVar g nodes) 0 (fdfTotalVar g nodes) :=
  Order.isStrictIntervalSubdivision_iff.mpr
    ⟨Fin.strictMono_iff_lt_succ.mpr fun j ↦ fdfCumVar_succ g nodes j ▸
      lt_add_of_pos_right _ (abs_pos.mpr (hg.fdfDelta_ne_zero j)),
      fdfCumVar_zero g nodes, fdfCumVar_last g nodes⟩

/-- Formula for `unfoldFDF` on each closed subinterval `[nodes j.castSucc, nodes j.succ]`. -/
theorem unfoldFDF_eq_on_Icc {j : Fin k} {x : ℝ} (hx : x ∈ Icc (nodes j.castSucc) (nodes j.succ)) :
    unfoldFDF g nodes x = fdfCumVar g nodes j.castSucc + |g x - g (nodes j.castSucc)| := by
  have hm := (sub_is hg).monotone
  by_cases hj : j.val + 1 < k
  · rcases eq_or_lt_of_le hx.2 with rfl | hxlt
    · let j' : Fin k := ⟨j.val + 1, hj⟩
      have hmem : nodes j.succ ∈ fdfCell nodes j' := if hj' : j'.val + 1 < k then
        (fdfCell_of_lt nodes hj').symm ▸ ⟨le_rfl, sub_lt hg j'⟩ else
        (fdfCell_of_last nodes hj').symm ▸ ⟨le_rfl, (sub_lt hg j').le⟩
      rw [unfoldFDF_eq_on_fdfCell hm hmem]
      change fdfCumVar g nodes j.succ + |g (nodes j.succ) - g (nodes j.succ)| = _
      rw [sub_self, abs_zero, add_zero, fdfCumVar_succ, fdfDelta_apply]
    · exact unfoldFDF_eq_on_fdfCell hm ((fdfCell_of_lt nodes hj).symm ▸ ⟨hx.1, hxlt⟩)
  · exact unfoldFDF_eq_on_fdfCell hm ((fdfCell_of_last nodes hj).symm ▸ hx)

/-- Signed affine-in-`g` formula for `unfoldFDF` on `[nodes j.castSucc, nodes j.succ]`. -/
theorem unfoldFDF_eq_sign_on_Icc {j : Fin k} {x : ℝ}
    (hx : x ∈ Icc (nodes j.castSucc) (nodes j.succ)) :
    unfoldFDF g nodes x = fdfCumVar g nodes j.castSucc +
      (g x - g (nodes j.castSucc)) * Real.sign (fdfDelta g nodes j) := by
  rw [unfoldFDF_eq_on_Icc hg hx]
  have h0 : nodes j.castSucc ∈ Icc (nodes j.castSucc) (nodes j.succ) := ⟨le_rfl, (sub_lt hg j).le⟩
  rcases lt_or_gt_of_ne (hg.fdfDelta_ne_zero j) with hn | hp
  · rw [Real.sign_of_neg hn, abs_of_nonpos (sub_nonpos.mpr
      ((hg.strictAntiOn_of_fdfDelta_neg hn).antitoneOn h0 hx hx.1))]; ring
  · rw [Real.sign_of_pos hp, abs_of_nonneg (sub_nonneg.mpr
      ((hg.strictMonoOn_of_fdfDelta_pos hp).monotoneOn h0 hx hx.1))]; ring

/-- At every node `nodes j`, `unfoldFDF` equals `fdfCumVar g nodes j`. -/
theorem unfoldFDF_apply_node (j : Fin (k + 1)) :
    unfoldFDF g nodes (nodes j) = fdfCumVar g nodes j := by
  refine Fin.cases ?_ (fun r ↦ ?_) j
  · rw [show (0 : Fin (k + 1)) = (⟨0, hg.one_le⟩ : Fin k).castSucc from rfl,
      unfoldFDF_eq_on_Icc hg ⟨le_rfl, (sub_lt hg _).le⟩, sub_self, abs_zero, add_zero]
  · rw [unfoldFDF_eq_on_Icc hg ⟨(sub_lt hg r).le, le_rfl⟩, fdfCumVar_succ, fdfDelta_apply]

/-- At the left endpoint `a`, `unfoldFDF g nodes a = 0`. -/
theorem unfoldFDF_apply_zero : unfoldFDF g nodes a = 0 :=
  by rw [← (sub_is hg).apply_zero, unfoldFDF_apply_node hg 0, fdfCumVar_zero]

/-- At the right endpoint `b`, `unfoldFDF g nodes b = fdfTotalVar g nodes`. -/
theorem unfoldFDF_apply_last : unfoldFDF g nodes b = fdfTotalVar g nodes :=
  by rw [← (sub_is hg).apply_last, unfoldFDF_apply_node hg (Fin.last k), fdfCumVar_last]

private lemma strictMonoOn_unfoldFDF_cell (j : Fin k) :
    StrictMonoOn (unfoldFDF g nodes) (Icc (nodes j.castSucc) (nodes j.succ)) := by
  intro _ hx _ hy h
  rw [unfoldFDF_eq_sign_on_Icc hg hx, unfoldFDF_eq_sign_on_Icc hg hy]
  rcases lt_or_gt_of_ne (hg.fdfDelta_ne_zero j) with hn | hp
  · have := hg.strictAntiOn_of_fdfDelta_neg hn hx hy h; rw [Real.sign_of_neg hn]; linarith
  · have := hg.strictMonoOn_of_fdfDelta_pos hp hx hy h; rw [Real.sign_of_pos hp]; linarith

/-- The unfolded map `unfoldFDF g nodes` is strictly increasing on `[a, b]`. -/
theorem strictMonoOn_unfoldFDF : StrictMonoOn (unfoldFDF g nodes) (Icc a b) := by
  intro x hx y hy hxy
  obtain ⟨jx, hxj, -⟩ := existsUnique_mem_fdfCell (sub_is hg) hg.one_le hx
  obtain ⟨jy, hyj, -⟩ := existsUnique_mem_fdfCell (sub_is hg) hg.one_le hy
  have hxjI := fdfCell_subset_Icc jx hxj
  have hyjI := fdfCell_subset_Icc jy hyj
  rcases lt_trichotomy jx jy with hlt | rfl | hgt
  · have h1 := strictMonoOn_unfoldFDF_cell hg jx hxjI ⟨(sub_lt hg jx).le, le_rfl⟩
      ((fdfCell_of_lt nodes (j := jx) (Nat.lt_of_le_of_lt (Fin.lt_def.mp hlt) jy.isLt) ▸ hxj).2)
    have h2 := (isStrictIntervalSubdivision_fdfCumVar hg).isIntervalSubdivision.monotone
      (fin_succ_le_castSucc hlt)
    rw [unfoldFDF_apply_node hg jx.succ] at h1; rw [unfoldFDF_eq_on_Icc hg hyjI]
    exact h1.trans_le (h2.trans (le_add_of_nonneg_right (abs_nonneg _)))
  · exact strictMonoOn_unfoldFDF_cell hg jx hxjI hyjI hxy
  · linarith [(sub_is hg).monotone (fin_succ_le_castSucc hgt), hyjI.2, hxjI.1]

/-- The unfolded map `unfoldFDF g nodes` is injective on `[a, b]`. -/
theorem injOn_unfoldFDF : InjOn (unfoldFDF g nodes) (Icc a b) := (strictMonoOn_unfoldFDF hg).injOn

/-- The unfolded map `unfoldFDF g nodes` is continuous on `[a, b]`. -/
theorem continuousOn_unfoldFDF : ContinuousOn (unfoldFDF g nodes) (Icc a b) := by
  rw [← (sub_is hg).iUnion_Icc_castSucc_succ hg.one_le]
  refine (locallyFinite_of_finite _).continuousOn_iUnion (fun _ ↦ isClosed_Icc) fun j ↦ ?_
  exact (continuousOn_const.add (((hg.contDiffOn.continuousOn.mono
    (sub_Icc_subset hg.isStrictIntervalSubdivision j)).sub continuousOn_const).abs)).congr
    fun _ hx ↦ unfoldFDF_eq_on_Icc hg hx

/-- The unfolded map `unfoldFDF g nodes` maps `[a, b]` onto `[0, S_Λ]`. -/
theorem image_unfoldFDF_Icc : unfoldFDF g nodes '' Icc a b = Icc 0 (fdfTotalVar g nodes) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩; have hm := (strictMonoOn_unfoldFDF hg).monotoneOn
    exact ⟨unfoldFDF_apply_zero hg ▸ hm ⟨le_rfl, hg.lt.le⟩ hx hx.1,
      unfoldFDF_apply_last hg ▸ hm hx ⟨hg.lt.le, le_rfl⟩ hx.2⟩
  · have h := intermediate_value_Icc hg.lt.le (continuousOn_unfoldFDF hg)
    rwa [unfoldFDF_apply_zero hg, unfoldFDF_apply_last hg] at h

/-- On `(nodes j.castSucc, nodes j.succ)`, `unfoldFDF g nodes` maps onto `(m_j, m_{j+1})`. -/
theorem image_unfoldFDF_Ioo_cell (j : Fin k) :
    unfoldFDF g nodes '' Ioo (nodes j.castSucc) (nodes j.succ) =
      Ioo (fdfCumVar g nodes j.castSucc) (fdfCumVar g nodes j.succ) := by
  have h := ((continuousOn_unfoldFDF hg).mono
    (sub_Icc_subset hg.isStrictIntervalSubdivision j)).image_Ioo_of_strictMonoOn
    (sub_lt hg j).le (strictMonoOn_unfoldFDF_cell hg j)
  rwa [unfoldFDF_apply_node hg j.castSucc, unfoldFDF_apply_node hg j.succ] at h

/-- On `(a, b)`, `unfoldFDF g nodes` is differentiable with derivative `|deriv g x|`. -/
theorem hasDerivAt_unfoldFDF_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt (unfoldFDF g nodes) |deriv g x| x := by
  have hdg := (hg.contDiffOn.differentiableOn_one.differentiableAt
    (Icc_mem_nhds hx.1 hx.2)).hasDerivAt
  by_cases hopen : ∃ j : Fin k, x ∈ Ioo (nodes j.castSucc) (nodes j.succ)
  · obtain ⟨j, hxj⟩ := hopen
    have hc := hg.contDiffOn.continuousOn.mono (sub_Icc_subset hg.isStrictIntervalSubdivision j)
    have hmul : deriv g x * Real.sign (fdfDelta g nodes j) = |deriv g x| := by
      rcases hg.deriv_pos_or_neg_on_Ioo j with hp | hn
      · rw [Real.sign_of_pos (hg.fdfDelta_pos_of_strictMonoOn
          (strictMonoOn_of_deriv_pos (convex_Icc _ _) hc (by rwa [interior_Icc]))),
          abs_of_pos (hp x hxj), mul_one]
      · rw [Real.sign_of_neg (hg.fdfDelta_neg_of_strictAntiOn
          (strictAntiOn_of_deriv_neg (convex_Icc _ _) hc (by rwa [interior_Icc]))),
          abs_of_neg (hn x hxj), mul_neg_one]
    exact hmul ▸ (((hdg.sub_const _).mul_const _).const_add _).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hxj.1 hxj.2)
        fun _ hy ↦ unfoldFDF_eq_sign_on_Icc hg (Ioo_subset_Icc_self hy))
  · have hxI : x ∈ Ico a b := ⟨hx.1.le, hx.2⟩
    rw [← (sub_is hg).iUnion_Ico_castSucc_succ, mem_iUnion] at hxI; obtain ⟨r, hr⟩ := hxI
    obtain rfl : x = nodes r.castSucc := le_antisymm (not_lt.mp fun h ↦ hopen ⟨r, h, hr.2⟩) hr.1
    have hr0 : 0 < r.val := Nat.pos_of_ne_zero fun h0 ↦ hx.1.ne'
      ((congrArg nodes (Fin.ext h0)).trans (sub_is hg).apply_zero)
    let j₁ : Fin k := ⟨r.val - 1, by omega⟩
    have hj₁ : j₁.succ = r.castSucc := Fin.ext (by dsimp [j₁]; omega)
    have hd0 : deriv g (nodes r.castSucc) = 0 := (hg.isLocalExtr hr0 r.isLt).deriv_eq_zero
    rw [hd0, abs_zero, hasDerivAt_iff_tendsto]
    refine (hasDerivAt_iff_tendsto.mp (hd0 ▸ hdg)).congr' (Filter.eventually_of_mem
      (Ioo_mem_nhds (hj₁ ▸ sub_lt hg j₁) (sub_lt hg r)) fun y hy ↦ ?_)
    simp only [smul_zero, sub_zero, Real.norm_eq_abs]
    rcases le_total y (nodes r.castSucc) with hyx | hxy
    · rw [unfoldFDF_eq_sign_on_Icc hg ⟨hy.1.le, hj₁ ▸ hyx⟩,
        unfoldFDF_eq_sign_on_Icc hg (j := j₁) (by rw [← hj₁]; exact ⟨(sub_lt hg j₁).le, le_rfl⟩),
        add_sub_add_left_eq_sub, ← sub_mul, sub_sub_sub_cancel_right, abs_mul,
        hg.abs_sign_fdfDelta j₁, mul_one]
    · rw [unfoldFDF_eq_on_Icc hg ⟨hxy, hy.2.le⟩, unfoldFDF_apply_node hg r.castSucc,
        add_sub_cancel_left, abs_abs]

/-- On `(a, b)`, `deriv (unfoldFDF g nodes) x = |deriv g x|`. -/
theorem deriv_unfoldFDF_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo a b) :
    deriv (unfoldFDF g nodes) x = |deriv g x| := (hasDerivAt_unfoldFDF_of_mem_Ioo hg hx).deriv

/-- On `[a, b]`, `unfoldFDF g nodes` satisfies `HasDerivWithinAt` with `|derivWithin g|`. -/
theorem hasDerivWithinAt_unfoldFDF_Icc {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt (unfoldFDF g nodes) |derivWithin g (Icc a b) x| (Icc a b) x :=
  TauCeti.hasDerivWithinAt_Icc_of_continuousOn (g := fun y ↦ |derivWithin g (Icc a b) y|)
    (continuousOn_unfoldFDF hg)
    (hg.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc hg.lt) le_rfl).abs
    (fun _ hy ↦ (derivWithin_of_mem_nhds (f := g) (Icc_mem_nhds hy.1 hy.2)).symm ▸
      hasDerivAt_unfoldFDF_of_mem_Ioo hg hy) hx

/-- The unfolded map `unfoldFDF g nodes` is `ContDiffOn ℝ 1` on `[a, b]`. -/
theorem contDiffOn_unfoldFDF : ContDiffOn ℝ 1 (unfoldFDF g nodes) (Icc a b) := by
  let J := fun (m : ℕ) x ↦ if m = 0 then unfoldFDF g nodes x else |derivWithin g (Icc a b) x|
  refine TauCeti.contDiffOn_Icc_of_continuous_jet (n := 1) (f := unfoldFDF g nodes) (J := J)
    (fun _ _ ↦ rfl) (fun j hj ↦ ?_) fun j hj x hx ↦ ?_
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · simpa [J] using continuousOn_unfoldFDF hg
    · simpa [J] using (hg.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc hg.lt) le_rfl).abs
  · obtain rfl : j = 0 := by omega
    simpa [J, derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)] using
      hasDerivAt_unfoldFDF_of_mem_Ioo hg hx

/-! ### The cumulative inverse map `invFDF` -/

private lemma Icc_nodes_eq_Icc : Icc (nodes 0) (nodes (Fin.last k)) = Icc a b :=
  by rw [(sub_is hg).apply_zero, (sub_is hg).apply_last]

/-- For `u ∈ [0, S_Λ]`, `invFDF g nodes u ∈ [a, b]`. -/
theorem invFDF_mem_Icc {u : ℝ} (hu : u ∈ Icc 0 (fdfTotalVar g nodes)) :
    invFDF g nodes u ∈ Icc a b := by
  rw [invFDF_def, Icc_nodes_eq_Icc hg]; rw [← image_unfoldFDF_Icc hg] at hu
  exact Function.invFunOn_mem hu

/-- Right inverse property `ĝ(η(u)) = u` on `[0, S_Λ]`. -/
theorem unfoldFDF_invFDF {u : ℝ} (hu : u ∈ Icc 0 (fdfTotalVar g nodes)) :
    unfoldFDF g nodes (invFDF g nodes u) = u := by
  rw [invFDF_def, Icc_nodes_eq_Icc hg]; rw [← image_unfoldFDF_Icc hg] at hu
  exact Function.invFunOn_eq hu

/-- Left inverse property `η(ĝ(x)) = x` on `[a, b]`. -/
theorem invFDF_unfoldFDF {x : ℝ} (hx : x ∈ Icc a b) :
    invFDF g nodes (unfoldFDF g nodes x) = x :=
  by rw [invFDF_def, Icc_nodes_eq_Icc hg]; exact (injOn_unfoldFDF hg).leftInvOn_invFunOn hx

/-- At cumulative variation node `m_j`, `invFDF` recovers `nodes j`. -/
theorem invFDF_cumVar (j : Fin (k + 1)) : invFDF g nodes (fdfCumVar g nodes j) = nodes j :=
  unfoldFDF_apply_node hg j ▸ invFDF_unfoldFDF hg ((sub_is hg).mem_Icc j)

/-- At `0`, `invFDF g nodes 0 = a`. -/
theorem invFDF_zero : invFDF g nodes 0 = a :=
  unfoldFDF_apply_zero hg ▸ invFDF_unfoldFDF hg ⟨le_rfl, hg.lt.le⟩

/-- At `S_Λ`, `invFDF g nodes (fdfTotalVar g nodes) = b`. -/
theorem invFDF_totalVar : invFDF g nodes (fdfTotalVar g nodes) = b :=
  unfoldFDF_apply_last hg ▸ invFDF_unfoldFDF hg ⟨hg.lt.le, le_rfl⟩

/-- The inverse map `invFDF g nodes` is strictly increasing on `[0, S_Λ]`. -/
theorem strictMonoOn_invFDF : StrictMonoOn (invFDF g nodes) (Icc 0 (fdfTotalVar g nodes)) :=
  fun _ hu₁ _ hu₂ hlt ↦ by_contra fun hle ↦ by
  have hm := (strictMonoOn_unfoldFDF hg).monotoneOn
    (invFDF_mem_Icc hg hu₂) (invFDF_mem_Icc hg hu₁) (not_lt.mp hle)
  rw [unfoldFDF_invFDF hg hu₂, unfoldFDF_invFDF hg hu₁] at hm; exact hlt.not_ge hm

/-- The inverse map `invFDF g nodes` is injective on `[0, S_Λ]`. -/
theorem injOn_invFDF : InjOn (invFDF g nodes) (Icc 0 (fdfTotalVar g nodes)) :=
  (strictMonoOn_invFDF hg).injOn

/-- The inverse map `invFDF g nodes` is continuous on `[0, S_Λ]`. -/
theorem continuousOn_invFDF : ContinuousOn (invFDF g nodes) (Icc 0 (fdfTotalVar g nodes)) :=
  (((continuousOn_unfoldFDF hg).continuousOn_invFunOn_image_of_isCompact isCompact_Icc Subset.rfl
    (injOn_unfoldFDF hg) (by simp)).congr fun _ _ ↦
    by rw [invFDF_def, Icc_nodes_eq_Icc hg]).mono (image_unfoldFDF_Icc hg).ge

/-- The inverse map `invFDF g nodes` maps `[0, S_Λ]` onto `[a, b]`. -/
theorem image_invFDF_Icc : invFDF g nodes '' Icc 0 (fdfTotalVar g nodes) = Icc a b :=
  Subset.antisymm (by rintro _ ⟨u, hu, rfl⟩; exact invFDF_mem_Icc hg hu) fun x hx ↦
    ⟨unfoldFDF g nodes x, image_unfoldFDF_Icc hg ▸ mem_image_of_mem _ hx, invFDF_unfoldFDF hg hx⟩

/-- On `(m_j, m_{j+1})`, `invFDF g nodes` maps onto `(nodes j.castSucc, nodes j.succ)`. -/
theorem image_invFDF_Ioo_cell (j : Fin k) :
    invFDF g nodes '' Ioo (fdfCumVar g nodes j.castSucc) (fdfCumVar g nodes j.succ) =
      Ioo (nodes j.castSucc) (nodes j.succ) := by
  have hs := isStrictIntervalSubdivision_fdfCumVar hg
  have h := ((continuousOn_invFDF hg).mono (sub_Icc_subset hs j)).image_Ioo_of_strictMonoOn
    (hs.apply_castSucc_lt_succ j).le ((strictMonoOn_invFDF hg).mono (sub_Icc_subset hs j))
  rwa [invFDF_cumVar hg j.castSucc, invFDF_cumVar hg j.succ] at h

/-- If `u ∈ (m_j, m_{j+1})`, then `invFDF g nodes u ∈ (nodes j.castSucc, nodes j.succ)`. -/
theorem invFDF_mem_Ioo_cell {j : Fin k} {u : ℝ}
    (hu : u ∈ Ioo (fdfCumVar g nodes j.castSucc) (fdfCumVar g nodes j.succ)) :
    invFDF g nodes u ∈ Ioo (nodes j.castSucc) (nodes j.succ) :=
  image_invFDF_Ioo_cell hg j ▸ mem_image_of_mem _ hu

/-- On `(m_j, m_{j+1})`, `invFDF g nodes` has derivative `(|deriv g (invFDF g nodes u)|)⁻¹`. -/
theorem hasDerivAt_invFDF {j : Fin k} {u : ℝ}
    (hu : u ∈ Ioo (fdfCumVar g nodes j.castSucc) (fdfCumVar g nodes j.succ)) :
    HasDerivAt (invFDF g nodes) (|deriv g (invFDF g nodes u)|)⁻¹ u :=
  have hab := sub_Ioo_subset (isStrictIntervalSubdivision_fdfCumVar hg) j hu
  have hxc := invFDF_mem_Ioo_cell hg hu
  HasDerivAt.of_local_left_inverse
    ((continuousOn_invFDF hg).continuousAt (Icc_mem_nhds hab.1 hab.2))
    (hasDerivAt_unfoldFDF_of_mem_Ioo hg (sub_Ioo_subset hg.isStrictIntervalSubdivision j hxc))
    (abs_ne_zero.mpr (hg.deriv_ne_zero j hxc))
    (Filter.eventually_of_mem (Ioo_mem_nhds hab.1 hab.2)
      fun _ hy ↦ unfoldFDF_invFDF hg (Ioo_subset_Icc_self hy))

/-- On `(m_j, m_{j+1})`, `deriv (invFDF g nodes) u = (|deriv g (invFDF g nodes u)|)⁻¹`. -/
theorem deriv_invFDF {j : Fin k} {u : ℝ}
    (hu : u ∈ Ioo (fdfCumVar g nodes j.castSucc) (fdfCumVar g nodes j.succ)) :
    deriv (invFDF g nodes) u = (|deriv g (invFDF g nodes u)|)⁻¹ := (hasDerivAt_invFDF hg hu).deriv

/-- On `(m_j, m_{j+1})`, `0 < deriv (invFDF g nodes) u`. -/
theorem deriv_invFDF_pos {j : Fin k} {u : ℝ}
    (hu : u ∈ Ioo (fdfCumVar g nodes j.castSucc) (fdfCumVar g nodes j.succ)) :
    0 < deriv (invFDF g nodes) u :=
  deriv_invFDF hg hu ▸ inv_pos.mpr (abs_pos.mpr (hg.deriv_ne_zero j (invFDF_mem_Ioo_cell hg hu)))

/-- On each open unfolded cell `(m_j, m_{j+1})`, `invFDF g nodes` is `ContDiffOn ℝ 1`. -/
theorem contDiffOn_invFDF_Ioo (j : Fin k) : ContDiffOn ℝ 1 (invFDF g nodes)
    (Ioo (fdfCumVar g nodes j.castSucc) (fdfCumVar g nodes j.succ)) := by
  rw [contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
  refine ⟨fun u hu ↦ (hasDerivAt_invFDF hg hu).differentiableAt.differentiableWithinAt, ?_⟩
  have hci := (continuousOn_invFDF hg).mono
    ((sub_Ioo_subset (isStrictIntervalSubdivision_fdfCumVar hg) j).trans Ioo_subset_Icc_self)
  have hcdg := (hg.contDiffOn.mono Ioo_subset_Icc_self).continuousOn_deriv_of_isOpen
    isOpen_Ioo le_rfl
  refine ((hcdg.comp hci fun u hu ↦ sub_Ioo_subset hg.isStrictIntervalSubdivision j
    (invFDF_mem_Ioo_cell hg hu)).abs.inv₀ fun u hu ↦
    abs_ne_zero.mpr (hg.deriv_ne_zero j (invFDF_mem_Ioo_cell hg hu))).congr fun u hu ↦ ?_
  rw [derivWithin_of_isOpen isOpen_Ioo hu, deriv_invFDF hg hu]; rfl

/-- At each interior node `m_j` (`0 < j < k`), the slope of `invFDF g nodes` tends to `+∞`. -/
theorem tendsto_slope_invFDF_nhdsNE {j : ℕ} (hj0 : 0 < j) (hjk : j < k) :
    Tendsto (fun u ↦ (invFDF g nodes u - invFDF g nodes (fdfCumVar g nodes ⟨j, by omega⟩)) /
        (u - fdfCumVar g nodes ⟨j, by omega⟩))
      (𝓝[≠] fdfCumVar g nodes ⟨j, by omega⟩) atTop := by
  let idx : Fin (k + 1) := ⟨j, by omega⟩; let u₀ := fdfCumVar g nodes idx; let x₀ := nodes idx
  have hx₀ : invFDF g nodes u₀ = x₀ := invFDF_cumVar hg idx
  have hu₀ := mem_Ioo_sub (isStrictIntervalSubdivision_fdfCumVar hg) hj0 hjk
  have hmem := Ioo_mem_nhds hu₀.1 hu₀.2
  have htend : Tendsto (invFDF g nodes) (𝓝[≠] u₀) (𝓝[≠] x₀) := tendsto_nhdsWithin_iff.mpr
    ⟨(hx₀ ▸ ((continuousOn_invFDF hg).continuousAt (Icc_mem_nhds hu₀.1 hu₀.2)).tendsto).mono_left
      nhdsWithin_le_nhds, by
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with u hu hne heq
    exact hne (injOn_invFDF hg (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hu₀)
      (heq.trans hx₀.symm))⟩
  have hd := hasDerivAt_unfoldFDF_of_mem_Ioo hg
    (mem_Ioo_sub hg.isStrictIntervalSubdivision hj0 hjk)
  rw [(hg.isLocalExtr hj0 hjk).deriv_eq_zero, abs_zero] at hd
  have hcomp : Tendsto (fun u ↦ (unfoldFDF g nodes (invFDF g nodes u) - unfoldFDF g nodes x₀) /
      (invFDF g nodes u - x₀)) (𝓝[≠] u₀) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨((hasDerivAt_iff_tendsto_slope.mp hd).congr fun x ↦ slope_def_field _ _ _).comp htend, by
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with u hu hne
    rw [unfoldFDF_invFDF hg (Ioo_subset_Icc_self hu), unfoldFDF_apply_node hg idx]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact div_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr (hx₀ ▸
        strictMonoOn_invFDF hg (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hu₀) hlt))
    · exact div_pos (sub_pos.mpr hgt) (sub_pos.mpr (hx₀ ▸
        strictMonoOn_invFDF hg (Ioo_subset_Icc_self hu₀) (Ioo_subset_Icc_self hu) hgt))⟩
  refine (tendsto_inv_nhdsGT_zero.comp hcomp).congr' ?_
  filter_upwards [nhdsWithin_le_nhds hmem] with u hu
  rw [Function.comp_apply, unfoldFDF_invFDF hg (Ioo_subset_Icc_self hu),
    unfoldFDF_apply_node hg idx, inv_div, ← hx₀]

end
end FDF
end Papers.arxiv_2308_03455
