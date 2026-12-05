module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iswar Mahato, M. Rajesh Kannan, "A note on
   the distance and distance signless Laplacian spectral radius of complements of trees",
   arXiv:2306.05155, https://arxiv.org/abs/2306.05155, DOI:
   https://doi.org/10.1016/j.laa.2023.06.029. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.DistanceMatrix.SpectralRadius
public import PaperLib.Combinatorics.DistanceSpectrum.DAlpha
public import Papers.arxiv_2306_05155.ComplTree
public import Papers.arxiv_2306_05155.GeneralizedTreeShift

import Papers.arxiv_2306_05155.ShiftSymmetry
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Spectral Monotonicity under Generalized Tree Shift and Extremal Complements of Trees

Formalizes the spectral monotonicity theorems for proper generalized tree shifts, the repaired
minimal complement distance spectral radius theorem, and the extremal characterization of `P_nᶜ`
from `arXiv:2306.05155` (`15-04-2023.tex`):

1. **Spectral monotonicity under proper GTS**:
   - `distAlphaSpectralRadius_compl_properGTS_gt` (`\label{dalpha-comple}`, `0 ≤ α < 1`)
   - `distSpectralRadius_compl_properGTS_gt`
   - `distSignlessLapSpectralRadius_compl_properGTS_gt`
2. **Extremal theorems and joint non-vacuity**:
   - `distSpectralRadius_compl_ge_pathGraph` and `distSpectralRadius_compl_eq_pathGraph_iff`
     (repaired `\label{Dist-comple-min}`)
   - `pathGraphCompl_distSpectralRadius_lt`, `pathGraphCompl_distSignlessLapSpectralRadius_lt`,
     and `pathGraphCompl_distAlphaSpectralRadius_lt` (Final Theorem for all `0 ≤ α ≤ 1`,
     handling `α = 1` directly via complement transmissions)
   - `broomFive_joint_witness` verifying joint satisfiability of the extremal theorem hypotheses
     on a `5`-vertex non-star, non-path tree.

## Source correspondence

Corresponds to Section 1 and Section 2 (`\label{dist-comple}`, and Final Theorem) of
`15-04-2023.tex` (`arXiv:2306.05155`).

## Formalization Notes

- Theorem `\label{dalpha-comple}` omits the hypothesis `α < 1`; for `α = 1` the strict inequality
  fails (see `Papers/arxiv_2306_05155/Counterexamples.lean`), while the extremal path-complement
  theorem holds for all `0 ≤ α ≤ 1` (`pathGraphCompl_distAlphaSpectralRadius_lt`) via direct
  comparison of maximum transmissions at `α = 1`.
- Theorem `\label{Dist-comple-min}` prints `>` and `T'` instead of `≥` and `T`
  (`distSpectralRadius_compl_ge_pathGraph`, `distSpectralRadius_compl_eq_pathGraph_iff`).
-/

public section

namespace Papers.arxiv_2306_05155

open SimpleGraph
open scoped Matrix

/-! ### 1. Spectral Monotonicity (`dalpha-comple`, `dist-comple`, `distsign-comple`) -/

section SpectralMonotonicity

private lemma distAlphaSpectralRadius_compl_properGTS_gt_of_le {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd : 4 ≤ T.diam) {u v : V}
    (h : IsProperGTSPair T u v) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hx : (connected_compl_of_three_le_diam hT (Nat.le_of_succ_le hd)).distAlphaPerronVec α v ≤
      (connected_compl_of_three_le_diam hT (Nat.le_of_succ_le hd)).distAlphaPerronVec α u) :
    Tᶜ.distAlphaSpectralRadius α < (genTreeShift T u v)ᶜ.distAlphaSpectralRadius α := by
  classical
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨hGTS, -, hnv⟩ := (isProperGTSPair_def T u v).mp h
  obtain ⟨huv_ne, -⟩ := (isGTSPair_def T u v).mp hGTS
  let hconn := connected_compl_of_three_le_diam hT (Nat.le_of_succ_le hd)
  let x : V → ℝ := hconn.distAlphaPerronVec α
  have hx_pos : ∀ w, 0 < x w := hconn.distAlphaPerronVec_pos hα0 hα1
  have hx1 : x ⬝ᵥ x = 1 := hconn.distAlphaPerronVec_dotProduct_self hα0 hα1
  have hx_eig : Tᶜ.distAlphaMatrix α *ᵥ x = Tᶜ.distAlphaSpectralRadius α • x :=
    hconn.distAlphaMatrix_mulVec_perronVec hα0 hα1
  let T₁ := genTreeShift T u v
  let S₂ : Finset V := Finset.univ.filter fun w : V ↦ T.Adj v w ∧ w ≠ gtsNeighbor hT u v
  have hw₀_ex : ∃ w₀ : V, w₀ ∈ S₂ := by
    obtain ⟨w₀, hvw₀, hw₀⟩ :=
      exists_adj_ne_of_not_isTerminalVertex hnv (gtsNeighbor_adj hT huv_ne)
    exact ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw₀, hw₀⟩⟩
  obtain ⟨w₀, hw₀⟩ := hw₀_ex
  have hS₂_iff : ∀ w : V, w ∈ S₂ ↔ w ∈ T.neighborSet v \ {gtsNeighbor hT u v} := fun w ↦ by
    simp [S₂, mem_neighborSet]
  have hu_not_S₂ : u ∉ S₂ := fun huS ↦ by
    have ⟨hvu, hune⟩ := (Finset.mem_filter.mp huS).2
    exact hune (gtsNeighbor_eq_left_of_adj hT hvu.symm).symm
  have hv_not_S₂ : v ∉ S₂ := fun hvS ↦ T.loopless.irrefl v (Finset.mem_filter.mp hvS).2.1
  let W : V → V → ℝ := fun a b ↦ α * (x a ^ 2 + x b ^ 2) + 2 * (1 - α) * (x a * x b)
  have hW_nn : ∀ a b : V, 0 ≤ W a b := fun a b ↦ add_nonneg
    (mul_nonneg hα0 (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    (mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hα1.le))
      (mul_nonneg (hx_pos a).le (hx_pos b).le))
  let D0 : V → V → ℝ := fun a b ↦
    (if a = u ∧ b ∈ S₂ then 1 else 0) + (if b = u ∧ a ∈ S₂ then 1 else 0) -
      (if a = v ∧ b ∈ S₂ then 1 else 0) - (if b = v ∧ a ∈ S₂ then 1 else 0)
  have hD0_le : ∀ a b : V, D0 a b ≤ (T₁ᶜ.dist a b : ℝ) - (Tᶜ.dist a b : ℝ) := fun a b ↦ by
    by_cases hab : a = b
    · subst hab
      by_cases haS : a ∈ S₂
      · have hau : a ≠ u := fun h' ↦ hu_not_S₂ (h' ▸ haS)
        have hav : a ≠ v := fun h' ↦ hv_not_S₂ (h' ▸ haS)
        simp [D0, hau, hav]
      · simp [D0, haS]
    · obtain ⟨hc_v, hc_u, hc_other⟩ := compl_dist_genTreeShift_cases hT hd h hab
      simp_rw [← hS₂_iff] at hc_v hc_u hc_other
      by_cases h1 : (a = u ∧ b ∈ S₂) ∨ (b = u ∧ a ∈ S₂)
      · obtain ⟨hd1, hd2⟩ := hc_u h1
        have hD1 : D0 a b = 1 := by
          rcases h1 with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
          · have hbv : b ≠ v := fun h' ↦ hv_not_S₂ (h' ▸ hb)
            simp [D0, hb, hu_not_S₂, huv_ne, hbv]
          · have hav : a ≠ v := fun h' ↦ hv_not_S₂ (h' ▸ ha)
            simp [D0, ha, hu_not_S₂, huv_ne, hav, hab]
        rw [hD1, hd1, Nat.cast_one]
        have : (2 : ℝ) ≤ T₁ᶜ.dist a b := by exact_mod_cast hd2
        linarith
      · by_cases h2 : (a = v ∧ b ∈ S₂) ∨ (b = v ∧ a ∈ S₂)
        · obtain ⟨hd1, hd2⟩ := hc_v h2
          have hD2 : D0 a b = -1 := by
            rcases h2 with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
            · have hbu : b ≠ u := fun h' ↦ hu_not_S₂ (h' ▸ hb)
              simp [D0, hb, hv_not_S₂, huv_ne.symm, hbu]
            · have hau : a ≠ u := fun h' ↦ hu_not_S₂ (h' ▸ ha)
              simp [D0, ha, hv_not_S₂, huv_ne.symm, hau, hab]
          rw [hD2, hd1, hd2]; norm_num
        · have hle := hc_other h2 h1
          rcases not_or.mp h1 with ⟨h1a, h1b⟩
          rcases not_or.mp h2 with ⟨h2a, h2b⟩
          have hD0_eq : D0 a b = 0 := by simp [D0, h1a, h1b, h2a, h2b]
          rw [hD0_eq, sub_nonneg]; exact_mod_cast hle
  have hsum_D0 : ∑ a : V, ∑ b : V, D0 a b * W a b =
      2 * ∑ b ∈ S₂, (α * (x u ^ 2 - x v ^ 2) + 2 * (1 - α) * (x u - x v) * x b) := by
    have hsplit : ∀ a b : V, D0 a b * W a b =
        (if a = u ∧ b ∈ S₂ then W a b else 0) + (if b = u ∧ a ∈ S₂ then W a b else 0) -
          (if a = v ∧ b ∈ S₂ then W a b else 0) - (if b = v ∧ a ∈ S₂ then W a b else 0) := by
      intro a b; simp only [D0, sub_mul, add_mul, ite_mul, one_mul, zero_mul]
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : (∑ a : V, ∑ b : V, if a = u ∧ b ∈ S₂ then W a b else 0) =
        ∑ b ∈ S₂, W u b := by
      rw [Finset.sum_eq_single u]
      · simp [Finset.sum_ite_mem]
      · intro a _ hau; exact Finset.sum_eq_zero fun b _ ↦ by simp [hau]
      · intro h'; exact absurd (Finset.mem_univ u) h'
    have hs2 : (∑ a : V, ∑ b : V, if b = u ∧ a ∈ S₂ then W a b else 0) =
        ∑ a ∈ S₂, W u a := by
      rw [Finset.sum_comm, Finset.sum_eq_single u]
      · simp only [true_and, Finset.sum_ite_mem, Finset.univ_inter]
        refine Finset.sum_congr rfl fun a _ ↦ by simp [W, add_comm, mul_comm (x a)]
      · intro b _ hbu; exact Finset.sum_eq_zero fun a _ ↦ by simp [hbu]
      · intro h'; exact absurd (Finset.mem_univ u) h'
    have hs3 : (∑ a : V, ∑ b : V, if a = v ∧ b ∈ S₂ then W a b else 0) =
        ∑ b ∈ S₂, W v b := by
      rw [Finset.sum_eq_single v]
      · simp [Finset.sum_ite_mem]
      · intro a _ hav; exact Finset.sum_eq_zero fun b _ ↦ by simp [hav]
      · intro h'; exact absurd (Finset.mem_univ v) h'
    have hs4 : (∑ a : V, ∑ b : V, if b = v ∧ a ∈ S₂ then W a b else 0) =
        ∑ a ∈ S₂, W v a := by
      rw [Finset.sum_comm, Finset.sum_eq_single v]
      · simp only [true_and, Finset.sum_ite_mem, Finset.univ_inter]
        refine Finset.sum_congr rfl fun a _ ↦ by simp [W, add_comm, mul_comm (x a)]
      · intro b _ hbv; exact Finset.sum_eq_zero fun a _ ↦ by simp [hbv]
      · intro h'; exact absurd (Finset.mem_univ v) h'
    rw [hs1, hs2, hs3, hs4]
    have hW_diff : ∀ b : V, W u b - W v b =
        α * (x u ^ 2 - x v ^ 2) + 2 * (1 - α) * (x u - x v) * x b := fun b ↦ by
      simp only [W]; ring
    calc (∑ b ∈ S₂, W u b) + (∑ a ∈ S₂, W u a) - (∑ b ∈ S₂, W v b) - (∑ a ∈ S₂, W v a)
        = 2 * ∑ b ∈ S₂, (W u b - W v b) := by rw [Finset.sum_sub_distrib]; ring
      _ = 2 * ∑ b ∈ S₂, (α * (x u ^ 2 - x v ^ 2) + 2 * (1 - α) * (x u - x v) * x b) := by
          congr 1; exact Finset.sum_congr rfl fun b _ ↦ hW_diff b
      _ = 2 * (∑ x_1 ∈ S₂, α * (x u ^ 2 - x v ^ 2) +
            ∑ x_1 ∈ S₂, 2 * (1 - α) * (x u - x v) * x x_1) := by
          rw [Finset.sum_add_distrib]
  have h2diff_nn : 0 ≤ 2 * (x ⬝ᵥ ((T₁ᶜ.distAlphaMatrix α - Tᶜ.distAlphaMatrix α) *ᵥ x)) := by
    rw [dotProduct_sub_distAlphaMatrix_mulVec, mul_div_cancel₀ _ two_ne_zero]
    have hsum_le : ∑ a : V, ∑ b : V, D0 a b * W a b ≤
        ∑ a : V, ∑ b : V, ((T₁ᶜ.dist a b : ℝ) - (Tᶜ.dist a b : ℝ)) * W a b :=
      Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
        mul_le_mul_of_nonneg_right (hD0_le a b) (hW_nn a b)
    have hD0_nn : 0 ≤ ∑ a : V, ∑ b : V, D0 a b * W a b := by
      rw [hsum_D0]
      refine mul_nonneg zero_le_two (Finset.sum_nonneg fun b _ ↦ add_nonneg ?_ ?_)
      · exact mul_nonneg hα0 (by nlinarith [hx_pos u, hx_pos v])
      · exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hα1.le))
          (sub_nonneg.mpr hx)) (hx_pos b).le
    exact hD0_nn.trans hsum_le
  have hdiff_nn : 0 ≤ x ⬝ᵥ ((T₁ᶜ.distAlphaMatrix α - Tᶜ.distAlphaMatrix α) *ᵥ x) := by linarith
  have hsub_ge := sub_distAlphaSpectralRadius_ge_dotProduct (G := Tᶜ) (G' := T₁ᶜ) hα0 hα1.le
    hx1 hx_eig
  have hle : Tᶜ.distAlphaSpectralRadius α ≤ T₁ᶜ.distAlphaSpectralRadius α := by linarith
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hzero := sub_distAlphaMatrix_mulVec_eq_zero_of_spectralRadius_eq (G := Tᶜ) (G' := T₁ᶜ)
    hα0 hα1.le hx1 hx_eig hdiff_nn heq.symm
  have hcoord := congrFun hzero u
  rw [Pi.zero_apply, Matrix.sub_mulVec, Pi.sub_apply, distAlphaMatrix_mulVec_apply,
    distAlphaMatrix_mulVec_apply, ← Finset.sum_sub_distrib] at hcoord
  have hterm_nn : ∀ z : V,
      0 ≤ (T₁ᶜ.dist z u : ℝ) * (α * x u + (1 - α) * x z) -
          (Tᶜ.dist z u : ℝ) * (α * x u + (1 - α) * x z) := fun z ↦ by
    have hfac : 0 ≤ α * x u + (1 - α) * x z := add_nonneg
      (mul_nonneg hα0 (hx_pos u).le) (mul_nonneg (sub_nonneg.mpr hα1.le) (hx_pos z).le)
    have hsub : (T₁ᶜ.dist z u : ℝ) * (α * x u + (1 - α) * x z) -
        (Tᶜ.dist z u : ℝ) * (α * x u + (1 - α) * x z) =
        ((T₁ᶜ.dist u z : ℝ) - (Tᶜ.dist u z : ℝ)) * (α * x u + (1 - α) * x z) := by
      rw [T₁ᶜ.dist_comm, Tᶜ.dist_comm]; ring
    rw [hsub]
    refine mul_nonneg ?_ hfac
    rw [sub_nonneg, Nat.cast_le]
    by_cases hzu : u = z
    · subst hzu; simp
    · obtain ⟨_, hc_u, hc_other⟩ := compl_dist_genTreeShift_cases hT hd h hzu
      by_cases hzS : z ∈ T.neighborSet v \ {gtsNeighbor hT u v}
      · have ⟨h1, h2⟩ := hc_u (Or.inl ⟨rfl, hzS⟩)
        dsimp only [T₁]
        omega
      · have hn1 : ¬ ((u = v ∧ z ∈ T.neighborSet v \ {gtsNeighbor hT u v}) ∨
            (z = v ∧ u ∈ T.neighborSet v \ {gtsNeighbor hT u v})) := by
          rintro (⟨huv', _⟩ | ⟨_, huS⟩)
          · exact huv_ne huv'
          · exact hu_not_S₂ ((hS₂_iff u).mpr huS)
        have hn2 : ¬ ((u = u ∧ z ∈ T.neighborSet v \ {gtsNeighbor hT u v}) ∨
            (z = u ∧ u ∈ T.neighborSet v \ {gtsNeighbor hT u v})) := by
          rintro (⟨_, hzS'⟩ | ⟨hzu', _⟩)
          · exact hzS hzS'
          · exact hzu hzu'.symm
        exact hc_other hn1 hn2
  have hterm_pos :
      0 < (T₁ᶜ.dist w₀ u : ℝ) * (α * x u + (1 - α) * x w₀) -
          (Tᶜ.dist w₀ u : ℝ) * (α * x u + (1 - α) * x w₀) := by
    have hne : u ≠ w₀ := fun h' ↦ hu_not_S₂ (h' ▸ hw₀)
    obtain ⟨_, hc_u, _⟩ := compl_dist_genTreeShift_cases hT hd h hne
    obtain ⟨h1, h2⟩ := hc_u (Or.inl ⟨rfl, (hS₂_iff w₀).mp hw₀⟩)
    have hfac_pos : 0 < α * x u + (1 - α) * x w₀ := by
      have h1_pos : 0 ≤ α * x u := mul_nonneg hα0 (hx_pos u).le
      have h2_pos : 0 < (1 - α) * x w₀ := mul_pos (sub_pos.mpr hα1) (hx_pos w₀)
      linarith
    have hsub : (T₁ᶜ.dist w₀ u : ℝ) * (α * x u + (1 - α) * x w₀) -
        (Tᶜ.dist w₀ u : ℝ) * (α * x u + (1 - α) * x w₀) =
        ((T₁ᶜ.dist u w₀ : ℝ) - (Tᶜ.dist u w₀ : ℝ)) * (α * x u + (1 - α) * x w₀) := by
      rw [T₁ᶜ.dist_comm, Tᶜ.dist_comm]; ring
    rw [hsub, h1, Nat.cast_one]
    have : (2 : ℝ) ≤ T₁ᶜ.dist u w₀ := by exact_mod_cast h2
    exact mul_pos (by linarith) hfac_pos
  have hsum_pos :
      0 < ∑ z : V, ((T₁ᶜ.dist z u : ℝ) * (α * x u + (1 - α) * x z) -
          (Tᶜ.dist z u : ℝ) * (α * x u + (1 - α) * x z)) :=
    lt_of_lt_of_le hterm_pos (Finset.single_le_sum (fun z _ ↦ hterm_nn z) (Finset.mem_univ w₀))
  linarith

/-- Strict `D_α`-spectral radius monotonicity under proper generalized tree shift for `0 ≤ α < 1`:
if `T` is a finite tree with `4 ≤ T.diam` and `(u, v)` is a proper GTS pair, then
`Tᶜ.distAlphaSpectralRadius α < (genTreeShift T u v)ᶜ.distAlphaSpectralRadius α`. -/
theorem distAlphaSpectralRadius_compl_properGTS_gt {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hd : 4 ≤ T.diam) {u v : V} (h : IsProperGTSPair T u v)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Tᶜ.distAlphaSpectralRadius α < (genTreeShift T u v)ᶜ.distAlphaSpectralRadius α := by
  let hconn := connected_compl_of_three_le_diam hT (Nat.le_of_succ_le hd)
  let x : V → ℝ := hconn.distAlphaPerronVec α
  rcases le_total (x v) (x u) with hvu | huv_x
  · exact distAlphaSpectralRadius_compl_properGTS_gt_of_le hT hd h hα0 hα1 hvu
  · have hlt := distAlphaSpectralRadius_compl_properGTS_gt_of_le hT hd (isProperGTSPair_symm h)
      hα0 hα1 huv_x
    have hGTS := ((isProperGTSPair_def T u v).mp h).1
    rw [((genTreeShiftSymmIso hGTS).symm.compl).distAlphaSpectralRadius_eq α] at hlt
    exact hlt

/-- Strict distance spectral radius monotonicity under a proper generalized tree shift on a finite
tree with `4 ≤ T.diam`. -/
theorem distSpectralRadius_compl_properGTS_gt {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hd : 4 ≤ T.diam) {u v : V} (h : IsProperGTSPair T u v) :
    Tᶜ.distSpectralRadius < (genTreeShift T u v)ᶜ.distSpectralRadius := by
  simpa only [distAlphaSpectralRadius_zero] using
    distAlphaSpectralRadius_compl_properGTS_gt hT hd h le_rfl zero_lt_one

/-- Strict distance signless Laplacian spectral radius monotonicity under a proper generalized
tree shift on a finite tree with `4 ≤ T.diam`. -/
theorem distSignlessLapSpectralRadius_compl_properGTS_gt {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd : 4 ≤ T.diam) {u v : V} (h : IsProperGTSPair T u v) :
    Tᶜ.distSignlessLapSpectralRadius < (genTreeShift T u v)ᶜ.distSignlessLapSpectralRadius := by
  have hlt := distAlphaSpectralRadius_compl_properGTS_gt hT hd h
    (α := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  rw [← two_mul_distAlphaSpectralRadius_half, ← two_mul_distAlphaSpectralRadius_half]
  linarith

end SpectralMonotonicity

/-! ### 2. Extremal Characterization of `P_nᶜ` -/

section ExtremalPathComplement

private lemma distAlphaSpectralRadius_compl_lt_of_gtsChain {V : Type*} [Fintype V]
    {P₀ T : SimpleGraph V} (hchain : GTSChain P₀ T) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    P₀ᶜ.distAlphaSpectralRadius α < Tᶜ.distAlphaSpectralRadius α := by
  induction hchain with
  | single hT₀ hd₀ hpair hiso =>
    obtain ⟨e⟩ := hiso
    rw [e.compl.distAlphaSpectralRadius_eq α]
    exact distAlphaSpectralRadius_compl_properGTS_gt hT₀ hd₀ hpair hα0 hα1
  | tail _ hT₁ hd₁ hpair hiso ih =>
    obtain ⟨e⟩ := hiso
    rw [e.compl.distAlphaSpectralRadius_eq α]
    exact ih.trans (distAlphaSpectralRadius_compl_properGTS_gt hT₁ hd₁ hpair hα0 hα1)

/-- Strict `D_α`-spectral radius minimality of `(pathGraph (Fintype.card V))ᶜ` among complements
of finite non-star, non-path trees on `n ≥ 4` vertices for every `0 ≤ α ≤ 1`. -/
theorem pathGraphCompl_distAlphaSpectralRadius_lt {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hV : 4 ≤ Fintype.card V) (hT : T.IsTree)
    (hstar : ¬ Nonempty (T ≃g starGraph (⟨0, by omega⟩ : Fin (Fintype.card V))))
    (hpath : ¬ Nonempty (T ≃g pathGraph (Fintype.card V)))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (pathGraph (Fintype.card V))ᶜ.distAlphaSpectralRadius α < Tᶜ.distAlphaSpectralRadius α := by
  have h5 : 5 ≤ Fintype.card V := by
    by_contra hlt
    have h4 : Fintype.card V = 4 := by omega
    rcases iso_starGraph_or_pathGraph_of_card_four h4 hT with h4s | h4p
    · obtain ⟨e⟩ := h4s
      have h0 : ∀ x : Fin 4, finCongr h4.symm x = ⟨0, by omega⟩ ↔ x = 0 := fun x ↦ by
        simp only [Fin.ext_iff, finCongr_apply, Fin.val_cast, Fin.val_zero]
      exact hstar ⟨e.trans
        { toEquiv := finCongr h4.symm
          map_rel_iff' := fun {a b} ↦ by
            rw [starGraph_adj, starGraph_adj, h0 a, h0 b, (finCongr h4.symm).injective.ne_iff] }⟩
    · obtain ⟨e⟩ := h4p
      exact hpath ⟨e.trans
        { toEquiv := finCongr h4.symm
          map_rel_iff' := fun {a b} ↦ by simp [pathGraph_adj] }⟩
  have hd3 : 3 ≤ T.diam := three_le_diam_of_isTree_of_not_iso_starGraph hT (by omega) hstar
  rcases eq_or_lt_of_le hα1 with rfl | hlt1
  · rw [distAlphaSpectralRadius_one, distAlphaSpectralRadius_one,
      maxTransmission_compl_pathGraph h5]
    have hmax := card_add_two_le_maxTransmission_compl h5 hT hd3 hpath
    exact_mod_cast (by omega : Fintype.card V + 1 < Tᶜ.maxTransmission)
  · obtain ⟨P₀, ⟨φ⟩, hchain⟩ := exists_gtsChain_from_pathGraph h5 hT hd3 hpath
    rw [← φ.compl.distAlphaSpectralRadius_eq α]
    exact distAlphaSpectralRadius_compl_lt_of_gtsChain hchain hα0 hlt1

/-- Strict distance spectral radius minimality of `(pathGraph (Fintype.card V))ᶜ` among
complements of finite non-star, non-path trees on `n ≥ 4` vertices. -/
theorem pathGraphCompl_distSpectralRadius_lt {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hV : 4 ≤ Fintype.card V) (hT : T.IsTree)
    (hstar : ¬ Nonempty (T ≃g starGraph (⟨0, by omega⟩ : Fin (Fintype.card V))))
    (hpath : ¬ Nonempty (T ≃g pathGraph (Fintype.card V))) :
    (pathGraph (Fintype.card V))ᶜ.distSpectralRadius < Tᶜ.distSpectralRadius := by
  simpa only [distAlphaSpectralRadius_zero] using
    pathGraphCompl_distAlphaSpectralRadius_lt hV hT hstar hpath le_rfl zero_le_one

/-- Strict distance signless Laplacian spectral radius minimality of
`(pathGraph (Fintype.card V))ᶜ` among complements of finite non-star, non-path trees on `n ≥ 4`
vertices. -/
theorem pathGraphCompl_distSignlessLapSpectralRadius_lt {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hV : 4 ≤ Fintype.card V) (hT : T.IsTree)
    (hstar : ¬ Nonempty (T ≃g starGraph (⟨0, by omega⟩ : Fin (Fintype.card V))))
    (hpath : ¬ Nonempty (T ≃g pathGraph (Fintype.card V))) :
    (pathGraph (Fintype.card V))ᶜ.distSignlessLapSpectralRadius <
      Tᶜ.distSignlessLapSpectralRadius := by
  have hlt := pathGraphCompl_distAlphaSpectralRadius_lt hV hT hstar hpath
    (α := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  rw [← two_mul_distAlphaSpectralRadius_half, ← two_mul_distAlphaSpectralRadius_half]
  linarith

/-- Repaired distance spectral radius minimality of `(pathGraph (Fintype.card V))ᶜ` among
complements of finite non-star trees on `n ≥ 4` vertices (Lin–Drury 2017). -/
theorem distSpectralRadius_compl_ge_pathGraph {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hV : 4 ≤ Fintype.card V) (hT : T.IsTree)
    (hstar : ¬ Nonempty (T ≃g starGraph (⟨0, by omega⟩ : Fin (Fintype.card V)))) :
    (pathGraph (Fintype.card V))ᶜ.distSpectralRadius ≤ Tᶜ.distSpectralRadius := by
  by_cases hpath : Nonempty (T ≃g pathGraph (Fintype.card V))
  · obtain ⟨φ⟩ := hpath
    exact (PaperLib.SimpleGraph.Iso.distSpectralRadius_eq φ.compl).ge
  · exact (pathGraphCompl_distSpectralRadius_lt hV hT hstar hpath).le

/-- Equality characterization for distance spectral radius minimality of
`(pathGraph (Fintype.card V))ᶜ`: for a finite non-star tree `T` on `n ≥ 4` vertices,
`λ₁(Tᶜ) = λ₁((pathGraph n)ᶜ)` if and only if `T ≃g pathGraph n`. -/
theorem distSpectralRadius_compl_eq_pathGraph_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hV : 4 ≤ Fintype.card V) (hT : T.IsTree)
    (hstar : ¬ Nonempty (T ≃g starGraph (⟨0, by omega⟩ : Fin (Fintype.card V)))) :
    Tᶜ.distSpectralRadius = (pathGraph (Fintype.card V))ᶜ.distSpectralRadius ↔
      Nonempty (T ≃g pathGraph (Fintype.card V)) :=
  ⟨fun heq ↦ by
    by_contra hpath
    exact (pathGraphCompl_distSpectralRadius_lt hV hT hstar hpath).ne' heq,
   fun ⟨φ⟩ ↦ PaperLib.SimpleGraph.Iso.distSpectralRadius_eq φ.compl⟩

private def broomFiveEdge (a b : Fin 5) : Bool :=
  let pair (x y : Fin 5) : Bool := (a == x && b == y) || (a == y && b == x)
  pair 0 1 || pair 1 2 || pair 2 3 || pair 1 4

/-- Minimal `5`-vertex non-star, non-path tree (`0-1-2-3` with pendant `4` at `1`) witnessing joint
satisfiability of the Final Theorem and repaired Theorem `\label{Dist-comple-min}` hypotheses. -/
def broomFive : SimpleGraph (Fin 5) where
  Adj a b := broomFiveEdge a b = true
  symm := ⟨fun a b h ↦ by revert a b h; decide⟩
  loopless := ⟨fun a h ↦ by revert a h; decide⟩

theorem broomFive_def :
    broomFive.Adj = fun a b : Fin 5 ↦
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
      (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
      (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨
      (a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 1) := by
  funext a b; apply propext
  change broomFiveEdge a b = true ↔ _
  revert a b; decide

private local instance instDecidableRelBroomFive : DecidableRel broomFive.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (broomFiveEdge a b = true))

/-- `broomFive` satisfies every hypothesis of the Final Theorem (`4 ≤ 5`, `IsTree`,
`¬ Iso starGraph`, `¬ Iso pathGraph`), so `ρ_α((pathGraph 5)ᶜ) < ρ_α(broomFiveᶜ)` holds for all
`0 ≤ α ≤ 1`. -/
theorem broomFive_joint_witness :
    broomFive.IsTree ∧
      ¬ Nonempty (broomFive ≃g starGraph (0 : Fin 5)) ∧
      ¬ Nonempty (broomFive ≃g pathGraph 5) ∧
      ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
        (pathGraph 5)ᶜ.distAlphaSpectralRadius α < broomFiveᶜ.distAlphaSpectralRadius α := by
  have hT : broomFive.IsTree := by
    refine isTree_iff_connected_and_card.mpr ⟨⟨fun a b ↦ ?_⟩, ?_⟩
    · have hto0 : ∀ x : Fin 5, broomFive.Reachable x 0 := fun x ↦ by
        fin_cases x
        · exact .refl 0
        · exact Adj.reachable (show broomFive.Adj 1 0 by decide)
        · exact (Adj.reachable (show broomFive.Adj 2 1 by decide)).trans
            (Adj.reachable (show broomFive.Adj 1 0 by decide))
        · exact (Adj.reachable (show broomFive.Adj 3 2 by decide)).trans
            ((Adj.reachable (show broomFive.Adj 2 1 by decide)).trans
              (Adj.reachable (show broomFive.Adj 1 0 by decide)))
        · exact (Adj.reachable (show broomFive.Adj 4 1 by decide)).trans
            (Adj.reachable (show broomFive.Adj 1 0 by decide))
      exact (hto0 a).trans (hto0 b).symm
    · have hsum : ∑ v : Fin 5, broomFive.degree v = 8 := by decide
      have hhand := broomFive.sum_degrees_eq_twice_card_edges
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, ← edgeFinset_card]
      omega
  have h03 : broomFive.dist 0 3 = 3 := by
    let p : broomFive.Walk 0 3 :=
      .cons (v := 1) (by decide) (.cons (v := 2) (by decide) (.cons (v := 3) (by decide) .nil))
    have hp : p.IsPath := by rw [Walk.isPath_def]; decide
    rw [← hT.uniquePath_length_eq_dist, (hT.uniquePath_eq_of_isPath hp).symm]; rfl
  have hd3 : 3 ≤ broomFive.diam := by
    have := dist_le_diam (connected_iff_ediam_ne_top.mp hT.connected) (u := (0 : Fin 5)) (v := 3)
    omega
  have hnstar : ¬ Nonempty (broomFive ≃g starGraph (0 : Fin 5)) := fun ⟨e⟩ ↦ by
    have hd := iso_diam_eq e
    rw [diam_starGraph_eq_two (by decide)] at hd
    omega
  have hnpath : ¬ Nonempty (broomFive ≃g pathGraph 5) := fun ⟨e⟩ ↦ by
    have hdeg1 : broomFive.degree 1 = 3 := by decide
    have hdeg_e := e.degree_eq 1
    generalize hq : e 1 = q at hdeg_e
    have hle : (pathGraph 5).degree q ≤ 2 := by fin_cases q <;> decide
    omega
  refine ⟨hT, hnstar, hnpath, fun α hα0 hα1 ↦ ?_⟩
  exact pathGraphCompl_distAlphaSpectralRadius_lt (by decide) hT hnstar hnpath hα0 hα1

end ExtremalPathComplement

end Papers.arxiv_2306_05155
