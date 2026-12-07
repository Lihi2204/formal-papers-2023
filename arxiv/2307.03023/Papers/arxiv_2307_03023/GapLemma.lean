module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Nenna, Paul Pegon, "Convergence rate
   of entropy-regularized multi-marginal optimal transport costs", arXiv:2307.03023v3,
   https://arxiv.org/abs/2307.03023, DOI: https://doi.org/10.4153/s0008414x24000257. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2307_03023.KantorovichDuality
public import Papers.arxiv_2307_03023.ChartRegularity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Quadratic Duality Gap Lower Bound and Pass Support Dimension Bound

This module formalizes Lemma 4.1 (`gap_lemma`, the local quadratic detachment lower bound for the
Kantorovich duality gap in diagonalized $C^2$ coordinates) and Theorem 2.1 (`thm_bound_support`,
Pass 2012 Theorem 2.3 bounding the local Lipschitz submanifold dimension of the support of an
optimal multi-marginal transport plan by $\sum_{i=1}^m d_i - d^+(g)$) from Nenna and Pegon
(2024), *Convergence rate of entropy-regularized multi-marginal optimal transport costs*.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2307_03023

/-! ### Bipartition Splicing and Discrete Cross-Difference Inequality -/

section CrossDifference

/-- Combines `xL` on `p.left` and `xR` on `p.right` along a nontrivial bipartition `p`. -/
@[expose] def splice {m : ℕ} {α : Fin m → Type*} (p : Bipartition m)
    (xL xR : ∀ i, α i) (i : Fin m) : α i :=
  if i ∈ p.left then xL i else xR i

/-- Definitional unfolding of `splice`. -/
theorem splice_def {m : ℕ} {α : Fin m → Type*} (p : Bipartition m)
    (xL xR : ∀ i, α i) :
    splice p xL xR = fun i ↦ if i ∈ p.left then xL i else xR i :=
  rfl

/-- Evaluation of `splice` on the left block `p.left`. -/
@[simp]
theorem splice_apply_of_mem_left {m : ℕ} {α : Fin m → Type*} (p : Bipartition m)
    (xL xR : ∀ i, α i) {i : Fin m} (hi : i ∈ p.left) :
    splice p xL xR i = xL i :=
  ite_eq_left_iff.mpr fun h ↦ absurd hi h

/-- Evaluation of `splice` outside `p.left`. -/
@[simp]
theorem splice_apply_of_notMem_left {m : ℕ} {α : Fin m → Type*} (p : Bipartition m)
    (xL xR : ∀ i, α i) {i : Fin m} (hi : i ∉ p.left) :
    splice p xL xR i = xR i :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hi

/-- Evaluation of `splice` on the right block `p.right`. -/
@[simp]
theorem splice_apply_of_mem_right {m : ℕ} {α : Fin m → Type*} (p : Bipartition m)
    (xL xR : ∀ i, α i) {i : Fin m} (hi : i ∈ p.right) :
    splice p xL xR i = xR i :=
  ite_eq_right_iff.mpr fun h ↦ absurd h ((p.mem_right_iff i).mp hi)

/-- Splicing two points in a product set `Set.univ.pi K` remains in `Set.univ.pi K`. -/
theorem splice_mem_univ_pi {m : ℕ} {α : Fin m → Type*} {K : ∀ i, Set (α i)}
    (p : Bipartition m) {xL xR : ∀ i, α i}
    (hxL : xL ∈ Set.univ.pi K) (hxR : xR ∈ Set.univ.pi K) :
    splice p xL xR ∈ Set.univ.pi K := by
  intro i _
  by_cases hi : i ∈ p.left
  · rw [splice_apply_of_mem_left p xL xR hi]
    exact hxL i (mem_univ i)
  · rw [splice_apply_of_notMem_left p xL xR hi]
    exact hxR i (mem_univ i)

private theorem bddBelow_cConjugate_set {m : ℕ} {α : Fin m → Type*}
    [∀ i, TopologicalSpace (α i)] {K : ∀ i, Set (α i)} (hK : ∀ i, IsCompact (K i))
    {c : (∀ i, α i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K))
    {φ : ∀ i, α i → ℝ} (hφ : ∀ i, ContinuousOn (φ i) (K i))
    (i : Fin m) {x : α i} (hx : x ∈ K i) :
    BddBelow {v : ℝ | ∃ y : ∀ j, α j,
      (∀ j, j ≠ i → y j ∈ K j) ∧ y i = x ∧
      v = c y - ∑ j ∈ Finset.univ.erase i, φ j (y j)} := by
  let F : (∀ j, α j) → ℝ := fun y ↦ c y - ∑ j ∈ Finset.univ.erase i, φ j (y j)
  have hF_cont : ContinuousOn F (Set.univ.pi K) :=
    hc.sub (continuousOn_finsetSum _ fun j _ ↦
      (hφ j).comp (continuous_apply j).continuousOn fun y hy ↦ hy j (mem_univ j))
  obtain ⟨B, hB⟩ := (isCompact_univ_pi hK).bddBelow_image hF_cont
  refine ⟨B, ?_⟩
  rintro v ⟨y, hyK, hyi, rfl⟩
  refine hB ⟨y, fun j _ ↦ ?_, rfl⟩
  by_cases hji : j = i
  · subst hji; exact hyi ▸ hx
  · exact hyK j hji

/-- Discrete cross-difference lower bound for $c$-conjugate potentials across a nontrivial
bipartition `p`: `c x' - c (splice p x' x) - c (splice p x x') + c x ≤ E(x') + E(x)`. -/
theorem dualityGap_add_ge_cross_diff {m : ℕ} {α : Fin m → Type*}
    [∀ i, TopologicalSpace (α i)] {K : ∀ i, Set (α i)} (hK : ∀ i, IsCompact (K i))
    {c : (∀ i, α i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K))
    {φ : ∀ i, α i → ℝ} (hφ : ∀ i, ContinuousOn (φ i) (K i))
    (hconj : IsCConjugate c K φ)
    {x x' : ∀ i, α i} (hx : x ∈ Set.univ.pi K) (hx' : x' ∈ Set.univ.pi K)
    (p : Bipartition m) :
    c x' - c (splice p x' x) - c (splice p x x') + c x ≤
      dualityGap c φ x' + dualityGap c φ x := by
  obtain ⟨i₀, hi₀⟩ := p.left_nonempty
  obtain ⟨j₀, hj₀⟩ := p.right_nonempty
  have hy₁_mem : splice p x' x ∈ Set.univ.pi K := splice_mem_univ_pi p hx' hx
  have hy₂_mem : splice p x x' ∈ Set.univ.pi K := splice_mem_univ_pi p hx hx'
  have hφ_i₀ : φ i₀ (x' i₀) ≤
      c (splice p x' x) - ∑ k ∈ Finset.univ.erase i₀, φ k (splice p x' x k) := by
    rw [hconj i₀ (x' i₀) (hx' i₀ (mem_univ i₀))]
    exact csInf_le (bddBelow_cConjugate_set hK hc hφ i₀ (hx' i₀ (mem_univ i₀)))
      ⟨splice p x' x, fun k _ ↦ hy₁_mem k (mem_univ k),
       splice_apply_of_mem_left p x' x hi₀, rfl⟩
  have hφ_j₀ : φ j₀ (x' j₀) ≤
      c (splice p x x') - ∑ k ∈ Finset.univ.erase j₀, φ k (splice p x x' k) := by
    rw [hconj j₀ (x' j₀) (hx' j₀ (mem_univ j₀))]
    exact csInf_le (bddBelow_cConjugate_set hK hc hφ j₀ (hx' j₀ (mem_univ j₀)))
      ⟨splice p x x', fun k _ ↦ hy₂_mem k (mem_univ k),
       splice_apply_of_mem_right p x x' hj₀, rfl⟩
  have hsum_left : ∑ k : Fin m, φ k (x' k) ≤
      c (splice p x' x) + ∑ k ∈ p.right, (φ k (x' k) - φ k (x k)) := by
    have hsplit : ∑ k : Fin m, φ k (x' k) =
        φ i₀ (x' i₀) + ∑ k ∈ Finset.univ.erase i₀, φ k (x' k) :=
      (Finset.add_sum_erase Finset.univ (fun k ↦ φ k (x' k)) (Finset.mem_univ i₀)).symm
    have hdiff : ∑ k ∈ Finset.univ.erase i₀, (φ k (x' k) - φ k (splice p x' x k)) =
        ∑ k ∈ p.right, (φ k (x' k) - φ k (x k)) := by
      have herase : Finset.univ.erase i₀ = p.left.erase i₀ ∪ p.right := by
        ext k; simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, Finset.mem_union,
          Bipartition.mem_right_iff]
        by_cases hki₀ : k = i₀
        · rw [hki₀]; simp [hi₀]
        · simp [hki₀, em]
      rw [herase,
        Finset.sum_union (p.disjoint_left_right.mono_left (Finset.erase_subset i₀ p.left)),
        Finset.sum_eq_zero (fun k hk ↦ by
          simp [splice_apply_of_mem_left p x' x (Finset.mem_of_mem_erase hk)]),
        zero_add]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [splice_apply_of_mem_right p x' x hk]
    rw [hsplit]; rw [Finset.sum_sub_distrib] at hdiff; linarith
  have hsum_right : ∑ k : Fin m, φ k (x' k) ≤
      c (splice p x x') + ∑ k ∈ p.left, (φ k (x' k) - φ k (x k)) := by
    have hsplit : ∑ k : Fin m, φ k (x' k) =
        φ j₀ (x' j₀) + ∑ k ∈ Finset.univ.erase j₀, φ k (x' k) :=
      (Finset.add_sum_erase Finset.univ (fun k ↦ φ k (x' k)) (Finset.mem_univ j₀)).symm
    have hdiff : ∑ k ∈ Finset.univ.erase j₀, (φ k (x' k) - φ k (splice p x x' k)) =
        ∑ k ∈ p.left, (φ k (x' k) - φ k (x k)) := by
      have herase : Finset.univ.erase j₀ = p.left ∪ p.right.erase j₀ := by
        ext k; simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, Finset.mem_union,
          Bipartition.mem_right_iff]
        by_cases hkj₀ : k = j₀
        · rw [hkj₀]; simp [(p.mem_right_iff j₀).mp hj₀]
        · simp [hkj₀, em]
      have hzero_right : ∑ k ∈ p.right.erase j₀, (φ k (x' k) - φ k (splice p x x' k)) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          simp [splice_apply_of_mem_right p x x' (Finset.mem_of_mem_erase hk)]
      rw [herase,
        Finset.sum_union (p.disjoint_left_right.mono_right (Finset.erase_subset j₀ p.right)),
        hzero_right, add_zero]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [splice_apply_of_mem_left p x x' hk]
    rw [hsplit]; rw [Finset.sum_sub_distrib] at hdiff; linarith
  have hsum_tot :
      ∑ k ∈ p.left, (φ k (x' k) - φ k (x k)) + ∑ k ∈ p.right, (φ k (x' k) - φ k (x k)) =
        ∑ k : Fin m, φ k (x' k) - ∑ k : Fin m, φ k (x k) := by
    rw [← Finset.sum_union p.disjoint_left_right, p.left_union_right, Finset.sum_sub_distrib]
  rw [dualityGap_def, dualityGap_def]
  linarith

end CrossDifference

/-! ### Second-Order Mixed Taylor Integral Formula and Continuity Modulus -/

section MixedTaylor

/-- Canonical continuous linear equivalence between `∀ i, ℝ^{d_i}` and `TangentProd d`. -/
def toTangentProd {m : ℕ} (d : Fin m → ℕ) :
    (∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) ≃L[ℝ] TangentProd d :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w ↦ WithLp.toLp 2 (fun ik : Σ i : Fin m, Fin (d i) ↦ (w ik.1).ofLp ik.2)
      invFun := fun v i ↦ WithLp.toLp 2 (fun k : Fin (d i) ↦ v.ofLp ⟨i, k⟩)
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl
      left_inv := fun _ ↦ by ext i k; rfl
      right_inv := fun _ ↦ by ext ⟨i, k⟩; rfl }

@[simp]
lemma tangentBlockProj_toTangentProd {m : ℕ} (d : Fin m → ℕ)
    (w : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) (i : Fin m) :
    tangentBlockProj d i (toTangentProd d w) = w i := by ext k; rfl

@[simp]
lemma toTangentProd_symm_apply {m : ℕ} (d : Fin m → ℕ) (v : TangentProd d) (i : Fin m) :
    (toTangentProd d).symm v i = tangentBlockProj d i v := by ext k; rfl

private lemma norm_apply_le_norm_toTangentProd {m : ℕ} (d : Fin m → ℕ)
    (w : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) (i : Fin m) :
    ‖w i‖ ≤ ‖toTangentProd d w‖ := by
  have hsq : ‖w i‖ ^ 2 ≤ ‖toTangentProd d w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let emb : Fin (d i) ↪ Σ j : Fin m, Fin (d j) := ⟨fun k ↦ ⟨i, k⟩, fun _ _ h ↦ by simpa using h⟩
    calc
      ∑ k : Fin (d i), ‖(w i).ofLp k‖ ^ 2
        = ∑ ik ∈ Finset.univ.map emb, ‖(toTangentProd d w).ofLp ik‖ ^ 2 := by
            rw [Finset.sum_map]; rfl
      _ ≤ ∑ ik : Σ j : Fin m, Fin (d j), ‖(toTangentProd d w).ofLp ik‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  nlinarith [norm_nonneg (w i), norm_nonneg (toTangentProd d w)]

private lemma norm_le_norm_toTangentProd {m : ℕ} (d : Fin m → ℕ)
    (w : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) :
    ‖w‖ ≤ ‖toTangentProd d w‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (norm_apply_le_norm_toTangentProd d w)

private lemma norm_splice_zero_le {m : ℕ} (p : Bipartition m)
    {d : Fin m → ℕ} (w : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) :
    ‖splice p w 0‖ ≤ ‖w‖ ∧ ‖splice p 0 w‖ ≤ ‖w‖ := by
  refine ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_,
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_⟩
  · by_cases hi : i ∈ p.left
    · rw [splice_apply_of_mem_left p w 0 hi]; exact norm_le_pi_norm w i
    · rw [splice_apply_of_notMem_left p w 0 hi]; simp [norm_nonneg w]
  · by_cases hi : i ∈ p.left
    · rw [splice_apply_of_mem_left p 0 w hi]; simp [norm_nonneg w]
    · rw [splice_apply_of_notMem_left p 0 w hi]; exact norm_le_pi_norm w i

private lemma fderiv_fderiv_splice_eq_half_mixedHessianForm {m : ℕ} {d : Fin m → ℕ}
    {cChart : (∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) → ℝ}
    {z : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))}
    (hc : ContDiffAt ℝ 2 cChart z) (p : Bipartition m)
    (w : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) :
    fderiv ℝ (fderiv ℝ cChart) z (splice p 0 w) (splice p w 0) =
      (1 / 2 : ℝ) * mixedHessianForm cChart z p (toTangentProd d w) (toTangentProd d w) := by
  rw [fderiv_fderiv_eq_sum_mixedHessianBlock, mixedHessianForm_apply_self hc p (toTangentProd d w)]
  have hsum_left : ∀ i : Fin m,
      (∑ j : Fin m, mixedHessianBlock cChart z i j (splice p 0 w i) (splice p w 0 j)) =
      ∑ j ∈ p.left, mixedHessianBlock cChart z i j (splice p 0 w i) (w j) := by
    intro i; rw [← Finset.sum_subset (Finset.subset_univ p.left)]
    · exact Finset.sum_congr rfl fun j hj ↦ by rw [splice_apply_of_mem_left p w 0 hj]
    · intro j _ hj; rw [splice_apply_of_notMem_left p w 0 hj]; simp
  simp_rw [hsum_left]; rw [Finset.sum_comm]
  have hsum_right : ∀ j ∈ p.left,
      (∑ i : Fin m, mixedHessianBlock cChart z i j (splice p 0 w i) (w j)) =
      ∑ i ∈ p.right, mixedHessianBlock cChart z j i (w j) (w i) := by
    intro j _; rw [← Finset.sum_subset (Finset.subset_univ p.right)]
    · exact Finset.sum_congr rfl fun i hi ↦ by
        rw [splice_apply_of_mem_right p 0 w hi, mixedHessianBlock_symm hc i j]
    · intro i _ hi
      have hiL : i ∈ p.left := by rwa [Bipartition.mem_right_iff, not_not] at hi
      rw [splice_apply_of_mem_left p 0 w hiL]; simp
  rw [Finset.sum_congr rfl hsum_right]
  simp only [tangentBlockProj_toTangentProd]
  ring

private lemma bilinear_segment_mem_box {m : ℕ} {d : Fin m → ℕ} {R : Fin m → ℝ}
    {y y' : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))}
    (hy : y ∈ Set.univ.pi fun i ↦ Metric.ball (0 : EuclideanSpace ℝ (Fin (d i))) (R i))
    (hy' : y' ∈ Set.univ.pi fun i ↦ Metric.ball (0 : EuclideanSpace ℝ (Fin (d i))) (R i))
    (p : Bipartition m) {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    y + s • splice p (y' - y) 0 + t • splice p 0 (y' - y) ∈
      Set.univ.pi fun i ↦ Metric.ball (0 : EuclideanSpace ℝ (Fin (d i))) (R i) := by
  intro i _
  by_cases hi : i ∈ p.left
  · have hcoord : (y + s • splice p (y' - y) 0 + t • splice p 0 (y' - y)) i =
        (1 - s) • y i + s • y' i := by
      simp only [Pi.add_apply, Pi.smul_apply, splice_apply_of_mem_left p (y' - y) 0 hi,
        splice_apply_of_mem_left p 0 (y' - y) hi, Pi.sub_apply, Pi.zero_apply, smul_zero, add_zero]
      module
    rw [hcoord]
    exact (convex_ball (0 : EuclideanSpace ℝ (Fin (d i))) (R i))
      (hy i (mem_univ i)) (hy' i (mem_univ i)) (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  · have hcoord : (y + s • splice p (y' - y) 0 + t • splice p 0 (y' - y)) i =
        (1 - t) • y i + t • y' i := by
      simp only [Pi.add_apply, Pi.smul_apply, splice_apply_of_notMem_left p (y' - y) 0 hi,
        splice_apply_of_notMem_left p 0 (y' - y) hi, Pi.sub_apply, Pi.zero_apply, smul_zero,
        add_zero]
      module
    rw [hcoord]
    exact (convex_ball (0 : EuclideanSpace ℝ (Fin (d i))) (R i))
      (hy i (mem_univ i)) (hy' i (mem_univ i)) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

private lemma contDiffOn_two_fderiv_fderiv_continuousOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → F} (hf : ContDiffOn ℝ 2 f Ω) :
    ContinuousOn (fderiv ℝ (fderiv ℝ f)) Ω := by
  have h1 : ContDiffOn ℝ 1 (fderivWithin ℝ f Ω) Ω :=
    hf.fderivWithin hΩ.uniqueDiffOn (m := 1) (by norm_num)
  have h2 : ContinuousOn (fderivWithin ℝ (fderivWithin ℝ f Ω) Ω) Ω :=
    (h1.fderivWithin hΩ.uniqueDiffOn (m := 0) (by norm_num)).continuousOn
  refine h2.congr fun z hz ↦ ?_
  have heq : fderivWithin ℝ f Ω =ᶠ[𝓝 z] fderiv ℝ f := by
    filter_upwards [hΩ.mem_nhds hz] with w hw
    exact fderivWithin_of_isOpen hΩ hw
  rw [(heq.filter_mono nhdsWithin_le_nhds).fderivWithin_eq (fderivWithin_of_isOpen hΩ hz),
    fderivWithin_of_isOpen hΩ hz]

private theorem cross_diff_eq_double_integral {m : ℕ} {d : Fin m → ℕ} {R : Fin m → ℝ}
    {cChart : (∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) → ℝ}
    (hc : ContDiffOn ℝ 2 cChart
      (Set.univ.pi fun i ↦ Metric.ball (0 : EuclideanSpace ℝ (Fin (d i))) (R i)))
    {y y' : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))}
    (hy : y ∈ Set.univ.pi fun i ↦ Metric.ball (0 : EuclideanSpace ℝ (Fin (d i))) (R i))
    (hy' : y' ∈ Set.univ.pi fun i ↦ Metric.ball (0 : EuclideanSpace ℝ (Fin (d i))) (R i))
    (p : Bipartition m) :
    cChart y' - cChart (splice p y' y) - cChart (splice p y y') + cChart y =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        (1 / 2 : ℝ) * mixedHessianForm cChart
          (y + s • splice p (y' - y) 0 + t • splice p 0 (y' - y)) p
          (toTangentProd d (y' - y)) (toTangentProd d (y' - y)) := by
  let Ω := Set.univ.pi fun i ↦ Metric.ball (0 : EuclideanSpace ℝ (Fin (d i))) (R i)
  have hΩ_open : IsOpen Ω := isOpen_set_pi finite_univ fun i _ ↦ Metric.isOpen_ball
  let yL := splice p (y' - y) 0
  let yR := splice p 0 (y' - y)
  have hc_at : ∀ z ∈ Ω, ContDiffAt ℝ 2 cChart z := fun z hz ↦
    hc.contDiffAt (hΩ_open.mem_nhds hz)
  have hdf1_cont : ContinuousOn (fderiv ℝ cChart) Ω :=
    (hc.fderivWithin hΩ_open.uniqueDiffOn (m := 1) (by norm_num)).continuousOn.congr
      fun z hz ↦ (fderivWithin_of_isOpen hΩ_open hz).symm
  have hdf2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ cChart)) Ω :=
    contDiffOn_two_fderiv_fderiv_continuousOn hΩ_open hc
  have hpt_endpoints :
      y + (0 : ℝ) • yL + (0 : ℝ) • yR = y ∧
      y + (1 : ℝ) • yL + (0 : ℝ) • yR = splice p y' y ∧
      y + (0 : ℝ) • yL + (1 : ℝ) • yR = splice p y y' ∧
      y + (1 : ℝ) • yL + (1 : ℝ) • yR = y' := by
    refine ⟨by simp, ?_, ?_, ?_⟩
    · ext i; by_cases hi : i ∈ p.left <;> simp [yL, yR, hi]
    · ext i; by_cases hi : i ∈ p.left <;> simp [yL, yR, hi]
    · ext i; by_cases hi : i ∈ p.left <;> simp [yL, yR, hi]
  have h_s_int : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IntervalIntegrable (fun s : ℝ ↦ fderiv ℝ cChart (y + s • yL + t • yR) yL) volume 0 1 := by
    intro t ht
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    have hcurve : Continuous (fun s : ℝ ↦ y + s • yL + t • yR) :=
      (continuous_const.add (continuous_id.smul continuous_const)).add continuous_const
    exact (ContinuousLinearMap.apply ℝ ℝ yL).continuous.comp_continuousOn
      (hdf1_cont.comp hcurve.continuousOn fun s hs ↦ bilinear_segment_mem_box hy hy' p hs ht)
  have hftc_s : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      cChart (y + (1 : ℝ) • yL + t • yR) - cChart (y + (0 : ℝ) • yL + t • yR) =
        ∫ s in (0 : ℝ)..1, fderiv ℝ cChart (y + s • yL + t • yR) yL := by
    intro t ht
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ cChart (y + s • yL + t • yR))
      (f' := fun s : ℝ ↦ fderiv ℝ cChart (y + s • yL + t • yR) yL)
      (fun s hs ↦ ?_) (h_s_int t ht)).symm
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hdiff : HasFDerivAt cChart (fderiv ℝ cChart (y + s • yL + t • yR))
        (y + s • yL + t • yR) :=
      ((hc_at _ (bilinear_segment_mem_box hy hy' p hs ht)).differentiableAt
        (by norm_num)).hasFDerivAt
    have hline : HasDerivAt (fun s' : ℝ ↦ y + s' • yL + t • yR) yL s := by
      simpa using (((hasDerivAt_id s).smul_const yL).const_add y).add_const (t • yR)
    exact hdiff.comp_hasDerivAt s hline
  have hftc_t : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      fderiv ℝ cChart (y + s • yL + (1 : ℝ) • yR) yL -
        fderiv ℝ cChart (y + s • yL + (0 : ℝ) • yR) yL =
        ∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ cChart) (y + s • yL + t • yR) yR yL := by
    intro s hs
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ fderiv ℝ cChart (y + s • yL + t • yR) yL)
      (f' := fun t : ℝ ↦ fderiv ℝ (fderiv ℝ cChart) (y + s • yL + t • yR) yR yL)
      (fun t ht ↦ ?_) ?_).symm
    · rw [Set.uIcc_of_le zero_le_one] at ht
      have hz : y + s • yL + t • yR ∈ Ω := bilinear_segment_mem_box hy hy' p hs ht
      have hdiff : HasFDerivAt (fderiv ℝ cChart)
          (fderiv ℝ (fderiv ℝ cChart) (y + s • yL + t • yR)) (y + s • yL + t • yR) :=
        (((hc_at _ hz).fderiv_right (m := 1) le_rfl).differentiableAt (by norm_num)).hasFDerivAt
      have hline : HasDerivAt (fun t' : ℝ ↦ y + s • yL + t' • yR) yR t := by
        simpa using ((hasDerivAt_id t).smul_const yR).const_add (y + s • yL)
      exact (ContinuousLinearMap.apply ℝ ℝ yL).hasFDerivAt.comp_hasDerivAt t
        (hdiff.comp_hasDerivAt t hline)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      have hcurve : Continuous (fun t : ℝ ↦ y + s • yL + t • yR) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hlin : Continuous (fun L : (∀ i, EuclideanSpace ℝ (Fin (d i))) →L[ℝ]
          (∀ i, EuclideanSpace ℝ (Fin (d i))) →L[ℝ] ℝ ↦ L yR yL) :=
        (ContinuousLinearMap.apply ℝ ℝ yL).continuous.comp
          (ContinuousLinearMap.apply ℝ _ yR).continuous
      exact hlin.comp_continuousOn
        (hdf2_cont.comp hcurve.continuousOn fun t ht ↦ bilinear_segment_mem_box hy hy' p hs ht)
  have hint1 := hftc_s 1 ⟨zero_le_one, le_rfl⟩
  have hint0 := hftc_s 0 ⟨le_rfl, zero_le_one⟩
  have hint_sub :
      (∫ s in (0 : ℝ)..1, fderiv ℝ cChart (y + s • yL + (1 : ℝ) • yR) yL) -
      (∫ s in (0 : ℝ)..1, fderiv ℝ cChart (y + s • yL + (0 : ℝ) • yR) yL) =
      ∫ s in (0 : ℝ)..1, (fderiv ℝ cChart (y + s • yL + (1 : ℝ) • yR) yL -
        fderiv ℝ cChart (y + s • yL + (0 : ℝ) • yR) yL) :=
    (intervalIntegral.integral_sub
      (h_s_int 1 ⟨zero_le_one, le_rfl⟩) (h_s_int 0 ⟨le_rfl, zero_le_one⟩)).symm
  have h_expand : cChart y' - cChart (splice p y' y) - cChart (splice p y y') + cChart y =
      (cChart (y + (1 : ℝ) • yL + (1 : ℝ) • yR) - cChart (y + (0 : ℝ) • yL + (1 : ℝ) • yR)) -
      (cChart (y + (1 : ℝ) • yL + (0 : ℝ) • yR) - cChart (y + (0 : ℝ) • yL + (0 : ℝ) • yR)) := by
    rw [hpt_endpoints.1, hpt_endpoints.2.1, hpt_endpoints.2.2.1, hpt_endpoints.2.2.2]
    ring
  rw [h_expand, hint1, hint0, hint_sub]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hs
  rw [hftc_t s hs]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  exact fderiv_fderiv_splice_eq_half_mixedHessianForm
    (hc_at _ (bilinear_segment_mem_box hy hy' p hs ht)) p (y' - y)

private def ballModulus {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : E → F) (x₀ : E) (r₀ r : ℝ) : ℝ :=
  sSup {‖f x - f x₀‖ | x ∈ Metric.closedBall x₀ (min (max r 0) r₀)}

private lemma ballModulus_nonneg {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : E → F) (x₀ : E) {r₀ : ℝ} (hr₀ : 0 < r₀) (r : ℝ) :
    0 ≤ ballModulus f x₀ r₀ r := by
  have hx₀ : x₀ ∈ Metric.closedBall x₀ (min (max r 0) r₀) := by
    rw [Metric.mem_closedBall, dist_self]
    exact le_min (le_max_right r 0) hr₀.le
  refine Real.sSup_nonneg ?_
  rintro _ ⟨x, _, rfl⟩
  exact norm_nonneg _

private lemma norm_sub_le_ballModulus {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [ProperSpace E] {f : E → F} {x₀ : E} {r₀ : ℝ}
    (hf : ContinuousOn f (Metric.closedBall x₀ r₀))
    {r : ℝ} {x : E} (hx : x ∈ Metric.closedBall x₀ (min (max r 0) r₀)) :
    ‖f x - f x₀‖ ≤ ballModulus f x₀ r₀ r := by
  have hsub : Metric.closedBall x₀ (min (max r 0) r₀) ⊆ Metric.closedBall x₀ r₀ :=
    Metric.closedBall_subset_closedBall (min_le_right _ _)
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ r₀).bddAbove_image
    ((hf.sub continuousOn_const).norm)
  refine le_csSup ⟨M, ?_⟩ ⟨x, hx, rfl⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hM ⟨z, hsub hz, rfl⟩

private lemma tendsto_ballModulus_zero {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : E → F} {x₀ : E} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hf : ContinuousOn f (Metric.closedBall x₀ r₀)) :
    Tendsto (ballModulus f x₀ r₀) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hf_at : ContinuousAt f x₀ := hf.continuousAt (Metric.closedBall_mem_nhds x₀ hr₀)
  obtain ⟨δ, hδ, hfδ⟩ := Metric.continuousAt_iff.mp hf_at (ε / 2) (half_pos hε)
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (lt_min hδ hr₀)) fun r hr ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ballModulus_nonneg f x₀ hr₀ r)]
  have hle : ballModulus f x₀ r₀ r ≤ ε / 2 := by
    have hne : {‖f x - f x₀‖ | x ∈ Metric.closedBall x₀ (min (max r 0) r₀)}.Nonempty :=
      ⟨0, x₀, by simp [hr₀.le], by simp⟩
    refine csSup_le hne ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hr
    have hxr : ‖x - x₀‖ < δ := by
      have h1 : min (max r 0) r₀ ≤ max r 0 := min_le_left _ _
      have h2 : max r 0 ≤ |r| := max_le (le_abs_self r) (abs_nonneg r)
      exact lt_of_le_of_lt (hx.trans (h1.trans h2)) (lt_of_lt_of_le hr (min_le_left δ r₀))
    rw [← dist_eq_norm]
    exact (hfδ (by rwa [dist_eq_norm])).le
  linarith

end MixedTaylor

/-! ### Diagonalizing `C^2` Signature Chart and Lemma 4.1 (`gap_lemma`) -/

section GapLemmaSection

/-- Local $C^2$ chart `u = (u⁺, u⁻, u⁰)` around `xbar` diagonalizing a bilinear form
`g ∈ G_c` of signature `(dPlus, dMinus, dZero)` and witnessing the quadratic detachment
inequality `\label{gap_inequality}` of Lemma 4.1. -/
structure SignatureChart {N m : ℕ} (d : Fin m → ℕ)
    (X : Fin m → Set (EuclideanSpace ℝ (Fin N)))
    (K : Fin m → Set (EuclideanSpace ℝ (Fin N)))
    (c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ)
    (φ : Fin m → EuclideanSpace ℝ (Fin N) → ℝ)
    (xbar : Fin m → EuclideanSpace ℝ (Fin N))
    (dPlus dMinus dZero : ℕ) where
  /-- Forward chart map `u = (u⁺, u⁻, u⁰)` near `xbar`. -/
  u : (Fin m → EuclideanSpace ℝ (Fin N)) →
    EuclideanSpace ℝ (Fin dPlus) × EuclideanSpace ℝ (Fin dMinus) × EuclideanSpace ℝ (Fin dZero)
  /-- Local inverse chart map `u⁻¹` on `Metric.ball 0 (2 * ρ)`. -/
  u_inv :
    EuclideanSpace ℝ (Fin dPlus) × EuclideanSpace ℝ (Fin dMinus) × EuclideanSpace ℝ (Fin dZero) →
    (Fin m → EuclideanSpace ℝ (Fin N))
  /-- Open neighborhood `U` of `xbar` in `(ℝ^N)^m`. -/
  U : Set (Fin m → EuclideanSpace ℝ (Fin N))
  /-- Ball radius `ρ > 0` in the chart target. -/
  ρ : ℝ
  /-- Lipschitz constant of `u` on `U ∩ ∏_i X_i`. -/
  L_u : ℝ≥0
  /-- Lipschitz constant of `u_inv` on `Metric.ball 0 ρ`. -/
  L_u_inv : ℝ≥0
  /-- Quadratic error modulus `η(r) ≥ 0` tending to `0` as `r → 0⁺`. -/
  η : ℝ → ℝ
  isOpen_U : IsOpen U
  xbar_mem_U : xbar ∈ U
  u_xbar : u xbar = 0
  rho_pos : 0 < ρ
  contDiffOn_u : ContDiffOn ℝ 2 u U
  contDiffOn_u_inv : ContDiffOn ℝ 2 u_inv (Metric.ball 0 (2 * ρ))
  mapsTo_u : MapsTo u (U ∩ Set.univ.pi X)
    (Metric.ball 0 ρ ×ˢ Metric.ball 0 ρ ×ˢ Metric.ball 0 ρ)
  mapsTo_u_inv : MapsTo u_inv
    (Metric.ball 0 ρ ×ˢ Metric.ball 0 ρ ×ˢ Metric.ball 0 ρ) (U ∩ Set.univ.pi X)
  leftInvOn : LeftInvOn u_inv u (U ∩ Set.univ.pi X)
  rightInvOn : RightInvOn u_inv u (Metric.ball 0 ρ ×ˢ Metric.ball 0 ρ ×ˢ Metric.ball 0 ρ)
  lipschitzOnWith_u : LipschitzOnWith L_u u (U ∩ Set.univ.pi X)
  lipschitzOnWith_u_inv : LipschitzOnWith L_u_inv u_inv
    (Metric.ball 0 ρ ×ˢ Metric.ball 0 ρ ×ˢ Metric.ball 0 ρ)
  eta_nonneg : ∀ r : ℝ, 0 ≤ η r
  eta_tendsto : Tendsto η (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0)
  factors_through_localCharts :
    ∃ (W' : Fin m → Set (EuclideanSpace ℝ (Fin N))) (R' : Fin m → ℝ)
      (ψ' : ∀ i : Fin m, EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (d i)))
      (ψ_inv' : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin N))
      (Q : TangentProd d ≃L[ℝ]
        EuclideanSpace ℝ (Fin dPlus) × EuclideanSpace ℝ (Fin dMinus) ×
          EuclideanSpace ℝ (Fin dZero))
      (u₀ : EuclideanSpace ℝ (Fin dPlus) × EuclideanSpace ℝ (Fin dMinus) ×
        EuclideanSpace ℝ (Fin dZero)),
      (∀ i, IsLocalC2Chart (X i) (xbar i) (W' i) (R' i) (ψ' i) (ψ_inv' i)) ∧
      U ⊆ Set.univ.pi W' ∧
      ∀ x ∈ U, u x = Q (toTangentProd d (fun i ↦ ψ' i (x i))) - u₀
  gap_ineq : ∀ {r : ℝ}, 0 < r → Metric.ball xbar r ⊆ U →
    ∀ x ∈ Set.univ.pi K ∩ Metric.ball xbar r,
    ∀ x' ∈ Set.univ.pi K ∩ Metric.ball xbar r,
      (dualityGap c φ x' + dualityGap c φ x) / 2 ≥
        ‖(u x').1 - (u x).1‖ ^ 2 - ‖(u x').2.1 - (u x).2.1‖ ^ 2 - η r * ‖u x' - u x‖ ^ 2

/-- **Lemma 4.1 (`\label{gap_lemma}`)**: around any point `xbar ∈ ∏_i K_i` and any bilinear form
`g ∈ G_c` of signature `(formSigPos g, formSigNeg g, formSigZero g)`, there exists a local
$C^2$ chart `u = (u⁺, u⁻, u⁰)` onto `B_ρ^{d⁺}(0) × B_ρ^{d⁻}(0) × B_ρ^{d⁰}(0)` such that for
all `x, x' ∈ ∏_i K_i ∩ B_r(xbar)` with `B_r(xbar) ⊆ U`,
`(E(x') + E(x)) / 2 ≥ ‖u⁺(x') - u⁺(x)‖² - ‖u⁻(x') - u⁻(x)‖² - η(r) ‖u(x') - u(x)‖²`
with `η(r) → 0` as `r → 0⁺`. -/
theorem gap_lemma {N m : ℕ} {d : Fin m → ℕ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin N))}
    {K : Fin m → Set (EuclideanSpace ℝ (Fin N))}
    (hK_comp : ∀ i, IsCompact (K i))
    (hKX : ∀ i, K i ⊆ X i)
    {c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ}
    (hc : IsC2OnProduct d X c)
    {φ : Fin m → EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ_cont : ∀ i, ContinuousOn (φ i) (K i))
    (hconj : IsCConjugate c K φ)
    {xbar : Fin m → EuclideanSpace ℝ (Fin N)}
    (hxbar : ∀ i, xbar i ∈ K i)
    {W : Fin m → Set (EuclideanSpace ℝ (Fin N))}
    {R : Fin m → ℝ}
    {ψ : ∀ i : Fin m, EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (d i))}
    {ψ_inv : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin N)}
    {g : LinearMap.BilinForm ℝ (TangentProd d)}
    (hchart : ∀ i, IsLocalC2Chart (X i) (xbar i) (W i) (R i) (ψ i) (ψ_inv i))
    (hg : inConvexHullMixedForms (fun y ↦ c (fun i ↦ ψ_inv i (y i))) (fun i ↦ ψ i (xbar i)) g) :
    Nonempty (SignatureChart d X K c φ xbar (formSigPos g) (formSigNeg g) (formSigZero g)) := by
  let dPlus := formSigPos g
  let dMinus := formSigNeg g
  let dZero := formSigZero g
  obtain ⟨Q_lin, hQ_diag⟩ := exists_linearEquiv_diagonal_signature g
  let Q : TangentProd d ≃L[ℝ]
      EuclideanSpace ℝ (Fin dPlus) × EuclideanSpace ℝ (Fin dMinus) × EuclideanSpace ℝ (Fin dZero) :=
    LinearEquiv.toContinuousLinearEquiv Q_lin
  let ψProd : (Fin m → EuclideanSpace ℝ (Fin N)) →
      (∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) := fun x i ↦ ψ i (x i)
  let ybar : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i)) := ψProd xbar
  let u₀ := Q (toTangentProd d ybar)
  let u : (Fin m → EuclideanSpace ℝ (Fin N)) →
      EuclideanSpace ℝ (Fin dPlus) × EuclideanSpace ℝ (Fin dMinus) × EuclideanSpace ℝ (Fin dZero) :=
    fun x ↦ Q (toTangentProd d (ψProd x)) - u₀
  let u_inv :
      EuclideanSpace ℝ (Fin dPlus) × EuclideanSpace ℝ (Fin dMinus) × EuclideanSpace ℝ (Fin dZero) →
      (Fin m → EuclideanSpace ℝ (Fin N)) :=
    fun z i ↦ ψ_inv i (((toTangentProd d).symm (Q.symm (z + u₀))) i)
  let W_prod : Set (Fin m → EuclideanSpace ℝ (Fin N)) := Set.univ.pi W
  have hW_open : IsOpen W_prod := isOpen_set_pi finite_univ fun i _ ↦ (hchart i).1
  have hxbar_W : xbar ∈ W_prod := fun i _ ↦ (hchart i).2.1
  let Ω : Set (∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) :=
    Set.univ.pi fun i ↦ Metric.ball (0 : EuclideanSpace ℝ (Fin (d i))) (R i)
  have hΩ_open : IsOpen Ω := isOpen_set_pi finite_univ fun i _ ↦ Metric.isOpen_ball
  have hybar_Ω : ybar ∈ Ω := fun i _ ↦
    (hchart i).2.2.2.2.2.1 ⟨(hchart i).2.1, hKX i (hxbar i)⟩
  have hψProd_c2 : ContDiffOn ℝ 2 ψProd W_prod :=
    contDiffOn_pi.mpr fun i ↦
      ((hchart i).2.2.2.1).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ EuclideanSpace ℝ (Fin N)) i
          |>.contDiff (n := 2)).contDiffOn
        fun x hx ↦ hx i (mem_univ i)
  have hu_c2_W : ContDiffOn ℝ 2 u W_prod :=
    ((Q.contDiff.comp (toTangentProd d).contDiff).comp_contDiffOn hψProd_c2).sub contDiffOn_const
  obtain ⟨δ₀, hδ₀, hδ₀_Ω⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ_open.mem_nhds hybar_Ω)
  have hψProd_nhds : W_prod ∩ ψProd ⁻¹' Metric.ball ybar (δ₀ / 2) ∈ 𝓝 xbar :=
    Filter.inter_mem (hW_open.mem_nhds hxbar_W)
      ((hψProd_c2.continuousOn.continuousAt (hW_open.mem_nhds hxbar_W)).preimage_mem_nhds
        (Metric.ball_mem_nhds ybar (half_pos hδ₀)))
  obtain ⟨r_lip, hr_lip, hr_lip_nhds⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hψProd_nhds
  have hr_lip_W : Metric.closedBall xbar r_lip ⊆ W_prod := hr_lip_nhds.trans inter_subset_left
  let back :
      EuclideanSpace ℝ (Fin dPlus) × EuclideanSpace ℝ (Fin dMinus) × EuclideanSpace ℝ (Fin dZero) →
      (∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) :=
    fun z ↦ (toTangentProd d).symm (Q.symm (z + u₀))
  have hback_cont : Continuous back :=
    (toTangentProd d).symm.continuous.comp
      (Q.symm.continuous.comp (continuous_id.add continuous_const))
  have hback_zero : back 0 = ybar := by simp [back, u₀]
  have hback_Ω : back ⁻¹' Ω ∈ 𝓝 (0 : _) :=
    hback_cont.continuousAt.preimage_mem_nhds (by rw [hback_zero]; exact hΩ_open.mem_nhds hybar_Ω)
  obtain ⟨ρ₁, hρ₁, hρ₁_Ω⟩ := Metric.nhds_basis_ball.mem_iff.mp hback_Ω
  have hu_inv_contAt : ContinuousAt u_inv 0 := by
    refine continuousAt_pi.mpr fun i ↦ ?_
    have hi_cont : ContinuousAt (ψ_inv i) (back 0 i) := by
      have h2R : back 0 i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d i))) (2 * R i) := by
        have hR := (hchart i).2.2.1
        exact Metric.ball_subset_ball (by linarith)
          (by rw [hback_zero]; exact hybar_Ω i (mem_univ i))
      exact ((hchart i).2.2.2.2.1).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds h2R)
    exact ContinuousAt.comp (f := fun z ↦ back z i) (g := ψ_inv i) hi_cont
      ((continuous_apply i).continuousAt.comp hback_cont.continuousAt)
  have hu_inv_zero : u_inv 0 = xbar := by
    refine funext fun i ↦ ?_
    have hb0 : ((toTangentProd d).symm (Q.symm (0 + u₀))) i = ψ i (xbar i) :=
      congr_fun hback_zero i
    simp only [u_inv, hb0]
    exact (hchart i).2.2.2.2.2.2.2.1 ⟨(hchart i).2.1, hKX i (hxbar i)⟩
  have hu_inv_ball : u_inv ⁻¹' Metric.ball xbar r_lip ∈ 𝓝 (0 : _) :=
    hu_inv_contAt.preimage_mem_nhds (by rw [hu_inv_zero]; exact Metric.ball_mem_nhds xbar hr_lip)
  obtain ⟨ρ₂, hρ₂, hρ₂_ball⟩ := Metric.nhds_basis_ball.mem_iff.mp hu_inv_ball
  let ρ : ℝ := min (ρ₁ / 3) ρ₂
  have hρ : 0 < ρ := lt_min (by positivity) hρ₂
  have h3ρ : 3 * ρ ≤ ρ₁ := by linarith [min_le_left (ρ₁ / 3) ρ₂]
  have hρ_ρ₂ : ρ ≤ ρ₂ := min_le_right (ρ₁ / 3) ρ₂
  have hball_box_iff : ∀ (r : ℝ)
      (z : EuclideanSpace ℝ (Fin dPlus) × EuclideanSpace ℝ (Fin dMinus) ×
        EuclideanSpace ℝ (Fin dZero)),
      z ∈ Metric.ball 0 r ↔
        z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin dPlus)) r ×ˢ
          Metric.ball (0 : EuclideanSpace ℝ (Fin dMinus)) r ×ˢ
          Metric.ball (0 : EuclideanSpace ℝ (Fin dZero)) r := fun r z ↦ by
    simp only [Metric.mem_ball, mem_prod, Prod.dist_eq, max_lt_iff, Prod.fst_zero, Prod.snd_zero]
  have hu_inv_c2 : ContDiffOn ℝ 2 u_inv (Metric.ball 0 (2 * ρ)) := by
    refine contDiffOn_pi.mpr fun i ↦ ?_
    have hback_c2 : ContDiff ℝ 2 back :=
      (toTangentProd d).symm.contDiff.comp (Q.symm.contDiff.comp (contDiff_id.add contDiff_const))
    refine ((hchart i).2.2.2.2.1).comp (contDiff_pi.mp hback_c2 i).contDiffOn fun z hz ↦ ?_
    have hz1 : z ∈ Metric.ball 0 ρ₁ := Metric.ball_subset_ball (by linarith) hz
    have hR := (hchart i).2.2.1
    exact Metric.ball_subset_ball (by linarith) (hρ₁_Ω hz1 i (mem_univ i))
  let U : Set (Fin m → EuclideanSpace ℝ (Fin N)) :=
    W_prod ∩ Metric.ball xbar r_lip ∩ u ⁻¹' Metric.ball 0 ρ
  have hU_open : IsOpen U :=
    (hu_c2_W.continuousOn.mono inter_subset_left).isOpen_inter_preimage
      (hW_open.inter Metric.isOpen_ball) Metric.isOpen_ball
  have hxbar_U : xbar ∈ U :=
    ⟨⟨hxbar_W, Metric.mem_ball_self hr_lip⟩, by simp [u, u₀, ybar, ψProd, hρ]⟩
  have hu_c2_U : ContDiffOn ℝ 2 u U := hu_c2_W.mono (inter_subset_left.trans inter_subset_left)
  have hmaps_u : MapsTo u (U ∩ Set.univ.pi X)
      (Metric.ball 0 ρ ×ˢ Metric.ball 0 ρ ×ˢ Metric.ball 0 ρ) := fun x hx ↦
    (hball_box_iff ρ (u x)).mp hx.1.2
  have hright_inv : RightInvOn u_inv u
      (Metric.ball 0 ρ ×ˢ Metric.ball 0 ρ ×ˢ Metric.ball 0 ρ) := by
    intro z hz
    have hz_ball : z ∈ Metric.ball 0 ρ := (hball_box_iff ρ z).mpr hz
    have hz1 : z ∈ Metric.ball 0 ρ₁ := Metric.ball_subset_ball (by linarith) hz_ball
    have hψ_back : ψProd (u_inv z) = back z := funext fun i ↦
      (hchart i).2.2.2.2.2.2.2.2 (hρ₁_Ω hz1 i (mem_univ i))
    simp [u, hψ_back, back, u₀]
  have hmaps_u_inv : MapsTo u_inv
      (Metric.ball 0 ρ ×ˢ Metric.ball 0 ρ ×ˢ Metric.ball 0 ρ) (U ∩ Set.univ.pi X) := by
    intro z hz
    have hz_ball : z ∈ Metric.ball 0 ρ := (hball_box_iff ρ z).mpr hz
    have hz1 : z ∈ Metric.ball 0 ρ₁ := Metric.ball_subset_ball (by linarith) hz_ball
    have hWX : ∀ i, u_inv z i ∈ W i ∩ X i := fun i ↦
      (hchart i).2.2.2.2.2.2.1 (hρ₁_Ω hz1 i (mem_univ i))
    refine ⟨⟨⟨fun i _ ↦ (hWX i).1, hρ₂_ball (Metric.ball_subset_ball hρ_ρ₂ hz_ball)⟩, ?_⟩,
      fun i _ ↦ (hWX i).2⟩
    rw [mem_preimage, hright_inv hz]
    exact hz_ball
  have hleft_inv : LeftInvOn u_inv u (U ∩ Set.univ.pi X) := by
    intro x hx
    refine funext fun i ↦ ?_
    have hback_x : back (u x) i = ψ i (x i) := by simp [back, u, u₀, ψProd]
    simp only [u_inv, show ((toTangentProd d).symm (Q.symm (u x + u₀))) i = back (u x) i from rfl,
      hback_x]
    exact (hchart i).2.2.2.2.2.2.2.1 ⟨hx.1.1.1 i (mem_univ i), hx.2 i (mem_univ i)⟩
  have hfu_cont : ContinuousOn (fderiv ℝ u) (Metric.closedBall xbar r_lip) := by
    have h1 := (hu_c2_W.fderivWithin hW_open.uniqueDiffOn (m := 1) (by norm_num)).continuousOn
    exact (h1.mono hr_lip_W).congr fun x hx ↦ (fderivWithin_of_isOpen hW_open (hr_lip_W hx)).symm
  obtain ⟨Cu, hCu⟩ := (isCompact_closedBall xbar r_lip).exists_bound_of_continuousOn hfu_cont
  let L_u : ℝ≥0 := ⟨max Cu 0, le_max_right Cu 0⟩
  have hu_lip : LipschitzOnWith L_u u (U ∩ Set.univ.pi X) := by
    have hlip_cb : LipschitzOnWith L_u u (Metric.closedBall xbar r_lip) := by
      refine (convex_closedBall xbar r_lip).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
        (fun x hx ↦ (hu_c2_W.differentiableOn (𝕜 := ℝ) (by norm_num)).differentiableAt
          (hW_open.mem_nhds (hr_lip_W hx)))
        (fun x hx ↦ ?_)
      change ‖fderiv ℝ u x‖ ≤ max Cu 0
      exact (hCu x hx).trans (le_max_left Cu 0)
    exact hlip_cb.mono fun x hx ↦ Metric.ball_subset_closedBall hx.1.1.2
  have hcb_2ρ : Metric.closedBall
      (0 : EuclideanSpace ℝ (Fin dPlus) × EuclideanSpace ℝ (Fin dMinus) ×
        EuclideanSpace ℝ (Fin dZero)) ρ ⊆ Metric.ball 0 (2 * ρ) :=
    Metric.closedBall_subset_ball (by linarith)
  have hfu_inv_cont : ContinuousOn (fderiv ℝ u_inv) (Metric.closedBall 0 ρ) := by
    have h1 := (hu_inv_c2.fderivWithin Metric.isOpen_ball.uniqueDiffOn
      (m := 1) (by norm_num)).continuousOn
    exact (h1.mono hcb_2ρ).congr fun z hz ↦
      (fderivWithin_of_isOpen Metric.isOpen_ball (hcb_2ρ hz)).symm
  obtain ⟨Cu_inv, hCu_inv⟩ := (isCompact_closedBall 0 ρ).exists_bound_of_continuousOn hfu_inv_cont
  let L_u_inv : ℝ≥0 := ⟨max Cu_inv 0, le_max_right Cu_inv 0⟩
  have hu_inv_lip : LipschitzOnWith L_u_inv u_inv
      (Metric.ball 0 ρ ×ˢ Metric.ball 0 ρ ×ˢ Metric.ball 0 ρ) := by
    have hlip_b : LipschitzOnWith L_u_inv u_inv (Metric.ball 0 ρ) := by
      refine (convex_ball 0 ρ).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
        (fun z hz ↦ (hu_inv_c2.differentiableOn (𝕜 := ℝ) (by norm_num)).differentiableAt
          (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hz)))
        (fun z hz ↦ ?_)
      change ‖fderiv ℝ u_inv z‖ ≤ max Cu_inv 0
      exact (hCu_inv z (Metric.ball_subset_closedBall hz)).trans (le_max_left Cu_inv 0)
    exact hlip_b.mono fun z hz ↦ (hball_box_iff ρ z).mpr hz
  let cChart : (∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) → ℝ :=
    fun y ↦ c (fun i ↦ ψ_inv i (y i))
  have hcChart_c2 : ContDiffOn ℝ 2 cChart Ω :=
    hc.contDiffOn_chart (fun i ↦ hKX i (hxbar i)) hchart
  have hD2_Ω : ContinuousOn (fderiv ℝ (fderiv ℝ cChart)) Ω :=
    contDiffOn_two_fderiv_fderiv_continuousOn hΩ_open hcChart_c2
  have hD2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ cChart)) (Metric.closedBall ybar δ₀) :=
    hD2_Ω.mono hδ₀_Ω
  have hψProd_cont : ContinuousOn ψProd (Metric.closedBall xbar r_lip) :=
    (hψProd_c2.continuousOn).mono hr_lip_W
  let C_Q : ℝ := ‖Q.symm.toContinuousLinearMap‖ ^ 2
  let η : ℝ → ℝ := fun r ↦
    (1 / 2 : ℝ) * ballModulus (fderiv ℝ (fderiv ℝ cChart)) ybar δ₀
      (ballModulus ψProd xbar r_lip r) * C_Q
  have hη_nonneg : ∀ r : ℝ, 0 ≤ η r := fun r ↦ by
    have h1 := ballModulus_nonneg (fderiv ℝ (fderiv ℝ cChart)) ybar hδ₀
      (ballModulus ψProd xbar r_lip r)
    have h2 : 0 ≤ C_Q := sq_nonneg _
    positivity
  have hη_tendsto : Tendsto η (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have ht1 : Tendsto (ballModulus ψProd xbar r_lip) (𝓝 0) (𝓝 0) :=
      tendsto_ballModulus_zero hr_lip hψProd_cont
    have ht2 : Tendsto (ballModulus (fderiv ℝ (fderiv ℝ cChart)) ybar δ₀) (𝓝 0) (𝓝 0) :=
      tendsto_ballModulus_zero hδ₀ hD2_cont
    have ht3 : Tendsto (fun r ↦ (1 / 2 : ℝ) *
        ballModulus (fderiv ℝ (fderiv ℝ cChart)) ybar δ₀
          (ballModulus ψProd xbar r_lip r) * C_Q) (𝓝 0) (𝓝 ((1 / 2 : ℝ) * 0 * C_Q)) :=
      ((tendsto_const_nhds.mul (ht2.comp ht1)).mul tendsto_const_nhds)
    rw [mul_zero, zero_mul] at ht3
    exact ht3.mono_left nhdsWithin_le_nhds
  refine ⟨{
    u := u, u_inv := u_inv, U := U, ρ := ρ, L_u := L_u, L_u_inv := L_u_inv, η := η
    isOpen_U := hU_open, xbar_mem_U := hxbar_U, u_xbar := by simp [u, u₀, ybar, ψProd]
    rho_pos := hρ, contDiffOn_u := hu_c2_U, contDiffOn_u_inv := hu_inv_c2
    mapsTo_u := hmaps_u, mapsTo_u_inv := hmaps_u_inv
    leftInvOn := hleft_inv, rightInvOn := hright_inv
    lipschitzOnWith_u := hu_lip, lipschitzOnWith_u_inv := hu_inv_lip
    eta_nonneg := hη_nonneg, eta_tendsto := hη_tendsto
    factors_through_localCharts :=
      ⟨W, R, ψ, ψ_inv, Q, u₀, hchart, inter_subset_left.trans inter_subset_left, fun _ _ ↦ rfl⟩
    gap_ineq := ?_ }⟩
  intro r hr hrU x hx x' hx'
  have hx_U : x ∈ U := hrU hx.2
  have hx'_U : x' ∈ U := hrU hx'.2
  have hx_X : ∀ i, x i ∈ W i ∩ X i := fun i ↦ ⟨hx_U.1.1 i (mem_univ i), hKX i (hx.1 i (mem_univ i))⟩
  have hx'_X : ∀ i, x' i ∈ W i ∩ X i := fun i ↦
    ⟨hx'_U.1.1 i (mem_univ i), hKX i (hx'.1 i (mem_univ i))⟩
  let y := ψProd x
  let y' := ψProd x'
  have hy_Ω : y ∈ Ω := fun i _ ↦ (hchart i).2.2.2.2.2.1 (hx_X i)
  have hy'_Ω : y' ∈ Ω := fun i _ ↦ (hchart i).2.2.2.2.2.1 (hx'_X i)
  let v : TangentProd d := toTangentProd d (y' - y)
  have hQv : Q v = u x' - u x := by simp only [u, v, y, y', map_sub, sub_sub_sub_cancel_right]
  have hv_norm_sq : ‖v‖ ^ 2 ≤ C_Q * ‖u x' - u x‖ ^ 2 := by
    have hv_eq : v = Q.symm (u x' - u x) := by rw [← hQv, ContinuousLinearEquiv.symm_apply_apply]
    have hv_le : ‖v‖ ≤ ‖Q.symm.toContinuousLinearMap‖ * ‖u x' - u x‖ := by
      rw [hv_eq]; exact ContinuousLinearMap.le_opNorm Q.symm.toContinuousLinearMap (u x' - u x)
    calc ‖v‖ ^ 2 ≤ (‖Q.symm.toContinuousLinearMap‖ * ‖u x' - u x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg v) hv_le 2
      _ = C_Q * ‖u x' - u x‖ ^ 2 := by dsimp [C_Q]; ring
  let modΨ_r := ballModulus ψProd xbar r_lip r
  have h_modΨ_le_δ₀ : modΨ_r ≤ δ₀ := by
    refine csSup_le ⟨0, xbar, by simp [hr_lip.le], by simp⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    have hz_rlip : z ∈ Metric.closedBall xbar r_lip :=
      Metric.closedBall_subset_closedBall (min_le_right _ _) hz
    have hz_ball : ψProd z ∈ Metric.ball ybar (δ₀ / 2) := (hr_lip_nhds hz_rlip).2
    rw [Metric.mem_ball, dist_eq_norm] at hz_ball; dsimp [ybar] at hz_ball; linarith
  have hx_cb : x ∈ Metric.closedBall xbar (min (max r 0) r_lip) := by
    rw [Metric.mem_closedBall, dist_eq_norm]; refine le_min ?_ (Metric.mem_ball.mp hx_U.1.2).le
    rw [max_eq_left hr.le]; exact (Metric.mem_ball.mp hx.2).le
  have hx'_cb : x' ∈ Metric.closedBall xbar (min (max r 0) r_lip) := by
    rw [Metric.mem_closedBall, dist_eq_norm]; refine le_min ?_ (Metric.mem_ball.mp hx'_U.1.2).le
    rw [max_eq_left hr.le]; exact (Metric.mem_ball.mp hx'.2).le
  have hy_mod : ‖y - ybar‖ ≤ modΨ_r := norm_sub_le_ballModulus hψProd_cont hx_cb
  have hy'_mod : ‖y' - ybar‖ ≤ modΨ_r := norm_sub_le_ballModulus hψProd_cont hx'_cb
  let M_D2 := ballModulus (fderiv ℝ (fderiv ℝ cChart)) ybar δ₀ modΨ_r
  have hM_D2_nonneg : 0 ≤ M_D2 :=
    ballModulus_nonneg (fderiv ℝ (fderiv ℝ cChart)) ybar hδ₀ modΨ_r
  have h_per_p : ∀ p : Bipartition m,
      (1 / 2 : ℝ) * mixedHessianForm cChart ybar p v v - M_D2 * ‖v‖ ^ 2 ≤
        dualityGap c φ x' + dualityGap c φ x := by
    intro p
    let yL := splice p (y' - y) 0; let yR := splice p 0 (y' - y)
    have hnorm_LR : ‖yR‖ * ‖yL‖ ≤ ‖v‖ ^ 2 := by
      have ⟨hL, hR⟩ := norm_splice_zero_le p (y' - y)
      have hv_norm := norm_le_norm_toTangentProd d (y' - y)
      nlinarith [hR.trans hv_norm, hL.trans hv_norm, norm_nonneg yR, norm_nonneg yL, norm_nonneg v]
    have hpt_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 / 2 : ℝ) * mixedHessianForm cChart ybar p v v - M_D2 * ‖v‖ ^ 2 ≤
          (1 / 2 : ℝ) * mixedHessianForm cChart (y + s • yL + t • yR) p v v := by
      intro s hs t ht
      let z_st := y + s • yL + t • yR
      have hz_st_Ω : z_st ∈ Ω := bilinear_segment_mem_box hy_Ω hy'_Ω p hs ht
      have hz_st_cb : z_st ∈ Metric.closedBall ybar (min (max modΨ_r 0) δ₀) := by
        rw [Metric.mem_closedBall, dist_eq_norm,
          max_eq_left (ballModulus_nonneg ψProd xbar hr_lip r), min_eq_left h_modΨ_le_δ₀,
          pi_norm_le_iff_of_nonneg (ballModulus_nonneg ψProd xbar hr_lip r)]
        intro i
        have hseg_bound : ∀ {α : ℝ}, α ∈ Set.Icc (0 : ℝ) 1 →
            ‖(1 - α) • (y i - ybar i) + α • (y' i - ybar i)‖ ≤ modΨ_r := fun {α} hα ↦ by
          calc ‖(1 - α) • (y i - ybar i) + α • (y' i - ybar i)‖
              ≤ ‖(1 - α) • (y i - ybar i)‖ + ‖α • (y' i - ybar i)‖ := norm_add_le _ _
            _ = (1 - α) * ‖y i - ybar i‖ + α * ‖y' i - ybar i‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hα.2),
                  Real.norm_of_nonneg hα.1]
            _ ≤ (1 - α) * modΨ_r + α * modΨ_r := by
                gcongr
                · exact sub_nonneg.mpr hα.2
                · exact (norm_le_pi_norm (y - ybar) i).trans hy_mod
                · exact hα.1
                · exact (norm_le_pi_norm (y' - ybar) i).trans hy'_mod
            _ = modΨ_r := by ring
        by_cases hi : i ∈ p.left
        · have hcoord : (z_st - ybar) i = (1 - s) • (y i - ybar i) + s • (y' i - ybar i) := by
            simp only [Pi.sub_apply, z_st, Pi.add_apply, Pi.smul_apply, yL, yR,
              splice_apply_of_mem_left p (y' - y) 0 hi, splice_apply_of_mem_left p 0 (y' - y) hi,
              Pi.zero_apply, smul_zero, add_zero]; module
          rw [hcoord]; exact hseg_bound hs
        · have hcoord : (z_st - ybar) i = (1 - t) • (y i - ybar i) + t • (y' i - ybar i) := by
            simp only [Pi.sub_apply, z_st, Pi.add_apply, Pi.smul_apply, yL, yR,
              splice_apply_of_notMem_left p (y' - y) 0 hi,
              splice_apply_of_notMem_left p 0 (y' - y) hi,
              Pi.zero_apply, smul_zero, add_zero]; module
          rw [hcoord]; exact hseg_bound ht
      have hD2_diff : ‖fderiv ℝ (fderiv ℝ cChart) z_st - fderiv ℝ (fderiv ℝ cChart) ybar‖ ≤
          M_D2 := norm_sub_le_ballModulus (f := fderiv ℝ (fderiv ℝ cChart)) hD2_cont hz_st_cb
      have hop : |(fderiv ℝ (fderiv ℝ cChart) z_st - fderiv ℝ (fderiv ℝ cChart) ybar) yR yL| ≤
          M_D2 * ‖v‖ ^ 2 := by
        rw [← Real.norm_eq_abs]
        calc ‖(fderiv ℝ (fderiv ℝ cChart) z_st - fderiv ℝ (fderiv ℝ cChart) ybar) yR yL‖
            ≤ ‖fderiv ℝ (fderiv ℝ cChart) z_st - fderiv ℝ (fderiv ℝ cChart) ybar‖ *
                ‖yR‖ * ‖yL‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
          _ ≤ M_D2 * (‖yR‖ * ‖yL‖) := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hD2_diff (norm_nonneg yR)) (norm_nonneg yL)
          _ ≤ M_D2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left hnorm_LR hM_D2_nonneg
      have heq_st : (1 / 2 : ℝ) * mixedHessianForm cChart z_st p v v =
          fderiv ℝ (fderiv ℝ cChart) z_st yR yL :=
        (fderiv_fderiv_splice_eq_half_mixedHessianForm
          (hcChart_c2.contDiffAt (hΩ_open.mem_nhds hz_st_Ω)) p (y' - y)).symm
      have heq_bar : (1 / 2 : ℝ) * mixedHessianForm cChart ybar p v v =
          fderiv ℝ (fderiv ℝ cChart) ybar yR yL :=
        (fderiv_fderiv_splice_eq_half_mixedHessianForm
          (hcChart_c2.contDiffAt (hΩ_open.mem_nhds hybar_Ω)) p (y' - y)).symm
      rw [heq_st, heq_bar]
      have hdiff : ((fderiv ℝ (fderiv ℝ cChart) z_st) yR) yL -
          ((fderiv ℝ (fderiv ℝ cChart) ybar) yR) yL =
          ((fderiv ℝ (fderiv ℝ cChart) z_st - fderiv ℝ (fderiv ℝ cChart) ybar) yR) yL := rfl
      rw [← hdiff] at hop
      linarith [(abs_le.mp hop).1]
    have hform_cont : ContinuousOn (fun z ↦ (1 / 2 : ℝ) * mixedHessianForm cChart z p v v) Ω := by
      have hlin : Continuous (fun L : (∀ i, EuclideanSpace ℝ (Fin (d i))) →L[ℝ]
          (∀ i, EuclideanSpace ℝ (Fin (d i))) →L[ℝ] ℝ ↦ L yR yL) :=
        (ContinuousLinearMap.apply ℝ ℝ yL).continuous.comp
          (ContinuousLinearMap.apply ℝ _ yR).continuous
      exact (hlin.comp_continuousOn hD2_Ω).congr fun z hz ↦
        (fderiv_fderiv_splice_eq_half_mixedHessianForm
          (hcChart_c2.contDiffAt (hΩ_open.mem_nhds hz)) p (y' - y)).symm
    have h_inner_int : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        IntervalIntegrable
          (fun t : ℝ ↦ (1 / 2 : ℝ) * mixedHessianForm cChart (y + s • yL + t • yR) p v v)
          volume 0 1 := fun s hs ↦ by
      refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le zero_le_one]
      have hcurve : ContinuousOn (fun t : ℝ ↦ y + s • yL + t • yR) (Set.Icc 0 1) :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      exact hform_cont.comp hcurve fun t ht ↦ bilinear_segment_mem_box hy_Ω hy'_Ω p hs ht
    have hconst_int : ∀ C : ℝ, ∫ _ in (0 : ℝ)..1, C = C := fun C ↦ by simp
    have h_inner_mono : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (1 / 2 : ℝ) * mixedHessianForm cChart ybar p v v - M_D2 * ‖v‖ ^ 2 ≤
          ∫ t in (0 : ℝ)..1,
            (1 / 2 : ℝ) * mixedHessianForm cChart (y + s • yL + t • yR) p v v := fun s hs ↦ by
      rw [← hconst_int ((1 / 2 : ℝ) * mixedHessianForm cChart ybar p v v - M_D2 * ‖v‖ ^ 2)]
      exact intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        (h_inner_int s hs) (hpt_bound s hs)
    have h_outer_mono :
        (1 / 2 : ℝ) * mixedHessianForm cChart ybar p v v - M_D2 * ‖v‖ ^ 2 ≤
          ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
            (1 / 2 : ℝ) * mixedHessianForm cChart (y + s • yL + t • yR) p v v := by
      rw [← hconst_int ((1 / 2 : ℝ) * mixedHessianForm cChart ybar p v v - M_D2 * ‖v‖ ^ 2)]
      refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const ?_ h_inner_mono
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one, Metric.continuousOn_iff]
      intro s hs ε hε
      have hmap : Continuous (fun q : ℝ × ℝ ↦ y + q.1 • yL + q.2 • yR) :=
        (continuous_const.add (continuous_fst.smul continuous_const)).add
          (continuous_snd.smul continuous_const)
      have hjoint : ContinuousOn (fun q : ℝ × ℝ ↦
          (1 / 2 : ℝ) * mixedHessianForm cChart (y + q.1 • yL + q.2 • yR) p v v)
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
        hform_cont.comp hmap.continuousOn fun q hq ↦
          bilinear_segment_mem_box hy_Ω hy'_Ω p hq.1 hq.2
      obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.mp
        ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hjoint)
        (ε / 2) (half_pos hε)
      refine ⟨δ, hδ, fun s' hs' hdist ↦ ?_⟩
      rw [Real.dist_eq, ← intervalIntegral.integral_sub (h_inner_int s' hs') (h_inner_int s hs)]
      have habs_le : |∫ t in (0 : ℝ)..1,
          ((1 / 2 : ℝ) * mixedHessianForm cChart (y + s' • yL + t • yR) p v v -
           (1 / 2 : ℝ) * mixedHessianForm cChart (y + s • yL + t • yR) p v v)| ≤ ε / 2 := by
        calc |∫ t in (0 : ℝ)..1,
              ((1 / 2 : ℝ) * mixedHessianForm cChart (y + s' • yL + t • yR) p v v -
               (1 / 2 : ℝ) * mixedHessianForm cChart (y + s • yL + t • yR) p v v)|
            ≤ ∫ t in (0 : ℝ)..1,
                |(1 / 2 : ℝ) * mixedHessianForm cChart (y + s' • yL + t • yR) p v v -
                 (1 / 2 : ℝ) * mixedHessianForm cChart (y + s • yL + t • yR) p v v| :=
              intervalIntegral.abs_integral_le_integral_abs zero_le_one
          _ ≤ ∫ _ in (0 : ℝ)..1, (ε / 2) := by
              refine intervalIntegral.integral_mono_on zero_le_one
                ((h_inner_int s' hs').sub (h_inner_int s hs)).abs intervalIntegrable_const
                fun t ht ↦ ?_
              have hq_dist : dist (s', t) (s, t) < δ := by simpa [Prod.dist_eq] using hdist
              exact (hunif (s', t) ⟨hs', ht⟩ (s, t) ⟨hs, ht⟩ hq_dist).le
          _ = ε / 2 := by simp
      linarith
    have hchart_eq : ∀ z : Fin m → EuclideanSpace ℝ (Fin N),
        (∀ i, z i ∈ W i ∩ X i) → cChart (ψProd z) = c z := fun z hz ↦ by
      dsimp [cChart, ψProd]; congr 1; exact funext fun i ↦ (hchart i).2.2.2.2.2.2.2.1 (hz i)
    have hsp1_X : ∀ i, splice p x' x i ∈ W i ∩ X i := fun i ↦ by
      by_cases hi : i ∈ p.left <;> simp [hi, hx'_X i, hx_X i]
    have hsp2_X : ∀ i, splice p x x' i ∈ W i ∩ X i := fun i ↦ by
      by_cases hi : i ∈ p.left <;> simp [hi, hx_X i, hx'_X i]
    have hsp1_y : ψProd (splice p x' x) = splice p y' y := by
      ext i; by_cases hi : i ∈ p.left <;> simp [ψProd, y, y', hi]
    have hsp2_y : ψProd (splice p x x') = splice p y y' := by
      ext i; by_cases hi : i ∈ p.left <;> simp [ψProd, y, y', hi]
    have hcross := dualityGap_add_ge_cross_diff hK_comp
      (hc.continuousOn.mono (Set.pi_mono fun i _ ↦ hKX i)) hφ_cont hconj hx.1 hx'.1 p
    rw [← cross_diff_eq_double_integral hcChart_c2 hy_Ω hy'_Ω p, ← hsp1_y, ← hsp2_y,
      hchart_eq x' hx'_X, hchart_eq (splice p x' x) hsp1_X,
      hchart_eq (splice p x x') hsp2_X, hchart_eq x hx_X] at h_outer_mono
    exact h_outer_mono.trans hcross
  obtain ⟨t, ht0, htsum, rfl⟩ := hg
  have havg :
      (1 / 2 : ℝ) * (∑ p : Bipartition m, t p • mixedHessianForm cChart ybar p) v v -
        M_D2 * ‖v‖ ^ 2 ≤ dualityGap c φ x' + dualityGap c φ x := by
    have hsum_ineq :
        ∑ p : Bipartition m, t p *
          ((1 / 2 : ℝ) * mixedHessianForm cChart ybar p v v - M_D2 * ‖v‖ ^ 2) ≤
        ∑ p : Bipartition m, t p * (dualityGap c φ x' + dualityGap c φ x) :=
      Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (h_per_p p) (ht0 p)
    have hlhs :
        ∑ p : Bipartition m, t p *
          ((1 / 2 : ℝ) * mixedHessianForm cChart ybar p v v - M_D2 * ‖v‖ ^ 2) =
        (1 / 2 : ℝ) * (∑ p : Bipartition m, t p • mixedHessianForm cChart ybar p) v v -
          M_D2 * ‖v‖ ^ 2 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, htsum, one_mul,
        LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact congr_arg₂ _ (Finset.sum_congr rfl fun p _ ↦ by ring) rfl
    have hrhs : ∑ p : Bipartition m, t p * (dualityGap c φ x' + dualityGap c φ x) =
        dualityGap c φ x' + dualityGap c φ x := by rw [← Finset.sum_mul, htsum, one_mul]
    linarith
  have hdiag : (1 / 4 : ℝ) * (∑ p : Bipartition m, t p • mixedHessianForm cChart ybar p) v v =
      ‖(u x').1 - (u x).1‖ ^ 2 - ‖(u x').2.1 - (u x).2.1‖ ^ 2 := by
    have h1 := hQ_diag v
    change (1 / 4 : ℝ) * (∑ p : Bipartition m, t p • mixedHessianForm cChart ybar p) v v =
      ‖(Q v).1‖ ^ 2 - ‖(Q v).2.1‖ ^ 2 at h1
    rw [h1, hQv]
    rfl
  have herr_bound : (1 / 2 : ℝ) * (M_D2 * ‖v‖ ^ 2) ≤ η r * ‖u x' - u x‖ ^ 2 := by
    calc (1 / 2 : ℝ) * (M_D2 * ‖v‖ ^ 2)
        ≤ (1 / 2 : ℝ) * (M_D2 * (C_Q * ‖u x' - u x‖ ^ 2)) := by gcongr
      _ = η r * ‖u x' - u x‖ ^ 2 := by dsimp [η, M_D2, modΨ_r]; ring
  linarith

end GapLemmaSection

/-! ### Pass Support Dimension Bound (Theorem 2.1 / Pass 2012 Theorem 2.3) -/

section PassSupportBound

/-- Canonical continuous linear equivalence between `(Fin m → EuclideanSpace ℝ (Fin N))` and
`EuclideanSpace ℝ (Fin (m * N))`. -/
def prodEuclideanCLE (m N : ℕ) :
    (Fin m → EuclideanSpace ℝ (Fin N)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m * N)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ WithLp.toLp 2
        (fun idx : Fin (m * N) ↦
          (x (finProdFinEquiv.symm idx).1).ofLp (finProdFinEquiv.symm idx).2)
      invFun := fun y i ↦ WithLp.toLp 2
        (fun k : Fin N ↦ y.ofLp (finProdFinEquiv (i, k)))
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl
      left_inv := fun x ↦ by
        ext i k
        simp
      right_inv := fun y ↦ by
        ext idx
        exact congr_arg y.ofLp (finProdFinEquiv.apply_symm_apply idx) }

private def sumEuclideanCLE (dMinus dZero : ℕ) :
    EuclideanSpace ℝ (Fin (dMinus + dZero)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin dMinus) × EuclideanSpace ℝ (Fin dZero) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun ξ ↦
        (WithLp.toLp 2 (fun a : Fin dMinus ↦ ξ.ofLp (finSumFinEquiv (Sum.inl a))),
         WithLp.toLp 2 (fun b : Fin dZero ↦ ξ.ofLp (finSumFinEquiv (Sum.inr b))))
      invFun := fun w ↦ WithLp.toLp 2 fun idx : Fin (dMinus + dZero) ↦
        match finSumFinEquiv.symm idx with
        | Sum.inl a => w.1.ofLp a
        | Sum.inr b => w.2.ofLp b
      map_add' := fun _ _ ↦ by ext <;> rfl
      map_smul' := fun _ _ ↦ by ext <;> rfl
      left_inv := fun ξ ↦ by
        ext idx
        rcases h : finSumFinEquiv.symm idx with a | b
        · simp only [h]
          exact congr_arg ξ.ofLp (by rw [← h]; exact finSumFinEquiv.apply_symm_apply idx)
        · simp only [h]
          exact congr_arg ξ.ofLp (by rw [← h]; exact finSumFinEquiv.apply_symm_apply idx)
      right_inv := fun w ↦ by
        rcases w with ⟨w1, w2⟩
        ext a <;> simp }

private lemma isMultiCoupling_compl_pi_null {m : ℕ} {α : Fin m → Type*}
    [∀ i, TopologicalSpace (α i)] [∀ i, T2Space (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, OpensMeasurableSpace (α i)]
    {K : ∀ i, Set (α i)} (hK : ∀ i, IsCompact (K i))
    {μ : ∀ i, Measure (α i)} (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {γ : Measure (∀ i, α i)} (hγ : TauCeti.Measure.IsMultiCoupling γ μ) :
    γ (Set.univ.pi K)ᶜ = 0 := by
  have hsub : (Set.univ.pi K)ᶜ ⊆ ⋃ i, Function.eval i ⁻¹' (K i)ᶜ := fun x hx ↦ by
    simpa only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, true_implies, not_forall,
      Set.mem_iUnion, Set.mem_preimage] using hx
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  rw [← Measure.map_apply (measurable_pi_apply i) (hK i).isClosed.measurableSet.compl,
    hγ.marginal_eq i]
  exact hμK i

private theorem eqOn_support_dualityGap_zero_of_isCompact {m : ℕ} {α : Fin m → Type*}
    [∀ i, TopologicalSpace (α i)] [∀ i, T2Space (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, OpensMeasurableSpace (α i)]
    {K : ∀ i, Set (α i)} (hK : ∀ i, IsCompact (K i))
    {μ : ∀ i, Measure (α i)} [∀ i, IsFiniteMeasure (μ i)] (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, α i) → ℝ} (hc : Continuous c)
    {φ : ∀ i, α i → ℝ} (hφc : ∀ i, Continuous (φ i))
    (hfeasK : ∀ x ∈ Set.univ.pi K, ∑ i, φ i (x i) ≤ c x)
    {γ : Measure (∀ i, α i)} (hγ : TauCeti.Measure.IsMultiCoupling γ μ)
    (hcγ : Integrable c γ) (heq : dualValue μ φ = ∫ x, c x ∂γ) :
    ∀ x ∈ γ.support, dualityGap c φ x = 0 := by
  have hγK : γ (Set.univ.pi K)ᶜ = 0 := isMultiCoupling_compl_pi_null hK hμK hγ
  have hφ_int : ∀ i, Integrable (φ i) (μ i) := fun i ↦ by
    obtain ⟨B, hB⟩ := (hK i).exists_bound_of_continuousOn (hφc i).continuousOn
    rw [← Measure.restrict_eq_self_of_ae_mem (hμK i)]
    refine Integrable.of_bound (hφc i).aestronglyMeasurable (max 0 B) ?_
    exact (ae_restrict_mem (hK i).isClosed.measurableSet).mono fun z hz ↦
      (hB z hz).trans (le_max_right 0 B)
  have hint_eval : ∀ i, Integrable (fun x : ∀ j, α j ↦ φ i (x i)) γ := fun i ↦ by
    have h1 : Integrable (φ i) (γ.map (Function.eval i)) := hγ.marginal_eq i ▸ hφ_int i
    exact (integrable_map_measure h1.aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).1 h1
  have hint_gap : Integrable (dualityGap c φ) γ :=
    hcγ.sub (integrable_finsetSum Finset.univ fun i _ ↦ hint_eval i)
  have hint_zero : ∫ x, dualityGap c φ x ∂γ = 0 := by
    simp only [dualityGap_def]
    rw [integral_sub hcγ (integrable_finsetSum Finset.univ fun i _ ↦ hint_eval i),
      integral_finsetSum Finset.univ fun i _ ↦ hint_eval i]
    have hsum : ∑ i, ∫ x, φ i (x i) ∂γ = dualValue μ φ :=
      Finset.sum_congr rfl fun i _ ↦ hγ.integral_comp_eval i (hφ_int i).aestronglyMeasurable
    linarith
  have hae_nonneg : ∀ᵐ x ∂γ, 0 ≤ dualityGap c φ x := by
    rw [ae_iff]
    exact measure_mono_null (t := (Set.univ.pi K)ᶜ)
      (fun x (hx : ¬0 ≤ dualityGap c φ x) hmem ↦ hx (sub_nonneg.mpr (hfeasK x hmem))) hγK
  have hae := (integral_eq_zero_iff_of_nonneg_ae hae_nonneg hint_gap).1 hint_zero
  have hcont_gap : Continuous (dualityGap c φ) :=
    hc.sub (continuous_finsetSum Finset.univ fun i _ ↦ (hφc i).comp (continuous_apply i))
  have hclosed : IsClosed {x | dualityGap c φ x = 0} := isClosed_eq hcont_gap continuous_const
  have hzero : γ {y | dualityGap c φ y = 0}ᶜ = 0 := by
    rw [Set.compl_def]; exact ae_iff.1 hae
  intro x hx
  by_contra hne
  exact (MeasureTheory.Measure.notMem_support_iff.2
    (Filter.eventually_smallSets.2 ⟨{y | dualityGap c φ y = 0}ᶜ,
      hclosed.isOpen_compl.mem_nhds hne,
      fun V hVU ↦ measure_mono_null hVU hzero⟩)) hx

private theorem exists_lipschitz_extension_euclidean {α : Type*} [PseudoMetricSpace α]
    {dPlus : ℕ} {s : Set α} {L : ℝ≥0}
    {f : α → EuclideanSpace ℝ (Fin dPlus)} (hf : LipschitzOnWith L f s) :
    ∃ F : α → EuclideanSpace ℝ (Fin dPlus),
      LipschitzWith (Real.toNNReal (Real.sqrt dPlus) * L) F ∧ EqOn f F s := by
  let f_coord : α → Fin dPlus → ℝ := fun w k ↦ (f w).ofLp k
  have hf_coord : LipschitzOnWith L f_coord s := by
    rw [lipschitzOnWith_iff_dist_le_mul] at hf ⊢
    intro w₁ hw₁ w₂ hw₂
    rw [dist_pi_le_iff (mul_nonneg L.coe_nonneg dist_nonneg)]
    intro k
    have hk : dist (f_coord w₁ k) (f_coord w₂ k) ≤ dist (f w₁) (f w₂) := by
      rw [Real.dist_eq, dist_eq_norm]
      exact PiLp.norm_apply_le (f w₁ - f w₂) k
    exact hk.trans (hf w₁ hw₁ w₂ hw₂)
  obtain ⟨g_coord, hg_lip, hg_eq⟩ := hf_coord.extend_pi
  refine ⟨fun w ↦ WithLp.toLp 2 (g_coord w), ?_, fun w hw ↦ ?_⟩
  · rw [lipschitzWith_iff_dist_le_mul] at hg_lip ⊢
    intro w₁ w₂
    rw [dist_eq_norm, NNReal.coe_mul, Real.coe_toNNReal _ (Real.sqrt_nonneg _), mul_assoc]
    have hsq : ‖WithLp.toLp 2 (g_coord w₁) - WithLp.toLp 2 (g_coord w₂)‖ ^ 2 ≤
        (Real.sqrt dPlus * ((L : ℝ) * dist w₁ w₂)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg dPlus)]
      calc
        ∑ k : Fin dPlus, ‖(WithLp.toLp 2 (g_coord w₁) - WithLp.toLp 2 (g_coord w₂)).ofLp k‖ ^ 2
          ≤ ∑ _k : Fin dPlus, ((L : ℝ) * dist w₁ w₂) ^ 2 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hk : ‖g_coord w₁ k - g_coord w₂ k‖ ≤ (L : ℝ) * dist w₁ w₂ := by
              rw [Real.norm_eq_abs, ← Real.dist_eq]
              exact (dist_le_pi_dist _ _ k).trans (hg_lip w₁ w₂)
            exact pow_le_pow_left₀ (norm_nonneg _) hk 2
        _ = (dPlus : ℝ) * ((L : ℝ) * dist w₁ w₂) ^ 2 := by simp
    nlinarith [norm_nonneg (WithLp.toLp 2 (g_coord w₁) - WithLp.toLp 2 (g_coord w₂)),
      mul_nonneg (Real.sqrt_nonneg dPlus)
        (mul_nonneg L.coe_nonneg (dist_nonneg (x := w₁) (y := w₂)))]
  · ext k
    exact congr_fun (hg_eq hw) k

private theorem isLipschitzSubmanifold_graph_chart {m N dPlus dMinus dZero : ℕ}
    {d : Fin m → ℕ} {X K' : Fin m → Set (EuclideanSpace ℝ (Fin N))}
    {c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ}
    {φ : Fin m → EuclideanSpace ℝ (Fin N) → ℝ}
    {xbar : Fin m → EuclideanSpace ℝ (Fin N)}
    (e_ambient : (Fin m → EuclideanSpace ℝ (Fin N)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m * N)))
    (e_dim : EuclideanSpace ℝ (Fin (dMinus + dZero)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin dMinus) × EuclideanSpace ℝ (Fin dZero))
    (chart : SignatureChart d X K' c φ xbar dPlus dMinus dZero)
    (hdim_eq : dMinus + dZero = ∑ i : Fin m, d i - dPlus)
    {LF : ℝ≥0}
    {F : EuclideanSpace ℝ (Fin dMinus) × EuclideanSpace ℝ (Fin dZero) →
      EuclideanSpace ℝ (Fin dPlus)}
    (hF_lip : LipschitzWith LF F)
    (Ω_graph : Set (EuclideanSpace ℝ (Fin dMinus) × EuclideanSpace ℝ (Fin dZero)))
    (hΩ_def : Ω_graph =
      {w | w.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin dMinus)) chart.ρ ∧
           w.2 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin dZero)) chart.ρ ∧
           F w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin dPlus)) chart.ρ})
    (G_img : Set (Fin m → EuclideanSpace ℝ (Fin N)))
    (hG_def : G_img = {chart.u_inv (F w, w.1, w.2) | w ∈ Ω_graph}) :
    IsLipschitzSubmanifold (∑ i : Fin m, d i - dPlus) (e_ambient '' G_img) := by
  have hΩ_graph_open : IsOpen Ω_graph := by
    rw [hΩ_def]
    exact (Metric.isOpen_ball.preimage continuous_fst).inter
      ((Metric.isOpen_ball.preimage continuous_snd).inter
        (Metric.isOpen_ball.preimage hF_lip.continuous))
  rw [← hdim_eq]
  let S : Set (EuclideanSpace ℝ (Fin (m * N))) := e_ambient '' G_img
  intro y hy
  rcases hy with ⟨_, hmemG, hy_eq⟩
  rw [hG_def] at hmemG
  rcases hmemG with ⟨w₀, hw₀, hw₀_eq⟩
  subst hw₀_eq; subst hy_eq
  let W_S : Set (EuclideanSpace ℝ (Fin (m * N))) := e_ambient '' chart.U
  let Ω_S : Set (EuclideanSpace ℝ (Fin (dMinus + dZero))) := e_dim.symm '' Ω_graph
  let toChart : EuclideanSpace ℝ (Fin (m * N)) → EuclideanSpace ℝ (Fin (dMinus + dZero)) :=
    fun z ↦ e_dim.symm ((chart.u (e_ambient.symm z)).2)
  let invChart : EuclideanSpace ℝ (Fin (dMinus + dZero)) → EuclideanSpace ℝ (Fin (m * N)) :=
    fun ξ ↦ e_ambient (chart.u_inv (F (e_dim ξ), (e_dim ξ).1, (e_dim ξ).2))
  have hW_S_open : IsOpen W_S := e_ambient.toHomeomorph.isOpenMap chart.U chart.isOpen_U
  have hΩ_S_open : IsOpen Ω_S := e_dim.symm.toHomeomorph.isOpenMap Ω_graph hΩ_graph_open
  have hw_box : ∀ w ∈ Ω_graph,
      (F w, w.1, w.2) ∈ Metric.ball 0 chart.ρ ×ˢ Metric.ball 0 chart.ρ ×ˢ Metric.ball 0 chart.ρ :=
    fun w hw ↦ by rw [hΩ_def] at hw; exact ⟨hw.2.2, hw.1, hw.2.1⟩
  have hS_sub_W_S : S ⊆ W_S := Set.image_mono fun _ hG ↦ by
    rw [hG_def] at hG
    rcases hG with ⟨w, hw, hw_eq⟩
    exact hw_eq ▸ (chart.mapsTo_u_inv (hw_box w hw)).1
  have hy_W_S : e_ambient (chart.u_inv (F w₀, w₀.1, w₀.2)) ∈ W_S :=
    hS_sub_W_S ⟨_, by rw [hG_def]; exact ⟨w₀, hw₀, rfl⟩, rfl⟩
  have hto_lip : LipschitzOnWith
      (‖e_dim.symm.toContinuousLinearMap‖₊ * (chart.L_u * ‖e_ambient.symm.toContinuousLinearMap‖₊))
      toChart (W_S ∩ S) := by
    have hproj2 : LipschitzWith 1
        (fun z : EuclideanSpace ℝ (Fin dPlus) ×
          EuclideanSpace ℝ (Fin dMinus) × EuclideanSpace ℝ (Fin dZero) ↦ z.2) :=
      LipschitzWith.prod_snd
    have h1 : LipschitzOnWith (chart.L_u * ‖e_ambient.symm.toContinuousLinearMap‖₊)
        (fun z ↦ chart.u (e_ambient.symm z)) (W_S ∩ S) :=
      chart.lipschitzOnWith_u.comp
        e_ambient.symm.toContinuousLinearMap.lipschitzWith.lipschitzOnWith
        fun z hz ↦ by
          rcases hz.2 with ⟨_, hG, hz_eq⟩
          rw [hG_def] at hG
          rcases hG with ⟨w, hw, hw_eq⟩
          subst hw_eq; subst hz_eq
          simpa using chart.mapsTo_u_inv (hw_box w hw)
    have h2 : LipschitzOnWith (chart.L_u * ‖e_ambient.symm.toContinuousLinearMap‖₊)
        (fun z ↦ (chart.u (e_ambient.symm z)).2) (W_S ∩ S) := by
      have hcomp := hproj2.comp_lipschitzOnWith h1
      rw [one_mul] at hcomp
      exact hcomp
    exact e_dim.symm.toContinuousLinearMap.lipschitzWith.comp_lipschitzOnWith h2
  have hlift_lip : LipschitzWith (max LF 1)
      (fun w : EuclideanSpace ℝ (Fin dMinus) × EuclideanSpace ℝ (Fin dZero) ↦ (F w, w.1, w.2)) :=
    hF_lip.prodMk LipschitzWith.id
  have hinv_lip : LipschitzOnWith
      (‖e_ambient.toContinuousLinearMap‖₊ *
        (chart.L_u_inv * (max LF 1 * ‖e_dim.toContinuousLinearMap‖₊)))
      invChart Ω_S := by
    refine e_ambient.toContinuousLinearMap.lipschitzWith.comp_lipschitzOnWith ?_
    refine chart.lipschitzOnWith_u_inv.comp
      ((hlift_lip.comp e_dim.toContinuousLinearMap.lipschitzWith).lipschitzOnWith) ?_
    rintro ξ ⟨w, hw, hξ_eq⟩
    subst hξ_eq; dsimp only; rw [e_dim.apply_symm_apply]; exact hw_box w hw
  have h_round : ∀ w ∈ Ω_graph,
      toChart (invChart (e_dim.symm w)) = e_dim.symm w ∧
      invChart (toChart (e_ambient (chart.u_inv (F w, w.1, w.2)))) =
        e_ambient (chart.u_inv (F w, w.1, w.2)) := fun w hw ↦ by
    have hback := e_ambient.symm_apply_apply (chart.u_inv (F w, w.1, w.2))
    have hu_eq := chart.rightInvOn (hw_box w hw)
    have hw' := e_dim.apply_symm_apply w
    exact ⟨by simp [toChart, invChart, hw', hback, hu_eq],
      by simp [invChart, toChart, hback, hu_eq, hw']⟩
  refine ⟨W_S, Ω_S, toChart, invChart, _, _, hW_S_open, hΩ_S_open, hy_W_S,
    hto_lip, hinv_lip, ?_, ?_, ?_, ?_⟩
  · rintro z ⟨_, _, hG, hz_eq⟩
    rw [hG_def] at hG; rcases hG with ⟨w, hw, hw_eq⟩; subst hw_eq; subst hz_eq
    simp only [toChart, e_ambient.symm_apply_apply, chart.rightInvOn (hw_box w hw)]
    exact ⟨w, hw, rfl⟩
  · rintro ξ ⟨w, hw, hξ_eq⟩; subst hξ_eq
    have hmem : invChart (e_dim.symm w) ∈ S :=
      ⟨chart.u_inv (F w, w.1, w.2), by rw [hG_def]; exact ⟨w, hw, rfl⟩,
        by simp [invChart, e_dim.apply_symm_apply]⟩
    exact ⟨hS_sub_W_S hmem, hmem⟩
  · rintro z ⟨_, _, hG, hz_eq⟩
    rw [hG_def] at hG; rcases hG with ⟨w, hw, hw_eq⟩; subst hw_eq; subst hz_eq
    exact (h_round w hw).2
  · rintro ξ ⟨w, hw, hξ_eq⟩; subst hξ_eq; exact (h_round w hw).1

private theorem exists_local_graph_of_signatureChart {m N dPlus dMinus dZero : ℕ}
    {d : Fin m → ℕ} {X K' : Fin m → Set (EuclideanSpace ℝ (Fin N))}
    {c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ}
    {φ : Fin m → EuclideanSpace ℝ (Fin N) → ℝ}
    {xbar : Fin m → EuclideanSpace ℝ (Fin N)}
    {γ : Measure (Fin m → EuclideanSpace ℝ (Fin N))}
    (chart : SignatureChart d X K' c φ xbar dPlus dMinus dZero)
    (hsupp_K' : γ.support ⊆ Set.univ.pi K')
    (hgap_supp : ∀ x ∈ γ.support, dualityGap c φ x = 0) :
    ∃ (N_xbar : Set (Fin m → EuclideanSpace ℝ (Fin N))) (LF : ℝ≥0)
      (F : EuclideanSpace ℝ (Fin dMinus) × EuclideanSpace ℝ (Fin dZero) →
        EuclideanSpace ℝ (Fin dPlus)),
      IsOpen N_xbar ∧ xbar ∈ N_xbar ∧ N_xbar ⊆ chart.U ∧
      LipschitzWith LF F ∧
      ∀ x ∈ N_xbar ∩ γ.support, F ((chart.u x).2) = (chart.u x).1 := by
  classical
  obtain ⟨r₁, hr₁, hr₁_eta⟩ := Metric.tendsto_nhdsWithin_nhds.mp chart.eta_tendsto
    (1 / 4 : ℝ) (by norm_num)
  obtain ⟨r₂, hr₂, hr₂_U⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (chart.isOpen_U.mem_nhds chart.xbar_mem_U)
  let r : ℝ := min (r₁ / 2) r₂
  have hr : 0 < r := lt_min (half_pos hr₁) hr₂
  have hrU : Metric.ball xbar r ⊆ chart.U :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hr₂_U
  have heta_le : chart.η r ≤ 1 / 4 := by
    have hdist : dist r 0 < r₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr]; linarith [min_le_left (r₁ / 2) r₂]
    have hlt := hr₁_eta hr hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (chart.eta_nonneg r)] at hlt
    exact hlt.le
  let N_xbar : Set (Fin m → EuclideanSpace ℝ (Fin N)) := chart.U ∩ Metric.ball xbar r
  have hlip_ineq : ∀ x ∈ N_xbar ∩ γ.support, ∀ x' ∈ N_xbar ∩ γ.support,
      ‖(chart.u x').1 - (chart.u x).1‖ ≤
        Real.sqrt (5 / 3) * ‖(chart.u x').2 - (chart.u x).2‖ := by
    intro x hx x' hx'
    have hgap := chart.gap_ineq hr hrU x ⟨hsupp_K' hx.2, hx.1.2⟩ x' ⟨hsupp_K' hx'.2, hx'.1.2⟩
    rw [hgap_supp x hx.2, hgap_supp x' hx'.2, add_zero, zero_div] at hgap
    have hunorm : ‖chart.u x' - chart.u x‖ ^ 2 ≤
        ‖(chart.u x').1 - (chart.u x).1‖ ^ 2 + ‖(chart.u x').2 - (chart.u x).2‖ ^ 2 := by
      have hmax : ‖chart.u x' - chart.u x‖ =
          max ‖(chart.u x').1 - (chart.u x).1‖ ‖(chart.u x').2 - (chart.u x).2‖ := by
        simpa [dist_eq_norm] using (Prod.dist_eq (x := chart.u x') (y := chart.u x))
      rw [hmax]
      rcases le_total ‖(chart.u x').1 - (chart.u x).1‖ ‖(chart.u x').2 - (chart.u x).2‖ with h | h
      · rw [max_eq_right h]; nlinarith [sq_nonneg ‖(chart.u x').1 - (chart.u x).1‖]
      · rw [max_eq_left h]; nlinarith [sq_nonneg ‖(chart.u x').2 - (chart.u x).2‖]
    have hcomp2 : ‖(chart.u x').2.1 - (chart.u x).2.1‖ ≤ ‖(chart.u x').2 - (chart.u x).2‖ := by
      have hmax : ‖(chart.u x').2 - (chart.u x).2‖ =
          max ‖(chart.u x').2.1 - (chart.u x).2.1‖ ‖(chart.u x').2.2 - (chart.u x).2.2‖ := by
        simpa [dist_eq_norm] using (Prod.dist_eq (x := (chart.u x').2) (y := (chart.u x).2))
      rw [hmax]; exact le_max_left _ _
    have hcomp2_sq : ‖(chart.u x').2.1 - (chart.u x).2.1‖ ^ 2 ≤
        ‖(chart.u x').2 - (chart.u x).2‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcomp2 2
    have hsq_bound : ‖(chart.u x').1 - (chart.u x).1‖ ^ 2 ≤
        (Real.sqrt (5 / 3) * ‖(chart.u x').2 - (chart.u x).2‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have h1 : chart.η r * ‖chart.u x' - chart.u x‖ ^ 2 ≤
          (1 / 4 : ℝ) * ‖chart.u x' - chart.u x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right heta_le (sq_nonneg _)
      linarith
    nlinarith [norm_nonneg ((chart.u x').1 - (chart.u x).1),
      mul_nonneg (Real.sqrt_nonneg (5 / 3)) (norm_nonneg ((chart.u x').2 - (chart.u x).2))]
  let A : Set (EuclideanSpace ℝ (Fin dMinus) × EuclideanSpace ℝ (Fin dZero)) :=
    (fun x ↦ (chart.u x).2) '' (N_xbar ∩ γ.support)
  let f₀ : EuclideanSpace ℝ (Fin dMinus) × EuclideanSpace ℝ (Fin dZero) →
      EuclideanSpace ℝ (Fin dPlus) := fun w ↦ if hw : w ∈ A then (chart.u hw.choose).1 else 0
  have hf₀_on : ∀ x ∈ N_xbar ∩ γ.support, f₀ ((chart.u x).2) = (chart.u x).1 := fun x hx ↦ by
    have hw : (chart.u x).2 ∈ A := ⟨x, hx, rfl⟩
    simp only [f₀, hw, ↓reduceDIte]
    have hx₀ : hw.choose ∈ N_xbar ∩ γ.support ∧ (chart.u hw.choose).2 = (chart.u x).2 :=
      hw.choose_spec
    have h1 := hlip_ineq hw.choose hx₀.1 x hx
    rw [hx₀.2, sub_self, norm_zero, mul_zero] at h1
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp h1)).symm
  have hf₀_lip : LipschitzOnWith (Real.toNNReal (Real.sqrt (5 / 3))) f₀ A := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    rw [hf₀_on x hx, hf₀_on x' hx', dist_eq_norm, dist_eq_norm,
      Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    exact hlip_ineq x' hx' x hx
  obtain ⟨F, hF_lip, hF_eq⟩ := exists_lipschitz_extension_euclidean hf₀_lip
  exact ⟨N_xbar, _, F, chart.isOpen_U.inter Metric.isOpen_ball,
    ⟨chart.xbar_mem_U, Metric.mem_ball_self hr⟩, inter_subset_left, hF_lip,
    fun x hx ↦ (hF_eq ⟨x, hx, rfl⟩).symm.trans (hf₀_on x hx)⟩

private theorem exists_lipschitzSubmanifold_of_signatureChart {m N dPlus dMinus dZero : ℕ}
    {d : Fin m → ℕ} {X K' : Fin m → Set (EuclideanSpace ℝ (Fin N))}
    {c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ}
    {φ : Fin m → EuclideanSpace ℝ (Fin N) → ℝ}
    {xbar : Fin m → EuclideanSpace ℝ (Fin N)}
    {γ : Measure (Fin m → EuclideanSpace ℝ (Fin N))}
    (e_ambient : (Fin m → EuclideanSpace ℝ (Fin N)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m * N)))
    (e_dim : EuclideanSpace ℝ (Fin (dMinus + dZero)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin dMinus) × EuclideanSpace ℝ (Fin dZero))
    (chart : SignatureChart d X K' c φ xbar dPlus dMinus dZero)
    (hK'X : ∀ i, K' i ⊆ X i)
    (hsupp_K' : γ.support ⊆ Set.univ.pi K')
    (hgap_supp : ∀ x ∈ γ.support, dualityGap c φ x = 0)
    (hdim_eq : dMinus + dZero = ∑ i : Fin m, d i - dPlus) :
    ∃ (N_xbar : Set (Fin m → EuclideanSpace ℝ (Fin N)))
      (S : Set (EuclideanSpace ℝ (Fin (m * N)))),
      IsOpen N_xbar ∧ xbar ∈ N_xbar ∧
      IsLipschitzSubmanifold (∑ i : Fin m, d i - dPlus) S ∧
      S ⊆ e_ambient '' Set.univ.pi X ∧
      e_ambient '' (N_xbar ∩ γ.support) ⊆ S := by
  obtain ⟨N_xbar, LF, F, hN_open, hxbar_N, hN_U, hF_lip, hF_on⟩ :=
    exists_local_graph_of_signatureChart chart hsupp_K' hgap_supp
  obtain ⟨Ω_graph, hΩ_def⟩ :
      ∃ Ω_g : Set (EuclideanSpace ℝ (Fin dMinus) × EuclideanSpace ℝ (Fin dZero)),
        Ω_g = {w | w.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin dMinus)) chart.ρ ∧
                   w.2 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin dZero)) chart.ρ ∧
                   F w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin dPlus)) chart.ρ} := ⟨_, rfl⟩
  obtain ⟨G_img, hG_def⟩ :
      ∃ G : Set (Fin m → EuclideanSpace ℝ (Fin N)),
        G = {chart.u_inv (F w, w.1, w.2) | w ∈ Ω_graph} := ⟨_, rfl⟩
  have hG_sub_X : G_img ⊆ Set.univ.pi X := by
    rintro _ hG
    rw [hG_def] at hG
    rcases hG with ⟨w, hw, hw_eq⟩
    have hbox : (F w, w.1, w.2) ∈
        Metric.ball (0 : EuclideanSpace ℝ (Fin dPlus)) chart.ρ ×ˢ
          Metric.ball (0 : EuclideanSpace ℝ (Fin dMinus)) chart.ρ ×ˢ
          Metric.ball (0 : EuclideanSpace ℝ (Fin dZero)) chart.ρ := by
      rw [hΩ_def] at hw
      exact Set.mk_mem_prod hw.2.2 (Set.mk_mem_prod hw.1 hw.2.1)
    rw [← hw_eq]; exact (chart.mapsTo_u_inv hbox).2
  have hsupp_sub_G : N_xbar ∩ γ.support ⊆ G_img := fun x hx ↦ by
    have hx_UX : x ∈ chart.U ∩ Set.univ.pi X :=
      ⟨hN_U hx.1, fun i _ ↦ hK'X i (hsupp_K' hx.2 i (mem_univ i))⟩
    have hu_mem := chart.mapsTo_u hx_UX
    have hFw : F ((chart.u x).2) = (chart.u x).1 := hF_on x hx
    have hw_graph : (chart.u x).2 ∈ Ω_graph := by
      rw [hΩ_def]
      exact ⟨hu_mem.2.1, hu_mem.2.2, by rw [hFw]; exact hu_mem.1⟩
    have hinv_eq : chart.u_inv (F ((chart.u x).2), (chart.u x).2.1, (chart.u x).2.2) = x := by
      have htrip : (F ((chart.u x).2), (chart.u x).2.1, (chart.u x).2.2) = chart.u x := by
        rw [hFw]
      rw [htrip]; exact chart.leftInvOn hx_UX
    rw [hG_def]; exact ⟨(chart.u x).2, hw_graph, hinv_eq⟩
  exact ⟨N_xbar, e_ambient '' G_img, hN_open, hxbar_N,
    isLipschitzSubmanifold_graph_chart e_ambient e_dim chart hdim_eq hF_lip Ω_graph hΩ_def
      G_img hG_def,
    Set.image_mono hG_sub_X, Set.image_mono hsupp_sub_G⟩

/-- **Theorem 2.1 (`\label{thm:bound_support}`, Pass 2012 Theorem 2.3)**: let `γ` be an optimal
multi-marginal coupling for `motZero c μ`, where `c` is $C^2$ and each `μ i` is a probability
measure compactly supported in a $C^2$ submanifold `X i ⊆ ℝ^N` of dimension `d i`. If `g ∈ G_c`
at `xbar ∈ ∏_i X_i` has positive inertia index `formSigPos g`, then there exists an open
neighborhood `N_xbar` of `xbar` such that `N_xbar ∩ γ.support` is contained in a Lipschitz
submanifold `S` of `∏_i X_i` (under `prodEuclideanCLE m N`) of dimension
`∑ i : Fin m, d i - formSigPos g`. -/
theorem thm_bound_support {m N : ℕ} [NeZero m] {d : Fin m → ℕ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin N))}
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin N))}
    [∀ i, IsProbabilityMeasure (μ i)]
    {K : Fin m → Set (EuclideanSpace ℝ (Fin N))}
    (hK_comp : ∀ i, IsCompact (K i))
    (hKX : ∀ i, K i ⊆ X i)
    (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ}
    (hc : IsC2OnProduct d X c)
    {γ : Measure (Fin m → EuclideanSpace ℝ (Fin N))}
    (hγ : TauCeti.Measure.IsMultiCoupling γ μ)
    (hcγ : Integrable c γ)
    (hγ_opt : ∫ x, c x ∂γ = motZero c μ)
    {xbar : Fin m → EuclideanSpace ℝ (Fin N)}
    (hxbar : ∀ i, xbar i ∈ X i)
    {W : Fin m → Set (EuclideanSpace ℝ (Fin N))}
    {R : Fin m → ℝ}
    {ψ : ∀ i : Fin m, EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (d i))}
    {ψ_inv : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin N)}
    {g : LinearMap.BilinForm ℝ (TangentProd d)}
    (hchart : ∀ i, IsLocalC2Chart (X i) (xbar i) (W i) (R i) (ψ i) (ψ_inv i))
    (hg : inConvexHullMixedForms (fun y ↦ c (fun i ↦ ψ_inv i (y i))) (fun i ↦ ψ i (xbar i)) g) :
    ∃ (N_xbar : Set (Fin m → EuclideanSpace ℝ (Fin N)))
      (S : Set (EuclideanSpace ℝ (Fin (m * N)))),
      IsOpen N_xbar ∧ xbar ∈ N_xbar ∧
      IsLipschitzSubmanifold (∑ i : Fin m, d i - formSigPos g) S ∧
      S ⊆ (prodEuclideanCLE m N) '' Set.univ.pi X ∧
      (prodEuclideanCLE m N) '' (N_xbar ∩ γ.support) ⊆ S := by
  obtain ⟨K', hK'_def⟩ :
      ∃ K' : Fin m → Set (EuclideanSpace ℝ (Fin N)), K' = fun i ↦ insert (xbar i) (K i) :=
    ⟨_, rfl⟩
  have hK'_comp : ∀ i, IsCompact (K' i) := fun i ↦ hK'_def ▸ (hK_comp i).insert (xbar i)
  have hK'X : ∀ i, K' i ⊆ X i := fun i ↦ hK'_def ▸ insert_subset (hxbar i) (hKX i)
  have hμK' : ∀ i, μ i (K' i)ᶜ = 0 := fun i ↦ by
    rw [hK'_def]; exact measure_mono_null (compl_subset_compl.mpr (subset_insert _ _)) (hμK i)
  have hxbar' : ∀ i, xbar i ∈ K' i := fun i ↦ hK'_def ▸ mem_insert _ _
  have hc_K' : ContinuousOn c (Set.univ.pi K') :=
    hc.continuousOn.mono (Set.pi_mono fun i _ ↦ hK'X i)
  obtain ⟨φ, hφ_cont, hφ_feas, hconj, hφ_val⟩ :=
    exists_cConjugate_potentials_eq_motZero_of_continuousOn hK'_comp hμK' hc_K'
  have hφ_int : ∀ i, Integrable (φ i) (μ i) := fun i ↦ by
    obtain ⟨B, hB⟩ := (hK'_comp i).exists_bound_of_continuousOn (hφ_cont i).continuousOn
    rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.2 (hμK' i))]
    exact Integrable.of_bound (hφ_cont i).aestronglyMeasurable (max B 0)
      ((ae_restrict_mem (hK'_comp i).isClosed.measurableSet).mono fun y hy ↦
        (hB y hy).trans (le_max_left _ _))
  have hgap_supp : ∀ x ∈ γ.support, dualityGap c φ x = 0 :=
    eqOn_support_dualityGap_zero_of_isDualFeasibleOn (fun i ↦ (hK'_comp i).isClosed) hc_K'
      hφ_cont hφ_feas hφ_int hγ (isMultiCoupling_compl_pi_null hK'_comp hμK' hγ) hcγ
      (hφ_val.trans hγ_opt.symm)
  have hsupp_K' : γ.support ⊆ Set.univ.pi K' :=
    support_subset_univ_pi_of_isClosed (fun i ↦ (hK'_comp i).isClosed)
      (isMultiCoupling_compl_pi_null hK'_comp hμK' hγ)
  obtain ⟨chart⟩ :=
    gap_lemma hK'_comp hK'X hc (fun i ↦ (hφ_cont i).continuousOn) hconj hxbar' hchart hg
  have hdim_eq : formSigNeg g + formSigZero g = ∑ i : Fin m, d i - formSigPos g := by
    have hsum := formSigPos_add_formSigNeg_add_formSigZero g; omega
  exact exists_lipschitzSubmanifold_of_signatureChart (prodEuclideanCLE m N)
    (sumEuclideanCLE (formSigNeg g) (formSigZero g)) chart hK'X hsupp_K' hgap_supp hdim_eq

end PassSupportBound

end Papers.arxiv_2307_03023
