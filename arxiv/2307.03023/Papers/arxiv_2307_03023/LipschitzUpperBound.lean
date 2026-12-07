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

public import Papers.arxiv_2307_03023.BlockApproximation
public import Papers.arxiv_2307_03023.MultiMarginalOT
public import Papers.arxiv_2307_03023.SubmanifoldsAndRenyi

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Order.Disjointed

/-!
# Upper Bound for Locally Lipschitz Costs and Entropic Convergence Limit

This module formalizes Section 3.1 (`\label{subsec:upper_bound}`) and the entropic convergence
limit (eq. 367) of Nenna and Pegon (2024):

* `exists_dist_le_mul_of_locallyLipschitz_of_isCompact`: uniform small-scale Lipschitz constant on
  compact sets;
* `exists_partition_submanifold_entropy_le`: countable Borel partitions of $\mathbb{R}^N$ of
  diameter at most $\delta$ with Shannon entropy bounded by $d \log(1/\delta) + C$ for measures
  supported on compact subsets of $d$-dimensional Lipschitz submanifolds;
* Theorem 3.2 (`value_general_upper_bound`) for locally Lipschitz costs on compact subsets of
  Lipschitz submanifolds;
* Remark 3.3 (`value_general_upper_bound_renyi`) in terms of upper Rényi dimension;
* the entropic limit $\lim_{\varepsilon \to 0^+} \mathrm{MOT}_\varepsilon = \mathrm{MOT}_0$
  (`tendsto_motEps_zero`).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2307_03023

/-! ### Local Lipschitz Constant at Small Scales on Compact Sets -/

section SmallScaleLipschitz

/-- If `c : α → ℝ` is locally Lipschitz on `U` in a pseudo-metric space `α` and `S ⊆ U` is
compact, there exist `δ₀ > 0` and `L : ℝ≥0` (`0 < L`) such that `dist (c x) (c y) ≤ L * dist x y`
for all `x, y ∈ S` with `dist x y ≤ δ₀`. -/
theorem exists_dist_le_mul_of_locallyLipschitzOn_of_isCompact {α : Type*} [PseudoMetricSpace α]
    {S U : Set α} (hS : IsCompact S) (hSU : S ⊆ U) {c : α → ℝ} (hc : LocallyLipschitzOn U c) :
    ∃ (δ₀ : ℝ) (L : ℝ≥0), 0 < δ₀ ∧ 0 < L ∧
      ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ δ₀ → dist (c x) (c y) ≤ L * dist x y := by
  classical
  have hloc : ∀ z : α, ∃ (r : ℝ) (Lz : ℝ≥0),
      0 < r ∧ (z ∈ S → LipschitzOnWith Lz c (Metric.ball z r ∩ U)) := fun z ↦ by
    by_cases hz : z ∈ S
    · obtain ⟨Lz, V, hVz, hLipV⟩ := hc (hSU hz)
      obtain ⟨W, hW_open, hzW, hWU⟩ := mem_nhdsWithin.mp hVz
      obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp (hW_open.mem_nhds hzW)
      exact ⟨r, Lz, hr, fun _ ↦ hLipV.mono (fun _ h ↦ hWU ⟨hrW h.1, h.2⟩)⟩
    · exact ⟨1, 1, zero_lt_one, fun h ↦ absurd h hz⟩
  choose r Lz hr hLip using hloc
  have hcov : S ⊆ ⋃ z ∈ S, Metric.ball z (r z) := fun z hz ↦
    mem_iUnion₂.mpr ⟨z, hz, Metric.mem_ball_self (hr z)⟩
  obtain ⟨_, htS, hSt⟩ := hS.elim_finite_subcover_image (fun z _ ↦ Metric.isOpen_ball) hcov
  have hcov_sub : S ⊆ ⋃ z : hSt.1.toFinset, Metric.ball (z : α) (r z) := by
    intro x hx
    obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.mp (hSt.2 hx)
    exact mem_iUnion.mpr ⟨⟨z, hSt.1.mem_toFinset.mpr hzt⟩, hxz⟩
  obtain ⟨δ₁, hδ₁, hleb⟩ :=
    lebesgue_number_lemma_of_metric hS (fun _ ↦ Metric.isOpen_ball) hcov_sub
  let L : ℝ≥0 := max 1 (hSt.1.toFinset.sup Lz)
  refine ⟨δ₁ / 2, L, half_pos hδ₁, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x hx y hy hxy
  obtain ⟨⟨z, hzt⟩, hball⟩ := hleb x hx
  have hzS : z ∈ S := htS (hSt.1.mem_toFinset.mp hzt)
  have hx_ball : x ∈ Metric.ball z (r z) ∩ U :=
    ⟨hball (Metric.mem_ball_self hδ₁), hSU hx⟩
  have hy_ball : y ∈ Metric.ball z (r z) ∩ U :=
    ⟨hball (Metric.mem_ball.mpr (by rw [dist_comm]; linarith)), hSU hy⟩
  have hLz_le : (Lz z : ℝ) ≤ L := by
    exact_mod_cast (Finset.le_sup hzt).trans (le_max_right 1 _)
  calc
    dist (c x) (c y) ≤ (Lz z : ℝ) * dist x y :=
      (lipschitzOnWith_iff_dist_le_mul.mp (hLip z hzS)) x hx_ball y hy_ball
    _ ≤ (L : ℝ) * dist x y := mul_le_mul_of_nonneg_right hLz_le dist_nonneg

/-- If `c : α → ℝ` is locally Lipschitz on a pseudo-metric space `α` and `S : Set α` is compact,
there exist `δ₀ > 0` and `L : ℝ≥0` (`0 < L`) such that `dist (c x) (c y) ≤ L * dist x y` for all
`x, y ∈ S` with `dist x y ≤ δ₀`. -/
theorem exists_dist_le_mul_of_locallyLipschitz_of_isCompact {α : Type*} [PseudoMetricSpace α]
    {S : Set α} (hS : IsCompact S) {c : α → ℝ} (hc : LocallyLipschitz c) :
    ∃ (δ₀ : ℝ) (L : ℝ≥0), 0 < δ₀ ∧ 0 < L ∧
      ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ δ₀ → dist (c x) (c y) ≤ L * dist x y :=
  exists_dist_le_mul_of_locallyLipschitzOn_of_isCompact hS (subset_univ _)
    fun z _ ↦ by
      obtain ⟨K, t, ht, hlip⟩ := hc z
      exact ⟨K, t, nhdsWithin_le_nhds ht, hlip⟩

end SmallScaleLipschitz

/-! ### Theorem 3.2, Remark 3.3, and Entropic Convergence Limit -/

section UpperBounds

/-- On a separable Borel metric space, any compactly supported probability measure admits
a countable Borel partition of `univ` of diameter at most `δ` nearly attaining `H_δ(μ)`. -/
theorem exists_partition_le_renyiPartitionEntropy {α : Type*} [MetricSpace α]
    [TopologicalSpace.SeparableSpace α] [MeasurableSpace α] [BorelSpace α]
    {K : Set α} (hK : IsCompact K)
    {μ : Measure α} [IsProbabilityMeasure μ] (hμK : μ Kᶜ = 0)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ A : ℕ → Set α,
      (∀ k, MeasurableSet (A k)) ∧
      (Pairwise fun k₁ k₂ ↦ Disjoint (A k₁) (A k₂)) ∧
      (⋃ k, A k) = univ ∧
      (∀ k, ∀ x ∈ A k, ∀ y ∈ A k, dist x y ≤ δ) ∧
      Summable (fun k ↦ Real.negMulLog (μ.real (A k))) ∧
      (∑' k, Real.negMulLog (μ.real (A k))) ≤ renyiPartitionEntropy δ μ + η := by
  classical
  have hne : Nonempty α := by
    by_contra hempty
    have hu : (univ : Set α) = ∅ := univ_eq_empty_iff.mpr (not_nonempty_iff.mp hempty)
    have h1 : μ univ = 1 := measure_univ
    simp [hu] at h1
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq α
  obtain ⟨t, ht_fin, ht⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (δ / 2) (half_pos hδ)
  let s : Finset α := ht_fin.toFinset
  let E₀ : ℕ → Set α := fun n ↦
    if hn : n < s.card then Metric.ball (s.equivFin.symm ⟨n, hn⟩ : α) (δ / 2) ∩ K
    else Metric.ball (u (n - s.card)) (δ / 2) \ K
  let A₀ : ℕ → Set α := disjointed E₀
  have hE₀_meas : ∀ n, MeasurableSet (E₀ n) := fun n ↦ by
    dsimp only [E₀]
    split_ifs
    · exact Metric.isOpen_ball.measurableSet.inter hK.isClosed.measurableSet
    · exact Metric.isOpen_ball.measurableSet.diff hK.isClosed.measurableSet
  have hA₀_union : (⋃ n, A₀ n) = univ := by
    rw [iUnion_disjointed]
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hxK : x ∈ K
    · obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (ht hxK)
      let i : Fin s.card := s.equivFin ⟨y, ht_fin.mem_toFinset.mpr hyt⟩
      refine ⟨i.val, ?_⟩
      dsimp only [E₀]
      rw [dite_eq_left i.isLt]
      exact ⟨by simpa [i] using hxy, hxK⟩
    · obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hu x (δ / 2) (half_pos hδ)
      exact ⟨s.card + k, by simp [E₀, Nat.not_lt.mpr (Nat.le_add_right s.card k), hk, hxK]⟩
  have hA₀_diam : ∀ n, Metric.diam (A₀ n) ≤ δ := fun n ↦ by
    let center : α := if hn : n < s.card then (s.equivFin.symm ⟨n, hn⟩ : α) else u (n - s.card)
    have hsub_ball : A₀ n ⊆ Metric.ball center (δ / 2) := by
      refine (disjointed_subset E₀ n).trans ?_
      dsimp only [E₀, center]
      split_ifs
      · exact inter_subset_left
      · exact sdiff_subset
    exact (Metric.diam_mono hsub_ball Metric.isBounded_ball).trans
      ((Metric.diam_ball (half_pos hδ).le).trans_eq (mul_div_cancel₀ δ two_ne_zero))
  have hA₀_summ : Summable (fun n ↦ Real.negMulLog (μ.real (A₀ n))) := by
    refine summable_of_ne_finset_zero (s := Finset.range s.card) fun n hn ↦ ?_
    have hge : s.card ≤ n := not_lt.mp (Finset.mem_range.not.mp hn)
    have hsub : A₀ n ⊆ Kᶜ := fun x hx ↦ by
      have hxE := disjointed_subset E₀ n hx
      simp only [E₀, Nat.not_lt.mpr hge, ↓reduceDIte, Set.mem_sdiff] at hxE
      exact hxE.2
    simp [Measure.real, measure_mono_null hsub hμK]
  let S : Set ℝ := {v : ℝ | ∃ A : ℕ → Set α, IsCountableDiameterPartition δ univ A ∧
    Summable (fun k ↦ Real.negMulLog (μ.real (A k))) ∧
    v = ∑' k, Real.negMulLog (μ.real (A k))}
  have hS_ne : S.Nonempty := ⟨_, A₀, ⟨MeasurableSet.disjointed hE₀_meas, fun _ ↦ subset_univ _,
    disjoint_disjointed E₀, hA₀_union, fun k _ ↦ hA₀_diam k, fun k ↦ by
      let center : α := if hn : k < s.card then (s.equivFin.symm ⟨k, hn⟩ : α) else u (k - s.card)
      refine (Metric.isBounded_ball (x := center) (r := δ / 2)).subset
        ((disjointed_subset E₀ k).trans ?_)
      dsimp only [E₀, center]; split_ifs <;> [exact inter_subset_left; exact sdiff_subset]⟩,
    hA₀_summ, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by
    rintro v ⟨A', _, _, rfl⟩
    exact tsum_nonneg fun k ↦ Real.negMulLog_nonneg measureReal_nonneg
      ((measureReal_mono (subset_univ _)).trans_eq (by simp [Measure.real]))⟩
  obtain ⟨v₀, ⟨A, hA_part, hA_summ, rfl⟩, hv₀_lt⟩ :=
    exists_lt_of_csInf_lt hS_ne (lt_add_of_le_of_pos le_rfl hη)
  refine ⟨A, hA_part.1, hA_part.2.2.1, hA_part.2.2.2.1, fun k x hx y hy ↦ ?_, hA_summ, hv₀_lt.le⟩
  exact (Metric.dist_le_diam_of_mem (hA_part.2.2.2.2.2 k) hx hy).trans
    (hA_part.2.2.2.2.1 k ⟨x, hx⟩)

/-- For a probability measure `μ` supported on a compact subset `K` of a `d`-dimensional Lipschitz
submanifold `X ⊆ ℝ^N`, there exists `C ≥ 0` such that for every `δ ∈ (0, 1]`, `ℝ^N` admits a
countable Borel partition of diameter at most `δ` with Shannon entropy at most
`d * log(1 / δ) + C`. -/
theorem exists_partition_submanifold_entropy_le {N d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin N))] [BorelSpace (EuclideanSpace ℝ (Fin N))]
    {X : Set (EuclideanSpace ℝ (Fin N))} (hX : IsLipschitzSubmanifold d X)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hKX : K ⊆ X)
    {μ : Measure (EuclideanSpace ℝ (Fin N))} [IsProbabilityMeasure μ] (hμK : μ Kᶜ = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Ioc (0 : ℝ) 1,
      ∃ A : ℕ → Set (EuclideanSpace ℝ (Fin N)),
        (∀ k, MeasurableSet (A k)) ∧
        (Pairwise fun k₁ k₂ ↦ Disjoint (A k₁) (A k₂)) ∧
        (⋃ k, A k) = univ ∧
        (∀ k, ∀ x ∈ A k, ∀ y ∈ A k, dist x y ≤ δ) ∧
        Summable (fun k ↦ Real.negMulLog (μ.real (A k))) ∧
        (∑' k, Real.negMulLog (μ.real (A k))) ≤ (d : ℝ) * Real.log (1 / δ) + C := by
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max 1 R₀
  let Y : Set E := Metric.closedBall 0 R
  have hKY : K ⊆ Y := hR₀.trans (Metric.closedBall_subset_closedBall (le_max_right 1 R₀))
  have hY_closed : IsClosed Y := Metric.isClosed_closedBall
  have hY_emb : MeasurableEmbedding (Subtype.val : Y → E) :=
    MeasurableEmbedding.subtype_coe hY_closed.measurableSet
  have : CompactSpace Y := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) R)
  let K_Y : Set Y := Subtype.val ⁻¹' K
  have hK_Y : IsCompact K_Y := (hK.isClosed.preimage continuous_subtype_val).isCompact
  let ν : Measure Y := μ.comap Subtype.val
  have hμY_compl : μ Yᶜ = 0 := measure_mono_null (compl_subset_compl.mpr hKY) hμK
  have : IsProbabilityMeasure ν := ⟨by
    rw [hY_emb.comap_apply, Set.image_univ, Subtype.range_val,
      (prob_compl_eq_zero_iff hY_closed.measurableSet).mp hμY_compl]⟩
  have hνK : ν K_Yᶜ = 0 := by
    rw [hY_emb.comap_apply]
    exact measure_mono_null (Set.image_preimage_subset Subtype.val Kᶜ) hμK
  obtain ⟨C₀, hC₀⟩ := renyiPartitionEntropy_le_of_lipschitzSubmanifold hX hK hKX hμK
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq E
  refine ⟨max 0 (C₀ + 1), le_max_left 0 _, fun δ hδ ↦ ?_⟩
  obtain ⟨B_Y, hBY_meas, hBY_disj, hBY_union, hBY_dist, hBY_summ, hBY_ent⟩ :=
    exists_partition_le_renyiPartitionEntropy hK_Y hνK hδ.1 zero_lt_one
  let C_out : ℕ → Set E := disjointed fun m ↦ Metric.ball (u m) (δ / 2) \ Y
  have hC_out_meas : ∀ m, MeasurableSet (C_out m) :=
    MeasurableSet.disjointed fun _ ↦ Metric.isOpen_ball.measurableSet.diff hY_closed.measurableSet
  have hC_out_union : (⋃ m, C_out m) = Yᶜ := by
    rw [iUnion_disjointed]
    ext x; simp only [mem_iUnion, Set.mem_sdiff, mem_compl_iff]
    refine ⟨fun ⟨_, _, hxY⟩ ↦ hxY, fun hxY ↦ ?_⟩
    obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp hu x (δ / 2) (half_pos hδ.1)
    exact ⟨m, hm, hxY⟩
  let A : ℕ → Set E := fun n ↦
    if n % 2 = 0 then Subtype.val '' B_Y (n / 2) else C_out (n / 2)
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦ by
    dsimp only [A]; split_ifs
    · exact hY_emb.measurableSet_image.mpr (hBY_meas _)
    · exact hC_out_meas _
  have hA_disj : Pairwise fun n₁ n₂ ↦ Disjoint (A n₁) (A n₂) := by
    intro n₁ n₂ hne; dsimp only [A]
    by_cases h1 : n₁ % 2 = 0 <;> by_cases h2 : n₂ % 2 = 0
    · simp only [h1, h2, ↓reduceIte]
      exact Set.disjoint_left.mpr fun z ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩ ↦
        Set.disjoint_left.mp (hBY_disj (by omega)) hy₁ (Subtype.ext (h₁.trans h₂.symm) ▸ hy₂)
    · simp only [h1, h2, ↓reduceIte]
      exact Set.disjoint_left.mpr fun _ ⟨y, _, hyx⟩ hx₂ ↦
        (disjointed_subset _ _ hx₂).2 (hyx ▸ y.2)
    · simp only [h1, h2, ↓reduceIte]
      exact Set.disjoint_left.mpr fun _ hx₁ ⟨y, _, hyx⟩ ↦
        (disjointed_subset _ _ hx₁).2 (hyx ▸ y.2)
    · simp only [h1, h2, ↓reduceIte]; exact disjoint_disjointed _ (by omega)
  have hA_union : (⋃ n, A n) = univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hxY : x ∈ Y
    · obtain ⟨k, hk⟩ := mem_iUnion.mp (hBY_union ▸ mem_univ (⟨x, hxY⟩ : Y))
      exact ⟨2 * k, by simp [A, hk, hxY]⟩
    · obtain ⟨m, hm⟩ := mem_iUnion.mp (hC_out_union.symm ▸ mem_compl hxY)
      have hdiv : (2 * m + 1) / 2 = m := by omega
      exact ⟨2 * m + 1, by simp [A, hdiv, hm]⟩
  have hA_dist : ∀ n, ∀ x ∈ A n, ∀ y ∈ A n, dist x y ≤ δ := by
    intro n x hx y hy; dsimp only [A] at hx hy
    split_ifs at hx hy
    · rcases hx with ⟨x', hx', rfl⟩; rcases hy with ⟨y', hy', rfl⟩
      exact hBY_dist _ x' hx' y' hy'
    · have hx' := (disjointed_subset _ _ hx).1
      have hy' := (disjointed_subset _ _ hy).1
      exact (Metric.dist_le_diam_of_mem
          (Metric.isBounded_ball (x := u (n / 2)) (r := δ / 2)) hx' hy').trans
        ((Metric.diam_ball (half_pos hδ.1).le).trans_eq (mul_div_cancel₀ δ two_ne_zero))
  have h_even_val : ∀ k, μ.real (A (2 * k)) = ν.real (B_Y k) := fun k ↦ by
    have hdiv : (2 * k) / 2 = k := by omega
    simp [A, hdiv, Measure.real, ν, hY_emb.comap_apply]
  have h_odd_zero : ∀ m, Real.negMulLog (μ.real (A (2 * m + 1))) = 0 := fun m ↦ by
    have hdiv : (2 * m + 1) / 2 = m := by omega
    have hsub : C_out m ⊆ Yᶜ := fun _ hx ↦ (disjointed_subset _ m hx).2
    simp [A, hdiv, Measure.real, measure_mono_null hsub hμY_compl]
  have hA_hasSum : HasSum (fun n ↦ Real.negMulLog (μ.real (A n)))
      (∑' k, Real.negMulLog (ν.real (B_Y k))) := by
    refine (Function.Injective.hasSum_iff (f := fun n ↦ Real.negMulLog (μ.real (A n)))
      (g := fun k : ℕ ↦ 2 * k) (fun a b h ↦ by dsimp only at h; omega) ?_).mp ?_
    · intro n hn
      have hodd : n % 2 ≠ 0 := fun h0 ↦ hn ⟨n / 2, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)⟩
      have hm : n = 2 * (n / 2) + 1 := by omega
      rw [hm, h_odd_zero]
    · simpa only [Function.comp_def, h_even_val] using hBY_summ.hasSum
  have hA_summ : Summable fun n ↦ Real.negMulLog (μ.real (A n)) := hA_hasSum.summable
  have hA_tsum :
      (∑' n, Real.negMulLog (μ.real (A n))) = ∑' k, Real.negMulLog (ν.real (B_Y k)) :=
    hA_hasSum.tsum_eq
  have hrenyi_ν : renyiPartitionEntropy δ ν ≤ (d : ℝ) * Real.log (1 / δ) + C₀ := by
    refine (le_csInf ?_ ?_).trans (hC₀ δ hδ)
    · refine ⟨_, A, ⟨hA_meas, fun _ ↦ subset_univ _, hA_disj, hA_union, fun k _ ↦
        Metric.diam_le_of_forall_dist_le hδ.1.le (hA_dist k), fun k ↦ ?_⟩, hA_summ, rfl⟩
      dsimp only [A]; split_ifs
      · exact (Metric.isBounded_closedBall (x := (0 : E)) (r := R)).subset
          (Set.image_subset_iff.mpr fun y _ ↦ y.2)
      · exact (Metric.isBounded_ball (x := u (k / 2)) (r := δ / 2)).subset
          ((disjointed_subset _ (k / 2)).trans Set.sdiff_subset)
    · rintro v ⟨B, hBp, hBs, rfl⟩
      let A' : ℕ → Set Y := fun k ↦ Subtype.val ⁻¹' (B k)
      have hreal_eq : ∀ k, ν.real (A' k) = μ.real (B k) := fun k ↦ by
        simp only [Measure.real, ν, hY_emb.comap_apply, A', Set.image_preimage_eq_inter_range,
          Subtype.range_val]
        congr 1
        have hdiff0 : μ (B k \ Y) = 0 := measure_mono_null (fun _ h ↦ h.2) hμY_compl
        calc
          μ (B k ∩ Y) = μ (B k ∩ Y) + μ (B k \ Y) := by rw [hdiff0, add_zero]
          _ = μ (B k) := measure_inter_add_sdiff (B k) hY_closed.measurableSet
      have hS_bdd : BddBelow {w : ℝ | ∃ P : ℕ → Set Y, IsCountableDiameterPartition δ univ P ∧
          Summable (fun k ↦ Real.negMulLog (ν.real (P k))) ∧
          w = ∑' k, Real.negMulLog (ν.real (P k))} := ⟨0, by
        rintro w ⟨P, _, _, rfl⟩
        exact tsum_nonneg fun k ↦ Real.negMulLog_nonneg measureReal_nonneg
          ((measureReal_mono (subset_univ _)).trans_eq (by simp [Measure.real]))⟩
      refine (csInf_le hS_bdd ⟨A', ⟨fun k ↦ (hBp.1 k).preimage continuous_subtype_val.measurable,
        fun _ ↦ subset_univ _, fun _ _ hne ↦ (hBp.2.2.1 hne).preimage Subtype.val,
        by rw [← preimage_iUnion, hBp.2.2.2.1, preimage_univ], fun k hk ↦ ?_,
        fun k ↦ Bornology.IsBounded.all (A' k)⟩,
        by simpa only [hreal_eq] using hBs, rfl⟩).trans_eq ?_
      · obtain ⟨y₀, hy₀⟩ := hk
        exact Metric.diam_le_of_forall_dist_le hδ.1.le fun y₁ hy₁ y₂ hy₂ ↦
          (Metric.dist_le_diam_of_mem (hBp.2.2.2.2.2 k) hy₁ hy₂).trans
            (hBp.2.2.2.2.1 k ⟨y₀.1, hy₀⟩)
      · exact tsum_congr fun k ↦ by rw [hreal_eq]
  refine ⟨A, hA_meas, hA_disj, hA_union, hA_dist, hA_summ, ?_⟩
  have hC_le : C₀ + 1 ≤ max 0 (C₀ + 1) := le_max_right 0 _
  linarith [hA_tsum, hBY_ent, hrenyi_ν]

/-- Continuous nonnegative functions are integrable under any multi-marginal coupling of compactly
supported probability measures. -/
theorem integrable_of_isCompact_support {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, SecondCountableTopology (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i))
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc0 : ∀ x, 0 ≤ c x) (hc : Continuous c)
    {γ : Measure (∀ i, X i)} (hγ : TauCeti.Measure.IsMultiCoupling γ μ) :
    Integrable c γ := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure 0
  obtain ⟨B, hB⟩ := (isCompact_univ_pi hK).exists_bound_of_continuousOn hc.continuousOn
  have hγK : γ (univ.pi K)ᶜ = 0 :=
    measure_pi_compl_eq_zero_of_isMultiCoupling hγ (fun i ↦ (hK i).isClosed.measurableSet) hμK
  refine Integrable.of_bound hc.aestronglyMeasurable (max 0 B) ?_
  filter_upwards [ae_iff.2 hγK] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (hc0 x)]
  exact ((le_abs_self _).trans (hB x hx)).trans (le_max_right 0 B)

private lemma integrable_and_integral_blockApproxPlan_le {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, SecondCountableTopology (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i))
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (univ.pi K))
    {δ₀ : ℝ} {L : ℝ≥0}
    (hLip : ∀ x ∈ univ.pi K, ∀ y ∈ univ.pi K, dist x y ≤ δ₀ → dist (c x) (c y) ≤ L * dist x y)
    {γ₀ : Measure (∀ i, X i)} (hγ₀ : TauCeti.Measure.IsMultiCoupling γ₀ μ)
    (hint_γ₀ : Integrable c γ₀)
    {A : ∀ i, ℕ → Set (X i)} (hA_meas : ∀ i k, MeasurableSet (A i k))
    (hA_disj : ∀ i, Pairwise fun k₁ k₂ ↦ Disjoint (A i k₁) (A i k₂))
    (hA_union : ∀ i, (⋃ k, A i k) = univ)
    {δ : ℝ} (hδ : δ ∈ Ioc 0 δ₀)
    (hA_dist : ∀ i k, ∀ x ∈ A i k, ∀ y ∈ A i k, dist x y ≤ δ) :
    Integrable c (blockApproxPlan γ₀ μ A) ∧
    ∫ x, c x ∂blockApproxPlan γ₀ μ A ≤ ∫ x, c x ∂γ₀ + (L : ℝ) * δ := by
  have : IsProbabilityMeasure γ₀ := hγ₀.isProbabilityMeasure 0
  let γ_δ := blockApproxPlan γ₀ μ A
  let κ_δ := blockApproxCoupling γ₀ μ A
  have hγ_δ_coup := isMultiCoupling_blockApproxPlan hγ₀ hA_meas hA_disj hA_union
  have : IsProbabilityMeasure γ_δ := hγ_δ_coup.isProbabilityMeasure 0
  have hκ_coup := isCoupling_blockApproxCoupling hγ₀ hA_meas hA_disj hA_union
  have : IsProbabilityMeasure κ_δ := ⟨by
    have h1 : κ_δ univ = (κ_δ.map Prod.fst) univ := by
      rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
    rw [h1, ← Measure.fst, hκ_coup.fst_eq, measure_univ]⟩
  have hint_γ_δ : Integrable c γ_δ :=
    integrable_of_continuousOn_support hK hμK hc hγ_δ_coup
  refine ⟨hint_γ_δ, ?_⟩
  obtain ⟨c_ext, M, -, hc_ext, -, -, hceq⟩ :=
    exists_continuous_nonneg_extension_of_continuousOn hK hc
  let c₀ : (∀ i, X i) → ℝ := fun x ↦ c_ext x - M
  have hc₀_cont : Continuous c₀ := hc_ext.sub continuous_const
  have hc₀_eq : ∀ x ∈ univ.pi K, c₀ x = c x := fun x hx ↦ by
    dsimp [c₀]; rw [hceq x hx]; ring
  have hae_mem := ae_mem_pi_of_blockApproxCoupling hγ₀ hA_meas hA_disj hA_union
    (fun i ↦ (hK i).isClosed.measurableSet) hμK
  have hγ_δ_K : γ_δ (univ.pi K)ᶜ = 0 :=
    measure_compl_univ_pi_eq_zero_of_isMultiCoupling hγ_δ_coup (fun i ↦ (hK i).measurableSet) hμK
  have hγ₀_K : γ₀ (univ.pi K)ᶜ = 0 :=
    measure_compl_univ_pi_eq_zero_of_isMultiCoupling hγ₀ (fun i ↦ (hK i).measurableSet) hμK
  have hint_c₀_δ : Integrable c₀ γ_δ := hint_γ_δ.congr ((ae_iff.2 hγ_δ_K).mono fun x hx ↦
    (hc₀_eq x hx).symm)
  have hint_c₀_0 : Integrable c₀ γ₀ := hint_γ₀.congr ((ae_iff.2 hγ₀_K).mono fun x hx ↦
    (hc₀_eq x hx).symm)
  have hint_c2 : Integrable (fun p : (∀ i, X i) × (∀ i, X i) ↦ c p.2) κ_δ := by
    have h1 : Integrable c₀ (κ_δ.map Prod.snd) := by
      rw [← Measure.snd, hκ_coup.snd_eq]; exact hint_c₀_δ
    have h2 : Integrable (fun p : (∀ i, X i) × (∀ i, X i) ↦ c₀ p.2) κ_δ :=
      (integrable_map_measure h1.aestronglyMeasurable measurable_snd.aemeasurable).1 h1
    exact h2.congr (hae_mem.mono fun p hp ↦ hc₀_eq p.2 hp.2)
  have hint_c1 : Integrable (fun p : (∀ i, X i) × (∀ i, X i) ↦ c p.1) κ_δ := by
    have h1 : Integrable c₀ (κ_δ.map Prod.fst) := by
      rw [← Measure.fst, hκ_coup.fst_eq]; exact hint_c₀_0
    have h2 : Integrable (fun p : (∀ i, X i) × (∀ i, X i) ↦ c₀ p.1) κ_δ :=
      (integrable_map_measure h1.aestronglyMeasurable measurable_fst.aemeasurable).1 h1
    exact h2.congr (hae_mem.mono fun p hp ↦ hc₀_eq p.1 hp.1)
  have hae_dist := ae_dist_le_of_blockApproxCoupling hγ₀ hA_meas hA_disj hA_union hδ.1.le hA_dist
  have hae_bound : ∀ᵐ p ∂κ_δ, c p.2 - c p.1 ≤ (L : ℝ) * δ := by
    filter_upwards [hae_mem, hae_dist] with p hp_mem hp_dist
    have hdist_le_δ₀ : dist p.2 p.1 ≤ δ₀ := by rw [dist_comm]; exact hp_dist.trans hδ.2
    calc
      c p.2 - c p.1 ≤ dist (c p.2) (c p.1) := Real.sub_le_dist _ _
      _ ≤ (L : ℝ) * dist p.2 p.1 := hLip p.2 hp_mem.2 p.1 hp_mem.1 hdist_le_δ₀
      _ ≤ (L : ℝ) * δ := by rw [dist_comm]; exact mul_le_mul_of_nonneg_left hp_dist L.coe_nonneg
  have hint_eq2 : ∫ x, c x ∂γ_δ = ∫ p, c p.2 ∂κ_δ := by
    have h1 : ∫ x, c x ∂γ_δ = ∫ x, c₀ x ∂γ_δ :=
      integral_congr_ae ((ae_iff.2 hγ_δ_K).mono fun x hx ↦ (hc₀_eq x hx).symm)
    have h2 : ∫ p, c p.2 ∂κ_δ = ∫ p, c₀ p.2 ∂κ_δ :=
      integral_congr_ae (hae_mem.mono fun p hp ↦ (hc₀_eq p.2 hp.2).symm)
    rw [h1, h2]
    change ∫ x, c₀ x ∂blockApproxPlan γ₀ μ A = ∫ p, c₀ p.2 ∂blockApproxCoupling γ₀ μ A
    nth_rw 1 [← hκ_coup.snd_eq]
    rw [Measure.snd, integral_map measurable_snd.aemeasurable hc₀_cont.aestronglyMeasurable]
  have hint_eq1 : ∫ x, c x ∂γ₀ = ∫ p, c p.1 ∂κ_δ := by
    have h1 : ∫ x, c x ∂γ₀ = ∫ x, c₀ x ∂γ₀ :=
      integral_congr_ae ((ae_iff.2 hγ₀_K).mono fun x hx ↦ (hc₀_eq x hx).symm)
    have h2 : ∫ p, c p.1 ∂κ_δ = ∫ p, c₀ p.1 ∂κ_δ :=
      integral_congr_ae (hae_mem.mono fun p hp ↦ (hc₀_eq p.1 hp.1).symm)
    rw [h1, h2]
    change ∫ x, c₀ x ∂γ₀ = ∫ p, c₀ p.1 ∂blockApproxCoupling γ₀ μ A
    nth_rw 1 [← hκ_coup.fst_eq]
    rw [Measure.fst, integral_map measurable_fst.aemeasurable hc₀_cont.aestronglyMeasurable]
  have hsub_eq : ∫ p, (c p.2 - c p.1) ∂κ_δ = (∫ p, c p.2 ∂κ_δ) - ∫ p, c p.1 ∂κ_δ :=
    integral_sub hint_c2 hint_c1
  have hsub_le : ∫ p, (c p.2 - c p.1) ∂κ_δ ≤ (L : ℝ) * δ :=
    (integral_mono_ae (hint_c2.sub hint_c1) (integrable_const _) hae_bound).trans_eq (by simp)
  linarith

private lemma motEps_le_motZero_add_renyi_pointwise {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)]
    [∀ i, SecondCountableTopology (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i))
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (univ.pi K))
    {δ₀ : ℝ} {L : ℝ≥0}
    (hLip : ∀ x ∈ univ.pi K, ∀ y ∈ univ.pi K, dist x y ≤ δ₀ → dist (c x) (c y) ≤ L * dist x y)
    (i₀ : Fin m) {ε : ℝ} (hε : ε ∈ Ioc 0 δ₀) :
    motEps c ε μ ≤ motZero c μ + ((L : ℝ) + 1) * ε +
      ε * ∑ j ∈ Finset.univ.erase i₀, renyiPartitionEntropy ε (μ j) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hε0 : 0 ≤ ε := hε.1.le
  obtain ⟨γ₀, hγ₀, _, hint_γ₀, hmin_γ₀⟩ := exists_isMinOn_motZero_of_continuousOn hK hμK hc
  choose A hA_meas hA_disj hA_union hA_dist hA_summ hA_ent using fun i : Fin m ↦
    exists_partition_le_renyiPartitionEntropy (hK i) (hμK i) hε.1 (by positivity : (0 : ℝ) < 1 / m)
  obtain ⟨hint_γ_ε, hcost_diff⟩ := integrable_and_integral_blockApproxPlan_le
    hK hμK hc hLip hγ₀ hint_γ₀ hA_meas hA_disj hA_union hε hA_dist
  obtain ⟨hkl_ne_top, hkl_le⟩ :=
    klDiv_blockApproxPlan_le hγ₀ hA_meas hA_disj hA_union i₀ (fun j _ ↦ hA_summ j)
  have hcard : ((Finset.univ.erase i₀).card : ℝ) ≤ m :=
    Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))
  have hkl_bound :
      (InformationTheory.klDiv (blockApproxPlan γ₀ μ A) (Measure.pi μ)).toReal ≤
        (∑ j ∈ Finset.univ.erase i₀, renyiPartitionEntropy ε (μ j)) + 1 := by
    calc
      (InformationTheory.klDiv (blockApproxPlan γ₀ μ A) (Measure.pi μ)).toReal
        ≤ ∑ j ∈ Finset.univ.erase i₀, ∑' k, Real.negMulLog ((μ j).real (A j k)) := hkl_le
      _ ≤ ∑ j ∈ Finset.univ.erase i₀, (renyiPartitionEntropy ε (μ j) + 1 / (m : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ hA_ent j
      _ ≤ (∑ j ∈ Finset.univ.erase i₀, renyiPartitionEntropy ε (μ j)) + 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          exact add_le_add_right ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq
            (mul_one_div_cancel hm_pos.ne')) _
  calc
    motEps c ε μ ≤ ∫ x, c x ∂blockApproxPlan γ₀ μ A +
        ε * (InformationTheory.klDiv (blockApproxPlan γ₀ μ A) (Measure.pi μ)).toReal :=
      motEps_le_of_isMultiCoupling_of_continuousOn hK hμK hc hε0
        (isMultiCoupling_blockApproxPlan hγ₀ hA_meas hA_disj hA_union) hkl_ne_top
    _ ≤ (∫ x, c x ∂γ₀ + (L : ℝ) * ε) +
          ε * ((∑ j ∈ Finset.univ.erase i₀, renyiPartitionEntropy ε (μ j)) + 1) :=
        add_le_add hcost_diff (mul_le_mul_of_nonneg_left hkl_bound hε0)
    _ = motZero c μ + ((L : ℝ) + 1) * ε +
          ε * ∑ j ∈ Finset.univ.erase i₀, renyiPartitionEntropy ε (μ j) := by rw [hmin_γ₀]; ring

private lemma motEps_le_motZero_add_dim_bound {m N : ℕ} [NeZero m]
    [MeasurableSpace (EuclideanSpace ℝ (Fin N))] [BorelSpace (EuclideanSpace ℝ (Fin N))]
    {X : Fin m → Set (EuclideanSpace ℝ (Fin N))} {d : Fin m → ℕ}
    (hX : ∀ i, IsLipschitzSubmanifold (d i) (X i))
    {K : Fin m → Set (EuclideanSpace ℝ (Fin N))} (hK : ∀ i, IsCompact (K i))
    (hKX : ∀ i, K i ⊆ X i)
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin N))} [∀ i, IsProbabilityMeasure (μ i)]
    (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ}
    (hc : LocallyLipschitzOn (Set.univ.pi X) c) :
    ∃ (ε₀ C_star : ℝ), 0 < ε₀ ∧ 0 ≤ C_star ∧
      ∀ ε ∈ Ioc (0 : ℝ) ε₀,
        motEps c ε μ ≤ motZero c μ +
          ((∑ i : Fin m, (d i : ℝ)) - ((Finset.univ.sup d : ℕ) : ℝ)) *
            ε * Real.log (1 / ε) + C_star * ε := by
  have hK_sub_X : univ.pi K ⊆ univ.pi X := Set.pi_mono fun i _ ↦ hKX i
  have hc_cont : ContinuousOn c (univ.pi K) := (hc.continuousOn).mono hK_sub_X
  obtain ⟨δ₀, L, hδ₀, _, hLip⟩ :=
    exists_dist_le_mul_of_locallyLipschitzOn_of_isCompact (isCompact_univ_pi hK) hK_sub_X hc
  obtain ⟨i₀, _, hi₀_sup⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty d
  choose C hC_nonneg hpart using fun i : Fin m ↦
    exists_partition_submanifold_entropy_le (hX i) (hK i) (hKX i) (hμK i)
  obtain ⟨γ₀, hγ₀, _, hint_γ₀, hmin_γ₀⟩ := exists_isMinOn_motZero_of_continuousOn hK hμK hc_cont
  let ε₀ : ℝ := min δ₀ 1
  let C_star : ℝ := (L : ℝ) + ∑ j ∈ Finset.univ.erase i₀, C j
  have hC_star_nonneg : 0 ≤ C_star :=
    add_nonneg L.coe_nonneg (Finset.sum_nonneg fun j _ ↦ hC_nonneg j)
  refine ⟨ε₀, C_star, lt_min hδ₀ zero_lt_one, hC_star_nonneg, fun ε hε ↦ ?_⟩
  have hε1 : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε.1, hε.2.trans (min_le_right δ₀ 1)⟩
  have hεδ₀ : ε ∈ Ioc (0 : ℝ) δ₀ := ⟨hε.1, hε.2.trans (min_le_left δ₀ 1)⟩
  choose A hA_meas hA_disj hA_union hA_dist hA_summ hA_ent using fun i : Fin m ↦ hpart i ε hε1
  obtain ⟨_, hcost_diff⟩ := integrable_and_integral_blockApproxPlan_le
    hK hμK hc_cont hLip hγ₀ hint_γ₀ hA_meas hA_disj hA_union hεδ₀ hA_dist
  obtain ⟨hkl_ne_top, hkl_le⟩ :=
    klDiv_blockApproxPlan_le hγ₀ hA_meas hA_disj hA_union i₀ (fun j _ ↦ hA_summ j)
  have hsum_d :
      (∑ j ∈ Finset.univ.erase i₀, (d j : ℝ)) =
        (∑ i : Fin m, (d i : ℝ)) - ((Finset.univ.sup d : ℕ) : ℝ) := by
    have h1 := Finset.add_sum_erase Finset.univ (fun i : Fin m ↦ (d i : ℝ)) (Finset.mem_univ i₀)
    rw [← hi₀_sup] at h1; linarith
  have hkl_bound :
      (InformationTheory.klDiv (blockApproxPlan γ₀ μ A) (Measure.pi μ)).toReal ≤
        ((∑ i : Fin m, (d i : ℝ)) - ((Finset.univ.sup d : ℕ) : ℝ)) * Real.log (1 / ε) +
          ∑ j ∈ Finset.univ.erase i₀, C j :=
    hkl_le.trans ((Finset.sum_le_sum fun j _ ↦ hA_ent j).trans_eq
      (by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum_d]))
  calc
    motEps c ε μ ≤ ∫ x, c x ∂blockApproxPlan γ₀ μ A +
        ε * (InformationTheory.klDiv (blockApproxPlan γ₀ μ A) (Measure.pi μ)).toReal :=
      motEps_le_of_isMultiCoupling_of_continuousOn hK hμK hc_cont hε.1.le
        (isMultiCoupling_blockApproxPlan hγ₀ hA_meas hA_disj hA_union) hkl_ne_top
    _ ≤ (∫ x, c x ∂γ₀ + (L : ℝ) * ε) +
          ε * (((∑ i : Fin m, (d i : ℝ)) - ((Finset.univ.sup d : ℕ) : ℝ)) * Real.log (1 / ε) +
            ∑ j ∈ Finset.univ.erase i₀, C j) :=
        add_le_add hcost_diff (mul_le_mul_of_nonneg_left hkl_bound hε.1.le)
    _ = motZero c μ +
          ((∑ i : Fin m, (d i : ℝ)) - ((Finset.univ.sup d : ℕ) : ℝ)) *
            ε * Real.log (1 / ε) + C_star * ε := by rw [hmin_γ₀]; dsimp [C_star]; ring

/-- **Theorem 3.2** (`\label{value_general_upper_bound}`): for probability measures `μ_i`
compactly supported on Lipschitz submanifolds `X_i ⊆ ℝ^N` of dimensions `d_i` and a cost `c`
locally Lipschitz on `∏_i X_i`,
`MOT_ε ≤ MOT_0 + (∑_{i=1}^m d_i - max_j d_j) ε log(1/ε) + C_* ε`
for all sufficiently small `ε > 0`. -/
theorem value_general_upper_bound {m N : ℕ} (hm : 2 ≤ m)
    [MeasurableSpace (EuclideanSpace ℝ (Fin N))] [BorelSpace (EuclideanSpace ℝ (Fin N))]
    {X : Fin m → Set (EuclideanSpace ℝ (Fin N))} {d : Fin m → ℕ}
    (hX : ∀ i, IsLipschitzSubmanifold (d i) (X i))
    {K : Fin m → Set (EuclideanSpace ℝ (Fin N))} (hK : ∀ i, IsCompact (K i))
    (hKX : ∀ i, K i ⊆ X i)
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin N))} [∀ i, IsProbabilityMeasure (μ i)]
    (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ}
    (hc : LocallyLipschitzOn (Set.univ.pi X) c) :
    ∃ (ε₀ C_star : ℝ), 0 < ε₀ ∧ 0 ≤ C_star ∧
      ∀ ε ∈ Ioc (0 : ℝ) ε₀,
        motEps c ε μ ≤ motZero c μ +
          ((∑ i : Fin m, (d i : ℝ)) - ((Finset.univ.sup d : ℕ) : ℝ)) *
            ε * Real.log (1 / ε) + C_star * ε := by
  have : NeZero m := ⟨by omega⟩
  exact motEps_le_motZero_add_dim_bound hX hK hKX hμK hc

/-- **Remark 3.3** (bounded metric spaces): for compactly supported probability measures `μ_i`
on bounded separable metric spaces `X_i` with bounded-above Rényi entropy ratios near `0⁺` and `c`
locally Lipschitz on `∏_i K_i`, for every `η > 0`, eventually as `ε → 0⁺`,
`MOT_ε ≤ MOT_0 + (∑_i \overline{\dim}_R(μ_i) - \max_j \overline{\dim}_R(μ_j) + η) ε log(1/ε)`. -/
theorem value_general_upper_bound_renyi {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)]
    [∀ i, SecondCountableTopology (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i))
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hμK : ∀ i, μ i (K i)ᶜ = 0)
    (hbdd : ∀ i, IsBoundedUnder (· ≤ ·) (nhdsWithin 0 (Ioi 0))
      (fun δ ↦ renyiPartitionEntropy δ (μ i) / Real.log (1 / δ)))
    {c : (∀ i, X i) → ℝ} (hc : LocallyLipschitzOn (Set.univ.pi K) c)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
      motEps c ε μ ≤ motZero c μ +
        ((∑ i : Fin m, upperRenyiDim (μ i)) -
          Finset.univ.sup' Finset.univ_nonempty (fun i ↦ upperRenyiDim (μ i)) + η) *
          ε * Real.log (1 / ε) := by
  have hc_cont : ContinuousOn c (univ.pi K) := hc.continuousOn
  obtain ⟨δ₀, L, hδ₀, _, hLip⟩ :=
    exists_dist_le_mul_of_locallyLipschitzOn_of_isCompact (isCompact_univ_pi hK) subset_rfl hc
  obtain ⟨i₀, _, hi₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun i ↦ upperRenyiDim (μ i)) Finset.univ_nonempty
  have hsup_eq :
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ upperRenyiDim (μ i)) =
        upperRenyiDim (μ i₀) :=
    le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ hi₀_max i (Finset.mem_univ i))
      (Finset.le_sup' (fun i ↦ upperRenyiDim (μ i)) (Finset.mem_univ i₀))
  have hsum_dim :
      (∑ j ∈ Finset.univ.erase i₀, upperRenyiDim (μ j)) =
        (∑ i : Fin m, upperRenyiDim (μ i)) -
          Finset.univ.sup' Finset.univ_nonempty (fun i ↦ upperRenyiDim (μ i)) := by
    have h1 := Finset.add_sum_erase Finset.univ (fun i : Fin m ↦ upperRenyiDim (μ i))
      (Finset.mem_univ i₀)
    rw [hsup_eq]; linarith
  let η₁ : ℝ := η / (2 * (m : ℝ))
  have hη₁ : 0 < η₁ := div_pos hη (mul_pos two_pos (Nat.cast_pos.mpr (NeZero.pos m)))
  have h_ev_all :
      ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
        ∀ j ∈ Finset.univ.erase i₀,
          renyiPartitionEntropy ε (μ j) / Real.log (1 / ε) ≤ upperRenyiDim (μ j) + η₁ :=
    (Filter.eventually_all_finset (Finset.univ.erase i₀)).mpr fun j _ ↦ by
      filter_upwards [eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hη₁) (hbdd j)] with ε hε
      exact hε.le
  have hlog_top : Tendsto (fun ε : ℝ ↦ Real.log (1 / ε)) (nhdsWithin 0 (Ioi 0)) atTop := by
    simpa only [one_div, Function.comp_def] using
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have h_ev_small : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ε ∈ Ioo (0 : ℝ) (min δ₀ (1 / 2)) :=
    inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds (lt_min hδ₀ (by norm_num)))
  have h_ev_const :
      ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ((L : ℝ) + 1) / Real.log (1 / ε) ≤ η / 2 :=
    (tendsto_const_nhds.div_atTop hlog_top).eventually (Iic_mem_nhds (half_pos hη))
  filter_upwards [h_ev_all, h_ev_small, h_ev_const] with ε h_ent h_small h_const
  have hε_pos : 0 < ε := h_small.1
  have hε0 : 0 ≤ ε := hε_pos.le
  have h1ε : 1 < 1 / ε := by
    rw [one_div]
    exact (one_lt_inv₀ hε_pos).mpr
      (lt_of_le_of_lt (h_small.2.le.trans (min_le_right _ _)) (by norm_num))
  have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos h1ε
  have hcard : ((Finset.univ.erase i₀).card : ℝ) ≤ m :=
    Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))
  have hcard_le : ((Finset.univ.erase i₀).card : ℝ) * η₁ ≤ η / 2 :=
    (mul_le_mul_of_nonneg_right hcard hη₁.le).trans_eq
      (by dsimp [η₁]; field_simp [Nat.cast_ne_zero.mpr (NeZero.ne m)])
  have hent_sum :
      (∑ j ∈ Finset.univ.erase i₀, renyiPartitionEntropy ε (μ j)) ≤
        ((∑ j ∈ Finset.univ.erase i₀, upperRenyiDim (μ j)) + η / 2) * Real.log (1 / ε) := by
    calc
      (∑ j ∈ Finset.univ.erase i₀, renyiPartitionEntropy ε (μ j))
        ≤ ∑ j ∈ Finset.univ.erase i₀, (upperRenyiDim (μ j) + η₁) * Real.log (1 / ε) :=
          Finset.sum_le_sum fun j hj ↦ (div_le_iff₀ hlog_pos).mp (h_ent j hj)
      _ = ((∑ j ∈ Finset.univ.erase i₀, upperRenyiDim (μ j)) +
            ((Finset.univ.erase i₀).card : ℝ) * η₁) * Real.log (1 / ε) := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((∑ j ∈ Finset.univ.erase i₀, upperRenyiDim (μ j)) + η / 2) * Real.log (1 / ε) := by
          gcongr
  have hlin_bound : ((L : ℝ) + 1) * ε ≤ (η / 2) * ε * Real.log (1 / ε) :=
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ hlog_pos).mp h_const) hε0).trans_eq (by ring)
  calc
    motEps c ε μ ≤ motZero c μ + ((L : ℝ) + 1) * ε +
        ε * ∑ j ∈ Finset.univ.erase i₀, renyiPartitionEntropy ε (μ j) :=
      motEps_le_motZero_add_renyi_pointwise hK hμK hc_cont hLip i₀
        ⟨hε_pos, h_small.2.le.trans (min_le_left _ _)⟩
    _ ≤ motZero c μ + (η / 2) * ε * Real.log (1 / ε) +
          ε * (((∑ j ∈ Finset.univ.erase i₀, upperRenyiDim (μ j)) + η / 2) *
            Real.log (1 / ε)) :=
        add_le_add (add_le_add_right hlin_bound (motZero c μ))
          (mul_le_mul_of_nonneg_left hent_sum hε0)
    _ = motZero c μ +
        ((∑ i : Fin m, upperRenyiDim (μ i)) -
          Finset.univ.sup' Finset.univ_nonempty (fun i ↦ upperRenyiDim (μ i)) + η) *
          ε * Real.log (1 / ε) := by rw [← hsum_dim]; ring

/-- **Entropic convergence limit** (eq. 367): for compactly supported probability measures `μ_i`
on separable Borel metric spaces and a cost `c` continuous on `Set.univ.pi K`,
`lim_{ε → 0⁺} MOT_ε = MOT_0`. -/
theorem tendsto_motEps_zero {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, SecondCountableTopology (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i))
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K)) :
    Tendsto (fun ε ↦ motEps c ε μ) (nhdsWithin 0 (Ioi 0)) (𝓝 (motZero c μ)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  have huc : UniformContinuousOn c (univ.pi K) :=
    (isCompact_univ_pi hK).uniformContinuousOn_of_continuous hc
  obtain ⟨δ₁, hδ₁, huc_δ⟩ := Metric.uniformContinuousOn_iff.1 huc (η / 2) (half_pos hη)
  let δ : ℝ := δ₁ / 2
  have hδ : 0 < δ := half_pos hδ₁
  obtain ⟨γ₀, hγ₀, _, hint_γ₀, hmin_γ₀⟩ := exists_isMinOn_motZero_of_continuousOn hK hμK hc
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  choose A hA_meas hA_disj hA_union hA_dist hA_summ hA_ent using fun i : Fin m ↦
    exists_partition_le_renyiPartitionEntropy (hK i) (hμK i) hδ (by positivity : (0 : ℝ) < 1 / m)
  have hγ_δ_coup := isMultiCoupling_blockApproxPlan hγ₀ hA_meas hA_disj hA_union
  have hκ_coup := isCoupling_blockApproxCoupling hγ₀ hA_meas hA_disj hA_union
  let γ_δ := blockApproxPlan γ₀ μ A
  let κ_δ := blockApproxCoupling γ₀ μ A
  have : IsProbabilityMeasure γ₀ := hγ₀.isProbabilityMeasure 0
  have : IsProbabilityMeasure γ_δ := hγ_δ_coup.isProbabilityMeasure 0
  have : IsProbabilityMeasure κ_δ := ⟨by
    have h1 : κ_δ univ = (κ_δ.map Prod.fst) univ := by
      rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
    rw [h1, ← Measure.fst, hκ_coup.fst_eq, measure_univ]⟩
  have hint_γ_δ : Integrable c γ_δ :=
    integrable_of_continuousOn_support hK hμK hc hγ_δ_coup
  obtain ⟨c_ext, M, -, hc_ext, -, -, hceq⟩ :=
    exists_continuous_nonneg_extension_of_continuousOn hK hc
  let c₀ : (∀ i, X i) → ℝ := fun x ↦ c_ext x - M
  have hc₀_cont : Continuous c₀ := hc_ext.sub continuous_const
  have hc₀_eq : ∀ x ∈ univ.pi K, c₀ x = c x := fun x hx ↦ by dsimp [c₀]; rw [hceq x hx]; ring
  have hae_mem := ae_mem_pi_of_blockApproxCoupling hγ₀ hA_meas hA_disj hA_union
    (fun i ↦ (hK i).isClosed.measurableSet) hμK
  have hγ_δ_K : γ_δ (univ.pi K)ᶜ = 0 :=
    measure_compl_univ_pi_eq_zero_of_isMultiCoupling hγ_δ_coup (fun i ↦ (hK i).measurableSet) hμK
  have hγ₀_K : γ₀ (univ.pi K)ᶜ = 0 :=
    measure_compl_univ_pi_eq_zero_of_isMultiCoupling hγ₀ (fun i ↦ (hK i).measurableSet) hμK
  have hint_c₀_δ : Integrable c₀ γ_δ := hint_γ_δ.congr ((ae_iff.2 hγ_δ_K).mono fun x hx ↦
    (hc₀_eq x hx).symm)
  have hint_c₀_0 : Integrable c₀ γ₀ := hint_γ₀.congr ((ae_iff.2 hγ₀_K).mono fun x hx ↦
    (hc₀_eq x hx).symm)
  have hint_c2 : Integrable (fun p : (∀ i, X i) × (∀ i, X i) ↦ c p.2) κ_δ := by
    have h1 : Integrable c₀ (κ_δ.map Prod.snd) := by
      rw [← Measure.snd, hκ_coup.snd_eq]; exact hint_c₀_δ
    exact ((integrable_map_measure h1.aestronglyMeasurable measurable_snd.aemeasurable).1 h1).congr
      (hae_mem.mono fun p hp ↦ hc₀_eq p.2 hp.2)
  have hint_c1 : Integrable (fun p : (∀ i, X i) × (∀ i, X i) ↦ c p.1) κ_δ := by
    have h1 : Integrable c₀ (κ_δ.map Prod.fst) := by
      rw [← Measure.fst, hκ_coup.fst_eq]; exact hint_c₀_0
    exact ((integrable_map_measure h1.aestronglyMeasurable measurable_fst.aemeasurable).1 h1).congr
      (hae_mem.mono fun p hp ↦ hc₀_eq p.1 hp.1)
  have hae_dist := ae_dist_le_of_blockApproxCoupling hγ₀ hA_meas hA_disj hA_union hδ.le hA_dist
  have hae_bound : ∀ᵐ p ∂κ_δ, c p.2 - c p.1 ≤ η / 2 := by
    filter_upwards [hae_mem, hae_dist] with p hp_mem hp_dist
    have hlt : dist p.2 p.1 < δ₁ := by rw [dist_comm]; exact hp_dist.trans_lt (half_lt_self hδ₁)
    exact (Real.sub_le_dist _ _).trans (huc_δ p.2 hp_mem.2 p.1 hp_mem.1 hlt).le
  have hint_eq2 : ∫ x, c x ∂γ_δ = ∫ p, c p.2 ∂κ_δ := by
    rw [integral_congr_ae ((ae_iff.2 hγ_δ_K).mono fun x hx ↦ (hc₀_eq x hx).symm),
      integral_congr_ae (hae_mem.mono fun p hp ↦ (hc₀_eq p.2 hp.2).symm)]
    change ∫ x, c₀ x ∂blockApproxPlan γ₀ μ A = ∫ p, c₀ p.2 ∂blockApproxCoupling γ₀ μ A
    nth_rw 1 [← hκ_coup.snd_eq]
    rw [Measure.snd, integral_map measurable_snd.aemeasurable hc₀_cont.aestronglyMeasurable]
  have hint_eq1 : ∫ x, c x ∂γ₀ = ∫ p, c p.1 ∂κ_δ := by
    rw [integral_congr_ae ((ae_iff.2 hγ₀_K).mono fun x hx ↦ (hc₀_eq x hx).symm),
      integral_congr_ae (hae_mem.mono fun p hp ↦ (hc₀_eq p.1 hp.1).symm)]
    change ∫ x, c₀ x ∂γ₀ = ∫ p, c₀ p.1 ∂blockApproxCoupling γ₀ μ A
    nth_rw 1 [← hκ_coup.fst_eq]
    rw [Measure.fst, integral_map measurable_fst.aemeasurable hc₀_cont.aestronglyMeasurable]
  have hcost_diff : ∫ x, c x ∂γ_δ ≤ motZero c μ + η / 2 := by
    have hsub : ∫ p, (c p.2 - c p.1) ∂κ_δ ≤ η / 2 :=
      (integral_mono_ae (hint_c2.sub hint_c1) (integrable_const _) hae_bound).trans_eq (by simp)
    rw [integral_sub hint_c2 hint_c1] at hsub
    linarith [hmin_γ₀]
  let i₀ : Fin m := ⟨0, NeZero.pos m⟩
  obtain ⟨hkl_ne_top, hkl_le⟩ :=
    klDiv_blockApproxPlan_le hγ₀ hA_meas hA_disj hA_union i₀ (fun j _ ↦ hA_summ j)
  let K_η : ℝ := (InformationTheory.klDiv γ_δ (Measure.pi μ)).toReal
  have hK_nn : 0 ≤ K_η := ENNReal.toReal_nonneg
  let ρ : ℝ := (η / 2) / (K_η + 1)
  have hρ : 0 < ρ := div_pos (half_pos hη) (by positivity)
  refine ⟨ρ, hρ, fun {ε} hε_mem hε_dist ↦ ?_⟩
  have hε_pos : 0 < ε := hε_mem
  have hε_lt : ε < ρ := by simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_dist
  have hlo : motZero c μ ≤ motEps c ε μ := motZero_le_motEps_of_continuousOn hK hμK hc hε_pos.le
  have hhi : motEps c ε μ ≤ motZero c μ + η / 2 + ε * K_η := by
    have h1 := motEps_le_of_isMultiCoupling_of_continuousOn hK hμK hc hε_pos.le hγ_δ_coup hkl_ne_top
    linarith
  have hεK : ε * K_η < η / 2 := by
    have hlt1 : ε * (K_η + 1) < ρ * (K_η + 1) := mul_lt_mul_of_pos_right hε_lt (by positivity)
    have hmul : ρ * (K_η + 1) = η / 2 := div_mul_cancel₀ (η / 2) (by positivity)
    linarith [show ε * K_η < ε * (K_η + 1) by linarith]
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hlo)]
  linarith

end UpperBounds

end Papers.arxiv_2307_03023
