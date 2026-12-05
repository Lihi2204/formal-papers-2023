module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Nenna, Paul Pegon, "Convergence rate
   of entropy-regularized multi-marginal optimal transport costs", arXiv:2307.03023v1,
   https://arxiv.org/abs/2307.03023, DOI: https://doi.org/10.4153/s0008414x24000257. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03023.ConvexAlexandrov
public import Papers.arxiv_2307_03023.HausdorffSubmanifold
public import Papers.arxiv_2307_03023.LipschitzUpperBound
public import Papers.arxiv_2307_03023.SemiConcavePotentials

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Order.LocalExtr
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Convex.Differentiability

/-!
# Refined Entropic Upper Bound for $C^2$ and Locally Semiconcave Costs

This module formalizes Theorem 3.7 (`\label{upper_bound_refined}`, `upper_bound_refined` and
`upper_bound_refined_of_semiconcave`) of Section 3.2 of Nenna and Pegon (2024), *Convergence rate
of entropy-regularized multi-marginal optimal transport costs*: for $C^2$ submanifolds
$X_i \subseteq \mathbb{R}^N$ of dimensions $d_i$, probability measures
$\mu_i \in L^\infty(\mathcal{H}^{d_i}_{X_i})$ compactly supported in $X_i$, and a cost $c$ that
is $C^2$ (or locally semiconcave, chart-differentiable, and locally Lipschitz) on
$\prod_{i=1}^m X_i$, there exist $\varepsilon_0 > 0$ and $C_* \ge 0$ such that for every
$\varepsilon \in (0, \varepsilon_0]$,
$$\mathrm{MOT}_\varepsilon \le \mathrm{MOT}_0 +
  \frac{1}{2}\Bigl(\sum_{i=1}^m d_i - \max_{1 \le i \le m} d_i\Bigr)\varepsilon\log(1/\varepsilon)
  + C_* \varepsilon.$$

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2307_03023

/-! ### Compact Neighborhood Enlargement on $C^2$ Submanifolds -/

section CompactEnlargement

private lemma nonempty_of_isProbabilityMeasure_compl_null {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {K : Set α} (hμK : μ Kᶜ = 0) :
    K.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have h1 : μ univ = 1 := measure_univ
  rw [← compl_empty, ← h, hμK] at h1
  exact zero_ne_one h1

private lemma exists_compact_nhds_submanifold {N d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin N))} (hX : IsC2Submanifold d X)
    {K₀ : Set (EuclideanSpace ℝ (Fin N))} (hK₀ : IsCompact K₀) (hK₀X : K₀ ⊆ X) :
    ∃ U_amb K : Set (EuclideanSpace ℝ (Fin N)),
      IsOpen U_amb ∧ IsCompact K ∧ K₀ ⊆ U_amb ∧ U_amb ∩ X ⊆ K ∧ K ⊆ X := by
  classical
  have hchart : ∀ z : EuclideanSpace ℝ (Fin N),
      ∃ (W : Set (EuclideanSpace ℝ (Fin N))) (K_z : Set (EuclideanSpace ℝ (Fin N))),
        IsOpen W ∧ (z ∈ K₀ → z ∈ W) ∧ IsCompact K_z ∧ (z ∈ K₀ → W ∩ X ⊆ K_z) ∧ K_z ⊆ X := by
    intro z
    by_cases hz : z ∈ K₀
    · obtain ⟨W, R, ψ, ψ_inv, _, _, hW_open, hzW, hR, _, hψ_inv_c2, hmaps_to, _, hmaps_cl,
        hleft, _, _, _⟩ := hX.exists_convex_bilipschitz_chart (hK₀X hz)
      have hcb : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ⊆ Metric.ball 0 (2 * R) :=
        Metric.closedBall_subset_ball (by linarith)
      have hK_z : IsCompact (ψ_inv '' Metric.closedBall 0 R) :=
        (isCompact_closedBall 0 R).image_of_continuousOn (hψ_inv_c2.continuousOn.mono hcb)
      refine ⟨W, ψ_inv '' Metric.closedBall 0 R, hW_open, fun _ ↦ hzW, hK_z, fun _ x hx ↦ ?_,
        fun y ⟨u, hu, hy⟩ ↦ hy ▸ hmaps_cl hu⟩
      exact ⟨ψ x, Metric.ball_subset_closedBall (hmaps_to hx), hleft hx⟩
    · exact ⟨∅, ∅, isOpen_empty, fun h ↦ absurd h hz, isCompact_empty,
        fun h ↦ absurd h hz, empty_subset _⟩
  choose W_z K_z hW_open hzW hK_z hWXK hKX using hchart
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ :=
    hK₀.elim_finite_subcover_image (fun z _ ↦ hW_open z)
      (fun z hz ↦ mem_iUnion₂.mpr ⟨z, hz, hzW z hz⟩)
  let s_fin : Finset (EuclideanSpace ℝ (Fin N)) := hs_fin.toFinset
  refine ⟨⋃ z ∈ s_fin, W_z z, ⋃ z ∈ s_fin, K_z z,
    isOpen_biUnion fun z _ ↦ hW_open z,
    s_fin.isCompact_biUnion fun z _ ↦ hK_z z, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, hzs, hxz⟩ := mem_iUnion₂.mp (hs_cov hx)
    exact mem_iUnion₂.mpr ⟨z, hs_fin.mem_toFinset.mpr hzs, hxz⟩
  · rintro x ⟨hxU, hxX⟩
    obtain ⟨z, hzs, hxz⟩ := mem_iUnion₂.mp hxU
    have hzK₀ : z ∈ K₀ := hs_sub (hs_fin.mem_toFinset.mp hzs)
    exact mem_iUnion₂.mpr ⟨z, hzs, hWXK z hzK₀ ⟨hxz, hxX⟩⟩
  · intro x hx
    obtain ⟨z, _, hxz⟩ := mem_iUnion₂.mp hx
    exact hKX z hxz

end CompactEnlargement

/-! ### Taylor Supremum Measurability and Pushforward Integrability -/

section TaylorSupMeasurability

private noncomputable def taylorSup {d' : ℕ} (f : EuclideanSpace ℝ (Fin d') → ℝ) (R r : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin d')) : ℝ :=
  ⨆ y ∈ Metric.ball y₀ r ∩ Metric.ball 0 R, |f y - (f y₀ + ⟪gradient f y₀, y - y₀⟫_ℝ)|

private lemma ciSup_mem_nonneg' {α : Type*} {s : Set α} {φ : α → ℝ} (hφ : ∀ y ∈ s, 0 ≤ φ y) :
    0 ≤ ⨆ y ∈ s, φ y := by
  by_cases hs : s.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hs
    by_cases hbdd : BddAbove (Set.range fun y ↦ ⨆ (_ : y ∈ s), φ y)
    · have h1 : φ y₀ = ⨆ (_ : y₀ ∈ s), φ y₀ := by simp [hy₀]
      exact (hφ y₀ hy₀).trans (h1 ▸ le_ciSup hbdd y₀)
    · rw [Real.iSup_of_not_bddAbove hbdd]
  · rw [Set.not_nonempty_iff_eq_empty] at hs
    simp [hs]

private lemma ciSup_mem_le' {α : Type*} {s : Set α} {φ : α → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hφ : ∀ y ∈ s, φ y ≤ M) :
    ⨆ y ∈ s, φ y ≤ M := by
  by_cases hα : Nonempty α
  · refine ciSup_le fun y ↦ ?_
    by_cases hy : y ∈ s
    · simpa [hy] using hφ y hy
    · simp [hy, hM]
  · have : IsEmpty α := not_nonempty_iff.1 hα
    simp [hM]

private lemma le_ciSup_mem' {α : Type*} {s : Set α} {φ : α → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hφ : ∀ y ∈ s, φ y ≤ M) {y₀ : α} (hy₀ : y₀ ∈ s) :
    φ y₀ ≤ ⨆ y ∈ s, φ y := by
  have hbdd : BddAbove (Set.range fun y ↦ ⨆ (_ : y ∈ s), φ y) := by
    refine ⟨M, Set.forall_mem_range.2 fun y ↦ ?_⟩
    by_cases hy : y ∈ s
    · simpa [hy] using hφ y hy
    · simp [hy, hM]
  have h1 : φ y₀ = ⨆ (_ : y₀ ∈ s), φ y₀ := by simp [hy₀]
  rw [h1]
  exact le_ciSup hbdd y₀

private lemma taylorSup_nonneg {d' : ℕ} (f : EuclideanSpace ℝ (Fin d') → ℝ) (R r : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin d')) :
    0 ≤ taylorSup f R r y₀ :=
  ciSup_mem_nonneg' fun _ _ ↦ abs_nonneg _

private lemma le_taylorSup_of_mem {d' : ℕ} {f : EuclideanSpace ℝ (Fin d') → ℝ}
    {R r : ℝ} {L : ℝ≥0} (hr : 0 < r)
    (hlip : LipschitzOnWith L f (Metric.ball 0 R))
    {y₀ y : EuclideanSpace ℝ (Fin d')} (hy₀ : y₀ ∈ Metric.ball 0 R)
    (hy : y ∈ Metric.ball y₀ r ∩ Metric.ball 0 R) :
    |f y - (f y₀ + ⟪gradient f y₀, y - y₀⟫_ℝ)| ≤ taylorSup f R r y₀ := by
  let M : ℝ := ((L : ℝ) + ‖gradient f y₀‖) * r
  have hM : 0 ≤ M := by positivity
  refine le_ciSup_mem' hM (φ := fun w ↦ |f w - (f y₀ + ⟪gradient f y₀, w - y₀⟫_ℝ)|)
    (fun w hw ↦ ?_) hy
  have hlip_w : |f w - f y₀| ≤ (L : ℝ) * ‖w - y₀‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hlip.dist_le_mul w hw.2 y₀ hy₀
  have hwr : ‖w - y₀‖ ≤ r := (Metric.mem_ball.1 hw.1).le
  calc |f w - (f y₀ + ⟪gradient f y₀, w - y₀⟫_ℝ)|
      = |(f w - f y₀) - ⟪gradient f y₀, w - y₀⟫_ℝ| := by ring_nf
    _ ≤ |f w - f y₀| + |⟪gradient f y₀, w - y₀⟫_ℝ| := abs_sub _ _
    _ ≤ (L : ℝ) * ‖w - y₀‖ + ‖gradient f y₀‖ * ‖w - y₀‖ :=
        add_le_add hlip_w (abs_real_inner_le_norm _ _)
    _ = ((L : ℝ) + ‖gradient f y₀‖) * ‖w - y₀‖ := by ring
    _ ≤ M := mul_le_mul_of_nonneg_left hwr (by positivity)

private lemma exists_measurable_taylorSup {d' : ℕ} {f : EuclideanSpace ℝ (Fin d') → ℝ}
    {R r : ℝ} {L : ℝ≥0} (hr : 0 < r)
    (hlip : LipschitzOnWith L f (Metric.ball 0 R)) :
    ∃ Φ₀ : EuclideanSpace ℝ (Fin d') → ℝ,
      Measurable Φ₀ ∧
      (∀ x, 0 ≤ Φ₀ x) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d')) R, taylorSup f R r x = Φ₀ x) ∧
      IntegrableOn Φ₀ (Metric.ball (0 : EuclideanSpace ℝ (Fin d')) R) volume := by
  classical
  set Ω : Set (EuclideanSpace ℝ (Fin d')) := Metric.ball 0 R
  have hf_cont : ContinuousOn f Ω := hlip.continuousOn
  let f₀ : EuclideanSpace ℝ (Fin d') → ℝ := Ω.indicator f
  have hf₀_meas : Measurable f₀ := by
    refine measurable_of_isOpen fun U hU ↦ ?_
    have hpre : f₀ ⁻¹' U = (Ω ∩ {x | x ∈ Ω ∧ f x ∈ U}) ∪ (Ωᶜ ∩ {x | (0 : ℝ) ∈ U}) := by
      ext x; by_cases hx : x ∈ Ω <;> simp [f₀, hx]
    rw [hpre]
    have hopen1 : IsOpen (Ω ∩ {x | x ∈ Ω ∧ f x ∈ U}) := by
      have hsub : Ω ∩ {x | x ∈ Ω ∧ f x ∈ U} = Subtype.val '' {x : Ω | f x ∈ U} := by
        ext x; simp [and_comm]
      rw [hsub]
      exact Metric.isOpen_ball.isOpenMap_subtype_val _ (hU.preimage hf_cont.domRestrict)
    refine MeasurableSet.union hopen1.measurableSet ?_
    by_cases h0 : (0 : ℝ) ∈ U
    · simp [h0, Ω, measurableSet_ball]
    · simp [h0]
  obtain ⟨D, hD_count, hD_dense⟩ :=
    TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin d'))
  have : Countable D := hD_count.to_subtype
  have : Nonempty D := hD_dense.nonempty.to_subtype
  let ψ₀ : EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d') → ℝ :=
    fun y x ↦ |f₀ y - (f₀ x + ⟪gradient f₀ x, y - x⟫_ℝ)|
  have hψ₀_meas : ∀ y : EuclideanSpace ℝ (Fin d'), Measurable (ψ₀ y) := fun y ↦ by
    have hgrad_meas : Measurable (gradient f₀) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d'))).symm.continuous.measurable.comp
        (measurable_fderiv ℝ f₀)
    have hpair_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d') ↦
        ⟪gradient f₀ x, y - x⟫_ℝ) :=
      continuous_inner.measurable.comp (hgrad_meas.prodMk (measurable_const.sub measurable_id))
    exact (measurable_const.sub (hf₀_meas.add hpair_meas)).norm
  let termD : D → EuclideanSpace ℝ (Fin d') → ℝ :=
    fun y x ↦ if (y : EuclideanSpace ℝ (Fin d')) ∈ Ω then
      (Metric.ball (y : EuclideanSpace ℝ (Fin d')) r ∩ Ω).indicator (ψ₀ y) x else 0
  let Φ₀ : EuclideanSpace ℝ (Fin d') → ℝ := fun x ↦ ⨆ y : D, termD y x
  have hΦ₀_meas : Measurable Φ₀ := by
    refine Measurable.iSup fun y ↦ ?_
    dsimp [termD]
    split_ifs with hyΩ
    · exact (hψ₀_meas y).indicator (measurableSet_ball.inter measurableSet_ball)
    · exact measurable_const
  have htermD_nn : ∀ (x : EuclideanSpace ℝ (Fin d')) (y : D), 0 ≤ termD y x := fun x y ↦ by
    dsimp [termD]
    split_ifs
    · exact indicator_nonneg (fun _ _ ↦ abs_nonneg _) _
    · exact le_rfl
  have hΦ₀_nn : ∀ x, 0 ≤ Φ₀ x := fun x ↦ Real.iSup_nonneg (htermD_nn x)
  have hΦ_eq : ∀ x ∈ Ω, taylorSup f R r x = Φ₀ x := by
    intro x hx
    have hgrad_eq : gradient f₀ x = gradient f x := by
      have hev : f₀ =ᶠ[𝓝 x] f := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
        simp [f₀, show z ∈ Ω from hz]
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d'))).injective
      rw [toDual_gradient, toDual_gradient, hev.fderiv_eq]
    have hfx_eq : f₀ x = f x := by simp [f₀, hx]
    have hterm_eq : ∀ y ∈ Ω, ψ₀ y x = |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)| := fun y hy ↦ by
      dsimp [ψ₀]
      rw [show f₀ y = f y by simp [f₀, hy], hfx_eq, hgrad_eq]
    have hterm_bound : ∀ y ∈ Metric.ball x r ∩ Ω,
        |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)| ≤ ((L : ℝ) + ‖gradient f x‖) * r := fun y hy ↦ by
      have hy_lip : |f y - f x| ≤ (L : ℝ) * ‖y - x‖ := by
        simpa [Real.dist_eq, dist_eq_norm] using hlip.dist_le_mul y hy.2 x hx
      have hyx_r : ‖y - x‖ ≤ r := (Metric.mem_ball.1 hy.1).le
      calc |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)|
          = |(f y - f x) - ⟪gradient f x, y - x⟫_ℝ| := by ring_nf
        _ ≤ |f y - f x| + |⟪gradient f x, y - x⟫_ℝ| := abs_sub _ _
        _ ≤ (L : ℝ) * ‖y - x‖ + ‖gradient f x‖ * ‖y - x‖ :=
            add_le_add hy_lip (abs_real_inner_le_norm _ _)
        _ = ((L : ℝ) + ‖gradient f x‖) * ‖y - x‖ := by ring
        _ ≤ ((L : ℝ) + ‖gradient f x‖) * r := mul_le_mul_of_nonneg_left hyx_r (by positivity)
    have hball_symm : ∀ y ∈ Ω, x ∈ Metric.ball y r ∩ Ω → y ∈ Metric.ball x r ∩ Ω :=
      fun y hyΩ hy ↦ ⟨by rw [Metric.mem_ball, dist_comm]; exact Metric.mem_ball.1 hy.1, hyΩ⟩
    have hMx : 0 ≤ ((L : ℝ) + ‖gradient f x‖) * r := by positivity
    have hbdd_D : BddAbove (Set.range fun y : D ↦ termD y x) := by
      refine ⟨((L : ℝ) + ‖gradient f x‖) * r, Set.forall_mem_range.2 fun y ↦ ?_⟩
      dsimp [termD]
      split_ifs with hyΩ
      · by_cases hy : x ∈ Metric.ball (y : EuclideanSpace ℝ (Fin d')) r ∩ Ω
        · rw [indicator_of_mem hy, hterm_eq _ hyΩ]
          exact hterm_bound _ (hball_symm _ hyΩ hy)
        · rw [indicator_of_notMem hy]; exact hMx
      · exact hMx
    refine le_antisymm ?_ ?_
    · refine ciSup_mem_le' (Real.iSup_nonneg (htermD_nn x)) fun y hy ↦ ?_
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hy_open : IsOpen (Metric.ball x r ∩ Ω) := Metric.isOpen_ball.inter Metric.isOpen_ball
      have hcont_y : ContinuousWithinAt
          (fun z ↦ |f z - (f x + ⟪gradient f x, z - x⟫_ℝ)|) (Metric.ball x r ∩ Ω) y := by
        simp_rw [← Real.norm_eq_abs]
        refine ContinuousWithinAt.norm ((hf_cont.mono inter_subset_right y hy).sub ?_)
        have hlin : Continuous (fun z : EuclideanSpace ℝ (Fin d') ↦
            f x + ⟪gradient f x, z - x⟫_ℝ) := by fun_prop
        exact hlin.continuousWithinAt
      rw [Metric.continuousWithinAt_iff] at hcont_y
      obtain ⟨δ, hδ, hδ_bound⟩ := hcont_y ε hε
      obtain ⟨δ', hδ', hδ'_ball⟩ := Metric.isOpen_iff.1 hy_open y hy
      set ρ := min δ δ'
      have hρ : 0 < ρ := lt_min hδ hδ'
      obtain ⟨z, hz_ball, hz_D⟩ :=
        hD_dense.inter_open_nonempty (Metric.ball y ρ) Metric.isOpen_ball
          ⟨y, Metric.mem_ball_self hρ⟩
      have hz_mem : z ∈ Metric.ball x r ∩ Ω :=
        hδ'_ball (Metric.ball_subset_ball (min_le_right _ _) hz_ball)
      have hz_δ : dist z y < δ := (Metric.mem_ball.1 hz_ball).trans_le (min_le_left _ _)
      have hclose := hδ_bound hz_mem hz_δ
      rw [Real.dist_eq, abs_sub_lt_iff] at hclose
      have hx_in_z : x ∈ Metric.ball z r ∩ Ω :=
        ⟨by rw [Metric.mem_ball, dist_comm]; exact Metric.mem_ball.1 hz_mem.1, hx⟩
      have hle_sup : ψ₀ z x ≤ Φ₀ x := by
        have h1 : ψ₀ z x = termD ⟨z, hz_D⟩ x := by
          dsimp [termD]
          rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hz_mem.2 hnot), indicator_of_mem hx_in_z]
        rw [h1]
        exact le_ciSup hbdd_D ⟨z, hz_D⟩
      rw [hterm_eq z hz_mem.2] at hle_sup
      linarith
    · refine ciSup_le fun y ↦ ?_
      dsimp [termD]
      split_ifs with hyΩ
      · by_cases hy : x ∈ Metric.ball (y : EuclideanSpace ℝ (Fin d')) r ∩ Ω
        · rw [indicator_of_mem hy, hterm_eq _ hyΩ]
          exact le_ciSup_mem' hMx hterm_bound (hball_symm _ hyΩ hy)
        · rw [indicator_of_notMem hy]
          exact taylorSup_nonneg f R r x
      · exact taylorSup_nonneg f R r x
  have hΦ₀_int : IntegrableOn Φ₀ Ω volume := by
    refine Integrable.mono' (g := fun _ ↦ 2 * (L : ℝ) * r)
      (integrableOn_const measure_ball_lt_top.ne) hΦ₀_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_of_nonneg (hΦ₀_nn x), ← hΦ_eq x hx]
    have hgrad_le : ‖gradient f x‖ ≤ (L : ℝ) := by
      have h1 : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
        rw [← toDual_gradient]
        exact ((InnerProductSpace.toDual ℝ
          (EuclideanSpace ℝ (Fin d'))).norm_map (gradient f x)).symm
      rw [h1]
      exact norm_fderiv_le_of_lipschitzOn ℝ (Metric.isOpen_ball.mem_nhds hx) hlip
    refine ciSup_mem_le' (by positivity) fun y hy ↦ ?_
    have hy_lip : |f y - f x| ≤ (L : ℝ) * ‖y - x‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using hlip.dist_le_mul y hy.2 x hx
    have hyx_r : ‖y - x‖ ≤ r := (Metric.mem_ball.1 hy.1).le
    calc |f y - (f x + ⟪gradient f x, y - x⟫_ℝ)|
        = |(f y - f x) - ⟪gradient f x, y - x⟫_ℝ| := by ring_nf
      _ ≤ |f y - f x| + |⟪gradient f x, y - x⟫_ℝ| := abs_sub _ _
      _ ≤ (L : ℝ) * ‖y - x‖ + ‖gradient f x‖ * ‖y - x‖ :=
          add_le_add hy_lip (abs_real_inner_le_norm _ _)
      _ ≤ (L : ℝ) * r + (L : ℝ) * r := by
          gcongr
      _ = 2 * (L : ℝ) * r := by ring
  exact ⟨Φ₀, hΦ₀_meas, hΦ₀_nn, hΦ_eq, hΦ₀_int⟩

private lemma integrable_and_integral_indicator_taylorSup_le {N d' : ℕ}
    {X W : Set (EuclideanSpace ℝ (Fin N))}
    {μ : Measure (EuclideanSpace ℝ (Fin N))} (hμX : μ Xᶜ = 0) (hW : IsOpen W)
    {R r lam : ℝ} {Lf : ℝ≥0} (hR : 0 < R) (hr : 0 < r) (hlam : 0 ≤ lam)
    {ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d')}
    (hψ_cont : ContinuousOn ψ W)
    (hmaps : MapsTo ψ (W ∩ X) (Metric.ball 0 R))
    {C_push : ℝ≥0}
    (hle : ((μ.restrict W).map ψ : Measure (EuclideanSpace ℝ (Fin d'))) ≤
      (C_push : ℝ≥0∞) • volume.restrict (Metric.ball 0 R))
    {f : EuclideanSpace ℝ (Fin d') → ℝ}
    (hf_conc : IsLambdaConcaveOn lam (Metric.ball 0 R) f)
    (hf_lip : LipschitzOnWith Lf f (Metric.ball 0 R)) :
    Integrable (W.indicator (fun x ↦ taylorSup f R r (ψ x))) μ ∧
    ∫ x, W.indicator (fun x ↦ taylorSup f R r (ψ x)) x ∂μ ≤
      (C_push : ℝ) * (alexandrovIntegralConst d' * r ^ 2 * R ^ (d' - 1) *
        ((Lf : ℝ) + lam * (2 * R))) := by
  obtain ⟨Φ₀, hΦ₀_meas, hΦ₀_nn, hΦ₀_eq, hΦ₀_int⟩ :=
    exists_measurable_taylorSup hr hf_lip
  have hΦ₀_smul : Integrable Φ₀ ((C_push : ℝ≥0∞) • volume.restrict (Metric.ball 0 R)) :=
    hΦ₀_int.smul_measure ENNReal.coe_ne_top
  have hψ_aemeas : AEMeasurable ψ (μ.restrict W) := hψ_cont.aemeasurable hW.measurableSet
  have hΦ₀_map : Integrable Φ₀ ((μ.restrict W).map ψ) := hΦ₀_smul.mono_measure hle
  have hΦ₀_comp : Integrable (fun x ↦ Φ₀ (ψ x)) (μ.restrict W) :=
    (integrable_map_measure hΦ₀_meas.aestronglyMeasurable hψ_aemeas).1 hΦ₀_map
  have hae_eq : (fun x ↦ taylorSup f R r (ψ x)) =ᵐ[μ.restrict W] fun x ↦ Φ₀ (ψ x) := by
    have hae_W : ∀ᵐ x ∂μ.restrict W, x ∈ W := ae_restrict_mem hW.measurableSet
    have hae_X : ∀ᵐ x ∂μ.restrict W, x ∈ X := ae_restrict_of_ae (ae_iff.mpr hμX)
    filter_upwards [hae_W, hae_X] with x hxW hxX
    exact hΦ₀_eq (ψ x) (hmaps ⟨hxW, hxX⟩)
  have hcomp_int : IntegrableOn (fun x ↦ taylorSup f R r (ψ x)) W μ :=
    hΦ₀_comp.congr hae_eq.symm
  refine ⟨(integrable_indicator_iff hW.measurableSet).2 hcomp_int, ?_⟩
  have hint_eq1 : ∫ x, W.indicator (fun y ↦ taylorSup f R r (ψ y)) x ∂μ =
      ∫ x in W, Φ₀ (ψ x) ∂μ := by
    rw [integral_indicator hW.measurableSet]
    exact integral_congr_ae hae_eq
  have hint_eq2 : ∫ x in W, Φ₀ (ψ x) ∂μ = ∫ u, Φ₀ u ∂((μ.restrict W).map ψ) :=
    (integral_map hψ_aemeas hΦ₀_meas.aestronglyMeasurable).symm
  have hint_le_smul : ∫ u, Φ₀ u ∂((μ.restrict W).map ψ) ≤
      (C_push : ℝ) * ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d')) R, Φ₀ u ∂volume := by
    have h1 := integral_mono_measure hle (ae_of_all _ hΦ₀_nn) hΦ₀_smul
    rw [integral_smul_measure, smul_eq_mul, ENNReal.coe_toReal] at h1
    exact h1
  have hint_eq_alex :
      ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d')) R, Φ₀ u ∂volume =
        ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d')) R, taylorSup f R r u ∂volume :=
    setIntegral_congr_fun measurableSet_ball fun u hu ↦ (hΦ₀_eq u hu).symm
  rw [hint_eq1, hint_eq2]
  refine hint_le_smul.trans ?_
  rw [hint_eq_alex]
  exact mul_le_mul_of_nonneg_left
    (integral_alexandrov_taylor_ball_of_lipschitzOnWith hR hr hlam hf_conc hf_lip)
    C_push.coe_nonneg

end TaylorSupMeasurability

/-! ### Local Minimality and Pointwise Taylor Cancellation -/

section LocalMinTaylorBound

private lemma norm_sq_toTangentProd {m : ℕ} (d : Fin m → ℕ)
    (w : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) :
    ‖toTangentProd d w‖ ^ 2 = ∑ i : Fin m, ‖w i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hproj : ((toTangentProd d w).ofLp ⟨i, k⟩) =
      (tangentBlockProj d i (toTangentProd d w)).ofLp k := rfl
  rw [hproj, tangentBlockProj_toTangentProd]

private lemma ae_differentiableAt_comp_chart {N d' : ℕ}
    {X W : Set (EuclideanSpace ℝ (Fin N))}
    {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (hμ : MemLinftyHausdorff d' X μ) (hμX : μ Xᶜ = 0)
    (hW : IsOpen W) {R : ℝ} {Lψ_inv Lf : ℝ≥0}
    {ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d')}
    {ψ_inv : EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin N)}
    (hψ_c2 : ContDiffOn ℝ 2 ψ W)
    (hmaps : MapsTo ψ (W ∩ X) (Metric.ball 0 R))
    (hleft : LeftInvOn ψ_inv ψ (W ∩ X))
    (hψ_inv_lip : LipschitzOnWith Lψ_inv ψ_inv (Metric.closedBall 0 R))
    {f : EuclideanSpace ℝ (Fin d') → ℝ}
    (hf_lip : LipschitzOnWith Lf f (Metric.ball 0 R)) :
    ∀ᵐ x ∂μ, x ∈ W → DifferentiableAt ℝ f (ψ x) := by
  have hloc : LocallyLipschitzOn (Metric.ball (0 : EuclideanSpace ℝ (Fin d')) R) f :=
    fun u _ ↦ ⟨Lf, Metric.ball 0 R, self_mem_nhdsWithin, hf_lip⟩
  have hae_vol : ∀ᵐ u ∂(volume : Measure (EuclideanSpace ℝ (Fin d'))),
      u ∈ Metric.ball 0 R → DifferentiableAt ℝ f u :=
    hloc.ae_differentiableAt_of_mem Metric.isOpen_ball
  have hae_res : ∀ᵐ u ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d')) R)),
      DifferentiableAt ℝ f u := by
    filter_upwards [ae_restrict_of_ae hae_vol, ae_restrict_mem measurableSet_ball] with u hu1 hu2
    exact hu1 hu2
  obtain ⟨C_push, hle⟩ := map_restrict_open_le_smul_volume_of_memLinftyHausdorff hμ hμX hW
    (hψ_inv_lip.mono Metric.ball_subset_closedBall) hmaps hleft hψ_c2.continuousOn
  have hac : ((μ.restrict W).map ψ : Measure (EuclideanSpace ℝ (Fin d'))) ≪
      volume.restrict (Metric.ball 0 R) := Measure.absolutelyContinuous_of_le_smul hle
  have hae_map : ∀ᵐ u ∂((μ.restrict W).map ψ), DifferentiableAt ℝ f u :=
    ae_iff.mpr (hac (ae_iff.mp hae_res))
  have hae_res_W : ∀ᵐ x ∂(μ.restrict W), DifferentiableAt ℝ f (ψ x) :=
    ae_of_ae_map (hψ_c2.continuousOn.aemeasurable hW.measurableSet) hae_map
  exact (ae_restrict_iff' hW.measurableSet).mp hae_res_W

private lemma dualityGap_le_taylor_of_chart {m N J : ℕ} {d : Fin m → ℕ}
    {X U_amb K : Fin m → Set (EuclideanSpace ℝ (Fin N))}
    (hUXK : ∀ i, U_amb i ∩ X i ⊆ K i)
    {c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ} (hc : IsChartDifferentiableOnProduct d X c)
    {φ_ext : Fin m → EuclideanSpace ℝ (Fin N) → ℝ}
    (hE_nonneg : ∀ x ∈ Set.univ.pi K, 0 ≤ dualityGap c φ_ext x)
    {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ)
    {W : Fin m → Fin J → Set (EuclideanSpace ℝ (Fin N))} (hW_open : ∀ i j, IsOpen (W i j))
    {R : Fin m → Fin J → ℝ}
    {ψ : ∀ i : Fin m, Fin J → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (d i))}
    {ψ_inv : ∀ i : Fin m, Fin J → EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin N)}
    {Lψ : Fin m → Fin J → ℝ≥0} {L_φ : Fin m → Fin J → ℝ≥0}
    (hR_pos : ∀ i j, 0 < R i j)
    (hψ_c2 : ∀ i j, ContDiffOn ℝ 2 (ψ i j) (W i j))
    (hψ_inv_c2 : ∀ i j, ContDiffOn ℝ 2 (ψ_inv i j) (Metric.ball 0 (2 * R i j)))
    (hmaps_to : ∀ i j, MapsTo (ψ i j) (W i j ∩ X i) (Metric.ball 0 (R i j)))
    (hmaps_from : ∀ i j, MapsTo (ψ_inv i j) (Metric.ball 0 (R i j)) (W i j ∩ X i))
    (hleft : ∀ i j, LeftInvOn (ψ_inv i j) (ψ i j) (W i j ∩ X i))
    (hright : ∀ i j, RightInvOn (ψ_inv i j) (ψ i j) (Metric.ball 0 (R i j)))
    (hlip : ∀ i j, LipschitzOnWith (Lψ i j) (ψ i j) (W i j ∩ X i))
    (hU_amb_open : ∀ i, IsOpen (U_amb i))
    (hconc_c : ∀ k : Fin m → Fin J, IsLambdaConcaveOn lam
      (toTangentProd d '' Set.univ.pi (fun i ↦ Metric.ball 0 (R i (k i))))
      (fun z : TangentProd d ↦ c (fun i ↦ ψ_inv i (k i) ((toTangentProd d).symm z i))))
    (hφ_lip : ∀ i j, LipschitzOnWith (L_φ i j) (φ_ext i ∘ ψ_inv i j) (Metric.ball 0 (R i j)))
    (k : Fin m → Fin J) {x₀ x : Fin m → EuclideanSpace ℝ (Fin N)}
    (hx₀ : ∀ i, x₀ i ∈ W i (k i) ∩ U_amb i ∩ X i)
    (hx : ∀ i, x i ∈ W i (k i) ∩ U_amb i ∩ X i)
    (hdist : ∀ i, dist (x₀ i) (x i) ≤ δ)
    (hE0 : dualityGap c φ_ext x₀ = 0)
    (hdiff : ∀ i, DifferentiableAt ℝ (φ_ext i ∘ ψ_inv i (k i)) (ψ i (k i) (x₀ i))) :
    dualityGap c φ_ext x ≤
      (lam / 2) * (∑ i : Fin m, ((Lψ i (k i) : ℝ) * δ) ^ 2) +
      ∑ i : Fin m, taylorSup (φ_ext i ∘ ψ_inv i (k i)) (R i (k i))
        (((Lψ i (k i) : ℝ) + 1) * δ) (ψ i (k i) (x₀ i)) := by
  let y₀ : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i)) := fun i ↦ ψ i (k i) (x₀ i)
  let y : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i)) := fun i ↦ ψ i (k i) (x i)
  let z₀ : TangentProd d := toTangentProd d y₀
  let z : TangentProd d := toTangentProd d y
  let σ_k : TangentProd d → (Fin m → EuclideanSpace ℝ (Fin N)) :=
    fun w i ↦ ψ_inv i (k i) (tangentBlockProj d i w)
  let c_k : TangentProd d → ℝ := fun w ↦ c (σ_k w)
  let φ_k : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i)) → ℝ := fun i u ↦ φ_ext i (ψ_inv i (k i) u)
  let E_k : TangentProd d → ℝ := fun w ↦ c_k w - ∑ i : Fin m, φ_k i (tangentBlockProj d i w)
  have hx₀WX : ∀ i, x₀ i ∈ W i (k i) ∩ X i := fun i ↦ ⟨(hx₀ i).1.1, (hx₀ i).2⟩
  have hxWX : ∀ i, x i ∈ W i (k i) ∩ X i := fun i ↦ ⟨(hx i).1.1, (hx i).2⟩
  have hy₀_mem : ∀ i, y₀ i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d i))) (R i (k i)) :=
    fun i ↦ hmaps_to i (k i) (hx₀WX i)
  have hy_mem : ∀ i, y i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d i))) (R i (k i)) :=
    fun i ↦ hmaps_to i (k i) (hxWX i)
  have hσ_z₀ : σ_k z₀ = x₀ := funext fun i ↦ by
    dsimp [σ_k, z₀, y₀]; rw [tangentBlockProj_toTangentProd]; exact hleft i (k i) (hx₀WX i)
  have hσ_z : σ_k z = x := funext fun i ↦ by
    dsimp [σ_k, z, y]; rw [tangentBlockProj_toTangentProd]; exact hleft i (k i) (hxWX i)
  have hEk_z₀ : E_k z₀ = 0 := by
    dsimp [E_k, c_k, φ_k]
    have heq : (fun i ↦ φ_ext i (ψ_inv i (k i) (tangentBlockProj d i z₀))) =
        fun i ↦ φ_ext i (x₀ i) := funext fun i ↦ by
      rw [show ψ_inv i (k i) (tangentBlockProj d i z₀) = σ_k z₀ i from rfl, hσ_z₀]
    rw [hσ_z₀, heq]
    exact hE0
  have hEk_z : E_k z = dualityGap c φ_ext x := by
    rw [dualityGap_def]
    dsimp [E_k, c_k, φ_k]
    have heq : (fun i ↦ φ_ext i (ψ_inv i (k i) (tangentBlockProj d i z))) =
        fun i ↦ φ_ext i (x i) := funext fun i ↦ by
      rw [show ψ_inv i (k i) (tangentBlockProj d i z) = σ_k z i from rfl, hσ_z]
    rw [hσ_z, heq]
  let U_open : ∀ i : Fin m, Set (EuclideanSpace ℝ (Fin (d i))) :=
    fun i ↦ Metric.ball 0 (R i (k i)) ∩ (ψ_inv i (k i)) ⁻¹' (U_amb i)
  have hU_open : ∀ i, IsOpen (U_open i) := fun i ↦ by
    have hcont : ContinuousOn (ψ_inv i (k i)) (Metric.ball 0 (R i (k i))) :=
      (hψ_inv_c2 i (k i)).continuousOn.mono
        (Metric.ball_subset_ball (by linarith [hR_pos i (k i)]))
    exact hcont.isOpen_inter_preimage Metric.isOpen_ball (hU_amb_open i)
  let Ω_open : Set (TangentProd d) := toTangentProd d '' Set.univ.pi U_open
  have hΩ_open : IsOpen Ω_open := (toTangentProd d).toHomeomorph.isOpenMap _
    (isOpen_set_pi finite_univ fun i _ ↦ hU_open i)
  have hz₀_Ω : z₀ ∈ Ω_open := by
    refine ⟨y₀, fun i _ ↦ ⟨hy₀_mem i, ?_⟩, rfl⟩
    rw [mem_preimage, hleft i (k i) (hx₀WX i)]
    exact (hx₀ i).1.2
  have hEk_nonneg_Ω : ∀ w ∈ Ω_open, 0 ≤ E_k w := by
    rintro w ⟨u, hu, rfl⟩
    have hσK : σ_k (toTangentProd d u) ∈ Set.univ.pi K := fun i _ ↦ by
      have hui := hu i (mem_univ i)
      have h1 : ψ_inv i (k i) (u i) ∈ X i := (hmaps_from i (k i) hui.1).2
      have h2 : ψ_inv i (k i) (u i) ∈ U_amb i := hui.2
      change ψ_inv i (k i) (tangentBlockProj d i (toTangentProd d u)) ∈ K i
      rw [tangentBlockProj_toTangentProd]
      exact hUXK i ⟨h2, h1⟩
    have hgap := hE_nonneg _ hσK
    rw [dualityGap_def] at hgap
    simpa [E_k, c_k, φ_k, σ_k] using hgap
  have hloc_min : IsLocalMin E_k z₀ := by
    filter_upwards [hΩ_open.mem_nhds hz₀_Ω] with w hw
    rw [hEk_z₀]
    exact hEk_nonneg_Ω w hw
  have hfderiv_Ek_zero : fderiv ℝ E_k z₀ = 0 := hloc_min.fderiv_eq_zero
  have hchart_k : ∀ i, IsLocalC2Chart (X i) (x₀ i) (W i (k i)) (R i (k i))
      (ψ i (k i)) (ψ_inv i (k i)) := fun i ↦
    ⟨hW_open i (k i), (hx₀ i).1.1, hR_pos i (k i), hψ_c2 i (k i), hψ_inv_c2 i (k i),
      hmaps_to i (k i), hmaps_from i (k i), hleft i (k i), hright i (k i)⟩
  have hck_diff : DifferentiableAt ℝ c_k z₀ := by
    let f_k : (∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) → ℝ :=
      fun w ↦ c (fun i ↦ ψ_inv i (k i) (w i))
    have hf_k_diff : DifferentiableOn ℝ f_k (Set.univ.pi fun i ↦ Metric.ball 0 (R i (k i))) :=
      hc.2 (fun i ↦ (hx₀ i).2) hchart_k
    have hopen : IsOpen (Set.univ.pi fun i : Fin m ↦
        Metric.ball (0 : EuclideanSpace ℝ (Fin (d i))) (R i (k i))) :=
      isOpen_set_pi finite_univ fun _ _ ↦ Metric.isOpen_ball
    have hy_in : (fun i : Fin m ↦ tangentBlockProj d i z₀) ∈
        Set.univ.pi fun i ↦ Metric.ball (0 : EuclideanSpace ℝ (Fin (d i))) (R i (k i)) :=
      fun i _ ↦ by dsimp only [z₀]; rw [tangentBlockProj_toTangentProd]; exact hy₀_mem i
    change DifferentiableAt ℝ (f_k ∘ fun w i ↦ tangentBlockProj d i w) z₀
    exact (hf_k_diff.differentiableAt (hopen.mem_nhds hy_in)).comp z₀
      (differentiableAt_pi.mpr fun i ↦ (tangentBlockProj d i).differentiableAt)
  have hφ_comp_fderiv : ∀ i : Fin m, HasFDerivAt (fun w ↦ φ_k i (tangentBlockProj d i w))
      ((fderiv ℝ (φ_k i) (y₀ i)).comp (tangentBlockProj d i)) z₀ := fun i ↦ by
    have hφ_eq : φ_k i = φ_ext i ∘ ψ_inv i (k i) := rfl
    have hd : DifferentiableAt ℝ (φ_k i) (tangentBlockProj d i z₀) := by
      rw [hφ_eq, show tangentBlockProj d i z₀ = y₀ i from tangentBlockProj_toTangentProd d y₀ i]
      exact hdiff i
    have h1 : HasFDerivAt (fun w ↦ φ_k i (tangentBlockProj d i w))
        ((fderiv ℝ (φ_k i) (tangentBlockProj d i z₀)).comp (tangentBlockProj d i)) z₀ :=
      hd.hasFDerivAt.comp z₀ (tangentBlockProj d i).hasFDerivAt
    rwa [show tangentBlockProj d i z₀ = y₀ i from tangentBlockProj_toTangentProd d y₀ i] at h1
  have hEk_hasFDeriv : HasFDerivAt E_k
      (fderiv ℝ c_k z₀ - ∑ i : Fin m, (fderiv ℝ (φ_k i) (y₀ i)).comp (tangentBlockProj d i)) z₀ :=
    hck_diff.hasFDerivAt.sub (HasFDerivAt.fun_sum fun i _ ↦ hφ_comp_fderiv i)
  have hfderiv_eq :
      fderiv ℝ c_k z₀ - ∑ i : Fin m, (fderiv ℝ (φ_k i) (y₀ i)).comp (tangentBlockProj d i) = 0 := by
    rw [← hEk_hasFDeriv.fderiv, hfderiv_Ek_zero]
  have hgrad_cancel : ⟪gradient c_k z₀, z - z₀⟫_ℝ =
      ∑ i : Fin m, ⟪gradient (φ_k i) (y₀ i), y i - y₀ i⟫_ℝ := by
    have h0 := DFunLike.congr_fun hfderiv_eq (z - z₀)
    simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, zero_apply] at h0
    have h1 : fderiv ℝ c_k z₀ (z - z₀) = ⟪gradient c_k z₀, z - z₀⟫_ℝ := by
      rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, real_inner_comm]
    have h2 : ∀ i : Fin m, fderiv ℝ (φ_k i) (y₀ i) (tangentBlockProj d i (z - z₀)) =
        ⟪gradient (φ_k i) (y₀ i), y i - y₀ i⟫_ℝ := fun i ↦ by
      rw [map_sub, tangentBlockProj_toTangentProd, tangentBlockProj_toTangentProd,
        ← toDual_gradient, InnerProductSpace.toDual_apply_apply, real_inner_comm]
    simp_rw [h1, h2] at h0
    linarith
  let V_k : Set (TangentProd d) :=
    toTangentProd d '' Set.univ.pi (fun i ↦ Metric.ball 0 (R i (k i)))
  have hconc_ck : IsLambdaConcaveOn lam V_k c_k := by
    refine (hconc_c k).congr fun w _ ↦ ?_
    simp [c_k, σ_k]
  have hz₀_Vk : z₀ ∈ V_k := ⟨y₀, fun i _ ↦ hy₀_mem i, rfl⟩
  have hz_Vk : z ∈ V_k := ⟨y, fun i _ ↦ hy_mem i, rfl⟩
  have hc_taylor := hconc_ck.taylor_le hz₀_Vk hz_Vk hck_diff
  have hy_dist : ∀ i, dist (y i) (y₀ i) ≤ (Lψ i (k i) : ℝ) * δ := fun i ↦ by
    have h1 := (hlip i (k i)).dist_le_mul (x i) (hxWX i) (x₀ i) (hx₀WX i)
    have h2 : dist (x i) (x₀ i) ≤ δ := by rw [dist_comm]; exact hdist i
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Lψ i (k i)).coe_nonneg)
  have hznorm_sq : ‖z - z₀‖ ^ 2 ≤ ∑ i : Fin m, ((Lψ i (k i) : ℝ) * δ) ^ 2 := by
    have hz_eq : z - z₀ = toTangentProd d (fun i ↦ y i - y₀ i) := by
      dsimp [z, z₀]; rw [← map_sub]; rfl
    rw [hz_eq, norm_sq_toTangentProd]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (hy_dist i) 2
  have hc_bound : c_k z - (c_k z₀ + ⟪gradient c_k z₀, z - z₀⟫_ℝ) ≤
      (lam / 2) * ∑ i : Fin m, ((Lψ i (k i) : ℝ) * δ) ^ 2 :=
    hc_taylor.trans (mul_le_mul_of_nonneg_left hznorm_sq (by positivity))
  have hφ_bound : ∀ i : Fin m,
      -(φ_k i (y i) - (φ_k i (y₀ i) + ⟪gradient (φ_k i) (y₀ i), y i - y₀ i⟫_ℝ)) ≤
        taylorSup (φ_k i) (R i (k i)) (((Lψ i (k i) : ℝ) + 1) * δ) (y₀ i) := fun i ↦ by
    have hy_ball : y i ∈ Metric.ball (y₀ i) (((Lψ i (k i) : ℝ) + 1) * δ) ∩
        Metric.ball 0 (R i (k i)) := by
      refine ⟨Metric.mem_ball.2 ?_, hy_mem i⟩
      exact (hy_dist i).trans_lt (by nlinarith)
    exact (neg_le_abs _).trans
      (le_taylorSup_of_mem (by positivity) (hφ_lip i (k i)) (hy₀_mem i) hy_ball)
  have hEk_ident : E_k z =
      (c_k z - (c_k z₀ + ⟪gradient c_k z₀, z - z₀⟫_ℝ)) +
        ∑ i : Fin m, -(φ_k i (y i) - (φ_k i (y₀ i) + ⟪gradient (φ_k i) (y₀ i), y i - y₀ i⟫_ℝ)) := by
    have hE_z : E_k z = c_k z - ∑ i : Fin m, φ_k i (y i) := by
      simp [E_k, z]
    have hE_z₀ : E_k z₀ = c_k z₀ - ∑ i : Fin m, φ_k i (y₀ i) := by
      simp [E_k, z₀]
    rw [hE_z, Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← hgrad_cancel]
    linarith
  rw [← hEk_z, hEk_ident]
  exact add_le_add hc_bound (Finset.sum_le_sum fun i _ ↦ hφ_bound i)

end LocalMinTaylorBound

/-! ### Small-Ball Subcover and Refined Cost Difference Bound -/

section RefinedCostErrorBound

private lemma exists_small_ball_subcover {m N J : ℕ} (hm : 0 < m)
    {K₀ K U_amb : Fin m → Set (EuclideanSpace ℝ (Fin N))}
    (hK₀ : ∀ i, IsCompact (K₀ i)) (hK₀_ne : ∀ i, (K₀ i).Nonempty)
    (hK₀K : ∀ i, K₀ i ⊆ K i) (hK₀_U : ∀ i, K₀ i ⊆ U_amb i)
    (hU_open : ∀ i, IsOpen (U_amb i))
    {W : Fin m → Fin J → Set (EuclideanSpace ℝ (Fin N))}
    (hW_open : ∀ i j, IsOpen (W i j)) (hcov : ∀ i, K i ⊆ ⋃ j : Fin J, W i j) :
    ∃ (J' : ℕ) (z : Fin m → Fin J' → EuclideanSpace ℝ (Fin N))
      (δ_loc : Fin m → Fin J' → ℝ) (jOf : Fin m → Fin J' → Fin J) (δ₀ : ℝ),
      0 < J' ∧ (∀ i α, 0 < δ_loc i α) ∧ 0 < δ₀ ∧ (∀ i α, δ₀ ≤ δ_loc i α) ∧
      (∀ i, K₀ i ⊆ ⋃ α : Fin J', Metric.ball (z i α) (δ_loc i α)) ∧
      (∀ i α, Metric.ball (z i α) (2 * δ_loc i α) ⊆ W i (jOf i α) ∩ U_amb i) := by
  classical
  have hloc : ∀ (i : Fin m) (p : K₀ i), ∃ (j : Fin J) (δ : ℝ),
      0 < δ ∧ Metric.ball (p.1 : EuclideanSpace ℝ (Fin N)) (2 * δ) ⊆ W i j ∩ U_amb i := by
    intro i p
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov i (hK₀K i p.2))
    have hopen : IsOpen (W i j ∩ U_amb i) := (hW_open i j).inter (hU_open i)
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.1 hopen p.1 ⟨hj, hK₀_U i p.2⟩
    exact ⟨j, r / 2, half_pos hr, by simpa [mul_div_cancel₀ r two_ne_zero] using hr_sub⟩
  choose j_pt δ_pt hδ_pt hball_pt using hloc
  have hfin : ∀ i : Fin m, ∃ s : Finset (K₀ i),
      s.Nonempty ∧ K₀ i ⊆ ⋃ p ∈ s, Metric.ball (p.1 : EuclideanSpace ℝ (Fin N)) (δ_pt i p) := by
    intro i
    have : CompactSpace (K₀ i) := isCompact_iff_compactSpace.mp (hK₀ i)
    obtain ⟨s, hs⟩ := (hK₀ i).elim_finite_subcover
      (fun p : K₀ i ↦ Metric.ball (p.1 : EuclideanSpace ℝ (Fin N)) (δ_pt i p))
      (fun _ ↦ Metric.isOpen_ball)
      fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hδ_pt i ⟨x, hx⟩)⟩
    obtain ⟨x₀, hx₀⟩ := hK₀_ne i
    obtain ⟨p, hps, _⟩ := mem_iUnion₂.1 (hs hx₀)
    exact ⟨s, ⟨p, hps⟩, hs⟩
  choose s_fin hs_ne hs_cov using hfin
  let J' : ℕ := max 1 (Finset.univ.sup fun i : Fin m ↦ (s_fin i).card)
  have hJ' : 0 < J' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hcard_le : ∀ i : Fin m, (s_fin i).card ≤ J' := fun i ↦
    (Finset.le_sup (f := fun l : Fin m ↦ (s_fin l).card) (Finset.mem_univ i)).trans
      (le_max_right _ _)
  let pick : ∀ i : Fin m, Fin J' → K₀ i := fun i α ↦
    ((s_fin i).equivFin.symm ⟨if h : α.val < (s_fin i).card then α.val else 0, by
      split_ifs with h
      · exact h
      · exact Finset.card_pos.2 (hs_ne i)⟩).1
  let z : Fin m → Fin J' → EuclideanSpace ℝ (Fin N) := fun i α ↦ (pick i α).1
  let δ_loc : Fin m → Fin J' → ℝ := fun i α ↦ δ_pt i (pick i α)
  let jOf : Fin m → Fin J' → Fin J := fun i α ↦ j_pt i (pick i α)
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have : Nonempty (Fin J') := Fin.pos_iff_nonempty.mp hJ'
  let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun q : Fin m × Fin J' ↦ δ_loc q.1 q.2)
  have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun q _ ↦ hδ_pt q.1 _
  have hcov' : ∀ i : Fin m, K₀ i ⊆ ⋃ α : Fin J', Metric.ball (z i α) (δ_loc i α) := by
    intro i x hx
    obtain ⟨p, hps, hxp⟩ := mem_iUnion₂.1 (hs_cov i hx)
    let k : Fin (s_fin i).card := (s_fin i).equivFin ⟨p, hps⟩
    let α : Fin J' := ⟨k.val, lt_of_lt_of_le k.isLt (hcard_le i)⟩
    have hpk : pick i α = p := by
      dsimp only [pick]
      have hsub : (⟨if h : α.val < (s_fin i).card then α.val else 0, by
          split_ifs with h
          · exact h
          · exact Finset.card_pos.2 (hs_ne i)⟩ : Fin (s_fin i).card) = k := by
        ext; dsimp; split_ifs with hk
        · rfl
        · exact absurd k.isLt hk
      rw [hsub]
      exact congr_arg Subtype.val ((s_fin i).equivFin.symm_apply_apply ⟨p, hps⟩)
    exact mem_iUnion.2 ⟨α, by simpa only [z, δ_loc, hpk] using hxp⟩
  refine ⟨J', z, δ_loc, jOf, δ₀, hJ', fun i α ↦ hδ_pt i (pick i α), hδ₀,
    fun i α ↦ Finset.inf'_le (fun q : Fin m × Fin J' ↦ δ_loc q.1 q.2) (Finset.mem_univ (i, α)),
    hcov', fun i α ↦ hball_pt i (pick i α)⟩

private lemma integral_cost_diff_blockApproxPlan_le {m N J J' : ℕ} [NeZero m]
    {X U_amb K₀ K : Fin m → Set (EuclideanSpace ℝ (Fin N))} {d : Fin m → ℕ}
    (hK₀ : ∀ i, IsCompact (K₀ i)) (hK₀X : ∀ i, K₀ i ⊆ X i)
    (hK : ∀ i, IsCompact (K i)) (hK₀K : ∀ i, K₀ i ⊆ K i) (hUXK : ∀ i, U_amb i ∩ X i ⊆ K i)
    (hU_open : ∀ i, IsOpen (U_amb i))
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin N))} [∀ i, IsProbabilityMeasure (μ i)]
    (hμK₀ : ∀ i, μ i (K₀ i)ᶜ = 0) (hμX : ∀ i, μ i (X i)ᶜ = 0)
    (hμ_dens : ∀ i, MemLinftyHausdorff (d i) (X i) (μ i))
    {c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ} (hc : IsChartDifferentiableOnProduct d X c)
    {γ₀ : Measure (Fin m → EuclideanSpace ℝ (Fin N))} (hγ₀ : TauCeti.Measure.IsMultiCoupling γ₀ μ)
    (hγ₀K₀ : γ₀ (Set.univ.pi K₀)ᶜ = 0) (hint_γ₀ : Integrable c γ₀)
    {φ_ext : Fin m → EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ_ext_cont : ∀ i, ContinuousOn (φ_ext i) (K i))
    (hφ_ext_val : dualValue μ φ_ext = ∫ x, c x ∂γ₀)
    (hE_nonneg : ∀ x ∈ Set.univ.pi K, 0 ≤ dualityGap c φ_ext x)
    {lam δ₀ : ℝ} (hlam : 0 ≤ lam) (hδ₀ : 0 < δ₀)
    {W : Fin m → Fin J → Set (EuclideanSpace ℝ (Fin N))} (hW_open : ∀ i j, IsOpen (W i j))
    {R : Fin m → Fin J → ℝ} (hR_pos : ∀ i j, 0 < R i j)
    {ψ : ∀ i : Fin m, Fin J → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (d i))}
    {ψ_inv : ∀ i : Fin m, Fin J → EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin N)}
    {Lψ Lψ_inv L_φ : Fin m → Fin J → ℝ≥0}
    (hψ_c2 : ∀ i j, ContDiffOn ℝ 2 (ψ i j) (W i j))
    (hψ_inv_c2 : ∀ i j, ContDiffOn ℝ 2 (ψ_inv i j) (Metric.ball 0 (2 * R i j)))
    (hmaps_to : ∀ i j, MapsTo (ψ i j) (W i j ∩ X i) (Metric.ball 0 (R i j)))
    (hmaps_from : ∀ i j, MapsTo (ψ_inv i j) (Metric.ball 0 (R i j)) (W i j ∩ X i))
    (hleft : ∀ i j, LeftInvOn (ψ_inv i j) (ψ i j) (W i j ∩ X i))
    (hright : ∀ i j, RightInvOn (ψ_inv i j) (ψ i j) (Metric.ball 0 (R i j)))
    (hlip : ∀ i j, LipschitzOnWith (Lψ i j) (ψ i j) (W i j ∩ X i))
    (hlip_inv : ∀ i j, LipschitzOnWith (Lψ_inv i j) (ψ_inv i j) (Metric.closedBall 0 (R i j)))
    (hconc_c : ∀ k : Fin m → Fin J, IsLambdaConcaveOn lam
      (toTangentProd d '' Set.univ.pi (fun i ↦ Metric.ball 0 (R i (k i))))
      (fun z : TangentProd d ↦ c (fun i ↦ ψ_inv i (k i) ((toTangentProd d).symm z i))))
    (hconc_φ : ∀ i j, IsLambdaConcaveOn lam (Metric.ball 0 (R i j)) (φ_ext i ∘ ψ_inv i j))
    (hφ_lip : ∀ i j, LipschitzOnWith (L_φ i j) (φ_ext i ∘ ψ_inv i j) (Metric.ball 0 (R i j)))
    {z : Fin m → Fin J' → EuclideanSpace ℝ (Fin N)}
    {δ_loc : Fin m → Fin J' → ℝ} {jOf : Fin m → Fin J' → Fin J}
    (hδ_le : ∀ i α, δ₀ ≤ δ_loc i α)
    (hcov_small : ∀ i, K₀ i ⊆ ⋃ α : Fin J', Metric.ball (z i α) (δ_loc i α))
    (hball_sub : ∀ i α, Metric.ball (z i α) (2 * δ_loc i α) ⊆ W i (jOf i α) ∩ U_amb i) :
    ∃ C_cost : ℝ, 0 ≤ C_cost ∧
      ∀ {δ : ℝ}, δ ∈ Ioc (0 : ℝ) δ₀ →
        ∀ {A : Fin m → ℕ → Set (EuclideanSpace ℝ (Fin N))},
          (∀ i k, MeasurableSet (A i k)) →
          (∀ i, Pairwise fun k₁ k₂ ↦ Disjoint (A i k₁) (A i k₂)) →
          (∀ i, (⋃ k, A i k) = univ) →
          (∀ i k, ∀ x ∈ A i k, ∀ y ∈ A i k, dist x y ≤ δ) →
          Integrable c (blockApproxPlan γ₀ μ A) ∧
          ∫ x, c x ∂blockApproxPlan γ₀ μ A - ∫ x, c x ∂γ₀ ≤ C_cost * δ ^ 2 := by
  classical
  let E : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ := dualityGap c φ_ext
  have hμK : ∀ i, μ i (K i)ᶜ = 0 := fun i ↦
    measure_mono_null (compl_subset_compl.mpr (hK₀K i)) (hμK₀ i)
  have hφ_int : ∀ i, Integrable (φ_ext i) (μ i) := fun i ↦ by
    obtain ⟨M, hM⟩ := (hK i).exists_bound_of_continuousOn (hφ_ext_cont i)
    rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (hμK i))]
    refine Integrable.of_bound ((hφ_ext_cont i).aestronglyMeasurable
      (hK i).isClosed.measurableSet) (max M 0) ?_
    exact (ae_restrict_mem (hK i).isClosed.measurableSet).mono fun x hx ↦
      (hM x hx).trans (le_max_left M 0)
  have hγ₀_eval_int : ∀ i, Integrable (fun x : Fin m → EuclideanSpace ℝ (Fin N) ↦
      φ_ext i (x i)) γ₀ := fun i ↦ by
    have h1 : Integrable (φ_ext i) (γ₀.map (Function.eval i)) := hγ₀.marginal_eq i ▸ hφ_int i
    exact (integrable_map_measure h1.aestronglyMeasurable (measurable_pi_apply i).aemeasurable).1 h1
  have hE_γ₀_int : Integrable E γ₀ :=
    hint_γ₀.sub (integrable_finsetSum Finset.univ fun i _ ↦ hγ₀_eval_int i)
  have hE_γ₀_zero_int : ∫ x, E x ∂γ₀ = 0 := by
    have hsum_eval : ∑ i, ∫ x, φ_ext i (x i) ∂γ₀ = dualValue μ φ_ext :=
      Finset.sum_congr rfl fun i _ ↦ hγ₀.integral_comp_eval i (hφ_int i).aestronglyMeasurable
    simp only [E, dualityGap_def]
    rw [integral_sub hint_γ₀ (integrable_finsetSum Finset.univ fun i _ ↦ hγ₀_eval_int i),
      integral_finsetSum Finset.univ fun i _ ↦ hγ₀_eval_int i, hsum_eval, hφ_ext_val, sub_self]
  have hE_γ₀_ae_zero : E =ᵐ[γ₀] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ hE_γ₀_int).1 hE_γ₀_zero_int
    filter_upwards [ae_iff.mpr hγ₀K₀] with x hx
    exact hE_nonneg x fun i _ ↦ hK₀K i (hx i (mem_univ i))
  have hpush_ex : ∀ (i : Fin m) (j : Fin J), ∃ C_push : ℝ≥0,
      ((μ i).restrict (W i j)).map (ψ i j) ≤
        (C_push : ℝ≥0∞) • volume.restrict (Metric.ball 0 (R i j)) := fun i j ↦
    map_restrict_open_le_smul_volume_of_memLinftyHausdorff (hμ_dens i) (hμX i) (hW_open i j)
      ((hlip_inv i j).mono Metric.ball_subset_closedBall) (hmaps_to i j) (hleft i j)
      (hψ_c2 i j).continuousOn
  choose C_push hC_push using hpush_ex
  have hae_diff_μ : ∀ (i : Fin m) (j : Fin J),
      ∀ᵐ x₀_i ∂μ i, x₀_i ∈ W i j → DifferentiableAt ℝ (φ_ext i ∘ ψ_inv i j) (ψ i j x₀_i) :=
    fun i j ↦ ae_differentiableAt_comp_chart (hμ_dens i) (hμX i) (hW_open i j)
      (hψ_c2 i j) (hmaps_to i j) (hleft i j) (hlip_inv i j) (hφ_lip i j)
  let C_term : Fin m → Fin J → ℝ := fun i j ↦
    (C_push i j : ℝ) * (alexandrovIntegralConst (d i) * ((Lψ i j : ℝ) + 1) ^ 2 *
      (R i j) ^ (d i - 1) * ((L_φ i j : ℝ) + lam * (2 * R i j)))
  have hC_term_nn : ∀ i j, 0 ≤ C_term i j := fun i j ↦ by
    have ha := alexandrovIntegralConst_nonneg (d i)
    have hR := (hR_pos i j).le
    positivity
  let C_α : (Fin m → Fin J') → ℝ := fun α ↦
    (lam / 2) * (∑ i : Fin m, (Lψ i (jOf i (α i)) : ℝ) ^ 2) +
    ∑ i : Fin m, C_term i (jOf i (α i))
  have hC_α_nn : ∀ α, 0 ≤ C_α α := fun α ↦
    add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ hC_term_nn i (jOf i (α i)))
  let C_cost : ℝ := ∑ α : Fin m → Fin J', C_α α
  refine ⟨C_cost, Finset.sum_nonneg fun α _ ↦ hC_α_nn α, ?_⟩
  intro δ hδ A hA_meas hA_disj hA_union hA_dist
  let γ_δ := blockApproxPlan γ₀ μ A
  let κ_δ := blockApproxCoupling γ₀ μ A
  have hγ_δ_coup := isMultiCoupling_blockApproxPlan hγ₀ hA_meas hA_disj hA_union
  have hκ_coup := isCoupling_blockApproxCoupling hγ₀ hA_meas hA_disj hA_union
  have : IsProbabilityMeasure γ₀ := hγ₀.isProbabilityMeasure 0
  have : IsProbabilityMeasure γ_δ := hγ_δ_coup.isProbabilityMeasure 0
  have : IsProbabilityMeasure κ_δ := ⟨by
    have h1 : κ_δ univ = (κ_δ.map Prod.fst) univ := by
      rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
    rw [h1, ← Measure.fst, hκ_coup.fst_eq, measure_univ]⟩
  have hint_γ_δ : Integrable c γ_δ := integrable_of_continuousOn_support hK₀ hμK₀
    (hc.1.mono (Set.pi_mono fun i _ ↦ hK₀X i)) hγ_δ_coup
  refine ⟨hint_γ_δ, ?_⟩
  have hγ_δ_eval_int : ∀ i, Integrable (fun x : Fin m → EuclideanSpace ℝ (Fin N) ↦
      φ_ext i (x i)) γ_δ := fun i ↦ by
    have h1 : Integrable (φ_ext i) (γ_δ.map (Function.eval i)) :=
      hγ_δ_coup.marginal_eq i ▸ hφ_int i
    exact (integrable_map_measure h1.aestronglyMeasurable (measurable_pi_apply i).aemeasurable).1 h1
  have hE_γ_δ_int : Integrable E γ_δ :=
    hint_γ_δ.sub (integrable_finsetSum Finset.univ fun i _ ↦ hγ_δ_eval_int i)
  have hE_κ_int : Integrable (fun p : (Fin m → EuclideanSpace ℝ (Fin N)) ×
      (Fin m → EuclideanSpace ℝ (Fin N)) ↦ E p.2) κ_δ := by
    have h1 : Integrable E (κ_δ.map Prod.snd) := by
      rw [← Measure.snd, hκ_coup.snd_eq]; exact hE_γ_δ_int
    exact (integrable_map_measure h1.aestronglyMeasurable measurable_snd.aemeasurable).1 h1
  have hcost_eq_E : ∫ x, c x ∂γ_δ - ∫ x, c x ∂γ₀ = ∫ p, E p.2 ∂κ_δ := by
    have hsum_eval : ∑ i, ∫ x, φ_ext i (x i) ∂γ_δ = dualValue μ φ_ext :=
      Finset.sum_congr rfl fun i _ ↦
        hγ_δ_coup.integral_comp_eval i (hφ_int i).aestronglyMeasurable
    have hE_γ_δ_eq : ∫ x, E x ∂γ_δ = ∫ x, c x ∂γ_δ - ∫ x, c x ∂γ₀ := by
      simp only [E, dualityGap_def]
      rw [integral_sub hint_γ_δ (integrable_finsetSum Finset.univ fun i _ ↦ hγ_δ_eval_int i),
        integral_finsetSum Finset.univ fun i _ ↦ hγ_δ_eval_int i, hsum_eval, hφ_ext_val]
    have hE_κ_eq : ∫ x, E x ∂γ_δ = ∫ p, E p.2 ∂κ_δ := by
      have h_snd : κ_δ.map Prod.snd = γ_δ := by
        rw [← Measure.snd, hκ_coup.snd_eq]
      have hE_aesm : AEStronglyMeasurable E (κ_δ.map Prod.snd) := by
        rw [h_snd]; exact hE_γ_δ_int.aestronglyMeasurable
      rw [← h_snd, integral_map measurable_snd.aemeasurable hE_aesm]
    rw [← hE_γ_δ_eq, hE_κ_eq]
  have hae_mem := ae_mem_pi_of_blockApproxCoupling hγ₀ hA_meas hA_disj hA_union
    (fun i ↦ (hK₀ i).isClosed.measurableSet) hμK₀
  have hae_dist := ae_forall_dist_le_of_blockApproxCoupling hγ₀ hA_meas hA_disj hA_union hA_dist
  have hae_E0 : ∀ᵐ p ∂κ_δ, E p.1 = 0 := by
    have h1 : ∀ᵐ x₀ ∂(κ_δ.map Prod.fst), E x₀ = 0 := by
      rw [← Measure.fst, hκ_coup.fst_eq]; exact hE_γ₀_ae_zero
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  have hae_diff_κ : ∀ᵐ p ∂κ_δ, ∀ (i : Fin m) (j : Fin J),
      p.1 i ∈ W i j → DifferentiableAt ℝ (φ_ext i ∘ ψ_inv i j) (ψ i j (p.1 i)) := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    have h1 : ∀ᵐ x₀ ∂γ₀, x₀ i ∈ W i j →
        DifferentiableAt ℝ (φ_ext i ∘ ψ_inv i j) (ψ i j (x₀ i)) := by
      have h2 : ∀ᵐ x₀_i ∂(γ₀.map (Function.eval i)), x₀_i ∈ W i j →
          DifferentiableAt ℝ (φ_ext i ∘ ψ_inv i j) (ψ i j x₀_i) := by
        rw [hγ₀.marginal_eq i]; exact hae_diff_μ i j
      exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h2
    have h2 : ∀ᵐ x₀ ∂(κ_δ.map Prod.fst), x₀ i ∈ W i j →
        DifferentiableAt ℝ (φ_ext i ∘ ψ_inv i j) (ψ i j (x₀ i)) := by
      rw [← Measure.fst, hκ_coup.fst_eq]; exact h1
    exact ae_of_ae_map measurable_fst.aemeasurable h2
  let B : (Fin m → Fin J') → Set (Fin m → EuclideanSpace ℝ (Fin N)) :=
    fun α ↦ Set.univ.pi (fun i ↦ Metric.ball (z i (α i)) (δ_loc i (α i)))
  have hB_meas : ∀ α, MeasurableSet (B α ×ˢ (univ : Set (Fin m → EuclideanSpace ℝ (Fin N)))) :=
    fun α ↦ (MeasurableSet.univ_pi fun _ ↦ measurableSet_ball).prod MeasurableSet.univ
  have hsum_ind_ae : ∀ᵐ p ∂κ_δ,
      E p.2 ≤ ∑ α : Fin m → Fin J', (B α ×ˢ univ).indicator (fun q ↦ E q.2) p := by
    filter_upwards [hae_mem] with p hp
    have hcov_p : ∃ α : Fin m → Fin J', p.1 ∈ B α := by
      have hcoord : ∀ i : Fin m, ∃ a : Fin J',
          p.1 i ∈ Metric.ball (z i a) (δ_loc i a) := fun i ↦
        mem_iUnion.1 (hcov_small i (hp.1 i (mem_univ i)))
      choose α hα using hcoord
      exact ⟨α, fun i _ ↦ hα i⟩
    obtain ⟨α₀, hα₀⟩ := hcov_p
    have hE2_nn : 0 ≤ E p.2 :=
      hE_nonneg p.2 fun i _ ↦ hK₀K i (hp.2 i (mem_univ i))
    have hterm_nn : ∀ α : Fin m → Fin J',
        0 ≤ (B α ×ˢ univ).indicator (fun q ↦ E q.2) p := fun α ↦
      indicator_nonneg (fun _ _ ↦ hE2_nn) _
    have hle_sum := Finset.single_le_sum (fun α _ ↦ hterm_nn α) (Finset.mem_univ α₀)
    simpa [indicator_of_mem (show p ∈ B α₀ ×ˢ univ from ⟨hα₀, mem_univ _⟩)] using hle_sum
  have hind_int : ∀ α, Integrable
      (fun p ↦ (B α ×ˢ univ).indicator (fun q ↦ E q.2) p) κ_δ := fun α ↦
    hE_κ_int.indicator (hB_meas α)
  have hsum_int_le : ∫ p, E p.2 ∂κ_δ ≤
      ∑ α : Fin m → Fin J', ∫ p, (B α ×ˢ univ).indicator (fun q ↦ E q.2) p ∂κ_δ := by
    calc ∫ p, E p.2 ∂κ_δ
        ≤ ∫ p, ∑ α : Fin m → Fin J', (B α ×ˢ univ).indicator (fun q ↦ E q.2) p ∂κ_δ :=
          integral_mono_ae hE_κ_int (integrable_finsetSum Finset.univ fun α _ ↦ hind_int α)
            hsum_ind_ae
      _ = ∑ α : Fin m → Fin J', ∫ p, (B α ×ˢ univ).indicator (fun q ↦ E q.2) p ∂κ_δ :=
          integral_finsetSum Finset.univ fun α _ ↦ hind_int α
  have hα_bound : ∀ α : Fin m → Fin J',
      ∫ p, (B α ×ˢ univ).indicator (fun q ↦ E q.2) p ∂κ_δ ≤ C_α α * δ ^ 2 := by
    intro α
    let k : Fin m → Fin J := fun i ↦ jOf i (α i)
    let Φ_ind : ∀ i : Fin m, EuclideanSpace ℝ (Fin N) → ℝ := fun i ↦
      (W i (k i)).indicator fun x₀_i ↦
        taylorSup (φ_ext i ∘ ψ_inv i (k i)) (R i (k i)) (((Lψ i (k i) : ℝ) + 1) * δ)
          (ψ i (k i) x₀_i)
    have hΦ_i : ∀ i : Fin m, Integrable (Φ_ind i) (μ i) ∧
        ∫ x₀_i, Φ_ind i x₀_i ∂(μ i) ≤ C_term i (k i) * δ ^ 2 := fun i ↦ by
      have hr_pos : 0 < ((Lψ i (k i) : ℝ) + 1) * δ := mul_pos (by positivity) hδ.1
      have hbase := integrable_and_integral_indicator_taylorSup_le (hμX i) (hW_open i (k i))
        (hR_pos i (k i)) hr_pos hlam (hψ_c2 i (k i)).continuousOn (hmaps_to i (k i))
        (hC_push i (k i)) (hconc_φ i (k i)) (hφ_lip i (k i))
      refine ⟨hbase.1, hbase.2.trans_eq ?_⟩
      dsimp [C_term]
      ring
    have hΦ_κ_int : ∀ i : Fin m, Integrable
        (fun p : (Fin m → EuclideanSpace ℝ (Fin N)) × (Fin m → EuclideanSpace ℝ (Fin N)) ↦
          Φ_ind i (p.1 i)) κ_δ := fun i ↦ by
      have h1 : Integrable (Φ_ind i) (γ₀.map (Function.eval i)) :=
        hγ₀.marginal_eq i ▸ (hΦ_i i).1
      have h2 : Integrable (fun x₀ : Fin m → EuclideanSpace ℝ (Fin N) ↦ Φ_ind i (x₀ i))
          (κ_δ.map Prod.fst) := by
        rw [← Measure.fst, hκ_coup.fst_eq]
        exact (integrable_map_measure h1.aestronglyMeasurable
          (measurable_pi_apply i).aemeasurable).1 h1
      exact (integrable_map_measure h2.aestronglyMeasurable measurable_fst.aemeasurable).1 h2
    have hΦ_κ_eq : ∀ i : Fin m, ∫ p, Φ_ind i (p.1 i) ∂κ_δ = ∫ x₀_i, Φ_ind i x₀_i ∂(μ i) :=
      fun i ↦ by
      have h1_int : Integrable (fun x₀ : Fin m → EuclideanSpace ℝ (Fin N) ↦ Φ_ind i (x₀ i))
          γ₀ := by
        have h1 : Integrable (Φ_ind i) (γ₀.map (Function.eval i)) :=
          hγ₀.marginal_eq i ▸ (hΦ_i i).1
        exact (integrable_map_measure h1.aestronglyMeasurable
          (measurable_pi_apply i).aemeasurable).1 h1
      have h1_fst : AEStronglyMeasurable
          (fun x₀ : Fin m → EuclideanSpace ℝ (Fin N) ↦ Φ_ind i (x₀ i))
          (κ_δ.map Prod.fst) := by
        rw [← Measure.fst, hκ_coup.fst_eq]
        exact h1_int.aestronglyMeasurable
      calc ∫ p, Φ_ind i (p.1 i) ∂κ_δ
          = ∫ p, (fun x₀ : Fin m → EuclideanSpace ℝ (Fin N) ↦ Φ_ind i (x₀ i)) p.1 ∂κ_δ := rfl
        _ = ∫ x₀, Φ_ind i (x₀ i) ∂(κ_δ.map Prod.fst) :=
            (integral_map measurable_fst.aemeasurable h1_fst).symm
        _ = ∫ x₀, Φ_ind i (x₀ i) ∂γ₀ := by rw [← Measure.fst, hκ_coup.fst_eq]
        _ = ∫ x₀_i, Φ_ind i x₀_i ∂(μ i) :=
            hγ₀.integral_comp_eval i (hΦ_i i).1.aestronglyMeasurable
    let c_const : ℝ := (lam / 2) * ∑ i : Fin m, ((Lψ i (k i) : ℝ) * δ) ^ 2
    have hc_const_nn : 0 ≤ c_const := by positivity
    have hae_pw : ∀ᵐ p ∂κ_δ,
        (B α ×ˢ univ).indicator (fun q ↦ E q.2) p ≤ c_const + ∑ i : Fin m, Φ_ind i (p.1 i) := by
      filter_upwards [hae_mem, hae_dist, hae_E0, hae_diff_κ] with p hp hdist_p hE0_p hdiff_p
      have hΦ_nn : ∀ i : Fin m, 0 ≤ Φ_ind i (p.1 i) := fun i ↦
        indicator_nonneg (fun _ _ ↦ taylorSup_nonneg _ _ _ _) _
      by_cases hpB : p ∈ B α ×ˢ univ
      · have hp1_W : ∀ i, p.1 i ∈ W i (k i) ∩ U_amb i := fun i ↦
          hball_sub i (α i) (Metric.ball_subset_ball (by linarith [hδ_le i (α i)])
            (hpB.1 i (mem_univ i)))
        have hp2_W : ∀ i, p.2 i ∈ W i (k i) ∩ U_amb i := fun i ↦ by
          refine hball_sub i (α i) (Metric.mem_ball.2 ?_)
          have h1 : dist (p.1 i) (z i (α i)) < δ_loc i (α i) := hpB.1 i (mem_univ i)
          have h2 : dist (p.2 i) (p.1 i) ≤ δ := (dist_comm _ _).trans_le (hdist_p i)
          have h3 : δ ≤ δ_loc i (α i) := hδ.2.trans (hδ_le i (α i))
          linarith [dist_triangle (p.2 i) (p.1 i) (z i (α i))]
        have hx₀' : ∀ i, p.1 i ∈ W i (k i) ∩ U_amb i ∩ X i := fun i ↦
          ⟨hp1_W i, hK₀X i (hp.1 i (mem_univ i))⟩
        have hx' : ∀ i, p.2 i ∈ W i (k i) ∩ U_amb i ∩ X i := fun i ↦
          ⟨hp2_W i, hK₀X i (hp.2 i (mem_univ i))⟩
        have hgap := dualityGap_le_taylor_of_chart hUXK hc hE_nonneg hlam hδ.1 hW_open hR_pos
          hψ_c2 hψ_inv_c2 hmaps_to hmaps_from hleft hright hlip hU_open hconc_c hφ_lip k hx₀'
          hx' hdist_p hE0_p fun i ↦ hdiff_p i (k i) (hp1_W i).1
        have hΦ_eq : ∀ i, Φ_ind i (p.1 i) = taylorSup (φ_ext i ∘ ψ_inv i (k i))
            (R i (k i)) (((Lψ i (k i) : ℝ) + 1) * δ) (ψ i (k i) (p.1 i)) := fun i ↦
          indicator_of_mem (hp1_W i).1 _
        rw [indicator_of_mem hpB]
        simpa only [c_const, hΦ_eq] using hgap
      · rw [indicator_of_notMem hpB]
        exact add_nonneg hc_const_nn (Finset.sum_nonneg fun i _ ↦ hΦ_nn i)
    have hrhs_int : Integrable (fun p : (Fin m → EuclideanSpace ℝ (Fin N)) ×
        (Fin m → EuclideanSpace ℝ (Fin N)) ↦ c_const + ∑ i : Fin m, Φ_ind i (p.1 i)) κ_δ :=
      (integrable_const c_const).add (integrable_finsetSum Finset.univ fun i _ ↦ hΦ_κ_int i)
    calc ∫ p, (B α ×ˢ univ).indicator (fun q ↦ E q.2) p ∂κ_δ
        ≤ ∫ p, (c_const + ∑ i : Fin m, Φ_ind i (p.1 i)) ∂κ_δ :=
          integral_mono_ae (hind_int α) hrhs_int hae_pw
      _ = c_const + ∑ i : Fin m, ∫ p, Φ_ind i (p.1 i) ∂κ_δ := by
          rw [integral_add (integrable_const c_const)
            (integrable_finsetSum Finset.univ fun i _ ↦ hΦ_κ_int i),
            integral_const, probReal_univ, smul_eq_mul, one_mul,
            integral_finsetSum Finset.univ fun i _ ↦ hΦ_κ_int i]
      _ = c_const + ∑ i : Fin m, ∫ x₀_i, Φ_ind i x₀_i ∂(μ i) := by
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ hΦ_κ_eq i
      _ ≤ c_const + ∑ i : Fin m, C_term i (k i) * δ ^ 2 :=
          add_le_add_right (Finset.sum_le_sum fun i _ ↦ (hΦ_i i).2) _
      _ = C_α α * δ ^ 2 := by
          dsimp [c_const, C_α, k]
          simp_rw [mul_pow, ← Finset.sum_mul]
          ring
  rw [hcost_eq_E]
  calc ∫ p, E p.2 ∂κ_δ
      ≤ ∑ α : Fin m → Fin J', ∫ p, (B α ×ˢ univ).indicator (fun q ↦ E q.2) p ∂κ_δ := hsum_int_le
    _ ≤ ∑ α : Fin m → Fin J', C_α α * δ ^ 2 := Finset.sum_le_sum fun α _ ↦ hα_bound α
    _ = C_cost * δ ^ 2 := by rw [← Finset.sum_mul]

end RefinedCostErrorBound

/-! ### Theorem 3.7: Refined Entropic Upper Bound -/

section MainTheorem

/-- **Theorem 3.7** (`\label{upper_bound_refined}`, locally semiconcave version): for $C^2$
submanifolds `X_i ⊆ ℝ^N` of dimensions `d_i`, probability measures `μ_i ∈ L^∞(ℋ^{d_i}_{X_i})`
supported on compact subsets `K₀_i ⊆ X_i`, and a locally semiconcave, chart-differentiable,
locally Lipschitz cost `c` on `∏_i X_i`, there exist `ε₀ > 0` and `C_star ≥ 0` such that for
every `ε ∈ (0, ε₀]`,
`MOT_ε ≤ MOT_0 + (1/2) * (∑_i d_i - max_i d_i) * ε * log(1 / ε) + C_star * ε`. -/
theorem upper_bound_refined_of_semiconcave {m N : ℕ} (hm : 2 ≤ m)
    {X : Fin m → Set (EuclideanSpace ℝ (Fin N))} {d : Fin m → ℕ}
    (hX : ∀ i, IsC2Submanifold (d i) (X i))
    {K₀ : Fin m → Set (EuclideanSpace ℝ (Fin N))} (hK₀ : ∀ i, IsCompact (K₀ i))
    (hK₀X : ∀ i, K₀ i ⊆ X i)
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin N))} [∀ i, IsProbabilityMeasure (μ i)]
    (hμK₀ : ∀ i, μ i (K₀ i)ᶜ = 0)
    (hμ_dens : ∀ i, MemLinftyHausdorff (d i) (X i) (μ i))
    {c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ}
    (hc_semi : IsLocallySemiconcaveOnProduct d X c)
    (hc_diff : IsChartDifferentiableOnProduct d X c)
    (hc_lip : LocallyLipschitzOn (Set.univ.pi X) c) :
    ∃ (ε₀ C_star : ℝ), 0 < ε₀ ∧ 0 ≤ C_star ∧
      ∀ ε ∈ Ioc (0 : ℝ) ε₀,
        motEps c ε μ ≤ motZero c μ +
          (1 / 2 : ℝ) * ((∑ i : Fin m, (d i : ℝ)) - ((Finset.univ.sup d : ℕ) : ℝ)) *
            ε * Real.log (1 / ε) + C_star * ε := by
  have hm_pos : 0 < m := by omega
  have : NeZero m := ⟨by omega⟩
  have hc_cont : ContinuousOn c (Set.univ.pi X) := hc_diff.1
  have hc_cont_K₀ : ContinuousOn c (Set.univ.pi K₀) :=
    hc_cont.mono (Set.pi_mono fun i _ ↦ hK₀X i)
  have hK₀_ne : ∀ i, (K₀ i).Nonempty := fun i ↦
    nonempty_of_isProbabilityMeasure_compl_null (hμK₀ i)
  choose U_amb K hU_open hK_comp hK₀U hUXK hKX using fun i : Fin m ↦
    exists_compact_nhds_submanifold (hX i) (hK₀ i) (hK₀X i)
  have hc_cont_K : ContinuousOn c (Set.univ.pi K) :=
    hc_cont.mono (Set.pi_mono fun i _ ↦ hKX i)
  have hK₀K : ∀ i, K₀ i ⊆ K i := fun i x hx ↦ hUXK i ⟨hK₀U i hx, hK₀X i hx⟩
  have hK_ne : ∀ i, (K i).Nonempty := fun i ↦ (hK₀_ne i).mono (hK₀K i)
  have hμK : ∀ i, μ i (K i)ᶜ = 0 := fun i ↦
    measure_mono_null (compl_subset_compl.mpr (hK₀K i)) (hμK₀ i)
  have hμX : ∀ i, μ i (X i)ᶜ = 0 := fun i ↦
    measure_mono_null (compl_subset_compl.mpr (hK₀X i)) (hμK₀ i)
  obtain ⟨γ₀, hγ₀, hγ₀K₀, hint_γ₀, hmin_γ₀⟩ :=
    exists_isMinOn_motZero_of_continuousOn hK₀ hμK₀ hc_cont_K₀
  obtain ⟨φ, hφ_cont, hφ_feasK, hφ_conj, hφ_val⟩ :=
    exists_cConjugate_potentials_eq_motZero_of_continuousOn hK_comp hμK hc_cont_K
  let φ_ext : Fin m → EuclideanSpace ℝ (Fin N) → ℝ := cConjugateExt c K φ
  have hφ_ext_cont : ∀ i, ContinuousOn (φ_ext i) (X i) :=
    cConjugateExt_continuousOn hK_comp hKX hK_ne hc_cont fun i ↦ (hφ_cont i).continuousOn
  have hφ_ext_eqOn : ∀ i, EqOn (φ_ext i) (φ i) (K i) :=
    cConjugateExt_eqOn_of_isCConjugate hφ_conj
  have hφ_ext_glob : IsGlobalCConjugate c K φ_ext :=
    cConjugateExt_isGlobalCConjugate hφ_conj
  have hφ_ext_val : dualValue μ φ_ext = ∫ x, c x ∂γ₀ := by
    have h1 : dualValue μ φ_ext = dualValue μ φ := Finset.sum_congr rfl fun i _ ↦ by
      refine integral_congr_ae ?_
      filter_upwards [ae_iff.mpr (hμK i)] with x hx
      exact hφ_ext_eqOn i hx
    rw [h1, hφ_val, hmin_γ₀]
  have hE_nonneg : ∀ x ∈ Set.univ.pi K, 0 ≤ dualityGap c φ_ext x := by
    intro x hx
    rw [dualityGap_def, sub_nonneg]
    have hsum : ∑ i, φ_ext i (x i) = ∑ i, φ i (x i) :=
      Finset.sum_congr rfl fun i _ ↦ hφ_ext_eqOn i (hx i (mem_univ i))
    rw [hsum]
    exact hφ_feasK x hx
  obtain ⟨lam, J, W, R, ψ, ψ_inv, Lψ, Lψ_inv, hlam, _, hW_open, hcov, _, hR_pos,
    hψ_c2, hψ_inv_c2, hmaps_to, hmaps_from, hmaps_cl, hleft, hright, hlip, hlip_inv,
    hconc_c, hconc_φ, _⟩ :=
    potentials_semiconcavity_of_global hX hK_comp hKX hK_ne hc_cont hc_semi
      (fun i ↦ (hφ_ext_cont i).mono (hKX i)) hφ_ext_glob
  have hφ_lip_ex : ∀ (i : Fin m) (j : Fin J),
      ∃ L : ℝ≥0, LipschitzOnWith L (φ_ext i ∘ ψ_inv i j) (Metric.ball 0 (R i j)) := fun i j ↦
    cConjugateExt_lipschitz_of_locallyLipschitzOn hK_comp hKX hK_ne hc_lip
      (fun l ↦ (hφ_cont l).continuousOn) Metric.ball_subset_closedBall
      (isCompact_closedBall 0 (R i j)) (hmaps_cl i j) (hlip_inv i j)
  choose L_φ hφ_lip using hφ_lip_ex
  obtain ⟨J', z, δ_loc, jOf, δ₀, _, _, hδ₀, hδ_le, hcov_small, hball_sub⟩ :=
    exists_small_ball_subcover hm_pos hK₀ hK₀_ne hK₀K hK₀U hU_open hW_open hcov
  obtain ⟨C_cost, hC_cost_nn, hcost_bound⟩ :=
    integral_cost_diff_blockApproxPlan_le hK₀ hK₀X hK_comp hK₀K hUXK hU_open hμK₀ hμX hμ_dens
      hc_diff hγ₀ hγ₀K₀ hint_γ₀ (fun i ↦ (hφ_ext_cont i).mono (hKX i)) hφ_ext_val hE_nonneg
      hlam hδ₀ hW_open hR_pos hψ_c2 hψ_inv_c2 hmaps_to hmaps_from hleft hright hlip hlip_inv
      hconc_c hconc_φ hφ_lip hδ_le hcov_small hball_sub
  obtain ⟨i₀, _, hi₀_sup⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty d
  choose C_ent hC_ent_nn hpart using fun i : Fin m ↦
    exists_partition_submanifold_entropy_le (hX i).isLipschitzSubmanifold (hK₀ i) (hK₀X i) (hμK₀ i)
  let ε₀ : ℝ := min (δ₀ ^ 2) 1
  let C_star : ℝ := C_cost + ∑ j ∈ Finset.univ.erase i₀, C_ent j
  have hε₀ : 0 < ε₀ := lt_min (sq_pos_of_pos hδ₀) zero_lt_one
  have hC_star_nn : 0 ≤ C_star :=
    add_nonneg hC_cost_nn (Finset.sum_nonneg fun j _ ↦ hC_ent_nn j)
  refine ⟨ε₀, C_star, hε₀, hC_star_nn, fun ε hε ↦ ?_⟩
  let δ : ℝ := Real.sqrt ε
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hε.1
  have hδ_sq : δ ^ 2 = ε := Real.sq_sqrt hε.1.le
  have hδ_δ₀ : δ ≤ δ₀ := (Real.sqrt_le_sqrt (hε.2.trans (min_le_left _ _))).trans_eq
    (Real.sqrt_sq hδ₀.le)
  have hδ_one : δ ≤ 1 := Real.sqrt_le_one.mpr (hε.2.trans (min_le_right _ _))
  choose A hA_meas hA_disj hA_union hA_dist hA_summ hA_ent using
    fun i : Fin m ↦ hpart i δ ⟨hδ_pos, hδ_one⟩
  obtain ⟨hint_γ_δ, hcost_diff⟩ :=
    hcost_bound ⟨hδ_pos, hδ_δ₀⟩ hA_meas hA_disj hA_union hA_dist
  obtain ⟨hkl_ne_top, hkl_le⟩ :=
    klDiv_blockApproxPlan_le hγ₀ hA_meas hA_disj hA_union i₀ (fun j _ ↦ hA_summ j)
  have hsum_d :
      (∑ j ∈ Finset.univ.erase i₀, (d j : ℝ)) =
        (∑ i : Fin m, (d i : ℝ)) - ((Finset.univ.sup d : ℕ) : ℝ) := by
    have h1 := Finset.add_sum_erase Finset.univ (fun i : Fin m ↦ (d i : ℝ)) (Finset.mem_univ i₀)
    rw [← hi₀_sup] at h1
    linarith
  have hlog_eq : Real.log (1 / δ) = (1 / 2 : ℝ) * Real.log (1 / ε) := by
    rw [one_div δ, one_div ε, Real.log_inv, Real.log_inv, Real.log_sqrt hε.1.le]
    ring
  have hkl_bound :
      (InformationTheory.klDiv (blockApproxPlan γ₀ μ A) (Measure.pi μ)).toReal ≤
        (1 / 2 : ℝ) * ((∑ i : Fin m, (d i : ℝ)) - ((Finset.univ.sup d : ℕ) : ℝ)) *
          Real.log (1 / ε) + ∑ j ∈ Finset.univ.erase i₀, C_ent j := by
    calc (InformationTheory.klDiv (blockApproxPlan γ₀ μ A) (Measure.pi μ)).toReal
        ≤ ∑ j ∈ Finset.univ.erase i₀, ∑' k, Real.negMulLog ((μ j).real (A j k)) := hkl_le
      _ ≤ ∑ j ∈ Finset.univ.erase i₀, ((d j : ℝ) * Real.log (1 / δ) + C_ent j) :=
          Finset.sum_le_sum fun j _ ↦ hA_ent j
      _ = ((∑ i : Fin m, (d i : ℝ)) - ((Finset.univ.sup d : ℕ) : ℝ)) * Real.log (1 / δ) +
            ∑ j ∈ Finset.univ.erase i₀, C_ent j := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum_d]
      _ = (1 / 2 : ℝ) * ((∑ i : Fin m, (d i : ℝ)) - ((Finset.univ.sup d : ℕ) : ℝ)) *
            Real.log (1 / ε) + ∑ j ∈ Finset.univ.erase i₀, C_ent j := by
          rw [hlog_eq]; ring
  have hcost_le : ∫ x, c x ∂blockApproxPlan γ₀ μ A ≤ motZero c μ + C_cost * ε := by
    rw [← hmin_γ₀, ← hδ_sq]
    linarith
  calc motEps c ε μ
      ≤ ∫ x, c x ∂blockApproxPlan γ₀ μ A +
          ε * (InformationTheory.klDiv (blockApproxPlan γ₀ μ A) (Measure.pi μ)).toReal :=
        motEps_le_of_isMultiCoupling_of_continuousOn hK₀ hμK₀ hc_cont_K₀ hε.1.le
          (isMultiCoupling_blockApproxPlan hγ₀ hA_meas hA_disj hA_union) hkl_ne_top
    _ ≤ (motZero c μ + C_cost * ε) +
          ε * ((1 / 2 : ℝ) * ((∑ i : Fin m, (d i : ℝ)) - ((Finset.univ.sup d : ℕ) : ℝ)) *
            Real.log (1 / ε) + ∑ j ∈ Finset.univ.erase i₀, C_ent j) :=
        add_le_add hcost_le (mul_le_mul_of_nonneg_left hkl_bound hε.1.le)
    _ = motZero c μ +
          (1 / 2 : ℝ) * ((∑ i : Fin m, (d i : ℝ)) - ((Finset.univ.sup d : ℕ) : ℝ)) *
            ε * Real.log (1 / ε) + C_star * ε := by
        dsimp [C_star]; ring

/-- **Theorem 3.7** (`\label{upper_bound_refined}`): for $C^2$ submanifolds `X_i ⊆ ℝ^N` of
dimensions `d_i`, probability measures `μ_i ∈ L^∞(ℋ^{d_i}_{X_i})` supported on compact subsets
`K₀_i ⊆ X_i`, and a cost `c` that is $C^2$ on `∏_i X_i`, there exist `ε₀ > 0` and `C_star ≥ 0`
such that for every `ε ∈ (0, ε₀]`,
`MOT_ε ≤ MOT_0 + (1/2) * (∑_i d_i - max_i d_i) * ε * log(1 / ε) + C_star * ε`. -/
theorem upper_bound_refined {m N : ℕ} (hm : 2 ≤ m)
    {X : Fin m → Set (EuclideanSpace ℝ (Fin N))} {d : Fin m → ℕ}
    (hX : ∀ i, IsC2Submanifold (d i) (X i))
    {K₀ : Fin m → Set (EuclideanSpace ℝ (Fin N))} (hK₀ : ∀ i, IsCompact (K₀ i))
    (hK₀X : ∀ i, K₀ i ⊆ X i)
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin N))} [∀ i, IsProbabilityMeasure (μ i)]
    (hμK₀ : ∀ i, μ i (K₀ i)ᶜ = 0)
    (hμ_dens : ∀ i, MemLinftyHausdorff (d i) (X i) (μ i))
    {c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ} (hc : IsC2OnProduct d X c) :
    ∃ (ε₀ C_star : ℝ), 0 < ε₀ ∧ 0 ≤ C_star ∧
      ∀ ε ∈ Ioc (0 : ℝ) ε₀,
        motEps c ε μ ≤ motZero c μ +
          (1 / 2 : ℝ) * ((∑ i : Fin m, (d i : ℝ)) - ((Finset.univ.sup d : ℕ) : ℝ)) *
            ε * Real.log (1 / ε) + C_star * ε :=
  upper_bound_refined_of_semiconcave hm hX hK₀ hK₀X hμK₀ hμ_dens
    (isLocallySemiconcaveOnProduct_of_isC2OnProduct hX hc)
    hc.isChartDifferentiableOnProduct (hc.locallyLipschitzOn hX)

end MainTheorem

end Papers.arxiv_2307_03023
