module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Giulio Galise, Yannick
   Sire, "Nonlocal degenerate Isaacs operators: H&ouml;lder regularity", arXiv:2310.11111,
   https://arxiv.org/abs/2310.11111, DOI: https://doi.org/10.4310/mrl.260112002107. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticPDE.DirichletHolderSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2310_11111.IshiiLions

import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Topology.MetricSpace.Holder

/-!
# Interior Hölder Regularity for Nonlocal Degenerate Isaacs Equations

This module proves the quantitative interior $C^{0,\alpha}$ estimate and local Hölder regularity
(`u ∈ C^{0,α}_{loc}(Ω)`) for bounded viscosity solutions of $\mathcal{I} u = f$ in an open domain
$\Omega \subseteq \mathbb{R}^N$ when $s \in (s_0, 1)$, stated on canonical `TauCeti.HolderSpace`,
`Metric.setDist`, `MeasureTheory.supNorm`, and `MeasureTheory.eLpNorm` carriers under standard Lean
axioms.

## Main declarations

* `interiorHolderConst`, `interiorHolderConst_def`, `interiorHolderConst_pos`: explicit positive
  interior $C^{0,\alpha}$ bound $C(s, \mathrm{dist}(\omega, \partial\omega'),
  \|u\|_{L^\infty(\mathbb{R}^N)}, \|f\|_{L^\infty(\omega')})$.
* `setDist_frontier_pos`: positivity of `Metric.setDist ω (frontier ω')` for nonempty `ω ⊂⊂ ω'` in
  positive dimension.
* `holderOnWith_of_compactlyContained`: quantitative `HolderOnWith` estimate on compactly contained
  subdomains `ω ⊂⊂ ω' ⊂⊂ Ω`.
* `norm_holderSpace_le_interiorHolderConst`: canonical `TauCeti.HolderSpace` quantitative interior
  estimate `‖u‖_{C^{0,α}(ω)} ≤ C`.
* `local_holderOnWith_of_isViscositySolution`: local Hölder regularity on arbitrary compact subsets
  `K ⊆ Ω`.
* `exists_threshold_local_holder`, `exists_threshold_interior_holder_estimate`: existential
  threshold formulations of interior Hölder regularity and quantitative $C^{0,\alpha}(\omega)$
  bounds.

## Source correspondence

Read against `main.tex`:

* `\label{th1}`, `\label{eq6}`–`\label{eq11}`:
  `interiorHolderConst`, `holderOnWith_of_compactlyContained`,
  `norm_holderSpace_le_interiorHolderConst`, `local_holderOnWith_of_isViscositySolution`,
  `exists_threshold_local_holder`, `exists_threshold_interior_holder_estimate`.

## Formalization Notes

None.
-/

public section

namespace Metric

/-- Distance between two subsets of a pseudometric space, defined as the infimum of pairwise
distances. -/
noncomputable def setDist {α : Type*} [PseudoMetricSpace α] (s t : Set α) : ℝ :=
  sInf {d : ℝ | ∃ x ∈ s, ∃ y ∈ t, d = dist x y}

private theorem bddBelow_pairDist {α : Type*} [PseudoMetricSpace α] (s t : Set α) :
    BddBelow {d : ℝ | ∃ x ∈ s, ∃ y ∈ t, d = dist x y} :=
  ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact dist_nonneg⟩

private theorem setDist_le_dist {α : Type*} [PseudoMetricSpace α] {s t : Set α} {x y : α}
    (hx : x ∈ s) (hy : y ∈ t) : setDist s t ≤ dist x y :=
  csInf_le (bddBelow_pairDist s t) ⟨x, hx, y, hy, rfl⟩

theorem setDist_le_infDist_of_mem {α : Type*} [PseudoMetricSpace α] {s t : Set α} {x : α}
    (hx : x ∈ s) : setDist s t ≤ Metric.infDist x t := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp [setDist]
  · exact (Metric.le_infDist ht).mpr fun y hy ↦ setDist_le_dist hx hy

theorem setDist_closure_left {α : Type*} [PseudoMetricSpace α] (s t : Set α) :
    setDist (closure s) t = setDist s t := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [setDist]
  · rcases t.eq_empty_or_nonempty with rfl | ht
    · simp [setDist]
    · apply le_antisymm
      · refine csInf_le_csInf (bddBelow_pairDist (closure s) t) ?_ ?_
        · obtain ⟨x, hx⟩ := hs
          obtain ⟨y, hy⟩ := ht
          exact ⟨dist x y, x, hx, y, hy, rfl⟩
        · rintro _ ⟨x, hx, y, hy, rfl⟩
          exact ⟨x, subset_closure hx, y, hy, rfl⟩
      · refine le_csInf ?_ ?_
        · obtain ⟨x, hx⟩ := hs
          obtain ⟨y, hy⟩ := ht
          exact ⟨dist x y, x, subset_closure hx, y, hy, rfl⟩
        · rintro _ ⟨x, hx, y, hy, rfl⟩
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          obtain ⟨x', hx', hxx'⟩ := Metric.mem_closure_iff.mp hx ε hε
          calc setDist s t ≤ dist x' y := setDist_le_dist hx' hy
            _ ≤ dist x' x + dist x y := dist_triangle x' x y
            _ = dist x x' + dist x y := by rw [dist_comm]
            _ ≤ dist x y + ε := by linarith

end Metric

theorem IsCompact.setDist_pos_of_disjoint {α : Type*} [PseudoMetricSpace α] {s t : Set α}
    (hs : IsCompact s) (ht : IsClosed t) (hs_ne : s.Nonempty) (ht_ne : t.Nonempty)
    (hdisj : Disjoint s t) : 0 < Metric.setDist s t := by
  obtain ⟨x₀, hx₀, hmin⟩ := hs.exists_isMinOn hs_ne (Metric.continuous_infDist_pt t).continuousOn
  have hx₀_not : x₀ ∉ t := Set.disjoint_left.mp hdisj hx₀
  have hpos : 0 < Metric.infDist x₀ t :=
    (Metric.infDist_pos_iff_notMem_closure ht_ne).mp (by rwa [ht.closure_eq])
  refine lt_of_lt_of_le hpos (le_csInf ?_ ?_)
  · obtain ⟨x, hx⟩ := hs_ne
    obtain ⟨y, hy⟩ := ht_ne
    exact ⟨dist x y, x, hx, y, hy, rfl⟩
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact le_trans (hmin hx) (Metric.infDist_le_dist_of_mem hy)

namespace MeasureTheory

/-- Supremum norm of a real-valued function, defined as `sSup (Set.range fun x ↦ |u x|)`. -/
noncomputable def supNorm {E : Type*} (u : E → ℝ) : ℝ :=
  sSup (Set.range fun x ↦ |u x|)

theorem supNorm_nonneg {E : Type*} (u : E → ℝ) : 0 ≤ supNorm u :=
  Real.sSup_nonneg fun _ ⟨_, hx⟩ ↦ hx ▸ abs_nonneg _

theorem abs_le_supNorm {E : Type*} {u : E → ℝ}
    (hbdd : BddAbove (Set.range fun x ↦ |u x|)) (x : E) : |u x| ≤ supNorm u :=
  le_csSup hbdd ⟨x, rfl⟩

theorem supNorm_le {E : Type*} {u : E → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, |u x| ≤ C) :
    supNorm u ≤ C :=
  Real.sSup_le (fun _ ⟨x, hx⟩ ↦ hx ▸ h x) hC

/-- A real-valued function on a pseudometric space is globally Lipschitz. -/
def IsLip {X : Type*} [PseudoMetricSpace X] (f : X → ℝ) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : X, |f x - f y| ≤ L * dist x y

theorem isLip_iff {X : Type*} [PseudoMetricSpace X] {f : X → ℝ} :
    IsLip f ↔ ∃ L ≥ 0, ∀ x y : X, |f x - f y| ≤ L * dist x y :=
  Iff.rfl

theorem IsLip.continuous {X : Type*} [PseudoMetricSpace X] {f : X → ℝ} (hf : IsLip f) :
    Continuous f := by
  obtain ⟨L, hL, h⟩ := hf
  have hlip : LipschitzWith ⟨L, hL⟩ f :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq]; exact h x y
  exact hlip.continuous

end MeasureTheory

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2310_11111

/-! ### 1. Quantitative interior Hölder constant and geometric separation helpers -/

/-- Quantitative interior $C^{0,\alpha}$ constant `C(s, d, U, F) > 0` depending only on the
fractional order `s`, the boundary separation `d = dist(ω, ∂ω')`, `U = ‖u‖_{L^∞(ℝ^N)}`, and
`F = ‖f‖_{L^∞(ω')}`. -/
noncomputable def interiorHolderConst (s d U F : ℝ) : ℝ :=
  let ε₀ := min (max d 0 / 3) (1 / Real.sqrt (1 + 2 * max F 0))
  max U 0 + ishiiLionsThresholdM s ε₀ (max U 0)

/-- Definitional formula for `interiorHolderConst`. -/
theorem interiorHolderConst_def (s d U F : ℝ) :
    interiorHolderConst s d U F =
      max U 0 + ishiiLionsThresholdM s
        (min (max d 0 / 3) (1 / Real.sqrt (1 + 2 * max F 0))) (max U 0) := by
  rfl

/-- `interiorHolderConst s d U F` is strictly positive for all real arguments `s`, `d`, `U`, `F`. -/
theorem interiorHolderConst_pos (s d U F : ℝ) : 0 < interiorHolderConst s d U F := by
  rw [interiorHolderConst_def]
  exact add_pos_of_nonneg_of_pos (le_max_right _ _) (ishiiLionsThresholdM_pos _ _ _)

/-- If `ω ⊂⊂ ω'` in `ℝ^N` with `N ≥ 1`, `ω` nonempty, `ω'` open, and `closure ω'` compact, then
the distance `Metric.setDist ω (frontier ω')` is strictly positive. -/
theorem setDist_frontier_pos {N : ℕ} (hN : 0 < N) {ω ω' : Set (EuclideanSpace ℝ (Fin N))}
    (hω_ne : ω.Nonempty) (hω'_open : IsOpen ω') (hω_sub : closure ω ⊆ ω')
    (hω'_cpt : IsCompact (closure ω')) :
    0 < Metric.setDist ω (frontier ω') := by
  have hω_cpt : IsCompact (closure ω) :=
    hω'_cpt.of_isClosed_subset isClosed_closure (hω_sub.trans subset_closure)
  have hω'_ne : ω'.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hω_ne
    exact ⟨x₀, hω_sub (subset_closure hx₀)⟩
  have hω'_compl_ne : ω'ᶜ.Nonempty := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hω'_cpt.isBounded
    let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ 1
    let p : EuclideanSpace ℝ (Fin N) := (max R 0 + 1) • e₀
    refine ⟨p, fun hp ↦ ?_⟩
    have hp_ball := hR (subset_closure hp)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (by positivity), show ‖e₀‖ = 1 by simp [e₀], mul_one] at hp_ball
    linarith [le_max_left R 0]
  have hfr_ne : (frontier ω').Nonempty := by
    by_contra hfr_emp
    rw [Set.not_nonempty_iff_eq_empty] at hfr_emp
    have hcl_sub : closure ω' ⊆ ω' := by
      intro x hx
      by_contra hx_not
      have hmem : x ∈ frontier ω' := ⟨hx, by rwa [hω'_open.interior_eq]⟩
      rw [hfr_emp] at hmem
      exact hmem
    have hclopen : IsClopen ω' := ⟨closure_subset_iff_isClosed.mp hcl_sub, hω'_open⟩
    rcases isClopen_iff.mp hclopen with rfl | rfl
    · exact Set.not_nonempty_empty hω'_ne
    · simp at hω'_compl_ne
  have hdisj : Disjoint (closure ω) (frontier ω') :=
    Set.disjoint_left.mpr fun x hx hfr ↦ hfr.2 (by rw [hω'_open.interior_eq]; exact hω_sub hx)
  rw [← Metric.setDist_closure_left]
  exact hω_cpt.setDist_pos_of_disjoint isClosed_frontier hω_ne.closure hfr_ne hdisj

private lemma supNorm_bounds {E : Type*} {u : E → ℝ}
    (hu_bdd : Bornology.IsBounded (Set.range u)) :
    0 ≤ MeasureTheory.supNorm u ∧ ∀ x, |u x| ≤ MeasureTheory.supNorm u := by
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hu_bdd
  have hbdd : BddAbove (Set.range fun x ↦ |u x|) := ⟨B, by
    rintro _ ⟨x, rfl⟩
    simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hB ⟨x, rfl⟩⟩
  exact ⟨MeasureTheory.supNorm_nonneg u, MeasureTheory.abs_le_supNorm hbdd⟩

private lemma eLpNorm_top_bounds {N : ℕ} {Ω ω' : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ContinuousOn f Ω) (hω'_open : IsOpen ω')
    (hω'_cpt : IsCompact (closure ω')) (hω'_sub : closure ω' ⊆ Ω) :
    0 ≤ (MeasureTheory.eLpNorm f ∞ (volume.restrict ω')).toReal ∧
      ∀ x ∈ ω', |f x| ≤ (MeasureTheory.eLpNorm f ∞ (volume.restrict ω')).toReal := by
  set F : ℝ := (MeasureTheory.eLpNorm f ∞ (volume.restrict ω')).toReal
  refine ⟨ENNReal.toReal_nonneg, fun x₀ hx₀ ↦ ?_⟩
  have hcont_cl : ContinuousOn f (closure ω') := hf.mono hω'_sub
  obtain ⟨B, hB⟩ := hω'_cpt.exists_bound_of_continuousOn hcont_cl
  have hf_aesm : AEStronglyMeasurable f (volume.restrict ω') :=
    (hcont_cl.mono subset_closure).aestronglyMeasurable hω'_open.measurableSet
  have hf_bdd : MeasureTheory.MemLp f ∞ (volume.restrict ω') :=
    MeasureTheory.memLp_top_of_bound hf_aesm B
      (ae_restrict_of_forall_mem hω'_open.measurableSet fun x hx ↦ hB x (subset_closure hx))
  by_contra! hlt
  have hcont_abs : ContinuousAt (fun x ↦ |f x|) x₀ :=
    continuous_abs.continuousAt.comp
      ((hcont_cl.mono subset_closure).continuousAt (hω'_open.mem_nhds hx₀))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp <|
    Filter.inter_mem (hω'_open.mem_nhds hx₀) (hcont_abs.preimage_mem_nhds (Ioi_mem_nhds hlt))
  have hball_sub : Metric.ball x₀ r ⊆ ω' := fun x hx ↦ (hball hx).1
  have hpos_meas : (volume.restrict ω') (Metric.ball x₀ r) ≠ 0 := by
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet, inter_eq_left.mpr hball_sub]
    exact Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr hr)
  have hae : ∀ᵐ x ∂(volume.restrict ω'),
      ‖f x‖ₑ ≤ MeasureTheory.eLpNorm f ∞ (volume.restrict ω') := by
    rw [MeasureTheory.eLpNorm_exponent_top hf_bdd.aestronglyMeasurable]
    exact MeasureTheory.ae_le_eLpNormEssSup
  have hsub_null : Metric.ball x₀ r ⊆
      {x | ¬ ‖f x‖ₑ ≤ MeasureTheory.eLpNorm f ∞ (volume.restrict ω')} := fun x hx hle ↦ by
    have hFx : F < |f x| := (hball hx).2
    have hle_real : |f x| ≤ F := by
      have htr := ENNReal.toReal_mono hf_bdd.eLpNorm_lt_top.ne hle
      simpa only [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), F] using htr
    linarith
  exact hpos_meas (measure_mono_null hsub_null (ae_iff.mp hae))

private lemma closedBall_subset_of_lt_setDist_frontier {N : ℕ}
    {ω ω' : Set (EuclideanSpace ℝ (Fin N))} {z₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ}
    (hz₀ : z₀ ∈ ω) (hω_sub : closure ω ⊆ ω') (hr : r < Metric.setDist ω (frontier ω')) :
    Metric.closedBall z₀ r ⊆ ω' := by
  intro w hw
  by_contra hw_not
  have hz₀_mem : z₀ ∈ ω' := hω_sub (subset_closure hz₀)
  have h1 : Metric.setDist ω (frontier ω') ≤ PaperLib.Metric.domainDist ω' z₀ := by
    rw [domainDist_eq_infDist_frontier_of_mem hz₀_mem]
    exact Metric.setDist_le_infDist_of_mem hz₀
  have h2 : PaperLib.Metric.domainDist ω' z₀ ≤ dist z₀ w :=
    PaperLib.Metric.domainDist_le_dist_of_notMem hw_not
  have hw_dist : dist z₀ w ≤ r := by rw [dist_comm]; exact Metric.mem_closedBall.mp hw
  linarith

/-! ### 2. Quantitative interior Hölder estimate and local Hölder regularity -/

/-- Quantitative interior Hölder regularity estimate for bounded viscosity solutions of
$\mathcal{I} u = f$ in `Ω`: when `s ∈ (thresholdS0, 1)` and `ω ⊂⊂ ω' ⊂⊂ Ω`, `u` is
`holderExpOf s`-Hölder on `ω` with `MeasureTheory.supNorm u + K ≤ interiorHolderConst s
(Metric.setDist ω (frontier ω')) (MeasureTheory.supNorm u)
(MeasureTheory.eLpNorm f ∞ (volume.restrict ω')).toReal`. -/
theorem holderOnWith_of_compactlyContained {N : ℕ} {s : ℝ}
    (hs₀ : thresholdS0 < s) (hs₁ : s < 1)
    {Ω ω ω' : Set (EuclideanSpace ℝ (Fin N))} {f u : EuclideanSpace ℝ (Fin N) → ℝ}
    (_hΩ : IsOpen Ω) (hf : ContinuousOn f Ω) (hu_bdd : Bornology.IsBounded (Set.range u))
    (hu : IsViscositySolution s Ω f u) (hω'_open : IsOpen ω') (hω_sub : closure ω ⊆ ω')
    (hω'_cpt : IsCompact (closure ω')) (hω'_sub : closure ω' ⊆ Ω) :
    ∃ K : ℝ≥0, HolderOnWith K (holderExpOf s).toNNReal u ω ∧
      (∀ x ∈ ω, |u x| ≤ MeasureTheory.supNorm u) ∧
      MeasureTheory.supNorm u + (K : ℝ) ≤
        interiorHolderConst s (Metric.setDist ω (frontier ω')) (MeasureTheory.supNorm u)
          (MeasureTheory.eLpNorm f ∞ (volume.restrict ω')).toReal := by
  set d := Metric.setDist ω (frontier ω')
  set U_norm := MeasureTheory.supNorm u
  set F_norm := (MeasureTheory.eLpNorm f ∞ (volume.restrict ω')).toReal
  obtain ⟨hU_nonneg, hU_le⟩ := supNorm_bounds hu_bdd
  have htriv_bound : U_norm + ((0 : ℝ≥0) : ℝ) ≤ interiorHolderConst s d U_norm F_norm := by
    rw [NNReal.coe_zero, add_zero, interiorHolderConst_def, max_eq_left hU_nonneg]
    linarith [ishiiLionsThresholdM_pos s (min (max d 0 / 3) (1 / Real.sqrt (1 + 2 * max F_norm 0)))
      U_norm]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hsub : ω.Subsingleton := fun x _ y _ ↦ Subsingleton.elim x y
    exact ⟨0, hsub.holderOnWith 0 _ u, fun x _ ↦ hU_le x, htriv_bound⟩
  · rcases ω.eq_empty_or_nonempty with rfl | hω_ne
    · exact ⟨0, holderOnWith_empty 0 _ u, fun x hx ↦ False.elim hx, htriv_bound⟩
    · have hd_pos : 0 < d := setDist_frontier_pos hN hω_ne hω'_open hω_sub hω'_cpt
      obtain ⟨hF_nonneg, hF_le⟩ := eLpNorm_top_bounds hf hω'_open hω'_cpt hω'_sub
      set ε₀ : ℝ := min (d / 3) (1 / Real.sqrt (1 + 2 * F_norm))
      have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
      have hε₀_le : ε₀ ≤ 1 / Real.sqrt (1 + 2 * F_norm) := min_le_right _ _
      have h2ε₀_lt_d : 2 * ε₀ < d := by
        linarith [min_le_left (d / 3) (1 / Real.sqrt (1 + 2 * F_norm))]
      set α : ℝ := holderExpOf s
      have hα_pos : 0 < α := holderExpOf_pos hs₀ hs₁
      set M : ℝ := ishiiLionsThresholdM s ε₀ U_norm
      have hM_pos : 0 < M := ishiiLionsThresholdM_pos s ε₀ U_norm
      have hM_short : 2 * U_norm / ε₀ ^ α ≤ M :=
        two_mul_div_rpow_le_ishiiLionsThresholdM hε₀_pos hU_nonneg
      have hM_large := ishiiLions_large_cond_of_le hs₀ hs₁ hε₀_pos hU_nonneg le_rfl
      set L : ℝ := 2 * U_norm / ε₀ ^ 2
      have hL_nonneg : 0 ≤ L := by positivity
      have hphi_nonpos : ∀ z₀ ∈ ω, ∀ x y : EuclideanSpace ℝ (Fin N),
          u x - u y - M * ‖x - y‖ ^ α - L * ‖x - z₀‖ ^ 2 ≤ 0 := by
        intro z₀ hz₀ x₁ y₁
        by_contra hpos
        push Not at hpos
        let φ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ :=
          fun p ↦ u p.1 - u p.2 - M * ‖p.1 - p.2‖ ^ α - L * ‖p.1 - z₀‖ ^ 2
        have hout_nonpos : ∀ x y : EuclideanSpace ℝ (Fin N),
            (ε₀ ≤ ‖x - z₀‖ ∨ ε₀ ≤ ‖x - y‖) → φ (x, y) ≤ 0 := by
          rintro x y (hxz | hxy)
          · have hsq : ε₀ ^ 2 ≤ ‖x - z₀‖ ^ 2 := pow_le_pow_left₀ hε₀_pos.le hxz 2
            have hL_ge : 2 * U_norm ≤ L * ‖x - z₀‖ ^ 2 := by
              calc 2 * U_norm = L * ε₀ ^ 2 := by
                    dsimp only [L]; exact (div_mul_cancel₀ _ (sq_pos_of_pos hε₀_pos).ne').symm
                _ ≤ L * ‖x - z₀‖ ^ 2 := mul_le_mul_of_nonneg_left hsq hL_nonneg
            have hM_nonneg : 0 ≤ M * ‖x - y‖ ^ α :=
              mul_nonneg hM_pos.le (Real.rpow_nonneg (norm_nonneg _) _)
            have hudiff : u x - u y ≤ 2 * U_norm := by
              linarith [(abs_le.mp (hU_le x)).2, (abs_le.mp (hU_le y)).1]
            dsimp only [φ]; linarith
          · have hrpow : ε₀ ^ α ≤ ‖x - y‖ ^ α := Real.rpow_le_rpow hε₀_pos.le hxy hα_pos.le
            have hM_ge : 2 * U_norm ≤ M * ‖x - y‖ ^ α := by
              calc 2 * U_norm ≤ M * ε₀ ^ α :=
                    (div_le_iff₀ (Real.rpow_pos_of_pos hε₀_pos _)).mp hM_short
                _ ≤ M * ‖x - y‖ ^ α := mul_le_mul_of_nonneg_left hrpow hM_pos.le
            have hL_ge0 : 0 ≤ L * ‖x - z₀‖ ^ 2 := mul_nonneg hL_nonneg (sq_nonneg _)
            have hudiff : u x - u y ≤ 2 * U_norm := by
              linarith [(abs_le.mp (hU_le x)).2, (abs_le.mp (hU_le y)).1]
            dsimp only [φ]; linarith
        have hx₁_lt : ‖x₁ - z₀‖ < ε₀ := by
          by_contra hge; exact not_le.mpr hpos (hout_nonpos x₁ y₁ (Or.inl (not_lt.mp hge)))
        have hxy₁_lt : ‖x₁ - y₁‖ < ε₀ := by
          by_contra hge; exact not_le.mpr hpos (hout_nonpos x₁ y₁ (Or.inr (not_lt.mp hge)))
        have hy₁_le : ‖y₁ - z₀‖ ≤ 2 * ε₀ := by
          calc ‖y₁ - z₀‖ = ‖(y₁ - x₁) + (x₁ - z₀)‖ := by congr 1; abel
            _ ≤ ‖y₁ - x₁‖ + ‖x₁ - z₀‖ := norm_add_le _ _
            _ = ‖x₁ - y₁‖ + ‖x₁ - z₀‖ := by rw [norm_sub_rev]
            _ ≤ 2 * ε₀ := by linarith
        set K_prod : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :=
          Metric.closedBall z₀ ε₀ ×ˢ Metric.closedBall z₀ (2 * ε₀)
        have hball_ω' : Metric.closedBall z₀ (2 * ε₀) ⊆ ω' :=
          closedBall_subset_of_lt_setDist_frontier hz₀ hω_sub h2ε₀_lt_d
        have hball1_ω' : Metric.closedBall z₀ ε₀ ⊆ ω' :=
          (Metric.closedBall_subset_closedBall (by linarith)).trans hball_ω'
        have hω'_Ω : ω' ⊆ Ω := subset_closure.trans hω'_sub
        have hu_cont : ContinuousOn u Ω := hu.continuousOn
        have hφ_cont : ContinuousOn φ K_prod := by
          have hu1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
              u p.1) K_prod :=
            (hu_cont.mono (hball1_ω'.trans hω'_Ω)).comp continuousOn_fst (fun _ hp ↦ hp.1)
          have hu2 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
              u p.2) K_prod :=
            (hu_cont.mono (hball_ω'.trans hω'_Ω)).comp continuousOn_snd (fun _ hp ↦ hp.2)
          have htermM : Continuous (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
              M * ‖p.1 - p.2‖ ^ α) :=
            continuous_const.mul
              (((continuous_fst.sub continuous_snd).norm).rpow_const fun _ ↦ Or.inr hα_pos.le)
          have htermL : Continuous (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
              L * ‖p.1 - z₀‖ ^ 2) :=
            continuous_const.mul (((continuous_fst.sub continuous_const).norm).pow 2)
          exact ((hu1.sub hu2).sub htermM.continuousOn).sub htermL.continuousOn
        have hp₁_mem : (x₁, y₁) ∈ K_prod := by
          refine ⟨?_, ?_⟩ <;> rw [Metric.mem_closedBall, dist_eq_norm]
          · exact hx₁_lt.le
          · exact hy₁_le
        have hK_cpt : IsCompact K_prod :=
          (isCompact_closedBall z₀ ε₀).prod (isCompact_closedBall z₀ (2 * ε₀))
        obtain ⟨⟨x_bar, y_bar⟩, hbar_mem, hbar_max⟩ :=
          hK_cpt.exists_isMaxOn ⟨(x₁, y₁), hp₁_mem⟩ hφ_cont
        have hbar_pos : 0 < φ (x_bar, y_bar) := hpos.trans_le (hbar_max hp₁_mem)
        have hglobal_max : ∀ x y, φ (x, y) ≤ φ (x_bar, y_bar) := by
          intro x y
          by_cases hmem : (x, y) ∈ K_prod
          · exact hbar_max hmem
          · refine (hout_nonpos x y ?_).trans hbar_pos.le
            by_contra hboth
            push Not at hboth
            apply hmem
            refine ⟨?_, ?_⟩ <;> rw [Metric.mem_closedBall, dist_eq_norm]
            · exact hboth.1.le
            · calc ‖y - z₀‖ = ‖(y - x) + (x - z₀)‖ := by congr 1; abel
                _ ≤ ‖y - x‖ + ‖x - z₀‖ := norm_add_le _ _
                _ = ‖x - y‖ + ‖x - z₀‖ := by rw [norm_sub_rev]
                _ ≤ 2 * ε₀ := by linarith [hboth.1, hboth.2]
        have hxy_bar_lt : ‖x_bar - y_bar‖ < ε₀ := by
          by_contra hge
          exact not_le.mpr hbar_pos (hout_nonpos x_bar y_bar (Or.inr (not_lt.mp hge)))
        have hne : x_bar ≠ y_bar := by
          intro heq
          subst heq
          have h0 : φ (x_bar, x_bar) ≤ 0 := by
            dsimp only [φ]
            rw [sub_self, sub_self, norm_zero, Real.zero_rpow hα_pos.ne', mul_zero, sub_zero]
            linarith [mul_nonneg hL_nonneg (sq_nonneg ‖x_bar - z₀‖)]
          linarith
        have hx_bar_ω' : x_bar ∈ ω' := hball1_ω' hbar_mem.1
        have hy_bar_ω' : y_bar ∈ ω' := hball_ω' hbar_mem.2
        exact not_ishii_lions_doubling_max hs₀ hs₁ hu hU_nonneg hU_le hF_nonneg hε₀_pos hε₀_le
          hL_nonneg le_rfl hM_pos hM_large (hω'_Ω hx_bar_ω') (hω'_Ω hy_bar_ω')
          (hF_le x_bar hx_bar_ω') (hF_le y_bar hy_bar_ω') hne hxy_bar_lt hglobal_max
      let K : ℝ≥0 := M.toNNReal
      have hK_coe : (K : ℝ) = M := Real.coe_toNNReal M hM_pos.le
      have hα_coe : ((α.toNNReal : ℝ≥0) : ℝ) = α := Real.coe_toNNReal α hα_pos.le
      refine ⟨K, holderOnWith_iff_dist_le.mpr fun x hx y hy ↦ ?_, fun x _ ↦ hU_le x, ?_⟩
      · rw [Real.dist_eq, hK_coe, hα_coe, dist_eq_norm]
        have h1 := hphi_nonpos x hx x y
        have h2 := hphi_nonpos y hy y x
        rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at h1 h2
        rw [norm_sub_rev y x] at h2
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      · rw [hK_coe, interiorHolderConst_def, max_eq_left hd_pos.le, max_eq_left hU_nonneg,
          max_eq_left hF_nonneg]

/-- Canonical `TauCeti.HolderSpace` quantitative interior estimate: for
`s ∈ (thresholdS0, 1)` and `ω ⊂⊂ ω' ⊂⊂ Ω`, the restriction of `u` to `ω` defines an element of
`TauCeti.HolderSpace (holderExpOf s).toNNReal ω ℝ` whose norm is bounded by
`interiorHolderConst s (Metric.setDist ω (frontier ω')) (MeasureTheory.supNorm u)
(MeasureTheory.eLpNorm f ∞ (volume.restrict ω')).toReal`. -/
theorem norm_holderSpace_le_interiorHolderConst {N : ℕ} {s : ℝ}
    (hs₀ : thresholdS0 < s) (hs₁ : s < 1)
    {Ω ω ω' : Set (EuclideanSpace ℝ (Fin N))} {f u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω) (hu_bdd : Bornology.IsBounded (Set.range u))
    (hu : IsViscositySolution s Ω f u) (hω'_open : IsOpen ω') (hω_sub : closure ω ⊆ ω')
    (hω'_cpt : IsCompact (closure ω')) (hω'_sub : closure ω' ⊆ Ω) :
    ∃ u_hol : TauCeti.HolderSpace (holderExpOf s).toNNReal ω ℝ,
      (∀ x : ω, u_hol x = u x.1) ∧
        ‖u_hol‖ ≤
          interiorHolderConst s (Metric.setDist ω (frontier ω')) (MeasureTheory.supNorm u)
            (MeasureTheory.eLpNorm f ∞ (volume.restrict ω')).toReal := by
  obtain ⟨K, hH, hbdd, hsum⟩ := holderOnWith_of_compactlyContained hs₀ hs₁ hΩ hf hu_bdd hu
    hω'_open hω_sub hω'_cpt hω'_sub
  have hU_nonneg : 0 ≤ MeasureTheory.supNorm u := MeasureTheory.supNorm_nonneg u
  have hα_pos : 0 < (holderExpOf s).toNNReal :=
    Real.toNNReal_pos.mpr (holderExpOf_pos hs₀ hs₁)
  have hbdd_norm : ∀ x ∈ ω, ‖u x‖ ≤ MeasureTheory.supNorm u := fun x hx ↦ by
    rw [Real.norm_eq_abs]; exact hbdd x hx
  refine ⟨TauCeti.PDE.holderSpaceOfHolderOnWith hα_pos u hbdd_norm hH,
    TauCeti.PDE.holderSpaceOfHolderOnWith_apply hα_pos u hbdd_norm hH,
    (TauCeti.PDE.norm_holderSpaceOfHolderOnWith_le hα_pos u hU_nonneg hbdd_norm hH).trans hsum⟩

/-- Local Hölder regularity (`u ∈ C^{0,α}_{loc}(Ω)`) for bounded viscosity solutions of
$\mathcal{I} u = f$ in an open set `Ω` when `s ∈ (thresholdS0, 1)`: on every compact subset
`K ⊆ Ω`, `u` is `(holderExpOf s)`-Hölder continuous. -/
theorem local_holderOnWith_of_isViscositySolution {N : ℕ} {s : ℝ}
    (hs₀ : thresholdS0 < s) (hs₁ : s < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {f u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω) (hu_bdd : Bornology.IsBounded (Set.range u))
    (hu : IsViscositySolution s Ω f u) {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK : IsCompact K) (hK_sub : K ⊆ Ω) :
    ∃ C : ℝ≥0, HolderOnWith C (holderExpOf s).toNNReal u K := by
  rcases K.eq_empty_or_nonempty with rfl | _hK_ne
  · exact ⟨0, holderOnWith_empty 0 _ u⟩
  · obtain ⟨δ, hδ_pos, hδ_sub⟩ := hK.exists_cthickening_subset_open hΩ hK_sub
    set ω' : Set (EuclideanSpace ℝ (Fin N)) := Metric.thickening δ K
    have hω'_open : IsOpen ω' := Metric.isOpen_thickening
    have hω_sub : closure K ⊆ ω' := by
      rw [hK.isClosed.closure_eq]; exact Metric.self_subset_thickening hδ_pos K
    have hcthick_cpt : IsCompact (Metric.cthickening δ K) :=
      Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening
        hK.isBounded.cthickening
    have hω'_cpt : IsCompact (closure ω') :=
      hcthick_cpt.of_isClosed_subset isClosed_closure
        (Metric.closure_thickening_subset_cthickening δ K)
    have hω'_sub : closure ω' ⊆ Ω :=
      (Metric.closure_thickening_subset_cthickening δ K).trans hδ_sub
    obtain ⟨C, hH, _, _⟩ := holderOnWith_of_compactlyContained hs₀ hs₁ hΩ hf hu_bdd hu
      hω'_open hω_sub hω'_cpt hω'_sub
    exact ⟨C, hH⟩

/-- Existential threshold formulation of local interior Hölder regularity: there exists
`s₀ ∈ (1/2, 1)` such that for every dimension `N`, every `s ∈ (s₀, 1)`, and every bounded
viscosity solution `u` of $\mathcal{I} u = f$ in an open set `Ω` with continuous `f`, there exists
`α = α(s) ∈ (0, 1)` such that `u` is `α`-Hölder continuous on every compact subset `K ⊆ Ω`. -/
theorem exists_threshold_local_holder :
    ∃ s₀ ∈ Set.Ioo (1 / 2 : ℝ) 1,
      ∀ (N : ℕ) {s : ℝ}, s ∈ Set.Ioo s₀ 1 →
        ∀ {Ω : Set (EuclideanSpace ℝ (Fin N))} {f u : EuclideanSpace ℝ (Fin N) → ℝ},
          IsOpen Ω → ContinuousOn f Ω → Bornology.IsBounded (Set.range u) →
          IsViscositySolution s Ω f u →
          ∃ α ∈ Set.Ioo (0 : ℝ) 1,
            ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ Ω →
              ∃ C : ℝ≥0, HolderOnWith C α.toNNReal u K := by
  refine ⟨thresholdS0, thresholdS0_mem_Ioo, fun N s hs Ω f u hΩ hf hu_bdd hu ↦ ?_⟩
  refine ⟨holderExpOf s, ⟨holderExpOf_pos hs.1 hs.2, holderExpOf_lt_one hs.1 hs.2⟩,
    fun K hK hK_sub ↦ local_holderOnWith_of_isViscositySolution hs.1 hs.2 hΩ hf hu_bdd hu hK hK_sub⟩

/-- Full two-part existential statement of interior Hölder regularity: there exist `s₀ ∈ (1/2, 1)`,
an exponent map `α : ℝ → ℝ` with `α(s) ∈ (0, 1)` for `s ∈ (s₀, 1)`, and a strictly positive
constant function `C(s, d, U, F) > 0` such that for every dimension `N`, every `s ∈ (s₀, 1)`, and
every bounded viscosity solution `u` of $\mathcal{I} u = f$ in an open set `Ω` with `f ∈ C(Ω)`, `u`
is `α(s)`-Hölder on every compact `K ⊆ Ω` and satisfies
`‖u‖_{C^{0,α(s)}(ω)} ≤ C(s, dist(ω, ∂ω'), ‖u‖_{L^∞(ℝ^N)}, ‖f‖_{L^∞(ω')})`
for every `ω ⊂⊂ ω' ⊂⊂ Ω`. -/
theorem exists_threshold_interior_holder_estimate :
    ∃ s₀ ∈ Set.Ioo (1 / 2 : ℝ) 1,
      ∃ (α : ℝ → ℝ) (C : ℝ → ℝ → ℝ → ℝ → ℝ),
        (∀ s d U F, 0 < C s d U F) ∧
        (∀ s ∈ Set.Ioo s₀ 1, α s ∈ Set.Ioo (0 : ℝ) 1) ∧
        ∀ (N : ℕ) {s : ℝ}, s ∈ Set.Ioo s₀ 1 →
          ∀ {Ω : Set (EuclideanSpace ℝ (Fin N))} {f u : EuclideanSpace ℝ (Fin N) → ℝ},
            IsOpen Ω → ContinuousOn f Ω → Bornology.IsBounded (Set.range u) →
            IsViscositySolution s Ω f u →
            (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ Ω →
              ∃ M : ℝ≥0, HolderOnWith M (α s).toNNReal u K) ∧
            (∀ {ω ω' : Set (EuclideanSpace ℝ (Fin N))},
              IsOpen ω' → closure ω ⊆ ω' → IsCompact (closure ω') → closure ω' ⊆ Ω →
              ∃ u_hol : TauCeti.HolderSpace (α s).toNNReal ω ℝ,
                (∀ x : ω, u_hol x = u x.1) ∧
                ‖u_hol‖ ≤ C s (Metric.setDist ω (frontier ω')) (MeasureTheory.supNorm u)
                  (MeasureTheory.eLpNorm f ∞ (volume.restrict ω')).toReal) := by
  refine ⟨thresholdS0, thresholdS0_mem_Ioo, holderExpOf, interiorHolderConst,
    interiorHolderConst_pos,
    fun s hs ↦ ⟨holderExpOf_pos hs.1 hs.2, holderExpOf_lt_one hs.1 hs.2⟩,
    fun N s hs Ω f u hΩ hf hu_bdd hu ↦
      ⟨fun K hK hK_sub ↦
        local_holderOnWith_of_isViscositySolution hs.1 hs.2 hΩ hf hu_bdd hu hK hK_sub,
      fun hω'_open hω_sub hω'_cpt hω'_sub ↦
        norm_holderSpace_le_interiorHolderConst hs.1 hs.2 hΩ hf hu_bdd hu
          hω'_open hω_sub hω'_cpt hω'_sub⟩⟩

end Papers.arxiv_2310_11111
