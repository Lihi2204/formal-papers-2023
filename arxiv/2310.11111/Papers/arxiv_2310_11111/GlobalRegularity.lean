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

public import PaperLib.Analysis.BoundaryGreen.DistanceCollar
public import PaperLib.Analysis.EllipticPDE.DirichletHolderSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2310_11111.BoundaryBarriers
public import Papers.arxiv_2310_11111.InteriorRegularity

import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Topology.MetricSpace.Holder

/-!
# Global Hölder Regularity for the Exterior Dirichlet Problem

This module proves global Hölder regularity up to the boundary
($u \in C^{0,\alpha}(\overline{\Omega})$) for viscosity solutions of the homogeneous exterior
Dirichlet problem $\mathcal{I} u = f$ in a bounded $C^2$ domain $\Omega \subseteq \mathbb{R}^N$,
$u = 0$ in $\mathbb{R}^N \setminus \Omega$, when $s \in (s_0, 1)$ and
$f \in C(\Omega) \cap L^\infty(\Omega)$, stated on canonical `HolderWith`, `HolderOnWith`, and
`TauCeti.HolderSpace` carriers under standard Lean axioms.

## Main declarations

* `holderWith_of_isDirichletViscositySolution`: global `HolderWith` estimate on $\mathbb{R}^N$ for
  Dirichlet viscosity solutions when $s \in (s_0, 1)$.
* `holderOnWith_closure_of_isDirichletViscositySolution`: `HolderOnWith` estimate on `closure Ω`.
* `exists_holderSpace_closure_of_isDirichletViscositySolution`: canonical `TauCeti.HolderSpace`
  regularity on `closure Ω` with exponent `(holderExpOf s).toNNReal`.
* `exists_holder_closure_of_isDirichletViscositySolution`: existential global Hölder regularity
  theorem asserting $u|_{\overline{\Omega}} \in C^{0,\alpha}(\overline{\Omega})$ for some
  $\alpha \in (0, 1)$.

## Source correspondence

Read against `main.tex`:

* `\label{eqDir2}`, `\label{eq1th3}`–`\label{eq5th3}`:
  `holderWith_of_isDirichletViscositySolution`,
  `holderOnWith_closure_of_isDirichletViscositySolution`,
  `exists_holderSpace_closure_of_isDirichletViscositySolution`,
  `exists_holder_closure_of_isDirichletViscositySolution`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory PaperLib Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2310_11111

private lemma supNorm_bounds {E : Type*} {u : E → ℝ}
    (hu_bdd : Bornology.IsBounded (Set.range u)) :
    0 ≤ MeasureTheory.supNorm u ∧ ∀ x, |u x| ≤ MeasureTheory.supNorm u := by
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hu_bdd
  have hbdd : BddAbove (Set.range fun x ↦ |u x|) := ⟨B, by
    rintro _ ⟨x, rfl⟩
    simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hB ⟨x, rfl⟩⟩
  exact ⟨MeasureTheory.supNorm_nonneg u, MeasureTheory.abs_le_supNorm hbdd⟩

private lemma eLpNorm_top_bounds {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hΩ : IsOpen Ω) (hf_cont : ContinuousOn f Ω)
    (hf_bdd : MeasureTheory.MemLp f ∞ (volume.restrict Ω)) :
    0 ≤ (MeasureTheory.eLpNorm f ∞ (volume.restrict Ω)).toReal ∧
      ∀ x ∈ Ω, |f x| ≤ (MeasureTheory.eLpNorm f ∞ (volume.restrict Ω)).toReal := by
  set F : ℝ := (MeasureTheory.eLpNorm f ∞ (volume.restrict Ω)).toReal
  refine ⟨ENNReal.toReal_nonneg, fun x₀ hx₀ ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hcont_abs : ContinuousAt (fun x ↦ |f x|) x₀ :=
    (hf_cont.continuousAt (hΩ.mem_nhds hx₀)).abs
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp <|
    Filter.inter_mem (hΩ.mem_nhds hx₀) (hcont_abs.preimage_mem_nhds (Ioi_mem_nhds hlt))
  have hball_sub_Ω : Metric.ball x₀ r ⊆ Ω := fun x hx ↦ (hball hx).1
  have hpos_meas : (volume.restrict Ω) (Metric.ball x₀ r) ≠ 0 := by
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet, inter_eq_left.mpr hball_sub_Ω]
    exact Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr hr)
  have hae : ∀ᵐ x ∂(volume.restrict Ω),
      ‖f x‖ₑ ≤ MeasureTheory.eLpNorm f ∞ (volume.restrict Ω) := by
    rw [MeasureTheory.eLpNorm_exponent_top hf_bdd.aestronglyMeasurable]
    exact MeasureTheory.ae_le_eLpNormEssSup
  have hsub_null : Metric.ball x₀ r ⊆
      {x | ¬ ‖f x‖ₑ ≤ MeasureTheory.eLpNorm f ∞ (volume.restrict Ω)} := fun x hx hle ↦ by
    have hFx : F < |f x| := (hball hx).2
    have hle_real : |f x| ≤ F := by
      have htr := ENNReal.toReal_mono hf_bdd.eLpNorm_lt_top.ne hle
      simpa only [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), F] using htr
    linarith
  exact hpos_meas (measure_mono_null hsub_null (ae_iff.mp hae))

/-- Global `(holderExpOf s)`-Hölder regularity on $\mathbb{R}^N$ for viscosity solutions of the
homogeneous exterior Dirichlet problem $\mathcal{I} u = f$ in a bounded $C^2$ domain `Ω`,
$u = 0$ in $\mathbb{R}^N \setminus \Omega$, with $s \in (s_0, 1)$ and
$f \in C(\Omega) \cap L^\infty(\Omega)$. -/
theorem holderWith_of_isDirichletViscositySolution {N : ℕ} {hN : 0 < N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : PDE.IsC2Domain hN Ω) {s : ℝ}
    (hs₀ : thresholdS0 < s) (hs₁ : s < 1) {f u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_cont : ContinuousOn f Ω) (hf_bdd : MeasureTheory.MemLp f ∞ (volume.restrict Ω))
    (hu : IsDirichletViscositySolution s Ω f u) :
    ∃ K : ℝ≥0, HolderWith K (holderExpOf s).toNNReal u := by
  obtain ⟨hu_cont, hu_sol, hu_ext⟩ := (isDirichletViscositySolution_iff s Ω f u).mp hu
  have hu_bdd : Bornology.IsBounded (Set.range u) := hu.isBounded_range hΩ.isBounded
  obtain ⟨hU_nonneg, hU_le⟩ := supNorm_bounds hu_bdd
  obtain ⟨hF_nonneg, hF_le⟩ := eLpNorm_top_bounds hΩ.isOpen hf_cont hf_bdd
  set U_norm : ℝ := MeasureTheory.supNorm u
  set F_norm : ℝ := (MeasureTheory.eLpNorm f ∞ (volume.restrict Ω)).toReal
  set ε₀ : ℝ := 1 / Real.sqrt (1 + 2 * F_norm)
  have hε₀_pos : 0 < ε₀ := by positivity
  have hε₀_le : ε₀ ≤ 1 / Real.sqrt (1 + 2 * F_norm) := le_rfl
  have hs_pos : 0 < s := (by linarith [thresholdS0_mem_Ioo.1] : 0 < thresholdS0).trans hs₀
  set α : ℝ := holderExpOf s
  have hα_pos : 0 < α := holderExpOf_pos hs₀ hs₁
  have hα_lt_s : α < s := holderExpOf_lt_s hs₀ hs₁
  obtain ⟨C_bd, hC_bd_pos, hC_bd⟩ :=
    exists_global_abs_le_mul_domainDist_rpow hΩ hs_pos hs₁ hα_pos hα_lt_s hf_cont hf_bdd hu
  set M : ℝ := max C_bd (ishiiLionsThresholdM s ε₀ U_norm)
  have hC_bd_le_M : C_bd ≤ M := le_max_left _ _
  have hM_thresh : ishiiLionsThresholdM s ε₀ U_norm ≤ M := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le hC_bd_pos hC_bd_le_M
  have hM_short : 2 * U_norm / ε₀ ^ α ≤ M :=
    (two_mul_div_rpow_le_ishiiLionsThresholdM hε₀_pos hU_nonneg).trans hM_thresh
  have hM_large := ishiiLions_large_cond_of_le hs₀ hs₁ hε₀_pos hU_nonneg hM_thresh
  let φ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ :=
    fun p ↦ u p.1 - u p.2 - M * ‖p.1 - p.2‖ ^ α
  have hfar_nonpos : ∀ x y : EuclideanSpace ℝ (Fin N), ε₀ ≤ ‖x - y‖ → φ (x, y) ≤ 0 := by
    intro x y hxy
    have hrpow : ε₀ ^ α ≤ ‖x - y‖ ^ α := Real.rpow_le_rpow hε₀_pos.le hxy hα_pos.le
    have hM_ge : 2 * U_norm ≤ M * ‖x - y‖ ^ α := by
      calc 2 * U_norm ≤ M * ε₀ ^ α :=
            (div_le_iff₀ (Real.rpow_pos_of_pos hε₀_pos _)).mp hM_short
        _ ≤ M * ‖x - y‖ ^ α := mul_le_mul_of_nonneg_left hrpow hM_pos.le
    have hudiff : u x - u y ≤ 2 * U_norm := by
      linarith [(abs_le.mp (hU_le x)).2, (abs_le.mp (hU_le y)).1]
    dsimp only [φ]
    linarith
  have hnot_left_nonpos : ∀ x y : EuclideanSpace ℝ (Fin N), x ∉ Ω → φ (x, y) ≤ 0 := by
    intro x y hx
    have hdist : PaperLib.Metric.domainDist Ω y ≤ ‖x - y‖ := by
      have h0 := PaperLib.Metric.domainDist_le_dist_of_notMem (x := y) hx
      rwa [dist_comm, dist_eq_norm] at h0
    have hrpow : PaperLib.Metric.domainDist Ω y ^ α ≤ ‖x - y‖ ^ α :=
      Real.rpow_le_rpow (PaperLib.Metric.domainDist_nonneg Ω y) hdist hα_pos.le
    have h1 : -u y ≤ C_bd * PaperLib.Metric.domainDist Ω y ^ α := by
      linarith [(abs_le.mp (hC_bd y)).1]
    have h2 : C_bd * PaperLib.Metric.domainDist Ω y ^ α ≤ M * ‖x - y‖ ^ α :=
      mul_le_mul hC_bd_le_M hrpow
        (Real.rpow_nonneg (PaperLib.Metric.domainDist_nonneg Ω y) _) hM_pos.le
    dsimp only [φ]
    rw [hu_ext x hx, zero_sub]
    linarith
  have hnot_right_nonpos : ∀ x y : EuclideanSpace ℝ (Fin N), y ∉ Ω → φ (x, y) ≤ 0 := by
    intro x y hy
    have hdist : PaperLib.Metric.domainDist Ω x ≤ ‖x - y‖ := by
      simpa only [dist_eq_norm] using PaperLib.Metric.domainDist_le_dist_of_notMem hy
    have hrpow : PaperLib.Metric.domainDist Ω x ^ α ≤ ‖x - y‖ ^ α :=
      Real.rpow_le_rpow (PaperLib.Metric.domainDist_nonneg Ω x) hdist hα_pos.le
    have h1 : u x ≤ C_bd * PaperLib.Metric.domainDist Ω x ^ α := (abs_le.mp (hC_bd x)).2
    have h2 : C_bd * PaperLib.Metric.domainDist Ω x ^ α ≤ M * ‖x - y‖ ^ α :=
      mul_le_mul hC_bd_le_M hrpow
        (Real.rpow_nonneg (PaperLib.Metric.domainDist_nonneg Ω x) _) hM_pos.le
    dsimp only [φ]
    rw [hu_ext y hy, sub_zero]
    linarith
  have hphi_nonpos : ∀ x y : EuclideanSpace ℝ (Fin N), φ (x, y) ≤ 0 := by
    intro x₁ y₁
    by_contra hpos
    push Not at hpos
    have hx₁_Ω : x₁ ∈ Ω := by
      by_contra hx₁_not
      exact not_le.mpr hpos (hnot_left_nonpos x₁ y₁ hx₁_not)
    have hy₁_Ω : y₁ ∈ Ω := by
      by_contra hy₁_not
      exact not_le.mpr hpos (hnot_right_nonpos x₁ y₁ hy₁_not)
    set K_prod : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :=
      closure Ω ×ˢ closure Ω
    have hK_cpt : IsCompact K_prod := hΩ.isCompact_closure.prod hΩ.isCompact_closure
    have hφ_cont : Continuous φ := by
      have hu1 : Continuous (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
          u p.1) := hu_cont.comp continuous_fst
      have hu2 : Continuous (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
          u p.2) := hu_cont.comp continuous_snd
      have htermM : Continuous (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
          M * ‖p.1 - p.2‖ ^ α) :=
        continuous_const.mul
          (((continuous_fst.sub continuous_snd).norm).rpow_const fun _ ↦ Or.inr hα_pos.le)
      exact (hu1.sub hu2).sub htermM
    have hp₁_mem : (x₁, y₁) ∈ K_prod := ⟨subset_closure hx₁_Ω, subset_closure hy₁_Ω⟩
    obtain ⟨⟨x_bar, y_bar⟩, _hbar_mem, hbar_max⟩ :=
      hK_cpt.exists_isMaxOn ⟨(x₁, y₁), hp₁_mem⟩ hφ_cont.continuousOn
    have hbar_pos : 0 < φ (x_bar, y_bar) := hpos.trans_le (hbar_max hp₁_mem)
    have hx_bar_Ω : x_bar ∈ Ω := by
      by_contra hx_not
      exact not_le.mpr hbar_pos (hnot_left_nonpos x_bar y_bar hx_not)
    have hy_bar_Ω : y_bar ∈ Ω := by
      by_contra hy_not
      exact not_le.mpr hbar_pos (hnot_right_nonpos x_bar y_bar hy_not)
    have hxy_bar_lt : ‖x_bar - y_bar‖ < ε₀ := by
      by_contra hge
      exact not_le.mpr hbar_pos (hfar_nonpos x_bar y_bar (not_lt.mp hge))
    have hne : x_bar ≠ y_bar := by
      intro heq
      subst heq
      have h0 : φ (x_bar, x_bar) = 0 := by
        dsimp only [φ]
        rw [sub_self, sub_self, norm_zero, Real.zero_rpow hα_pos.ne', mul_zero, sub_zero]
      linarith
    have hglobal_max : ∀ x y : EuclideanSpace ℝ (Fin N),
        u x - u y - M * ‖x - y‖ ^ α - 0 * ‖x - 0‖ ^ 2 ≤
          u x_bar - u y_bar - M * ‖x_bar - y_bar‖ ^ α - 0 * ‖x_bar - 0‖ ^ 2 := by
      intro x y
      simp only [zero_mul, sub_zero]
      change φ (x, y) ≤ φ (x_bar, y_bar)
      by_cases hx : x ∈ Ω
      · by_cases hy : y ∈ Ω
        · exact hbar_max ⟨subset_closure hx, subset_closure hy⟩
        · exact (hnot_right_nonpos x y hy).trans hbar_pos.le
      · exact (hnot_left_nonpos x y hx).trans hbar_pos.le
    exact not_ishii_lions_doubling_max hs₀ hs₁ hu_sol hU_nonneg hU_le hF_nonneg hε₀_pos hε₀_le
      le_rfl (by positivity) hM_pos hM_large hx_bar_Ω hy_bar_Ω
      (hF_le x_bar hx_bar_Ω) (hF_le y_bar hy_bar_Ω) hne hxy_bar_lt hglobal_max
  let K : ℝ≥0 := M.toNNReal
  have hK_coe : (K : ℝ) = M := Real.coe_toNNReal M hM_pos.le
  have hα_coe : ((α.toNNReal : ℝ≥0) : ℝ) = α := Real.coe_toNNReal α hα_pos.le
  refine ⟨K, holderOnWith_univ.mp (holderOnWith_iff_dist_le.mpr fun x _ y _ ↦ ?_)⟩
  rw [Real.dist_eq, hK_coe, hα_coe, dist_eq_norm]
  have h1 : u x - u y - M * ‖x - y‖ ^ α ≤ 0 := hphi_nonpos x y
  have h2 : u y - u x - M * ‖y - x‖ ^ α ≤ 0 := hphi_nonpos y x
  rw [norm_sub_rev y x] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Global `(holderExpOf s)`-Hölder continuity on `closure Ω` for viscosity solutions of the
homogeneous exterior Dirichlet problem $\mathcal{I} u = f$ in a bounded $C^2$ domain `Ω` when
$s \in (s_0, 1)$ and $f \in C(\Omega) \cap L^\infty(\Omega)$. -/
theorem holderOnWith_closure_of_isDirichletViscositySolution {N : ℕ} {hN : 0 < N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : PDE.IsC2Domain hN Ω) {s : ℝ}
    (hs₀ : thresholdS0 < s) (hs₁ : s < 1) {f u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_cont : ContinuousOn f Ω) (hf_bdd : MeasureTheory.MemLp f ∞ (volume.restrict Ω))
    (hu : IsDirichletViscositySolution s Ω f u) :
    ∃ K : ℝ≥0, HolderOnWith K (holderExpOf s).toNNReal u (closure Ω) := by
  obtain ⟨K, hK⟩ :=
    holderWith_of_isDirichletViscositySolution hΩ hs₀ hs₁ hf_cont hf_bdd hu
  exact ⟨K, hK.holderOnWith (closure Ω)⟩

/-- Canonical `TauCeti.HolderSpace` global regularity on `closure Ω` with explicit exponent
`(holderExpOf s).toNNReal` for viscosity solutions of the homogeneous exterior Dirichlet problem
$\mathcal{I} u = f$ in a bounded $C^2$ domain `Ω` when $s \in (s_0, 1)$ and
$f \in C(\Omega) \cap L^\infty(\Omega)$. -/
theorem exists_holderSpace_closure_of_isDirichletViscositySolution {N : ℕ} {hN : 0 < N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : PDE.IsC2Domain hN Ω) {s : ℝ}
    (hs₀ : thresholdS0 < s) (hs₁ : s < 1) {f u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_cont : ContinuousOn f Ω) (hf_bdd : MeasureTheory.MemLp f ∞ (volume.restrict Ω))
    (hu : IsDirichletViscositySolution s Ω f u) :
    ∃ u_hol : TauCeti.HolderSpace (holderExpOf s).toNNReal (closure Ω) ℝ,
      ∀ x : closure Ω, u_hol x = u x.1 := by
  obtain ⟨K, hH⟩ :=
    holderOnWith_closure_of_isDirichletViscositySolution hΩ hs₀ hs₁ hf_cont hf_bdd hu
  obtain ⟨_, hU_le⟩ := supNorm_bounds (hu.isBounded_range hΩ.isBounded)
  have hα_pos : 0 < (holderExpOf s).toNNReal :=
    Real.toNNReal_pos.mpr (holderExpOf_pos hs₀ hs₁)
  have hbdd_norm : ∀ x ∈ closure Ω, ‖u x‖ ≤ MeasureTheory.supNorm u := fun x _ ↦ by
    rw [Real.norm_eq_abs]; exact hU_le x
  exact ⟨TauCeti.PDE.holderSpaceOfHolderOnWith hα_pos u hbdd_norm hH,
    TauCeti.PDE.holderSpaceOfHolderOnWith_apply hα_pos u hbdd_norm hH⟩

/-- Global Hölder regularity up to the boundary (`u ∈ C^{0,α}(\overline{Ω})` for some
`α = α(s) ∈ (0, 1)`): for every bounded $C^2$ domain `Ω ⊆ ℝ^N` (`N ≥ 1`), `s ∈ (thresholdS0, 1)`,
and viscosity solution `u` of the homogeneous exterior Dirichlet problem $\mathcal{I} u = f$ in `Ω`,
$u = 0$ in $\mathbb{R}^N \setminus \Omega$, with $f \in C(\Omega) \cap L^\infty(\Omega)$, the
restriction of `u` to `closure Ω` belongs to `TauCeti.HolderSpace α.toNNReal (closure Ω) ℝ`. -/
theorem exists_holder_closure_of_isDirichletViscositySolution {N : ℕ} {hN : 0 < N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : PDE.IsC2Domain hN Ω) {s : ℝ}
    (hs₀ : thresholdS0 < s) (hs₁ : s < 1) {f u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_cont : ContinuousOn f Ω) (hf_bdd : MeasureTheory.MemLp f ∞ (volume.restrict Ω))
    (hu : IsDirichletViscositySolution s Ω f u) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1,
      ∃ u_hol : TauCeti.HolderSpace α.toNNReal (closure Ω) ℝ,
        ∀ x : closure Ω, u_hol x = u x.1 := by
  obtain ⟨u_hol, hu_eq⟩ :=
    exists_holderSpace_closure_of_isDirichletViscositySolution hΩ hs₀ hs₁ hf_cont hf_bdd hu
  exact ⟨holderExpOf s, ⟨holderExpOf_pos hs₀ hs₁, holderExpOf_lt_one hs₀ hs₁⟩, u_hol, hu_eq⟩

end Papers.arxiv_2310_11111
