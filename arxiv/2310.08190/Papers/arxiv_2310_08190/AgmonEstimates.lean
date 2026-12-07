module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Rouleux, "Tunneling for a
   semi-classical magnetic Schr\"odinger operator with symmetries", arXiv:2310.08190 (v1),
   https://arxiv.org/abs/2310.08190. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08190.AgmonIdentities
public import Papers.arxiv_2310_08190.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic

/-!
# Standard Scalar and Magnetic Agmon Decay Estimates

This module derives the standard scalar Agmon estimate (single-well and double-well forms),
the standard magnetic Agmon estimate outside a magnetic well (including exponential decay under
boundary dominance), and exhibits a concrete witness for `agmon_identity_prop1` on the unit disk
$B(0, 1) \subset \mathbb{R}^2$, verified under standard Lean axioms.

## Main declarations

* `isEikonalSubsolution_min`, `isEikonalSubsolution_min_of_wells`: minimum of two eikonal
  subsolutions is an eikonal subsolution.
* `standard_agmon_estimate`, `standard_agmon_estimate_of_groundState`,
  `standard_agmon_estimate_doubleWell`: standard scalar Agmon estimates (single & double well).
* `magnetic_agmon_estimate`, `magnetic_agmon_estimate_of_well`,
  `magnetic_agmon_estimate_decay_of_boundary_dominance`: standard magnetic Agmon estimates.
* `agmon_identities_nonvacuous`: non-degenerate witness on the unit disk in $\mathbb{R}^2$.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_08190

open Filter Metric MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Private Helpers -/

section Helpers

private lemma gradient_const_mul_eq {d : ℕ} (c : ℝ) (φ : Euc d → ℝ) (x : Euc d) :
    gradient (fun y ↦ c * φ y) x = c • gradient φ x := by
  by_cases hc : c = 0
  · subst hc; simp [gradient]
  · have hfd : fderiv ℝ (fun y ↦ c * φ y) x = c • fderiv ℝ φ x := by
      by_cases hd : DifferentiableAt ℝ φ x
      · exact fderiv_const_mul hd c
      · have hnd : ¬ DifferentiableAt ℝ (fun y ↦ c * φ y) x := fun h ↦ hd <| by
          simpa [inv_mul_cancel_left₀ hc] using h.const_mul c⁻¹
        simp [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]
    simp only [gradient, hfd, map_smul]

private lemma gradient_scaled_norm_sq {d : ℕ} {c : ℝ} (hc : 0 ≤ c) (Φ : Euc d → ℝ) (x : Euc d) :
    ‖gradient (fun y ↦ c * Φ y) x‖ ^ 2 = c ^ 2 * ‖gradient Φ x‖ ^ 2 := by
  rw [gradient_const_mul_eq, norm_smul, Real.norm_of_nonneg hc, mul_pow]

private lemma lipschitzOnWith_const_mul {d : ℕ} {s : Set (Euc d)} {K : ℝ≥0} {Φ : Euc d → ℝ}
    (c : ℝ) (hΦ : LipschitzOnWith K Φ s) : LipschitzOnWith (‖c‖₊ * K) (fun x ↦ c * Φ x) s :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    simpa [Real.dist_eq, ← mul_sub, abs_mul, mul_assoc] using
      mul_le_mul_of_nonneg_left (hΦ.dist_le_mul x hx y hy) (abs_nonneg c)

private lemma lipschitzOnWith_closure_of_continuousOn {d : ℕ} {Ω : Set (Euc d)} {K : ℝ≥0}
    {ψ : Euc d → ℝ} (hψ_lip : LipschitzOnWith K ψ Ω) (hψ_cont : ContinuousOn ψ (closure Ω)) :
    LipschitzOnWith K ψ (closure Ω) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  obtain ⟨u, hum, hul⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨v, hvm, hvl⟩ := mem_closure_iff_seq_limit.mp hy
  have ht (z) (hz : z ∈ closure Ω) (w : ℕ → Euc d) (hw : ∀ k, w k ∈ Ω)
      (hwl : Tendsto w atTop (𝓝 z)) := (hψ_cont z hz).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within w hwl
      (Eventually.of_forall fun k ↦ subset_closure (hw k)))
  exact le_of_tendsto_of_tendsto ((ht x hx u hum hul).dist (ht y hy v hvm hvl))
    (tendsto_const_nhds.mul (hul.dist hvl))
    (Eventually.of_forall fun k ↦ hψ_lip.dist_le_mul (u k) (hum k) (v k) (hvm k))

private lemma exists_bound_compact {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {K : Set E} (hK : IsCompact K) {f : E → F} (hf : ContinuousOn f K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ‖f x‖ ≤ M :=
  let ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf
  ⟨max B 0, le_max_right _ _, fun x hx ↦ (hB x hx).trans (le_max_left _ _)⟩

private lemma continuousOn_exp_two_mul_div {d : ℕ} {s : Set (Euc d)} (h : ℝ) {Φ : Euc d → ℝ}
    (hΦ : ContinuousOn Φ s) : ContinuousOn (fun x ↦ Real.exp (2 * Φ x / h)) s :=
  Real.continuous_exp.comp_continuousOn (((continuousOn_const (c := (2 : ℝ))).mul hΦ).div_const h)

private lemma integrableOn_ofReal_mul_re {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {r : α → ℝ} {g : α → ℂ} (hg : IntegrableOn (fun x ↦ (r x : ℂ) * g x) s μ) :
    IntegrableOn (fun x ↦ r x * (g x).re) s μ :=
  (Complex.reCLM.integrable_comp hg).congr (Eventually.of_forall fun _ ↦
    Complex.re_ofReal_mul _ _)

private lemma continuousOn_fderiv_of_contDiffOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U)
    {g : E → F} (hg : ContDiffOn ℝ 1 g U) : ContinuousOn (fderiv ℝ g) U := fun x hx ↦
  ((hg.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 0) (by simp)).continuousAt
    |>.continuousWithinAt

private lemma norm_gradient_le_of_lipschitzOn {d : ℕ} {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    {K : ℝ≥0} {φ : Euc d → ℝ} (hφ : LipschitzOnWith K φ (closure Ω)) {x : Euc d} (hx : x ∈ Ω) :
    ‖gradient φ x‖ ≤ K := by
  simpa [gradient] using norm_fderiv_le_of_lipschitzOn ℝ
    (Filter.mem_of_superset (hΩ.mem_nhds hx) subset_closure) hφ

private lemma measurable_gradient {d : ℕ} (φ : Euc d → ℝ) : Measurable (gradient φ) :=
  (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.measurable.comp (measurable_fderiv ℝ φ)

private lemma integrableOn_exp_mul_norm_sq {d : ℕ} {Ω U : Set (Euc d)}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩU : closure Ω ⊆ U) (h : ℝ) {Φ : Euc d → ℝ}
    (hΦ_cont : ContinuousOn Φ (closure Ω)) {u : Euc d → ℂ} (hu : ContDiffOn ℝ 2 u U) :
    IntegrableOn (fun x ↦ Real.exp (2 * Φ x / h) * ‖u x‖ ^ 2) Ω volume :=
  (((continuousOn_exp_two_mul_div h hΦ_cont).mul
    ((hu.continuousOn.mono hΩU).norm.pow 2)).integrableOn_compact
      (μ := volume) hΩ_bdd.isCompact_closure).mono_set subset_closure

private lemma integrableOn_exp_mul_fn_norm_sq {d : ℕ} {Ω U : Set (Euc d)}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩU : closure Ω ⊆ U) (h : ℝ) {Φ : Euc d → ℝ}
    (hΦ : ContinuousOn Φ (closure Ω)) {u : Euc d → ℂ} (hu : ContDiffOn ℝ 2 u U) {f : Euc d → ℝ}
    {C : ℝ} (hfm : AEStronglyMeasurable f (volume.restrict Ω))
    (hfb : ∀ᵐ x ∂volume.restrict Ω, ‖f x‖ ≤ C) :
    IntegrableOn (fun x ↦ Real.exp (2 * Φ x / h) * f x * ‖u x‖ ^ 2) Ω volume :=
  ((integrableOn_exp_mul_norm_sq hΩ_bdd hΩU h hΦ hu).bdd_mul (c := C) hfm hfb).congr
    (Eventually.of_forall fun _ ↦ by dsimp only; ring)

private lemma integrableOn_agmon_bdry_complex {d : ℕ} {Ω U : Set (Euc d)} {D : GaussGreenBundle d}
    (hD : IsGaussGreenBoundaryDomain Ω D) (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U)
    (hΩU : closure Ω ⊆ U) (h : ℝ) {K_R : ℝ≥0} {Φ_R : Euc d → ℝ}
    (hΦR : LipschitzOnWith K_R Φ_R (closure Ω)) {u : Euc d → ℂ} (hu : ContDiffOn ℝ 2 u U) :
    IntegrableOn (fun x ↦ ((Real.exp (2 * Φ_R x / h) : ℝ) : ℂ) *
      starRingEnd ℂ (u x) * fderiv ℝ u x (D.outwardNormal x))
      (frontier Ω) D.boundaryMeasure := by
  rcases isGaussGreenBoundaryDomain_iff.mp hD with ⟨_, _, _, hfin, _, hmeas_ν, hunit_ν, _⟩
  have : IsFiniteMeasure D.boundaryMeasure := hfin
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hψu_int : IntegrableOn (fun x ↦ ((Real.exp (2 * Φ_R x / h) : ℝ) : ℂ) *
      starRingEnd ℂ (u x)) (frontier Ω) D.boundaryMeasure :=
    ((Complex.continuous_ofReal.comp_continuousOn ((continuousOn_exp_two_mul_div h
      hΦR.continuousOn).mono frontier_subset_closure)).mul
      (Complex.conjCLE.continuous.comp_continuousOn
        (hu.continuousOn.mono (frontier_subset_closure.trans hΩU)))).integrableOn_compact hfr_cpt
  have hfd_cont : ContinuousOn (fderiv ℝ u) (frontier Ω) :=
    (continuousOn_fderiv_of_contDiffOn hU (hu.of_le (by norm_num))).mono
      (frontier_subset_closure.trans hΩU)
  obtain ⟨M2, _, hB2⟩ := exists_bound_compact hfr_cpt hfd_cont
  have hm_fd := hfd_cont.aestronglyMeasurable
    (μ := D.boundaryMeasure) isClosed_frontier.measurableSet
  have hm_ν := (hmeas_ν.aestronglyMeasurable (μ := D.boundaryMeasure)).restrict (s := frontier Ω)
  have hm_ev : AEStronglyMeasurable (fun x ↦ fderiv ℝ u x (D.outwardNormal x))
      (D.boundaryMeasure.restrict (frontier Ω)) := by
    have hvec : ∀ v : Euc d, v = ∑ j : Fin d, v j • EuclideanSpace.single j 1 := fun v ↦ by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [show (fun x ↦ fderiv ℝ u x (D.outwardNormal x)) = fun x ↦ ∑ j : Fin d,
        (D.outwardNormal x j : ℝ) • fderiv ℝ u x (EuclideanSpace.single j 1) by
      ext x; conv_lhs => rw [hvec (D.outwardNormal x), map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ map_smul (fderiv ℝ u x) _ _]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      ((EuclideanSpace.proj j : Euc d →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hm_ν).smul
        ((ContinuousLinearMap.apply ℝ ℂ
          (EuclideanSpace.single j (1 : ℝ))).continuous.comp_aestronglyMeasurable hm_fd)
  refine hψu_int.mul_bdd (c := M2) hm_ev ?_
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hxfr
  exact ((fderiv ℝ u x).le_opNorm _).trans (by rw [hunit_ν x hxfr, mul_one]; exact hB2 x hxfr)

private lemma integrableOn_cor2_eig_pot {d : ℕ} {Ω U : Set (Euc d)} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩU : closure Ω ⊆ U) (h : ℝ) {V : Euc d → ℝ}
    (hV : ContinuousOn V U) {K : ℝ≥0} {Φ : Euc d → ℝ} (hΦ_lip : LipschitzOnWith K Φ Ω)
    (hΦ_cont : ContinuousOn Φ (closure Ω)) (lam : ℝ) {u : Euc d → ℂ} (hu : ContDiffOn ℝ 2 u U) :
    IntegrableOn (fun x ↦ Real.exp (2 * Φ x / h) * (V x - lam - ‖gradient Φ x‖ ^ 2) * ‖u x‖ ^ 2)
      Ω volume := by
  have hΦ_cl := lipschitzOnWith_closure_of_continuousOn hΦ_lip hΦ_cont
  obtain ⟨MV, _, hBV⟩ := exists_bound_compact hΩ_bdd.isCompact_closure (hV.mono hΩU)
  have hm_V := (hV.mono (subset_closure.trans hΩU)).aestronglyMeasurable
    (μ := volume) hΩ_open.measurableSet
  have hm_g := ((measurable_gradient Φ).aestronglyMeasurable (μ := volume)).restrict (s := Ω)
  refine integrableOn_exp_mul_fn_norm_sq hΩ_bdd hΩU h hΦ_cont hu (C := MV + |lam| + (K : ℝ) ^ 2)
    ((hm_V.sub (aestronglyMeasurable_const (b := lam))).sub (hm_g.norm.pow 2)) ?_
  filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with x hxΩ
  have h3 := norm_gradient_le_of_lipschitzOn hΩ_open hΦ_cl hxΩ
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (hBV x (subset_closure hxΩ)) (by rw [Real.norm_eq_abs]))) ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; gcongr

private lemma cor2_eigenfunction_identity {d : ℕ} {Ω U : Set (Euc d)} {D : GaussGreenBundle d}
    (hD : IsGaussGreenBoundaryDomain Ω D) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hU : IsOpen U) (hΩU : closure Ω ⊆ U) {h : ℝ} (hh : h ≠ 0) (μ : ℝ) {A : Euc d → Euc d}
    (hA : ContDiffOn ℝ 1 A U) {V : Euc d → ℝ} (hV : ContinuousOn V U) {K : ℝ≥0}
    {Φ : Euc d → ℝ} (hΦ_lip : LipschitzOnWith K Φ Ω) (hΦ_cont : ContinuousOn Φ (closure Ω))
    {lam : ℝ} {u : Euc d → ℂ} (hu : ContDiffOn ℝ 2 u U)
    (hu_eig : ∀ x ∈ Ω, magSchrodingerOp h μ A V u x = (lam : ℂ) * u x) :
    (∫ x in Ω, ‖magMomentum h μ A (fun y ↦ (Real.exp (Φ y / h) : ℂ) * u y) x‖ ^ 2) +
    (∫ x in Ω, Real.exp (2 * Φ x / h) * (V x - lam - ‖gradient Φ x‖ ^ 2) * ‖u x‖ ^ 2) =
    h ^ 2 * ∫ x in frontier Ω, Real.exp (2 * Φ x / h) *
      (starRingEnd ℂ (u x) * fderiv ℝ u x (D.outwardNormal x)).re ∂D.boundaryMeasure := by
  have hcor := agmon_identity_cor2_of_open hD hΩ_open hΩ_bdd hU hΩU hh μ hA hV hΦ_lip hΦ_cont hu
  have hpot : IntegrableOn (fun x ↦ Real.exp (2 * Φ x / h) * (V x - ‖gradient Φ x‖ ^ 2) *
      ‖u x‖ ^ 2) Ω volume := by
    simpa using integrableOn_cor2_eig_pot hΩ_open hΩ_bdd hΩU h hV hΦ_lip hΦ_cont 0 hu
  have hrhs : EqOn (fun x ↦ Real.exp (2 * Φ x / h) *
      (magSchrodingerOp h μ A V u x * starRingEnd ℂ (u x)).re)
      (fun x ↦ lam * (Real.exp (2 * Φ x / h) * ‖u x‖ ^ 2)) Ω := fun x hx ↦ by
    dsimp only; rw [hu_eig x hx, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul, Complex.ofReal_re]; ring
  rw [setIntegral_congr_fun hΩ_open.measurableSet hrhs] at hcor
  rw [show (fun x ↦ Real.exp (2 * Φ x / h) * (V x - lam - ‖gradient Φ x‖ ^ 2) * ‖u x‖ ^ 2) =
      fun x ↦ Real.exp (2 * Φ x / h) * (V x - ‖gradient Φ x‖ ^ 2) * ‖u x‖ ^ 2 -
        lam * (Real.exp (2 * Φ x / h) * ‖u x‖ ^ 2) by ext x; ring,
    integral_sub hpot ((integrableOn_exp_mul_norm_sq hΩ_bdd hΩU h hΦ_cont hu).const_mul lam)]
  linarith

private lemma integral_sum_fderiv_exp_mul {d : ℕ} {Ω : Set (Euc d)} {h : ℝ} {Φ : Euc d → ℝ}
    {u : Euc d → ℂ} : h ^ 2 * (∫ x in Ω, ∑ j : Fin d, ‖fderiv ℝ (fun y ↦
      (Real.exp (Φ y / h) : ℂ) * u y) x (EuclideanSpace.single j 1)‖ ^ 2) =
    ∫ x in Ω, ‖magMomentum h 0 0 (fun y ↦ (Real.exp (Φ y / h) : ℂ) * u y) x‖ ^ 2 := by
  rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [norm_sq_magMomentum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [Complex.ofReal_zero, zero_mul, sub_zero, norm_mul, norm_neg, Complex.norm_I,
      one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma scaled_eikonal_diff {d : ℕ} {Φ : Euc d → ℝ} {x : Euc d} {W δ : ℝ} (hδ1 : δ ≤ 1)
    (hgrad : ‖gradient Φ x‖ ^ 2 ≤ W) :
    (1 - (1 - δ) ^ 2) * W ≤ W - ‖gradient (fun y ↦ (1 - δ) * Φ y) x‖ ^ 2 := by
  rw [gradient_scaled_norm_sq (sub_nonneg.mpr hδ1)]
  nlinarith [mul_le_mul_of_nonneg_left hgrad (sq_nonneg (1 - δ))]

private lemma one_sub_one_sub_sq_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : 0 < 1 - (1 - δ) ^ 2 := by
  rw [show 1 - (1 - δ) ^ 2 = δ * (2 - δ) by ring]; nlinarith

private lemma exp_le_iSup_mul_exp {d : ℕ} {Ω : Set (Euc d)} (hΩ_bdd : Bornology.IsBounded Ω)
    {Φ : Euc d → ℝ} (hΦ_cont : ContinuousOn Φ (closure Ω)) {δ h : ℝ} :
    0 ≤ (⨆ x ∈ Ω, Real.exp (2 * δ * Φ x / h)) ∧ ∀ x ∈ closure Ω, Real.exp (2 * Φ x / h) ≤
      (⨆ y ∈ Ω, Real.exp (2 * δ * Φ y / h)) * Real.exp (2 * (1 - δ) * Φ x / h) := by
  let f : Euc d → ℝ := fun y ↦ Real.exp (2 * δ * Φ y / h)
  have hf_cont : ContinuousOn f (closure Ω) := Real.continuous_exp.comp_continuousOn
    (((continuousOn_const (c := 2 * δ)).mul hΦ_cont).div_const h)
  obtain ⟨B, hB0, hB⟩ := exists_bound_compact hΩ_bdd.isCompact_closure hf_cont
  have hbdd : BddAbove (Set.range fun y ↦ ⨆ (_ : y ∈ Ω), f y) := ⟨B, by
    rintro _ ⟨y, rfl⟩; dsimp only; by_cases hy : y ∈ Ω
    · rw [ciSup_pos hy]; simpa [f, Real.norm_of_nonneg (Real.exp_pos _).le] using
        hB y (subset_closure hy)
    · rw [ciSup_neg hy, Real.sSup_empty]; exact hB0⟩
  have hS_nn : 0 ≤ ⨆ y ∈ Ω, f y := le_trans (by
    by_cases h0 : (0 : Euc d) ∈ Ω
    · rw [ciSup_pos h0]; exact (Real.exp_pos _).le
    · rw [ciSup_neg h0, Real.sSup_empty]) (le_ciSup hbdd 0)
  refine ⟨hS_nn, fun x hx ↦ ?_⟩
  have : (𝓝[Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hfx_le : f x ≤ ⨆ z ∈ Ω, f z := by
    refine le_of_tendsto ((hf_cont x hx).tendsto.mono_left (nhdsWithin_mono x subset_closure)) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (ciSup_pos (f := fun _ ↦ f y) hy).symm.trans_le (le_ciSup hbdd y)
  rw [show Real.exp (2 * Φ x / h) = f x * Real.exp (2 * (1 - δ) * Φ x / h) by
    rw [← Real.exp_add]; congr 1; ring]
  exact mul_le_mul_of_nonneg_right hfx_le (Real.exp_pos _).le

private lemma agmon_bdry_re_le {d : ℕ} {Ω U : Set (Euc d)} {D : GaussGreenBundle d}
    (hD : IsGaussGreenBoundaryDomain Ω D) (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U)
    (hΩU : closure Ω ⊆ U) (h δ : ℝ) {K : ℝ≥0} {Φ Φ₀ : Euc d → ℝ}
    (hΦ_lip : LipschitzOnWith K Φ Ω) (hΦ_cont : ContinuousOn Φ (closure Ω)) {K₀ : ℝ≥0}
    (hΦ₀_lip : LipschitzOnWith K₀ Φ₀ Ω) (hΦ₀_cont : ContinuousOn Φ₀ (closure Ω)) {u : Euc d → ℂ}
    (hu : ContDiffOn ℝ 2 u U) {S : ℝ}
    (hΦ_le : ∀ x ∈ frontier Ω, Real.exp (2 * Φ x / h) ≤ S * Real.exp (2 * (1 - δ) * Φ₀ x / h)) :
    ∫ x in frontier Ω, Real.exp (2 * Φ x / h) *
        (starRingEnd ℂ (u x) * fderiv ℝ u x (D.outwardNormal x)).re ∂D.boundaryMeasure ≤
      S * ∫ x in frontier Ω, Real.exp (2 * (1 - δ) * Φ₀ x / h) *
        ‖starRingEnd ℂ (u x) * fderiv ℝ u x (D.outwardNormal x)‖ ∂D.boundaryMeasure := by
  have hbd_re := integrableOn_ofReal_mul_re ((integrableOn_agmon_bdry_complex hD hΩ_bdd hU hΩU h
    (lipschitzOnWith_closure_of_continuousOn hΦ_lip hΦ_cont) hu).congr
    (Eventually.of_forall fun x ↦ mul_assoc _ _ _))
  have hbd_rhs : IntegrableOn (fun x ↦ Real.exp (2 * (1 - δ) * Φ₀ x / h) *
      ‖starRingEnd ℂ (u x) * fderiv ℝ u x (D.outwardNormal x)‖)
      (frontier Ω) D.boundaryMeasure :=
    IntegrableOn.congr_fun (integrableOn_agmon_bdry_complex hD hΩ_bdd hU hΩU h
      (lipschitzOnWith_const_mul (1 - δ)
        (lipschitzOnWith_closure_of_continuousOn hΦ₀_lip hΦ₀_cont)) hu).norm
      (fun x _ ↦ by simp only [mul_assoc, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]) isClosed_frontier.measurableSet
  rw [← integral_const_mul]
  refine setIntegral_mono_on hbd_re (hbd_rhs.const_mul S) isClosed_frontier.measurableSet
    fun x hx ↦ ?_
  have h1 := mul_le_mul_of_nonneg_left
    (Complex.re_le_norm (starRingEnd ℂ (u x) * fderiv ℝ u x (D.outwardNormal x)))
    (Real.exp_pos (2 * Φ x / h)).le
  have h2 := mul_le_mul_of_nonneg_right (hΦ_le x hx)
    (norm_nonneg (starRingEnd ℂ (u x) * fderiv ℝ u x (D.outwardNormal x)))
  linarith

end Helpers

/-! ### 1. Standard Scalar Agmon Estimates (Single and Double Well) -/

section ScalarAgmon

/-- Pointwise minimum $\min(\Phi_1, \Phi_2)$ of two global Lipschitz eikonal subsolutions on $M$
that vanish on subsets $U_1, U_2$ covering the sublevel well $\{x \in M \mid W(x) \le 0\}$ is
an `IsEikonalSubsolution` on $M$. -/
theorem isEikonalSubsolution_min_of_wells {d : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsOpen M)
    {U₁ U₂ : Set (EuclideanSpace ℝ (Fin d))}
    {W Φ₁ Φ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcover : agmonSublevelSet M W ⊆ U₁ ∪ U₂)
    (hΦ₁_lip : ∃ K : ℝ≥0, LipschitzOnWith K Φ₁ M) (hΦ₁_cont : ContinuousOn Φ₁ (closure M))
    (hΦ₁_nn : ∀ x ∈ M, 0 ≤ Φ₁ x) (hΦ₁_zero : ∀ x ∈ U₁, Φ₁ x = 0)
    (hΦ₁_eik : ∀ᵐ x ∂MeasureTheory.volume.restrict M, ‖gradient Φ₁ x‖ ^ 2 ≤ max (W x) 0)
    (hΦ₂_lip : ∃ K : ℝ≥0, LipschitzOnWith K Φ₂ M) (hΦ₂_cont : ContinuousOn Φ₂ (closure M))
    (hΦ₂_nn : ∀ x ∈ M, 0 ≤ Φ₂ x) (hΦ₂_zero : ∀ x ∈ U₂, Φ₂ x = 0)
    (hΦ₂_eik : ∀ᵐ x ∂MeasureTheory.volume.restrict M, ‖gradient Φ₂ x‖ ^ 2 ≤ max (W x) 0) :
    IsEikonalSubsolution M W (fun x ↦ min (Φ₁ x) (Φ₂ x)) := by
  rcases hΦ₁_lip with ⟨K₁, hL₁⟩
  rcases hΦ₂_lip with ⟨K₂, hL₂⟩
  have hLmin : LipschitzOnWith (max K₁ K₂) (fun x ↦ min (Φ₁ x) (Φ₂ x)) M := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have d1 := abs_le.mp ((hL₁.dist_le_mul x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left (K₁ : ℝ) K₂) dist_nonneg))
    have d2 := abs_le.mp ((hL₂.dist_le_mul x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_right (K₁ : ℝ) K₂) dist_nonneg))
    rw [Real.dist_eq, NNReal.coe_max, abs_sub_le_iff]
    rcases le_total (Φ₁ x) (Φ₂ x) with hx12 | hx12
    · rcases le_total (Φ₁ y) (Φ₂ y) with hy12 | hy12
      · rw [min_eq_left hx12, min_eq_left hy12]; exact ⟨d1.2, by linarith⟩
      · rw [min_eq_left hx12, min_eq_right hy12]; constructor <;> linarith
    · rcases le_total (Φ₁ y) (Φ₂ y) with hy12 | hy12
      · rw [min_eq_right hx12, min_eq_left hy12]; constructor <;> linarith
      · rw [min_eq_right hx12, min_eq_right hy12]; exact ⟨d2.2, by linarith⟩
  have hCmin : ContinuousOn (fun x ↦ min (Φ₁ x) (Φ₂ x)) (closure M) :=
    ContinuousOn.inf hΦ₁_cont hΦ₂_cont
  have hLmin_cl := lipschitzOnWith_closure_of_continuousOn hLmin hCmin
  obtain ⟨e₁, he₁, he₁_eq⟩ := (lipschitzOnWith_closure_of_continuousOn hL₁ hΦ₁_cont).extend_real
  obtain ⟨e₂, he₂, he₂_eq⟩ := (lipschitzOnWith_closure_of_continuousOn hL₂ hΦ₂_cont).extend_real
  obtain ⟨em, hem, hem_eq⟩ := hLmin_cl.extend_real
  refine isEikonalSubsolution_iff.mpr ⟨⟨max K₁ K₂, hLmin⟩, hCmin,
    fun x hx ↦ le_min (hΦ₁_nn x hx) (hΦ₂_nn x hx),
    fun x hx ↦ ?_, ?_⟩
  · have hxM : x ∈ M := (mem_agmonSublevelSet.mp hx).1
    rcases hcover hx with hx₁ | hx₂
    · exact le_antisymm ((min_le_left _ _).trans (hΦ₁_zero x hx₁).le)
        (le_min (hΦ₁_nn x hxM) (hΦ₂_nn x hxM))
    · exact le_antisymm ((min_le_right _ _).trans (hΦ₂_zero x hx₂).le)
        (le_min (hΦ₁_nn x hxM) (hΦ₂_nn x hxM))
  · filter_upwards [ae_restrict_mem hM.measurableSet, hΦ₁_eik, hΦ₂_eik,
      ae_restrict_of_ae he₁.ae_differentiableAt, ae_restrict_of_ae he₂.ae_differentiableAt,
      ae_restrict_of_ae hem.ae_differentiableAt] with x hxM hg₁ hg₂ hd₁ hd₂ hdm
    have hev₁ : Φ₁ =ᶠ[𝓝 x] e₁ :=
      eventually_of_mem (hM.mem_nhds hxM) fun _ hy ↦ he₁_eq (subset_closure hy)
    have hev₂ : Φ₂ =ᶠ[𝓝 x] e₂ :=
      eventually_of_mem (hM.mem_nhds hxM) fun _ hy ↦ he₂_eq (subset_closure hy)
    have hevm : (fun y ↦ min (Φ₁ y) (Φ₂ y)) =ᶠ[𝓝 x] em :=
      eventually_of_mem (hM.mem_nhds hxM) fun _ hy ↦ hem_eq (subset_closure hy)
    have hd₁' := hd₁.congr_of_eventuallyEq hev₁
    have hd₂' := hd₂.congr_of_eventuallyEq hev₂
    have hdm' := hdm.congr_of_eventuallyEq hevm
    rcases lt_trichotomy (Φ₁ x) (Φ₂ x) with hlt | heq | hgt
    · have hev : (fun y ↦ min (Φ₁ y) (Φ₂ y)) =ᶠ[𝓝 x] Φ₁ :=
        (hd₁'.continuousAt.eventually_lt hd₂'.continuousAt hlt).mono fun _ hy ↦ min_eq_left hy.le
      rw [hev.gradient_eq]; exact hg₁
    · have hmin : IsLocalMin (fun y ↦ Φ₁ y - min (Φ₁ y) (Φ₂ y)) x :=
        Filter.Eventually.of_forall fun y ↦ by simp [heq]
      have hfd0 : fderiv ℝ (fun y ↦ Φ₁ y - min (Φ₁ y) (Φ₂ y)) x = 0 := hmin.fderiv_eq_zero
      rw [(hd₁'.hasFDerivAt.fun_sub hdm'.hasFDerivAt).fderiv, sub_eq_zero] at hfd0
      have hgrad_eq : gradient (fun y ↦ min (Φ₁ y) (Φ₂ y)) x = gradient Φ₁ x := by
        simp only [gradient, hfd0]
      rw [hgrad_eq]; exact hg₁
    · have hev : (fun y ↦ min (Φ₁ y) (Φ₂ y)) =ᶠ[𝓝 x] Φ₂ :=
        (hd₂'.continuousAt.eventually_lt hd₁'.continuousAt hgt).mono fun _ hy ↦ min_eq_right hy.le
      rw [hev.gradient_eq]; exact hg₂

/-- Pointwise minimum $\min(\Phi_1, \Phi_2)$ of two eikonal subsolutions for $W$ on an open set
$M$ is again an eikonal subsolution for $W$ on $M$. -/
theorem isEikonalSubsolution_min {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsOpen M)
    {W Φ₁ Φ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΦ₁ : IsEikonalSubsolution M W Φ₁) (hΦ₂ : IsEikonalSubsolution M W Φ₂) :
    IsEikonalSubsolution M W (fun x ↦ min (Φ₁ x) (Φ₂ x)) := by
  rcases isEikonalSubsolution_iff.mp hΦ₁ with ⟨hL₁, hC₁, hN₁, hS₁, hG₁⟩
  rcases isEikonalSubsolution_iff.mp hΦ₂ with ⟨hL₂, hC₂, hN₂, hS₂, hG₂⟩
  exact isEikonalSubsolution_min_of_wells hM (fun _ hx ↦ Or.inl hx)
    hL₁ hC₁ hN₁ hS₁ hG₁ hL₂ hC₂ hN₂ hS₂ hG₂

/-- Standard Agmon exponential decay estimate for the Dirichlet operator
$P_0 = -h^2 \Delta + V$ on a bounded open Gauss--Green domain $M \subseteq \mathbb{R}^d$. -/
theorem standard_agmon_estimate {d : ℕ}
    {M U : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    (hD : IsGaussGreenBoundaryDomain M D) (hM_open : IsOpen M)
    (hM_bdd : Bornology.IsBounded M) (hU : IsOpen U) (hMU : closure M ⊆ U)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContinuousOn V U)
    (hV_nonneg : ∀ x ∈ M, 0 ≤ V x)
    {h₁ C_lam B_Φ : ℝ} (hh₁ : 0 < h₁) (hC_lam : 0 ≤ C_lam) (hB_Φ : 0 ≤ B_Φ)
    {mod_ω : ℝ → ℝ} (hω_pos : ∀ δ > 0, 0 < mod_ω δ)
    (hω_tendsto : Tendsto mod_ω (𝓝[>] 0) (𝓝 0))
    {lam₀ : ℝ → ℝ} {u₀ : ℝ → EuclideanSpace ℝ (Fin d) → ℂ}
    {Φ₀ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀_cd : ∀ h ∈ Ioc 0 h₁, ∃ U_h, IsOpen U_h ∧ closure M ⊆ U_h ∧ ContDiffOn ℝ 2 (u₀ h) U_h)
    (hu₀_bd : ∀ h ∈ Ioc 0 h₁, ∀ x ∈ frontier M, u₀ h x = 0)
    (hu₀_norm : ∀ h ∈ Ioc 0 h₁, ∫ x in M, ‖u₀ h x‖ ^ 2 = 1)
    (hu₀_eig : ∀ h ∈ Ioc 0 h₁, ∀ x ∈ M,
      magSchrodingerOp h 0 0 V (u₀ h) x = (lam₀ h : ℂ) * u₀ h x)
    (hlam₀_le : ∀ h ∈ Ioc 0 h₁, lam₀ h ≤ C_lam * h)
    (hΦ₀_eik : ∀ h ∈ Ioc 0 h₁, IsEikonalSubsolution M (fun x ↦ V x - lam₀ h) (Φ₀ h))
    (hΦ₀_le : ∀ h ∈ Ioc 0 h₁, ∀ x ∈ M, Φ₀ h x ≤ B_Φ)
    (hΦ₀_well : ∀ h ∈ Ioc 0 h₁, ∀ ε > 0, ∀ x ∈ M, V x - lam₀ h < ε → Φ₀ h x ≤ mod_ω ε) :
    ∃ a : ℝ → ℝ, (∀ δ > 0, 0 < a δ) ∧ Tendsto a (𝓝[>] 0) (𝓝 0) ∧
      ∀ δ ∈ Ioo (0 : ℝ) 1, ∃ C_δ > 0, ∃ h_δ > 0, ∀ h ∈ Ioc 0 h_δ,
        h ^ 2 * (∫ x in M, ∑ j : Fin d,
          ‖fderiv ℝ (fun y ↦ (Real.exp (Φ₀ h y / h) : ℂ) * u₀ h y) x
            (EuclideanSpace.single j 1)‖ ^ 2) +
        (∫ x in M, Real.exp (2 * Φ₀ h x / h) * ‖u₀ h x‖ ^ 2) ≤
          C_δ * Real.exp (2 * a δ / h) := by
  let a : ℝ → ℝ := fun δ ↦ mod_ω δ + δ * (B_Φ + 1)
  refine ⟨a, fun δ hδ ↦ add_pos (hω_pos δ hδ) (mul_pos hδ (by linarith)), ?_, ?_⟩
  · have h0 : Tendsto (fun δ : ℝ ↦ δ * (B_Φ + 1)) (𝓝 0) (𝓝 (0 * (B_Φ + 1))) :=
      (continuous_id.mul continuous_const).tendsto 0
    simpa [a] using hω_tendsto.add (by simpa using h0.mono_left nhdsWithin_le_nhds)
  · intro δ ⟨hδ0, hδ1⟩
    let c : ℝ := 1 - (1 - δ) ^ 2; have hc_pos := one_sub_one_sub_sq_pos hδ0 hδ1
    refine ⟨C_lam * h₁ + (c * δ + C_lam * h₁) / (c * δ), by positivity, h₁, hh₁, fun h hh_mem ↦ ?_⟩
    have hh_pos : 0 < h := hh_mem.1; obtain ⟨U_h, hUh_open, hMUh, hu₀_h⟩ := hu₀_cd h hh_mem
    have hMU' := subset_inter hMU hMUh
    have hV' : ContinuousOn V (U ∩ U_h) := hV.mono inter_subset_left
    have hu₀' : ContDiffOn ℝ 2 (u₀ h) (U ∩ U_h) := hu₀_h.mono inter_subset_right
    obtain ⟨⟨K, hΦ_lip⟩, hΦ_cont, hΦ_nn, hΦ_sub, hΦ_eik⟩ :=
      isEikonalSubsolution_iff.mp (hΦ₀_eik h hh_mem)
    have hdir {K' : ℝ≥0} {Ψ : Euc d → ℝ} (hΨl : LipschitzOnWith K' Ψ M)
        (hΨc : ContinuousOn Ψ (closure M)) : (∫ x in M, ‖magMomentum h 0 0 (fun y ↦
          (Real.exp (Ψ y / h) : ℂ) * u₀ h y) x‖ ^ 2) + (∫ x in M, Real.exp (2 * Ψ x / h) *
            (V x - lam₀ h - ‖gradient Ψ x‖ ^ 2) * ‖u₀ h x‖ ^ 2) = 0 := by
      have hcor := cor2_eigenfunction_identity hD hM_open hM_bdd (hU.inter hUh_open) hMU'
        hh_pos.ne' 0 contDiffOn_const hV' hΨl hΨc hu₀' (hu₀_eig h hh_mem)
      rw [setIntegral_eq_zero_of_forall_eq_zero (t := frontier M)
        (fun x hx ↦ by simp [hu₀_bd h hh_mem x hx]), mul_zero] at hcor; exact hcor
    have hcor1 := hdir hΦ_lip hΦ_cont
    have hpot1_int := integrableOn_cor2_eig_pot hM_open hM_bdd hMU' h hV' hΦ_lip hΦ_cont
      (lam₀ h) hu₀'
    have hnorm_int : IntegrableOn (fun x ↦ ‖u₀ h x‖ ^ 2) M volume :=
      (((hu₀'.continuousOn.mono hMU').norm.pow 2).integrableOn_compact
        (μ := volume) hM_bdd.isCompact_closure).mono_set subset_closure
    have hkin_bound : h ^ 2 * (∫ x in M, ∑ j : Fin d, ‖fderiv ℝ (fun y ↦
        (Real.exp (Φ₀ h y / h) : ℂ) * u₀ h y) x (EuclideanSpace.single j 1)‖ ^ 2) ≤
        C_lam * h₁ * Real.exp (2 * a δ / h) := by
      rw [integral_sum_fderiv_exp_mul, show ∫ x in M, ‖magMomentum h 0 0 (fun y ↦
          (Real.exp (Φ₀ h y / h) : ℂ) * u₀ h y) x‖ ^ 2 = ∫ x in M, -(Real.exp (2 * Φ₀ h x / h) *
            (V x - lam₀ h - ‖gradient (Φ₀ h) x‖ ^ 2) * ‖u₀ h x‖ ^ 2) by
        rw [integral_neg]; linarith]
      have hm_neg : ∫ x in M, -(Real.exp (2 * Φ₀ h x / h) * (V x - lam₀ h -
          ‖gradient (Φ₀ h) x‖ ^ 2) * ‖u₀ h x‖ ^ 2) ≤ ∫ x in M, (C_lam * h) * ‖u₀ h x‖ ^ 2 := by
        refine integral_mono_ae hpot1_int.neg (hnorm_int.const_mul _) ?_
        filter_upwards [ae_restrict_mem hM_open.measurableSet, hΦ_eik] with x hxM hgrad
        by_cases hVs : V x - lam₀ h ≤ 0
        · have hg0 := le_antisymm ((max_eq_right hVs) ▸ hgrad) (sq_nonneg _)
          simp only [hΦ_sub x (mem_agmonSublevelSet.mpr ⟨hxM, hVs⟩), mul_zero, zero_div,
            Real.exp_zero, one_mul, hg0, sub_zero, ← neg_mul]
          exact mul_le_mul_of_nonneg_right (by linarith [hV_nonneg x hxM, hlam₀_le h hh_mem])
            (sq_nonneg _)
        · push Not at hVs
          exact (neg_nonpos.mpr (mul_nonneg (mul_nonneg (Real.exp_pos _).le (by
            linarith [max_eq_left hVs.le ▸ hgrad])) (sq_nonneg _))).trans
            (mul_nonneg (mul_nonneg hC_lam hh_pos.le) (sq_nonneg _))
      rw [integral_const_mul, hu₀_norm h hh_mem, mul_one] at hm_neg
      exact (hm_neg.trans (mul_le_mul_of_nonneg_left hh_mem.2 hC_lam)).trans
        (le_mul_of_one_le_right (mul_nonneg hC_lam hh₁.le) (Real.one_le_exp (div_nonneg
          (mul_nonneg two_pos.le (add_pos (hω_pos δ hδ0) (mul_pos hδ0 (by linarith))).le)
          hh_pos.le)))
    let Φd : Euc d → ℝ := fun x ↦ (1 - δ) * Φ₀ h x
    have hΦd_lip := lipschitzOnWith_const_mul (1 - δ) hΦ_lip
    have hΦd_cont : ContinuousOn Φd (closure M) := continuousOn_const.mul hΦ_cont
    have hcor2 := hdir hΦd_lip hΦd_cont
    have hpot2_nonpos : ∫ x in M, Real.exp (2 * Φd x / h) *
        (V x - lam₀ h - ‖gradient Φd x‖ ^ 2) * ‖u₀ h x‖ ^ 2 ≤ 0 := by
      linarith [integral_nonneg (μ := volume.restrict M) fun x ↦ sq_nonneg ‖magMomentum h 0 0
        (fun y ↦ (Real.exp (Φd y / h) : ℂ) * u₀ h y) x‖]
    have hexp_d_int := integrableOn_exp_mul_norm_sq hM_bdd hMU' h hΦd_cont hu₀'
    have hpot2_int := integrableOn_cor2_eig_pot hM_open hM_bdd hMU' h hV' hΦd_lip hΦd_cont
      (lam₀ h) hu₀'
    have hint_d_div : ∫ x in M, Real.exp (2 * Φd x / h) * ‖u₀ h x‖ ^ 2 ≤
        ((c * δ + C_lam * h₁) / (c * δ)) * Real.exp (2 * mod_ω δ / h) := by
      let M0 : ℝ := (c * δ + C_lam * h) * Real.exp (2 * mod_ω δ / h)
      have hm := integral_mono_ae (hexp_d_int.const_mul (c * δ))
        (hpot2_int.fun_add (hnorm_int.const_mul M0)) (by
          filter_upwards [ae_restrict_mem hM_open.measurableSet, hΦ_eik] with x hxM hgrad
          by_cases hV_ge : δ ≤ V x - lam₀ h
          · have hW_ge := (mul_le_mul_of_nonneg_left hV_ge hc_pos.le).trans
              (scaled_eikonal_diff hδ1.le ((max_eq_left (hδ0.le.trans hV_ge)) ▸ hgrad))
            rw [← mul_assoc]; refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ?_
              (sq_nonneg _)) (mul_nonneg (by positivity) (sq_nonneg _))
            rw [mul_comm (c * δ)]; exact mul_le_mul_of_nonneg_left hW_ge (Real.exp_pos _).le
          · push Not at hV_ge
            have hexp_le : Real.exp (2 * Φd x / h) ≤ Real.exp (2 * mod_ω δ / h) :=
              Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by
                have := mul_le_mul_of_nonneg_left (hΦ₀_well h hh_mem δ hδ0 x hxM hV_ge)
                  (by linarith : 0 ≤ 1 - δ)
                nlinarith [hΦ_nn x hxM, hω_pos δ hδ0]) hh_pos.le)
            have hneg_le : -(V x - lam₀ h - ‖gradient Φd x‖ ^ 2) ≤ C_lam * h := by
              by_cases hVp : 0 ≤ V x - lam₀ h
              · have := (mul_nonneg hc_pos.le hVp).trans
                  (scaled_eikonal_diff hδ1.le (max_eq_left hVp ▸ hgrad))
                linarith [mul_nonneg hC_lam hh_pos.le]
              · push Not at hVp
                have hg0 := le_antisymm ((max_eq_right hVp.le) ▸ hgrad) (sq_nonneg _)
                rw [gradient_scaled_norm_sq (by linarith) (Φ₀ h) x, hg0, mul_zero, sub_zero]
                linarith [hV_nonneg x hxM, hlam₀_le h hh_mem]
            have hdiff : c * δ * Real.exp (2 * Φd x / h) -
                Real.exp (2 * Φd x / h) * (V x - lam₀ h - ‖gradient Φd x‖ ^ 2) ≤ M0 :=
              (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left (by linarith :
                c * δ - (V x - lam₀ h - ‖gradient Φd x‖ ^ 2) ≤ c * δ + C_lam * h)
                (Real.exp_pos (2 * Φd x / h)).le)).trans ((mul_le_mul_of_nonneg_right hexp_le
                  (by positivity)).trans_eq (by simp only [M0]; ring))
            rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mp hdiff)
              (sq_nonneg _)).trans_eq (by ring))
      rw [integral_const_mul, integral_add hpot2_int (hnorm_int.const_mul M0),
        integral_const_mul, hu₀_norm h hh_mem, mul_one] at hm
      rw [← mul_div_right_comm, le_div_iff₀ (mul_pos hc_pos hδ0)]
      nlinarith [mul_le_mul_of_nonneg_left hh_mem.2 hC_lam, Real.exp_pos (2 * mod_ω δ / h)]
    have hl2_bound : ∫ x in M, Real.exp (2 * Φ₀ h x / h) * ‖u₀ h x‖ ^ 2 ≤
        ((c * δ + C_lam * h₁) / (c * δ)) * Real.exp (2 * a δ / h) := by
      have h1 : ∫ x in M, Real.exp (2 * Φ₀ h x / h) * ‖u₀ h x‖ ^ 2 ≤
          Real.exp (2 * δ * B_Φ / h) * ∫ x in M, Real.exp (2 * Φd x / h) * ‖u₀ h x‖ ^ 2 := by
        rw [← integral_const_mul]; refine integral_mono_ae
          (integrableOn_exp_mul_norm_sq hM_bdd hMU' h hΦ_cont hu₀') (hexp_d_int.const_mul _) ?_
        filter_upwards [ae_restrict_mem hM_open.measurableSet] with x hxM
        rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right (Real.exp_add _ _ ▸
          Real.exp_le_exp.mpr ?_) (sq_nonneg _)
        have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hΦ₀_le h hh_mem x hxM) (mul_nonneg two_pos.le hδ0.le)) hh_pos.le
        rw [show 2 * Φ₀ h x / h = 2 * δ * Φ₀ h x / h + 2 * Φd x / h by simp only [Φd]; ring]
        exact add_le_add h2 le_rfl
      have h2 := h1.trans (mul_le_mul_of_nonneg_left hint_d_div (Real.exp_pos _).le)
      rw [mul_left_comm, ← Real.exp_add, show 2 * δ * B_Φ / h + 2 * mod_ω δ / h =
        2 * (mod_ω δ + δ * B_Φ) / h by ring] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (by simp only [a]; linarith) hh_pos.le)) (by positivity))
    exact (add_le_add hkin_bound hl2_bound).trans_eq (by ring)

/-- Ground-state convenience wrapper for `standard_agmon_estimate`. -/
theorem standard_agmon_estimate_of_groundState {d : ℕ}
    {M U : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    (hD : IsGaussGreenBoundaryDomain M D) (hM_open : IsOpen M)
    (hM_bdd : Bornology.IsBounded M) (hU : IsOpen U) (hMU : closure M ⊆ U)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContinuousOn V U)
    (hV_nonneg : ∀ x ∈ M, 0 ≤ V x)
    {h₁ C_lam B_Φ : ℝ} (hh₁ : 0 < h₁) (hC_lam : 0 ≤ C_lam) (hB_Φ : 0 ≤ B_Φ)
    {mod_ω : ℝ → ℝ} (hω_pos : ∀ δ > 0, 0 < mod_ω δ)
    (hω_tendsto : Tendsto mod_ω (𝓝[>] 0) (𝓝 0))
    {lam₀ : ℝ → ℝ} {u₀ : ℝ → EuclideanSpace ℝ (Fin d) → ℂ}
    {Φ₀ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hgs : ∀ h ∈ Ioc 0 h₁, IsNormalizedDirichletGroundState M h 0 0 V (lam₀ h) (u₀ h))
    (hlam₀_le : ∀ h ∈ Ioc 0 h₁, lam₀ h ≤ C_lam * h)
    (hΦ₀_eik : ∀ h ∈ Ioc 0 h₁, IsEikonalSubsolution M (fun x ↦ V x - lam₀ h) (Φ₀ h))
    (hΦ₀_le : ∀ h ∈ Ioc 0 h₁, ∀ x ∈ M, Φ₀ h x ≤ B_Φ)
    (hΦ₀_well : ∀ h ∈ Ioc 0 h₁, ∀ ε > 0, ∀ x ∈ M, V x - lam₀ h < ε → Φ₀ h x ≤ mod_ω ε) :
    ∃ a : ℝ → ℝ, (∀ δ > 0, 0 < a δ) ∧ Tendsto a (𝓝[>] 0) (𝓝 0) ∧
      ∀ δ ∈ Ioo (0 : ℝ) 1, ∃ C_δ > 0, ∃ h_δ > 0, ∀ h ∈ Ioc 0 h_δ,
        h ^ 2 * (∫ x in M, ∑ j : Fin d,
          ‖fderiv ℝ (fun y ↦ (Real.exp (Φ₀ h y / h) : ℂ) * u₀ h y) x
            (EuclideanSpace.single j 1)‖ ^ 2) +
        (∫ x in M, Real.exp (2 * Φ₀ h x / h) * ‖u₀ h x‖ ^ 2) ≤
          C_δ * Real.exp (2 * a δ / h) :=
  standard_agmon_estimate hD hM_open hM_bdd hU hMU hV hV_nonneg hh₁ hC_lam hB_Φ hω_pos hω_tendsto
    (fun h hh ↦ (isNormalizedDirichletGroundState_iff.mp (hgs h hh)).1)
    (fun h hh ↦ (isNormalizedDirichletGroundState_iff.mp (hgs h hh)).2.1)
    (fun h hh ↦ (isNormalizedDirichletGroundState_iff.mp (hgs h hh)).2.2.1)
    (fun h hh ↦ (isNormalizedDirichletGroundState_iff.mp (hgs h hh)).2.2.2.1)
    hlam₀_le hΦ₀_eik hΦ₀_le hΦ₀_well

/-- Symmetric double-well Agmon estimate for the composite distance
$\widetilde{\Phi}_0(x) = \min(\Phi_0^>(x), \Phi_0^<(x))$ on $M$, where $\Phi_0^>$ and
$\Phi_0^<$ vanish on the respective individual wells $U^>(h)$ and $U^<(h)$ covering
$\{x \in M \mid V(x) \le \lambda_0(h)\}$ and each satisfies the eikonal subsolution inequality on
$M$. -/
theorem standard_agmon_estimate_doubleWell {d : ℕ}
    {M U : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    (hD : IsGaussGreenBoundaryDomain M D) (hM_open : IsOpen M)
    (hM_bdd : Bornology.IsBounded M) (hU : IsOpen U) (hMU : closure M ⊆ U)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContinuousOn V U)
    (hV_nonneg : ∀ x ∈ M, 0 ≤ V x)
    {h₁ C_lam B_Φ : ℝ} (hh₁ : 0 < h₁) (hC_lam : 0 ≤ C_lam) (hB_Φ : 0 ≤ B_Φ)
    {mod_ω : ℝ → ℝ} (hω_pos : ∀ δ > 0, 0 < mod_ω δ)
    (hω_tendsto : Tendsto mod_ω (𝓝[>] 0) (𝓝 0))
    {lam₀ : ℝ → ℝ} {u₀ : ℝ → EuclideanSpace ℝ (Fin d) → ℂ}
    {U_right U_left : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    {Φ_right Φ_left : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hgs : ∀ h ∈ Ioc 0 h₁, IsNormalizedDirichletGroundState M h 0 0 V (lam₀ h) (u₀ h))
    (hlam₀_le : ∀ h ∈ Ioc 0 h₁, lam₀ h ≤ C_lam * h)
    (hwells_cover : ∀ h ∈ Ioc 0 h₁,
      agmonSublevelSet M (fun x ↦ V x - lam₀ h) ⊆ U_right h ∪ U_left h)
    (hΦr_lip : ∀ h ∈ Ioc 0 h₁, ∃ K : ℝ≥0, LipschitzOnWith K (Φ_right h) M)
    (hΦr_cont : ∀ h ∈ Ioc 0 h₁, ContinuousOn (Φ_right h) (closure M))
    (hΦr_nn : ∀ h ∈ Ioc 0 h₁, ∀ x ∈ M, 0 ≤ Φ_right h x)
    (hΦr_zero : ∀ h ∈ Ioc 0 h₁, ∀ x ∈ U_right h, Φ_right h x = 0)
    (hΦr_eik : ∀ h ∈ Ioc 0 h₁, ∀ᵐ x ∂MeasureTheory.volume.restrict M,
      ‖gradient (Φ_right h) x‖ ^ 2 ≤ max (V x - lam₀ h) 0)
    (hΦl_lip : ∀ h ∈ Ioc 0 h₁, ∃ K : ℝ≥0, LipschitzOnWith K (Φ_left h) M)
    (hΦl_cont : ∀ h ∈ Ioc 0 h₁, ContinuousOn (Φ_left h) (closure M))
    (hΦl_nn : ∀ h ∈ Ioc 0 h₁, ∀ x ∈ M, 0 ≤ Φ_left h x)
    (hΦl_zero : ∀ h ∈ Ioc 0 h₁, ∀ x ∈ U_left h, Φ_left h x = 0)
    (hΦl_eik : ∀ h ∈ Ioc 0 h₁, ∀ᵐ x ∂MeasureTheory.volume.restrict M,
      ‖gradient (Φ_left h) x‖ ^ 2 ≤ max (V x - lam₀ h) 0)
    (hΦ_le : ∀ h ∈ Ioc 0 h₁, ∀ x ∈ M, min (Φ_right h x) (Φ_left h x) ≤ B_Φ)
    (hΦ_well : ∀ h ∈ Ioc 0 h₁, ∀ ε > 0, ∀ x ∈ M,
      V x - lam₀ h < ε → min (Φ_right h x) (Φ_left h x) ≤ mod_ω ε) :
    ∃ a : ℝ → ℝ, (∀ δ > 0, 0 < a δ) ∧ Tendsto a (𝓝[>] 0) (𝓝 0) ∧
      ∀ δ ∈ Ioo (0 : ℝ) 1, ∃ C_δ > 0, ∃ h_δ > 0, ∀ h ∈ Ioc 0 h_δ,
        h ^ 2 * (∫ x in M, ∑ j : Fin d, ‖fderiv ℝ (fun y ↦
          (Real.exp (min (Φ_right h y) (Φ_left h y) / h) : ℂ) * u₀ h y) x
            (EuclideanSpace.single j 1)‖ ^ 2) +
        (∫ x in M, Real.exp (2 * min (Φ_right h x) (Φ_left h x) / h) * ‖u₀ h x‖ ^ 2) ≤
          C_δ * Real.exp (2 * a δ / h) :=
  standard_agmon_estimate_of_groundState hD hM_open hM_bdd hU hMU hV hV_nonneg hh₁ hC_lam hB_Φ
    hω_pos hω_tendsto hgs hlam₀_le
    (fun h hh ↦ isEikonalSubsolution_min_of_wells hM_open (hwells_cover h hh)
      (hΦr_lip h hh) (hΦr_cont h hh) (hΦr_nn h hh) (hΦr_zero h hh) (hΦr_eik h hh)
      (hΦl_lip h hh) (hΦl_cont h hh) (hΦl_nn h hh) (hΦl_zero h hh) (hΦl_eik h hh))
    hΦ_le hΦ_well

end ScalarAgmon

/-! ### 2. Standard Magnetic Agmon Estimates -/

section MagneticAgmon

private lemma magnetic_agmon_core {d : ℕ} {Ω U : Set (Euc d)} {D : GaussGreenBundle d}
    (hD : IsGaussGreenBoundaryDomain Ω D) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hU : IsOpen U) (hΩU : closure Ω ⊆ U) {h h₀ μ lam : ℝ} (hh_pos : 0 < h) (hh_le : h ≤ h₀)
    {A : Euc d → Euc d} (hA : ContDiffOn ℝ 1 A U) {V : Euc d → ℝ} (hV : ContinuousOn V U)
    {u : Euc d → ℂ} (hu : ContDiffOn ℝ 2 u U)
    (hu_eig : ∀ x ∈ Ω, magSchrodingerOp h μ A V u x = (lam : ℂ) * u x) {K : ℝ≥0} {Φ : Euc d → ℝ}
    (hΦ_lip : LipschitzOnWith K Φ Ω) (hΦ_cont : ContinuousOn Φ (closure Ω)) {δ α β : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hΦd_low : ∀ᵐ x ∂volume.restrict Ω, α ≤ V x - lam - ‖gradient (fun y ↦ (1 - δ) * Φ y) x‖ ^ 2)
    (hΦ_low : ∀ᵐ x ∂volume.restrict Ω, -(V x - lam - ‖gradient Φ x‖ ^ 2) ≤ β) :
    (∫ x in Ω, ‖magMomentum h μ A (fun y ↦ (Real.exp (Φ y / h) : ℂ) * u y) x‖ ^ 2) +
    (∫ x in Ω, Real.exp (2 * Φ x / h) * ‖u x‖ ^ 2) ≤
      (h₀ ^ 2 + β * (h₀ ^ 2 / α) + h₀ ^ 2 / α) * (⨆ x ∈ Ω, Real.exp (2 * δ * Φ x / h)) *
        ∫ x in frontier Ω, Real.exp (2 * (1 - δ) * Φ x / h) *
          ‖starRingEnd ℂ (u x) * fderiv ℝ u x (D.outwardNormal x)‖ ∂D.boundaryMeasure := by
  have hh_sq_le : h ^ 2 ≤ h₀ ^ 2 := by nlinarith
  obtain ⟨hS_nn, hS_le⟩ := exp_le_iSup_mul_exp hΩ_bdd hΦ_cont (δ := δ) (h := h)
  let S : ℝ := ⨆ x ∈ Ω, Real.exp (2 * δ * Φ x / h)
  let B : ℝ := ∫ x in frontier Ω, Real.exp (2 * (1 - δ) * Φ x / h) *
    ‖starRingEnd ℂ (u x) * fderiv ℝ u x (D.outwardNormal x)‖ ∂D.boundaryMeasure
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  let Φd : Euc d → ℝ := fun x ↦ (1 - δ) * Φ x
  have hΦd_lip := lipschitzOnWith_const_mul (1 - δ) hΦ_lip
  have hΦd_cont : ContinuousOn Φd (closure Ω) := continuousOn_const.mul hΦ_cont
  have hcor2 := cor2_eigenfunction_identity hD hΩ_open hΩ_bdd hU hΩU hh_pos.ne' μ hA hV
    hΦd_lip hΦd_cont hu hu_eig
  have hbd2_le := agmon_bdry_re_le hD hΩ_bdd hU hΩU h δ hΦd_lip hΦd_cont hΦ_lip hΦ_cont hu
    (S := 1) fun x _ ↦ by rw [one_mul, ← mul_assoc]
  rw [one_mul] at hbd2_le
  have hexp_d_int := integrableOn_exp_mul_norm_sq hΩ_bdd hΩU h hΦd_cont hu
  have hpot2_int := integrableOn_cor2_eig_pot hΩ_open hΩ_bdd hΩU h hV hΦd_lip hΦd_cont lam hu
  have hint_d_le : ∫ x in Ω, Real.exp (2 * Φd x / h) * ‖u x‖ ^ 2 ≤ (h₀ ^ 2 / α) * B := by
    have hm1 := integral_mono_ae (hexp_d_int.const_mul α) hpot2_int (by
      filter_upwards [hΦd_low] with x hx; rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (by rw [mul_comm α]; exact mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le)
        (sq_nonneg _))
    rw [integral_const_mul] at hm1
    have hkin2_nn : 0 ≤ ∫ x in Ω, ‖magMomentum h μ A (fun y ↦
        (Real.exp (Φd y / h) : ℂ) * u y) x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hm2 : α * ∫ x in Ω, Real.exp (2 * Φd x / h) * ‖u x‖ ^ 2 ≤ h₀ ^ 2 * B := by
      have h1 := mul_le_mul_of_nonneg_left hbd2_le (sq_nonneg h)
      have h2 := mul_le_mul_of_nonneg_right hh_sq_le hB_nn; linarith
    exact ((le_div_iff₀' hα).mpr hm2).trans_eq (by ring)
  have hexp_full := integrableOn_exp_mul_norm_sq hΩ_bdd hΩU h hΦ_cont hu
  have hl2_bound : ∫ x in Ω, Real.exp (2 * Φ x / h) * ‖u x‖ ^ 2 ≤ (h₀ ^ 2 / α) * S * B := by
    have h1 : ∫ x in Ω, Real.exp (2 * Φ x / h) * ‖u x‖ ^ 2 ≤
        S * ∫ x in Ω, Real.exp (2 * Φd x / h) * ‖u x‖ ^ 2 := by
      rw [← integral_const_mul]; refine integral_mono_ae hexp_full (hexp_d_int.const_mul S) ?_
      filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with x hxΩ; rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      simpa only [S, Φd, mul_assoc] using hS_le x (subset_closure hxΩ)
    exact (h1.trans (mul_le_mul_of_nonneg_left hint_d_le hS_nn)).trans_eq (by ring)
  have hcor1 := cor2_eigenfunction_identity hD hΩ_open hΩ_bdd hU hΩU hh_pos.ne' μ hA hV
    hΦ_lip hΦ_cont hu hu_eig
  have hbd1_le := agmon_bdry_re_le hD hΩ_bdd hU hΩU h δ hΦ_lip hΦ_cont hΦ_lip hΦ_cont hu
    (S := S) fun x hx ↦ hS_le x (frontier_subset_closure hx)
  have hpot1_int := integrableOn_cor2_eig_pot hΩ_open hΩ_bdd hΩU h hV hΦ_lip hΦ_cont lam hu
  have hneg_mono := integral_mono_ae hpot1_int.neg (hexp_full.const_mul β) (by
    filter_upwards [hΦ_low] with x hx; rw [Pi.neg_apply]; linarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx (Real.exp_pos (2 * Φ x / h)).le) (sq_nonneg ‖u x‖)])
  simp only [Pi.neg_apply, integral_neg, integral_const_mul] at hneg_mono
  have hbd_h0 : h ^ 2 * ∫ x in frontier Ω, Real.exp (2 * Φ x / h) * (starRingEnd ℂ (u x) *
      fderiv ℝ u x (D.outwardNormal x)).re ∂D.boundaryMeasure ≤ h₀ ^ 2 * S * B := by
    have h1 := mul_le_mul_of_nonneg_left hbd1_le (sq_nonneg h)
    have h2 := mul_le_mul_of_nonneg_right hh_sq_le (mul_nonneg hS_nn hB_nn); linarith
  have hβ_l2 := mul_le_mul_of_nonneg_left hl2_bound hβ
  change _ ≤ (h₀ ^ 2 + β * (h₀ ^ 2 / α) + h₀ ^ 2 / α) * S * B; linarith

/-- Standard magnetic Agmon estimate outside the potential well
($V(x) - \lambda_A(h) \ge m > 0$). -/
theorem magnetic_agmon_estimate {d : ℕ} {Ω U : Set (EuclideanSpace ℝ (Fin d))}
    {D : GaussGreenBundle d} (hD : IsGaussGreenBoundaryDomain Ω D) (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hΩU : closure Ω ⊆ U)
    {μ : ℝ} {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hA : ContDiffOn ℝ 1 A U)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContinuousOn V U)
    {m h₀ : ℝ} (hm : 0 < m) (hh₀ : 0 < h₀)
    {lam_A : ℝ → ℝ} {u_A : ℝ → EuclideanSpace ℝ (Fin d) → ℂ}
    {Φ₀ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (huA_cd : ∀ h ∈ Ioc 0 h₀, ∃ U_h, IsOpen U_h ∧ closure Ω ⊆ U_h ∧ ContDiffOn ℝ 2 (u_A h) U_h)
    (huA_eig : ∀ h ∈ Ioc 0 h₀, ∀ x ∈ Ω,
      magSchrodingerOp h μ A V (u_A h) x = (lam_A h : ℂ) * u_A h x)
    (hV_ge : ∀ h ∈ Ioc 0 h₀, ∀ x ∈ Ω, m ≤ V x - lam_A h)
    (hΦ₀ : ∀ h ∈ Ioc 0 h₀, IsEikonalSubsolution Ω (fun x ↦ V x - lam_A h) (Φ₀ h)) :
    ∀ δ ∈ Ioo (0 : ℝ) 1, ∃ C_δ > 0, ∀ h ∈ Ioc 0 h₀,
      (∫ x in Ω, ‖magMomentum h μ A
        (fun y ↦ (Real.exp (Φ₀ h y / h) : ℂ) * u_A h y) x‖ ^ 2) +
      (∫ x in Ω, Real.exp (2 * Φ₀ h x / h) * ‖u_A h x‖ ^ 2) ≤
        C_δ * (⨆ x ∈ Ω, Real.exp (2 * δ * Φ₀ h x / h)) *
          ∫ x in frontier Ω, Real.exp (2 * (1 - δ) * Φ₀ h x / h) *
            ‖starRingEnd ℂ (u_A h x) * fderiv ℝ (u_A h) x (D.outwardNormal x)‖
            ∂D.boundaryMeasure := by
  intro δ ⟨hδ0, hδ1⟩
  let c : ℝ := 1 - (1 - δ) ^ 2; have hc_pos := one_sub_one_sub_sq_pos hδ0 hδ1
  refine ⟨h₀ ^ 2 + h₀ ^ 2 / (c * m), by positivity, fun h hh_mem ↦ ?_⟩
  obtain ⟨U_h, hUh_open, hΩUh, huA_h⟩ := huA_cd h hh_mem
  obtain ⟨⟨K, hΦ_lip⟩, hΦ_cont, _, _, hΦ_eik⟩ := isEikonalSubsolution_iff.mp (hΦ₀ h hh_mem)
  have hΦd_low : ∀ᵐ x ∂volume.restrict Ω,
      c * m ≤ V x - lam_A h - ‖gradient (fun y ↦ (1 - δ) * Φ₀ h y) x‖ ^ 2 := by
    filter_upwards [ae_restrict_mem hΩ_open.measurableSet, hΦ_eik] with x hxΩ hgrad
    exact (mul_le_mul_of_nonneg_left (hV_ge h hh_mem x hxΩ) hc_pos.le).trans
      (scaled_eikonal_diff hδ1.le ((max_eq_left (hm.le.trans (hV_ge h hh_mem x hxΩ))) ▸ hgrad))
  have hΦ_low : ∀ᵐ x ∂volume.restrict Ω, -(V x - lam_A h - ‖gradient (Φ₀ h) x‖ ^ 2) ≤ 0 := by
    filter_upwards [ae_restrict_mem hΩ_open.measurableSet, hΦ_eik] with x hxΩ hgrad
    linarith [(max_eq_left (hm.le.trans (hV_ge h hh_mem x hxΩ))) ▸ hgrad]
  simpa using magnetic_agmon_core hD hΩ_open hΩ_bdd (hU.inter hUh_open) (subset_inter hΩU hΩUh)
    hh_mem.1 hh_mem.2 (hA.mono inter_subset_left) (hV.mono inter_subset_left)
    (huA_h.mono inter_subset_right) (huA_eig h hh_mem) hΦ_lip hΦ_cont (mul_pos hc_pos hm) le_rfl
    hΦd_low hΦ_low

/-- Potential-well variant of `magnetic_agmon_estimate` assuming $V \ge V_0 > 0$,
$0 \le \lambda_0(h)$, and $\lambda_A(h) \le C_\lambda h$. -/
theorem magnetic_agmon_estimate_of_well {d : ℕ} {Ω U : Set (EuclideanSpace ℝ (Fin d))}
    {D : GaussGreenBundle d} (hD : IsGaussGreenBoundaryDomain Ω D) (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hΩU : closure Ω ⊆ U)
    {μ : ℝ} {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hA : ContDiffOn ℝ 1 A U)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContinuousOn V U)
    {V₀ h₀ C_lam : ℝ} (hV₀ : 0 < V₀) (hh₀ : 0 < h₀) (hC_lam : 0 ≤ C_lam)
    (hV_ge : ∀ x ∈ Ω, V₀ ≤ V x)
    {lam₀ lam_A : ℝ → ℝ} {u_A : ℝ → EuclideanSpace ℝ (Fin d) → ℂ}
    {Φ₀ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (huA_cd : ∀ h ∈ Ioc 0 h₀, ∃ U_h, IsOpen U_h ∧ closure Ω ⊆ U_h ∧ ContDiffOn ℝ 2 (u_A h) U_h)
    (huA_eig : ∀ h ∈ Ioc 0 h₀, ∀ x ∈ Ω,
      magSchrodingerOp h μ A V (u_A h) x = (lam_A h : ℂ) * u_A h x)
    (hlam₀_nn : ∀ h ∈ Ioc 0 h₀, 0 ≤ lam₀ h)
    (hlamA_le : ∀ h ∈ Ioc 0 h₀, lam_A h ≤ C_lam * h)
    (hΦ₀ : ∀ h ∈ Ioc 0 h₀, IsEikonalSubsolution Ω (fun x ↦ V x - lam₀ h) (Φ₀ h)) :
    ∀ δ ∈ Ioo (0 : ℝ) 1, ∃ C_δ > 0, ∃ h_δ > 0, ∀ h ∈ Ioc 0 h_δ,
      (∫ x in Ω, ‖magMomentum h μ A
        (fun y ↦ (Real.exp (Φ₀ h y / h) : ℂ) * u_A h y) x‖ ^ 2) +
      (∫ x in Ω, Real.exp (2 * Φ₀ h x / h) * ‖u_A h x‖ ^ 2) ≤
        C_δ * (⨆ x ∈ Ω, Real.exp (2 * δ * Φ₀ h x / h)) *
          ∫ x in frontier Ω, Real.exp (2 * (1 - δ) * Φ₀ h x / h) *
            ‖starRingEnd ℂ (u_A h x) * fderiv ℝ (u_A h) x (D.outwardNormal x)‖
            ∂D.boundaryMeasure := by
  intro δ ⟨hδ0, hδ1⟩
  let c : ℝ := 1 - (1 - δ) ^ 2; have hc_pos := one_sub_one_sub_sq_pos hδ0 hδ1
  let m : ℝ := c * V₀ / 2; have hm : 0 < m := by positivity
  let h_δ : ℝ := min h₀ (m / (C_lam + 1))
  refine ⟨h₀ ^ 2 * (1 + C_lam * h_δ / m + 1 / m), by positivity, h_δ,
    lt_min hh₀ (div_pos hm (by linarith)), fun h hh_mem ↦ ?_⟩
  have hh0_mem : h ∈ Ioc 0 h₀ := ⟨hh_mem.1, hh_mem.2.trans (min_le_left _ _)⟩
  have hCh_le_m : C_lam * h ≤ m := by
    have := (le_div_iff₀' (by linarith : 0 < C_lam + 1)).mp (hh_mem.2.trans (min_le_right _ _))
    linarith [hh_mem.1]
  obtain ⟨U_h, hUh_open, hΩUh, huA_h⟩ := huA_cd h hh0_mem
  obtain ⟨⟨K, hΦ_lip⟩, hΦ_cont, _, _, hΦ_eik⟩ := isEikonalSubsolution_iff.mp (hΦ₀ h hh0_mem)
  have hΦd_low : ∀ᵐ x ∂volume.restrict Ω,
      m ≤ V x - lam_A h - ‖gradient (fun y ↦ (1 - δ) * Φ₀ h y) x‖ ^ 2 := by
    filter_upwards [ae_restrict_mem hΩ_open.measurableSet, hΦ_eik] with x hxΩ hgrad
    have h1 := scaled_eikonal_diff hδ1.le
      (hgrad.trans (max_le (by linarith [hlam₀_nn h hh0_mem]) (hV₀.le.trans (hV_ge x hxΩ))))
    have h2 : c * V₀ ≤ c * V x := mul_le_mul_of_nonneg_left (hV_ge x hxΩ) hc_pos.le
    have h3 := hlamA_le h hh0_mem; have hm_eq : m = c * V₀ - m := by simp [m]; ring
    linarith
  have hΦ_low : ∀ᵐ x ∂volume.restrict Ω,
      -(V x - lam_A h - ‖gradient (Φ₀ h) x‖ ^ 2) ≤ C_lam * h_δ := by
    filter_upwards [ae_restrict_mem hΩ_open.measurableSet, hΦ_eik] with x hxΩ hgrad
    have hgrad_le_V := hgrad.trans
      (max_le (by linarith [hlam₀_nn h hh0_mem]) (hV₀.le.trans (hV_ge x hxΩ)))
    linarith [hlamA_le h hh0_mem, mul_le_mul_of_nonneg_left hh_mem.2 hC_lam]
  have hcore := magnetic_agmon_core hD hΩ_open hΩ_bdd (hU.inter hUh_open) (subset_inter hΩU hΩUh)
    hh0_mem.1 hh0_mem.2 (hA.mono inter_subset_left) (hV.mono inter_subset_left)
    (huA_h.mono inter_subset_right) (huA_eig h hh0_mem) hΦ_lip hΦ_cont hm
    (mul_nonneg hC_lam (lt_min hh₀ (div_pos hm (by linarith))).le) hΦd_low hΦ_low
  rw [show h₀ ^ 2 + C_lam * h_δ * (h₀ ^ 2 / m) + h₀ ^ 2 / m =
    h₀ ^ 2 * (1 + C_lam * h_δ / m + 1 / m) by ring] at hcore; exact hcore

/-- Exponentially decaying Agmon bound derived from `magnetic_agmon_estimate_of_well` when the
eigenfunction boundary data on $\partial\Omega$ decays strictly faster than $e^{-\Phi_0(x)/h}$
(`JPCS_QTS12_Rouleux.tex`, lines 268–281). Note that line 279 prints
$\mathcal{O}(e^{-\varepsilon_1 h})$, whereas this theorem proves the stronger semiclassical bound
$C_1 e^{-\varepsilon_1/h}$ on $(0, h_1]$ (which implies the printed rate on
$(0, \min(h_1, 1)]$). -/
theorem magnetic_agmon_estimate_decay_of_boundary_dominance {d : ℕ}
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    (hD : IsGaussGreenBoundaryDomain Ω D) (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hΩU : closure Ω ⊆ U)
    {μ : ℝ} {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hA : ContDiffOn ℝ 1 A U)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContinuousOn V U)
    {V₀ h₀ C_lam B_Φ ε₀ C_bd : ℝ} (hV₀ : 0 < V₀) (hh₀ : 0 < h₀) (hC_lam : 0 ≤ C_lam)
    (hB_Φ : 0 ≤ B_Φ) (hε₀ : 0 < ε₀) (hC_bd : 0 ≤ C_bd)
    (hV_ge : ∀ x ∈ Ω, V₀ ≤ V x)
    {lam₀ lam_A : ℝ → ℝ} {u_A : ℝ → EuclideanSpace ℝ (Fin d) → ℂ}
    {Φ₀ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (huA_cd : ∀ h ∈ Ioc 0 h₀, ∃ U_h, IsOpen U_h ∧ closure Ω ⊆ U_h ∧ ContDiffOn ℝ 2 (u_A h) U_h)
    (huA_eig : ∀ h ∈ Ioc 0 h₀, ∀ x ∈ Ω,
      magSchrodingerOp h μ A V (u_A h) x = (lam_A h : ℂ) * u_A h x)
    (hlam₀_nn : ∀ h ∈ Ioc 0 h₀, 0 ≤ lam₀ h)
    (hlamA_le : ∀ h ∈ Ioc 0 h₀, lam_A h ≤ C_lam * h)
    (hΦ₀ : ∀ h ∈ Ioc 0 h₀, IsEikonalSubsolution Ω (fun x ↦ V x - lam₀ h) (Φ₀ h))
    (hΦ₀_le : ∀ h ∈ Ioc 0 h₀, ∀ x ∈ Ω, Φ₀ h x ≤ B_Φ)
    (hbdry_fast : ∀ h ∈ Ioc 0 h₀, ∀ x ∈ frontier Ω,
      ‖starRingEnd ℂ (u_A h x) * fderiv ℝ (u_A h) x (D.outwardNormal x)‖ ≤
        C_bd * Real.exp (-2 * (Φ₀ h x + ε₀) / h)) :
    ∃ ε₁ > 0, ∃ C₁ > 0, ∃ h₁ > 0, ∀ h ∈ Ioc 0 h₁,
      (∫ x in Ω, ‖magMomentum h μ A
        (fun y ↦ (Real.exp (Φ₀ h y / h) : ℂ) * u_A h y) x‖ ^ 2) +
      (∫ x in Ω, Real.exp (2 * Φ₀ h x / h) * ‖u_A h x‖ ^ 2) ≤
        C₁ * Real.exp (-ε₁ / h) := by
  let δ : ℝ := min (1 / 2 : ℝ) (ε₀ / (2 * (B_Φ + 1)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hε₀ (by positivity))
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδB : 2 * δ * B_Φ ≤ ε₀ := by
    have h1 : δ ≤ ε₀ / (2 * (B_Φ + 1)) := min_le_right _ _
    have h2 : 2 * δ * (B_Φ + 1) ≤ ε₀ := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (B_Φ + 1))
      rw [mul_div_cancel₀ _ (by positivity)] at hmul
      linarith
    nlinarith [hδ0]
  obtain ⟨C_δ, hC_δ, h_δ, hh_δ, hbound⟩ := magnetic_agmon_estimate_of_well hD hΩ_open hΩ_bdd hU hΩU
    hA hV hV₀ hh₀ hC_lam hV_ge huA_cd huA_eig hlam₀_nn hlamA_le hΦ₀ δ ⟨hδ0, hδ1⟩
  rcases isGaussGreenBoundaryDomain_iff.mp hD with ⟨_, _, _, hfin, _, _, _, _⟩
  have : IsFiniteMeasure D.boundaryMeasure := hfin
  let σtot : ℝ := D.boundaryMeasure.real (frontier Ω)
  have hσtot : 0 ≤ σtot := measureReal_nonneg
  let h₁ := min h₀ h_δ
  refine ⟨ε₀, hε₀, C_δ * C_bd * σtot + 1, by positivity, h₁, lt_min hh₀ hh_δ, fun h hh_mem ↦ ?_⟩
  have hh0 : h ∈ Ioc 0 h₀ := ⟨hh_mem.1, hh_mem.2.trans (min_le_left _ _)⟩
  have hhd : h ∈ Ioc 0 h_δ := ⟨hh_mem.1, hh_mem.2.trans (min_le_right _ _)⟩
  have hh_pos : 0 < h := hh_mem.1
  have hbase := hbound h hhd
  obtain ⟨⟨K, hΦ_lip⟩, hΦ_cont, hΦ_nn, _, _⟩ := isEikonalSubsolution_iff.mp (hΦ₀ h hh0)
  have hsup_nn : 0 ≤ ⨆ x ∈ Ω, Real.exp (2 * δ * Φ₀ h x / h) := by
    refine le_trans (by
      by_cases h0 : (0 : Euc d) ∈ Ω
      · rw [ciSup_pos h0]; exact (Real.exp_pos _).le
      · rw [ciSup_neg h0, Real.sSup_empty]) (le_ciSup ?_ 0)
    refine ⟨Real.exp (2 * δ * B_Φ / h), ?_⟩
    rintro _ ⟨y, rfl⟩; dsimp only
    by_cases hy : y ∈ Ω
    · rw [ciSup_pos hy]; exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hΦ₀_le h hh0 y hy) (by positivity)) hh_pos.le)
    · rw [ciSup_neg hy, Real.sSup_empty]; exact (Real.exp_pos _).le
  have hsup_le : ⨆ x ∈ Ω, Real.exp (2 * δ * Φ₀ h x / h) ≤ Real.exp (2 * δ * B_Φ / h) := by
    refine ciSup_le fun y ↦ ?_
    by_cases hy : y ∈ Ω
    · rw [ciSup_pos hy]; exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hΦ₀_le h hh0 y hy) (by positivity)) hh_pos.le)
    · rw [ciSup_neg hy, Real.sSup_empty]; exact (Real.exp_pos _).le
  obtain ⟨U_h, hUh_open, hΩUh, huA_h⟩ := huA_cd h hh0
  have hΦ_nn_fr : ∀ x ∈ frontier Ω, 0 ≤ Φ₀ h x := fun x hx ↦ by
    have : (𝓝[Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hx)
    exact ge_of_tendsto ((hΦ_cont x (frontier_subset_closure hx)).tendsto.mono_left
      (nhdsWithin_mono x subset_closure))
      (eventually_nhdsWithin_of_forall fun y hy ↦ hΦ_nn y hy)
  have hbd_int_meas : IntegrableOn (fun x ↦ Real.exp (2 * (1 - δ) * Φ₀ h x / h) *
      ‖starRingEnd ℂ (u_A h x) * fderiv ℝ (u_A h) x (D.outwardNormal x)‖)
      (frontier Ω) D.boundaryMeasure :=
    IntegrableOn.congr_fun (integrableOn_agmon_bdry_complex hD hΩ_bdd (hU.inter hUh_open)
      (subset_inter hΩU hΩUh) h
      (lipschitzOnWith_const_mul (1 - δ) (lipschitzOnWith_closure_of_continuousOn hΦ_lip hΦ_cont))
      (huA_h.mono inter_subset_right)).norm
      (fun x _ ↦ by simp only [mul_assoc, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]) isClosed_frontier.measurableSet
  have hbd_le : ∫ x in frontier Ω, Real.exp (2 * (1 - δ) * Φ₀ h x / h) *
      ‖starRingEnd ℂ (u_A h x) * fderiv ℝ (u_A h) x (D.outwardNormal x)‖ ∂D.boundaryMeasure ≤
      (C_bd * Real.exp (-2 * ε₀ / h)) * σtot := by
    have hconst : ∫ _ in frontier Ω, C_bd * Real.exp (-2 * ε₀ / h) ∂D.boundaryMeasure =
        (C_bd * Real.exp (-2 * ε₀ / h)) * σtot := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    refine setIntegral_mono_on hbd_int_meas integrableOn_const isClosed_frontier.measurableSet
      fun x hx ↦ ?_
    have h1 := mul_le_mul_of_nonneg_left (hbdry_fast h hh0 x hx)
      (Real.exp_pos (2 * (1 - δ) * Φ₀ h x / h)).le
    have h2 : Real.exp (2 * (1 - δ) * Φ₀ h x / h) * Real.exp (-2 * (Φ₀ h x + ε₀) / h) ≤
        Real.exp (-2 * ε₀ / h) := by
      rw [← Real.exp_add, ← add_div]
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hh_pos.le)
      have hnn := hΦ_nn_fr x hx
      nlinarith [hδ0]
    exact h1.trans (by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left h2 hC_bd)
  have hprod_le : C_δ * (⨆ x ∈ Ω, Real.exp (2 * δ * Φ₀ h x / h)) *
      ∫ x in frontier Ω, Real.exp (2 * (1 - δ) * Φ₀ h x / h) *
        ‖starRingEnd ℂ (u_A h x) * fderiv ℝ (u_A h) x (D.outwardNormal x)‖ ∂D.boundaryMeasure ≤
      (C_δ * C_bd * σtot) * Real.exp (-ε₀ / h) := by
    have h0 := mul_le_mul (mul_le_mul_of_nonneg_left hsup_le hC_δ.le) hbd_le
      (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      (mul_nonneg hC_δ.le (Real.exp_pos _).le)
    refine h0.trans ?_
    rw [show C_δ * Real.exp (2 * δ * B_Φ / h) * (C_bd * Real.exp (-2 * ε₀ / h) * σtot) =
      (C_δ * C_bd * σtot) * (Real.exp (2 * δ * B_Φ / h) * Real.exp (-2 * ε₀ / h)) by ring,
      ← Real.exp_add, ← add_div]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hh_pos.le))
      (by positivity)
    linarith
  exact hbase.trans (hprod_le.trans (by
    nlinarith [Real.exp_pos (-ε₀ / h)]))

end MagneticAgmon

/-! ### 3. Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-degenerate witness on the unit disk $B(0, 1) \subset \mathbb{R}^2$ with nonzero
magnetic potential $A(x) = (-x_1, x_0)$, nonzero complex wavefunction $u(x) = 1 + i x_0$, and
non-constant Lipschitz phases $\Phi_R(x) = \|x\|$ (non-$C^1$ at $0$) and $\Phi_I(x) = x_0$,
satisfying all hypotheses and the identity of `agmon_identity_prop1`. -/
theorem agmon_identities_nonvacuous :
    ∃ (Ω U : Set (EuclideanSpace ℝ (Fin 2))) (D : GaussGreenBundle 2)
      (h μ : ℝ) (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (V Φ_R Φ_I : EuclideanSpace ℝ (Fin 2) → ℝ)
      (u : EuclideanSpace ℝ (Fin 2) → ℂ) (K_R K_I : ℝ≥0),
      IsGaussGreenBoundaryDomain Ω D ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧
      IsOpen U ∧ closure Ω ⊆ U ∧ h ≠ 0 ∧ ContDiffOn ℝ 1 A U ∧ ContinuousOn V U ∧
      LipschitzOnWith K_R Φ_R (closure Ω) ∧ LipschitzOnWith K_I Φ_I (closure Ω) ∧
      ContDiffOn ℝ 2 u U ∧
      (∃ x ∈ Ω, A x ≠ 0) ∧ (∃ x ∈ Ω, u x ≠ 0) ∧
      (∃ x ∈ Ω, ∃ y ∈ Ω, Φ_R x ≠ Φ_R y) ∧ (∃ x ∈ Ω, ∃ y ∈ Ω, Φ_I x ≠ Φ_I y) ∧
      (∫ x in Ω, ‖magMomentum h μ A
        (fun y ↦ Complex.exp (((Φ_R y : ℂ) + Complex.I * (Φ_I y : ℂ)) / (h : ℂ)) * u y)
          x‖ ^ 2) +
      (∫ x in Ω, Real.exp (2 * Φ_R x / h) *
        (V x - ‖gradient Φ_R x‖ ^ 2 - ‖gradient Φ_I x‖ ^ 2 +
          2 * μ * ⟪gradient Φ_I x, A x⟫_ℝ) * ‖u x‖ ^ 2) -
      h * ∫ x in Ω, Real.exp (2 * Φ_R x / h) * ⟪quantumCurrent u x, gradient Φ_I x⟫_ℝ =
      (∫ x in Ω, Real.exp (2 * Φ_R x / h) *
        (magSchrodingerOp h μ A V u x * starRingEnd ℂ (u x)).re) +
      h ^ 2 * ∫ x in frontier Ω, Real.exp (2 * Φ_R x / h) *
        (starRingEnd ℂ (u x) * fderiv ℝ u x (D.outwardNormal x)).re ∂D.boundaryMeasure := by
  let Ω : Set (Euc 2) := ball 0 1
  let D : GaussGreenBundle 2 := PaperLib.MeasureTheory.ballGaussGreenBundle 2 0 1
  let A : Euc 2 → Euc 2 := fun x ↦ WithLp.toLp 2 ![-x 1, x 0]
  let V : Euc 2 → ℝ := fun x ↦ ‖x‖ ^ 2; let Φ_R : Euc 2 → ℝ := fun x ↦ ‖x‖
  let Φ_I : Euc 2 → ℝ := fun x ↦ x 0; let u : Euc 2 → ℂ := fun x ↦ 1 + Complex.I * (x 0 : ℂ)
  have hD :=
    PaperLib.MeasureTheory.isGaussGreenBoundaryDomain_ball (n := 2) (by norm_num) 0 zero_lt_one
  have hA : ContDiffOn ℝ 1 A univ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun j ↦ by
      fin_cases j
      · exact ((EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.neg).contDiffOn
      · exact (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.contDiffOn)
  have hV : ContinuousOn V univ := (continuous_norm.pow 2).continuousOn
  have hΦR : LipschitzOnWith 1 Φ_R (closure Ω) :=
    (lipschitzWith_iff_norm_sub_le.mpr fun x y ↦ by
      simpa using abs_norm_sub_norm_le x y).lipschitzOnWith
  have hΦI : LipschitzOnWith 1 Φ_I (closure Ω) := LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
    simpa [Φ_I, Real.dist_eq, dist_eq_norm] using PiLp.norm_apply_le (x - y) 0
  have hu : ContDiffOn ℝ 2 u univ := (contDiff_const.add (contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp
      (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff))).contDiffOn
  let p : Euc 2 := (1 / 2 : ℝ) • EuclideanSpace.single 0 1
  have hp_norm : ‖p‖ = 1 / 2 := by simp [p, norm_smul, PiLp.norm_single]
  have hp_mem : p ∈ Ω := by simp [Ω, hp_norm]; norm_num
  have hA_ne : A p ≠ 0 := fun h0 ↦ by
    have h1 : A p 1 = 0 := by simp [h0]
    simp [A, p, PiLp.smul_apply] at h1
  exact ⟨Ω, univ, D, 1, 1, A, V, Φ_R, Φ_I, u, 1, 1, hD, isOpen_ball, isBounded_ball, isOpen_univ,
    subset_univ _, one_ne_zero, hA, hV, hΦR, hΦI, hu, ⟨p, hp_mem, hA_ne⟩,
    ⟨0, by simp [Ω], by simp [u]⟩, ⟨0, by simp [Ω], p, hp_mem, by simp [Φ_R, hp_norm]⟩,
    ⟨0, by simp [Ω], p, hp_mem, by simp [Φ_I, p, PiLp.smul_apply]⟩,
    agmon_identity_prop1 hD isOpen_ball isBounded_ball isOpen_univ (subset_univ _)
      one_ne_zero 1 hA hV hΦR hΦI hu⟩

end NonVacuity

end Papers.arxiv_2310_08190

end
