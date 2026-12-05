module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucian Beznea, Alexandra Teodor, "Positive
   solutions to semilinear Dirichlet problems with general boundary data", arXiv:2312.00126,
   https://arxiv.org/abs/2312.00126. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00126.SemilinearFixedPoint

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Semilinear Elliptic Dirichlet Problems with General Boundary Data

This module formalizes the main existence, regularity, Picard approximation, sufficient criteria,
and uniqueness results of Section 3 of Lucian Beznea and Alexandra Teodor, *Positive solutions to
semilinear Dirichlet problems with general boundary data* (`arXiv:2312.00126`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_00126.lemma_3_2_linearized_weak_sol`: linearized weak Dirichlet regularity,
  Duhamel identity $(T u)(x) - (H_D \phi)(x) = G_D(q_u T u)(x)$, and harmonic-controlled
  convergence $T u \xrightarrow{H_D g} \phi$ for every $u \in \Lambda$.
* `Papers.arxiv_2312_00126.theorem_3_1_semilinear_existence`: existence of a positive continuous
  weak solution $u_0 \in \Lambda$ to $\frac{1}{2}\Delta u - F(\cdot, u) = 0$ on $D$ converging to
  $\phi$ controlled by $k = H_D g$ via Banach's fixed-point theorem.
* `Papers.arxiv_2312_00126.remark_3_3_picard_uniform_convergence`: iterative probabilistic
  representation $v_{n+1} = \mathbb{E}^{\cdot}[e_{q_{v_n}}(\tau_D)\phi(X(\tau_D))]$ converging
  uniformly on $D$ to the weak solution.
* `Papers.arxiv_2312_00126.example_1_uniform_lipschitz_of_deriv_bound`,
  `Papers.arxiv_2312_00126.example_2_uniform_lipschitz_of_contDiff`: differentiable and $C^1$
  sufficient conditions ensuring a uniform Lipschitz constant for $H_x$ on $[m, \widetilde{m}]$.
* `Papers.arxiv_2312_00126.theorem_3_4_semilinear_uniqueness`: uniqueness of weak solutions in
  $\Lambda$ to the nonlinear Dirichlet problem with boundary data $\phi$.
* `Papers.arxiv_2312_00126.semilinear_unitBall_three_benchmark`: non-degenerate intended-domain
  witness on $B(0, 1) \subset \mathbb{R}^3$ with discontinuous boundary data and saturated
  nonlinear reaction $F(x, u) = \frac{1}{4}\frac{u^2}{1 + u}$.

## Source correspondence

* `main.tex`:
  - Theorem 3.1 (`main.tex:619-646, 650-779, 857-863`,
    Eqs. `(3.2)`–`(3.6)`): `theorem_3_1_semilinear_existence`.
  - Lemma 3.2 (`main.tex:781-856`, Eqs. `(3.7)`–`(3.10)`):
    `lemma_3_2_linearized_weak_sol`.
  - Remark 3.3 (`main.tex:867-876`):
    `remark_3_3_picard_uniform_convergence`.
  - Examples (1) and (2) (`main.tex:880-898`):
    `example_1_uniform_lipschitz_of_deriv_bound`, `example_2_uniform_lipschitz_of_contDiff`.
  - Theorem 3.4 (`main.tex:905-930`):
    `theorem_3_4_semilinear_uniqueness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_00126

open Bornology Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set
  TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

private lemma locallyIntegrableOn_congr_of_eqOn {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LocallyIntegrableOn f D volume)
    (heq : EqOn g f D) : LocallyIntegrableOn g D volume := by
  intro x hx
  obtain ⟨s, hs, hfs⟩ := hf x hx
  rw [hD.nhdsWithin_eq hx] at hs ⊢
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := _root_.mem_nhds_iff.mp hs
  refine ⟨U ∩ D, (hU_open.inter hD).mem_nhds ⟨hxU, hx⟩, ?_⟩
  exact (hfs.mono_set (inter_subset_left.trans hU_sub)).congr_fun
    (fun y hy ↦ (heq hy.2).symm) (hU_open.inter hD).measurableSet

/-- Linearized weak Dirichlet regularity for $T u$ ($u \in \Lambda$): $T u$ satisfies the Duhamel
representation $(T u)(x) - (H_D \phi)(x) = G_D(q_u \cdot T u)(x)$, is continuous and bounded on
$D$, solves $\frac{1}{2}\Delta v - \frac{F(\cdot, u)}{u} v = 0$ weakly on $D$, and converges to
$\phi$ controlled by $k = H_D g$ for a nonnegative Borel function $g$. -/
theorem lemma_3_2_linearized_weak_sol {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : Bornology.IsBounded D)
    (hconn : IsConnected D) (hsolv : IsClassicalDirichletSolvable D)
    {U ϕ : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsGreenTightOn D U)
    (hU_nn : ∀ x ∈ D, 0 ≤ U x) (hϕ : IsBddNonnegBorelOn (frontier D) ϕ)
    (hγ_pos : 0 < boundaryInfOn D ϕ)
    {b : ℝ≥0∞} {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_nn : ∀ x ∈ D, ∀ y : ℝ, 0 < y → ENNReal.ofReal y < b → 0 ≤ F x y)
    (hF_le : ∀ x ∈ D, ∀ y : ℝ, 0 < y → ENNReal.ofReal y < b → F x y ≤ U x * y)
    (hmUpper_lt : ENNReal.ofReal (sliceUpperBound D ϕ) < b)
    (u : AdmissibleSlice D (sliceLowerBound d D U ϕ) (sliceUpperBound D ϕ)) :
    let Tu := semilinearFixedPointOp d D F ϕ u
    (∀ x ∈ D, Tu x - ProbabilityTheory.brownianHarmonicOp d D ϕ x =
        greenPotentialOp d D (fun y ↦ semilinearPotential F u y * Tu y) x) ∧
      ContinuousOn Tu D ∧
      (∀ x ∈ D, sliceLowerBound d D U ϕ ≤ Tu x ∧ Tu x ≤ sliceUpperBound D ϕ) ∧
      ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
        Measurable g ∧ (∀ z, 0 ≤ g z) ∧
        (∀ x ∈ D, Integrable g (ProbabilityTheory.brownianHarmonicMeasure d D x)) ∧
        HarmonicOnNhd (ProbabilityTheory.brownianHarmonicOp d D g) D ∧
        Filter.TendstoControlled D Tu (ProbabilityTheory.brownianHarmonicOp d D g)
          (fun z ↦ (ϕ z : EReal)) ∧
        IsWeakSchrodingerDirichletSol D (semilinearPotential F u)
          (fun z ↦ (ϕ z : EReal)) Tu ∧
        IsWeakNonlinearDirichletSol D (fun x y ↦ (F x (u x) / u x) * y) ϕ Tu := by
  intro Tu
  have hreg : ∀ ξ ∈ frontier D, ∃ w, TauCeti.IsBarrier D ξ w :=
    (isClassicalDirichletSolvable_iff_forall_exists_isBarrier hD hbdd).mp hsolv
  have hm_pos : 0 < sliceLowerBound d D U ϕ := sliceLowerBound_pos d D U ϕ hγ_pos
  have hmUpper_nn : 0 ≤ sliceUpperBound D ϕ := supNormOn_nonneg _ _
  obtain ⟨-, hq_le, -, -, hq_gt⟩ := semilinearPotential_bounds_and_greenTight hD hU hU_nn
    hF_meas hF_nn hF_le hm_pos hmUpper_lt u
  have hduhamel : ∀ x ∈ D, Tu x - ProbabilityTheory.brownianHarmonicOp d D ϕ x =
      greenPotentialOp d D (fun y ↦ semilinearPotential F u y * Tu y) x := fun x hx ↦
    ProbabilityTheory.brownianFeynmanKacBoundaryOp_sub_harmonicOp_eq_greenPotential
      hd hD hbdd hq_gt hq_le hϕ.measurable (fun z hz ↦ hϕ.abs_le_supNormOn hz) hx
  obtain ⟨hTu_cont, _, hTu_weak⟩ :=
    ProbabilityTheory.isWeakSchrodingerOn_brownianFeynmanKacBoundaryOp
      hd hD hbdd hreg hq_gt hq_le hϕ.measurable hmUpper_nn (fun z hz ↦ hϕ.abs_le_supNormOn hz)
  obtain ⟨g, hg_m, hg_nn, hg_int, hk_harm, htc⟩ :=
    ProbabilityTheory.exists_harmonicControl_brownianFeynmanKacBoundaryOp
      hd hD hconn hbdd hreg hq_gt hq_le hϕ.measurable (fun z hz ↦ hϕ.nonneg hz)
      (fun z hz ↦ hϕ.le_supNormOn hz)
  have hschr_sol : IsWeakSchrodingerDirichletSol D (semilinearPotential F u)
      (fun z ↦ (ϕ z : EReal)) Tu :=
    ⟨hTu_cont, hTu_weak, ProbabilityTheory.brownianHarmonicOp d D g,
      hk_harm.isSuperharmonicOn hD, htc⟩
  have hTu_pos : ∀ x ∈ D, 0 < Tu x := fun x hx ↦
    hm_pos.trans_le (semilinearFixedPointOp_mem_slice hd hD hbdd hU hU_nn hϕ hγ_pos
      hF_meas hF_nn hF_le hmUpper_lt u hx).1
  have hnonlin_sol : IsWeakNonlinearDirichletSol D (fun x y ↦ (F x (u x) / u x) * y) ϕ Tu := by
    rw [isWeakNonlinearDirichletSol_iff_isWeakSchrodingerOn_div fun x hx ↦ (hTu_pos x hx).ne']
    refine ⟨hTu_cont, ?_, ProbabilityTheory.brownianHarmonicOp d D g,
      hk_harm.isSuperharmonicOn hD, htc⟩
    refine ⟨hD, hTu_weak.2.1, ?_, fun ψ hψ hsupp hsubD ↦ ?_⟩
    · refine locallyIntegrableOn_congr_of_eqOn hD hTu_weak.2.2.1 fun x hx ↦ ?_
      rw [Pi.mul_apply, Pi.mul_apply, neg_div, mul_div_cancel_right₀ _ (hTu_pos x hx).ne',
        semilinearPotential_def, neg_div]
      rfl
    · have hpde := hTu_weak.2.2.2 ψ hψ hsupp hsubD
      have hint_eq : (∫ x in D, (-((F x (u x) / u x) * Tu x) / Tu x) * Tu x * ψ x) =
          ∫ x in D, semilinearPotential F u x * Tu x * ψ x := by
        refine setIntegral_congr_fun hD.measurableSet fun x hx ↦ ?_
        rw [neg_div, mul_div_cancel_right₀ _ (hTu_pos x hx).ne', semilinearPotential_def, neg_div]
      rw [hint_eq]
      exact hpde
  exact ⟨hduhamel, hTu_cont,
    fun x hx ↦ semilinearFixedPointOp_mem_slice hd hD hbdd hU hU_nn hϕ hγ_pos
      hF_meas hF_nn hF_le hmUpper_lt u hx,
    g, hg_m, hg_nn, hg_int, hk_harm, htc, hschr_sol, hnonlin_sol⟩

/-- Existence of a positive continuous weak solution to the semilinear Dirichlet problem
$\frac{1}{2}\Delta u - F(\cdot, u) = 0$ on $D$ with general bounded nonnegative Borel boundary data
$\phi \in b\mathcal{B}_+(\partial D)$ ($\gamma_0 > 0$) under controlled convergence with harmonic
control $k = H_D g$: if $D \subseteq B(0, R)$ is a bounded regular connected open set in
$\mathbb{R}^d$ ($d \ge 3$), $0 \le F(x, y) \le U(x) y$ on $D \times (0, b)$ with $U \ge 0$
Green-tight, $\|\phi\|_\infty < b$, $H_x$ is $C$-Lipschitz on $[m, \widetilde{m}]$ uniformly in
$x \in D$, and $\|\phi\|_\infty < \frac{d}{R^2 C}$, then there exists a unique fixed point
$u_0 \in \Lambda$ of $T$, and $u_0$ is a positive continuous weak solution to the nonlinear
Dirichlet problem on $D$ with boundary data $\phi$. -/
theorem theorem_3_1_semilinear_existence {d : ℕ} (hd : 3 ≤ d)
    {R : ℝ} (hR : 0 < R) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (hsub : D ⊆ Metric.ball 0 R) (hconn : IsConnected D)
    (hsolv : IsClassicalDirichletSolvable D)
    {U ϕ : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsGreenTightOn D U)
    (hU_nn : ∀ x ∈ D, 0 ≤ U x) (hϕ : IsBddNonnegBorelOn (frontier D) ϕ)
    (hγ_pos : 0 < boundaryInfOn D ϕ)
    {b : ℝ≥0∞} {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_nn : ∀ x ∈ D, ∀ y : ℝ, 0 < y → ENNReal.ofReal y < b → 0 ≤ F x y)
    (hF_le : ∀ x ∈ D, ∀ y : ℝ, 0 < y → ENNReal.ofReal y < b → F x y ≤ U x * y)
    (hmUpper_lt : ENNReal.ofReal (sliceUpperBound D ϕ) < b)
    {C : ℝ≥0}
    (hH_lip : ∀ x ∈ D, LipschitzOnWith C (slopeFun F x)
      (Icc (sliceLowerBound d D U ϕ) (sliceUpperBound D ϕ)))
    (hcond : sliceUpperBound D ϕ < (d : ℝ) / (R ^ 2 * (C : ℝ))) :
    ∃ u₀ : AdmissibleSlice D (sliceLowerBound d D U ϕ) (sliceUpperBound D ϕ),
      semilinearSliceOp hd hD (Metric.isBounded_ball.subset hsub)
        hU hU_nn hϕ hγ_pos hF_meas hF_nn hF_le hmUpper_lt u₀ = u₀ ∧
      ContinuousOn u₀ D ∧
      (∀ x ∈ D, 0 < u₀ x) ∧
      IsWeakNonlinearDirichletSol D F ϕ u₀ ∧
      ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
        Measurable g ∧ (∀ z, 0 ≤ g z) ∧
        (∀ x ∈ D, Integrable g (ProbabilityTheory.brownianHarmonicMeasure d D x)) ∧
        HarmonicOnNhd (ProbabilityTheory.brownianHarmonicOp d D g) D ∧
        Filter.TendstoControlled D u₀ (ProbabilityTheory.brownianHarmonicOp d D g)
          (fun z ↦ (ϕ z : EReal)) := by
  have hbdd : Bornology.IsBounded D := Metric.isBounded_ball.subset hsub
  have hm_pos : 0 < sliceLowerBound d D U ϕ := sliceLowerBound_pos d D U ϕ hγ_pos
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  have hϕ_bddBelow : BddBelow (ϕ '' frontier D) :=
    ⟨0, forall_mem_image.mpr fun z hz ↦ hϕ.nonneg hz⟩
  have hreg : ∀ ξ ∈ frontier D, ∃ w, TauCeti.IsBarrier D ξ w :=
    (isClassicalDirichletSolvable_iff_forall_exists_isBarrier hD hbdd).mp hsolv
  have := ProbabilityTheory.brownianHarmonicMeasure_isProbabilityMeasure (by omega) hD hbdd x₀
  obtain ⟨z₀, hz₀⟩ :=
    (ProbabilityTheory.ae_mem_frontier_brownianHarmonicMeasure hD hx₀).exists
  have hm_le_mUpper : sliceLowerBound d D U ϕ ≤ sliceUpperBound D ϕ := by
    have hβ_nn : 0 ≤ greenTightBeta d D U :=
      mul_nonneg (ProbabilityTheory.brownianNewtonianConst_pos hd).le
        (ProbabilityTheory.greenTightNorm_nonneg D U)
    calc sliceLowerBound d D U ϕ
        = Real.exp (-(greenTightBeta d D U)) * boundaryInfOn D ϕ := rfl
      _ ≤ 1 * ϕ z₀ := mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hβ_nn))
          (boundaryInfOn_le hϕ_bddBelow hz₀) hγ_pos.le zero_le_one
      _ = ϕ z₀ := one_mul _
      _ ≤ sliceUpperBound D ϕ := hϕ.le_supNormOn hz₀
  let v_init : AdmissibleSlice D (sliceLowerBound d D U ϕ) (sliceUpperBound D ϕ) :=
    ⟨D.indicator (fun _ ↦ sliceLowerBound d D U ϕ),
      measurable_const.indicator hD.measurableSet,
      fun x hx ↦ Set.indicator_of_notMem hx _,
      fun x hx ↦ by simp [hx],
      fun x hx ↦ by simp [hx, hm_le_mUpper]⟩
  have : Nonempty (AdmissibleSlice D (sliceLowerBound d D U ϕ) (sliceUpperBound D ϕ)) := ⟨v_init⟩
  have : CompleteSpace (AdmissibleSlice D (sliceLowerBound d D U ϕ) (sliceUpperBound D ϕ)) :=
    AdmissibleSlice.completeSpace hD.measurableSet
  obtain ⟨K, -, hcontr⟩ := semilinearSliceOp_contractingWith hd hR hD hsub hU hU_nn hϕ hγ_pos
    hF_meas hF_nn hF_le hmUpper_lt hH_lip hcond
  obtain ⟨u₀, hu₀_fix, -, -⟩ := hcontr.exists_fixedPoint v_init (edist_ne_top _ _)
  have hu₀_eq_T : EqOn u₀ (semilinearFixedPointOp d D F ϕ u₀) D := by
    intro x hx
    rw [← semilinearSliceOp_apply_of_mem hd hD hbdd hU hU_nn hϕ hγ_pos
      hF_meas hF_nn hF_le hmUpper_lt u₀ hx, hu₀_fix]
  obtain ⟨-, hTu_cont, -, g, hg_m, hg_nn, hg_int, hk_harm, htc_T, hschr_sol, -⟩ :=
    lemma_3_2_linearized_weak_sol hd hD hbdd hconn hsolv hU hU_nn hϕ hγ_pos
      hF_meas hF_nn hF_le hmUpper_lt u₀
  have hu₀_cont : ContinuousOn u₀ D := hTu_cont.congr hu₀_eq_T
  have hu₀_pos : ∀ x ∈ D, 0 < u₀ x := fun x hx ↦ hm_pos.trans_le (u₀.lower_bound' x hx)
  have hu₀_weak : ProbabilityTheory.IsWeakSchrodingerOn D (semilinearPotential F u₀) u₀ := by
    refine ⟨hD, locallyIntegrableOn_congr_of_eqOn hD hschr_sol.2.1.2.1 hu₀_eq_T,
      locallyIntegrableOn_congr_of_eqOn hD hschr_sol.2.1.2.2.1
        (fun x hx ↦ by simp [Pi.mul_apply, hu₀_eq_T hx]),
      fun ψ hψ hsupp hsubD ↦ ?_⟩
    have hpde := hschr_sol.2.1.2.2.2 ψ hψ hsupp hsubD
    have h1 : (∫ x in D, u₀ x * Laplacian.laplacian ψ x) =
        ∫ x in D, semilinearFixedPointOp d D F ϕ u₀ x * Laplacian.laplacian ψ x :=
      setIntegral_congr_fun hD.measurableSet fun x hx ↦ by rw [hu₀_eq_T hx]
    have h2 : (∫ x in D, semilinearPotential F u₀ x * u₀ x * ψ x) =
        ∫ x in D, semilinearPotential F u₀ x * semilinearFixedPointOp d D F ϕ u₀ x * ψ x :=
      setIntegral_congr_fun hD.measurableSet fun x hx ↦ by rw [hu₀_eq_T hx]
    rw [h1, h2]
    exact hpde
  have htc_g : Filter.TendstoControlled D u₀ (ProbabilityTheory.brownianHarmonicOp d D g)
      (fun z ↦ (ϕ z : EReal)) :=
    htc_T.congr hu₀_eq_T.symm (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hu₀_sol : IsWeakNonlinearDirichletSol D F ϕ u₀ :=
    (isWeakNonlinearDirichletSol_iff_isWeakSchrodingerOn_div fun x hx ↦ (hu₀_pos x hx).ne').mpr
      ⟨hu₀_cont, hu₀_weak, ProbabilityTheory.brownianHarmonicOp d D g,
        hk_harm.isSuperharmonicOn hD, htc_g⟩
  refine ⟨u₀, hu₀_fix, hu₀_cont, hu₀_pos, hu₀_sol,
    g, hg_m, hg_nn, hg_int, hk_harm, htc_g⟩

/-- Probabilistic Picard approximation of the weak solution to the nonlinear Dirichlet problem:
starting from any $v_0 \in \Lambda$, the sequence $v_{n+1}(x) := \mathbb{E}^x[e_{q_{v_n}}(\tau_D)
\phi(X(\tau_D))]$ stays in $\Lambda$ and converges uniformly on $D$ to the weak solution $u_0$. -/
theorem remark_3_3_picard_uniform_convergence {d : ℕ} (hd : 3 ≤ d)
    {R : ℝ} (hR : 0 < R) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (hsub : D ⊆ Metric.ball 0 R) (hconn : IsConnected D)
    (hsolv : IsClassicalDirichletSolvable D)
    {U ϕ : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsGreenTightOn D U)
    (hU_nn : ∀ x ∈ D, 0 ≤ U x) (hϕ : IsBddNonnegBorelOn (frontier D) ϕ)
    (hγ_pos : 0 < boundaryInfOn D ϕ)
    {b : ℝ≥0∞} {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_nn : ∀ x ∈ D, ∀ y : ℝ, 0 < y → ENNReal.ofReal y < b → 0 ≤ F x y)
    (hF_le : ∀ x ∈ D, ∀ y : ℝ, 0 < y → ENNReal.ofReal y < b → F x y ≤ U x * y)
    (hmUpper_lt : ENNReal.ofReal (sliceUpperBound D ϕ) < b)
    {C : ℝ≥0}
    (hH_lip : ∀ x ∈ D, LipschitzOnWith C (slopeFun F x)
      (Icc (sliceLowerBound d D U ϕ) (sliceUpperBound D ϕ)))
    (hcond : sliceUpperBound D ϕ < (d : ℝ) / (R ^ 2 * (C : ℝ)))
    (v₀ : AdmissibleSlice D (sliceLowerBound d D U ϕ) (sliceUpperBound D ϕ)) :
    let hbdd : Bornology.IsBounded D := Metric.isBounded_ball.subset hsub
    let T := semilinearSliceOp hd hD hbdd hU hU_nn hϕ hγ_pos hF_meas hF_nn hF_le hmUpper_lt
    let v : ℕ → AdmissibleSlice D (sliceLowerBound d D U ϕ) (sliceUpperBound D ϕ) :=
      fun n ↦ T^[n] v₀
    ∃ u₀ : AdmissibleSlice D (sliceLowerBound d D U ϕ) (sliceUpperBound D ϕ),
      T u₀ = u₀ ∧
      IsWeakNonlinearDirichletSol D F ϕ u₀ ∧
      (∀ n : ℕ, ∀ x ∈ D, v (n + 1) x = semilinearFixedPointOp d D F ϕ (v n) x) ∧
      Tendsto (fun n ↦ supNormOn D (fun x ↦ v n x - u₀ x)) atTop (𝓝 0) := by
  intro hbdd T v
  have : Nonempty (AdmissibleSlice D (sliceLowerBound d D U ϕ) (sliceUpperBound D ϕ)) := ⟨v₀⟩
  have : CompleteSpace (AdmissibleSlice D (sliceLowerBound d D U ϕ) (sliceUpperBound D ϕ)) :=
    AdmissibleSlice.completeSpace hD.measurableSet
  obtain ⟨u₀, hu₀_fix, -, -, hu₀_sol, -⟩ := theorem_3_1_semilinear_existence hd hR hD hsub
    hconn hsolv hU hU_nn hϕ hγ_pos hF_meas hF_nn hF_le hmUpper_lt hH_lip hcond
  obtain ⟨K, -, hcontr⟩ := semilinearSliceOp_contractingWith hd hR hD hsub hU hU_nn hϕ hγ_pos
    hF_meas hF_nn hF_le hmUpper_lt hH_lip hcond
  obtain ⟨u₁, hu₁_fix, hv_tendsto, -⟩ := hcontr.exists_fixedPoint v₀ (edist_ne_top _ _)
  have hu₁_eq : u₁ = u₀ :=
    (hcontr.fixedPoint_unique hu₁_fix).trans (hcontr.fixedPoint_unique hu₀_fix).symm
  refine ⟨u₀, hu₀_fix, hu₀_sol, fun n x hx ↦ ?_, ?_⟩
  · dsimp only [v]
    rw [Function.iterate_succ_apply']
    exact semilinearSliceOp_apply_of_mem hd hD hbdd hU hU_nn hϕ hγ_pos
      hF_meas hF_nn hF_le hmUpper_lt (T^[n] v₀) hx
  · rw [← hu₁_eq]
    simpa only [AdmissibleSlice.dist_def, dist_zero_right, Real.norm_of_nonneg
      (supNormOn_nonneg _ _)] using tendsto_iff_dist_tendsto_zero.mp hv_tendsto

/-- Sufficient Criterion (1) for Theorem 3.1: if for every $x \in D$, $H_x$ is continuous on
$[m, \widetilde{m}]$ and differentiable on $(m, \widetilde{m})$ with uniformly bounded derivative
$|H_x'(y)| \le C$, then $H_x$ is $C$-Lipschitz on $[m, \widetilde{m}]$ uniformly in $x \in D$. -/
theorem example_1_uniform_lipschitz_of_deriv_bound {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {m mUpper : ℝ} {C : ℝ≥0}
    (hcont : ∀ x ∈ D, ContinuousOn (slopeFun F x) (Icc m mUpper))
    (hdiff : ∀ x ∈ D, DifferentiableOn ℝ (slopeFun F x) (Ioo m mUpper))
    (hderiv : ∀ x ∈ D, ∀ y ∈ Ioo m mUpper, ‖deriv (slopeFun F x) y‖ ≤ (C : ℝ)) :
    ∀ x ∈ D, LipschitzOnWith C (slopeFun F x) (Icc m mUpper) := by
  intro x hx
  refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
  have hlt_case : ∀ a ∈ Icc m mUpper, ∀ b ∈ Icc m mUpper, a < b →
      dist (slopeFun F x a) (slopeFun F x b) ≤ (C : ℝ) * dist a b := by
    intro a ha b hb hab
    obtain ⟨c, hc, hderiv_c⟩ := exists_deriv_eq_slope (slopeFun F x) hab
      ((hcont x hx).mono (Icc_subset_Icc ha.1 hb.2))
      ((hdiff x hx).mono (Ioo_subset_Ioo ha.1 hb.2))
    have hc_mem : c ∈ Ioo m mUpper := Ioo_subset_Ioo ha.1 hb.2 hc
    have hsub_pos : 0 < b - a := sub_pos.mpr hab
    have hslope_eq : slopeFun F x b - slopeFun F x a = deriv (slopeFun F x) c * (b - a) :=
      (div_eq_iff hsub_pos.ne').mp hderiv_c.symm
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (slopeFun F x a), abs_sub_comm a,
      hslope_eq, abs_mul, abs_of_pos hsub_pos]
    have hnorm_c : |deriv (slopeFun F x) c| ≤ (C : ℝ) := by
      simpa [Real.norm_eq_abs] using hderiv x hx c hc_mem
    exact mul_le_mul_of_nonneg_right hnorm_c hsub_pos.le
  rcases lt_trichotomy y₁ y₂ with hlt | rfl | hgt
  · exact hlt_case y₁ hy₁ y₂ hy₂ hlt
  · simp
  · rw [dist_comm, dist_comm y₁ y₂]
    exact hlt_case y₂ hy₂ y₁ hy₁ hgt

/-- Sufficient Criterion (2) for Theorem 3.1: if $F$ admits a $C^1$ extension to
$\mathbb{R}^d \times \mathbb{R}$ agreeing with $F$ on $D \times [m, \widetilde{m}]$ where
$0 < m \le \widetilde{m}$ and $D$ is bounded, then there exists a uniform Lipschitz constant
$C \ge 0$ such that $H_x$ is $C$-Lipschitz on $[m, \widetilde{m}]$ for every $x \in D$. -/
theorem example_2_uniform_lipschitz_of_contDiff {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hbdd : Bornology.IsBounded D)
    {F F_ext : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {m mUpper : ℝ} (hm_pos : 0 < m)
    (hF_ext_cd : ContDiff ℝ 1 (Function.uncurry F_ext))
    (hF_agree : ∀ x ∈ D, ∀ y ∈ Icc m mUpper, F x y = F_ext x y) :
    ∃ C : ℝ≥0, ∀ x ∈ D, LipschitzOnWith C (slopeFun F x) (Icc m mUpper) := by
  let H_ext : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦ F_ext p.1 p.2 / p.2
  let U_open : Set (EuclideanSpace ℝ (Fin d) × ℝ) := {p | 0 < p.2}
  have hU_open : IsOpen U_open := isOpen_lt continuous_const continuous_snd
  have hH_cd : ContDiffOn ℝ 1 H_ext U_open :=
    hF_ext_cd.contDiffOn.div contDiff_snd.contDiffOn fun p hp ↦ hp.ne'
  have hderiv_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ‖fderiv ℝ H_ext p (0, 1)‖) U_open := by
    have hfderiv_cont := hH_cd.continuousOn_fderiv_of_isOpen hU_open le_rfl
    exact ((hfderiv_cont.clm_apply continuousOn_const).norm)
  let K_comp : Set (EuclideanSpace ℝ (Fin d) × ℝ) := closure D ×ˢ Icc m mUpper
  have hK_compact : IsCompact K_comp := hbdd.isCompact_closure.prod isCompact_Icc
  have hK_sub : K_comp ⊆ U_open := fun p hp ↦ hm_pos.trans_le hp.2.1
  obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn (hderiv_cont.mono hK_sub)
  let C : ℝ≥0 := ⟨max M 0, le_max_right M 0⟩
  have hex1 := example_1_uniform_lipschitz_of_deriv_bound (D := D)
    (F := F_ext) (m := m) (mUpper := mUpper) (C := C)
    (fun z _ ↦ ?_) (fun z _ ↦ ?_) (fun z hz y hy ↦ ?_)
  · refine ⟨C, fun x hx ↦ ?_⟩
    have hslope_eq : EqOn (slopeFun F x) (slopeFun F_ext x) (Icc m mUpper) := fun y hy ↦ by
      simp only [slopeFun_def, hF_agree x hx y hy]
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
    rw [hslope_eq hy₁, hslope_eq hy₂]
    exact (hex1 x hx).dist_le_mul y₁ hy₁ y₂ hy₂
  · have hsub_open : Icc m mUpper ⊆ {y : ℝ | 0 < y} := fun y hy ↦ hm_pos.trans_le hy.1
    exact (hH_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy ↦ hsub_open hy)
  · intro y hy
    have hp_mem : (z, y) ∈ U_open := hm_pos.trans hy.1
    have hdiff_at : DifferentiableAt ℝ H_ext (z, y) :=
      (hH_cd.differentiableOn one_ne_zero (z, y) hp_mem).differentiableAt (hU_open.mem_nhds hp_mem)
    exact (hdiff_at.comp y
      (differentiableAt_const z |>.prodMk differentiableAt_id)).differentiableWithinAt
  · have hp_mem : (z, y) ∈ U_open := hm_pos.trans hy.1
    have hdiff_at : DifferentiableAt ℝ H_ext (z, y) :=
      (hH_cd.differentiableOn one_ne_zero (z, y) hp_mem).differentiableAt (hU_open.mem_nhds hp_mem)
    have hcomp_deriv : HasDerivAt (fun t ↦ H_ext (z, t)) (fderiv ℝ H_ext (z, y) (0, 1)) y := by
      have hpair : HasDerivAt (fun t : ℝ ↦ (z, t)) ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)) y :=
        (hasDerivAt_const y z).prodMk (hasDerivAt_id y)
      exact hdiff_at.hasFDerivAt.comp_hasDerivAt y hpair
    change ‖deriv (fun t ↦ H_ext (z, t)) y‖ ≤ (C : ℝ)
    rw [hcomp_deriv.deriv, Real.norm_eq_abs]
    have hp_comp : (z, y) ∈ K_comp := ⟨subset_closure hz, Ioo_subset_Icc_self hy⟩
    have hbd := hM (z, y) hp_comp
    rw [Real.norm_eq_abs, abs_norm] at hbd
    exact hbd.trans (le_max_left M 0)

/-- Uniqueness of weak solutions in $\Lambda$ to the nonlinear Dirichlet problem associated with
$v \mapsto \frac{1}{2}\Delta v - F(\cdot, v)$ with boundary data
$\phi \in b\mathcal{B}_+(\partial D)$ ($\gamma_0 > 0$). -/
theorem theorem_3_4_semilinear_uniqueness {d : ℕ} (hd : 3 ≤ d)
    {R : ℝ} (hR : 0 < R) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (hsub : D ⊆ Metric.ball 0 R) (hconn : IsConnected D)
    (hsolv : IsClassicalDirichletSolvable D)
    {U ϕ : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsGreenTightOn D U)
    (hU_nn : ∀ x ∈ D, 0 ≤ U x) (hϕ : IsBddNonnegBorelOn (frontier D) ϕ)
    (hγ_pos : 0 < boundaryInfOn D ϕ)
    {b : ℝ≥0∞} {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_nn : ∀ x ∈ D, ∀ y : ℝ, 0 < y → ENNReal.ofReal y < b → 0 ≤ F x y)
    (hF_le : ∀ x ∈ D, ∀ y : ℝ, 0 < y → ENNReal.ofReal y < b → F x y ≤ U x * y)
    (hmUpper_lt : ENNReal.ofReal (sliceUpperBound D ϕ) < b)
    {C : ℝ≥0}
    (hH_lip : ∀ x ∈ D, LipschitzOnWith C (slopeFun F x)
      (Icc (sliceLowerBound d D U ϕ) (sliceUpperBound D ϕ)))
    (hcond : sliceUpperBound D ϕ < (d : ℝ) / (R ^ 2 * (C : ℝ)))
    {u₁ u₂ : AdmissibleSlice D (sliceLowerBound d D U ϕ) (sliceUpperBound D ϕ)}
    (hsol₁ : IsWeakNonlinearDirichletSol D F ϕ u₁)
    (hsol₂ : IsWeakNonlinearDirichletSol D F ϕ u₂) :
    EqOn u₁ u₂ D := by
  have : Nonempty (AdmissibleSlice D (sliceLowerBound d D U ϕ) (sliceUpperBound D ϕ)) := ⟨u₁⟩
  have : CompleteSpace (AdmissibleSlice D (sliceLowerBound d D U ϕ) (sliceUpperBound D ϕ)) :=
    AdmissibleSlice.completeSpace hD.measurableSet
  have hbdd : Bornology.IsBounded D := Metric.isBounded_ball.subset hsub
  have hm_pos : 0 < sliceLowerBound d D U ϕ := sliceLowerBound_pos d D U ϕ hγ_pos
  have hfix : ∀ u : AdmissibleSlice D (sliceLowerBound d D U ϕ) (sliceUpperBound D ϕ),
      IsWeakNonlinearDirichletSol D F ϕ u →
      semilinearSliceOp hd hD hbdd hU hU_nn hϕ hγ_pos hF_meas hF_nn hF_le hmUpper_lt u = u := by
    intro u hsol
    obtain ⟨-, -, -, -, hq_gt⟩ := semilinearPotential_bounds_and_greenTight hD hU hU_nn
      hF_meas hF_nn hF_le hm_pos hmUpper_lt u
    have hq_kato : IsInKatoClass (D.indicator (semilinearPotential F u)) :=
      (remark_2_6_isGreenTight_iff_indicator_in_kato hd hD hbdd hq_gt.1).mp hq_gt
    obtain ⟨-, hq_le, -, -, -⟩ := semilinearPotential_bounds_and_greenTight hD hU hU_nn
      hF_meas hF_nn hF_le hm_pos hmUpper_lt u
    have hu_lin : IsWeakSchrodingerDirichletSol D (semilinearPotential F u)
        (fun z ↦ (ϕ z : EReal)) u :=
      (isWeakNonlinearDirichletSol_iff_isWeakSchrodingerOn_div
        fun x hx ↦ (hm_pos.trans_le (u.lower_bound' x hx)).ne').mp hsol
    obtain ⟨-, -, -, -, -, -, -, -, -, hTu_schr, -⟩ :=
      lemma_3_2_linearized_weak_sol hd hD hbdd hconn hsolv hU hU_nn hϕ hγ_pos
        hF_meas hF_nn hF_le hmUpper_lt u
    have hu_bdd : BddAbove ((fun x ↦ |u x|) '' D) := by
      refine ⟨max (|sliceLowerBound d D U ϕ|) (|sliceUpperBound D ϕ|),
        forall_mem_image.mpr fun x hx ↦ ?_⟩
      have hlo : -max (|sliceLowerBound d D U ϕ|) (|sliceUpperBound D ϕ|) ≤ u x := by
        have h1 : -|sliceLowerBound d D U ϕ| ≤ sliceLowerBound d D U ϕ := neg_abs_le _
        have h2 : -max (|sliceLowerBound d D U ϕ|) (|sliceUpperBound D ϕ|) ≤
            -|sliceLowerBound d D U ϕ| := neg_le_neg (le_max_left _ _)
        linarith [u.lower_bound' x hx]
      have hhi : u x ≤ max (|sliceLowerBound d D U ϕ|) (|sliceUpperBound D ϕ|) :=
        (u.upper_bound' x hx).trans ((le_abs_self _).trans (le_max_right _ _))
      exact abs_le.mpr ⟨hlo, hhi⟩
    have hTu_bdd : BddAbove
        ((fun x ↦ |semilinearFixedPointOp d D F ϕ u x|) '' D) := by
      refine ⟨sliceUpperBound D ϕ, forall_mem_image.mpr fun x hx ↦ ?_⟩
      obtain ⟨hlo, hhi⟩ := semilinearFixedPointOp_mem_slice hd hD hbdd hU hU_nn hϕ hγ_pos
        hF_meas hF_nn hF_le hmUpper_lt u hx
      rw [abs_of_nonneg (hm_pos.le.trans hlo)]
      exact hhi
    have heq_on : EqOn u (semilinearFixedPointOp d D F ϕ u) D :=
      theorem_2_7_schrodinger_uniqueness hd hD hbdd hsolv hq_kato hq_le hϕ
        hu_bdd hTu_bdd hu_lin hTu_schr
    ext x hx
    rw [semilinearSliceOp_apply_of_mem hd hD hbdd hU hU_nn hϕ hγ_pos
      hF_meas hF_nn hF_le hmUpper_lt u hx]
    exact (heq_on hx).symm
  obtain ⟨K, -, hcontr⟩ := semilinearSliceOp_contractingWith hd hR hD hsub hU hU_nn hϕ hγ_pos
    hF_meas hF_nn hF_le hmUpper_lt hH_lip hcond
  have hu_eq : u₁ = u₂ :=
    (hcontr.fixedPoint_unique (hfix u₁ hsol₁)).trans (hcontr.fixedPoint_unique (hfix u₂ hsol₂)).symm
  intro x hx
  rw [hu_eq]

/-! ### Non-Degenerate Intended-Domain Witness on $B(0, 1) \subset \mathbb{R}^3$ -/

/-- Non-degenerate intended-domain witness on the 3D unit ball $D = B(0, 1) \subset \mathbb{R}^3$
($R = 1$): for the discontinuous boundary datum $\phi(y) = 1 + \mathbf{1}_{\{y_0 > 0\}}(y)$
($\gamma_0 = 1 > 0$, $\|\phi\|_\infty = 2$) and the nonlinear reaction
$F(x, u) = \frac{1}{4}\frac{u^2}{1 + u}$ ($U(x) = \frac{1}{4}$, $C = \frac{1}{4}$,
$2 < \frac{3}{1^2 \cdot (1/4)} = 12$), every hypothesis of Theorem 3.1 and Theorem 3.4 holds
jointly, yielding a unique positive continuous weak solution $u_0 \in \Lambda$ whose boundary trace
converges to the discontinuous datum $\phi$ controlled by a harmonic potential $k = H_D g$. -/
theorem semilinear_unitBall_three_benchmark :
    let D : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let ϕ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ 1 + upperHemisphereIndicatorThree y
    let U : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ (1 / 4 : ℝ)
    let F : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ :=
      fun _ y ↦ (1 / 4 : ℝ) * (y ^ 2 / (1 + max y 0))
    IsClassicalDirichletSolvable D ∧
      IsBddNonnegBorelOn (frontier D) ϕ ∧
      ¬ ContinuousOn ϕ (frontier D) ∧
      0 < boundaryInfOn D ϕ ∧
      IsGreenTightOn D U ∧
      ∃ C : ℝ≥0,
        (∀ x ∈ D, LipschitzOnWith C (slopeFun F x)
          (Icc (sliceLowerBound 3 D U ϕ) (sliceUpperBound D ϕ))) ∧
        sliceUpperBound D ϕ < (3 : ℝ) / ((1 : ℝ) ^ 2 * (C : ℝ)) ∧
        ∃ u₀ : AdmissibleSlice D (sliceLowerBound 3 D U ϕ) (sliceUpperBound D ϕ),
          IsWeakNonlinearDirichletSol D F ϕ u₀ ∧
          (∀ x ∈ D, 0 < u₀ x) ∧
          ∀ u₁ : AdmissibleSlice D (sliceLowerBound 3 D U ϕ) (sliceUpperBound D ϕ),
            IsWeakNonlinearDirichletSol D F ϕ u₁ → EqOn u₁ u₀ D := by
  intro D ϕ U F
  have hfr_eq : frontier D = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    frontier_ball 0 one_ne_zero
  have hsolv : IsClassicalDirichletSolvable D :=
    isClassicalDirichletSolvable_ball (by norm_num) zero_lt_one
  have hconn : IsConnected D :=
    ⟨Metric.nonempty_ball.mpr zero_lt_one, (convex_ball 0 1).isPreconnected⟩
  have hU_open : IsOpen {y : EuclideanSpace ℝ (Fin 3) | 0 < y 0} :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
  have hhem_meas : Measurable upperHemisphereIndicatorThree :=
    measurable_const.indicator hU_open.measurableSet
  have hϕ_meas : Measurable ϕ := measurable_const.add hhem_meas
  have hϕ_nn : ∀ y ∈ frontier D, 0 ≤ ϕ y := fun y _ ↦ by
    dsimp only [ϕ]
    rw [upperHemisphereIndicatorThree_def]
    have hind_nn : (0 : ℝ) ≤ ({y : EuclideanSpace ℝ (Fin 3) | 0 < y 0}.indicator
        (1 : EuclideanSpace ℝ (Fin 3) → ℝ)) y :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
    linarith
  have hϕ_hi : ∀ y ∈ frontier D, ϕ y ≤ 2 := fun y _ ↦ by
    dsimp only [ϕ]
    rw [upperHemisphereIndicatorThree_def]
    have hind_le : ({y : EuclideanSpace ℝ (Fin 3) | 0 < y 0}.indicator
        (1 : EuclideanSpace ℝ (Fin 3) → ℝ)) y ≤ 1 :=
      Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) y
    linarith
  have hϕ_bdd : IsBddNonnegBorelOn (frontier D) ϕ :=
    ⟨hϕ_meas, hϕ_nn, 2, hϕ_hi⟩
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  have he₀_fr : e₀ ∈ frontier D := by
    rw [hfr_eq, mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [e₀]
  have he₁_fr : e₁ ∈ frontier D := by
    rw [hfr_eq, mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [e₁]
  have hϕ_e₀ : ϕ e₀ = 2 := by
    have h0 : 0 < e₀ 0 := by simp [e₀]
    dsimp only [ϕ]
    rw [upperHemisphereIndicatorThree_def, Set.indicator_of_mem h0]
    norm_num
  have hϕ_e₁ : ϕ e₁ = 1 := by
    have h0 : ¬ (0 < e₁ 0) := by simp [e₁]
    dsimp only [ϕ]
    rw [upperHemisphereIndicatorThree_def, Set.indicator_of_notMem h0]
    norm_num
  have hnot_cont : ¬ ContinuousOn ϕ (frontier D) := by
    intro hcont
    have hhem_cont : ContinuousOn upperHemisphereIndicatorThree (frontier D) := by
      have heq : EqOn upperHemisphereIndicatorThree (ϕ - fun _ ↦ (1 : ℝ)) (frontier D) :=
        fun y _ ↦ by simp [ϕ]
      exact (hcont.sub continuousOn_const).congr heq
    exact upperHemisphereIndicator_unitBall_three_benchmark.2.2.2.1 hhem_cont
  have hγ_pos : 0 < boundaryInfOn D ϕ := by
    have hne : (ϕ '' frontier D).Nonempty := ⟨ϕ e₁, mem_image_of_mem _ he₁_fr⟩
    have hle : 1 ≤ boundaryInfOn D ϕ :=
      le_csInf hne (forall_mem_image.mpr fun y _ ↦ by
        dsimp only [ϕ]
        rw [upperHemisphereIndicatorThree_def]
        have hind_nn : (0 : ℝ) ≤ ({y : EuclideanSpace ℝ (Fin 3) | 0 < y 0}.indicator
            (1 : EuclideanSpace ℝ (Fin 3) → ℝ)) y :=
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
        linarith)
    linarith
  have hmUpper_le_two : sliceUpperBound D ϕ ≤ 2 :=
    supNormOn_le (by norm_num) fun y hy ↦ by
      rw [abs_of_nonneg (hϕ_nn y hy)]
      exact hϕ_hi y hy
  have hU_gt : IsGreenTightOn D U :=
    (ProbabilityTheory.isGreenTight_of_bddOn (q := U) (M := 1 / 4) (by norm_num : 3 ≤ 3)
      Metric.isOpen_ball.measurableSet Metric.isBounded_ball measurable_const
      fun _ _ ↦ by norm_num).1
  have hF_meas : Measurable (Function.uncurry F) :=
    measurable_const.mul ((measurable_snd.pow_const 2).div
      (measurable_const.add (measurable_snd.max measurable_const)))
  have hF_nn : ∀ x ∈ D, ∀ y : ℝ, 0 < y → ENNReal.ofReal y < (⊤ : ℝ≥0∞) → 0 ≤ F x y := by
    intro _ _ y hy _
    dsimp [F]
    rw [max_eq_left hy.le]
    positivity
  have hF_le : ∀ x ∈ D, ∀ y : ℝ, 0 < y → ENNReal.ofReal y < (⊤ : ℝ≥0∞) → F x y ≤ U x * y := by
    intro _ _ y hy _
    dsimp [F, U]
    rw [max_eq_left hy.le]
    have hdiv : y ^ 2 / (1 + y) ≤ y := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  let C : ℝ≥0 := ⟨1 / 4, by norm_num⟩
  have hH_lip : ∀ x ∈ D, LipschitzOnWith C (slopeFun F x)
      (Icc (sliceLowerBound 3 D U ϕ) (sliceUpperBound D ϕ)) := by
    intro x _
    have hm_pos : 0 < sliceLowerBound 3 D U ϕ := sliceLowerBound_pos 3 D U ϕ hγ_pos
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
    have hy₁_pos : 0 < y₁ := hm_pos.trans_le hy₁.1
    have hy₂_pos : 0 < y₂ := hm_pos.trans_le hy₂.1
    rw [Real.dist_eq, Real.dist_eq, slopeFun_def, slopeFun_def]
    dsimp [F]
    rw [max_eq_left hy₁_pos.le, max_eq_left hy₂_pos.le]
    have heq₁ : (1 / 4 : ℝ) * (y₁ ^ 2 / (1 + y₁)) / y₁ = (1 / 4 : ℝ) * (y₁ / (1 + y₁)) := by
      field_simp [hy₁_pos.ne']
    have heq₂ : (1 / 4 : ℝ) * (y₂ ^ 2 / (1 + y₂)) / y₂ = (1 / 4 : ℝ) * (y₂ / (1 + y₂)) := by
      field_simp [hy₂_pos.ne']
    rw [heq₁, heq₂, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have hfrac : y₁ / (1 + y₁) - y₂ / (1 + y₂) = (y₁ - y₂) / ((1 + y₁) * (1 + y₂)) := by
      field_simp [show (1 + y₁) ≠ 0 by linarith, show (1 + y₂) ≠ 0 by linarith]
      ring
    rw [hfrac, abs_div, abs_of_pos (mul_pos (by linarith : (0 : ℝ) < 1 + y₁)
      (by linarith : (0 : ℝ) < 1 + y₂))]
    have hden : 1 ≤ (1 + y₁) * (1 + y₂) := by nlinarith
    have hdiv_le : |y₁ - y₂| / ((1 + y₁) * (1 + y₂)) ≤ |y₁ - y₂| :=
      div_le_self (abs_nonneg _) hden
    change (1 / 4 : ℝ) * (|y₁ - y₂| / ((1 + y₁) * (1 + y₂))) ≤ (1 / 4 : ℝ) * |y₁ - y₂|
    exact mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
  have hcond : sliceUpperBound D ϕ < (3 : ℝ) / ((1 : ℝ) ^ 2 * (C : ℝ)) := by
    have hrhs : (3 : ℝ) / ((1 : ℝ) ^ 2 * (C : ℝ)) = 12 := by
      change (3 : ℝ) / ((1 : ℝ) ^ 2 * (1 / 4 : ℝ)) = 12
      norm_num
    linarith
  obtain ⟨u₀, -, -, hu₀_pos, hu₀_sol, -⟩ := theorem_3_1_semilinear_existence (by norm_num)
    zero_lt_one Metric.isOpen_ball (Subset.rfl) hconn hsolv hU_gt
    (fun _ _ ↦ by norm_num) hϕ_bdd hγ_pos hF_meas hF_nn hF_le ENNReal.coe_lt_top hH_lip hcond
  refine ⟨hsolv, hϕ_bdd, hnot_cont, hγ_pos, hU_gt, C, hH_lip, hcond, u₀, hu₀_sol, hu₀_pos,
    fun u₁ hsol₁ ↦ theorem_3_4_semilinear_uniqueness (by norm_num) zero_lt_one Metric.isOpen_ball
      Subset.rfl hconn hsolv hU_gt (fun _ _ ↦ by norm_num) hϕ_bdd hγ_pos hF_meas hF_nn hF_le
      ENNReal.coe_lt_top hH_lip hcond hsol₁ hu₀_sol⟩

end Papers.arxiv_2312_00126
