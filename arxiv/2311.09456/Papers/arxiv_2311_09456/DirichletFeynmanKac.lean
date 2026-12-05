module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Cai, Andrew He, Daniel Margolis,
   "DeepMartNet: A Martingale-Based Deep Neural Network Learning Method for Dirichlet BVPs and
   Eigenvalue Problems of Elliptic PDEs in \(\mathbb{R}\)\(^{d}\)", arXiv:2311.09456v2,
   https://arxiv.org/abs/2311.09456v2, DOI: https://doi.org/10.1137/24m1630773. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.BrownianMotion.EuclideanExit
public import Papers.arxiv_2311_09456.DirichletMartingale
public import Papers.arxiv_2311_09456.EllipticOperators
public import Papers.arxiv_2311_09456.MartingaleFormulation

import PaperLib.Probability.BrownianMotion.EuclideanHarmonicExit
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.TietzeExtension

/-!
# General-Diffusion Dirichlet Feynman--Kac Representation (Section 3, Eqs. (3.17)--(3.20))

This module formalizes the linear Dirichlet Feynman--Kac representation for general elliptic Itô
diffusions $\mathrm{d}\mathbf{X}_t = \boldsymbol{\mu}(\mathbf{X}_t)\,\mathrm{d}t +
\boldsymbol{\sigma}(\mathbf{X}_t)\,\mathrm{d}\mathbf{B}_t$ (`DeepMartDirichlet.tex`, Section 3,
eqs. (3.17)--(3.20), `arXiv:2311.09456v2`):

1. **Bounded-horizon optional stopping for uniformly bounded local martingales**:
   `integral_eq_zero_of_locally_martingale_of_bound` and
   `integral_stopped_min_dirichlet_eq` establish $\mathbb{E}[M^u_{K \wedge \tau_D}] = 0$ and the
   stopped Dirichlet identity on $\tau_D \wedge K$ for any bounded open domain $D \subset
   \mathbb{R}^d$ and $u \in C^2(\mathbb{R}^d)$ solving $\mathcal{L} u = f$ in $D$ with $u = g$
   on $\partial D$.
2. **General-diffusion Dirichlet Feynman--Kac formula (eqs. (3.19)--(3.20))**:
   `general_diffusion_dirichlet_feynman_kac` passes $K \to \infty$ via dominated convergence under
   $\mathbb{E}[\tau_D] < \infty$ to prove
   $$u(\mathbf{x}) = \mathbb{E}\Bigl[g(\mathbf{X}_{\tau_D}) -
   \int_0^{\tau_D} f(\mathbf{X}_s)\,\mathrm{d}s\Bigr] =
   \mathbb{E}[g(\mathbf{X}_{\tau_D})] -
   \mathbb{E}\Bigl[\int_0^{\tau_D} f(\mathbf{X}_s)\,\mathrm{d}s\Bigr].$$
3. **Dynkin ball exit-time formula and canonical Wiener-space witness**:
   `integrable_firstExitTime_euclidean_ball` proves $\tau_{B(x_0, R)} < \infty$ a.s.,
   $\tau_{B(x_0, R)} \in L^1(P)$, and $\mathbb{E}[\tau_{B(x_0, R)}] = (R^2 - \|x - x_0\|^2) / d$
   for $d$-dimensional Brownian motion ($d \ge 1$); `dirichlet_feynman_kac_ball_witness`
   instantiates `general_diffusion_dirichlet_feynman_kac` on canonical Wiener space
   `(piGluedWienerProcess (Fin d), piGluedWienerMeasure (Fin d))` on the unit ball with
   non-constant harmonic polynomial $u(y) = y_0^2 - y_1^2$.

## Main declarations

* `Papers.arxiv_2311_09456.integral_eq_zero_of_locally_martingale_of_bound`,
  `Papers.arxiv_2311_09456.integral_stopped_min_dirichlet_eq`.
* `Papers.arxiv_2311_09456.general_diffusion_dirichlet_feynman_kac`.
* `Papers.arxiv_2311_09456.integrable_firstExitTime_euclidean_ball`,
  `Papers.arxiv_2311_09456.dirichlet_feynman_kac_ball_witness`.

## Source correspondence

Corresponds to `DeepMartDirichlet.tex` (`arXiv:2311.09456v2`):
* Section 3, eqs. (3.17)--(3.20): `integral_stopped_min_dirichlet_eq`,
  `general_diffusion_dirichlet_feynman_kac`, `dirichlet_feynman_kac_ball_witness`.
-/

@[expose] public section

noncomputable section

open Bornology Filter InnerProductSpace _root_.MeasureTheory Metric ProbabilityTheory Set
  TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2311_09456

/-! ### 1. Bounded-Horizon Optional Stopping for Uniformly Bounded Local Martingales -/

section BoundedHorizonDirichlet

/-- A native `(ℱ, P)`-local martingale starting at `0` that is pathwise continuous and uniformly
bounded on `[0, K]` has expectation `0` at time `K`. -/
theorem integral_eq_zero_of_locally_martingale_of_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {M : ℝ≥0 → Ω → ℝ}
    (hloc : Locally (fun U ↦ Martingale U ℱ P) ℱ M P)
    (hM0 : ∀ ω, M 0 ω = 0)
    (K : ℝ≥0) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ᵐ ω ∂P, ∀ s ≤ K, |M s ω| ≤ C) :
    ∫ ω, M K ω ∂P = 0 := by
  let τ_seq := hloc.localSeq
  have hτ_loc : IsLocalizingSequence ℱ τ_seq P := hloc.isLocalizingSequence_localSeq
  let Z : ℕ → ℝ≥0 → Ω → ℝ := fun n ↦
    stoppedProcess (fun s ↦ {ω | (⊥ : WithTop ℝ≥0) < τ_seq n ω}.indicator (M s)) (τ_seq n)
  have hZ_mart (n : ℕ) : Martingale (Z n) ℱ P := hloc.stoppedProcess_localSeq n
  have hZ_int0 (n : ℕ) : ∫ ω, Z n K ω ∂P = 0 := by
    have hZ0 : Z n 0 = 0 := funext fun ω ↦ by
      simp only [Z, stoppedProcess, Pi.zero_apply]
      by_cases h0 : (⊥ : WithTop ℝ≥0) < τ_seq n ω
      · rw [Set.indicator_of_mem h0]
        have hmin0 : (min ((0 : ℝ≥0) : WithTop ℝ≥0) (τ_seq n ω)).untopA = 0 := by
          have hle0 : min ((0 : ℝ≥0) : WithTop ℝ≥0) (τ_seq n ω) ≤ ((0 : ℝ≥0) : WithTop ℝ≥0) :=
            min_le_left _ _
          have hge0 : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ min ((0 : ℝ≥0) : WithTop ℝ≥0) (τ_seq n ω) :=
            le_min le_rfl bot_le
          rw [le_antisymm hle0 hge0]
          rfl
        rw [hmin0, hM0 ω]
      · rw [Set.indicator_of_notMem h0]
    have hset := (hZ_mart n).setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ K) MeasurableSet.univ
    simp only [setIntegral_univ, hZ0, Pi.zero_apply, integral_zero] at hset
    exact hset.symm
  have hZ_dom (n : ℕ) : ∀ᵐ ω ∂P, ‖Z n K ω‖ ≤ C := by
    filter_upwards [hbdd] with ω hω
    rw [Real.norm_eq_abs]
    dsimp only [Z, stoppedProcess]
    by_cases h0 : (⊥ : WithTop ℝ≥0) < τ_seq n ω
    · rw [Set.indicator_of_mem h0]
      have hmin_lt : min (K : WithTop ℝ≥0) (τ_seq n ω) < ⊤ :=
        (min_le_left _ _).trans_lt (WithTop.coe_lt_top K)
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hmin_lt.ne
      have hr_le_K : r ≤ K := WithTop.coe_le_coe.mp (hr ▸ min_le_left _ _)
      have huntop : (min (K : WithTop ℝ≥0) (τ_seq n ω)).untopA = r := by
        rw [← hr]; rfl
      rw [huntop]
      exact hω r hr_le_K
    · rw [Set.indicator_of_notMem h0, abs_zero]
      exact hC
  have hZ_lim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Z n K ω) atTop (𝓝 (M K ω)) := by
    filter_upwards [hτ_loc.tendsto_top] with ω htop
    have hev : ∀ᶠ n : ℕ in atTop, (K : WithTop ℝ≥0) < τ_seq n ω :=
      htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top K))
    refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
    have h0 : (⊥ : WithTop ℝ≥0) < τ_seq n ω := lt_of_le_of_lt bot_le hn
    have hmin_eq : min (K : WithTop ℝ≥0) (τ_seq n ω) = (K : WithTop ℝ≥0) :=
      min_eq_left hn.le
    dsimp only [Z, stoppedProcess]
    rw [Set.indicator_of_mem h0, hmin_eq]
    rfl
  have hMK_sm : AEStronglyMeasurable (M K) P := by
    have hZ0_sm : ∀ n : ℕ, AEStronglyMeasurable (Z n K) P :=
      fun n ↦ ((hZ_mart n).stronglyAdapted K).mono (ℱ.le K) |>.aestronglyMeasurable
    exact aestronglyMeasurable_of_tendsto_ae atTop hZ0_sm hZ_lim
  have htend := tendsto_integral_of_dominated_convergence (fun _ ↦ C)
    (fun n ↦ ((hZ_mart n).stronglyAdapted K).mono (ℱ.le K) |>.aestronglyMeasurable)
    (integrable_const C) hZ_dom hZ_lim
  simp only [hZ_int0] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

private lemma stopped_min_dirichlet_aux {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsEllipticItoDiffusion hB μ σ X) (hXc : ∀ ω, Continuous (fun t ↦ X t ω))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) (hX0 : ∀ᵐ ω ∂P, X 0 ω = x)
    {u f g : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    (hf : ContinuousOn f (closure D))
    (hpde : ∀ y ∈ D, ellipticGenerator μ σ u y = f y)
    (hbc : ∀ y ∈ frontier D, u y = g y) (K : ℝ≥0) :
    let τ := firstExitTime X D
    let τK : Ω → ℝ≥0 := fun ω ↦ (min (τ ω) (K : WithTop ℝ≥0)).untopD 0
    let F : Ω → ℝ := fun ω ↦
      (if τ ω ≤ (K : WithTop ℝ≥0) then g (X (τK ω) ω) else u (X K ω)) -
        ∫ s in (0 : ℝ)..(τK ω : ℝ), f (X s.toNNReal ω)
    Integrable F P ∧ u x = ∫ ω, F ω ∂P := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let τ := firstExitTime X D
  let S : Ω → WithTop ℝ≥0 := fun ω ↦ min (τ ω) (K : WithTop ℝ≥0)
  let τK : Ω → ℝ≥0 := fun ω ↦ (S ω).untopD 0
  let F : Ω → ℝ := fun ω ↦
    (if τ ω ≤ (K : WithTop ℝ≥0) then g (X (τK ω) ω) else u (X K ω)) -
      ∫ s in (0 : ℝ)..(τK ω : ℝ), f (X s.toNNReal ω)
  obtain ⟨fC, hfC_eq⟩ := ContinuousMap.exists_restrict_eq isClosed_closure
    ⟨(closure D).domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩
  have hfC_val : ∀ y ∈ closure D, fC y = f y := fun y hy ↦
    DFunLike.congr_fun hfC_eq ⟨y, hy⟩
  have hpdeC : ∀ y ∈ D, ellipticGenerator μ σ u y + (0 : ℝ) = fC y := fun y hy ↦ by
    rw [add_zero, hpde y hy, hfC_val y (subset_closure hy)]
  have hrhsC : Continuous
      (fun y ↦ (fun z _ ↦ fC z) y (u y) - potentialShorthand (fun _ _ _ ↦ 0) u y) := by
    simpa [potentialShorthand_apply] using fC.continuous
  let M := dirichletMartingaleProcess (fun _ _ _ ↦ 0) (fun y _ ↦ fC y) u X τ
  have hM_loc : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P :=
    locally_martingale_dirichletMartingaleProcess hX hXc hD_open hu hrhsC hpdeC
  obtain ⟨Mu, hMu⟩ := hD_bdd.isCompact_closure.exists_bound_of_continuousOn
    hu.continuous.continuousOn
  obtain ⟨Mf, hMf⟩ := hD_bdd.isCompact_closure.exists_bound_of_continuousOn
    fC.continuous.continuousOn
  have hMu_nn : 0 ≤ Mu := (norm_nonneg _).trans (hMu x (subset_closure hx))
  have hMf_nn : 0 ≤ Mf := (norm_nonneg _).trans (hMf x (subset_closure hx))
  have hM_bdd : ∀ᵐ ω ∂P, ∀ s ≤ K, |M s ω| ≤ 2 * Mu + (K : ℝ) * Mf := by
    filter_upwards [hX0] with ω hω0 s hs
    have hmin_lt : min (s : WithTop ℝ≥0) (τ ω) < ⊤ :=
      (min_le_left _ _).trans_lt (WithTop.coe_lt_top s)
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hmin_lt.ne
    have hr_le_τ : (r : WithTop ℝ≥0) ≤ τ ω := hr ▸ min_le_right _ _
    have hr_le_K : r ≤ K := (WithTop.coe_le_coe.mp (hr ▸ min_le_left _ _)).trans hs
    have hx_cl : X 0 ω ∈ closure D := hω0 ▸ subset_closure hx
    have hXr_cl : X r ω ∈ closure D :=
      mem_closure_of_le_firstExitTime (hXc ω) hx_cl hr_le_τ
    have hM_eq :
        M s ω = u (X r ω) - u (X 0 ω) - ∫ u' in (0 : ℝ)..(r : ℝ), fC (X u'.toNNReal ω) := by
      simp only [M, dirichletMartingaleProcess_apply, potentialShorthand_apply, sub_zero, ← hr]
      rfl
    have hint_le : |∫ u' in (0 : ℝ)..(r : ℝ), fC (X u'.toNNReal ω)| ≤ (K : ℝ) * Mf := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (r : ℝ))
        (C := Mf) (f := fun u' ↦ fC (X u'.toNNReal ω)) fun u' hu' ↦ by
          rw [Set.uIoc_of_le r.coe_nonneg] at hu'
          have hu'_le : u'.toNNReal ≤ r := Real.toNNReal_le_iff_le_coe.mpr hu'.2
          have hXu'_cl : X u'.toNNReal ω ∈ closure D :=
            mem_closure_of_le_firstExitTime (hXc ω) hx_cl
              ((WithTop.coe_le_coe.mpr hu'_le).trans hr_le_τ)
          simpa [Real.norm_eq_abs] using hMf _ hXu'_cl
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg r.coe_nonneg] at hb
      exact hb.trans (by
        rw [mul_comm (K : ℝ) Mf]
        exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hr_le_K) hMf_nn)
    rw [hM_eq]
    have hu1 : |u (X r ω)| ≤ Mu := by simpa [Real.norm_eq_abs] using hMu _ hXr_cl
    have hu0 : |u (X 0 ω)| ≤ Mu := by simpa [Real.norm_eq_abs] using hMu _ hx_cl
    calc |u (X r ω) - u (X 0 ω) - ∫ u' in (0 : ℝ)..(r : ℝ), fC (X u'.toNNReal ω)|
        ≤ |u (X r ω) - u (X 0 ω)| + |∫ u' in (0 : ℝ)..(r : ℝ), fC (X u'.toNNReal ω)| :=
          abs_sub _ _
      _ ≤ (|u (X r ω)| + |u (X 0 ω)|) + (K : ℝ) * Mf :=
          add_le_add (abs_sub _ _) hint_le
      _ ≤ 2 * Mu + (K : ℝ) * Mf := by linarith
  have hMK_zero : ∫ ω, M K ω ∂P = 0 :=
    integral_eq_zero_of_locally_martingale_of_bound hM_loc
      (dirichletMartingaleProcess_zero _ _ _ _ _)
      K (by positivity) hM_bdd
  have hMK_sm : AEStronglyMeasurable (M K) P := by
    have hM_sa := stronglyAdapted_dirichletMartingaleProcess (V := fun _ _ _ ↦ 0)
      (f := fun y _ ↦ fC y) hX.stronglyAdapted_X hXc
      (hX.stronglyAdapted_X.adapted.isStoppingTime_firstExitTime hXc hD_open)
      hu.continuous hrhsC
    exact ((hM_sa K).mono (ℱ.le K)).aestronglyMeasurable
  have hMK_int : Integrable (M K) P :=
    Integrable.of_bound hMK_sm (2 * Mu + (K : ℝ) * Mf)
      (hM_bdd.mono fun ω hω ↦ by simpa [Real.norm_eq_abs] using hω K le_rfl)
  have hae_eq : F =ᵐ[P] fun ω ↦ M K ω + u x := by
    filter_upwards [hX0] with ω hω0
    have hmin_lt : min (K : WithTop ℝ≥0) (τ ω) < ⊤ :=
      (min_le_left _ _).trans_lt (WithTop.coe_lt_top K)
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hmin_lt.ne
    have hS_eq : S ω = (r : WithTop ℝ≥0) := by
      dsimp only [S]; rw [min_comm, ← hr]
    have hτK_eq : τK ω = r := by
      dsimp only [τK]; rw [hS_eq, WithTop.untopD_coe]
    have hr_le_τ : (r : WithTop ℝ≥0) ≤ τ ω := hr ▸ min_le_right _ _
    have hx_cl : X 0 ω ∈ closure D := hω0 ▸ subset_closure hx
    have hbdry : (if τ ω ≤ (K : WithTop ℝ≥0) then g (X (τK ω) ω) else u (X K ω)) = u (X r ω) := by
      split_ifs with hτK
      · have hX0_mem : X 0 ω ∈ D := hω0 ▸ hx
        have hfr := mem_frontier_of_firstExitTime_lt_top hD_open (hXc ω) hX0_mem
          (hτK.trans_lt (WithTop.coe_lt_top K))
        have hτ_untop : (τ ω).untopD 0 = r := by
          rw [← hτK_eq]; dsimp only [τK, S]; rw [min_eq_left hτK]
        rw [hτK_eq, ← hbc _ (hτ_untop ▸ hfr)]
      · have hrK : r = K := WithTop.coe_injective (hr.trans (min_eq_left (le_of_not_ge hτK)))
        rw [hrK]
    have hint_eq : (∫ s in (0 : ℝ)..(r : ℝ), f (X s.toNNReal ω)) =
        ∫ s in (0 : ℝ)..(r : ℝ), fC (X s.toNNReal ω) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le r.coe_nonneg] at hs
      have hs_le : s.toNNReal ≤ r := Real.toNNReal_le_iff_le_coe.mpr hs.2
      have hXs_cl : X s.toNNReal ω ∈ closure D :=
        mem_closure_of_le_firstExitTime (hXc ω) hx_cl
          ((WithTop.coe_le_coe.mpr hs_le).trans hr_le_τ)
      exact (hfC_val _ hXs_cl).symm
    have hMK_val : M K ω = u (X r ω) - u (X 0 ω) -
        ∫ s in (0 : ℝ)..(r : ℝ), fC (X s.toNNReal ω) := by
      simp only [M, dirichletMartingaleProcess_apply, potentialShorthand_apply, sub_zero, ← hr]
      rfl
    dsimp only [F]
    rw [hbdry, hτK_eq, hint_eq, hMK_val, hω0]
    ring
  have hF_int : Integrable F P := (hMK_int.add (integrable_const (u x))).congr hae_eq.symm
  refine ⟨hF_int, ?_⟩
  rw [integral_congr_ae hae_eq, integral_add hMK_int (integrable_const (u x)), hMK_zero, zero_add,
    integral_const, smul_eq_mul, probReal_univ, one_mul]

/-- **Stopped bounded-horizon Dirichlet Feynman--Kac identity** on $\tau_D \wedge K$ ($K \ge 0$):
for a bounded open domain $D \subset \mathbb{R}^d$, an elliptic Itô diffusion $X$ started at
$x \in D$ $P$-a.s., and $u \in C^2(\mathbb{R}^d)$ solving $\mathcal{L} u = f$ in $D$ with
$u = g$ on $\partial D$,
$$u(x) = \mathbb{E}\Bigl[\bigl(\mathbf{1}_{\{\tau_D \le K\}} g(\mathbf{X}_{\tau_D \wedge K}) +
\mathbf{1}_{\{\tau_D > K\}} u(\mathbf{X}_K)\bigr) -
\int_0^{\tau_D \wedge K} f(\mathbf{X}_s)\,\mathrm{d}s\Bigr].$$ -/
theorem integral_stopped_min_dirichlet_eq {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsEllipticItoDiffusion hB μ σ X) (hXc : ∀ ω, Continuous (fun t ↦ X t ω))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) (hX0 : ∀ᵐ ω ∂P, X 0 ω = x)
    {u f g : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    (hf : ContinuousOn f (closure D))
    (hpde : ∀ y ∈ D, ellipticGenerator μ σ u y = f y)
    (hbc : ∀ y ∈ frontier D, u y = g y) (K : ℝ≥0) :
    let τ := firstExitTime X D
    let τK : Ω → ℝ≥0 := fun ω ↦ (min (τ ω) (K : WithTop ℝ≥0)).untopD 0
    u x = ∫ ω, ((if τ ω ≤ (K : WithTop ℝ≥0) then g (X (τK ω) ω) else u (X K ω)) -
      ∫ s in (0 : ℝ)..(τK ω : ℝ), f (X s.toNNReal ω)) ∂P :=
  (stopped_min_dirichlet_aux hX hXc hD_open hD_bdd hx hX0 hu hf hpde hbc K).2

end BoundedHorizonDirichlet

/-! ### 2. General-Diffusion Dirichlet Feynman--Kac Formula (Eqs. (3.17)--(3.20)) -/

section GeneralDirichletFeynmanKac

/-- **General-diffusion Dirichlet Feynman--Kac representation**: for a
bounded open domain $D \subset \mathbb{R}^d$, an elliptic Itô diffusion
$\mathrm{d}\mathbf{X}_t = \boldsymbol{\mu}(\mathbf{X}_t)\,\mathrm{d}t +
\boldsymbol{\sigma}(\mathbf{X}_t)\,\mathrm{d}\mathbf{B}_t$ started at $\mathbf{X}_0 = \mathbf{x}
\in D$ $P$-a.s. with $\tau_D < \infty$ a.s. and $\mathbb{E}[\tau_D] < \infty$, and any
$u \in C^2(\mathbb{R}^d)$ solving $\mathcal{L} u = f$ in $D$ with $u = g$ on $\partial D$,
$$u(\mathbf{x}) = \mathbb{E}\Bigl[g(\mathbf{X}_{\tau_D}) -
\int_0^{\tau_D} f(\mathbf{X}_s)\,\mathrm{d}s\Bigr] =
\mathbb{E}[g(\mathbf{X}_{\tau_D})] -
\mathbb{E}\Bigl[\int_0^{\tau_D} f(\mathbf{X}_s)\,\mathrm{d}s\Bigr].$$ -/
theorem general_diffusion_dirichlet_feynman_kac {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsEllipticItoDiffusion hB μ σ X) (hXc : ∀ ω, Continuous (fun t ↦ X t ω))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) (hX0 : ∀ᵐ ω ∂P, X 0 ω = x)
    (hae_exit : ∀ᵐ ω ∂P, firstExitTime X D ω < ⊤)
    (hint_exit : Integrable (fun ω ↦ NNReal.toReal ((firstExitTime X D ω).untopD 0)) P)
    {u f g : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    (hf : ContinuousOn f (closure D))
    (hpde : ∀ y ∈ D, ellipticGenerator μ σ u y = f y)
    (hbc : ∀ y ∈ frontier D, u y = g y) :
    let τ := firstExitTime X D
    let τ_val : Ω → ℝ≥0 := fun ω ↦ (τ ω).untopD 0
    u x = ∫ ω, (g (X (τ_val ω) ω) -
      ∫ s in (0 : ℝ)..(τ_val ω : ℝ), f (X s.toNNReal ω)) ∂P ∧
    u x = (∫ ω, g (X (τ_val ω) ω) ∂P) -
      ∫ ω, (∫ s in (0 : ℝ)..(τ_val ω : ℝ), f (X s.toNNReal ω)) ∂P := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let τ := firstExitTime X D
  let τ_val : Ω → ℝ≥0 := fun ω ↦ (τ ω).untopD 0
  let F (N : ℕ) (ω : Ω) : ℝ :=
    let τN : ℝ≥0 := (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopD 0
    (if τ ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0) then g (X τN ω) else u (X (N : ℝ≥0) ω)) -
      ∫ s in (0 : ℝ)..(τN : ℝ), f (X s.toNNReal ω)
  let F_lim (ω : Ω) : ℝ :=
    g (X (τ_val ω) ω) - ∫ s in (0 : ℝ)..(τ_val ω : ℝ), f (X s.toNNReal ω)
  obtain ⟨Mu, hMu⟩ := hD_bdd.isCompact_closure.exists_bound_of_continuousOn
    hu.continuous.continuousOn
  obtain ⟨Mf, hMf⟩ := hD_bdd.isCompact_closure.exists_bound_of_continuousOn hf
  have hMu_nn : 0 ≤ Mu := (norm_nonneg _).trans (hMu x (subset_closure hx))
  have hMf_nn : 0 ≤ Mf := (norm_nonneg _).trans (hMf x (subset_closure hx))
  have haux (N : ℕ) :=
    stopped_min_dirichlet_aux hX hXc hD_open hD_bdd hx hX0 hu hf hpde hbc (N : ℝ≥0)
  let dom : Ω → ℝ := fun ω ↦ Mu + Mf * (τ_val ω : ℝ)
  have hdom_int : Integrable dom P :=
    (integrable_const Mu).add (hint_exit.const_mul Mf)
  have hdom (N : ℕ) : ∀ᵐ ω ∂P, ‖F N ω‖ ≤ dom ω := by
    filter_upwards [hX0, hae_exit] with ω hω0 hω_exit
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp
      ((min_le_right (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).trans_lt (WithTop.coe_lt_top _)).ne
    have hrS : min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0) = r := hr.symm
    have hr_τN : (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopD 0 = r := by
      rw [hrS, WithTop.untopD_coe]
    have hr_le_τ : (r : WithTop ℝ≥0) ≤ τ ω := hr ▸ min_le_left _ _
    have hr_le_τval : r ≤ τ_val ω := by
      cases hτ : τ ω using WithTop.recTopCoe with
      | top => exact absurd hτ hω_exit.ne
      | coe t₀ =>
        rw [hτ] at hr_le_τ
        dsimp only [τ_val]
        rw [hτ, WithTop.untopD_coe]
        exact WithTop.coe_le_coe.mp hr_le_τ
    have hx_cl : X 0 ω ∈ closure D := hω0 ▸ subset_closure hx
    have hXr_cl : X r ω ∈ closure D :=
      mem_closure_of_le_firstExitTime (hXc ω) hx_cl hr_le_τ
    have hbdry_bd :
        |if τ ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0) then g (X r ω) else u (X (N : ℝ≥0) ω)| ≤ Mu := by
      split_ifs with hτN
      · have hX0_mem : X 0 ω ∈ D := hω0 ▸ hx
        have hfr := mem_frontier_of_firstExitTime_lt_top hD_open (hXc ω) hX0_mem
          (hτN.trans_lt (WithTop.coe_lt_top _))
        have hr_eq : (τ ω).untopD 0 = r := by
          rw [← hr_τN, min_eq_left hτN]
        rw [← hbc _ (hr_eq ▸ hfr)]
        simpa [Real.norm_eq_abs] using hMu _ hXr_cl
      · have hrN : r = (N : ℝ≥0) :=
          WithTop.coe_injective (hr.trans (min_eq_right (le_of_not_ge hτN)))
        simpa [Real.norm_eq_abs, hrN] using hMu _ (hrN ▸ hXr_cl)
    have hint_bd : |∫ s in (0 : ℝ)..(r : ℝ), f (X s.toNNReal ω)| ≤ Mf * (τ_val ω : ℝ) := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (r : ℝ))
        (C := Mf) (f := fun s ↦ f (X s.toNNReal ω)) fun s hs ↦ by
          rw [Set.uIoc_of_le r.coe_nonneg] at hs
          have hs_le : s.toNNReal ≤ r := Real.toNNReal_le_iff_le_coe.mpr hs.2
          have hXs_cl : X s.toNNReal ω ∈ closure D :=
            mem_closure_of_le_firstExitTime (hXc ω) hx_cl
              ((WithTop.coe_le_coe.mpr hs_le).trans hr_le_τ)
          simpa [Real.norm_eq_abs] using hMf _ hXs_cl
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg r.coe_nonneg] at hb
      calc |∫ s in (0 : ℝ)..(r : ℝ), f (X s.toNNReal ω)|
          ≤ Mf * (r : ℝ) := hb
        _ ≤ Mf * (τ_val ω : ℝ) :=
            mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hr_le_τval) hMf_nn
    rw [Real.norm_eq_abs]
    dsimp only [F]
    rw [hr_τN]
    exact (abs_sub _ _).trans (add_le_add hbdry_bd hint_bd)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ F N ω) atTop (𝓝 (F_lim ω)) := by
    filter_upwards [hae_exit] with ω hω_lt
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hω_lt.ne
    have hτ_eq : τ ω = (r : WithTop ℝ≥0) := hr.symm
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (r : ℝ)
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩)
    have hr_le_N : r ≤ (N : ℝ≥0) := by
      rw [← NNReal.coe_le_coe]
      exact hN₀.trans (by exact_mod_cast hN)
    have hτ_le_N : τ ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0) :=
      hτ_eq ▸ WithTop.coe_le_coe.mpr hr_le_N
    have hmin_eq : (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopD (0 : ℝ≥0) = τ_val ω := by
      rw [min_eq_left hτ_le_N]
    dsimp only [F, F_lim]
    have hite : (if τ ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0) then
        g (X ((min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopD (0 : ℝ≥0)) ω) else u (X (N : ℝ≥0) ω)) =
        g (X (τ_val ω) ω) := by
      simp only [hτ_le_N, ↓reduceIte, hmin_eq]
    rw [hite, hmin_eq]
  have htend := tendsto_integral_of_dominated_convergence dom
    (fun N ↦ (haux N).1.aestronglyMeasurable) hdom_int hdom hlim
  have hconst_lim : Tendsto (fun N : ℕ ↦ ∫ ω, F N ω ∂P) atTop (𝓝 (u x)) := by
    have heq : (fun N : ℕ ↦ ∫ ω, F N ω ∂P) = fun _ ↦ u x := funext fun N ↦ (haux N).2.symm
    rw [heq]; exact tendsto_const_nhds
  have hfk1 : u x = ∫ ω, F_lim ω ∂P := tendsto_nhds_unique hconst_lim htend
  have hτ_st : IsStoppingTime ℱ τ :=
    hX.stronglyAdapted_X.adapted.isStoppingTime_firstExitTime hXc hD_open
  have hXτ_meas : Measurable (fun ω ↦ X (τ_val ω) ω) :=
    (measurable_stopped_untopD hX.stronglyAdapted_X.adapted hXc hτ_st).mono
      hτ_st.measurableSpace_le le_rfl
  obtain ⟨gC, hgC_eq⟩ := ContinuousMap.exists_restrict_eq isClosed_closure
    ⟨(closure D).domRestrict u,
      continuousOn_iff_continuous_domRestrict.mp hu.continuous.continuousOn⟩
  have hgC_ae : (fun ω ↦ g (X (τ_val ω) ω)) =ᵐ[P] fun ω ↦ gC (X (τ_val ω) ω) := by
    filter_upwards [hX0, hae_exit] with ω hω0 hω_lt
    have hfr := mem_frontier_of_firstExitTime_lt_top hD_open (hXc ω) (hω0 ▸ hx) hω_lt
    rw [← hbc _ hfr]
    exact (DFunLike.congr_fun hgC_eq ⟨X (τ_val ω) ω, frontier_subset_closure hfr⟩).symm
  have hg_int : Integrable (fun ω ↦ g (X (τ_val ω) ω)) P := by
    have hgC_int : Integrable (fun ω ↦ gC (X (τ_val ω) ω)) P := by
      refine Integrable.of_bound
        (gC.continuous.measurable.comp hXτ_meas).aestronglyMeasurable Mu
        (hX0.mono fun ω hω0 ↦ ?_)
      have hXτ_cl : X (τ_val ω) ω ∈ closure D := by
        cases hτ : τ ω using WithTop.recTopCoe with
        | top =>
          dsimp only [τ_val]; rw [hτ, WithTop.untopD_top, hω0]; exact subset_closure hx
        | coe r =>
          have hle : ((τ_val ω : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω := by
            dsimp only [τ_val]; rw [hτ, WithTop.untopD_coe]
          exact mem_closure_of_le_firstExitTime (hXc ω) (hω0 ▸ subset_closure hx) hle
      have hval : gC (X (τ_val ω) ω) = u (X (τ_val ω) ω) :=
        DFunLike.congr_fun hgC_eq ⟨X (τ_val ω) ω, hXτ_cl⟩
      rw [hval]
      simpa [Real.norm_eq_abs] using hMu _ hXτ_cl
    exact hgC_int.congr hgC_ae.symm
  have hF_lim_int : Integrable F_lim P := by
    have hF_lim_sm : AEStronglyMeasurable F_lim P :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun N ↦ (haux N).1.aestronglyMeasurable) hlim
    refine hdom_int.mono' hF_lim_sm ?_
    filter_upwards [ae_all_iff.mpr hdom, hlim] with ω hdom_ω hlim_ω
    exact le_of_tendsto' hlim_ω.norm hdom_ω
  have hint_f_int :
      Integrable (fun ω ↦ ∫ s in (0 : ℝ)..(τ_val ω : ℝ), f (X s.toNNReal ω)) P := by
    have heq : (fun ω ↦ ∫ s in (0 : ℝ)..(τ_val ω : ℝ), f (X s.toNNReal ω)) =
        fun ω ↦ g (X (τ_val ω) ω) - F_lim ω := funext fun ω ↦ by
      dsimp only [F_lim]; ring
    rw [heq]; exact hg_int.sub hF_lim_int
  refine ⟨hfk1, ?_⟩
  rw [hfk1]
  exact integral_sub hg_int hint_f_int

end GeneralDirichletFeynmanKac

/-! ### 3. Dynkin Ball Exit-Time Integrability & Canonical Wiener-Space Witness -/

section BallExitAndWitness

private lemma norm_sq_sub_contDiff {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ R ^ 2 - ‖y - x₀‖ ^ 2) :=
  contDiff_const.sub ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))

private lemma fderiv_norm_sq_sub {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (y v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ R ^ 2 - ‖z - x₀‖ ^ 2) y v =
      -(2 * ⟪y - x₀, v⟫_ℝ) := by
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z - x₀)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) y :=
    (hasFDerivAt_id y).sub_const x₀
  have h2 := h1.norm_sq
  have h3 := (hasFDerivAt_const (R ^ 2) y).sub h2
  change (fderiv ℝ ((fun _ : EuclideanSpace ℝ (Fin d) ↦ R ^ 2) -
    fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - x₀‖ ^ 2) y) v = -(2 * ⟪y - x₀, v⟫_ℝ)
  rw [h3.fderiv]
  simp only [zero_sub, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply]
  ring

private lemma ellipticGenerator_brownian_norm_sq_sub {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ellipticGenerator (fun _ ↦ 0) (fun _ ↦ 1)
      (fun z : EuclideanSpace ℝ (Fin d) ↦ R ^ 2 - ‖z - x₀‖ ^ 2) y = -(d : ℝ) := by
  let v : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ R ^ 2 - ‖z - x₀‖ ^ 2
  have hv_cd : ContDiff ℝ 2 v := norm_sq_sub_contDiff x₀ R
  have hsecond (i : Fin d) :
      (fderiv ℝ (fderiv ℝ v) y (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1) = -2 := by
    have hdiff1 : DifferentiableAt ℝ (fderiv ℝ v) y :=
      ((hv_cd.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero).differentiableAt
    have hclm := fderiv_clm_apply hdiff1 (differentiableAt_const (EuclideanSpace.single i (1 : ℝ)))
    have h1 : fderiv ℝ (fun z ↦ fderiv ℝ v z (EuclideanSpace.single i 1)) y
        (EuclideanSpace.single i 1) =
        (fderiv ℝ (fderiv ℝ v) y (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1) := by
      have h_at := congrArg (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦
        f (EuclideanSpace.single i 1)) hclm
      simpa using h_at
    rw [← h1]
    have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ v z (EuclideanSpace.single i 1)) =
        fun z ↦ -(2 * ⟪EuclideanSpace.single i 1, z - x₀⟫_ℝ) :=
      funext fun z ↦ by rw [fderiv_norm_sq_sub, real_inner_comm]
    rw [hfun]
    have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z - x₀)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) y :=
      (hasFDerivAt_id y).sub_const x₀
    have hlin : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪EuclideanSpace.single i 1, z - x₀⟫_ℝ)
        ((innerSL ℝ (EuclideanSpace.single i 1)).comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) y :=
      ((innerSL ℝ (EuclideanSpace.single i 1)).hasFDerivAt (x := y - x₀)).comp y hsub
    have htot := (hlin.const_mul (2 : ℝ)).neg
    change (fderiv ℝ (-fun y : EuclideanSpace ℝ (Fin d) ↦
      2 * ⟪EuclideanSpace.single i 1, y - x₀⟫_ℝ) y) (EuclideanSpace.single i 1) = -2
    rw [htot.fderiv]
    simp only [neg_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq, PiLp.norm_single, norm_one,
      one_pow]
    ring
  simp only [ellipticGenerator_apply, ellipticGeneratorWithMatrix_apply, diffusionMatrix_apply,
    Matrix.one_apply]
  have hsum : (∑ i : Fin d, ∑ j : Fin d,
      (∑ k : Fin d, (if i = k then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0)) *
        (fderiv ℝ (fderiv ℝ v) y (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1)) =
      ∑ i : Fin d, (-2 : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [hsecond i]
    · intro j _ hji
      have h0 :
          (∑ k : Fin d, (if i = k then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hik : i = k
        · subst hik
          simp only [↓reduceIte, one_mul, ite_eq_right_iff, one_ne_zero, imp_false]
          exact hji
        · simp [hik]
      rw [h0, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  change ⟪(0 : EuclideanSpace ℝ (Fin d)), gradient v y⟫_ℝ +
    (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
      (∑ k : Fin d, (if i = k then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0)) *
        (fderiv ℝ (fderiv ℝ v) y (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1)) =
      -(d : ℝ)
  rw [inner_zero_left, zero_add, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- **Dynkin exit-time finiteness and integrability on Euclidean balls**: for $d \ge 1$,
$R > 0$, $x \in B(x_0, R)$, and standard $d$-dimensional Brownian motion $X_t = x + B_t$,
the first exit time $\tau_{B(x_0, R)}$ is finite $P$-a.s., integrable, and satisfies
$$\mathbb{E}[\tau_{B(x_0, R)}] = \frac{R^2 - \|x - x_0\|^2}{d}.$$ -/
theorem integrable_firstExitTime_euclidean_ball {d : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hcB : ∀ k : Fin d, ∀ ω, Continuous (fun t ↦ B k t ω))
    (x₀ x : EuclideanSpace ℝ (Fin d))
    (hX : IsEllipticItoDiffusion hB (fun _ ↦ 0) (fun _ ↦ 1) (constCoeffDiffusion B x 0 1))
    {R : ℝ} (hR : 0 < R) (hx : x ∈ Metric.ball x₀ R) :
    let X := constCoeffDiffusion B x 0 1
    let τ := firstExitTime X (Metric.ball x₀ R)
    let τ_val : Ω → ℝ≥0 := fun ω ↦ (τ ω).untopD 0
    (∀ᵐ ω ∂P, τ ω < ⊤) ∧
    Integrable (fun ω ↦ (τ_val ω : ℝ)) P ∧
    ∫ ω, (τ_val ω : ℝ) ∂P = (R ^ 2 - ‖x - x₀‖ ^ 2) / (d : ℝ) := by
  simp only []
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let X := constCoeffDiffusion B x 0 1
  let D := Metric.ball x₀ R
  let τ := firstExitTime X D
  let τ_val : Ω → ℝ≥0 := fun ω ↦ (τ ω).untopD 0
  let v : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ R ^ 2 - ‖y - x₀‖ ^ 2
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
  have hXc : ∀ ω, Continuous (fun t ↦ X t ω) := fun ω ↦ by
    have h1 : Continuous (fun t ↦ WithLp.ofLp (X t ω)) := continuous_pi fun i ↦ by
      have hci : Continuous (fun t ↦ x.ofLp i + B i t ω) := continuous_const.add (hcB i ω)
      exact hci.congr fun t ↦ by simp [X, constCoeffDiffusion_apply, Matrix.one_apply]
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp h1).congr fun _ ↦ rfl
  have hX0 : ∀ᵐ ω ∂P, X 0 ω = x := by
    filter_upwards [ae_all_iff.mpr fun k : Fin d ↦ (hB.2.1 k).eval_zero_ae_eq_zero] with ω hω0
    ext i
    simp [X, constCoeffDiffusion_apply, Matrix.one_apply, hω0 i]
  have hv_bc : ∀ y ∈ frontier D, v y = 0 := fun y hy ↦ by
    rw [frontier_ball x₀ hR.ne', Metric.mem_sphere, dist_eq_norm] at hy
    simp [v, hy]
  have hstop (N : ℕ) :=
    integral_stopped_min_dirichlet_eq hX hXc isOpen_ball isBounded_ball hx hX0
      (norm_sq_sub_contDiff x₀ R) continuousOn_const
      (fun y _ ↦ ellipticGenerator_brownian_norm_sq_sub x₀ R y) hv_bc (N : ℝ≥0)
  have hτ_st : IsStoppingTime ℱ τ :=
    hX.stronglyAdapted_X.adapted.isStoppingTime_firstExitTime hXc isOpen_ball
  have hT_meas : Measurable (fun ω ↦ (τ_val ω : ℝ)) := by
    have hT_adp : Adapted ℱ (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) := fun _ ↦ measurable_const
    exact (measurable_stopped_untopD hT_adp (fun _ ↦ NNReal.continuous_coe) hτ_st).mono
      hτ_st.measurableSpace_le le_rfl
  let τN_fn (N : ℕ) (ω : Ω) : ℝ≥0 := (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopD 0
  have hTN_meas (N : ℕ) : Measurable (fun ω ↦ (τN_fn N ω : ℝ)) := by
    have hS_st : IsStoppingTime ℱ (fun ω ↦ min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)) :=
      hτ_st.min (isStoppingTime_const ℱ (N : ℝ≥0))
    have hT_adp : Adapted ℱ (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) := fun _ ↦ measurable_const
    exact (measurable_stopped_untopD hT_adp (fun _ ↦ NNReal.continuous_coe) hS_st).mono
      hS_st.measurableSpace_le le_rfl
  have hTN_bound (N : ℕ) :
      ∫ ω, (τN_fn N ω : ℝ) ∂P ≤ (R ^ 2 - ‖x - x₀‖ ^ 2) / (d : ℝ) := by
    let rem : Ω → ℝ := fun ω ↦
      if τ ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0) then 0 else v (X (N : ℝ≥0) ω)
    have hrem_meas : Measurable rem := by
      refine Measurable.ite (ℱ.le _ _ (hτ_st (N : ℝ≥0))) measurable_const ?_
      exact (norm_sq_sub_contDiff x₀ R).continuous.measurable.comp
        ((hX.stronglyAdapted_X (N : ℝ≥0)).mono (ℱ.le _) |>.measurable)
    have hrem_int : Integrable rem P := by
      refine Integrable.of_bound hrem_meas.aestronglyMeasurable (R ^ 2)
        (hX0.mono fun ω hω0 ↦ ?_)
      rw [Real.norm_eq_abs]
      dsimp only [rem]
      split_ifs with hτN
      · rw [abs_zero]; positivity
      · have hle : (((N : ℝ≥0) : WithTop ℝ≥0)) ≤ τ ω := le_of_not_ge hτN
        have hcl : X (N : ℝ≥0) ω ∈ closure D :=
          mem_closure_of_le_firstExitTime (hXc ω) (hω0 ▸ subset_closure hx) hle
        rw [closure_ball x₀ hR.ne', Metric.mem_closedBall, dist_eq_norm] at hcl
        have hsq : ‖X (N : ℝ≥0) ω - x₀‖ ^ 2 ≤ R ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hcl 2
        dsimp only [v]
        rw [abs_of_nonneg (by linarith)]
        linarith [sq_nonneg ‖X (N : ℝ≥0) ω - x₀‖]
    have hTN_int : Integrable (fun ω ↦ (τN_fn N ω : ℝ)) P :=
      Integrable.of_bound (hTN_meas N).aestronglyMeasurable (N : ℝ)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (τN_fn N ω).coe_nonneg]
          have hle_N : τN_fn N ω ≤ (N : ℝ≥0) := by
            obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp
              ((min_le_right (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).trans_lt (WithTop.coe_lt_top _)).ne
            dsimp only [τN_fn]; rw [← hr, WithTop.untopD_coe]
            exact WithTop.coe_le_coe.mp (hr ▸ min_le_right _ _)
          exact_mod_cast hle_N)
    have hidentity : v x = (∫ ω, rem ω ∂P) + (d : ℝ) * ∫ ω, (τN_fn N ω : ℝ) ∂P := by
      have hst := hstop N
      dsimp only at hst
      have heq_fn : (fun ω ↦
          (if τ ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0) then (0 : ℝ) else v (X (N : ℝ≥0) ω)) -
            ∫ _s in (0 : ℝ)..(τN_fn N ω : ℝ), (-(d : ℝ))) =
          fun ω ↦ rem ω + (d : ℝ) * (τN_fn N ω : ℝ) := funext fun ω ↦ by
        simp only [rem, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        ring
      rw [heq_fn, integral_add hrem_int (hTN_int.const_mul (d : ℝ)), integral_const_mul] at hst
      exact hst
    have hrem_nn : 0 ≤ ∫ ω, rem ω ∂P := by
      refine integral_nonneg_of_ae (hX0.mono fun ω hω0 ↦ ?_)
      change 0 ≤ if τ ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0) then 0 else v (X (N : ℝ≥0) ω)
      split_ifs with hτN
      · exact le_rfl
      · have hle : (((N : ℝ≥0) : WithTop ℝ≥0)) ≤ τ ω := le_of_not_ge hτN
        have hcl : X (N : ℝ≥0) ω ∈ closure D :=
          mem_closure_of_le_firstExitTime (hXc ω) (hω0 ▸ subset_closure hx) hle
        rw [closure_ball x₀ hR.ne', Metric.mem_closedBall, dist_eq_norm] at hcl
        have hsq : ‖X (N : ℝ≥0) ω - x₀‖ ^ 2 ≤ R ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hcl 2
        dsimp only [v]; linarith [sq_nonneg ‖X (N : ℝ≥0) ω - x₀‖]
    have hvx_eq : v x = R ^ 2 - ‖x - x₀‖ ^ 2 := rfl
    rw [← hvx_eq, le_div_iff₀ hd_pos, mul_comm]
    linarith
  let g_seq (N : ℕ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (τN_fn N ω : ℝ)
  let g_lim (ω : Ω) : ℝ≥0∞ := if τ ω = ⊤ then ⊤ else ENNReal.ofReal (τ_val ω : ℝ)
  have hg_mono : Monotone g_seq := fun m n hmn ω ↦ by
    apply ENNReal.ofReal_le_ofReal
    have hmn' : min (τ ω) ((m : ℝ≥0) : WithTop ℝ≥0) ≤ min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0) :=
      min_le_min le_rfl (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hmn))
    obtain ⟨r1, hr1⟩ := WithTop.ne_top_iff_exists.mp
      ((min_le_right (τ ω) ((m : ℝ≥0) : WithTop ℝ≥0)).trans_lt (WithTop.coe_lt_top _)).ne
    obtain ⟨r2, hr2⟩ := WithTop.ne_top_iff_exists.mp
      ((min_le_right (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)).trans_lt (WithTop.coe_lt_top _)).ne
    dsimp only [g_seq, τN_fn]
    rw [← hr1, ← hr2, WithTop.untopD_coe, WithTop.untopD_coe]
    rw [← hr1, ← hr2, WithTop.coe_le_coe] at hmn'
    exact_mod_cast hmn'
  have hg_tend : ∀ ω, Tendsto (fun N : ℕ ↦ g_seq N ω) atTop (𝓝 (g_lim ω)) := fun ω ↦ by
    cases hτ : τ ω using WithTop.recTopCoe with
    | top =>
      have hlim_top : g_lim ω = ⊤ := by simp [g_lim, hτ]
      rw [hlim_top]
      have heq_N : (fun N : ℕ ↦ g_seq N ω) = fun N : ℕ ↦ ENNReal.ofReal (N : ℝ) :=
        funext fun N ↦ by
          dsimp only [g_seq, τN_fn]
          rw [hτ, min_top_left, WithTop.untopD_coe]
          rfl
      rw [heq_N]
      exact ENNReal.tendsto_ofReal_atTop.comp tendsto_natCast_atTop_atTop
    | coe r =>
      have hlim_r : g_lim ω = ENNReal.ofReal (r : ℝ) := by
        simp only [g_lim, τ_val, hτ, WithTop.coe_ne_top, ↓reduceIte]
        rfl
      rw [hlim_r]
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge (r : ℝ)
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩)
      have hr_le : (r : WithTop ℝ≥0) ≤ ((N : ℝ≥0) : WithTop ℝ≥0) :=
        WithTop.coe_le_coe.mpr (by rw [← NNReal.coe_le_coe]; exact hN₀.trans (by exact_mod_cast hN))
      dsimp only [g_seq, τN_fn]
      rw [hτ, min_eq_left hr_le, WithTop.untopD_coe]
  have hlint_tend := MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone (μ := P)
    (fun N ↦ (hTN_meas N).ennreal_ofReal.aemeasurable)
    (Eventually.of_forall fun ω m n hmn ↦ hg_mono hmn ω)
    (Eventually.of_forall hg_tend)
  have hlint_le : ∫⁻ ω, g_lim ω ∂P ≤ ENNReal.ofReal ((R ^ 2 - ‖x - x₀‖ ^ 2) / (d : ℝ)) := by
    refine le_of_tendsto hlint_tend (Eventually.of_forall fun N ↦ ?_)
    have hTN_int : Integrable (fun ω ↦ (τN_fn N ω : ℝ)) P :=
      Integrable.of_bound (hTN_meas N).aestronglyMeasurable (N : ℝ)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (τN_fn N ω).coe_nonneg]
          obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp
            ((min_le_right (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).trans_lt (WithTop.coe_lt_top _)).ne
          dsimp only [τN_fn]; rw [← hr, WithTop.untopD_coe]
          exact_mod_cast WithTop.coe_le_coe.mp (hr ▸ min_le_right _ _))
    rw [← ofReal_integral_eq_lintegral_ofReal hTN_int
      (Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hTN_bound N)
  have hae_lt_top : ∀ᵐ ω ∂P, τ ω < ⊤ := by
    rw [ae_iff]
    have hsub : {ω | ¬ τ ω < ⊤} ⊆ {ω | g_lim ω = ⊤} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, not_lt, top_le_iff] at hω ⊢
      simp [g_lim, hω]
    have hg_lim_aem : AEMeasurable g_lim P :=
      aemeasurable_of_tendsto_metrizable_ae atTop
        (fun N ↦ (hTN_meas N).ennreal_ofReal.aemeasurable) (Eventually.of_forall hg_tend)
    have htop_zero : P {ω | g_lim ω = ⊤} = 0 :=
      measure_eq_top_of_lintegral_ne_top hg_lim_aem
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlint_le)
    exact measure_mono_null hsub htop_zero
  have hint_exit : Integrable (fun ω ↦ (τ_val ω : ℝ)) P := by
    refine ⟨hT_meas.aestronglyMeasurable, ?_⟩
    have hae_eq : (fun ω ↦ ‖(τ_val ω : ℝ)‖ₑ) =ᵐ[P] g_lim := by
      filter_upwards [hae_lt_top] with ω hω
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hω.ne
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (τ_val ω).coe_nonneg]
      simp only [g_lim, ← hr, WithTop.coe_ne_top, ↓reduceIte]
    rw [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae hae_eq]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hae_lt_top, hint_exit, ?_⟩
  have hdom_all (N : ℕ) : ∀ᵐ ω ∂P, ‖(τN_fn N ω : ℝ)‖ ≤ (τ_val ω : ℝ) := by
    filter_upwards [hae_lt_top] with ω hω
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hω.ne
    rw [Real.norm_eq_abs, abs_of_nonneg (τN_fn N ω).coe_nonneg]
    dsimp only [τN_fn, τ_val]
    obtain ⟨r', hr'⟩ := WithTop.ne_top_iff_exists.mp
      ((min_le_right (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).trans_lt (WithTop.coe_lt_top _)).ne
    rw [← hr', ← hr, WithTop.untopD_coe, WithTop.untopD_coe]
    have hr'_le : r' ≤ r := WithTop.coe_le_coe.mp (hr' ▸ (min_le_left _ _).trans hr.symm.le)
    exact_mod_cast hr'_le
  have hlim_all : ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (τN_fn N ω : ℝ)) atTop (𝓝 (τ_val ω : ℝ)) := by
    filter_upwards [hae_lt_top] with ω hω
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hω.ne
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (r : ℝ)
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩)
    have hr_le : (r : WithTop ℝ≥0) ≤ ((N : ℝ≥0) : WithTop ℝ≥0) :=
      WithTop.coe_le_coe.mpr (by rw [← NNReal.coe_le_coe]; exact hN₀.trans (by exact_mod_cast hN))
    dsimp only [τN_fn, τ_val]
    rw [← hr, min_eq_left hr_le, WithTop.untopD_coe]
  have htend_int := tendsto_integral_of_dominated_convergence (fun ω ↦ (τ_val ω : ℝ))
    (fun N ↦ (hTN_meas N).aestronglyMeasurable) hint_exit hdom_all hlim_all
  have hupper_le : ∫ ω, (τ_val ω : ℝ) ∂P ≤ (R ^ 2 - ‖x - x₀‖ ^ 2) / (d : ℝ) :=
    le_of_tendsto htend_int (Eventually.of_forall hTN_bound)
  let rem (N : ℕ) (ω : Ω) : ℝ :=
    if τ ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0) then 0 else v (X (N : ℝ≥0) ω)
  have hrem_meas (N : ℕ) : Measurable (rem N) := by
    refine Measurable.ite (ℱ.le _ _ (hτ_st (N : ℝ≥0))) measurable_const ?_
    exact (norm_sq_sub_contDiff x₀ R).continuous.measurable.comp
      ((hX.stronglyAdapted_X (N : ℝ≥0)).mono (ℱ.le _) |>.measurable)
  have hrem_int (N : ℕ) : Integrable (rem N) P := by
    refine Integrable.of_bound (hrem_meas N).aestronglyMeasurable (R ^ 2)
      (hX0.mono fun ω hω0 ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [rem]; split_ifs with hτN
    · rw [abs_zero]; positivity
    · have hle : (((N : ℝ≥0) : WithTop ℝ≥0)) ≤ τ ω := le_of_not_ge hτN
      have hcl := mem_closure_of_le_firstExitTime (hXc ω) (hω0 ▸ subset_closure hx) hle
      rw [closure_ball x₀ hR.ne', Metric.mem_closedBall, dist_eq_norm] at hcl
      have hsq : ‖X (N : ℝ≥0) ω - x₀‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcl 2
      dsimp only [v]; rw [abs_of_nonneg (by linarith)]; linarith [sq_nonneg ‖X (N : ℝ≥0) ω - x₀‖]
  have hidentity (N : ℕ) :
      v x = (∫ ω, rem N ω ∂P) + (d : ℝ) * ∫ ω, (τN_fn N ω : ℝ) ∂P := by
    have hTN_int : Integrable (fun ω ↦ (τN_fn N ω : ℝ)) P :=
      hint_exit.mono' (hTN_meas N).aestronglyMeasurable (hdom_all N)
    have hstopN := hstop N
    dsimp only at hstopN
    have heq_fn : (fun ω ↦
        (if τ ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0) then (0 : ℝ) else v (X (N : ℝ≥0) ω)) -
          ∫ _s in (0 : ℝ)..(τN_fn N ω : ℝ), (-(d : ℝ))) =
        fun ω ↦ rem N ω + (d : ℝ) * (τN_fn N ω : ℝ) := funext fun ω ↦ by
      simp only [rem, intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
    rw [heq_fn, integral_add (hrem_int N) (hTN_int.const_mul (d : ℝ)), integral_const_mul] at hstopN
    exact hstopN
  have hrem_le (N : ℕ) :
      ∫ ω, rem N ω ∂P ≤ (R ^ 2) * P.real {ω | ¬ τ ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0)} := by
    have hnot_meas : MeasurableSet {ω | ¬ τ ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0)} :=
      ℱ.le (N : ℝ≥0) _ (hτ_st (N : ℝ≥0)).compl
    have hpw : ∀ᵐ ω ∂P,
        rem N ω ≤ {ω | ¬ τ ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0)}.indicator (fun _ ↦ R ^ 2) ω := by
      filter_upwards [hX0] with ω hω0
      dsimp only [rem]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs with hτN
      · exact le_rfl
      · dsimp only [v]; linarith [sq_nonneg ‖X (N : ℝ≥0) ω - x₀‖]
    calc ∫ ω, rem N ω ∂P
        ≤ ∫ ω, {ω | ¬ τ ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0)}.indicator (fun _ ↦ R ^ 2) ω ∂P :=
          integral_mono_ae (hrem_int N) ((integrable_const (R ^ 2)).indicator hnot_meas) hpw
      _ = (R ^ 2) * P.real {ω | ¬ τ ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0)} := by
          rw [integral_indicator hnot_meas, setIntegral_const, smul_eq_mul, mul_comm]
  have hprob_le (N : ℕ) (hN : 1 ≤ N) :
      P.real {ω | ¬ τ ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0)} ≤
        ((R ^ 2 - ‖x - x₀‖ ^ 2) / (d : ℝ)) / (N : ℝ) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
    have hnot_meas : MeasurableSet {ω | ¬ τ ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0)} :=
      ℱ.le (N : ℝ≥0) _ (hτ_st (N : ℝ≥0)).compl
    rw [le_div_iff₀ hN_pos, mul_comm]
    have hae_le :
        ∀ᵐ ω ∂P, {ω | ¬ τ ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0)}.indicator (fun _ ↦ (N : ℝ)) ω ≤
          (τ_val ω : ℝ) := by
      filter_upwards [hae_lt_top] with ω hω_lt
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hω_lt.ne
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs with hnot
      · exact (τ_val ω).coe_nonneg
      · have hnot' : (N : ℝ≥0) < r :=
          not_le.mp fun hle ↦ hnot (hr ▸ WithTop.coe_le_coe.mpr hle)
        dsimp only [τ_val]; rw [← hr, WithTop.untopD_coe]
        exact_mod_cast hnot'.le
    calc (N : ℝ) * P.real {ω | ¬ τ ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0)}
        = ∫ ω, {ω | ¬ τ ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0)}.indicator (fun _ ↦ (N : ℝ)) ω ∂P := by
          rw [integral_indicator hnot_meas, setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω, (τ_val ω : ℝ) ∂P :=
          integral_mono_ae ((integrable_const (N : ℝ)).indicator hnot_meas) hint_exit hae_le
      _ ≤ (R ^ 2 - ‖x - x₀‖ ^ 2) / (d : ℝ) := hupper_le
  have hge_bound : (R ^ 2 - ‖x - x₀‖ ^ 2) / (d : ℝ) ≤ ∫ ω, (τ_val ω : ℝ) ∂P := by
    have hrem_tend : Tendsto (fun N : ℕ ↦ ∫ ω, rem N ω ∂P) atTop (𝓝 0) := by
      have hzero_le : ∀ N : ℕ, 0 ≤ ∫ ω, rem N ω ∂P := fun N ↦ by
        refine integral_nonneg_of_ae (hX0.mono fun ω hω0 ↦ ?_)
        change 0 ≤ if τ ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0) then 0 else v (X (N : ℝ≥0) ω)
        split_ifs with hτN
        · exact le_rfl
        · have hle : (((N : ℝ≥0) : WithTop ℝ≥0)) ≤ τ ω := le_of_not_ge hτN
          have hcl := mem_closure_of_le_firstExitTime (hXc ω) (hω0 ▸ subset_closure hx) hle
          rw [closure_ball x₀ hR.ne', Metric.mem_closedBall, dist_eq_norm] at hcl
          have hsq : ‖X (N : ℝ≥0) ω - x₀‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcl 2
          dsimp only [v]; linarith [sq_nonneg ‖X (N : ℝ≥0) ω - x₀‖]
      have htop_lim : Tendsto
          (fun N : ℕ ↦ (R ^ 2) * (((R ^ 2 - ‖x - x₀‖ ^ 2) / (d : ℝ)) / (N : ℝ))) atTop (𝓝 0) := by
        have hdiv : Tendsto (fun N : ℕ ↦ ((R ^ 2 - ‖x - x₀‖ ^ 2) / (d : ℝ)) / (N : ℝ))
            atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa using tendsto_const_nhds.mul hdiv
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop_lim
        (Eventually.of_forall hzero_le) (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
      exact (hrem_le N).trans (mul_le_mul_of_nonneg_left (hprob_le N hN) (sq_nonneg R))
    have hsum_tend : Tendsto
        (fun N : ℕ ↦ (∫ ω, rem N ω ∂P) + (d : ℝ) * ∫ ω, (τN_fn N ω : ℝ) ∂P)
        atTop (𝓝 (0 + (d : ℝ) * ∫ ω, (τ_val ω : ℝ) ∂P)) :=
      hrem_tend.add (tendsto_const_nhds.mul htend_int)
    have hconst_tend : Tendsto
        (fun N : ℕ ↦ (∫ ω, rem N ω ∂P) + (d : ℝ) * ∫ ω, (τN_fn N ω : ℝ) ∂P)
        atTop (𝓝 (v x)) := by
      have heq : (fun N : ℕ ↦ (∫ ω, rem N ω ∂P) + (d : ℝ) * ∫ ω, (τN_fn N ω : ℝ) ∂P) =
          fun _ ↦ v x := funext fun N ↦ (hidentity N).symm
      rw [heq]; exact tendsto_const_nhds
    have hvx_eq : v x = (d : ℝ) * ∫ ω, (τ_val ω : ℝ) ∂P := by
      have huq := tendsto_nhds_unique hconst_tend hsum_tend
      linarith
    rw [div_le_iff₀ hd_pos, mul_comm]
    exact hvx_eq.le
  exact le_antisymm hupper_le hge_bound

/-- **Canonical Wiener-space witness for the general-diffusion Dirichlet Feynman--Kac formula**:
on canonical $d$-dimensional Wiener space ($d \ge 2$)
`(piGluedWienerProcess (Fin d), piGluedWienerMeasure (Fin d))` and unit ball $B(0, 1)$, for the
non-constant harmonic polynomial $u(y) = y_0^2 - y_1^2$ and $x = \frac{1}{2} e_0 \in B(0, 1)$,
all hypotheses of `general_diffusion_dirichlet_feynman_kac` are satisfied and
$$\mathbb{E}[u(\mathbf{X}_{\tau_{B(0, 1)}})] = u(x) = \frac{1}{4}.$$ -/
theorem dirichlet_feynman_kac_ball_witness (d : ℕ) (hd : 2 ≤ d) :
    let P := piGluedWienerMeasure (Fin d)
    let B := piGluedWienerProcess (Fin d)
    let hB := isFilteredIndepPreBrownian_piGluedWienerProcess (Fin d)
    let i₀ : Fin d := ⟨0, lt_of_lt_of_le Nat.zero_lt_two hd⟩
    let i₁ : Fin d := ⟨1, lt_of_lt_of_le Nat.one_lt_two hd⟩
    let x : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 / 2 : ℝ)
    let X := constCoeffDiffusion B x 0 1
    let D : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ y i₀ ^ 2 - y i₁ ^ 2
    let τ := firstExitTime X D
    let τ_val : (Fin d → ℕ → C(unitInterval, ℝ)) → ℝ≥0 := fun ω ↦ (τ ω).untopD 0
    IsEllipticItoDiffusion hB (fun _ ↦ 0) (fun _ ↦ 1) X ∧
      (∀ᵐ ω ∂P, τ ω < ⊤) ∧
      Integrable (fun ω ↦ (τ_val ω : ℝ)) P ∧
      u x = 1 / 4 ∧
      (∫ ω, u (X (τ_val ω) ω) ∂P) = 1 / 4 := by
  intro P B hB i₀ i₁ x X D u τ τ_val
  have hd1 : 1 ≤ d := le_trans (by decide : 1 ≤ 2) hd
  have hi₀_ne_i₁ : i₀ ≠ i₁ := by
    intro h
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have hcB : ∀ k : Fin d, ∀ ω, Continuous (fun t ↦ B k t ω) := fun k ω ↦
    continuous_gluedWienerProcess (ω k)
  have hX : IsEllipticItoDiffusion hB (fun _ ↦ 0) (fun _ ↦ 1) X := by
    have h := isEllipticItoDiffusion_constCoeff d x 0 1
    dsimp only at h
    exact h
  have hXc : ∀ ω, Continuous (fun t ↦ X t ω) := fun ω ↦ by
    have h1 : Continuous (fun t ↦ WithLp.ofLp (X t ω)) := continuous_pi fun i ↦ by
      have hci : Continuous (fun t ↦ x.ofLp i + B i t ω) := continuous_const.add (hcB i ω)
      exact hci.congr fun t ↦ by simp [X, constCoeffDiffusion_apply, Matrix.one_apply]
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp h1).congr fun _ ↦ rfl
  have hx_mem : x ∈ D := by
    simp only [D, Metric.mem_ball, dist_zero_right, x, PiLp.norm_single, Real.norm_eq_abs]
    norm_num
  have hX0 : ∀ᵐ ω ∂P, X 0 ω = x := by
    filter_upwards [ae_all_iff.mpr fun k : Fin d ↦ (hB.2.1 k).eval_zero_ae_eq_zero] with ω hω0
    ext i
    simp only [X, constCoeffDiffusion_apply, PiLp.zero_apply, mul_zero, add_zero,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      add_eq_left]
    exact hω0 i
  obtain ⟨hae_exit, hint_exit, _⟩ :=
    integrable_firstExitTime_euclidean_ball hd1 hcB 0 x hX zero_lt_one hx_mem
  let pk (k : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj k
  have hu_cd : ContDiff ℝ 2 u :=
    ((pk i₀).contDiff.pow 2).sub ((pk i₁).contDiff.pow 2)
  have hu_pde : ∀ y ∈ D, ellipticGenerator (fun _ ↦ 0) (fun _ ↦ 1) u y = 0 := by
    intro y _
    have hu_fd (z v : EuclideanSpace ℝ (Fin d)) :
        fderiv ℝ u z v = 2 * z i₀ * v i₀ - 2 * z i₁ * v i₁ := by
      have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (pk i₀ y) ^ 2)
          ((2 * pk i₀ z) • pk i₀) z := by
        simpa [Nat.add_sub_cancel] using ((pk i₀).hasFDerivAt (x := z)).pow 2
      have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (pk i₁ y) ^ 2)
          ((2 * pk i₁ z) • pk i₁) z := by
        simpa [Nat.add_sub_cancel] using ((pk i₁).hasFDerivAt (x := z)).pow 2
      have hsub : HasFDerivAt u ((2 * pk i₀ z) • pk i₀ - (2 * pk i₁ z) • pk i₁) z := h0.sub h1
      rw [hsub.fderiv]
      simp only [sub_apply, smul_apply, smul_eq_mul]
      change (2 * z i₀) * v i₀ - (2 * z i₁) * v i₁ = _
      ring
    have h2 (j : Fin d) :
        (fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single j 1)) (EuclideanSpace.single j 1) =
          (if j = i₀ then 2 else 0) - (if j = i₁ then 2 else 0) := by
      have hdiff1 : DifferentiableAt ℝ (fderiv ℝ u) y :=
        ((hu_cd.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero).differentiableAt
      have hclm := fderiv_clm_apply hdiff1
        (differentiableAt_const (EuclideanSpace.single j (1 : ℝ)))
      have h1 : fderiv ℝ (fun z ↦ fderiv ℝ u z (EuclideanSpace.single j 1)) y
          (EuclideanSpace.single j 1) =
          (fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single j 1)) (EuclideanSpace.single j 1) := by
        have h_at := congrArg (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦
          f (EuclideanSpace.single j 1)) hclm
        simpa using h_at
      rw [← h1]
      have hfun : (fun z ↦ fderiv ℝ u z (EuclideanSpace.single j 1)) =
          fun z ↦ 2 * z i₀ * (EuclideanSpace.single j (1 : ℝ)) i₀ -
            2 * z i₁ * (EuclideanSpace.single j (1 : ℝ)) i₁ :=
        funext fun z ↦ hu_fd z (EuclideanSpace.single j 1)
      rw [hfun]
      have hd0 : HasFDerivAt
          (fun z : EuclideanSpace ℝ (Fin d) ↦ 2 * z i₀ * (EuclideanSpace.single j (1 : ℝ)) i₀)
          ((2 * (EuclideanSpace.single j (1 : ℝ)) i₀) • pk i₀) y := by
        have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦
            2 * z i₀ * (EuclideanSpace.single j (1 : ℝ)) i₀) =
            fun z ↦ (2 * (EuclideanSpace.single j (1 : ℝ)) i₀) * pk i₀ z :=
          funext fun z ↦ by change 2 * z i₀ * _ = _ * z i₀; ring
        rw [heq]
        exact ((pk i₀).hasFDerivAt (x := y)).const_mul _
      have hd1' : HasFDerivAt
          (fun z : EuclideanSpace ℝ (Fin d) ↦ 2 * z i₁ * (EuclideanSpace.single j (1 : ℝ)) i₁)
          ((2 * (EuclideanSpace.single j (1 : ℝ)) i₁) • pk i₁) y := by
        have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦
            2 * z i₁ * (EuclideanSpace.single j (1 : ℝ)) i₁) =
            fun z ↦ (2 * (EuclideanSpace.single j (1 : ℝ)) i₁) * pk i₁ z :=
          funext fun z ↦ by change 2 * z i₁ * _ = _ * z i₁; ring
        rw [heq]
        exact ((pk i₁).hasFDerivAt (x := y)).const_mul _
      have hsub2 : HasFDerivAt
          (fun z : EuclideanSpace ℝ (Fin d) ↦
            2 * z i₀ * (EuclideanSpace.single j (1 : ℝ)) i₀ -
              2 * z i₁ * (EuclideanSpace.single j (1 : ℝ)) i₁)
          ((2 * (EuclideanSpace.single j (1 : ℝ)) i₀) • pk i₀ -
            (2 * (EuclideanSpace.single j (1 : ℝ)) i₁) • pk i₁) y :=
        hd0.sub hd1'
      rw [hsub2.fderiv]
      simp only [sub_apply, smul_apply, smul_eq_mul]
      change (2 * (EuclideanSpace.single j (1 : ℝ)) i₀) * (EuclideanSpace.single j (1 : ℝ)) i₀ -
        (2 * (EuclideanSpace.single j (1 : ℝ)) i₁) * (EuclideanSpace.single j (1 : ℝ)) i₁ = _
      simp only [PiLp.single_apply]
      by_cases hji0 : j = i₀
      · subst hji0
        simp [hi₀_ne_i₁, hi₀_ne_i₁.symm]
      · by_cases hji1 : j = i₁
        · subst hji1
          simp [hi₀_ne_i₁, hi₀_ne_i₁.symm]
        · have h0 : i₀ ≠ j := Ne.symm hji0
          have h1' : i₁ ≠ j := Ne.symm hji1
          simp [hji0, hji1, h0, h1']
    simp only [ellipticGenerator_apply, ellipticGeneratorWithMatrix_apply, diffusionMatrix_apply,
      Matrix.one_apply]
    have hsum : (∑ i : Fin d, ∑ j : Fin d,
        (∑ k : Fin d, (if i = k then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0)) *
          (fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1)) =
        ∑ i : Fin d, ((if i = i₀ then (2 : ℝ) else 0) - (if i = i₁ then 2 else 0)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp [h2 i]
      · intro j _ hji
        have h0 :
            (∑ k : Fin d, (if i = k then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0)) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hik : i = k
          · subst hik
            simp only [↓reduceIte, one_mul, ite_eq_right_iff, one_ne_zero, imp_false]
            exact hji
          · simp [hik]
        rw [h0, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    change ⟪(0 : EuclideanSpace ℝ (Fin d)), gradient u y⟫_ℝ +
      (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
        (∑ k : Fin d, (if i = k then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0)) *
          (fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1)) = 0
    rw [inner_zero_left, zero_add, hsum, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    simp
  obtain ⟨_, hfk2⟩ := general_diffusion_dirichlet_feynman_kac hX hXc isOpen_ball isBounded_ball
    hx_mem hX0 hae_exit hint_exit hu_cd continuousOn_const hu_pde (fun _ _ ↦ rfl)
  have hux : u x = 1 / 4 := by
    simp only [u, x, PiLp.single_apply, hi₀_ne_i₁.symm, ↓reduceIte]
    norm_num
  have hfk_eq : (∫ ω, u (X (τ_val ω) ω) ∂P) = 1 / 4 := by
    simp only [intervalIntegral.integral_zero, integral_zero, sub_zero] at hfk2
    linarith [hfk2, hux]
  exact ⟨hX, hae_exit, hint_exit, hux, hfk_eq⟩

end BallExitAndWitness

end Papers.arxiv_2311_09456
