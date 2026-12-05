module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Bieganowski, Tomasz Cieślak, Jakub
   Siemianowski, "Time-zero limits of Kaden's spirals and 2D Euler", arXiv:2305.15356,
   https://arxiv.org/abs/2305.15356. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15356.SlitGreenTheorem

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Convective Momentum Flux Identity and Weak Steady 2D Euler Criterion

Boundary-flux identity for the convective weak pairing of steady irrotational solenoidal vortex
sheets across the horizontal half-line slit $\Sigma = \{(x_1, 0) : x_1 \ge 0\}$ and sufficient
conditions for weak steady-state 2D incompressible Euler solutions in
Bieganowski–Cieślak–Siemianowski (`arXiv:2305.15356`):

* `slit_convectiveWeakPairing_eq`, `slit_convectiveWeakPairing_tendsto_flux`: convective weak
  pairing $\int_{\mathbb{R}^2} \sum_{i,j=1}^2 v_i v_j \partial_i \phi_j\,dx$ as the $r \to 0^+$
  limit of the inner-circle momentum flux plus the slit momentum flux along $(r, \infty)$.
* `isWeakSteadyEuler_of_slitVortexSheet_of_norm_eq` and `isWeakSteadyEuler_of_slitVortexSheet`:
  any steady slit vortex sheet with continuous modulus $\|v^+\| = \|v^-\|$ (or tangential
  velocity continuity $v^+_1 = v^-_1$), vanishing normal trace $v^+_2 = 0$, and spherical $L^2$
  average decay $\int_{\partial B(0,r)} \|v\|^2\,dS \to 0$ as $r \to 0^+$ is a weak steady 2D
  Euler solution.

## Source correspondence

* Section 2, Lemma 2.1 (`\label{lemat}`, `\eqref{zlematu}`): `slit_convectiveWeakPairing_eq`,
  `slit_convectiveWeakPairing_tendsto_flux`.
* Section 2, Corollary 2.2 (`\label{Euler}`, `\eqref{cisnienie}`–`\eqref{vel_matching}`):
  `isWeakSteadyEuler_of_slitVortexSheet_of_norm_eq`, `isWeakSteadyEuler_of_slitVortexSheet`.

## Formalization notes

In Lemma 2.1 (`\label{lemat}`, `\eqref{zlematu}`), the slit boundary integral is stated with
$+\frac{1}{2}(\|v^+\|^2 - \|v^-\|^2)\phi_1 + \phi \cdot (v^+ - v^-) v_2^+$; integrating by parts
with outward normals $(0, -1)$ from $\{x_2 > 0\}$ and $(0, 1)$ from $\{x_2 < 0\}$ yields
`slitMomentumFlux` with $+\frac{1}{2}(\|v^+\|^2 - \|v^-\|^2)\phi_2 -
\langle \phi, v^+ - v^- \rangle v_2^+$ (see `SlitErrataCounterexample.lean` and `README.md`).
In Corollary 2.2 (`\label{Euler}`, `\eqref{cisnienie}`), the printed condition $v^+_1 = v^-_1$
is sharpened in the paper's Remark and proofs of Theorems 1.1–1.2 to pressure continuity
$\|v^+\| = \|v^-\|$ (`isWeakSteadyEuler_of_slitVortexSheet_of_norm_eq`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_15356

open Complex Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions Gradient InnerProductSpace Interval Real ENNReal

/-! ### Slit convective momentum flux identity -/

private def convectiveMomentumFluxTrace
    (vTrace : ℝ → EuclideanSpace ℝ (Fin 2))
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ⟪vTrace s, φ !₂[s, 0]⟫_ℝ • vTrace s - ((1 / 2 : ℝ) * ‖vTrace s‖ ^ 2) • φ !₂[s, 0]

private lemma exists_convectiveWeakPairing_bound
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hv_cont : ContinuousOn v halfLineSlitᶜ)
    (hv_loc : LocallyIntegrable (fun x ↦ ‖v x‖ ^ 2) volume)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), EuclideanSpace ℝ (Fin 2))) :
    ∃ C ≥ (0 : ℝ),
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ∑ i : Fin 2, ∑ j : Fin 2,
          v x i * v x j * fderiv ℝ (fun y ↦ φ y j) x (EuclideanSpace.single i 1)) volume ∧
      ∀ x : EuclideanSpace ℝ (Fin 2),
        |∑ i : Fin 2, ∑ j : Fin 2,
          v x i * v x j * fderiv ℝ (fun y ↦ φ y j) x (EuclideanSpace.single i 1)| ≤
          C * ‖v x‖ ^ 2 := by
  let K := tsupport (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
  have hK : IsCompact K := φ.hasCompactSupport.isCompact
  have hd_bound : ∀ i j : Fin 2, ∃ M ≥ (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin 2),
      |fderiv ℝ (fun y ↦ φ y j) x (EuclideanSpace.single i 1)| ≤ M := by
    intro i j
    have hc : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ φ y j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp φ.contDiff
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ (fun y ↦ φ y j) x (EuclideanSpace.single i 1)) :=
      (hc.continuous_fderiv (by simp)).clm_apply continuous_const
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun x ↦ ?_⟩
    by_cases hxK : x ∈ K
    · exact (hM x hxK).trans (le_max_left _ _)
    · have hxK' : x ∉ tsupport (fun y : EuclideanSpace ℝ (Fin 2) ↦ φ y j) := by
        intro hmem
        apply hxK
        exact tsupport_comp_subset (g := EuclideanSpace.proj (𝕜 := ℝ) j) (by simp) _ hmem
      rw [fderiv_eq_zero_of_notMem_tsupport hxK']
      simp
  obtain ⟨M00, hM00_nn, hM00⟩ := hd_bound 0 0
  obtain ⟨M01, hM01_nn, hM01⟩ := hd_bound 0 1
  obtain ⟨M10, hM10_nn, hM10⟩ := hd_bound 1 0
  obtain ⟨M11, hM11_nn, hM11⟩ := hd_bound 1 1
  let C : ℝ := M00 + M01 + M10 + M11
  have hC_nn : 0 ≤ C := by dsimp [C]; linarith
  have hpoint : ∀ x : EuclideanSpace ℝ (Fin 2),
      |∑ i : Fin 2, ∑ j : Fin 2,
        v x i * v x j * fderiv ℝ (fun y ↦ φ y j) x (EuclideanSpace.single i 1)| ≤
        C * ‖v x‖ ^ 2 := by
    intro x
    have hprod : ∀ a b : Fin 2, |v x a * v x b| ≤ ‖v x‖ ^ 2 := fun a b ↦ by
      rw [abs_mul, sq]
      exact mul_le_mul (abs_coord_le_norm _ a) (abs_coord_le_norm _ b)
        (abs_nonneg _) (norm_nonneg _)
    simp only [Fin.sum_univ_two]
    calc |v x 0 * v x 0 * fderiv ℝ (fun y ↦ φ y 0) x (EuclideanSpace.single 0 1) +
            v x 0 * v x 1 * fderiv ℝ (fun y ↦ φ y 1) x (EuclideanSpace.single 0 1) +
            (v x 1 * v x 0 * fderiv ℝ (fun y ↦ φ y 0) x (EuclideanSpace.single 1 1) +
              v x 1 * v x 1 * fderiv ℝ (fun y ↦ φ y 1) x (EuclideanSpace.single 1 1))|
        ≤ |v x 0 * v x 0 * fderiv ℝ (fun y ↦ φ y 0) x (EuclideanSpace.single 0 1)| +
            |v x 0 * v x 1 * fderiv ℝ (fun y ↦ φ y 1) x (EuclideanSpace.single 0 1)| +
            (|v x 1 * v x 0 * fderiv ℝ (fun y ↦ φ y 0) x (EuclideanSpace.single 1 1)| +
              |v x 1 * v x 1 * fderiv ℝ (fun y ↦ φ y 1) x (EuclideanSpace.single 1 1)|) := by
          linarith [abs_add_le
            (v x 0 * v x 0 * fderiv ℝ (fun y ↦ φ y 0) x (EuclideanSpace.single 0 1) +
              v x 0 * v x 1 * fderiv ℝ (fun y ↦ φ y 1) x (EuclideanSpace.single 0 1))
            (v x 1 * v x 0 * fderiv ℝ (fun y ↦ φ y 0) x (EuclideanSpace.single 1 1) +
              v x 1 * v x 1 * fderiv ℝ (fun y ↦ φ y 1) x (EuclideanSpace.single 1 1)),
            abs_add_le (v x 0 * v x 0 * fderiv ℝ (fun y ↦ φ y 0) x (EuclideanSpace.single 0 1))
              (v x 0 * v x 1 * fderiv ℝ (fun y ↦ φ y 1) x (EuclideanSpace.single 0 1)),
            abs_add_le (v x 1 * v x 0 * fderiv ℝ (fun y ↦ φ y 0) x (EuclideanSpace.single 1 1))
              (v x 1 * v x 1 * fderiv ℝ (fun y ↦ φ y 1) x (EuclideanSpace.single 1 1))]
      _ ≤ ‖v x‖ ^ 2 * M00 + ‖v x‖ ^ 2 * M01 + (‖v x‖ ^ 2 * M10 + ‖v x‖ ^ 2 * M11) := by
          rw [abs_mul (v x 0 * v x 0), abs_mul (v x 0 * v x 1),
            abs_mul (v x 1 * v x 0), abs_mul (v x 1 * v x 1)]
          refine add_le_add (add_le_add
            (mul_le_mul (hprod 0 0) (hM00 x) (abs_nonneg _) (sq_nonneg _))
            (mul_le_mul (hprod 0 1) (hM01 x) (abs_nonneg _) (sq_nonneg _)))
            (add_le_add
            (mul_le_mul (hprod 1 0) (hM10 x) (abs_nonneg _) (sq_nonneg _))
            (mul_le_mul (hprod 1 1) (hM11 x) (abs_nonneg _) (sq_nonneg _)))
      _ = C * ‖v x‖ ^ 2 := by dsimp [C]; ring
  have hsupp : Function.support (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ∑ i : Fin 2, ∑ j : Fin 2,
        v x i * v x j * fderiv ℝ (fun y ↦ φ y j) x (EuclideanSpace.single i 1)) ⊆ K := by
    intro x hx
    by_contra hxK
    apply hx
    have hfd := fderiv_eq_zero_of_notMem_tsupport
      (f := (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) hxK
    simp [fderiv_coord_apply (φ.contDiff.differentiable (by simp) x), hfd]
  refine ⟨C, hC_nn, ?_, hpoint⟩
  rw [← integrableOn_iff_integrable_of_support_subset hsupp]
  have hv_aesm : AEStronglyMeasurable v (volume.restrict K) :=
    (aestronglyMeasurable_of_continuousOn_halfLineSlit_compl hv_cont).mono_measure
      Measure.restrict_le_self
  have haesm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ∑ i : Fin 2, ∑ j : Fin 2,
        v x i * v x j * fderiv ℝ (fun y ↦ φ y j) x (EuclideanSpace.single i 1))
      (volume.restrict K) := by
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_
    have hvi : AEStronglyMeasurable (fun x ↦ v x i) (volume.restrict K) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hv_aesm
    have hvj : AEStronglyMeasurable (fun x ↦ v x j) (volume.restrict K) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable hv_aesm
    have hc : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ φ y j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp φ.contDiff
    have hfd : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ (fun y ↦ φ y j) x (EuclideanSpace.single i 1)) :=
      (hc.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hvi.mul hvj).mul hfd.aestronglyMeasurable
  exact ((hv_loc.integrableOn_isCompact hK).const_mul C).mono' haesm
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hpoint x)

/-- For a steady irrotational solenoidal vortex sheet `v` across the non-negative horizontal
half-line $\Sigma = \{(x_1, 0) : x_1 \ge 0\}$ with two-sided limits `vPlus`, `vMinus` satisfying
normal velocity matching $v^+_2 = v^-_2$ and local $L^2$ origin decay
$\int_{B(0,r)} \|v\|^2\,dx \to 0$, and any divergence-free test field
$\phi \in \mathcal{D}(\mathbb{R}^2, \mathbb{R}^2)$, the convective weak pairing
$\int_{\mathbb{R}^2} \sum_{i,j=1}^2 v_i v_j \partial_i \phi_j\,dx$ equals the $r \to 0^+$ limit of
the inner-circle momentum flux around $\partial B(0, r)$ plus the slit momentum flux along
$(r, \infty) \times \{0\}$. -/
theorem slit_convectiveWeakPairing_eq
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {vPlus vMinus : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hsheet : SlitVortexSheet v vPlus vMinus)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), EuclideanSpace ℝ (Fin 2)))
    (hdiv : ∀ x, TauCeti.PDE.pointwiseDiv
      (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x = 0) :
    Tendsto (fun r : ℝ ↦
        circleMomentumFlux v (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) r +
          ∫ s in Ioi r,
            ((1 / 2) * (‖vPlus s‖ ^ 2 - ‖vMinus s‖ ^ 2) *
                (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) !₂[s, 0] 1 -
              ⟪(φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) !₂[s, 0],
                vPlus s - vMinus s⟫_ℝ * vPlus s 1))
      (𝓝[>] 0) (𝓝 (convectiveWeakPairing v φ)) := by
  obtain ⟨hv_smooth, hv_dc, hv_upper, hv_lower, hv_match, hv_loc, hv_ball⟩ :=
    (slitVortexSheet_iff _ _ _).mp hsheet
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_ball (0 : EuclideanSpace ℝ (Fin 2))).mp
    φ.hasCompactSupport.isCompact.isBounded
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := by positivity
  have htsupp_R : tsupport (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ⊆
      Metric.ball 0 R :=
    hR₀.trans (Metric.ball_subset_ball (le_max_left _ _))
  obtain ⟨C, hC_nn, hint_conv, hbound_conv⟩ :=
    exists_convectiveWeakPairing_bound hv_smooth.continuousOn hv_loc φ
  let I_conv : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    ∑ i : Fin 2, ∑ j : Fin 2,
      v x i * v x j * fderiv ℝ (fun y ↦ φ y j) x (EuclideanSpace.single i 1)
  have hI_zero_outside : ∀ x, R ≤ ‖x‖ → I_conv x = 0 := by
    intro x hxR
    have hx_not : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := by
      intro hx
      have hb := htsupp_R hx
      rw [Metric.mem_ball, dist_zero_right] at hb
      linarith
    have hfd := fderiv_eq_zero_of_notMem_tsupport
      (f := (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) hx_not
    simp [I_conv, fderiv_coord_apply (φ.contDiff.differentiable (by simp) x), hfd]
  have h_ball_conv : Tendsto (fun r : ℝ ↦ ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
      I_conv x) (𝓝[>] 0) (𝓝 0) := by
    have hdom_lim : Tendsto (fun r : ℝ ↦
        C * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, ‖v x‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h := hv_ball.const_mul C
      rwa [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by
        have h := hdom_lim.neg
        rwa [neg_zero] at h) hdom_lim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r _
      have hv_ball_int : IntegrableOn (fun x ↦ ‖v x‖ ^ 2)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) :=
        (hv_loc.integrableOn_isCompact (isCompact_closedBall 0 r)).mono_set
          Metric.ball_subset_closedBall
      rw [← setIntegral_congr_set (ball_ae_eq_closedBall_euc 0 r), ← integral_const_mul,
        ← integral_neg]
      refine setIntegral_mono_on (hv_ball_int.const_mul C).neg
        hint_conv.integrableOn measurableSet_ball fun x _ ↦ ?_
      exact neg_le_of_abs_le (hbound_conv x)
    · filter_upwards [self_mem_nhdsWithin] with r _
      have hv_ball_int : IntegrableOn (fun x ↦ ‖v x‖ ^ 2)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) :=
        (hv_loc.integrableOn_isCompact (isCompact_closedBall 0 r)).mono_set
          Metric.ball_subset_closedBall
      rw [← setIntegral_congr_set (ball_ae_eq_closedBall_euc 0 r), ← integral_const_mul]
      refine setIntegral_mono_on hint_conv.integrableOn
        (hv_ball_int.const_mul C) measurableSet_ball fun x _ ↦ ?_
      exact le_of_abs_le (hbound_conv x)
  have h_annulus_tendsto : Tendsto (fun r : ℝ ↦
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ Metric.closedBall 0 r, I_conv x)
      (𝓝[>] 0) (𝓝 (convectiveWeakPairing v φ)) := by
    have hconv_eq : convectiveWeakPairing v φ =
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, I_conv x := by
      rw [convectiveWeakPairing_def]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hx
      exact hI_zero_outside x hx
    rw [hconv_eq]
    have hlim : Tendsto (fun r : ℝ ↦
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, I_conv x) -
          ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, I_conv x)
        (𝓝[>] 0) (𝓝 (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, I_conv x)) := by
      simpa using tendsto_const_nhds.sub h_ball_conv
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hR_pos] with r hr
    rw [← setIntegral_sdiff measurableSet_closedBall hint_conv.integrableOn
      (Metric.closedBall_subset_ball hr.2)]
  refine h_annulus_tendsto.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR_pos] with r hr
  let F := convectiveMomentumFluxField v φ
  let FPlus := convectiveMomentumFluxTrace vPlus φ
  let FMinus := convectiveMomentumFluxTrace vMinus φ
  have hF_upper : ContinuousOn (upperSlitExt F FPlus) {x | 0 < x 0 ∧ 0 ≤ x 1} := by
    have heq : EqOn (upperSlitExt F FPlus)
        (convectiveMomentumFluxField (upperSlitExt v vPlus) φ) {x | 0 < x 0 ∧ 0 ≤ x 1} := by
      intro x _
      by_cases hx1 : x 1 = 0
      · have hxeq : x = !₂[x 0, 0] := euclideanFinTwo_ext rfl hx1
        rw [hxeq]
        simp [upperSlitExt_of_zero, FPlus, convectiveMomentumFluxTrace,
          convectiveMomentumFluxField_def]
      · simp [upperSlitExt_of_ne hx1, F, convectiveMomentumFluxField_def]
    refine ContinuousOn.congr ?_ heq
    have hφc : ContinuousOn (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        {x | 0 < x 0 ∧ 0 ≤ x 1} := φ.continuous.continuousOn
    have heq_f : convectiveMomentumFluxField (upperSlitExt v vPlus) φ =
        fun x ↦ ⟪upperSlitExt v vPlus x, φ x⟫_ℝ • upperSlitExt v vPlus x -
          ((1 / 2 : ℝ) * ‖upperSlitExt v vPlus x‖ ^ 2) • φ x :=
      funext fun x ↦ convectiveMomentumFluxField_def _ _ x
    rw [heq_f]
    exact ((hv_upper.inner (𝕜 := ℝ) hφc).smul hv_upper).sub
      (((continuousOn_const (c := (1 / 2 : ℝ))).mul (hv_upper.norm.pow 2)).smul hφc)
  have hF_lower : ContinuousOn (lowerSlitExt F FMinus) {x | 0 < x 0 ∧ x 1 ≤ 0} := by
    have heq : EqOn (lowerSlitExt F FMinus)
        (convectiveMomentumFluxField (lowerSlitExt v vMinus) φ) {x | 0 < x 0 ∧ x 1 ≤ 0} := by
      intro x _
      by_cases hx1 : x 1 = 0
      · have hxeq : x = !₂[x 0, 0] := euclideanFinTwo_ext rfl hx1
        rw [hxeq]
        simp [lowerSlitExt_of_zero, FMinus, convectiveMomentumFluxTrace,
          convectiveMomentumFluxField_def]
      · simp [lowerSlitExt_of_ne hx1, F, convectiveMomentumFluxField_def]
    refine ContinuousOn.congr ?_ heq
    have hφc : ContinuousOn (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        {x | 0 < x 0 ∧ x 1 ≤ 0} := φ.continuous.continuousOn
    have heq_f : convectiveMomentumFluxField (lowerSlitExt v vMinus) φ =
        fun x ↦ ⟪lowerSlitExt v vMinus x, φ x⟫_ℝ • lowerSlitExt v vMinus x -
          ((1 / 2 : ℝ) * ‖lowerSlitExt v vMinus x‖ ^ 2) • φ x :=
      funext fun x ↦ convectiveMomentumFluxField_def _ _ x
    rw [heq_f]
    exact ((hv_lower.inner (𝕜 := ℝ) hφc).smul hv_lower).sub
      (((continuousOn_const (c := (1 / 2 : ℝ))).mul (hv_lower.norm.pow 2)).smul hφc)
  have hF_supp : ∀ x, R ≤ ‖x‖ → F x = 0 := by
    intro x hxR
    have hx_not : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := by
      intro hx
      have hb := htsupp_R hx
      rw [Metric.mem_ball, dist_zero_right] at hb
      linarith
    simp [F, convectiveMomentumFluxField_def, image_eq_zero_of_notMem_tsupport hx_not]
  have hF_slit_supp : ∀ s ≥ R, FPlus s = 0 ∧ FMinus s = 0 := by
    intro s hsR
    have hx_not : (!₂[s, 0] : EuclideanSpace ℝ (Fin 2)) ∉
        tsupport (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := by
      intro hx
      have hb := htsupp_R hx
      rw [Metric.mem_ball, dist_zero_right, norm_finTwo_fst,
        abs_of_nonneg (hR_pos.le.trans hsR)] at hb
      linarith
    simp [FPlus, FMinus, convectiveMomentumFluxTrace, image_eq_zero_of_notMem_tsupport hx_not]
  have hae_div : (TauCeti.PDE.pointwiseDiv F) =ᵐ[volume.restrict
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ Metric.closedBall 0 r)] I_conv := by
    rw [Filter.EventuallyEq, ae_restrict_iff' (measurableSet_ball.diff measurableSet_closedBall)]
    filter_upwards [ae_mem_halfLineSlit_compl] with x hx _
    exact pointwiseDiv_convectiveMomentumFluxField hv_smooth φ hdiv hx
      (hv_dc x hx).1 (hv_dc x hx).2
  have hF_div_int : IntegrableOn (TauCeti.PDE.pointwiseDiv F)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ Metric.closedBall 0 r) :=
    hint_conv.integrableOn.congr hae_div.symm
  rw [MeasureTheory.integral_congr_ae hae_div.symm,
    integral_annulus_pointwiseDiv_eq hr.1 hr.2
      (contDiffOn_convectiveMomentumFluxField hv_smooth φ)
      hF_upper hF_lower hF_supp hF_slit_supp hF_div_int,
    ← sub_neg_eq_add]
  congr 1
  · rw [circleMomentumFlux_def]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [F]
    rw [convectiveMomentumFluxField_def, inner_sub_left, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, RCLike.conj_to_real,
      real_inner_comm (φ _) (-ofComplex (circleMap 0 1 θ))]
    ring
  · rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs_pos : 0 < s := hr.1.trans (mem_Ioi.mp hs)
    have hmatch_s : vMinus s 1 = vPlus s 1 := (hv_match s hs_pos).symm
    dsimp only [FPlus, FMinus, convectiveMomentumFluxTrace]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hmatch_s, inner_sub_right,
      real_inner_comm (vPlus s), real_inner_comm (vMinus s)]
    ring

/-- Equivalent formulation of `slit_convectiveWeakPairing_eq` written in terms of
`circleMomentumFlux` and `slitMomentumFlux`. -/
theorem slit_convectiveWeakPairing_tendsto_flux
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {vPlus vMinus : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hsheet : SlitVortexSheet v vPlus vMinus)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), EuclideanSpace ℝ (Fin 2)))
    (hdiv : ∀ x, TauCeti.PDE.pointwiseDiv
      (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x = 0) :
    Tendsto (fun r : ℝ ↦
        circleMomentumFlux v (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) r +
          slitMomentumFlux vPlus vMinus
            (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) r)
      (𝓝[>] 0) (𝓝 (convectiveWeakPairing v φ)) := by
  simpa only [slitMomentumFlux_def] using slit_convectiveWeakPairing_eq hsheet φ hdiv

/-! ### Sufficient condition for weak steady 2D Euler solutions -/

/-- For any steady slit vortex sheet `v` satisfying spherical $L^2$ average decay
$\int_0^{2\pi} r \|v(r e^{i\theta})\|^2\,d\theta \to 0$ as $r \to 0^+$, the circular momentum
flux `circleMomentumFlux v φ r` vanishes as $r \to 0^+$ for every test vector field
$\phi \in \mathcal{D}(\mathbb{R}^2, \mathbb{R}^2)$. -/
theorem tendsto_circleMomentumFlux_zero_of_decay
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {vPlus vMinus : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hsheet : SlitVortexSheet v vPlus vMinus)
    (hdecay : Tendsto (fun r : ℝ ↦
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          r * ‖v (ofComplex (circleMap 0 r θ))‖ ^ 2)
      (𝓝[>] 0) (𝓝 0))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), EuclideanSpace ℝ (Fin 2))) :
    Tendsto (fun r : ℝ ↦
        circleMomentumFlux v (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) r)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, hM⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  let M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  have hpt_bound : ∀ (r : ℝ) (_ : 0 < r) (θ : ℝ),
      |let e := ofComplex (circleMap 0 1 θ)
       let x := ofComplex (circleMap 0 r θ)
       (⟪v x, -e⟫_ℝ * ⟪v x, (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x⟫_ℝ -
         (1 / 2) * ‖v x‖ ^ 2 *
           ⟪-e, (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x⟫_ℝ) * r| ≤
        ((3 / 2 : ℝ) * M₀) * (r * ‖v (ofComplex (circleMap 0 r θ))‖ ^ 2) := by
    intro r hr θ
    dsimp only
    set e := ofComplex (circleMap 0 1 θ)
    set x := ofComplex (circleMap 0 r θ)
    have he_norm : ‖-e‖ = 1 := by
      rw [norm_neg]
      dsimp [e]
      rw [norm_ofComplex, norm_circleMap_zero, abs_one]
    have hφ_le : ‖(φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x‖ ≤ M₀ :=
      (hM x).trans (le_max_left _ _)
    have ht1 : |⟪v x, -e⟫_ℝ *
        ⟪v x, (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x⟫_ℝ| ≤
        M₀ * ‖v x‖ ^ 2 := by
      rw [abs_mul]
      have h1 : |⟪v x, -e⟫_ℝ| ≤ ‖v x‖ := by
        simpa [he_norm] using abs_real_inner_le_norm (v x) (-e)
      have h2 : |⟪v x, (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x⟫_ℝ| ≤
          ‖v x‖ * M₀ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left hφ_le (norm_nonneg _))
      calc |⟪v x, -e⟫_ℝ| *
              |⟪v x, (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x⟫_ℝ|
          ≤ ‖v x‖ * (‖v x‖ * M₀) :=
            mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
        _ = M₀ * ‖v x‖ ^ 2 := by ring
    have ht2 : |(1 / 2 : ℝ) * ‖v x‖ ^ 2 *
        ⟪-e, (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x⟫_ℝ| ≤
        ((1 / 2 : ℝ) * M₀) * ‖v x‖ ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_nonneg (sq_nonneg _)]
      have h3 : |⟪-e, (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x⟫_ℝ| ≤ M₀ := by
        simpa [he_norm] using (abs_real_inner_le_norm (-e)
          ((φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x)).trans
          (mul_le_mul_of_nonneg_left hφ_le (by simp [he_norm]))
      calc (1 / 2 : ℝ) * ‖v x‖ ^ 2 *
              |⟪-e, (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x⟫_ℝ|
          ≤ (1 / 2 : ℝ) * ‖v x‖ ^ 2 * M₀ :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = ((1 / 2 : ℝ) * M₀) * ‖v x‖ ^ 2 := by ring
    rw [abs_mul, abs_of_pos hr]
    have hsub := abs_sub
      (⟪v x, -e⟫_ℝ * ⟪v x, (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x⟫_ℝ)
      ((1 / 2 : ℝ) * ‖v x‖ ^ 2 *
        ⟪-e, (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x⟫_ℝ)
    have htot : |⟪v x, -e⟫_ℝ *
        ⟪v x, (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x⟫_ℝ -
        (1 / 2) * ‖v x‖ ^ 2 *
          ⟪-e, (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x⟫_ℝ| ≤
        ((3 / 2 : ℝ) * M₀) * ‖v x‖ ^ 2 := by
      linarith
    calc |⟪v x, -e⟫_ℝ *
            ⟪v x, (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x⟫_ℝ -
            (1 / 2) * ‖v x‖ ^ 2 *
              ⟪-e, (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x⟫_ℝ| * r
        ≤ (((3 / 2 : ℝ) * M₀) * ‖v x‖ ^ 2) * r :=
          mul_le_mul_of_nonneg_right htot hr.le
      _ = ((3 / 2 : ℝ) * M₀) * (r * ‖v x‖ ^ 2) := by ring
  have hint_circ : ∀ {r : ℝ}, 0 < r →
      IntervalIntegrable (fun θ ↦
        let e := ofComplex (circleMap 0 1 θ)
        let x := ofComplex (circleMap 0 r θ)
        (⟪v x, -e⟫_ℝ * ⟪v x, (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x⟫_ℝ -
          (1 / 2) * ‖v x‖ ^ 2 *
            ⟪-e, (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x⟫_ℝ) * r)
        volume 0 (2 * Real.pi) := by
    intro r hr
    obtain ⟨B, hB_nn, haesm_v, hbound_v, _, _⟩ := integrableOn_circle_v_and_norm_sq hsheet hr
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    have he_cont : Continuous (fun θ ↦ ofComplex (circleMap 0 1 θ)) := by
      have h : (fun θ ↦ ofComplex (circleMap 0 1 θ)) = fun θ ↦ polarPoint (1, θ) :=
        funext fun θ ↦ (polarPoint_def (1, θ)).symm
      rw [h]; exact contDiff_polarPoint.continuous.comp (continuous_const.prodMk continuous_id)
    have hx_cont : Continuous (fun θ ↦ ofComplex (circleMap 0 r θ)) := by
      have h : (fun θ ↦ ofComplex (circleMap 0 r θ)) = fun θ ↦ polarPoint (r, θ) :=
        funext fun θ ↦ (polarPoint_def (r, θ)).symm
      rw [h]; exact contDiff_polarPoint.continuous.comp (continuous_const.prodMk continuous_id)
    have haesm : AEStronglyMeasurable (fun θ ↦
        let e := ofComplex (circleMap 0 1 θ)
        let x := ofComplex (circleMap 0 r θ)
        (⟪v x, -e⟫_ℝ * ⟪v x, (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x⟫_ℝ -
          (1 / 2) * ‖v x‖ ^ 2 *
            ⟪-e, (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x⟫_ℝ) * r)
        (volume.restrict (Ioc 0 (2 * Real.pi))) := by
      have hφx : Continuous (fun θ ↦
          (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
            (ofComplex (circleMap 0 r θ))) := φ.continuous.comp hx_cont
      exact (((continuous_inner.comp_aestronglyMeasurable
          (haesm_v.prodMk he_cont.neg.aestronglyMeasurable)).mul
        (continuous_inner.comp_aestronglyMeasurable
          (haesm_v.prodMk hφx.aestronglyMeasurable))).sub
        (((haesm_v.norm.pow 2).const_mul (1 / 2 : ℝ)).mul
          (continuous_inner.comp_aestronglyMeasurable
            (he_cont.neg.aestronglyMeasurable.prodMk hφx.aestronglyMeasurable)))).mul_const r
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne)
      (C := ((3 / 2 : ℝ) * M₀) * (r * B ^ 2))).mono' haesm ?_
    filter_upwards [hbound_v] with θ hθ
    rw [Real.norm_eq_abs]
    refine (hpt_bound r hr θ).trans ?_
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        (sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hB_nn])) hr.le)
      (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (hdecay.const_mul ((3 / 2 : ℝ) * M₀)).neg)
    (by simpa using hdecay.const_mul ((3 / 2 : ℝ) * M₀)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    obtain ⟨_, _, _, _, hint2, _⟩ := integrableOn_circle_v_and_norm_sq hsheet hr
    simp only [circleMomentumFlux_def, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on (by positivity)
      (hint2.const_mul _).neg (hint_circ hr) fun θ _ ↦ ?_
    exact neg_le_of_abs_le (hpt_bound r hr θ)
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    obtain ⟨_, _, _, _, hint2, _⟩ := integrableOn_circle_v_and_norm_sq hsheet hr
    simp only [circleMomentumFlux_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by positivity)
      (hint_circ hr) (hint2.const_mul _) fun θ _ ↦ ?_
    exact le_of_abs_le (hpt_bound r hr θ)

/-- A steady slit vortex sheet `v` across $\Sigma = \{(x_1, 0) : x_1 \ge 0\}$ satisfying
continuous velocity modulus $\|v^+(s)\| = \|v^-(s)\|$ (equivalently, no jump in Bernoulli
pressure across $\Sigma$), spherical $L^2$ average decay
$\int_{\partial B(0,r)} \|v\|^2\,dS \to 0$ as $r \to 0^+$, and vanishing normal trace
$v^+_2(s) = 0$ for all $s > 0$ is a weak solution of the steady 2D incompressible Euler
equations. -/
theorem isWeakSteadyEuler_of_slitVortexSheet_of_norm_eq
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {vPlus vMinus : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hsheet : SlitVortexSheet v vPlus vMinus)
    (hnorm : ∀ s > 0, ‖vPlus s‖ = ‖vMinus s‖)
    (hdecay : Tendsto (fun r : ℝ ↦
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          r * ‖v (ofComplex (circleMap 0 r θ))‖ ^ 2)
      (𝓝[>] 0) (𝓝 0))
    (hmatch : ∀ s > 0, vPlus s 1 = 0) :
    IsWeakSteadyEuler v := by
  obtain ⟨hv_smooth, hv_dc, hv_upper, hv_lower, hv_norm_match, hv_loc, hv_ball⟩ :=
    (slitVortexSheet_iff _ _ _).mp hsheet
  rw [isWeakSteadyEuler_iff]
  refine ⟨hv_loc, ?_, ?_⟩
  · -- Part 1: Convective weak pairing vanishes for every divergence-free test vector field
    intro φ hdiv
    have hlim := slit_convectiveWeakPairing_eq hsheet φ hdiv
    have hlim_circ : Tendsto (fun r : ℝ ↦
        circleMomentumFlux v (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) r)
        (𝓝[>] 0) (𝓝 (convectiveWeakPairing v φ)) := by
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have hslit0 : (∫ s in Ioi r,
          ((1 / 2) * (‖vPlus s‖ ^ 2 - ‖vMinus s‖ ^ 2) *
              (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) !₂[s, 0] 1 -
            ⟪(φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) !₂[s, 0],
              vPlus s - vMinus s⟫_ℝ * vPlus s 1)) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        have hs_pos : 0 < s := hr.trans (mem_Ioi.mp hs)
        simp [hnorm s hs_pos, hmatch s hs_pos]
      rw [hslit0, add_zero]
    exact tendsto_nhds_unique hlim_circ (tendsto_circleMomentumFlux_zero_of_decay hsheet hdecay φ)
  · -- Part 2: Weak incompressibility ∫ ⟪v x, ∇ ψ x⟫ = 0
    intro ψ
    obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_ball (0 : EuclideanSpace ℝ (Fin 2))).mp
      ψ.hasCompactSupport.isCompact.isBounded
    let R : ℝ := max R₀ 1
    have hR_pos : 0 < R := by positivity
    have htsupp_R : tsupport (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ Metric.ball 0 R :=
      hR₀.trans (Metric.ball_subset_ball (le_max_left _ _))
    let I_inc : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ ⟪v x, ∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ
    have hI_zero_outside : ∀ x, R ≤ ‖x‖ → I_inc x = 0 := by
      intro x hxR
      have hx_not : x ∉ tsupport (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) := by
        intro hx
        have hb := htsupp_R hx
        rw [Metric.mem_ball, dist_zero_right] at hb
        linarith
      have hfd := fderiv_eq_zero_of_notMem_tsupport hx_not
      simp [I_inc, gradient, hfd]
    have hgrad_cont : Continuous (∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)) := by
      have heq : ∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) =
          fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
            (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x) := rfl
      rw [heq]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp
        (ψ.contDiff.continuous_fderiv (by simp))
    have hgrad_cs : HasCompactSupport (∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)) := by
      have hsub : Function.support (∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)) ⊆
          tsupport (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) := by
        intro x hx
        by_contra hxnot
        apply hx
        have hfd := fderiv_eq_zero_of_notMem_tsupport hxnot
        simp [gradient, hfd]
      exact HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport hsub
    obtain ⟨M_g0, hM_g0⟩ := hgrad_cs.exists_bound_of_continuous hgrad_cont
    let M_g : ℝ := max M_g0 0
    have hM_g_nn : 0 ≤ M_g := le_max_right _ _
    have hI_bound : ∀ x, |I_inc x| ≤ M_g * (‖v x‖ ^ 2 + 1) := by
      intro x
      dsimp only [I_inc]
      have h1 : |⟪v x, ∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ| ≤ ‖v x‖ * M_g :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left ((hM_g0 x).trans (le_max_left _ _)) (norm_nonneg _))
      have h2 : ‖v x‖ ≤ ‖v x‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖v x‖ - 1)]
      calc |⟪v x, ∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ|
          ≤ ‖v x‖ * M_g := h1
        _ ≤ (‖v x‖ ^ 2 + 1) * M_g := mul_le_mul_of_nonneg_right h2 hM_g_nn
        _ = M_g * (‖v x‖ ^ 2 + 1) := by ring
    have hint_inc : Integrable I_inc volume := by
      let K := tsupport (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
      have hK : IsCompact K := ψ.hasCompactSupport
      have hsupp : Function.support I_inc ⊆ K := by
        intro x hx
        by_contra hxK
        apply hx
        have hfd := fderiv_eq_zero_of_notMem_tsupport hxK
        simp [I_inc, gradient, hfd]
      rw [← integrableOn_iff_integrable_of_support_subset hsupp]
      have hv_aesm : AEStronglyMeasurable v (volume.restrict K) :=
        (aestronglyMeasurable_of_continuousOn_halfLineSlit_compl
          hv_smooth.continuousOn).mono_measure Measure.restrict_le_self
      have haesm : AEStronglyMeasurable I_inc (volume.restrict K) :=
        continuous_inner.comp_aestronglyMeasurable
          (hv_aesm.prodMk hgrad_cont.aestronglyMeasurable)
      have hdom : IntegrableOn (fun x ↦ M_g * (‖v x‖ ^ 2 + 1)) K :=
        ((hv_loc.integrableOn_isCompact hK).add
          (integrableOn_const (hs := hK.measure_lt_top.ne))).const_mul M_g
      exact hdom.mono' haesm (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact hI_bound x)
    have hball_one : Tendsto (fun r : ℝ ↦
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, (1 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have heq : ∀ r ∈ Ioo (0 : ℝ) 1,
          (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, (1 : ℝ)) =
            ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
              (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r).indicator (fun _ ↦ (1 : ℝ)) x := by
        intro r hr
        rw [setIntegral_indicator measurableSet_ball,
          inter_eq_self_of_subset_right (Metric.ball_subset_ball hr.2.le)]
      have hdom : Tendsto (fun r : ℝ ↦
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
            (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r).indicator (fun _ ↦ (1 : ℝ)) x)
          (𝓝[>] 0) (𝓝 (∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, (0 : ℝ))) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (Eventually.of_forall fun r ↦
            (aestronglyMeasurable_const).indicator measurableSet_ball)
          (Eventually.of_forall fun r ↦ Eventually.of_forall fun x ↦ by
            rw [norm_indicator_eq_indicator_norm]
            by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r <;> simp [hx])
          (integrableOn_const (hs := measure_ball_lt_top.ne)) ?_
        rw [ae_restrict_iff' measurableSet_ball]
        filter_upwards [compl_mem_ae_iff.mpr
          (measure_singleton (0 : EuclideanSpace ℝ (Fin 2)))] with x hx0 _
        simp only [mem_compl_iff, mem_singleton_iff] at hx0
        have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hnorm_pos] with r hr
        have hnot : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
          rw [Metric.mem_ball, dist_zero_right, not_lt]
          exact hr.2.le
        simp [hnot]
      simp only [integral_zero] at hdom
      exact hdom.congr' (by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr; exact (heq r hr).symm)
    have h_ball_inc : Tendsto (fun r : ℝ ↦
        ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, I_inc x) (𝓝[>] 0) (𝓝 0) := by
      have hdom_lim : Tendsto (fun r : ℝ ↦
          M_g * ((∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, ‖v x‖ ^ 2) +
            ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, (1 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
        have h := (hv_ball.add hball_one).const_mul M_g
        rwa [add_zero, mul_zero] at h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by
          have h := hdom_lim.neg
          rwa [neg_zero] at h) hdom_lim ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with r _
        have hv_ball_int : IntegrableOn (fun x ↦ ‖v x‖ ^ 2)
            (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) :=
          (hv_loc.integrableOn_isCompact (isCompact_closedBall 0 r)).mono_set
            Metric.ball_subset_closedBall
        rw [← setIntegral_congr_set (ball_ae_eq_closedBall_euc 0 r),
          ← integral_add hv_ball_int
            (integrableOn_const (hs := measure_ball_lt_top.ne)),
          ← integral_const_mul, ← integral_neg]
        refine setIntegral_mono_on ((hv_ball_int.add
          (integrableOn_const (hs := measure_ball_lt_top.ne))).const_mul M_g).neg
          hint_inc.integrableOn measurableSet_ball fun x _ ↦ ?_
        exact neg_le_of_abs_le (hI_bound x)
      · filter_upwards [self_mem_nhdsWithin] with r _
        have hv_ball_int : IntegrableOn (fun x ↦ ‖v x‖ ^ 2)
            (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) :=
          (hv_loc.integrableOn_isCompact (isCompact_closedBall 0 r)).mono_set
            Metric.ball_subset_closedBall
        rw [← setIntegral_congr_set (ball_ae_eq_closedBall_euc 0 r),
          ← integral_add hv_ball_int
            (integrableOn_const (hs := measure_ball_lt_top.ne)),
          ← integral_const_mul]
        refine setIntegral_mono_on hint_inc.integrableOn
          ((hv_ball_int.add
            (integrableOn_const (hs := measure_ball_lt_top.ne))).const_mul M_g)
          measurableSet_ball fun x _ ↦ ?_
        exact (le_abs_self _).trans (hI_bound x)
    have h_annulus_tendsto : Tendsto (fun r : ℝ ↦
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ Metric.closedBall 0 r, I_inc x)
        (𝓝[>] 0) (𝓝 (∫ x, I_inc x)) := by
      have heq : (∫ x, I_inc x) = ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, I_inc x := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hx
        exact hI_zero_outside x hx
      rw [heq]
      have hlim : Tendsto (fun r : ℝ ↦
          (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, I_inc x) -
            ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, I_inc x)
          (𝓝[>] 0) (𝓝 (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, I_inc x)) := by
        simpa using tendsto_const_nhds.sub h_ball_inc
      refine hlim.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hR_pos] with r hr
      rw [← setIntegral_sdiff measurableSet_closedBall hint_inc.integrableOn
        (Metric.closedBall_subset_ball hr.2)]
    obtain ⟨M_ψ0, hM_ψ0⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
    let M_ψ : ℝ := max M_ψ0 0
    have hM_ψ_bound : ∀ x, |ψ x| ≤ M_ψ := fun x ↦ (hM_ψ0 x).trans (le_max_left _ _)
    have h_annulus_zero : Tendsto (fun r : ℝ ↦
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ Metric.closedBall 0 r, I_inc x)
        (𝓝[>] 0) (𝓝 0) := by
      have hdom_lim : Tendsto (fun r : ℝ ↦
          M_ψ * ((∫ θ in (0 : ℝ)..(2 * Real.pi),
            r * ‖v (ofComplex (circleMap 0 r θ))‖ ^ 2) + 2 * Real.pi * r))
          (𝓝[>] 0) (𝓝 0) := by
        have hlin : Tendsto (fun r : ℝ ↦ 2 * Real.pi * r) (𝓝[>] 0) (𝓝 0) := by
          have hc : Continuous (fun r : ℝ ↦ 2 * Real.pi * r) :=
            continuous_const.mul continuous_id
          have h := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
          simpa only [mul_zero] using h
        have h := (hdecay.add hlin).const_mul M_ψ
        rwa [add_zero, mul_zero] at h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by
          have h := hdom_lim.neg
          rwa [neg_zero] at h) hdom_lim ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT hR_pos] with r hr
        exact neg_le_of_abs_le
          (abs_integral_annulus_inner_gradient_le hsheet hmatch ψ hr.1 hr.2 htsupp_R hM_ψ_bound)
      · filter_upwards [Ioo_mem_nhdsGT hR_pos] with r hr
        exact le_of_abs_le
          (abs_integral_annulus_inner_gradient_le hsheet hmatch ψ hr.1 hr.2 htsupp_R hM_ψ_bound)
    exact tendsto_nhds_unique h_annulus_tendsto h_annulus_zero

/-- A steady slit vortex sheet `v` across $\Sigma = \{(x_1, 0) : x_1 \ge 0\}$ satisfying
tangential velocity continuity $v^+_1(s) = v^-_1(s)$, spherical $L^2$ average decay
$\int_{\partial B(0,r)} \|v\|^2\,dS \to 0$ as $r \to 0^+$, and vanishing normal trace
$v^+_2(s) = 0$ for all $s > 0$ is a weak solution of the steady 2D incompressible Euler
equations. -/
theorem isWeakSteadyEuler_of_slitVortexSheet
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {vPlus vMinus : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hsheet : SlitVortexSheet v vPlus vMinus)
    (htang : ∀ s > 0, vPlus s 0 = vMinus s 0)
    (hdecay : Tendsto (fun r : ℝ ↦
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          r * ‖v (ofComplex (circleMap 0 r θ))‖ ^ 2)
      (𝓝[>] 0) (𝓝 0))
    (hmatch : ∀ s > 0, vPlus s 1 = 0) :
    IsWeakSteadyEuler v :=
  isWeakSteadyEuler_of_slitVortexSheet_of_norm_eq hsheet
    (fun s hs ↦ congrArg norm
      (euclideanFinTwo_ext (htang s hs) (((slitVortexSheet_iff _ _ _).mp hsheet).2.2.2.2.1 s hs)))
    hdecay hmatch

/-- Non-vacuity witness for Corollary 2.2 (`isWeakSteadyEuler_of_slitVortexSheet_of_norm_eq` and
`isWeakSteadyEuler_of_slitVortexSheet`) on the non-zero steady irrotational incompressible strain
flow $v(x_1, x_2) = (x_1, -x_2)$. -/
theorem isWeakSteadyEuler_of_slitVortexSheet_nonvacuous :
    ∃ (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (vPlus vMinus : ℝ → EuclideanSpace ℝ (Fin 2)),
      v ≠ 0 ∧
      SlitVortexSheet v vPlus vMinus ∧
      (∀ s > 0, vPlus s 0 = vMinus s 0) ∧
      (∀ s > 0, ‖vPlus s‖ = ‖vMinus s‖) ∧
      Tendsto (fun r : ℝ ↦
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            r * ‖v (ofComplex (circleMap 0 r θ))‖ ^ 2)
        (𝓝[>] 0) (𝓝 0) ∧
      (∀ s > 0, vPlus s 1 = 0) ∧
      IsWeakSteadyEuler v := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single 0 (1 : ℝ)) -
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (EuclideanSpace.single 1 (1 : ℝ))
  let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ !₂[x 0, -x 1]
  let vPlus : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ !₂[s, 0]
  let vMinus : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ !₂[s, 0]
  have hv_eq : v = L := by
    ext x i
    fin_cases i <;> simp [v, L]
  have hv_ne : v ≠ 0 := by
    intro h0
    have hx := congrArg (fun f ↦ f !₂[(1 : ℝ), 0] 0) h0
    simp [v] at hx
  have hv_norm : ∀ x : EuclideanSpace ℝ (Fin 2), ‖v x‖ ^ 2 = ‖x‖ ^ 2 := by
    intro x
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [v]
  have hv_smooth : ContDiffOn ℝ ⊤ v halfLineSlitᶜ := by
    rw [hv_eq]
    exact L.contDiff.contDiffOn
  have hv_dc : ∀ x ∈ halfLineSlitᶜ, TauCeti.PDE.pointwiseDiv v x = 0 ∧ planarCurl2D v x = 0 := by
    intro x _
    have hf : fderiv ℝ v x = L := by
      rw [hv_eq]
      exact L.hasFDerivAt.fderiv
    change TauCeti.PDE.pointwiseDiv v x = 0 ∧ TauCeti.PDE.scalarCurl2D v x = 0
    rw [TauCeti.PDE.pointwiseDiv_euclideanFinTwo_eq, TauCeti.PDE.scalarCurl2D_def, hf]
    simp [L]
  have hv_upper_eq : upperSlitExt v vPlus = v := by
    ext x i
    by_cases hx1 : x 1 = 0
    · rw [upperSlitExt_of_zero hx1]
      fin_cases i <;> simp [v, vPlus, hx1]
    · rw [upperSlitExt_of_ne hx1]
  have hv_lower_eq : lowerSlitExt v vMinus = v := by
    ext x i
    by_cases hx1 : x 1 = 0
    · rw [lowerSlitExt_of_zero hx1]
      fin_cases i <;> simp [v, vMinus, hx1]
    · rw [lowerSlitExt_of_ne hx1]
  have hv_cont : Continuous v := by
    rw [hv_eq]
    exact L.continuous
  have hv_loc : LocallyIntegrable (fun x ↦ ‖v x‖ ^ 2) volume :=
    (hv_cont.norm.pow 2).locallyIntegrable
  have hv_ball_tend :
      Tendsto (fun r : ℝ ↦ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, ‖v x‖ ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
    let C : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    have hlin : Tendsto (fun r : ℝ ↦ C * r ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ ↦ C * r ^ 2) := continuous_const.mul (continuous_pow 2)
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlin ?_ ?_
    · filter_upwards with r
      exact setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      have hle :
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, ‖v x‖ ^ 2 ≤
            ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, r ^ 2 := by
        refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_ball_lt_top.ne))
          measurableSet_ball fun x hx ↦ ?_
        · exact (hv_loc.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set
            Metric.ball_subset_closedBall
        · rw [hv_norm, ← sq_abs ‖x‖]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (by rw [abs_of_nonneg (norm_nonneg x)]; exact (mem_ball_zero_iff.mp hx).le) 2
      rw [setIntegral_const, smul_eq_mul] at hle
      have hvol :
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) ≤ C :=
        ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (Metric.ball_subset_ball hr.2.le))
      exact hle.trans (mul_le_mul_of_nonneg_right hvol (sq_nonneg r))
  have hsheet : SlitVortexSheet v vPlus vMinus :=
    (slitVortexSheet_iff _ _ _).mpr
      ⟨hv_smooth, hv_dc, hv_upper_eq.symm ▸ hv_cont.continuousOn,
        hv_lower_eq.symm ▸ hv_cont.continuousOn, fun _ _ ↦ rfl, hv_loc, hv_ball_tend⟩
  have hdecay :
      Tendsto (fun r : ℝ ↦
          ∫ θ in (0 : ℝ)..(2 * Real.pi), r * ‖v (ofComplex (circleMap 0 r θ))‖ ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
    have hlin : Tendsto (fun r : ℝ ↦ 2 * Real.pi * r ^ 3) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ ↦ 2 * Real.pi * r ^ 3) :=
        continuous_const.mul (continuous_pow 3)
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine hlin.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hfun :
        (fun θ : ℝ ↦ r * ‖v (ofComplex (circleMap 0 r θ))‖ ^ 2) = fun _ : ℝ ↦ r ^ 3 := by
      ext θ
      rw [hv_norm, norm_ofComplex, norm_circleMap_zero, abs_of_pos hr]
      ring
    rw [hfun, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have heuler : IsWeakSteadyEuler v :=
    isWeakSteadyEuler_of_slitVortexSheet hsheet (fun _ _ ↦ rfl) hdecay (fun _ _ ↦ rfl)
  exact ⟨v, vPlus, vMinus, hv_ne, hsheet, fun _ _ ↦ rfl, fun _ _ ↦ rfl, hdecay,
    fun _ _ ↦ rfl, heuler⟩

end Papers.arxiv_2305_15356
