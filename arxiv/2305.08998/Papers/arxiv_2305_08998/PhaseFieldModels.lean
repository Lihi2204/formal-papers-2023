module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elvis do A. Soares, Amaro G. Barreto,
   Frederico W. Tavares, "Exponential Integrators for Phase-Field Equations using
   Pseudo-spectral Methods: A Python Implementation", arXiv:2305.08998,
   https://arxiv.org/abs/2305.08998. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_08998.SpectralDuhamel
public import Papers.arxiv_2305_08998.ExponentialSchemes
public import Papers.arxiv_2305_08998.PseudoSpectralDealiasing

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# 2D Cahn–Hilliard and 2D Phase-Field Crystal Spectral Models

Formalization of Section 4 (`\section{Results and Discussion}`,
`main.tex`, lines 320–470) of Elvis do A. Soares, Amaro G. Barreto
Jr., and Frederico W. Tavares (`arXiv:2305.08998`):

1. **2D Cahn–Hilliard (CH) spectral model (Section 4.1, lines 323–392)**:
   - Linear and nonlinear Fourier symbols `chLinearSymbol` (`-M * (κ * kSq^2 + 2 * W * kSq)`) and
     `chNonlinearSymbol` (`-2 * M * W * kSq * F_nl`), discrete 2D grid operators, and paper
     benchmark parameters (`W = 1`, `κ = 0.1`, `M = 1`, `L = 16π`, `N = 256`, `h = 0.01`).
   - Full two-way Fourier equivalence `ch_pde_iff_spectral_ode` between the 2D CH PDE
     `∂_t η = M Δ(-κ Δ η + 2 W (η - 3 η^2 + 2 η^3))` and the decoupled modal ODE on `(0, L)^2`,
     plus mass conservation `ch_mass_conserved`.
   - Quartic stiffness bound `chLinearSymbol_quartic_stiffness`, unconditional linear contraction
     `ch_linear_mode_contraction` across IMEX, IF, and ETD, and exact preservation of homogeneous
     equilibria `ch_homogeneous_equilibrium` (including `η₀ = 0.4, 0.5, 0.6`).
   - Discrete `L_2`-error `discreteL2Error` (`‖η - η_r‖_2 / N^2`) with nonnegativity,
     definiteness, triangle inequality, and exact Parseval–Plancherel Fourier equivalence
     `discreteL2Error_eq_dft2D` via `ZMod.sum_norm_dft2D_sq_eq`.
2. **2D Phase-Field Crystal (PFC) spectral model (Section 4.2, lines 393–470)**:
   - Linear and nonlinear Fourier symbols `pfcLinearSymbol` (`-M * kSq * (kSq^2 - 2 * kSq + 1 + r)`)
     and `pfcNonlinearSymbol` (`-M * kSq * F_cube`), discrete 2D grid operators, and paper
     parameters (`r = -0.25`, `M = 1`, lamellar mean `-0.085`, crystal mean `-0.285`).
   - Full two-way Fourier equivalence `pfc_pde_iff_spectral_ode` for the sixth-order 2D PFC PDE
     `∂_t η = M Δ(Δ^2 η + 2 Δ η + (1 + r) η + η^3)`, plus mass conservation `pfc_mass_conserved`.
   - Dispersion factorization `pfcLinearSymbol_factor`, linear stability above the melting point
     `pfcLinearSymbol_nonpos_of_nonneg`, exact morphological instability band
     `pfcLinearSymbol_pos_iff_band` (`1 - √(-r) < k^2 < 1 + √(-r)` for `-1 < r < 0`), and peak
     growth rate `pfcLinearSymbol_le_peak` at `k^2 = 1`.
   - Integrating-factor vs. ETD nonlinear forcing distortion `if_vs_etd_forcing_distortion`,
     quantifying why IF distorts effective growth and nucleation rates on unstable PFC modes while
     ETD integrates constant forcing exactly.
3. **Non-degenerate 2D witnesses**: concrete 2D cosine mode and `ZMod 4 × ZMod 4` grid witnesses.

## Main declarations

* `Papers.arxiv_2305_08998.chLinearSymbol`, `chNonlinearSymbol`, `chDiscreteLinearOp`,
  `chDiscreteNonlinOp`, `chPaperW`, `chPaperKappa`, `chPaperM`, `chPaperL`, `chPaperN`,
  `chPaperStep`.
* `Papers.arxiv_2305_08998.ch_pde_iff_spectral_ode`, `ch_mass_conserved`,
  `chLinearSymbol_nonpos`, `chLinearSymbol_eq_zero_iff`, `chLinearSymbol_quartic_stiffness`,
  `ch_linear_mode_contraction`, `ch_homogeneous_equilibrium`.
* `Papers.arxiv_2305_08998.discreteL2Error`, `discreteL2Error_nonneg`,
  `discreteL2Error_eq_zero_iff`, `discreteL2Error_triangle`, `discreteL2Error_eq_dft2D`.
* `Papers.arxiv_2305_08998.pfcLinearSymbol`, `pfcNonlinearSymbol`, `pfcDiscreteLinearOp`,
  `pfcDiscreteNonlinOp`, `pfcPaperR`, `pfcPaperM`, `pfcLamellarMean`, `pfcCrystalMean`.
* `Papers.arxiv_2305_08998.pfc_pde_iff_spectral_ode`, `pfc_mass_conserved`,
  `pfcLinearSymbol_factor`, `pfcLinearSymbol_nonpos_of_nonneg`,
  `pfcLinearSymbol_pos_iff_band`, `pfcLinearSymbol_le_peak`, `pfcLinearSymbol_one`,
  `pfcLinearSymbol_paper_peak`, `if_vs_etd_forcing_distortion`.
* `Papers.arxiv_2305_08998.ch_cosine_mode_witness`, `pfc_unstable_mode_witness`,
  `discreteL2Error_grid_witness`.

## Source correspondence

* `main.tex` (`\section{Results and Discussion}`, lines 320–470):
  * Section 4.1 (`\subsection{2D Cahn-Hilliard Equation}`, lines 323–392):
    `chLinearSymbol`, `chNonlinearSymbol`, `chPaperW`, `chPaperKappa`, `chPaperM`, `chPaperL`,
    `chPaperN`, `chPaperStep`, `ch_pde_iff_spectral_ode`, `ch_mass_conserved`,
    `chLinearSymbol_nonpos`, `chLinearSymbol_quartic_stiffness`, `ch_linear_mode_contraction`,
    `ch_homogeneous_equilibrium`, `discreteL2Error`, `discreteL2Error_eq_dft2D`.
  * Section 4.2 (`\subsection{2D Phase Field Crystal Equation}`, lines 393–470):
    `pfcLinearSymbol`, `pfcNonlinearSymbol`, `pfcPaperR`, `pfcPaperM`, `pfcLamellarMean`,
    `pfcCrystalMean`, `pfc_pde_iff_spectral_ode`, `pfc_mass_conserved`,
    `pfcLinearSymbol_factor`, `pfcLinearSymbol_nonpos_of_nonneg`,
    `pfcLinearSymbol_pos_iff_band`, `pfcLinearSymbol_le_peak`, `if_vs_etd_forcing_distortion`.
-/

public section

open Filter MeasureTheory Topology
open scoped ContDiff ZMod

namespace Papers.arxiv_2305_08998

/-! ### Private Spatial Calculus and Fourier Inversion Helpers -/

section Helpers

private theorem contDiff_fderiv_single_aux {d k : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ (k + 1 : ℕ) f) (j : Fin d) :
    ContDiff ℝ k (fun x ↦ fderiv ℝ f x (Pi.single j 1)) := by
  have h1 : ContDiff ℝ k (fderiv ℝ f) := hf.fderiv_right (m := k) (by exact_mod_cast le_rfl)
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).contDiff.comp h1

private theorem contDiff_boxLaplacian_aux {d k : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ (k + 2 : ℕ) f) : ContDiff ℝ k (boxLaplacian f) := by
  rw [boxLaplacian_def]
  refine ContDiff.sum fun j _ ↦ ?_
  exact contDiff_fderiv_single_aux
    (contDiff_fderiv_single_aux (by simpa [Nat.add_assoc] using hf) j) j

private theorem periodic_fderiv_single_aux {d : ℕ} (L : ℝ) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f)
    (hper : ∀ x (n : Fin d → ℤ), f (fun i ↦ x i + (n i : ℝ) * L) = f x) (j : Fin d) :
    ∀ x (n : Fin d → ℤ),
      fderiv ℝ f (fun i ↦ x i + (n i : ℝ) * L) (Pi.single j 1) = fderiv ℝ f x (Pi.single j 1) := by
  intro x n
  let shift : Fin d → ℝ := fun i ↦ (n i : ℝ) * L
  have hdiff := (hf.differentiable one_ne_zero (x + shift)).hasFDerivAt
  have hd0 := hdiff.comp x ((hasFDerivAt_id x).add_const shift)
  rw [ContinuousLinearMap.comp_id] at hd0
  have hfun : (f ∘ fun y ↦ id y + shift) = f := funext fun y ↦ hper y n
  rw [hfun] at hd0
  exact DFunLike.congr_fun
    (hd0.fderiv.symm.trans (hf.differentiable one_ne_zero x).hasFDerivAt.fderiv) (Pi.single j 1)

private theorem periodic_boxLaplacian_aux {d : ℕ} (L : ℝ) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hper : ∀ x (n : Fin d → ℤ), f (fun i ↦ x i + (n i : ℝ) * L) = f x) :
    ∀ x (n : Fin d → ℤ), boxLaplacian f (fun i ↦ x i + (n i : ℝ) * L) = boxLaplacian f x := by
  intro x n
  rw [boxLaplacian_apply, boxLaplacian_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hfj : ContDiff ℝ 1 (fun y ↦ fderiv ℝ f y (Pi.single j 1)) :=
    contDiff_fderiv_single_aux (k := 1) hf j
  exact periodic_fderiv_single_aux L hfj (periodic_fderiv_single_aux L h1 hper j) j x n

private theorem boxLaplacian_add_aux {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    boxLaplacian (f + g) = boxLaplacian f + boxLaplacian g := by
  ext x
  rw [Pi.add_apply, boxLaplacian_apply, boxLaplacian_apply, boxLaplacian_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1f : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have h1g : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hfd1 : (fun y ↦ fderiv ℝ (f + g) y (Pi.single j 1)) =
      (fun y ↦ fderiv ℝ f y (Pi.single j 1)) + (fun y ↦ fderiv ℝ g y (Pi.single j 1)) := by
    ext y
    have df := h1f.differentiable one_ne_zero y
    have dg := h1g.differentiable one_ne_zero y
    simp [fderiv_add df dg]
  rw [hfd1]
  have df2 := (contDiff_fderiv_single_aux (k := 1) hf j).differentiable one_ne_zero x
  have dg2 := (contDiff_fderiv_single_aux (k := 1) hg j).differentiable one_ne_zero x
  simp [fderiv_add df2 dg2]

private theorem boxLaplacian_smul_aux {d : ℕ} (c : ℝ) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) :
    boxLaplacian (c • f) = c • boxLaplacian f := by
  ext x
  rw [Pi.smul_apply, smul_eq_mul, boxLaplacian_apply, boxLaplacian_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1f : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hfd1 : (fun y ↦ fderiv ℝ (c • f) y (Pi.single j 1)) =
      c • (fun y ↦ fderiv ℝ f y (Pi.single j 1)) := by
    ext y
    have df := h1f.differentiable one_ne_zero y
    simp [fderiv_const_smul df]
  rw [hfd1]
  have df2 := (contDiff_fderiv_single_aux (k := 1) hf j).differentiable one_ne_zero x
  simp [fderiv_const_smul df2]

private theorem contDiff_deriv_time_aux {η : ℝ → (Fin 2 → ℝ) → ℝ}
    (hη_t : ContDiff ℝ 3 (Function.uncurry η)) (t : ℝ) :
    ContDiff ℝ 2 (fun x ↦ deriv (fun τ ↦ η τ x) t) := by
  have hderiv_eq (x : Fin 2 → ℝ) :
      deriv (fun τ ↦ η τ x) t = fderiv ℝ (Function.uncurry η) (t, x) (1, 0) := by
    have h1 := (hη_t.differentiable (by norm_num) (t, x)).hasFDerivAt
    have h2 : HasDerivAt (fun τ : ℝ ↦ (τ, x)) (1, (0 : Fin 2 → ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact (h1.comp_hasDerivAt t h2).deriv
  have hfun : (fun x ↦ deriv (fun τ ↦ η τ x) t) =
      fun x ↦ fderiv ℝ (Function.uncurry η) (t, x) (1, 0) := funext hderiv_eq
  rw [hfun]
  have hfd : ContDiff ℝ 2 (fderiv ℝ (Function.uncurry η)) :=
    hη_t.fderiv_right (m := 2) (by norm_num)
  exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Fin 2 → ℝ))).contDiff.comp hfd).comp
    (contDiff_const.prodMk contDiff_id)

private theorem periodic_deriv_time_aux (L : ℝ) {η : ℝ → (Fin 2 → ℝ) → ℝ}
    (hper : ∀ t x (n : Fin 2 → ℤ), η t (fun i ↦ x i + (n i : ℝ) * L) = η t x) (t : ℝ) :
    ∀ x (n : Fin 2 → ℤ),
      deriv (fun τ ↦ η τ (fun i ↦ x i + (n i : ℝ) * L)) t = deriv (fun τ ↦ η τ x) t := by
  intro x n
  have hfun : (fun τ ↦ η τ (fun i ↦ x i + (n i : ℝ) * L)) = fun τ ↦ η τ x :=
    funext fun τ ↦ hper τ x n
  rw [hfun]

private theorem integrableOn_boxDomain_aux {d : ℕ} (L : ℝ) {f : (Fin d → ℝ) → ℝ}
    (hf : Continuous f) :
    IntegrableOn f (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume := by
  by_cases hL : 0 < L
  · let K : Set (Fin d → ℝ) := Set.univ.pi fun _ ↦ Set.Icc 0 L
    have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hsub : PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L) ⊆ K := by
      intro x hx j _
      exact Set.Ioo_subset_Icc_self (PeriodicBox.mem_boxDomain.1 hx j)
    exact (hf.continuousOn.integrableOn_compact hK).mono_set hsub
  · have hempty :
        PeriodicBox.boxDomain (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ L) = ∅ ∨ d = 0 := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · exact Or.inr rfl
      · left
        ext x
        simp only [PeriodicBox.mem_boxDomain, Set.mem_empty_iff_false, iff_false, not_forall,
          not_and]
        refine ⟨⟨0, hd⟩, fun h0 ↦ ?_⟩
        linarith
    rcases hempty with hD | rfl
    · rw [hD]; exact integrableOn_empty
    · exact (hf.continuousOn.integrableOn_compact isCompact_univ).mono_set (Set.subset_univ _)

private theorem hasDerivAt_boxFourierIntegral_aux {d : ℕ} {L : ℝ} (hL : 0 < L)
    {η : ℝ → (Fin d → ℝ) → ℝ} (hη : ContDiff ℝ 1 (Function.uncurry η))
    (t₀ : ℝ) (m : Fin d → ℤ) :
    HasDerivAt (fun t ↦ boxFourierIntegral L (η t) m)
      (boxFourierIntegral L (fun x ↦ deriv (fun τ ↦ η τ x) t₀) m) t₀ := by
  let D : Set (Fin d → ℝ) := PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)
  let μ : Measure (Fin d → ℝ) := volume.restrict D
  have : IsFiniteMeasure μ := PeriodicBox.isFiniteMeasure_boxDomain (fun _ ↦ hL)
  let F : ℝ → (Fin d → ℝ) → ℂ := fun t x ↦
    Complex.ofRealCLM (η t x) * starRingEnd ℂ (PeriodicBox.boxChar (fun _ ↦ 0) (fun _ ↦ L) m x)
  let F' : ℝ → (Fin d → ℝ) → ℂ := fun t x ↦
    Complex.ofRealCLM (deriv (fun τ ↦ η τ x) t) *
      starRingEnd ℂ (PeriodicBox.boxChar (fun _ ↦ 0) (fun _ ↦ L) m x)
  have hderiv_eq (t : ℝ) (x : Fin d → ℝ) :
      HasDerivAt (fun τ ↦ η τ x) (fderiv ℝ (Function.uncurry η) (t, x) (1, 0)) t := by
    have h1 := (hη.differentiable one_ne_zero (t, x)).hasFDerivAt
    have h2 : HasDerivAt (fun τ : ℝ ↦ (τ, x)) (1, (0 : Fin d → ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact h1.comp_hasDerivAt t h2
  have hdt_val (t : ℝ) (x : Fin d → ℝ) :
      deriv (fun τ ↦ η τ x) t = fderiv ℝ (Function.uncurry η) (t, x) (1, 0) :=
    (hderiv_eq t x).deriv
  have hcont_dt : Continuous fun p : ℝ × (Fin d → ℝ) ↦ deriv (fun τ ↦ η τ p.2) p.1 := by
    simp_rw [hdt_val]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Fin d → ℝ))).continuous.comp
      (hη.continuous_fderiv one_ne_zero)
  let K : Set (ℝ × (Fin d → ℝ)) :=
    Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.univ.pi (fun _ ↦ Set.Icc 0 L)
  have hK_compact : IsCompact K :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hK_ne : K.Nonempty :=
    ⟨(t₀, 0), ⟨by linarith, by linarith⟩, fun _ _ ↦ ⟨le_rfl, hL.le⟩⟩
  obtain ⟨p₀, _, hp₀⟩ := hK_compact.exists_isMaxOn hK_ne hcont_dt.norm.continuousOn
  let M : ℝ := ‖deriv (fun τ ↦ η τ p₀.2) p₀.1‖
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) μ :=
    Eventually.of_forall fun t ↦
      ((Complex.continuous_ofReal.comp (hη.continuous.comp
        ((continuous_const (y := t)).prodMk continuous_id))).mul
        (Complex.continuous_conj.comp (PeriodicBox.continuous_boxChar _ _ m))).aestronglyMeasurable
  have hF_int : Integrable (F t₀) μ := by
    have hfc : IntegrableOn (fun x ↦ (η t₀ x : ℂ)) D volume :=
      Complex.ofRealCLM.integrable_comp
        (integrableOn_boxDomain_aux L (hη.continuous.comp
          ((continuous_const (y := t₀)).prodMk continuous_id)))
    have hcont : Continuous fun x ↦
        starRingEnd ℂ (PeriodicBox.boxChar (fun _ ↦ 0) (fun _ ↦ L) m x) :=
      Complex.continuous_conj.comp (PeriodicBox.continuous_boxChar _ _ m)
    have hmul : IntegrableOn
        (fun x ↦ starRingEnd ℂ (PeriodicBox.boxChar (fun _ ↦ 0) (fun _ ↦ L) m x) *
          (η t₀ x : ℂ)) D volume := by
      refine hfc.bdd_mul (c := 1) hcont.aestronglyMeasurable ?_
      filter_upwards with x
      rw [Complex.norm_conj, PeriodicBox.norm_boxChar]
    exact hmul.congr (Eventually.of_forall fun x ↦ mul_comm _ _)
  have hF'_cont : Continuous (F' t₀) := by
    have h1 : Continuous fun x : Fin d → ℝ ↦ Complex.ofRealCLM (deriv (fun τ ↦ η τ x) t₀) :=
      Complex.continuous_ofReal.comp
        (hcont_dt.comp ((continuous_const (y := t₀)).prodMk continuous_id))
    have h2 : Continuous fun x : Fin d → ℝ ↦
        starRingEnd ℂ (PeriodicBox.boxChar (fun _ ↦ 0) (fun _ ↦ L) m x) :=
      Complex.continuous_conj.comp (PeriodicBox.continuous_boxChar _ _ m)
    exact h1.mul h2
  have h_bound : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball t₀ 1, ‖F' t x‖ ≤ M := by
    filter_upwards [ae_restrict_mem (PeriodicBox.measurableSet_boxDomain _ _)] with x hx t ht
    have hpt : (t, x) ∈ K := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      refine ⟨⟨by linarith, by linarith⟩, fun j _ ↦ ?_⟩
      exact Set.Ioo_subset_Icc_self (PeriodicBox.mem_boxDomain.1 hx j)
    have hnorm : ‖F' t x‖ = ‖deriv (fun τ ↦ η τ x) t‖ := by
      dsimp only [F']
      rw [norm_mul, Complex.norm_conj, PeriodicBox.norm_boxChar, mul_one]
      exact Complex.norm_real _
    rw [hnorm]
    exact hp₀ hpt
  have h_diff : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball t₀ 1, HasDerivAt (F · x) (F' t x) t := by
    refine Eventually.of_forall fun x t _ ↦ ?_
    have hcx : HasDerivAt (fun τ ↦ Complex.ofRealCLM (η τ x))
        (Complex.ofRealCLM (deriv (fun τ ↦ η τ x) t)) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        ((hderiv_eq t x).congr_deriv (hdt_val t x).symm)
    exact hcx.mul_const (starRingEnd ℂ (PeriodicBox.boxChar (fun _ ↦ 0) (fun _ ↦ L) m x))
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ one_pos)
    hF_meas hF_int hF'_cont.aestronglyMeasurable h_bound (integrable_const M) h_diff).2
  rw [boxFourierIntegral_def]
  exact hmain

private theorem boxFourierIntegral_eq_zero_imp_aux {L : ℝ} (hL : 0 < L)
    {g : (Fin 2 → ℝ) → ℝ} (hg : ContDiff ℝ 2 g)
    (hper : ∀ x (n : Fin 2 → ℤ), g (fun i ↦ x i + (n i : ℝ) * L) = g x)
    (hzero : ∀ m : Fin 2 → ℤ, boxFourierIntegral L g m = 0) :
    ∀ x : Fin 2 → ℝ, g x = 0 := by
  let gc : (Fin 2 → ℝ) → ℂ := fun x ↦ (g x : ℂ)
  have hgc : ContDiff ℝ 2 gc := Complex.ofRealCLM.contDiff.comp hg
  have hperc : ∀ x (n : Fin 2 → ℤ), gc (fun i ↦ x i + (n i : ℝ) * (L - 0)) = gc x := by
    intro x n; simp only [sub_zero]; exact congrArg Complex.ofReal (hper x n)
  let u := PeriodicBox.ofContDiffPeriodic (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ L)
    (fun _ ↦ hL) 2 hgc hperc
  have hu0 : u = 0 := by
    ext m
    rw [PeriodicBox.ofContDiffPeriodic_coeff, PeriodicBox.zero_coeff]
    have hmul := boxFourierIntegral_eq_boxVol_mul_boxFourierCoeff hL g m
    rw [hzero m] at hmul
    have hL_ne : (L : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hL.ne')
    exact (mul_eq_zero.mp hmul.symm).resolve_left hL_ne
  intro x
  have hev : PeriodicBox.eval (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ L) u x = gc x :=
    PeriodicBox.eval_ofContDiffPeriodic (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ L)
      (fun _ ↦ hL) (by norm_num : (2 : ℝ) / 2 < (2 : ℕ)) hgc hperc x
  rw [hu0, PeriodicBox.eval_zero] at hev
  exact Complex.ofReal_eq_zero.mp hev.symm

private theorem dft2D_const_aux {N : ℕ} [NeZero N] (c : ℝ) :
    ZMod.dft2D (fun _ : ZMod N × ZMod N ↦ (c : ℂ)) =
      fun q ↦ if q = 0 then ((N * N : ℕ) : ℂ) * (c : ℂ) else 0 := by
  let w : ZMod N × ZMod N → ℂ :=
    fun q ↦ if q = 0 then ((N * N : ℕ) : ℂ) * (c : ℂ) else 0
  have hsymm : ZMod.dft2D.symm w = fun _ : ZMod N × ZMod N ↦ (c : ℂ) := by
    ext p
    rw [ZMod.dft2D_symm_apply, smul_eq_mul, Finset.sum_eq_single 0]
    · simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, AddChar.map_zero_eq_one, mul_one,
        one_smul, ite_true, w]
      have hN_ne : ((N * N : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (NeZero.ne N) (NeZero.ne N))
      rw [← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
    · intro q _ hq
      simp [w, hq]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [← hsymm]
  exact ZMod.dft2D.apply_symm_apply w

end Helpers

/-! ### 1. 2D Cahn–Hilliard Spectral Model (Section 4.1) -/

section CahnHilliard

/-- Linear Fourier symbol $\widetilde{\mathcal{L}}_{\vb*{k}} = -M(\kappa k^4 + 2 W k^2)$ of the
2D Cahn–Hilliard equation (`main.tex`, eq. 340, line 346). -/
def chLinearSymbol (M κ W kSq : ℝ) : ℝ :=
  -M * (κ * kSq ^ 2 + 2 * W * kSq)

/-- Definitional formula for `chLinearSymbol`. -/
theorem chLinearSymbol_def (M κ W kSq : ℝ) :
    chLinearSymbol M κ W kSq = -M * (κ * kSq ^ 2 + 2 * W * kSq) := by rfl

/-- Evaluation formula for `chLinearSymbol`. -/
@[simp, grind =]
theorem chLinearSymbol_apply (M κ W kSq : ℝ) :
    chLinearSymbol M κ W kSq = -M * (κ * kSq ^ 2 + 2 * W * kSq) := by rfl

/-- Nonlinear Fourier forcing symbol
$\widetilde{\mathcal{N}}_{\vb*{k}}(\eta) = -2 M W k^2 \mathcal{F}\{-3\eta^2 + 2\eta^3\}_{\vb*{k}}$
of the 2D Cahn–Hilliard equation (`main.tex`, eq. 341, line 349). -/
def chNonlinearSymbol (M W kSq : ℝ) (F_nl : ℂ) : ℂ :=
  -2 * (M : ℂ) * (W : ℂ) * (kSq : ℂ) * F_nl

/-- Definitional formula for `chNonlinearSymbol`. -/
theorem chNonlinearSymbol_def (M W kSq : ℝ) (F_nl : ℂ) :
    chNonlinearSymbol M W kSq F_nl = -2 * (M : ℂ) * (W : ℂ) * (kSq : ℂ) * F_nl := by rfl

/-- Evaluation formula for `chNonlinearSymbol`. -/
@[simp, grind =]
theorem chNonlinearSymbol_apply (M W kSq : ℝ) (F_nl : ℂ) :
    chNonlinearSymbol M W kSq F_nl = -2 * (M : ℂ) * (W : ℂ) * (kSq : ℂ) * F_nl := by rfl

/-- Discrete 2D grid linear operator `Loperator_k` for the Cahn–Hilliard equation
(`main.tex`, line 346). -/
noncomputable def chDiscreteLinearOp (L : ℝ) (N : ℕ) (M κ W : ℝ)
    (q : ZMod N × ZMod N) : ℝ :=
  chLinearSymbol M κ W (discreteWaveNumberSq2D L N q)

/-- Definitional formula for `chDiscreteLinearOp`. -/
theorem chDiscreteLinearOp_def (L : ℝ) (N : ℕ) (M κ W : ℝ) (q : ZMod N × ZMod N) :
    chDiscreteLinearOp L N M κ W q =
      chLinearSymbol M κ W (discreteWaveNumberSq2D L N q) := by rfl

/-- Discrete 2D grid nonlinear operator `Noperator_func(n)` for the Cahn–Hilliard equation
(`main.tex`, lines 348–349). -/
noncomputable def chDiscreteNonlinOp {N : ℕ} [NeZero N] (L M W : ℝ)
    (u : ZMod N × ZMod N → ℝ) (q : ZMod N × ZMod N) : ℂ :=
  chNonlinearSymbol M W (discreteWaveNumberSq2D L N q)
    (ZMod.dft2D (fun p ↦ ((-3 * u p ^ 2 + 2 * u p ^ 3 : ℝ) : ℂ)) q)

/-- Definitional formula for `chDiscreteNonlinOp`. -/
theorem chDiscreteNonlinOp_def {N : ℕ} [NeZero N] (L M W : ℝ)
    (u : ZMod N × ZMod N → ℝ) (q : ZMod N × ZMod N) :
    chDiscreteNonlinOp L M W u q =
      chNonlinearSymbol M W (discreteWaveNumberSq2D L N q)
        (ZMod.dft2D (fun p ↦ ((-3 * u p ^ 2 + 2 * u p ^ 3 : ℝ) : ℂ)) q) := by rfl

/-- Benchmark double-well height parameter $W = 1.0$ in Section 4.1 (`main.tex`, line 328). -/
def chPaperW : ℝ := 1

/-- Definitional value of `chPaperW`. -/
theorem chPaperW_def : chPaperW = 1 := by rfl

/-- Benchmark gradient energy coefficient $\kappa = 0.1$ in Section 4.1 (`main.tex`, line 330). -/
noncomputable def chPaperKappa : ℝ := 1 / 10

/-- Definitional value of `chPaperKappa`. -/
theorem chPaperKappa_def : chPaperKappa = 1 / 10 := by rfl

/-- Benchmark mobility coefficient $M = 1.0$ in Section 4.1 (`main.tex`, line 329). -/
def chPaperM : ℝ := 1

/-- Definitional value of `chPaperM`. -/
theorem chPaperM_def : chPaperM = 1 := by rfl

/-- Benchmark periodic box side length $L = 16\pi$ in Section 4.1 (`main.tex`, Appendix). -/
noncomputable def chPaperL : ℝ := 16 * Real.pi

/-- Definitional value of `chPaperL`. -/
theorem chPaperL_def : chPaperL = 16 * Real.pi := by rfl

/-- Benchmark grid resolution $N = 256$ in Section 4.1. -/
def chPaperN : ℕ := 256

/-- Definitional value of `chPaperN`. -/
theorem chPaperN_def : chPaperN = 256 := by rfl

/-- Benchmark time step size $h = 0.01$ in Section 4.1 (`main.tex`, lines 359, 368). -/
noncomputable def chPaperStep : ℝ := 1 / 100

/-- Definitional value of `chPaperStep`. -/
theorem chPaperStep_def : chPaperStep = 1 / 100 := by rfl

/-- Identification of `chLinearSymbol` with `polyLaplacianLinearSymbol` of order $A = 2$. -/
theorem chLinearSymbol_eq_polyLaplacian (M κ W kSq : ℝ) :
    chLinearSymbol M κ W kSq =
      polyLaplacianLinearSymbol 2
        (fun α ↦ if α = 1 then 2 * M * W else if α = 2 then -M * κ else 0) kSq := by
  rw [chLinearSymbol_apply, polyLaplacianLinearSymbol_apply,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp
  ring

/-- Identification of `chNonlinearSymbol` with `polyLaplacianNonlinearSymbol` of order $B = 1$. -/
theorem chNonlinearSymbol_eq_polyLaplacian (M W kSq : ℝ) (F_nl : ℂ) :
    chNonlinearSymbol M W kSq F_nl =
      polyLaplacianNonlinearSymbol 1
        (fun β ↦ if β = 1 then 2 * M * W else 0) kSq (fun _ ↦ F_nl) := by
  rw [chNonlinearSymbol_apply, polyLaplacianNonlinearSymbol_apply,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp

private theorem ch_pde_rhs_eq_polyLaplacian (M κ W : ℝ) {f : (Fin 2 → ℝ) → ℝ}
    (hf : ContDiff ℝ 4 f) :
    (fun x : Fin 2 → ℝ ↦
      M * boxLaplacian (fun y ↦ -κ * boxLaplacian f y +
        2 * W * (f y - 3 * f y ^ 2 + 2 * f y ^ 3)) x) =
    fun x : Fin 2 → ℝ ↦
      (∑ α ∈ Finset.range 3,
        (if α = 1 then 2 * M * W else if α = 2 then -M * κ else 0) * boxLaplacian^[α] f x) +
      (∑ β ∈ Finset.range 2,
        (if β = 1 then 2 * M * W else 0) *
          boxLaplacian^[β] (fun y ↦ -3 * f y ^ 2 + 2 * f y ^ 3) x) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hlap_f : ContDiff ℝ 2 (boxLaplacian f) :=
    contDiff_boxLaplacian_aux (k := 2) (by simpa using hf)
  have hnl : ContDiff ℝ 2 (fun y ↦ -3 * f y ^ 2 + 2 * f y ^ 3) := by
    have h2 : ContDiff ℝ 2 (fun y ↦ f y ^ 2) := hf2.pow 2
    have h3 : ContDiff ℝ 2 (fun y ↦ f y ^ 3) := hf2.pow 3
    exact (contDiff_const.mul h2).add (contDiff_const.mul h3)
  have hinner_eq :
      (fun y ↦ -κ * boxLaplacian f y + 2 * W * (f y - 3 * f y ^ 2 + 2 * f y ^ 3)) =
      ((-κ) • boxLaplacian f + (2 * W) • f) +
        (2 * W) • (fun y ↦ -3 * f y ^ 2 + 2 * f y ^ 3) := by
    ext y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hadd1 :
      boxLaplacian (((-κ) • boxLaplacian f + (2 * W) • f) +
        (2 * W) • (fun y ↦ -3 * f y ^ 2 + 2 * f y ^ 3)) =
      boxLaplacian ((-κ) • boxLaplacian f + (2 * W) • f) +
        boxLaplacian ((2 * W) • (fun y ↦ -3 * f y ^ 2 + 2 * f y ^ 3)) :=
    boxLaplacian_add_aux ((hlap_f.const_smul (-κ)).add (hf2.const_smul (2 * W)))
      (hnl.const_smul (2 * W))
  have hadd2 :
      boxLaplacian ((-κ) • boxLaplacian f + (2 * W) • f) =
      boxLaplacian ((-κ) • boxLaplacian f) + boxLaplacian ((2 * W) • f) :=
    boxLaplacian_add_aux (hlap_f.const_smul (-κ)) (hf2.const_smul (2 * W))
  rw [hinner_eq, hadd1, hadd2,
    boxLaplacian_smul_aux (-κ) hlap_f, boxLaplacian_smul_aux (2 * W) hf2,
    boxLaplacian_smul_aux (2 * W) hnl]
  ext x
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_ne_one, ↓reduceIte, OfNat.zero_ne_ofNat,
    Nat.succ_ne_self, zero_mul, zero_add]
  ring

/-- **Two-way Fourier equivalence for the 2D Cahn–Hilliard PDE (`main.tex`, eqs. 105, 340–341)**:
a smooth $L$-periodic 2D field $\eta$ solves
$\partial_t \eta = M \Delta(-\kappa \Delta \eta + 2 W (\eta - 3\eta^2 + 2\eta^3))$ at time $t$ if
and only if every Fourier mode $m \in \mathbb{Z}^2$ satisfies the decoupled modal ODE with
symbols `chLinearSymbol` and `chNonlinearSymbol`. -/
theorem ch_pde_iff_spectral_ode {L M κ W : ℝ} (hL : 0 < L)
    {η : ℝ → (Fin 2 → ℝ) → ℝ}
    (hη_t : ContDiff ℝ 3 (Function.uncurry η))
    (hη_x : ∀ t, ContDiff ℝ 6 (η t))
    (hper : ∀ t x (n : Fin 2 → ℤ), η t (fun i ↦ x i + (n i : ℝ) * L) = η t x)
    (t : ℝ) :
    (∀ x : Fin 2 → ℝ,
      deriv (fun τ ↦ η τ x) t =
        M * boxLaplacian (fun y ↦ -κ * boxLaplacian (η t) y +
          2 * W * (η t y - 3 * η t y ^ 2 + 2 * η t y ^ 3)) x) ↔
    (∀ m : Fin 2 → ℤ,
      HasDerivAt (fun τ ↦ boxFourierIntegral L (η τ) m)
        ((chLinearSymbol M κ W (PeriodicBox.freqSq (fun _ ↦ L) m) : ℂ) *
            boxFourierIntegral L (η t) m +
          chNonlinearSymbol M W (PeriodicBox.freqSq (fun _ ↦ L) m)
            (boxFourierIntegral L (fun x ↦ -3 * η t x ^ 2 + 2 * η t x ^ 3) m)) t) := by
  let cL : ℕ → ℝ := fun α ↦ if α = 1 then 2 * M * W else if α = 2 then -M * κ else 0
  let cN : ℕ → ℝ := fun β ↦ if β = 1 then 2 * M * W else 0
  let f : ℕ → ℝ → ℝ := fun _ u ↦ -3 * u ^ 2 + 2 * u ^ 3
  have hη_t1 : ContDiff ℝ 1 (Function.uncurry η) := hη_t.of_le (by norm_num)
  have hη_x4 : ContDiff ℝ (2 * max 2 1) (η t) := (hη_x t).of_le (by norm_num)
  have hf_reg : ∀ β : ℕ, β ≤ 1 → ContDiff ℝ ((2 * β : ℕ)) (f β) := fun β _ ↦ by
    dsimp only [f]
    exact (contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul (contDiff_id.pow 3))
  have hrhs_eq := ch_pde_rhs_eq_polyLaplacian M κ W hη_x4
  constructor
  · intro hpde m
    have hpde' : ∀ x : Fin 2 → ℝ,
        deriv (fun τ ↦ η τ x) t =
          ∑ α ∈ Finset.range 3, cL α * boxLaplacian^[α] (η t) x +
          ∑ β ∈ Finset.range 2, cN β * boxLaplacian^[β] (fun y ↦ f β (η t y)) x := by
      intro x
      rw [hpde x]
      exact congrFun hrhs_eq x
    have hspec := polyLaplacian_spectral_ode hL 2 1 cL cN f hη_t1 hη_x4 (hper t) hf_reg hpde' m
    dsimp only [cN, f] at hspec
    rw [← chLinearSymbol_eq_polyLaplacian, ← chNonlinearSymbol_eq_polyLaplacian] at hspec
    exact hspec
  · intro hmodes
    let rhs : (Fin 2 → ℝ) → ℝ := fun x ↦
      M * boxLaplacian (fun y ↦ -κ * boxLaplacian (η t) y +
        2 * W * (η t y - 3 * η t y ^ 2 + 2 * η t y ^ 3)) x
    have hrhs_cd : ContDiff ℝ 2 rhs := by
      have hf6 : ContDiff ℝ 6 (η t) := hη_x t
      have hf4 : ContDiff ℝ 4 (η t) := hf6.of_le (by norm_num)
      have hlap_f : ContDiff ℝ 4 (boxLaplacian (η t)) :=
        contDiff_boxLaplacian_aux (k := 4) (by simpa using hf6)
      have hnl4 : ContDiff ℝ 4 (fun y ↦ η t y - 3 * η t y ^ 2 + 2 * η t y ^ 3) :=
        (hf4.sub (contDiff_const.mul (hf4.pow 2))).add (contDiff_const.mul (hf4.pow 3))
      have hinner4 : ContDiff ℝ 4
          (fun y ↦ -κ * boxLaplacian (η t) y + 2 * W * (η t y - 3 * η t y ^ 2 + 2 * η t y ^ 3)) :=
        (contDiff_const.mul hlap_f).add (contDiff_const.mul hnl4)
      exact contDiff_const.mul (contDiff_boxLaplacian_aux (k := 2) (by simpa using hinner4))
    have hrhs_per : ∀ x (n : Fin 2 → ℤ), rhs (fun i ↦ x i + (n i : ℝ) * L) = rhs x := by
      intro x n
      dsimp only [rhs]
      congr 1
      refine periodic_boxLaplacian_aux L ?_ ?_ x n
      · have hf4 : ContDiff ℝ 4 (η t) := (hη_x t).of_le (by norm_num)
        have hf2 : ContDiff ℝ 2 (η t) := hf4.of_le (by norm_num)
        have hlap2 : ContDiff ℝ 2 (boxLaplacian (η t)) :=
          contDiff_boxLaplacian_aux (k := 2) (by simpa using hf4)
        exact (contDiff_const.mul hlap2).add
          (contDiff_const.mul ((hf2.sub (contDiff_const.mul (hf2.pow 2))).add
            (contDiff_const.mul (hf2.pow 3))))
      · intro y k
        have hlap_per := periodic_boxLaplacian_aux L ((hη_x t).of_le (by norm_num)) (hper t) y k
        simp only [hlap_per, hper t y k]
    have hzero : ∀ m : Fin 2 → ℤ,
        boxFourierIntegral L (fun x ↦ deriv (fun τ ↦ η τ x) t - rhs x) m = 0 := by
      intro m
      have hd1 := hasDerivAt_boxFourierIntegral_aux hL hη_t1 t m
      have hdt_hat :
          boxFourierIntegral L (fun x ↦ deriv (fun τ ↦ η τ x) t) m =
            (chLinearSymbol M κ W (PeriodicBox.freqSq (fun _ ↦ L) m) : ℂ) *
                boxFourierIntegral L (η t) m +
              chNonlinearSymbol M W (PeriodicBox.freqSq (fun _ ↦ L) m)
                (boxFourierIntegral L (fun x ↦ -3 * η t x ^ 2 + 2 * η t x ^ 3) m) :=
        hd1.unique (hmodes m)
      have hrhs_hat :
          boxFourierIntegral L rhs m =
            (chLinearSymbol M κ W (PeriodicBox.freqSq (fun _ ↦ L) m) : ℂ) *
                boxFourierIntegral L (η t) m +
              chNonlinearSymbol M W (PeriodicBox.freqSq (fun _ ↦ L) m)
                (boxFourierIntegral L (fun x ↦ -3 * η t x ^ 2 + 2 * η t x ^ 3) m) := by
        let ψ : ℝ → (Fin 2 → ℝ) → ℝ := fun τ x ↦ η t x + τ * rhs x
        have hψ_t : ContDiff ℝ 1 (Function.uncurry ψ) := by
          have h1 : ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ η t p.2) :=
            ((hη_x t).of_le (by norm_num)).comp contDiff_snd
          have h2 : ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ p.1 * rhs p.2) :=
            contDiff_fst.mul ((hrhs_cd.of_le (by norm_num)).comp contDiff_snd)
          exact h1.add h2
        have hψ0 : ψ 0 = η t := by ext y; simp [ψ]
        have hdt0 (x : Fin 2 → ℝ) : HasDerivAt (fun τ ↦ ψ τ x) (rhs x) 0 := by
          simpa [ψ] using ((hasDerivAt_id (0 : ℝ)).mul_const (rhs x)).const_add (η t x)
        have hψ_pde : ∀ x : Fin 2 → ℝ,
            deriv (fun τ ↦ ψ τ x) 0 =
              ∑ α ∈ Finset.range 3, cL α * boxLaplacian^[α] (ψ 0) x +
              ∑ β ∈ Finset.range 2, cN β * boxLaplacian^[β] (fun y ↦ f β (ψ 0 y)) x := by
          intro x
          rw [(hdt0 x).deriv, hψ0]
          exact congrFun hrhs_eq x
        have hd_lhs := hasDerivAt_boxFourierIntegral_aux hL hψ_t 0 m
        have hdt0_fun : (fun x ↦ deriv (fun τ ↦ ψ τ x) 0) = rhs := funext fun x ↦ (hdt0 x).deriv
        rw [hdt0_fun] at hd_lhs
        have hd_rhs := polyLaplacian_spectral_ode hL 2 1 cL cN f hψ_t
          (by simpa [hψ0] using hη_x4) (by simpa [hψ0] using hper t) hf_reg hψ_pde m
        dsimp only [cN, f] at hd_rhs
        rw [hψ0, ← chLinearSymbol_eq_polyLaplacian, ← chNonlinearSymbol_eq_polyLaplacian] at hd_rhs
        exact hd_lhs.unique hd_rhs
      have hsub : (fun x ↦ deriv (fun τ ↦ η τ x) t - rhs x) =
          (fun x ↦ deriv (fun τ ↦ η τ x) t) + ((-1 : ℝ) • rhs) := by
        ext x; simp [sub_eq_add_neg]
      have hint1 := integrableOn_boxDomain_aux L (contDiff_deriv_time_aux hη_t t).continuous
      have hint2 : IntegrableOn ((-1 : ℝ) • rhs)
          (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume :=
        integrableOn_boxDomain_aux L (hrhs_cd.const_smul (-1 : ℝ)).continuous
      rw [hsub, boxFourierIntegral_add L hint1 hint2 m, boxFourierIntegral_smul, hdt_hat, hrhs_hat]
      push_cast
      ring
    have heq0 := boxFourierIntegral_eq_zero_imp_aux hL
      ((contDiff_deriv_time_aux hη_t t).sub hrhs_cd)
      (fun x n ↦ by simp [periodic_deriv_time_aux L hper t x n, hrhs_per x n]) hzero
    intro x
    exact sub_eq_zero.mp (heq0 x)

/-- Conservative mass invariance for the 2D Cahn–Hilliard PDE: `boxFourierIntegral L (η t) 0`
(the total spatial integral of `η`) is constant in time. -/
theorem ch_mass_conserved {L M κ W : ℝ} (hL : 0 < L)
    {η : ℝ → (Fin 2 → ℝ) → ℝ}
    (hη_t : ContDiff ℝ 1 (Function.uncurry η))
    (hη_x : ∀ t, ContDiff ℝ 4 (η t))
    (hper : ∀ t x (n : Fin 2 → ℤ), η t (fun i ↦ x i + (n i : ℝ) * L) = η t x)
    (hpde : ∀ t (x : Fin 2 → ℝ),
      deriv (fun τ ↦ η τ x) t =
        M * boxLaplacian (fun y ↦ -κ * boxLaplacian (η t) y +
          2 * W * (η t y - 3 * η t y ^ 2 + 2 * η t y ^ 3)) x)
    (t₁ t₂ : ℝ) :
    boxFourierIntegral L (η t₁) 0 = boxFourierIntegral L (η t₂) 0 := by
  let cL : ℕ → ℝ := fun α ↦ if α = 1 then 2 * M * W else if α = 2 then -M * κ else 0
  let cN : ℕ → ℝ := fun β ↦ if β = 1 then 2 * M * W else 0
  let f : ℕ → ℝ → ℝ := fun _ u ↦ -3 * u ^ 2 + 2 * u ^ 3
  refine polyLaplacian_zeroMode_const hL 2 1 cL cN (by simp [cL]) (by simp [cN]) f
    hη_t (fun t ↦ (hη_x t).of_le (by norm_num)) hper
    (fun β _ ↦ (contDiff_const.mul (contDiff_id.pow 2)).add
      (contDiff_const.mul (contDiff_id.pow 3)))
    (fun t x ↦ ?_) t₁ t₂
  rw [hpde t x]
  exact congrFun (ch_pde_rhs_eq_polyLaplacian M κ W (hη_x t)) x

/-- Nonpositivity of the 2D Cahn–Hilliard linear Fourier symbol for `M, κ, W, kSq ≥ 0`. -/
theorem chLinearSymbol_nonpos {M κ W kSq : ℝ}
    (hM : 0 ≤ M) (hκ : 0 ≤ κ) (hW : 0 ≤ W) (hk : 0 ≤ kSq) :
    chLinearSymbol M κ W kSq ≤ 0 := by
  rw [chLinearSymbol_apply]
  have hpos : 0 ≤ κ * kSq ^ 2 + 2 * W * kSq := by positivity
  nlinarith

/-- Characterization of zero modes for the 2D Cahn–Hilliard linear symbol when `M > 0`, `W > 0`,
and `κ ≥ 0`: `chLinearSymbol M κ W kSq = 0 ↔ kSq = 0`. -/
theorem chLinearSymbol_eq_zero_iff {M κ W kSq : ℝ}
    (hM : 0 < M) (hκ : 0 ≤ κ) (hW : 0 < W) (hk : 0 ≤ kSq) :
    chLinearSymbol M κ W kSq = 0 ↔ kSq = 0 := by
  rw [chLinearSymbol_apply]
  constructor
  · intro h
    have hsum : κ * kSq ^ 2 + 2 * W * kSq = 0 := by nlinarith
    have h1 : 0 ≤ κ * kSq ^ 2 := by positivity
    have h2 : 0 ≤ 2 * W * kSq := by positivity
    have h2z : 2 * W * kSq = 0 := by linarith
    exact (mul_eq_zero.mp h2z).resolve_left (by linarith)
  · rintro rfl
    simp

/-- Quartic stiffness lower bound `M * κ * kSq^2 ≤ |chLinearSymbol M κ W kSq|` for
`M, κ, W, kSq ≥ 0`. -/
theorem chLinearSymbol_quartic_stiffness {M κ W kSq : ℝ}
    (hM : 0 ≤ M) (hκ : 0 ≤ κ) (hW : 0 ≤ W) (hk : 0 ≤ kSq) :
    M * κ * kSq ^ 2 ≤ |chLinearSymbol M κ W kSq| := by
  have hle := chLinearSymbol_nonpos hM hκ hW hk
  rw [abs_of_nonpos hle, chLinearSymbol_apply]
  have h2W : 0 ≤ 2 * M * W * kSq := by positivity
  nlinarith

/-- Unconditional linear mode contraction `|T_{linear, q}| ≤ 1` for the 2D Cahn–Hilliard linear
symbol across all three time-marching schemes (`imex`, `ifScheme`, `etd`) for `M, κ, W, h ≥ 0`. -/
theorem ch_linear_mode_contraction {N : ℕ} (scheme : SpectralSchemeKind)
    {L M κ W h : ℝ} (hM : 0 ≤ M) (hκ : 0 ≤ κ) (hW : 0 ≤ W) (hh : 0 ≤ h)
    (q : ZMod N × ZMod N) :
    |spectralLinearMult scheme h (chDiscreteLinearOp L N M κ W) q| ≤ 1 := by
  have hLk : chDiscreteLinearOp L N M κ W q ≤ 0 :=
    chLinearSymbol_nonpos hM hκ hW (discreteWaveNumberSq2D_nonneg L N q)
  have hb := spectralLinearMult_bounds_of_nonpos scheme hh hLk
  rw [abs_of_nonneg hb.1]
  exact hb.2

/-- **Exact preservation of homogeneous equilibria (`main.tex`, Section 4.1)**: at $k^2 = 0$, both
`chLinearSymbol` and `chNonlinearSymbol` vanish, so every constant field $\eta \equiv c$
(including $\eta_0 = 0.4, 0.5, 0.6$) is an exact stationary fixed point of `discreteSpectralStep`
for all three schemes (`imex`, `ifScheme`, `etd`). -/
theorem ch_homogeneous_equilibrium {N : ℕ} [NeZero N] (scheme : SpectralSchemeKind)
    (L M κ W h c : ℝ) :
    chLinearSymbol M κ W 0 = 0 ∧
      (∀ F_nl : ℂ, chNonlinearSymbol M W 0 F_nl = 0) ∧
      discreteSpectralStep scheme h (chDiscreteLinearOp L N M κ W)
        (chDiscreteNonlinOp L M W) (fun _ ↦ c) = fun _ ↦ c := by
  refine ⟨by simp [chLinearSymbol_apply], fun F_nl ↦ by simp [chNonlinearSymbol_apply], ?_⟩
  have hzero_k : discreteWaveNumberSq2D L N 0 = 0 := by
    simp only [discreteWaveNumberSq2D_apply, Prod.fst_zero, Prod.snd_zero, discreteWaveNumber_apply,
      discreteSignedFreq_zero, Int.cast_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
  have hL0 : chDiscreteLinearOp L N M κ W 0 = 0 := by
    rw [chDiscreteLinearOp_def, hzero_k, chLinearSymbol_apply]
    ring
  have hmode :
      discreteSpectralModeUpdate scheme h (chDiscreteLinearOp L N M κ W)
        (chDiscreteNonlinOp L M W) (fun _ ↦ c) =
      ZMod.dft2D (fun _ : ZMod N × ZMod N ↦ (c : ℂ)) := by
    ext q
    rw [discreteSpectralModeUpdate_def, dft2D_const_aux c]
    by_cases hq : q = 0
    · subst hq
      have hN0 : chDiscreteNonlinOp L M W (fun _ : ZMod N × ZMod N ↦ c) 0 = 0 := by
        rw [chDiscreteNonlinOp_def, hzero_k, chNonlinearSymbol_apply]
        simp
      rw [spectralLinearMult_eq_one_of_zero scheme h hL0, hN0]
      simp
    · have hN_q : chDiscreteNonlinOp L M W (fun _ : ZMod N × ZMod N ↦ c) q = 0 := by
        have hconst_nl :
            (fun p : ZMod N × ZMod N ↦ ((-3 * c ^ 2 + 2 * c ^ 3 : ℝ) : ℂ)) =
              fun _ : ZMod N × ZMod N ↦ ((-3 * c ^ 2 + 2 * c ^ 3 : ℝ) : ℂ) := by rfl
        rw [chDiscreteNonlinOp_def, hconst_nl, dft2D_const_aux (-3 * c ^ 2 + 2 * c ^ 3)]
        simp [hq]
      simp [hq, hN_q]
  ext p
  rw [discreteSpectralStep_def, hmode, ZMod.dft2D.symm_apply_apply, Complex.ofReal_re]

/-! ### 2. Discrete $L_2$-Error and Parseval Identity (`main.tex`, line 391) -/

/-- Discrete normalized $L_2$-error $\norm{\eta - \eta_r}_2 / N^2$ on an $N \times N$ periodic
grid (`main.tex`, line 391, Tables I and II). -/
noncomputable def discreteL2Error (N : ℕ) [NeZero N] (η η_r : ZMod N × ZMod N → ℝ) : ℝ :=
  Real.sqrt (∑ p : ZMod N × ZMod N, (η p - η_r p) ^ 2) / ((N : ℝ) ^ 2)

/-- Definitional formula for `discreteL2Error`. -/
theorem discreteL2Error_def (N : ℕ) [NeZero N] (η η_r : ZMod N × ZMod N → ℝ) :
    discreteL2Error N η η_r =
      Real.sqrt (∑ p : ZMod N × ZMod N, (η p - η_r p) ^ 2) / ((N : ℝ) ^ 2) := by rfl

/-- Evaluation formula for `discreteL2Error`. -/
@[simp, grind =]
theorem discreteL2Error_apply (N : ℕ) [NeZero N] (η η_r : ZMod N × ZMod N → ℝ) :
    discreteL2Error N η η_r =
      Real.sqrt (∑ p : ZMod N × ZMod N, (η p - η_r p) ^ 2) / ((N : ℝ) ^ 2) := by rfl

/-- Nonnegativity of `discreteL2Error`. -/
theorem discreteL2Error_nonneg (N : ℕ) [NeZero N] (η η_r : ZMod N × ZMod N → ℝ) :
    0 ≤ discreteL2Error N η η_r := by
  rw [discreteL2Error_apply]
  positivity

/-- Definiteness of `discreteL2Error` for nonempty grids (`[NeZero N]`):
`discreteL2Error N η η_r = 0 ↔ η = η_r`. -/
theorem discreteL2Error_eq_zero_iff {N : ℕ} [NeZero N] (η η_r : ZMod N × ZMod N → ℝ) :
    discreteL2Error N η η_r = 0 ↔ η = η_r := by
  have hN_ne : ((N : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [discreteL2Error_apply, div_eq_zero_iff, or_iff_left hN_ne,
    Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [sub_eq_zero, funext_iff]

/-- Triangle inequality for `discreteL2Error`. -/
theorem discreteL2Error_triangle (N : ℕ) [NeZero N] (η₁ η₂ η₃ : ZMod N × ZMod N → ℝ) :
    discreteL2Error N η₁ η₃ ≤ discreteL2Error N η₁ η₂ + discreteL2Error N η₂ η₃ := by
  let u : EuclideanSpace ℝ (ZMod N × ZMod N) := WithLp.toLp 2 (fun p ↦ η₁ p - η₂ p)
  let v : EuclideanSpace ℝ (ZMod N × ZMod N) := WithLp.toLp 2 (fun p ↦ η₂ p - η₃ p)
  have hu : ‖u‖ = Real.sqrt (∑ p : ZMod N × ZMod N, (η₁ p - η₂ p) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [u, Real.norm_eq_abs, sq_abs]
  have hv : ‖v‖ = Real.sqrt (∑ p : ZMod N × ZMod N, (η₂ p - η₃ p) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [v, Real.norm_eq_abs, sq_abs]
  have huv : ‖u + v‖ = Real.sqrt (∑ p : ZMod N × ZMod N, (η₁ p - η₃ p) ^ 2) := by
    have hsum_eq :
        (∑ p : ZMod N × ZMod N, ‖(u + v) p‖ ^ 2) =
          ∑ p : ZMod N × ZMod N, (η₁ p - η₃ p) ^ 2 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [u, v, Real.norm_eq_abs, sq_abs]
    rw [EuclideanSpace.norm_eq, hsum_eq]
  rw [discreteL2Error_apply, discreteL2Error_apply, discreteL2Error_apply, ← hu, ← hv, ← huv,
    ← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le u v) (sq_nonneg _)

/-- **Parseval–Plancherel Fourier representation of `discreteL2Error`**: on an $N \times N$ grid,
`discreteL2Error N η η_r` equals
$\sqrt{\sum_q \|\widehat{\eta}_q - \widehat{\eta}_{r,q}\|^2} / N^3$. -/
theorem discreteL2Error_eq_dft2D {N : ℕ} [NeZero N] (η η_r : ZMod N × ZMod N → ℝ) :
    discreteL2Error N η η_r =
      Real.sqrt (∑ q : ZMod N × ZMod N,
        ‖ZMod.dft2D (fun p ↦ (η p : ℂ)) q - ZMod.dft2D (fun p ↦ (η_r p : ℂ)) q‖ ^ 2) /
        ((N : ℝ) ^ 3) := by
  let X : ZMod N × ZMod N → ℂ := fun p ↦ ((η p - η_r p : ℝ) : ℂ)
  have hdft_sub (q : ZMod N × ZMod N) :
      ZMod.dft2D (fun p ↦ (η p : ℂ)) q - ZMod.dft2D (fun p ↦ (η_r p : ℂ)) q = ZMod.dft2D X q := by
    have hfun : (fun p : ZMod N × ZMod N ↦ (η p : ℂ)) - (fun p ↦ (η_r p : ℂ)) = X := by
      ext p; simp [X]
    rw [← hfun, map_sub]
    rfl
  have hparseval := ZMod.sum_norm_dft2D_sq_eq X
  have hnorm_X :
      (∑ p : ZMod N × ZMod N, ‖X p‖ ^ 2) = ∑ p : ZMod N × ZMod N, (η p - η_r p) ^ 2 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [X]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hnorm_X] at hparseval
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp_rw [hdft_sub]
  rw [hparseval, show ((N : ℝ) * (N : ℝ)) * ∑ p : ZMod N × ZMod N, (η p - η_r p) ^ 2 =
      ((N : ℝ) ^ 2) * ∑ p : ZMod N × ZMod N, (η p - η_r p) ^ 2 by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hN_nn, discreteL2Error_apply]
  field_simp [hN_ne]

end CahnHilliard

/-! ### 3. 2D Phase-Field Crystal (PFC) Spectral Model (Section 4.2) -/

section PhaseFieldCrystal

/-- Linear Fourier symbol $\widetilde{\mathcal{L}}_{\vb*{k}} = -M k^2 (k^4 - 2 k^2 + 1 + r)$ of
the 2D Phase-Field Crystal equation (`main.tex`, eq. 409, line 415). -/
def pfcLinearSymbol (M r kSq : ℝ) : ℝ :=
  -M * kSq * (kSq ^ 2 - 2 * kSq + 1 + r)

/-- Definitional formula for `pfcLinearSymbol`. -/
theorem pfcLinearSymbol_def (M r kSq : ℝ) :
    pfcLinearSymbol M r kSq = -M * kSq * (kSq ^ 2 - 2 * kSq + 1 + r) := by rfl

/-- Evaluation formula for `pfcLinearSymbol`. -/
@[simp, grind =]
theorem pfcLinearSymbol_apply (M r kSq : ℝ) :
    pfcLinearSymbol M r kSq = -M * kSq * (kSq ^ 2 - 2 * kSq + 1 + r) := by rfl

/-- Nonlinear Fourier forcing symbol
$\widetilde{\mathcal{N}}_{\vb*{k}}(\eta) = -M k^2 \mathcal{F}\{\eta^3\}_{\vb*{k}}$ of the 2D
Phase-Field Crystal equation (`main.tex`, eq. 410, line 418). -/
def pfcNonlinearSymbol (M kSq : ℝ) (F_cube : ℂ) : ℂ :=
  -(M : ℂ) * (kSq : ℂ) * F_cube

/-- Definitional formula for `pfcNonlinearSymbol`. -/
theorem pfcNonlinearSymbol_def (M kSq : ℝ) (F_cube : ℂ) :
    pfcNonlinearSymbol M kSq F_cube = -(M : ℂ) * (kSq : ℂ) * F_cube := by rfl

/-- Evaluation formula for `pfcNonlinearSymbol`. -/
@[simp, grind =]
theorem pfcNonlinearSymbol_apply (M kSq : ℝ) (F_cube : ℂ) :
    pfcNonlinearSymbol M kSq F_cube = -(M : ℂ) * (kSq : ℂ) * F_cube := by rfl

/-- Discrete 2D grid linear operator `Loperator_k` for the PFC equation (`main.tex`, line 415). -/
noncomputable def pfcDiscreteLinearOp (L : ℝ) (N : ℕ) (M r : ℝ)
    (q : ZMod N × ZMod N) : ℝ :=
  pfcLinearSymbol M r (discreteWaveNumberSq2D L N q)

/-- Definitional formula for `pfcDiscreteLinearOp`. -/
theorem pfcDiscreteLinearOp_def (L : ℝ) (N : ℕ) (M r : ℝ) (q : ZMod N × ZMod N) :
    pfcDiscreteLinearOp L N M r q =
      pfcLinearSymbol M r (discreteWaveNumberSq2D L N q) := by rfl

/-- Discrete 2D grid nonlinear operator `Noperator_func(n)` for the PFC equation
(`main.tex`, lines 417–418). -/
noncomputable def pfcDiscreteNonlinOp {N : ℕ} [NeZero N] (L M : ℝ)
    (u : ZMod N × ZMod N → ℝ) (q : ZMod N × ZMod N) : ℂ :=
  pfcNonlinearSymbol M (discreteWaveNumberSq2D L N q)
    (ZMod.dft2D (fun p ↦ ((u p ^ 3 : ℝ) : ℂ)) q)

/-- Definitional formula for `pfcDiscreteNonlinOp`. -/
theorem pfcDiscreteNonlinOp_def {N : ℕ} [NeZero N] (L M : ℝ)
    (u : ZMod N × ZMod N → ℝ) (q : ZMod N × ZMod N) :
    pfcDiscreteNonlinOp L M u q =
      pfcNonlinearSymbol M (discreteWaveNumberSq2D L N q)
        (ZMod.dft2D (fun p ↦ ((u p ^ 3 : ℝ) : ℂ)) q) := by rfl

/-- Benchmark undercooling parameter $r = -0.25$ in Section 4.2 (`main.tex`, line 398). -/
noncomputable def pfcPaperR : ℝ := -(1 / 4 : ℝ)

/-- Definitional value of `pfcPaperR`. -/
theorem pfcPaperR_def : pfcPaperR = -(1 / 4 : ℝ) := by rfl

/-- Benchmark mobility parameter $M = 1.0$ in Section 4.2 (`main.tex`, line 399). -/
def pfcPaperM : ℝ := 1

/-- Definitional value of `pfcPaperM`. -/
theorem pfcPaperM_def : pfcPaperM = 1 := by rfl

/-- Benchmark initial mean density $\eta_0 = -0.085$ producing the lamellar phase in Section 4.2
(`main.tex`, line 423). -/
noncomputable def pfcLamellarMean : ℝ := -(17 / 200 : ℝ)

/-- Definitional value of `pfcLamellarMean`. -/
theorem pfcLamellarMean_def : pfcLamellarMean = -(17 / 200 : ℝ) := by rfl

/-- Benchmark initial mean density $\eta_0 = -0.285$ producing the ordered crystalline phase in
Section 4.2 (`main.tex`, lines 402, 423). -/
noncomputable def pfcCrystalMean : ℝ := -(57 / 200 : ℝ)

/-- Definitional value of `pfcCrystalMean`. -/
theorem pfcCrystalMean_def : pfcCrystalMean = -(57 / 200 : ℝ) := by rfl

/-- Identification of `pfcLinearSymbol` with `polyLaplacianLinearSymbol` of order $A = 3$. -/
theorem pfcLinearSymbol_eq_polyLaplacian (M r kSq : ℝ) :
    pfcLinearSymbol M r kSq =
      polyLaplacianLinearSymbol 3
        (fun α ↦ if α = 1 then M * (1 + r) else if α = 2 then 2 * M else if α = 3 then M else 0)
        kSq := by
  rw [pfcLinearSymbol_apply, polyLaplacianLinearSymbol_apply,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp
  ring

/-- Identification of `pfcNonlinearSymbol` with `polyLaplacianNonlinearSymbol` of order $B = 1$. -/
theorem pfcNonlinearSymbol_eq_polyLaplacian (M kSq : ℝ) (F_cube : ℂ) :
    pfcNonlinearSymbol M kSq F_cube =
      polyLaplacianNonlinearSymbol 1
        (fun β ↦ if β = 1 then M else 0) kSq (fun _ ↦ F_cube) := by
  rw [pfcNonlinearSymbol_apply, polyLaplacianNonlinearSymbol_apply,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp

private theorem pfc_pde_rhs_eq_polyLaplacian (M r : ℝ) {f : (Fin 2 → ℝ) → ℝ}
    (hf : ContDiff ℝ 6 f) :
    (fun x : Fin 2 → ℝ ↦
      M * boxLaplacian (fun y ↦ boxLaplacian (boxLaplacian f) y +
        2 * boxLaplacian f y + (1 + r) * f y + f y ^ 3) x) =
    fun x : Fin 2 → ℝ ↦
      (∑ α ∈ Finset.range 4,
        (if α = 1 then M * (1 + r) else if α = 2 then 2 * M else if α = 3 then M else 0) *
          boxLaplacian^[α] f x) +
      (∑ β ∈ Finset.range 2,
        (if β = 1 then M else 0) * boxLaplacian^[β] (fun y ↦ f y ^ 3) x) := by
  have hf4 : ContDiff ℝ 4 f := hf.of_le (by norm_num)
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hlap1 : ContDiff ℝ 4 (boxLaplacian f) :=
    contDiff_boxLaplacian_aux (k := 4) (by simpa using hf)
  have hlap2 : ContDiff ℝ 2 (boxLaplacian (boxLaplacian f)) :=
    contDiff_boxLaplacian_aux (k := 2) (by simpa using hlap1)
  have hlap1_2 : ContDiff ℝ 2 (boxLaplacian f) := hlap1.of_le (by norm_num)
  have hcube : ContDiff ℝ 2 (fun y ↦ f y ^ 3) := hf2.pow 3
  have hinner_eq :
      (fun y ↦ boxLaplacian (boxLaplacian f) y + 2 * boxLaplacian f y +
        (1 + r) * f y + f y ^ 3) =
      ((boxLaplacian (boxLaplacian f) + (2 : ℝ) • boxLaplacian f) +
        (1 + r) • f) + (fun y ↦ f y ^ 3) := by
    ext y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hadd1 :
      boxLaplacian (((boxLaplacian (boxLaplacian f) + (2 : ℝ) • boxLaplacian f) +
        (1 + r) • f) + (fun y ↦ f y ^ 3)) =
      boxLaplacian ((boxLaplacian (boxLaplacian f) + (2 : ℝ) • boxLaplacian f) +
        (1 + r) • f) + boxLaplacian (fun y ↦ f y ^ 3) :=
    boxLaplacian_add_aux
      ((hlap2.add (hlap1_2.const_smul (2 : ℝ))).add (hf2.const_smul (1 + r))) hcube
  have hadd2 :
      boxLaplacian ((boxLaplacian (boxLaplacian f) + (2 : ℝ) • boxLaplacian f) +
        (1 + r) • f) =
      boxLaplacian (boxLaplacian (boxLaplacian f) + (2 : ℝ) • boxLaplacian f) +
        boxLaplacian ((1 + r) • f) :=
    boxLaplacian_add_aux (hlap2.add (hlap1_2.const_smul (2 : ℝ))) (hf2.const_smul (1 + r))
  have hadd3 :
      boxLaplacian (boxLaplacian (boxLaplacian f) + (2 : ℝ) • boxLaplacian f) =
      boxLaplacian (boxLaplacian (boxLaplacian f)) +
        boxLaplacian ((2 : ℝ) • boxLaplacian f) :=
    boxLaplacian_add_aux hlap2 (hlap1_2.const_smul (2 : ℝ))
  rw [hinner_eq, hadd1, hadd2, hadd3,
    boxLaplacian_smul_aux (2 : ℝ) hlap1_2, boxLaplacian_smul_aux (1 + r) hf2]
  ext x
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_ne_one, ↓reduceIte, OfNat.zero_ne_ofNat,
    Nat.succ_ne_self, Nat.reduceEqDiff, zero_mul, zero_add]
  ring

/-- **Two-way Fourier equivalence for the 2D Phase-Field Crystal PDE (`main.tex`, eqs. 120,
409–410)**: a smooth $L$-periodic 2D field $\eta$ solves
$\partial_t \eta = M \Delta(\Delta^2 \eta + 2 \Delta \eta + (1 + r)\eta + \eta^3)$ at time $t$ if
and only if every Fourier mode $m \in \mathbb{Z}^2$ satisfies the decoupled modal ODE with
symbols `pfcLinearSymbol` and `pfcNonlinearSymbol`. -/
theorem pfc_pde_iff_spectral_ode {L M r : ℝ} (hL : 0 < L)
    {η : ℝ → (Fin 2 → ℝ) → ℝ}
    (hη_t : ContDiff ℝ 3 (Function.uncurry η))
    (hη_x : ∀ t, ContDiff ℝ 8 (η t))
    (hper : ∀ t x (n : Fin 2 → ℤ), η t (fun i ↦ x i + (n i : ℝ) * L) = η t x)
    (t : ℝ) :
    (∀ x : Fin 2 → ℝ,
      deriv (fun τ ↦ η τ x) t =
        M * boxLaplacian (fun y ↦ boxLaplacian (boxLaplacian (η t)) y +
          2 * boxLaplacian (η t) y + (1 + r) * η t y + η t y ^ 3) x) ↔
    (∀ m : Fin 2 → ℤ,
      HasDerivAt (fun τ ↦ boxFourierIntegral L (η τ) m)
        ((pfcLinearSymbol M r (PeriodicBox.freqSq (fun _ ↦ L) m) : ℂ) *
            boxFourierIntegral L (η t) m +
          pfcNonlinearSymbol M (PeriodicBox.freqSq (fun _ ↦ L) m)
            (boxFourierIntegral L (fun x ↦ η t x ^ 3) m)) t) := by
  let cL : ℕ → ℝ :=
    fun α ↦ if α = 1 then M * (1 + r) else if α = 2 then 2 * M else if α = 3 then M else 0
  let cN : ℕ → ℝ := fun β ↦ if β = 1 then M else 0
  let f : ℕ → ℝ → ℝ := fun _ u ↦ u ^ 3
  have hη_t1 : ContDiff ℝ 1 (Function.uncurry η) := hη_t.of_le (by norm_num)
  have hη_x6 : ContDiff ℝ (2 * max 3 1) (η t) := (hη_x t).of_le (by norm_num)
  have hf_reg : ∀ β : ℕ, β ≤ 1 → ContDiff ℝ ((2 * β : ℕ)) (f β) := fun β _ ↦ contDiff_id.pow 3
  have hrhs_eq := pfc_pde_rhs_eq_polyLaplacian M r hη_x6
  constructor
  · intro hpde m
    have hpde' : ∀ x : Fin 2 → ℝ,
        deriv (fun τ ↦ η τ x) t =
          ∑ α ∈ Finset.range 4, cL α * boxLaplacian^[α] (η t) x +
          ∑ β ∈ Finset.range 2, cN β * boxLaplacian^[β] (fun y ↦ f β (η t y)) x := by
      intro x
      rw [hpde x]
      exact congrFun hrhs_eq x
    have hspec := polyLaplacian_spectral_ode hL 3 1 cL cN f hη_t1 hη_x6 (hper t) hf_reg hpde' m
    dsimp only [cN, f] at hspec
    rw [← pfcLinearSymbol_eq_polyLaplacian, ← pfcNonlinearSymbol_eq_polyLaplacian] at hspec
    exact hspec
  · intro hmodes
    let rhs : (Fin 2 → ℝ) → ℝ := fun x ↦
      M * boxLaplacian (fun y ↦ boxLaplacian (boxLaplacian (η t)) y +
        2 * boxLaplacian (η t) y + (1 + r) * η t y + η t y ^ 3) x
    have hrhs_cd : ContDiff ℝ 2 rhs := by
      have hf8 : ContDiff ℝ 8 (η t) := hη_x t
      have hf6 : ContDiff ℝ 6 (η t) := hf8.of_le (by norm_num)
      have hf4 : ContDiff ℝ 4 (η t) := hf8.of_le (by norm_num)
      have hlap1 : ContDiff ℝ 6 (boxLaplacian (η t)) :=
        contDiff_boxLaplacian_aux (k := 6) (by simpa using hf8)
      have hlap2 : ContDiff ℝ 4 (boxLaplacian (boxLaplacian (η t))) :=
        contDiff_boxLaplacian_aux (k := 4) (by simpa using hlap1)
      have hlap1_4 : ContDiff ℝ 4 (boxLaplacian (η t)) := hlap1.of_le (by norm_num)
      have hinner4 : ContDiff ℝ 4
          (fun y ↦ boxLaplacian (boxLaplacian (η t)) y +
            2 * boxLaplacian (η t) y + (1 + r) * η t y + η t y ^ 3) :=
        ((hlap2.add (contDiff_const.mul hlap1_4)).add (contDiff_const.mul hf4)).add (hf4.pow 3)
      exact contDiff_const.mul (contDiff_boxLaplacian_aux (k := 2) (by simpa using hinner4))
    have hrhs_per : ∀ x (n : Fin 2 → ℤ), rhs (fun i ↦ x i + (n i : ℝ) * L) = rhs x := by
      intro x n
      dsimp only [rhs]
      congr 1
      refine periodic_boxLaplacian_aux L ?_ ?_ x n
      · have hf6 : ContDiff ℝ 6 (η t) := (hη_x t).of_le (by norm_num)
        have hf4 : ContDiff ℝ 4 (η t) := hf6.of_le (by norm_num)
        have hf2 : ContDiff ℝ 2 (η t) := hf6.of_le (by norm_num)
        have hlap1 : ContDiff ℝ 4 (boxLaplacian (η t)) :=
          contDiff_boxLaplacian_aux (k := 4) (by simpa using hf6)
        have hlap2 : ContDiff ℝ 2 (boxLaplacian (boxLaplacian (η t))) :=
          contDiff_boxLaplacian_aux (k := 2) (by simpa using hlap1)
        exact ((hlap2.add (contDiff_const.mul (hlap1.of_le (by norm_num)))).add
          (contDiff_const.mul hf2)).add (hf2.pow 3)
      · intro y k
        have hf4 : ContDiff ℝ 4 (η t) := (hη_x t).of_le (by norm_num)
        have hf2 : ContDiff ℝ 2 (η t) := hf4.of_le (by norm_num)
        have hlap1_per := periodic_boxLaplacian_aux L hf2 (hper t) y k
        have hlap2_per := periodic_boxLaplacian_aux L
          (contDiff_boxLaplacian_aux (k := 2) (by simpa using hf4))
          (periodic_boxLaplacian_aux L hf2 (hper t)) y k
        simp only [hlap1_per, hlap2_per, hper t y k]
    have hzero : ∀ m : Fin 2 → ℤ,
        boxFourierIntegral L (fun x ↦ deriv (fun τ ↦ η τ x) t - rhs x) m = 0 := by
      intro m
      have hd1 := hasDerivAt_boxFourierIntegral_aux hL hη_t1 t m
      have hdt_hat :
          boxFourierIntegral L (fun x ↦ deriv (fun τ ↦ η τ x) t) m =
            (pfcLinearSymbol M r (PeriodicBox.freqSq (fun _ ↦ L) m) : ℂ) *
                boxFourierIntegral L (η t) m +
              pfcNonlinearSymbol M (PeriodicBox.freqSq (fun _ ↦ L) m)
                (boxFourierIntegral L (fun x ↦ η t x ^ 3) m) :=
        hd1.unique (hmodes m)
      have hrhs_hat :
          boxFourierIntegral L rhs m =
            (pfcLinearSymbol M r (PeriodicBox.freqSq (fun _ ↦ L) m) : ℂ) *
                boxFourierIntegral L (η t) m +
              pfcNonlinearSymbol M (PeriodicBox.freqSq (fun _ ↦ L) m)
                (boxFourierIntegral L (fun x ↦ η t x ^ 3) m) := by
        let ψ : ℝ → (Fin 2 → ℝ) → ℝ := fun τ x ↦ η t x + τ * rhs x
        have hψ_t : ContDiff ℝ 1 (Function.uncurry ψ) := by
          have h1 : ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ η t p.2) :=
            ((hη_x t).of_le (by norm_num)).comp contDiff_snd
          have h2 : ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ p.1 * rhs p.2) :=
            contDiff_fst.mul ((hrhs_cd.of_le (by norm_num)).comp contDiff_snd)
          exact h1.add h2
        have hψ0 : ψ 0 = η t := by ext y; simp [ψ]
        have hdt0 (x : Fin 2 → ℝ) : HasDerivAt (fun τ ↦ ψ τ x) (rhs x) 0 := by
          simpa [ψ] using ((hasDerivAt_id (0 : ℝ)).mul_const (rhs x)).const_add (η t x)
        have hψ_pde : ∀ x : Fin 2 → ℝ,
            deriv (fun τ ↦ ψ τ x) 0 =
              ∑ α ∈ Finset.range 4, cL α * boxLaplacian^[α] (ψ 0) x +
              ∑ β ∈ Finset.range 2, cN β * boxLaplacian^[β] (fun y ↦ f β (ψ 0 y)) x := by
          intro x
          rw [(hdt0 x).deriv, hψ0]
          exact congrFun hrhs_eq x
        have hd_lhs := hasDerivAt_boxFourierIntegral_aux hL hψ_t 0 m
        have hdt0_fun : (fun x ↦ deriv (fun τ ↦ ψ τ x) 0) = rhs := funext fun x ↦ (hdt0 x).deriv
        rw [hdt0_fun] at hd_lhs
        have hd_rhs := polyLaplacian_spectral_ode hL 3 1 cL cN f hψ_t
          (by simpa [hψ0] using hη_x6) (by simpa [hψ0] using hper t) hf_reg hψ_pde m
        dsimp only [cN, f] at hd_rhs
        rw [hψ0, ← pfcLinearSymbol_eq_polyLaplacian,
          ← pfcNonlinearSymbol_eq_polyLaplacian] at hd_rhs
        exact hd_lhs.unique hd_rhs
      have hsub : (fun x ↦ deriv (fun τ ↦ η τ x) t - rhs x) =
          (fun x ↦ deriv (fun τ ↦ η τ x) t) + ((-1 : ℝ) • rhs) := by
        ext x; simp [sub_eq_add_neg]
      have hint1 := integrableOn_boxDomain_aux L (contDiff_deriv_time_aux hη_t t).continuous
      have hint2 : IntegrableOn ((-1 : ℝ) • rhs)
          (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume :=
        integrableOn_boxDomain_aux L (hrhs_cd.const_smul (-1 : ℝ)).continuous
      rw [hsub, boxFourierIntegral_add L hint1 hint2 m, boxFourierIntegral_smul, hdt_hat, hrhs_hat]
      push_cast
      ring
    have heq0 := boxFourierIntegral_eq_zero_imp_aux hL
      ((contDiff_deriv_time_aux hη_t t).sub hrhs_cd)
      (fun x n ↦ by simp [periodic_deriv_time_aux L hper t x n, hrhs_per x n]) hzero
    intro x
    exact sub_eq_zero.mp (heq0 x)

/-- Conservative mass invariance for the 2D Phase-Field Crystal PDE:
`boxFourierIntegral L (η t) 0` is constant in time. -/
theorem pfc_mass_conserved {L M r : ℝ} (hL : 0 < L)
    {η : ℝ → (Fin 2 → ℝ) → ℝ}
    (hη_t : ContDiff ℝ 1 (Function.uncurry η))
    (hη_x : ∀ t, ContDiff ℝ 6 (η t))
    (hper : ∀ t x (n : Fin 2 → ℤ), η t (fun i ↦ x i + (n i : ℝ) * L) = η t x)
    (hpde : ∀ t (x : Fin 2 → ℝ),
      deriv (fun τ ↦ η τ x) t =
        M * boxLaplacian (fun y ↦ boxLaplacian (boxLaplacian (η t)) y +
          2 * boxLaplacian (η t) y + (1 + r) * η t y + η t y ^ 3) x)
    (t₁ t₂ : ℝ) :
    boxFourierIntegral L (η t₁) 0 = boxFourierIntegral L (η t₂) 0 := by
  let cL : ℕ → ℝ :=
    fun α ↦ if α = 1 then M * (1 + r) else if α = 2 then 2 * M else if α = 3 then M else 0
  let cN : ℕ → ℝ := fun β ↦ if β = 1 then M else 0
  let f : ℕ → ℝ → ℝ := fun _ u ↦ u ^ 3
  refine polyLaplacian_zeroMode_const hL 3 1 cL cN (by simp [cL]) (by simp [cN]) f
    hη_t hη_x hper (fun _ _ ↦ contDiff_id.pow 3) (fun t x ↦ ?_) t₁ t₂
  rw [hpde t x]
  exact congrFun (pfc_pde_rhs_eq_polyLaplacian M r (hη_x t)) x

/-- Completed-square dispersion factorization
`pfcLinearSymbol M r kSq = -M * kSq * ((kSq - 1)^2 + r)`. -/
theorem pfcLinearSymbol_factor (M r kSq : ℝ) :
    pfcLinearSymbol M r kSq = -M * kSq * ((kSq - 1) ^ 2 + r) := by
  rw [pfcLinearSymbol_apply]
  ring

/-- Linear stability above the melting point (`r ≥ 0`): `pfcLinearSymbol M r kSq ≤ 0` for all
`M ≥ 0`, `r ≥ 0`, and `kSq ≥ 0`. -/
theorem pfcLinearSymbol_nonpos_of_nonneg {M r kSq : ℝ}
    (hM : 0 ≤ M) (hr : 0 ≤ r) (hk : 0 ≤ kSq) :
    pfcLinearSymbol M r kSq ≤ 0 := by
  rw [pfcLinearSymbol_factor]
  have hMk : 0 ≤ M * kSq := mul_nonneg hM hk
  have hpos : 0 ≤ (kSq - 1) ^ 2 + r := by positivity
  nlinarith

/-- **Morphological instability band (`-1 < r < 0`)**: for `M > 0`, `-1 < r < 0`, and `kSq > 0`,
a mode is linearly unstable (`0 < pfcLinearSymbol M r kSq`) if and only if $k^2$ lies strictly
inside the finite-wavelength instability band $(1 - \sqrt{-r},\, 1 + \sqrt{-r}) \subset (0, 2)$. -/
theorem pfcLinearSymbol_pos_iff_band {M r kSq : ℝ}
    (hM : 0 < M) (hr_gt : -1 < r) (hr_lt : r < 0) (hk : 0 < kSq) :
    0 < pfcLinearSymbol M r kSq ↔
      1 - Real.sqrt (-r) < kSq ∧ kSq < 1 + Real.sqrt (-r) := by
  rw [pfcLinearSymbol_factor]
  have hMk : 0 < M * kSq := mul_pos hM hk
  have hneg_r : 0 < -r := by linarith
  have hsqrt_pos : 0 < Real.sqrt (-r) := Real.sqrt_pos.mpr hneg_r
  have hsq : Real.sqrt (-r) ^ 2 = -r := Real.sq_sqrt hneg_r.le
  have hlow_pos : 0 < 1 - Real.sqrt (-r) := by
    have hlt1 : Real.sqrt (-r) < 1 := by
      nlinarith
    linarith
  constructor
  · intro hpos
    have hfac_neg : (kSq - 1) ^ 2 + r < 0 := by nlinarith
    have hdiff : (kSq - 1 - Real.sqrt (-r)) * (kSq - 1 + Real.sqrt (-r)) < 0 := by
      nlinarith
    rcases mul_neg_iff.mp hdiff with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exfalso; linarith
    · exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlow, hhigh⟩
    have hfac_neg : (kSq - 1) ^ 2 + r < 0 := by
      have h1 : kSq - 1 - Real.sqrt (-r) < 0 := by linarith
      have h2 : 0 < kSq - 1 + Real.sqrt (-r) := by linarith
      have hmul : (kSq - 1 - Real.sqrt (-r)) * (kSq - 1 + Real.sqrt (-r)) < 0 :=
        mul_neg_of_neg_of_pos h1 h2
      nlinarith
    nlinarith

/-- Linear growth rate bound `pfcLinearSymbol M r kSq ≤ -M * r * kSq` for `M ≥ 0` and
`kSq ≥ 0`. -/
theorem pfcLinearSymbol_le_peak {M r kSq : ℝ} (hM : 0 ≤ M) (hk : 0 ≤ kSq) :
    pfcLinearSymbol M r kSq ≤ -M * r * kSq := by
  rw [pfcLinearSymbol_factor]
  have hsq : 0 ≤ M * kSq * (kSq - 1) ^ 2 := by positivity
  nlinarith

/-- Evaluation of `pfcLinearSymbol` at the critical crystal wavenumber $k^2 = 1$:
`pfcLinearSymbol M r 1 = -M * r`. -/
theorem pfcLinearSymbol_one (M r : ℝ) :
    pfcLinearSymbol M r 1 = -M * r := by
  rw [pfcLinearSymbol_factor]
  ring

/-- Critical-mode growth rate `1 / 4` at the paper's PFC benchmark parameters `M = 1`,
`r = -0.25`. -/
theorem pfcLinearSymbol_paper_peak :
    pfcLinearSymbol pfcPaperM pfcPaperR 1 = 1 / 4 := by
  rw [pfcLinearSymbol_one, pfcPaperM_def, pfcPaperR_def]
  norm_num

/-! ### 4. IF vs. ETD Nonlinear Forcing Distortion (`main.tex`, line 469) -/

private lemma exp_lt_pythonMyExp_exp_of_neg {x : ℝ} (hx : x < 0) :
    Real.exp x < pythonMyExp (Real.exp x) := by
  have hexp_ne : Real.exp x ≠ 1 := by
    simpa using Real.exp_injective.ne hx.ne
  rw [pythonMyExp_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hexp_ne), Real.log_exp,
    lt_div_iff_of_neg hx]
  have h1 : -x + 1 < Real.exp (-x) := Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne)
  have h2 := mul_lt_mul_of_pos_right h1 (Real.exp_pos x)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  linarith

private lemma pythonMyExp_exp_lt_exp_of_pos {x : ℝ} (hx : 0 < x) :
    pythonMyExp (Real.exp x) < Real.exp x := by
  have hexp_ne : Real.exp x ≠ 1 := by
    simpa using Real.exp_injective.ne hx.ne'
  rw [pythonMyExp_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hexp_ne), Real.log_exp,
    div_lt_iff₀ hx]
  have h1 : -x + 1 < Real.exp (-x) := Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')
  have h2 := mul_lt_mul_of_pos_right h1 (Real.exp_pos x)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  linarith

/-- **Integrating Factor vs. ETD nonlinear forcing distortion (`main.tex`, line 469)**:
for step size $h > 0$ and any $2/3$-dealiased mode $q$:
- on damped modes ($L_k(q) < 0$), $0 < T^{\mathrm{IF}}_{\mathrm{non}, q} <
  T^{\mathrm{ETD}}_{\mathrm{non}, q}$ ($h e^{h L_k} < h \varphi_1(h L_k)$), under-weighting
  nonlinear mode coupling;
- on linearly unstable PFC modes ($L_k(q) > 0$), $0 < T^{\mathrm{ETD}}_{\mathrm{non}, q} <
  T^{\mathrm{IF}}_{\mathrm{non}, q}$ ($h \varphi_1(h L_k) < h e^{h L_k}$), causing IF to
  over-amplify nonlinear forcing and alter crystalline nucleation rates. -/
theorem if_vs_etd_forcing_distortion {N : ℕ} {h : ℝ} (hh : 0 < h)
    {L_k : ZMod N × ZMod N → ℝ} {q : ZMod N × ZMod N}
    (hq : dealiasKeep1D N q.1 ∧ dealiasKeep1D N q.2) :
    (L_k q < 0 →
      0 < spectralNonlinMult .ifScheme h L_k q ∧
        spectralNonlinMult .ifScheme h L_k q < spectralNonlinMult .etd h L_k q) ∧
    (0 < L_k q →
      0 < spectralNonlinMult .etd h L_k q ∧
        spectralNonlinMult .etd h L_k q < spectralNonlinMult .ifScheme h L_k q) := by
  have hmask : dealiasMask2D N q = 1 := by
    rw [dealiasMask2D_apply, ite_eq_left_iff.mpr (fun hnot ↦ absurd hq hnot)]
  constructor
  · intro hL
    have hx : h * L_k q < 0 := mul_neg_of_pos_of_neg hh hL
    rw [spectralNonlinMult_def, spectralNonlinMult_def]
    dsimp only
    rw [hmask, one_mul]
    exact ⟨mul_pos hh (Real.exp_pos _),
      mul_lt_mul_of_pos_left (exp_lt_pythonMyExp_exp_of_neg hx) hh⟩
  · intro hL
    have hx : 0 < h * L_k q := mul_pos hh hL
    have hphi_pos : 0 < pythonMyExp (Real.exp (h * L_k q)) := by
      rw [pythonMyExp_exp_eq_phiSeries, ← etdPhi1Real_def]
      exact etdPhi1Real_pos _
    rw [spectralNonlinMult_def, spectralNonlinMult_def]
    dsimp only
    rw [hmask, one_mul]
    exact ⟨mul_pos hh hphi_pos,
      mul_lt_mul_of_pos_left (pythonMyExp_exp_lt_exp_of_pos hx) hh⟩

/-! ### 5. Non-Degenerate 2D Witnesses -/

/-- Non-degenerate 2D trigonometric witness for the Cahn–Hilliard linear symbol: on the paper's
box $L = 16\pi$ with $M = 1, \kappa = 0.1, W = 1$ and fundamental mode $m = (1, 0)$, the squared
wavenumber is $k^2 = 1 / 64$ and `chLinearSymbol` evaluates strictly negatively to
$-(1281 / 40960)$. -/
theorem ch_cosine_mode_witness :
    let m : Fin 2 → ℤ := ![1, 0]
    PeriodicBox.freqSq (fun _ : Fin 2 ↦ chPaperL) m = 1 / 64 ∧
      chLinearSymbol chPaperM chPaperKappa chPaperW
        (PeriodicBox.freqSq (fun _ : Fin 2 ↦ chPaperL) m) = -(1281 / 40960 : ℝ) := by
  intro m
  have hL : 0 < chPaperL := by
    rw [chPaperL_def]
    exact mul_pos (by norm_num) Real.pi_pos
  have hfreq : PeriodicBox.freqSq (fun _ : Fin 2 ↦ chPaperL) m = 1 / 64 := by
    rw [PeriodicBox.freqSq_def, Fin.sum_univ_two, PeriodicBox.freq_of_pos hL,
      PeriodicBox.freq_of_pos hL, chPaperL_def]
    simp only [m, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Int.cast_one, Int.cast_zero, mul_one, mul_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hdiv : 2 * Real.pi / (16 * Real.pi) = 1 / 8 := by
      field_simp [hpi]
      norm_num
    rw [hdiv]
    norm_num
  refine ⟨hfreq, ?_⟩
  rw [hfreq, chLinearSymbol_apply, chPaperM_def, chPaperKappa_def, chPaperW_def]
  norm_num

/-- Non-degenerate 2D unstable PFC mode witness: on $L = 2\pi$ with $M = 1, r = -0.25$ and
mode $m = (1, 0)$, we have $k^2 = 1 \in (1 - \sqrt{0.25}, 1 + \sqrt{0.25}) = (1/2, 3/2)$ and
`pfcLinearSymbol pfcPaperM pfcPaperR 1 = 1 / 4 > 0`. -/
theorem pfc_unstable_mode_witness :
    let m : Fin 2 → ℤ := ![1, 0]
    PeriodicBox.freqSq (fun _ : Fin 2 ↦ 2 * Real.pi) m = 1 ∧
      0 < pfcLinearSymbol pfcPaperM pfcPaperR
        (PeriodicBox.freqSq (fun _ : Fin 2 ↦ 2 * Real.pi) m) := by
  intro m
  have hL : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hfreq : PeriodicBox.freqSq (fun _ : Fin 2 ↦ 2 * Real.pi) m = 1 := by
    rw [PeriodicBox.freqSq_def, Fin.sum_univ_two, PeriodicBox.freq_of_pos hL,
      PeriodicBox.freq_of_pos hL]
    simp only [m, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Int.cast_one, Int.cast_zero, mul_one, mul_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  refine ⟨hfreq, ?_⟩
  rw [hfreq, pfcLinearSymbol_paper_peak]
  norm_num

/-- Concrete non-degenerate `ZMod 4 × ZMod 4` grid witness for `discreteL2Error` and its
Parseval identity: the single-impulse grid `δ_{(0,0)}` has `discreteL2Error 4 δ 0 = 1 / 16 > 0`
and all 16 discrete Fourier modes have unit modulus. -/
theorem discreteL2Error_grid_witness :
    let δ : ZMod 4 × ZMod 4 → ℝ := fun p ↦ if p = 0 then 1 else 0
    discreteL2Error 4 δ 0 = 1 / 16 ∧
      (∑ q : ZMod 4 × ZMod 4,
        ‖ZMod.dft2D (fun p ↦ (δ p : ℂ)) q -
          ZMod.dft2D (fun p ↦ ((0 : ZMod 4 × ZMod 4 → ℝ) p : ℂ)) q‖ ^ 2) = 16 := by
  intro δ
  have hsum_sq : (∑ p : ZMod 4 × ZMod 4, (δ p - (0 : ZMod 4 × ZMod 4 → ℝ) p) ^ 2) = 1 := by
    rw [Finset.sum_eq_single (0 : ZMod 4 × ZMod 4)]
    · simp [δ]
    · intro p _ hp
      simp [δ, hp]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  have herr : discreteL2Error 4 δ 0 = 1 / 16 := by
    rw [discreteL2Error_apply, hsum_sq]
    norm_num
  have hpars := discreteL2Error_eq_dft2D δ 0
  rw [herr] at hpars
  have hsqrt : Real.sqrt (∑ q : ZMod 4 × ZMod 4,
      ‖ZMod.dft2D (fun p ↦ (δ p : ℂ)) q -
        ZMod.dft2D (fun p ↦ ((0 : ZMod 4 × ZMod 4 → ℝ) p : ℂ)) q‖ ^ 2) = 4 := by
    have hmul : (1 / 16 : ℝ) * (((4 : ℕ) : ℝ) ^ 3) =
        Real.sqrt (∑ q : ZMod 4 × ZMod 4,
          ‖ZMod.dft2D (fun p ↦ (δ p : ℂ)) q -
            ZMod.dft2D (fun p ↦ ((0 : ZMod 4 × ZMod 4 → ℝ) p : ℂ)) q‖ ^ 2) := by
      calc (1 / 16 : ℝ) * (((4 : ℕ) : ℝ) ^ 3)
          = (Real.sqrt (∑ q : ZMod 4 × ZMod 4,
              ‖ZMod.dft2D (fun p ↦ (δ p : ℂ)) q -
                ZMod.dft2D (fun p ↦ ((0 : ZMod 4 × ZMod 4 → ℝ) p : ℂ)) q‖ ^ 2) /
            (((4 : ℕ) : ℝ) ^ 3)) * (((4 : ℕ) : ℝ) ^ 3) := by rw [hpars]
        _ = Real.sqrt (∑ q : ZMod 4 × ZMod 4,
              ‖ZMod.dft2D (fun p ↦ (δ p : ℂ)) q -
                ZMod.dft2D (fun p ↦ ((0 : ZMod 4 × ZMod 4 → ℝ) p : ℂ)) q‖ ^ 2) := by
            rw [div_mul_cancel₀ _ (by norm_num)]
    linarith
  have hsq16 : (∑ q : ZMod 4 × ZMod 4,
      ‖ZMod.dft2D (fun p ↦ (δ p : ℂ)) q -
        ZMod.dft2D (fun p ↦ ((0 : ZMod 4 × ZMod 4 → ℝ) p : ℂ)) q‖ ^ 2) = 16 := by
    have hnn : 0 ≤ ∑ q : ZMod 4 × ZMod 4,
        ‖ZMod.dft2D (fun p ↦ (δ p : ℂ)) q -
          ZMod.dft2D (fun p ↦ ((0 : ZMod 4 × ZMod 4 → ℝ) p : ℂ)) q‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsq := congrArg (· ^ 2) hsqrt
    rw [Real.sq_sqrt hnn] at hsq
    linarith
  exact ⟨herr, hsq16⟩

end PhaseFieldCrystal

end Papers.arxiv_2305_08998
