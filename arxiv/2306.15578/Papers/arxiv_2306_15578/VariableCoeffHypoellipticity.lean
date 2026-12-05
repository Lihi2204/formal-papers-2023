module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Pedroso Kowacs, "Fourier Analysis on
   $\mathbb{T}^m\times\mathbb{R}^n$ and Applications to Global Hypoellipticity",
   arXiv:2306.15578, https://arxiv.org/abs/2306.15578. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15578.ConstantCoeffHypoellipticity
public import Papers.arxiv_2306_15578.DistributionalFourierCalculus

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Calculus.CoordinateDeriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Variable-Coefficient First-Order Operators on $\mathbb{T}^1 \times \mathbb{R}$

This module formalizes Section 3.2 (lines 632–747) of `arXiv:2306.15578`, reducing Schwartz global
hypoellipticity of the variable-coefficient first-order operator
$$L = \partial_t + a(t) \partial_x + q(t)$$
on $\mathbb{T}^1 \times \mathbb{R}$ (with smooth real-valued $a \in C^\infty(\mathbb{T}^1,
\mathbb{R})$ and smooth complex-valued $q \in C^\infty(\mathbb{T}^1, \mathbb{C})$) to the
averaged constant-coefficient operator
$$L_0 = \partial_t + a_0 \partial_x + q_0, \qquad
  a_0 = \frac{1}{2\pi}\int_0^{2\pi} a(t)\,dt, \quad
  q_0 = \frac{1}{2\pi}\int_0^{2\pi} q(t)\,dt,$$
via conjugation by the commuting automorphisms $\Psi_a$ and $\Psi_q$ of
$\mathcal{S}'(\mathbb{T}^1 \times \mathbb{R})$ and $\mathcal{S}(\mathbb{T}^1 \times \mathbb{R})$.

## Main declarations

* `Papers.«arxiv-2306.15578».varCoeffFirstOrderOp`: the distributional operator
  $L_{a, q} = \partial_t + a(t)\partial_x + q(t)$ on $\mathcal{S}'(\mathbb{T}^1 \times \mathbb{R})$.
* `Papers.«arxiv-2306.15578».proposition3_1_psiA`: Proposition 3.1 (lines 638–647), showing that
  $\Psi_a$ is a continuous linear automorphism of $\mathcal{S}'(\mathbb{T}^1 \times \mathbb{R})$
  with inverse $\Psi_{-a}$ preserving $\mathcal{S}(\mathbb{T}^1 \times \mathbb{R})$.
* `Papers.«arxiv-2306.15578».proposition3_2_intertwine_psiA`: Proposition 3.2 (lines 662–686),
  proving $L_{a_0} \circ \Psi_a = \Psi_a \circ L$.
* `Papers.«arxiv-2306.15578».proposition3_3_psiQ`: Proposition 3.3 (lines 688–694), showing that
  $\Psi_q$ is a continuous linear automorphism of $\mathcal{S}'(\mathbb{T}^1 \times \mathbb{R})$
  with inverse $\Psi_{-q}$ preserving $\mathcal{S}(\mathbb{T}^1 \times \mathbb{R})$.
* `Papers.«arxiv-2306.15578».proposition3_4_intertwine_psiQ`: Proposition 3.4 (lines 699–702),
  proving $L_0 \circ \Psi_q = \Psi_q \circ L_{a_0}$.
* `Papers.«arxiv-2306.15578».psiADistrib_psiQDistrib_comm`,
  `Papers.«arxiv-2306.15578».psiVarCoeffCLE`,
  `Papers.«arxiv-2306.15578».corollary3_3_intertwine`,
  `Papers.«arxiv-2306.15578».corollary3_3_intertwine_symm`,
  `Papers.«arxiv-2306.15578».corollary3_3_isSchwartzGloballyHypoelliptic_iff`:
  Corollary 3.3 (`\label{coro_real}`, lines 704–713), establishing $L_0 \circ \Psi = \Psi \circ L$,
  $L \circ \Psi^{-1} = \Psi^{-1} \circ L_0$ for $\Psi = \Psi_a \circ \Psi_q$, and the SGH
  equivalence between $L$ and $L_0$.
* `Papers.«arxiv-2306.15578».corollary3_3_typo_counterexample`: explicit counterexample showing
  that the typographical formula $L_0 \circ \Psi = L \circ \Psi$ printed on line 706 of
  `main_atual.tex` fails for $a(t) = \sin t + 1$, $q(t) = 0$.
* `Papers.«arxiv-2306.15578».example3_2_isSchwartzGloballyHypoelliptic_iff_const`: Example 3.2
  (lines 741–747), reducing $L_1 = \partial_t + a(\sin t + 1)\partial_x + q$ to the
  constant-coefficient operator $\partial_t + a\partial_x + q$.

## Source correspondence

* Section 3.2, lines 632–747 of `main_atual.tex`:
  variable-coefficient operator $L = \partial_t + a(t)\partial_x + q(t)$ (lines 633–635),
  Proposition 3.1 (lines 638–647), Proposition 3.2 (lines 662–686), Proposition 3.3
  (lines 688–694), Proposition 3.4 (lines 699–702), Corollary 3.3 (lines 704–713), and
  Example 3.2 (lines 741–747).

### Notes on source conventions

* In `arXiv:2306.15578` (`main_atual.tex`, line 706), the first displayed identity of Corollary 3.3
  prints $L_0 \circ \Psi = L \circ \Psi$, which is a typographical slip for
  $L_0 \circ \Psi = \Psi \circ L$ (the identity actually applied in the proof on line 712).
  See `corollary3_3_intertwine` for the corrected identity and
  `corollary3_3_typo_counterexample` for an explicit counterexample with $a(t) = \sin t + 1$,
  $q(t) = 0$.
-/

public section

namespace Papers.arxiv_2306_15578

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ContDiff ENNReal FourierTransform LineDeriv Manifold
  NNReal Real RealInnerProductSpace SchwartzMap
open scoped Papers.arxiv_2306_15578

/-! ### Section 1: Variable-Coefficient First-Order Operators and Smooth Constants -/

/-- Any real constant defines a smooth real-valued function on $\mathbb{T}^1$. -/
theorem isSmoothTorusReal_const (c : ℝ) : IsSmoothTorusReal (fun _ : Torus 1 ↦ c) :=
  isSmoothTorusReal_iff.mpr contDiff_const

/-- Any complex constant defines a smooth complex-valued function on $\mathbb{T}^1$. -/
theorem isSmoothTorus_const (c : ℂ) : IsSmoothTorus (fun _ : Torus 1 ↦ c) :=
  isSmoothTorus_iff.mpr contDiff_const

/-- The torus average of a constant complex function $t \mapsto c$ equals $c$. -/
theorem torusMeanComplex_const (c : ℂ) : torusMeanComplex (fun _ : Torus 1 ↦ c) = c := by
  rw [torusMeanComplex_def, integral_const, volume_real_torus_univ, pow_one, Complex.real_smul]
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
  push_cast
  field_simp [h2pi]

/-- Variable-coefficient first-order differential operator
$$L_{a, q} := \partial_t + a(t) \partial_x + q(t)$$
acting continuously on $\mathcal{S}'(\mathbb{T}^1 \times \mathbb{R})$ for smooth real-valued
$a : \mathbb{T}^1 \to \mathbb{R}$ and smooth complex-valued $q : \mathbb{T}^1 \to \mathbb{C}$. -/
@[expose] def varCoeffFirstOrderOp {a : Torus 1 → ℝ} (ha : IsSmoothTorusReal a)
    {q : Torus 1 → ℂ} (hq : IsSmoothTorus q) :
    TorusEuclidDistrib 1 1 →L[ℂ] TorusEuclidDistrib 1 1 :=
  distribPderivTCLM 1 1 0 +
    (distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ (a p.1 : ℂ))
      (isUniformTempGrowthSmooth_of_smoothTorus (fun t ↦ (a t : ℂ)) ha.toComplex)).comp
      (distribPderivXCLM 1 1 0) +
    distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ q p.1)
      (isUniformTempGrowthSmooth_of_smoothTorus q hq)

theorem varCoeffFirstOrderOp_def {a : Torus 1 → ℝ} (ha : IsSmoothTorusReal a)
    {q : Torus 1 → ℂ} (hq : IsSmoothTorus q) (u : TorusEuclidDistrib 1 1) :
    varCoeffFirstOrderOp ha hq u =
      distribPderivTCLM 1 1 0 u +
        distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ (a p.1 : ℂ))
          (isUniformTempGrowthSmooth_of_smoothTorus (fun t ↦ (a t : ℂ)) ha.toComplex)
          (distribPderivXCLM 1 1 0 u) +
        distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ q p.1)
          (isUniformTempGrowthSmooth_of_smoothTorus q hq) u := rfl

@[simp, grind =]
theorem varCoeffFirstOrderOp_apply {a : Torus 1 → ℝ} (ha : IsSmoothTorusReal a)
    {q : Torus 1 → ℂ} (hq : IsSmoothTorus q) (u : TorusEuclidDistrib 1 1) :
    varCoeffFirstOrderOp ha hq u =
      distribPderivTCLM 1 1 0 u +
        distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ (a p.1 : ℂ))
          (isUniformTempGrowthSmooth_of_smoothTorus (fun t ↦ (a t : ℂ)) ha.toComplex)
          (distribPderivXCLM 1 1 0 u) +
        distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ q p.1)
          (isUniformTempGrowthSmooth_of_smoothTorus q hq) u := rfl

/-! ### Section 2: Commutation Helpers for $\mathcal{F}_{\mathbb{R}^n}$ -/

private lemma partialFourierRnCLM_mul_torus {m n : ℕ} (g : Torus m → ℂ)
    (hg : IsSmoothTorus g) (f : TorusEuclidSchwartz m n) :
    partialFourierRnCLM m n
        (mulTempGrowthCLM (fun p : Torus m × Euclid n ↦ g p.1)
          (isUniformTempGrowthSmooth_of_smoothTorus g hg) f) =
      mulTempGrowthCLM (fun p : Torus m × Euclid n ↦ g p.1)
        (isUniformTempGrowthSmooth_of_smoothTorus g hg)
        (partialFourierRnCLM m n f) := by
  ext ⟨t, ξ⟩
  rw [partialFourierRnCLM_apply, partialFourierRn_def, mulTempGrowthCLM_apply,
    partialFourierRnCLM_apply, partialFourierRn_def]
  have hfn : (fun x : Euclid n ↦
        mulTempGrowthCLM (fun p : Torus m × Euclid n ↦ g p.1)
          (isUniformTempGrowthSmooth_of_smoothTorus g hg) f (t, x) * euclidChar (-ξ) x) =
      fun x : Euclid n ↦ g t * (f (t, x) * euclidChar (-ξ) x) := by
    ext x
    rw [mulTempGrowthCLM_apply, mul_assoc]
  rw [hfn, integral_const_mul]

private lemma distribPartialFourierRn_distribMulTempGrowth_torus {m n : ℕ}
    (g : Torus m → ℂ) (hg : IsSmoothTorus g) (u : TorusEuclidDistrib m n) :
    distribPartialFourierRn
        (distribMulTempGrowth (fun p : Torus m × Euclid n ↦ g p.1)
          (isUniformTempGrowthSmooth_of_smoothTorus g hg) u) =
      distribMulTempGrowth (fun p : Torus m × Euclid n ↦ g p.1)
        (isUniformTempGrowthSmooth_of_smoothTorus g hg)
        (distribPartialFourierRn u) := by
  ext f
  simp only [distribPartialFourierRn_apply, distribMulTempGrowth_apply]
  exact congr_arg u (partialFourierRnCLM_mul_torus g hg f).symm

private lemma pderivT_partialFourierRn_apply {m n : ℕ} (i : Fin m)
    (f : TorusEuclidSchwartz m n) (t : Torus m) (ξ : Euclid n) :
    pderivT i (fun p : Torus m × Euclid n ↦ partialFourierRn f p.1 p.2) (t, ξ) =
      partialFourierRn (pderivT i f) t ξ := by
  obtain ⟨τ, rfl⟩ := surjective_torusMk t
  have hsm_hat : IsSmoothTorusEuclid (fun p : Torus m × Euclid n ↦ partialFourierRn f p.1 p.2) := by
    have heq : (fun p : Torus m × Euclid n ↦ partialFourierRn f p.1 p.2) =
        (partialFourierRnCLM m n f : Torus m × Euclid n → ℂ) :=
      funext fun ⟨_, _⟩ ↦ (partialFourierRnCLM_apply f _ _).symm
    rw [heq]
    exact (partialFourierRnCLM m n f).smooth
  let k : ℕ := n + 1
  let C : ℝ := ((2 : ℝ) ^ (k + 1) * (1 + (n : ℝ) ^ (2 * k)) *
    ((Fintype.piFinset (fun _ : Fin n ↦ Finset.range (4 * k + 1))).card : ℝ) *
    gradedSeminorm m n (4 * k * n) (pderivTCLM m n i f))
  have hC0 : 0 ≤ C := by positivity
  have hdeg : ((Module.finrank ℝ (Euclid n) : ℝ)) < (2 * (n + 1) : ℝ) := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hbase_int : Integrable (fun x : Euclid n ↦ (1 + ‖x‖ ^ 2) ^ (-((n : ℝ) + 1))) volume :=
    (integrable_rpow_neg_one_add_norm_sq hdeg).congr (ae_of_all _ fun _ ↦ by
      rw [show -(2 * ((n : ℝ) + 1)) / 2 = -((n : ℝ) + 1) by ring])
  let bound : Euclid n → ℝ := fun x ↦ C * (1 + ‖x‖ ^ 2) ^ (-((n : ℝ) + 1))
  have hbound_int : Integrable bound volume := hbase_int.const_mul C
  let F : ℝ → Euclid n → ℂ := fun s x ↦
    liftTorusEuclid f ((τ, x) + s • torusCoverBasis i) * euclidChar (-ξ) x
  let F' : ℝ → Euclid n → ℂ := fun s x ↦
    liftTorusEuclid (pderivT i f) ((τ, x) + s • torusCoverBasis i) * euclidChar (-ξ) x
  have hF_meas : ∀ s : ℝ, AEStronglyMeasurable (F s) volume := by
    intro s
    have hcont : Continuous (F s) := by
      have h1 : Continuous (fun x : Euclid n ↦
          (torusMk ((τ, x) + s • torusCoverBasis i).1,
            ((τ, x) + s • torusCoverBasis i).2)) :=
        (continuous_torusMk.comp
          (continuous_fst.comp
            ((continuous_const.prodMk continuous_id).add continuous_const))).prodMk
          (continuous_snd.comp
            ((continuous_const.prodMk continuous_id).add continuous_const))
      exact (f.smooth.continuous.comp h1).mul (continuous_euclidChar (-ξ))
    exact hcont.aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' 0) volume := by
    have hsm_pd : IsSmoothTorusEuclid (pderivT i f) := by
      have heq : pderivT i (f : Torus m × Euclid n → ℂ) = ⇑(pderivTCLM m n i f) :=
        funext fun p ↦ (pderivTCLM_apply m n i f p).symm
      rw [heq]
      exact (pderivTCLM m n i f).smooth
    have hcont : Continuous (F' 0) := by
      have h1 : Continuous (fun x : Euclid n ↦
          (torusMk ((τ, x) + (0 : ℝ) • torusCoverBasis i).1,
            ((τ, x) + (0 : ℝ) • torusCoverBasis i).2)) :=
        (continuous_torusMk.comp
          (continuous_fst.comp
            ((continuous_const.prodMk continuous_id).add continuous_const))).prodMk
          (continuous_snd.comp
            ((continuous_const.prodMk continuous_id).add continuous_const))
      exact (hsm_pd.continuous.comp h1).mul (continuous_euclidChar (-ξ))
    exact hcont.aestronglyMeasurable
  have hF0_int : Integrable (F 0) volume := by
    let C₀ : ℝ := ((2 : ℝ) ^ (k + 1) * (1 + (n : ℝ) ^ (2 * k)) *
      ((Fintype.piFinset (fun _ : Fin n ↦ Finset.range (4 * k + 1))).card : ℝ) *
      gradedSeminorm m n (4 * k * n) f)
    refine Integrable.mono' (hbase_int.const_mul C₀) (hF_meas 0) (ae_of_all _ fun x ↦ ?_)
    dsimp only [F]
    rw [norm_mul, norm_euclidChar, mul_one, liftTorusEuclid_apply]
    have hpos : 0 < (1 + ‖x‖ ^ 2) ^ (k : ℝ) := by positivity
    have hpt := norm_le_one_add_norm_sq_pow_mul_gradedSeminorm k f
      (torusMk ((τ, x) + (0 : ℝ) • torusCoverBasis i).1) x
    have hx_eq : ((τ, x) + (0 : ℝ) • torusCoverBasis i).2 = x := by simp [torusCoverBasis_def]
    rw [hx_eq]
    have hw_eq : ((1 + ‖x‖ ^ 2) ^ (k : ℝ))⁻¹ = (1 + ‖x‖ ^ 2) ^ (-((n : ℝ) + 1)) := by
      rw [← Real.rpow_neg (by positivity)]; dsimp only [k]; push_cast; rfl
    rw [← hw_eq, inv_eq_one_div, mul_one_div, le_div_iff₀ hpos, mul_comm]
    exact hpt
  have hF'_bd : ∀ᵐ x : Euclid n, ∀ s ∈ Metric.ball (0 : ℝ) 1, ‖F' s x‖ ≤ bound x := by
    refine ae_of_all _ fun x s _ ↦ ?_
    dsimp only [F', bound]
    rw [norm_mul, norm_euclidChar, mul_one, liftTorusEuclid_apply]
    have hpos : 0 < (1 + ‖x‖ ^ 2) ^ (k : ℝ) := by positivity
    have hpt := norm_le_one_add_norm_sq_pow_mul_gradedSeminorm k (pderivTCLM m n i f)
      (torusMk ((τ, x) + s • torusCoverBasis i).1) x
    rw [pderivTCLM_apply] at hpt
    have hx_eq : ((τ, x) + s • torusCoverBasis i).2 = x := by simp [torusCoverBasis_def]
    rw [hx_eq]
    have hw_eq : ((1 + ‖x‖ ^ 2) ^ (k : ℝ))⁻¹ = (1 + ‖x‖ ^ 2) ^ (-((n : ℝ) + 1)) := by
      rw [← Real.rpow_neg (by positivity)]; dsimp only [k]; push_cast; rfl
    rw [← hw_eq, inv_eq_one_div, mul_one_div, le_div_iff₀ hpos, mul_comm]
    exact hpt
  have hF'_deriv : ∀ᵐ x : Euclid n, ∀ s ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ F r x) (F' s x) s := by
    refine ae_of_all _ fun x s _ ↦ ?_
    let τs : Fin m → ℝ := τ + s • Pi.single i 1
    have hd_base := hasDerivAt_pderivT_cover f.smooth i τs x
    have hshift : HasDerivAt (fun r : ℝ ↦ r - s) 1 s := by
      simpa using (hasDerivAt_id s).sub_const s
    have hcomp : HasDerivAt
        (fun r : ℝ ↦ liftTorusEuclid f ((τs, x) + (r - s) • torusCoverBasis i))
        ((1 : ℝ) • pderivT i f (torusMk τs, x)) s :=
      hd_base.scomp_of_eq s hshift (sub_self s).symm
    have hfun : (fun r : ℝ ↦ liftTorusEuclid f ((τs, x) + (r - s) • torusCoverBasis i)) =
        fun r : ℝ ↦ liftTorusEuclid f ((τ, x) + r • torusCoverBasis i) := by
      ext r
      congr 1
      ext
      · simp only [τs, Prod.fst_add, Prod.smul_fst, torusCoverBasis_def]
        rw [add_assoc, ← add_smul, add_sub_cancel]
      · simp [torusCoverBasis_def]
    have hpt_eq : pderivT i f (torusMk τs, x) =
        liftTorusEuclid (pderivT i f) ((τ, x) + s • torusCoverBasis i) := by
      rw [liftTorusEuclid_apply]
      congr 1
      ext
      · simp [τs, torusCoverBasis_def]
      · simp [torusCoverBasis_def]
    rw [hfun, one_smul, hpt_eq] at hcomp
    exact hcomp.mul_const (euclidChar (-ξ) x)
  have hderiv_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    (Eventually.of_forall hF_meas) hF0_int hF'_meas hF'_bd hbound_int hF'_deriv
  have hfun_int : (fun s : ℝ ↦ liftTorusEuclid
        (fun p : Torus m × Euclid n ↦ partialFourierRn f p.1 p.2)
        ((τ, ξ) + s • torusCoverBasis i)) =
      fun s : ℝ ↦ ∫ x : Euclid n, F s x := by
    ext s
    change ∫ x : Euclid n,
      f (torusMk ((τ, ξ) + s • torusCoverBasis i).1, x) *
        euclidChar (-((τ, ξ) + s • torusCoverBasis i).2) x =
      ∫ x : Euclid n, F s x
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [F, liftTorusEuclid_apply, torusCoverBasis_def]
  have hval0 : (∫ x : Euclid n, F' 0 x) = partialFourierRn (pderivT i f) (torusMk τ) ξ := by
    simp only [F', liftTorusEuclid_apply, partialFourierRn_def, zero_smul, add_zero]
  have hd_full : HasDerivAt
      (fun s : ℝ ↦ liftTorusEuclid
        (fun p : Torus m × Euclid n ↦ partialFourierRn f p.1 p.2)
        ((τ, ξ) + s • torusCoverBasis i))
      (partialFourierRn (pderivT i f) (torusMk τ) ξ) 0 := by
    rw [hfun_int, ← hval0]
    exact hderiv_int.2
  exact (hasDerivAt_pderivT_cover hsm_hat i τ ξ).unique hd_full

private lemma distribPartialFourierRn_distribPderivTCLM {m n : ℕ} (i : Fin m)
    (u : TorusEuclidDistrib m n) :
    distribPartialFourierRn (distribPderivTCLM m n i u) =
      distribPderivTCLM m n i (distribPartialFourierRn u) := by
  ext f
  simp only [distribPartialFourierRn_apply, distribPderivTCLM_apply]
  have hf_eq : pderivTCLM m n i (partialFourierRnCLM m n f) =
      partialFourierRnCLM m n (pderivTCLM m n i f) := by
    ext ⟨t, ξ⟩
    rw [pderivTCLM_apply, partialFourierRnCLM_apply]
    have hfn : pderivT i ⇑(partialFourierRnCLM m n f) (t, ξ) =
        pderivT i (fun p : Torus m × Euclid n ↦ partialFourierRn f p.1 p.2) (t, ξ) := by
      congr 1
      ext ⟨_, _⟩
      exact partialFourierRnCLM_apply f _ _
    rw [hfn, pderivT_partialFourierRn_apply]
    congr 1
    ext ⟨_, _⟩
    exact (pderivTCLM_apply m n i f _).symm
  rw [hf_eq]

/-! ### Section 3: Propositions 3.1, 3.2, 3.3, and 3.4 -/

/-- **Proposition 3.1** (`arXiv:2306.15578`, Section 3.2, lines 638–647): for smooth real-valued
$a \in C^\infty(\mathbb{T}^1)$ with zero-mean primitive $A(t) = \int_0^t a(s)\,ds - a_0 t$,
the operator $\Psi_a u = \mathcal{F}_{\mathbb{R}}^{-1}(e^{i \xi A(t)} \widehat{u}(t, \xi))$
defines a continuous linear automorphism of $\mathcal{S}'(\mathbb{T}^1 \times \mathbb{R})$ with
inverse $(\Psi_a)^{-1} = \Psi_{-a}$ that preserves $\mathcal{S}(\mathbb{T}^1 \times \mathbb{R})$. -/
theorem proposition3_1_psiA {a : Torus 1 → ℝ} (ha : IsSmoothTorusReal a) :
    (∀ u : TorusEuclidDistrib 1 1,
      (psiADistrib (torusPrimitiveReal a) (torusPrimitiveReal_smooth ha)).symm u =
        psiADistrib (-torusPrimitiveReal a) (torusPrimitiveReal_smooth ha).neg u) ∧
    (∀ u : TorusEuclidDistrib 1 1,
      IsRegularSchwartzDistrib
          (psiADistrib (torusPrimitiveReal a) (torusPrimitiveReal_smooth ha) u) ↔
        IsRegularSchwartzDistrib u) :=
  ⟨fun _ ↦ rfl, fun u ↦ psiADistrib_isRegularSchwartzDistrib_iff _ _ u⟩

/-- **Proposition 3.2** (`arXiv:2306.15578`, Section 3.2, lines 662–686): for $a \in
C^\infty(\mathbb{T}^1, \mathbb{R})$ with mean $a_0$, $q \in C^\infty(\mathbb{T}^1, \mathbb{C})$,
$L = \partial_t + a(t)\partial_x + q(t)$, and $L_{a_0} = \partial_t + a_0\partial_x + q(t)$,
the automorphism $\Psi_a$ intertwines $L_{a_0}$ and $L$:
$$L_{a_0} \circ \Psi_a = \Psi_a \circ L.$$ -/
theorem proposition3_2_intertwine_psiA {a : Torus 1 → ℝ} (ha : IsSmoothTorusReal a)
    {q : Torus 1 → ℂ} (hq : IsSmoothTorus q) (u : TorusEuclidDistrib 1 1) :
    varCoeffFirstOrderOp (isSmoothTorusReal_const (torusMeanReal a)) hq
        (psiADistrib (torusPrimitiveReal a) (torusPrimitiveReal_smooth ha) u) =
      psiADistrib (torusPrimitiveReal a) (torusPrimitiveReal_smooth ha)
        (varCoeffFirstOrderOp ha hq u) := by
  let A : Torus 1 → ℝ := torusPrimitiveReal a
  let hA : IsSmoothTorusReal A := torusPrimitiveReal_smooth ha
  let a₀ : ℝ := torusMeanReal a
  let hphase := isUniformTempGrowthSmooth_phaseMultiplier (isSmoothTorusReal_iff.mp hA)
  let û : TorusEuclidDistrib 1 1 := distribPartialFourierRn u
  have hpsi_hat : distribPartialFourierRn (psiADistrib A hA u) =
      distribMulTempGrowth (phaseMultiplier A) hphase û := by
    change distribPartialFourierRn
      (distribInvPartialFourierRn
        (distribMulTempGrowth (phaseMultiplier A) hphase (distribPartialFourierRn u))) = _
    rw [distribPartialFourierRn_distribInvPartialFourierRn]
  have hhat_eq :
      distribPartialFourierRn
          (varCoeffFirstOrderOp (isSmoothTorusReal_const a₀) hq (psiADistrib A hA u)) =
        distribPartialFourierRn
          (psiADistrib A hA (varCoeffFirstOrderOp ha hq u)) := by
    change distribPartialFourierRn
        (varCoeffFirstOrderOp (isSmoothTorusReal_const a₀) hq (psiADistrib A hA u)) =
      distribPartialFourierRn
        (distribInvPartialFourierRn
          (distribMulTempGrowth (phaseMultiplier A) hphase
            (distribPartialFourierRn (varCoeffFirstOrderOp ha hq u))))
    rw [distribPartialFourierRn_distribInvPartialFourierRn]
    simp only [varCoeffFirstOrderOp_apply, map_add]
    rw [distribPartialFourierRn_distribPderivTCLM,
      distribPartialFourierRn_distribMulTempGrowth_torus (fun _ ↦ (a₀ : ℂ))
        (isSmoothTorusReal_const a₀).toComplex,
      distribPartialFourierRn_distribMulTempGrowth_torus (fun t ↦ (a t : ℂ)) ha.toComplex,
      distribPartialFourierRn_distribMulTempGrowth_torus q hq,
      distribPartialFourierRn_distribMulTempGrowth_torus q hq,
      distribPartialFourierRn_distribPderivXCLM,
      distribPartialFourierRn_distribPderivXCLM,
      hpsi_hat]
    rw [distribPderivTCLM_mul hphase 0 û]
    have h_phase_deriv :
        distribMulTempGrowth (pderivT 0 (phaseMultiplier A)) (hphase.pderivT 0) û +
          (distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ (a₀ : ℂ))
              (isUniformTempGrowthSmooth_of_smoothTorus (fun _ ↦ (a₀ : ℂ))
                (isSmoothTorusReal_const a₀).toComplex)
              (distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ Complex.I * (p.2 0 : ℂ))
                ((isUniformTempGrowthSmooth_euclidCoord 0).smul Complex.I)
                (distribMulTempGrowth (phaseMultiplier A) hphase û)) +
            distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ q p.1)
              (isUniformTempGrowthSmooth_of_smoothTorus q hq)
              (distribMulTempGrowth (phaseMultiplier A) hphase û)) =
        distribMulTempGrowth (phaseMultiplier A) hphase
          (distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ (a p.1 : ℂ))
              (isUniformTempGrowthSmooth_of_smoothTorus (fun t ↦ (a t : ℂ)) ha.toComplex)
              (distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ Complex.I * (p.2 0 : ℂ))
                ((isUniformTempGrowthSmooth_euclidCoord 0).smul Complex.I) û) +
            distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ q p.1)
              (isUniformTempGrowthSmooth_of_smoothTorus q hq) û) := by
      ext f
      simp only [distribMulTempGrowth_apply, add_apply]
      have h_schwartz :
          mulTempGrowthCLM (pderivT 0 (phaseMultiplier A)) (hphase.pderivT 0) f +
            (mulTempGrowthCLM (phaseMultiplier A) hphase
              (mulTempGrowthCLM (fun p : Torus 1 × Euclid 1 ↦ Complex.I * (p.2 0 : ℂ))
                ((isUniformTempGrowthSmooth_euclidCoord 0).smul Complex.I)
                (mulTempGrowthCLM (fun p : Torus 1 × Euclid 1 ↦ (a₀ : ℂ))
                  (isUniformTempGrowthSmooth_of_smoothTorus (fun _ ↦ (a₀ : ℂ))
                    (isSmoothTorusReal_const a₀).toComplex) f)) +
            mulTempGrowthCLM (phaseMultiplier A) hphase
              (mulTempGrowthCLM (fun p : Torus 1 × Euclid 1 ↦ q p.1)
                (isUniformTempGrowthSmooth_of_smoothTorus q hq) f)) =
          mulTempGrowthCLM (fun p : Torus 1 × Euclid 1 ↦ Complex.I * (p.2 0 : ℂ))
              ((isUniformTempGrowthSmooth_euclidCoord 0).smul Complex.I)
              (mulTempGrowthCLM (fun p : Torus 1 × Euclid 1 ↦ (a p.1 : ℂ))
                (isUniformTempGrowthSmooth_of_smoothTorus (fun t ↦ (a t : ℂ)) ha.toComplex)
                (mulTempGrowthCLM (phaseMultiplier A) hphase f)) +
            mulTempGrowthCLM (fun p : Torus 1 × Euclid 1 ↦ q p.1)
              (isUniformTempGrowthSmooth_of_smoothTorus q hq)
              (mulTempGrowthCLM (phaseMultiplier A) hphase f) := by
        refine TorusEuclidSchwartz.ext fun ⟨t, ξ⟩ ↦ ?_
        simp only [add_apply, mulTempGrowthCLM_apply]
        rw [pderivT_phaseMultiplier A (isSmoothTorusReal_iff.mp hA) (t, ξ),
          pderivT_torusPrimitiveReal ha t ξ]
        push_cast
        ring
      simpa only [map_add] using congr_arg û h_schwartz
    calc distribMulTempGrowth (pderivT 0 (phaseMultiplier A)) (hphase.pderivT 0) û +
            distribMulTempGrowth (phaseMultiplier A) hphase (distribPderivTCLM 1 1 0 û) +
            distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ (a₀ : ℂ))
              (isUniformTempGrowthSmooth_of_smoothTorus (fun _ ↦ (a₀ : ℂ))
                (isSmoothTorusReal_const a₀).toComplex)
              (distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ Complex.I * (p.2 0 : ℂ))
                ((isUniformTempGrowthSmooth_euclidCoord 0).smul Complex.I)
                (distribMulTempGrowth (phaseMultiplier A) hphase û)) +
            distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ q p.1)
              (isUniformTempGrowthSmooth_of_smoothTorus q hq)
              (distribMulTempGrowth (phaseMultiplier A) hphase û)
        = distribMulTempGrowth (phaseMultiplier A) hphase (distribPderivTCLM 1 1 0 û) +
            (distribMulTempGrowth (pderivT 0 (phaseMultiplier A)) (hphase.pderivT 0) û +
              (distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ (a₀ : ℂ))
                  (isUniformTempGrowthSmooth_of_smoothTorus (fun _ ↦ (a₀ : ℂ))
                    (isSmoothTorusReal_const a₀).toComplex)
                  (distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ Complex.I * (p.2 0 : ℂ))
                    ((isUniformTempGrowthSmooth_euclidCoord 0).smul Complex.I)
                    (distribMulTempGrowth (phaseMultiplier A) hphase û)) +
                distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ q p.1)
                  (isUniformTempGrowthSmooth_of_smoothTorus q hq)
                  (distribMulTempGrowth (phaseMultiplier A) hphase û))) := by abel
      _ = distribMulTempGrowth (phaseMultiplier A) hphase (distribPderivTCLM 1 1 0 û) +
            distribMulTempGrowth (phaseMultiplier A) hphase
              (distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ (a p.1 : ℂ))
                  (isUniformTempGrowthSmooth_of_smoothTorus (fun t ↦ (a t : ℂ)) ha.toComplex)
                  (distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ Complex.I * (p.2 0 : ℂ))
                    ((isUniformTempGrowthSmooth_euclidCoord 0).smul Complex.I) û)) +
            distribMulTempGrowth (phaseMultiplier A) hphase
              (distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ q p.1)
                (isUniformTempGrowthSmooth_of_smoothTorus q hq) û) := by
          rw [h_phase_deriv, map_add, add_assoc]
      _ = _ := by
          dsimp only [û]
          rw [distribPartialFourierRn_distribPderivTCLM]
  have hinv := congr_arg distribInvPartialFourierRn hhat_eq
  simpa only [distribInvPartialFourierRn_distribPartialFourierRn] using hinv

/-- **Proposition 3.3** (`arXiv:2306.15578`, Section 3.2, lines 688–694): for smooth complex-valued
$q \in C^\infty(\mathbb{T}^1)$ with zero-mean primitive $Q(t) = \int_0^t q(s)\,ds - q_0 t$,
the multiplication operator $(\Psi_q u)(t, x) = e^{Q(t)} u(t, x)$ defines a continuous linear
automorphism of $\mathcal{S}'(\mathbb{T}^1 \times \mathbb{R})$ with inverse
$(\Psi_q)^{-1} = \Psi_{-q}$ that preserves $\mathcal{S}(\mathbb{T}^1 \times \mathbb{R})$. -/
theorem proposition3_3_psiQ {q : Torus 1 → ℂ} (hq : IsSmoothTorus q) :
    (∀ u : TorusEuclidDistrib 1 1,
      (psiQDistrib (torusPrimitiveComplex q) (torusPrimitiveComplex_smooth hq)).symm u =
        psiQDistrib (-torusPrimitiveComplex q) (torusPrimitiveComplex_smooth hq).neg u) ∧
    (∀ u : TorusEuclidDistrib 1 1,
      IsRegularSchwartzDistrib
          (psiQDistrib (torusPrimitiveComplex q) (torusPrimitiveComplex_smooth hq) u) ↔
        IsRegularSchwartzDistrib u) :=
  ⟨fun u ↦ by
    ext f
    simp only [psiQDistrib_symm_apply]
    rfl,
   fun u ↦ psiQDistrib_isRegularSchwartzDistrib_iff _ _ u⟩

private lemma pderivX_expTorusMultiplier_eq_zero {n : ℕ} (Q : Torus 1 → ℂ)
    (hQ : IsSmoothTorus Q) (j : Fin n) :
    pderivX j (expTorusMultiplier (n := n) Q) = 0 := by
  ext ⟨t, x⟩
  obtain ⟨τ, rfl⟩ := surjective_torusMk t
  have hsm : IsSmoothTorusEuclid (expTorusMultiplier (n := n) Q) :=
    (isUniformTempGrowthSmooth_expTorusMultiplier hQ).smooth
  have hd0 : HasDerivAt
      (fun s : ℝ ↦ liftTorusEuclid (expTorusMultiplier (n := n) Q)
        ((τ, x) + s • euclidCoverBasis j)) 0 0 := by
    have hfun : (fun s : ℝ ↦ liftTorusEuclid (expTorusMultiplier (n := n) Q)
          ((τ, x) + s • euclidCoverBasis j)) =
        fun _ : ℝ ↦ Complex.exp (Q (torusMk τ)) := by
      ext s
      simp [liftTorusEuclid_apply, expTorusMultiplier_apply, euclidCoverBasis_def]
    rw [hfun]
    exact hasDerivAt_const 0 _
  exact (hasDerivAt_pderivX_cover hsm j τ x).unique hd0

/-- **Proposition 3.4** (`arXiv:2306.15578`, Section 3.2, lines 699–702): for $a_0 \in \mathbb{R}$,
$q \in C^\infty(\mathbb{T}^1, \mathbb{C})$ with mean $q_0$, $L_{a_0} = \partial_t + a_0\partial_x +
q(t)$, and $L_0 = \partial_t + a_0\partial_x + q_0$, the automorphism $\Psi_q$ intertwines $L_0$
and $L_{a_0}$:
$$L_0 \circ \Psi_q = \Psi_q \circ L_{a_0}.$$ -/
theorem proposition3_4_intertwine_psiQ (a₀ : ℝ) {q : Torus 1 → ℂ} (hq : IsSmoothTorus q)
    (u : TorusEuclidDistrib 1 1) :
    varCoeffFirstOrderOp (isSmoothTorusReal_const a₀)
        (isSmoothTorus_const (torusMeanComplex q))
        (psiQDistrib (torusPrimitiveComplex q) (torusPrimitiveComplex_smooth hq) u) =
      psiQDistrib (torusPrimitiveComplex q) (torusPrimitiveComplex_smooth hq)
        (varCoeffFirstOrderOp (isSmoothTorusReal_const a₀) hq u) := by
  let Q : Torus 1 → ℂ := torusPrimitiveComplex q
  let hQ : IsSmoothTorus Q := torusPrimitiveComplex_smooth hq
  let q₀ : ℂ := torusMeanComplex q
  let hexp := isUniformTempGrowthSmooth_expTorusMultiplier (n := 1) hQ
  have hpsi_def : ∀ w : TorusEuclidDistrib 1 1,
      psiQDistrib Q hQ w = distribMulTempGrowth (expTorusMultiplier Q) hexp w := fun _ ↦ rfl
  rw [hpsi_def u, hpsi_def]
  simp only [varCoeffFirstOrderOp_apply, map_add]
  rw [distribPderivTCLM_mul hexp 0 u, distribPderivXCLM_mul hexp 0 u]
  have hx0 : distribMulTempGrowth (pderivX 0 (expTorusMultiplier Q)) (hexp.pderivX 0) u = 0 := by
    ext f
    simp only [distribMulTempGrowth_apply, zero_apply]
    have hf0 : mulTempGrowthCLM (pderivX 0 (expTorusMultiplier Q)) (hexp.pderivX 0) f = 0 := by
      ext p
      simp [mulTempGrowthCLM_apply, pderivX_expTorusMultiplier_eq_zero Q hQ 0]
    rw [hf0, map_zero]
  rw [hx0, zero_add]
  have h_comm_a :
      distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ (a₀ : ℂ))
        (isUniformTempGrowthSmooth_of_smoothTorus (fun _ ↦ (a₀ : ℂ))
          (isSmoothTorusReal_const a₀).toComplex)
        (distribMulTempGrowth (expTorusMultiplier Q) hexp (distribPderivXCLM 1 1 0 u)) =
      distribMulTempGrowth (expTorusMultiplier Q) hexp
        (distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ (a₀ : ℂ))
          (isUniformTempGrowthSmooth_of_smoothTorus (fun _ ↦ (a₀ : ℂ))
            (isSmoothTorusReal_const a₀).toComplex)
          (distribPderivXCLM 1 1 0 u)) := by
    ext f
    simp only [distribMulTempGrowth_apply]
    congr 1
    ext ⟨t, x⟩
    simp only [mulTempGrowthCLM_apply]
    ring
  have h_tq :
      distribMulTempGrowth (pderivT 0 (expTorusMultiplier Q)) (hexp.pderivT 0) u +
        distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ q₀)
          (isUniformTempGrowthSmooth_of_smoothTorus (fun _ ↦ q₀) (isSmoothTorus_const q₀))
          (distribMulTempGrowth (expTorusMultiplier Q) hexp u) =
      distribMulTempGrowth (expTorusMultiplier Q) hexp
        (distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ q p.1)
          (isUniformTempGrowthSmooth_of_smoothTorus q hq) u) := by
    ext f
    simp only [distribMulTempGrowth_apply, add_apply]
    rw [← map_add]
    congr 1
    refine TorusEuclidSchwartz.ext fun ⟨t, x⟩ ↦ ?_
    simp only [add_apply, mulTempGrowthCLM_apply]
    rw [pderivT_expTorusMultiplier Q hQ (t, x), pderivT_torusPrimitiveComplex hq t x]
    ring
  rw [h_comm_a]
  calc distribMulTempGrowth (pderivT 0 (expTorusMultiplier Q)) (hexp.pderivT 0) u +
          distribMulTempGrowth (expTorusMultiplier Q) hexp (distribPderivTCLM 1 1 0 u) +
          distribMulTempGrowth (expTorusMultiplier Q) hexp
            (distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ (a₀ : ℂ))
              (isUniformTempGrowthSmooth_of_smoothTorus (fun _ ↦ (a₀ : ℂ))
                (isSmoothTorusReal_const a₀).toComplex)
              (distribPderivXCLM 1 1 0 u)) +
          distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ q₀)
            (isUniformTempGrowthSmooth_of_smoothTorus (fun _ ↦ q₀) (isSmoothTorus_const q₀))
            (distribMulTempGrowth (expTorusMultiplier Q) hexp u)
      = (distribMulTempGrowth (expTorusMultiplier Q) hexp (distribPderivTCLM 1 1 0 u) +
          distribMulTempGrowth (expTorusMultiplier Q) hexp
            (distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ (a₀ : ℂ))
              (isUniformTempGrowthSmooth_of_smoothTorus (fun _ ↦ (a₀ : ℂ))
                (isSmoothTorusReal_const a₀).toComplex)
              (distribPderivXCLM 1 1 0 u))) +
          (distribMulTempGrowth (pderivT 0 (expTorusMultiplier Q)) (hexp.pderivT 0) u +
            distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ q₀)
              (isUniformTempGrowthSmooth_of_smoothTorus (fun _ ↦ q₀) (isSmoothTorus_const q₀))
              (distribMulTempGrowth (expTorusMultiplier Q) hexp u)) := by abel
    _ = distribMulTempGrowth (expTorusMultiplier Q) hexp (distribPderivTCLM 1 1 0 u) +
          distribMulTempGrowth (expTorusMultiplier Q) hexp
            (distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ (a₀ : ℂ))
              (isUniformTempGrowthSmooth_of_smoothTorus (fun _ ↦ (a₀ : ℂ))
                (isSmoothTorusReal_const a₀).toComplex)
              (distribPderivXCLM 1 1 0 u)) +
          distribMulTempGrowth (expTorusMultiplier Q) hexp
            (distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ q p.1)
              (isUniformTempGrowthSmooth_of_smoothTorus q hq) u) := by
        rw [h_tq]

/-! ### Section 4: Corollary 3.3 (`\label{coro_real}`), Erratum Counterexample, and Example 3.2 -/

/-- The Fourier-multiplier automorphism $\Psi_a$ and the $t$-dependent multiplication automorphism
$\Psi_q$ commute on $\mathcal{S}'(\mathbb{T}^1 \times \mathbb{R})$:
$\Psi_a \circ \Psi_q = \Psi_q \circ \Psi_a$. -/
theorem psiADistrib_psiQDistrib_comm {A : Torus 1 → ℝ} (hA : IsSmoothTorusReal A)
    {Q : Torus 1 → ℂ} (hQ : IsSmoothTorus Q) (u : TorusEuclidDistrib 1 1) :
    psiADistrib A hA (psiQDistrib Q hQ u) = psiQDistrib Q hQ (psiADistrib A hA u) := by
  have hQ' : IsSmoothTorus (fun t ↦ Complex.exp (Q t)) :=
    isSmoothTorus_iff.mpr (Complex.contDiff_exp.comp (isSmoothTorus_iff.mp hQ))
  have hexp_eq : ∀ w : TorusEuclidDistrib 1 1,
      psiQDistrib Q hQ w =
        distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ Complex.exp (Q p.1))
          (isUniformTempGrowthSmooth_of_smoothTorus (fun t ↦ Complex.exp (Q t)) hQ') w :=
    fun _ ↦ rfl
  let hphase := isUniformTempGrowthSmooth_phaseMultiplier (isSmoothTorusReal_iff.mp hA)
  change distribInvPartialFourierRn
      (distribMulTempGrowth (phaseMultiplier A) hphase
        (distribPartialFourierRn (psiQDistrib Q hQ u))) =
    psiQDistrib Q hQ
      (distribInvPartialFourierRn
        (distribMulTempGrowth (phaseMultiplier A) hphase (distribPartialFourierRn u)))
  rw [hexp_eq u,
    distribPartialFourierRn_distribMulTempGrowth_torus (fun t ↦ Complex.exp (Q t)) hQ']
  have hmul_comm :
      distribMulTempGrowth (phaseMultiplier A) hphase
        (distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ Complex.exp (Q p.1))
          (isUniformTempGrowthSmooth_of_smoothTorus (fun t ↦ Complex.exp (Q t)) hQ')
          (distribPartialFourierRn u)) =
      distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ Complex.exp (Q p.1))
        (isUniformTempGrowthSmooth_of_smoothTorus (fun t ↦ Complex.exp (Q t)) hQ')
        (distribMulTempGrowth (phaseMultiplier A) hphase
          (distribPartialFourierRn u)) := by
    ext f
    simp only [distribMulTempGrowth_apply]
    congr 1
    ext ⟨t, ξ⟩
    simp only [mulTempGrowthCLM_apply]
    ring
  rw [hmul_comm]
  have hinv_comm : ∀ v : TorusEuclidDistrib 1 1,
      distribInvPartialFourierRn
          (distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ Complex.exp (Q p.1))
            (isUniformTempGrowthSmooth_of_smoothTorus (fun t ↦ Complex.exp (Q t)) hQ') v) =
        distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ Complex.exp (Q p.1))
          (isUniformTempGrowthSmooth_of_smoothTorus (fun t ↦ Complex.exp (Q t)) hQ')
          (distribInvPartialFourierRn v) := by
    intro v
    have h1 := congr_arg distribInvPartialFourierRn
      (distribPartialFourierRn_distribMulTempGrowth_torus (fun t ↦ Complex.exp (Q t))
        hQ' (distribInvPartialFourierRn v))
    simpa only [distribPartialFourierRn_distribInvPartialFourierRn,
      distribInvPartialFourierRn_distribPartialFourierRn] using h1.symm
  rw [hexp_eq, hinv_comm]

/-- Combined conjugation automorphism $\Psi := \Psi_a \circ \Psi_q$ of
$\mathcal{S}'(\mathbb{T}^1 \times \mathbb{R})$ from Corollary 3.3 (`main_atual.tex`, line 709). -/
@[expose] def psiVarCoeffCLE {a : Torus 1 → ℝ} (ha : IsSmoothTorusReal a)
    {q : Torus 1 → ℂ} (hq : IsSmoothTorus q) :
    TorusEuclidDistrib 1 1 ≃L[ℂ] TorusEuclidDistrib 1 1 :=
  (psiQDistrib (torusPrimitiveComplex q) (torusPrimitiveComplex_smooth hq)).trans
    (psiADistrib (torusPrimitiveReal a) (torusPrimitiveReal_smooth ha))

theorem psiVarCoeffCLE_def {a : Torus 1 → ℝ} (ha : IsSmoothTorusReal a)
    {q : Torus 1 → ℂ} (hq : IsSmoothTorus q) (u : TorusEuclidDistrib 1 1) :
    psiVarCoeffCLE ha hq u =
      psiADistrib (torusPrimitiveReal a) (torusPrimitiveReal_smooth ha)
        (psiQDistrib (torusPrimitiveComplex q) (torusPrimitiveComplex_smooth hq) u) := rfl

@[simp, grind =]
theorem psiVarCoeffCLE_apply {a : Torus 1 → ℝ} (ha : IsSmoothTorusReal a)
    {q : Torus 1 → ℂ} (hq : IsSmoothTorus q) (u : TorusEuclidDistrib 1 1) :
    psiVarCoeffCLE ha hq u =
      psiADistrib (torusPrimitiveReal a) (torusPrimitiveReal_smooth ha)
        (psiQDistrib (torusPrimitiveComplex q) (torusPrimitiveComplex_smooth hq) u) := rfl

@[simp, grind =]
theorem psiVarCoeffCLE_symm_apply {a : Torus 1 → ℝ} (ha : IsSmoothTorusReal a)
    {q : Torus 1 → ℂ} (hq : IsSmoothTorus q) (u : TorusEuclidDistrib 1 1) :
    (psiVarCoeffCLE ha hq).symm u =
      (psiQDistrib (torusPrimitiveComplex q) (torusPrimitiveComplex_smooth hq)).symm
        ((psiADistrib (torusPrimitiveReal a) (torusPrimitiveReal_smooth ha)).symm u) := rfl

theorem psiVarCoeffCLE_isRegularSchwartzDistrib_iff {a : Torus 1 → ℝ} (ha : IsSmoothTorusReal a)
    {q : Torus 1 → ℂ} (hq : IsSmoothTorus q) (u : TorusEuclidDistrib 1 1) :
    IsRegularSchwartzDistrib (psiVarCoeffCLE ha hq u) ↔ IsRegularSchwartzDistrib u := by
  rw [psiVarCoeffCLE_apply, psiADistrib_isRegularSchwartzDistrib_iff,
    psiQDistrib_isRegularSchwartzDistrib_iff]

theorem psiVarCoeffCLE_symm_isRegularSchwartzDistrib_iff
    {a : Torus 1 → ℝ} (ha : IsSmoothTorusReal a) {q : Torus 1 → ℂ} (hq : IsSmoothTorus q)
    (u : TorusEuclidDistrib 1 1) :
    IsRegularSchwartzDistrib ((psiVarCoeffCLE ha hq).symm u) ↔ IsRegularSchwartzDistrib u := by
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    (psiVarCoeffCLE_isRegularSchwartzDistrib_iff ha hq ((psiVarCoeffCLE ha hq).symm u)).symm

/-- **Corollary 3.3 (forward conjugation identity)** (`arXiv:2306.15578`, Section 3.2,
lines 704–713): for $\Psi = \Psi_a \circ \Psi_q$,
$$L_0 \circ \Psi = \Psi \circ L.$$ -/
theorem corollary3_3_intertwine {a : Torus 1 → ℝ} (ha : IsSmoothTorusReal a)
    {q : Torus 1 → ℂ} (hq : IsSmoothTorus q) (u : TorusEuclidDistrib 1 1) :
    varCoeffFirstOrderOp (isSmoothTorusReal_const (torusMeanReal a))
        (isSmoothTorus_const (torusMeanComplex q)) (psiVarCoeffCLE ha hq u) =
      psiVarCoeffCLE ha hq (varCoeffFirstOrderOp ha hq u) := by
  rw [psiVarCoeffCLE_apply, psiADistrib_psiQDistrib_comm,
    proposition3_4_intertwine_psiQ, proposition3_2_intertwine_psiA,
    ← psiADistrib_psiQDistrib_comm, ← psiVarCoeffCLE_apply]

/-- **Corollary 3.3 (inverse conjugation identity)** (`arXiv:2306.15578`, Section 3.2, line 708):
for $\Psi = \Psi_a \circ \Psi_q$,
$$L \circ \Psi^{-1} = \Psi^{-1} \circ L_0.$$ -/
theorem corollary3_3_intertwine_symm {a : Torus 1 → ℝ} (ha : IsSmoothTorusReal a)
    {q : Torus 1 → ℂ} (hq : IsSmoothTorus q) (u : TorusEuclidDistrib 1 1) :
    varCoeffFirstOrderOp ha hq ((psiVarCoeffCLE ha hq).symm u) =
      (psiVarCoeffCLE ha hq).symm
        (varCoeffFirstOrderOp (isSmoothTorusReal_const (torusMeanReal a))
          (isSmoothTorus_const (torusMeanComplex q)) u) := by
  have h := congr_arg (psiVarCoeffCLE ha hq).symm
    (corollary3_3_intertwine ha hq ((psiVarCoeffCLE ha hq).symm u))
  simpa only [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply]
    using h.symm

/-- **Corollary 3.3 (SGH equivalence)** (`arXiv:2306.15578`, Section 3.2, lines 709–713):
$L = \partial_t + a(t)\partial_x + q(t)$ is Schwartz globally hypoelliptic on
$\mathbb{T}^1 \times \mathbb{R}$ if and only if the averaged constant-coefficient operator
$L_0 = \partial_t + a_0\partial_x + q_0$ is Schwartz globally hypoelliptic. -/
theorem corollary3_3_isSchwartzGloballyHypoelliptic_iff
    {a : Torus 1 → ℝ} (ha : IsSmoothTorusReal a)
    {q : Torus 1 → ℂ} (hq : IsSmoothTorus q) :
    IsSchwartzGloballyHypoelliptic (varCoeffFirstOrderOp ha hq) ↔
      IsSchwartzGloballyHypoelliptic
        (varCoeffFirstOrderOp (isSmoothTorusReal_const (torusMeanReal a))
          (isSmoothTorus_const (torusMeanComplex q))) := by
  rw [isSchwartzGloballyHypoelliptic_iff, isSchwartzGloballyHypoelliptic_iff]
  constructor
  · intro hL u hu0
    have hreg : IsRegularSchwartzDistrib
        (varCoeffFirstOrderOp ha hq ((psiVarCoeffCLE ha hq).symm u)) := by
      rw [corollary3_3_intertwine_symm]
      exact (psiVarCoeffCLE_symm_isRegularSchwartzDistrib_iff ha hq _).mpr hu0
    exact (psiVarCoeffCLE_symm_isRegularSchwartzDistrib_iff ha hq u).mp (hL _ hreg)
  · intro hL0 u hu
    have hreg : IsRegularSchwartzDistrib
        (varCoeffFirstOrderOp (isSmoothTorusReal_const (torusMeanReal a))
          (isSmoothTorus_const (torusMeanComplex q)) (psiVarCoeffCLE ha hq u)) := by
      rw [corollary3_3_intertwine]
      exact (psiVarCoeffCLE_isRegularSchwartzDistrib_iff ha hq _).mpr hu
    exact (psiVarCoeffCLE_isRegularSchwartzDistrib_iff ha hq u).mp (hL0 _ hreg)

/-- **Erratum 5 counterexample (`main_atual.tex`, line 706)**:
line 706 prints $L_0 \circ \Psi = L \circ \Psi$ (a typographical slip for
$L_0 \circ \Psi = \Psi \circ L$). For $a(t) = \sin t + 1$ and $q(t) = 0$, there exists
$u \in \mathcal{S}'(\mathbb{T}^1 \times \mathbb{R})$ such that $L_0(\Psi u) \neq L(\Psi u)$. -/
theorem corollary3_3_typo_counterexample :
    ∃ (ha : IsSmoothTorusReal (fun t : Torus 1 ↦ torusSin t + 1))
      (hq : IsSmoothTorus (fun _ : Torus 1 ↦ (0 : ℂ)))
      (u : TorusEuclidDistrib 1 1),
      varCoeffFirstOrderOp
          (isSmoothTorusReal_const (torusMeanReal (fun t : Torus 1 ↦ torusSin t + 1)))
          (isSmoothTorus_const (torusMeanComplex (fun _ : Torus 1 ↦ (0 : ℂ))))
          (psiVarCoeffCLE ha hq u) ≠
        varCoeffFirstOrderOp ha hq (psiVarCoeffCLE ha hq u) := by
  let a : Torus 1 → ℝ := fun t ↦ torusSin t + 1
  have ha : IsSmoothTorusReal a := torusSin_smooth.add contDiff_const
  let q : Torus 1 → ℂ := fun _ ↦ 0
  have hq : IsSmoothTorus q := isSmoothTorus_const 0
  let φ : TorusEuclidSchwartz 1 1 :=
    mulTempGrowthCLM (fun p : Torus 1 × Euclid 1 ↦ (p.2 0 : ℂ))
      (isUniformTempGrowthSmooth_euclidCoord 0)
      (charTensorSchwartz 0 (SchwartzMap.gaussian (V := Euclid 1) (b := (1 : ℂ)) (by simp)))
  let w : TorusEuclidDistrib 1 1 := schwartzToDistrib φ
  let u : TorusEuclidDistrib 1 1 := (psiVarCoeffCLE ha hq).symm w
  refine ⟨ha, hq, u, fun heq ↦ ?_⟩
  have hpsi_u : psiVarCoeffCLE ha hq u = w := (psiVarCoeffCLE ha hq).apply_symm_apply w
  rw [hpsi_u] at heq
  have hmean_a : torusMeanReal a = 1 := by
    rw [torusMeanReal_def]
    have hmean_sin := torusMeanReal_torusSin
    rw [torusMeanReal_def] at hmean_sin
    have hsin_cont : Continuous torusSin := torusSin_smooth.continuous
    have hint_a : ∫ t : Torus 1, a t = (∫ t : Torus 1, torusSin t) + ∫ _ : Torus 1, (1 : ℝ) :=
      integral_add (hsin_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (integrable_const 1)
    have hsin0 : ∫ t : Torus 1, torusSin t = 0 :=
      (mul_eq_zero.mp hmean_sin).resolve_left (inv_ne_zero Real.two_pi_pos.ne')
    rw [hint_a, hsin0, zero_add, integral_const, volume_real_torus_univ, pow_one, smul_eq_mul,
      mul_one, inv_mul_cancel₀ Real.two_pi_pos.ne']
  have hmean_q : torusMeanComplex q = 0 := torusMeanComplex_const 0
  let ψ : TorusEuclidSchwartz 1 1 := pderivXCLM 1 1 0 φ
  let f : TorusEuclidSchwartz 1 1 :=
    mulTempGrowthCLM (fun p : Torus 1 × Euclid 1 ↦ (torusSin p.1 : ℂ))
      (isUniformTempGrowthSmooth_of_smoothTorus (fun t ↦ (torusSin t : ℂ))
        torusSin_smooth.toComplex) ψ
  have hev := congr_arg (fun T : TorusEuclidDistrib 1 1 ↦ T f) heq
  simp only [varCoeffFirstOrderOp_apply, add_apply] at hev
  have hdiff : distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ (torusSin p.1 : ℂ))
      (isUniformTempGrowthSmooth_of_smoothTorus (fun t ↦ (torusSin t : ℂ))
        torusSin_smooth.toComplex)
      (distribPderivXCLM 1 1 0 w) f = 0 := by
    have hq0 : distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ torusMeanComplex q)
        (isUniformTempGrowthSmooth_of_smoothTorus (fun _ ↦ torusMeanComplex q)
          (isSmoothTorus_const (torusMeanComplex q))) w f =
        distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ q p.1)
          (isUniformTempGrowthSmooth_of_smoothTorus q hq) w f := by
      simp only [distribMulTempGrowth_apply]
      congr 1; ext ⟨t, x⟩; simp [mulTempGrowthCLM_apply, hmean_q, q]
    have hsub : distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ (a p.1 : ℂ))
          (isUniformTempGrowthSmooth_of_smoothTorus (fun t ↦ (a t : ℂ)) ha.toComplex)
          (distribPderivXCLM 1 1 0 w) f -
        distribMulTempGrowth (fun p : Torus 1 × Euclid 1 ↦ (torusMeanReal a : ℂ))
          (isUniformTempGrowthSmooth_of_smoothTorus (fun _ ↦ (torusMeanReal a : ℂ))
            (isSmoothTorusReal_const (torusMeanReal a)).toComplex)
          (distribPderivXCLM 1 1 0 w) f = 0 := by
      linear_combination -hev + hq0
    rw [← hsub]
    simp only [distribMulTempGrowth_apply]
    have hfn : mulTempGrowthCLM (fun p : Torus 1 × Euclid 1 ↦ (torusSin p.1 : ℂ))
          (isUniformTempGrowthSmooth_of_smoothTorus (fun t ↦ (torusSin t : ℂ))
            torusSin_smooth.toComplex) f =
        mulTempGrowthCLM (fun p : Torus 1 × Euclid 1 ↦ (a p.1 : ℂ))
          (isUniformTempGrowthSmooth_of_smoothTorus (fun t ↦ (a t : ℂ)) ha.toComplex) f -
        mulTempGrowthCLM (fun p : Torus 1 × Euclid 1 ↦ (torusMeanReal a : ℂ))
          (isUniformTempGrowthSmooth_of_smoothTorus (fun _ ↦ (torusMeanReal a : ℂ))
            (isSmoothTorusReal_const (torusMeanReal a)).toComplex) f := by
      ext ⟨t, x⟩
      simp only [mulTempGrowthCLM_apply, TorusEuclidSchwartz.sub_apply, hmean_a, a,
        Complex.ofReal_add, Complex.ofReal_one]
      ring
    rw [hfn, map_sub]
  dsimp only [w] at hdiff
  rw [distribPderivXCLM_schwartzToDistrib, distribMulTempGrowth_schwartzToDistrib,
    schwartzToDistrib_apply] at hdiff
  have hφ_im : ∀ p : Torus 1 × Euclid 1, (φ p).im = 0 := by
    intro p
    dsimp only [φ]
    rw [mulTempGrowthCLM_apply, charTensorSchwartz_apply, torusChar_zero_left, one_mul,
      SchwartzMap.gaussian_apply]
    have hexp : Complex.exp (-(1 : ℂ) * (‖p.2‖ : ℂ) ^ 2) =
        ((Real.exp (-‖p.2‖ ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [hexp]
    norm_cast
  have hψ_real : ∀ p : Torus 1 × Euclid 1, (ψ p).im = 0 := by
    intro ⟨t, x⟩
    obtain ⟨τ, rfl⟩ := surjective_torusMk t
    rw [pderivXCLM_apply]
    let curve : ℝ → ℝ := fun s ↦ (liftTorusEuclid φ ((τ, x) + s • euclidCoverBasis 0)).re
    have hcurve_diff : DifferentiableAt ℝ curve 0 := by
      have hsm_curve : ContDiff ℝ ∞
          (fun s : ℝ ↦ liftTorusEuclid φ ((τ, x) + s • euclidCoverBasis 0)) :=
        φ.smooth.comp ((contDiff_const.prodMk contDiff_const).add
          (contDiff_id.smul contDiff_const))
      exact Complex.reCLM.differentiableAt.comp 0
        ((hsm_curve.differentiable (by simp)) 0)
    have hd_c := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hcurve_diff.hasDerivAt
    have hd_fun : (fun s : ℝ ↦ liftTorusEuclid φ ((τ, x) + s • euclidCoverBasis 0)) =
        Complex.ofRealCLM ∘ curve := by
      ext s
      exact Complex.ext rfl (hφ_im _)
    rw [← hd_fun] at hd_c
    rw [(hasDerivAt_pderivX_cover φ.smooth 0 τ x).unique hd_c]
    simp
  have hψ_at_zero : (ψ (torusMk (fun _ ↦ Real.pi / 2), 0)).re = 1 := by
    rw [pderivXCLM_apply]
    have hsq : HasDerivAt (fun s : ℝ ↦ -(s ^ 2)) 0 0 := by
      convert (hasDerivAt_pow 2 (0 : ℝ)).neg using 1
      norm_num
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2)) 0 0 := by
      simpa using hsq.exp
    have hd1 : HasDerivAt (fun s : ℝ ↦ s * Real.exp (-s ^ 2)) 1 0 := by
      have hmul := (hasDerivAt_id (0 : ℝ)).mul hexp
      have hfun : (fun s : ℝ ↦ s * Real.exp (-s ^ 2)) =
          (id * fun s : ℝ ↦ Real.exp (-s ^ 2)) := rfl
      rw [hfun]
      convert hmul using 1
      simp
    have hd_c := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hd1
    have hd_fun : (fun s : ℝ ↦ liftTorusEuclid φ
          (((fun _ : Fin 1 ↦ Real.pi / 2), (0 : Euclid 1)) + s • euclidCoverBasis 0)) =
        Complex.ofRealCLM ∘ fun s : ℝ ↦ s * Real.exp (-s ^ 2) := by
      ext s
      dsimp only [Function.comp_apply, Complex.ofRealCLM_apply, φ]
      rw [liftTorusEuclid_apply, mulTempGrowthCLM_apply, charTensorSchwartz_apply,
        torusChar_zero_left, one_mul, SchwartzMap.gaussian_apply]
      have hsnd : (((fun _ : Fin 1 ↦ Real.pi / 2), (0 : Euclid 1)) +
          s • euclidCoverBasis 0).2 = s • (EuclideanSpace.single 0 (1 : ℝ) : Euclid 1) := by
        simp [euclidCoverBasis_def]
      rw [hsnd]
      have hcoord : ((s • (EuclideanSpace.single 0 (1 : ℝ) : Euclid 1)) 0 : ℂ) = (s : ℂ) := by
        simp [PiLp.smul_apply]
      have hnorm : ‖s • (EuclideanSpace.single 0 (1 : ℝ) : Euclid 1)‖ ^ 2 = s ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton]
        simp [PiLp.smul_apply, Real.norm_eq_abs, sq_abs]
      rw [hcoord]
      have harg : (-1 : ℂ) * (‖s • (EuclideanSpace.single 0 (1 : ℝ) : Euclid 1)‖ ^ 2 : ℂ) =
          ((-s ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, hnorm]
        push_cast
        ring
      rw [harg, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    rw [← hd_fun] at hd_c
    rw [(hasDerivAt_pderivX_cover φ.smooth 0 (fun _ : Fin 1 ↦ Real.pi / 2) 0).unique hd_c]
    simp
  let g : Torus 1 × Euclid 1 → ℝ := fun p ↦ (torusSin p.1 * (ψ p).re) ^ 2
  have hg_eq : (fun p : Torus 1 × Euclid 1 ↦
        mulTempGrowthCLM (fun q : Torus 1 × Euclid 1 ↦ (torusSin q.1 : ℂ))
          (isUniformTempGrowthSmooth_of_smoothTorus (fun t ↦ (torusSin t : ℂ))
            torusSin_smooth.toComplex) ψ p * f p) =
      fun p ↦ (g p : ℂ) := by
    ext p
    dsimp only [f, g]
    rw [mulTempGrowthCLM_apply]
    have hψ_coe : ψ p = ((ψ p).re : ℂ) := Complex.ext rfl (hψ_real p)
    conv_lhs => rw [hψ_coe]
    push_cast
    ring
  rw [hg_eq] at hdiff
  have hint_c : Integrable (fun p : Torus 1 × Euclid 1 ↦ (g p : ℂ)) volume := by
    rw [← hg_eq]
    let M₀ : ℝ := gradedSeminorm 1 1 0 ψ
    have hdom : Integrable (fun p : Torus 1 × Euclid 1 ↦
          M₀ * ‖mulTempGrowthCLM (fun q : Torus 1 × Euclid 1 ↦ (torusSin q.1 : ℂ))
            (isUniformTempGrowthSmooth_of_smoothTorus (fun t ↦ (torusSin t : ℂ))
              torusSin_smooth.toComplex) f p‖) volume :=
      (integrable_torusEuclidSchwartz _).norm.const_mul M₀
    refine Integrable.mono' hdom
      (((mulTempGrowthCLM (fun q : Torus 1 × Euclid 1 ↦ (torusSin q.1 : ℂ))
        (isUniformTempGrowthSmooth_of_smoothTorus (fun t ↦ (torusSin t : ℂ))
          torusSin_smooth.toComplex) ψ).continuous.mul f.continuous).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ ?_)
    have hψ_bd : ‖ψ p‖ ≤ M₀ :=
      (norm_apply_le_schwartzTorusSeminorm ψ p.1 p.2).trans
        (schwartzTorusSeminorm_le_gradedSeminorm (by simp) ψ)
    dsimp only [f]
    simp only [mulTempGrowthCLM_apply, norm_mul]
    have hcomm_r : ‖(torusSin p.1 : ℂ)‖ * ‖ψ p‖ * (‖(torusSin p.1 : ℂ)‖ * ‖ψ p‖) =
        ‖ψ p‖ * (‖(torusSin p.1 : ℂ)‖ * (‖(torusSin p.1 : ℂ)‖ * ‖ψ p‖)) := by ring
    rw [hcomm_r]
    exact mul_le_mul_of_nonneg_right hψ_bd
      (mul_nonneg (norm_nonneg (torusSin p.1 : ℂ))
        (mul_nonneg (norm_nonneg (torusSin p.1 : ℂ)) (norm_nonneg (ψ p))))
  have hint_g : Integrable g volume := by
    simpa using Complex.reCLM.integrable_comp hint_c
  have hre_int : ∫ p : Torus 1 × Euclid 1, g p = 0 := by
    have h1 := congr_arg Complex.re hdiff
    rw [Complex.zero_re] at h1
    have hcomm := Complex.reCLM.integral_comp_comm hint_c
    dsimp only [Complex.reCLM_apply, Complex.ofReal_re] at hcomm
    rw [hcomm]
    exact h1
  have hg_cont : Continuous g :=
    ((torusSin_smooth.continuous.comp continuous_fst).mul
      (Complex.continuous_re.comp ψ.continuous)).pow 2
  have hg_ae : g =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hint_g).mp hre_int
  have hg_zero : g = 0 := (hg_cont.ae_eq_iff_eq volume continuous_const).mp hg_ae
  have hpt0 := congr_fun hg_zero (torusMk (fun _ ↦ Real.pi / 2), 0)
  dsimp only [g, Pi.zero_apply] at hpt0
  rw [torusSin_torusMk, Real.sin_pi_div_two, hψ_at_zero] at hpt0
  norm_num at hpt0

/-- Coefficient $a(t) = a(\sin t + 1)$ of the variable-coefficient operator $L_1 = \partial_t +
a(\sin t + 1)\partial_x + q$ in Example 3.2 (`arXiv:2306.15578`, Section 3.2, lines 741–747). -/
@[expose] def example3_2_coeff (a : ℝ) : Torus 1 → ℝ :=
  fun t ↦ a * (torusSin t + 1)

theorem example3_2_coeff_def (a : ℝ) (t : Torus 1) :
    example3_2_coeff a t = a * (torusSin t + 1) := rfl

@[simp, grind =]
theorem example3_2_coeff_apply (a : ℝ) (t : Torus 1) :
    example3_2_coeff a t = a * (torusSin t + 1) := rfl

theorem example3_2_coeff_smooth (a : ℝ) : IsSmoothTorusReal (example3_2_coeff a) :=
  contDiff_const.mul (torusSin_smooth.add contDiff_const)

theorem torusMeanReal_example3_2_coeff (a : ℝ) :
    torusMeanReal (example3_2_coeff a) = a := by
  have hsin_int : ∫ t : Torus 1, torusSin t = 0 := by
    have h1 := torusMeanReal_torusSin
    rw [torusMeanReal_def] at h1
    exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero Real.two_pi_pos.ne')
  rw [torusMeanReal_def]
  have heq : (fun t : Torus 1 ↦ example3_2_coeff a t) = fun t ↦ a * torusSin t + a := by
    ext t; simp [mul_add]
  rw [heq, integral_add
    ((torusSin_smooth.continuous.const_mul a).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (integrable_const a),
    integral_const_mul, hsin_int, mul_zero, zero_add, integral_const,
    volume_real_torus_univ, pow_one, smul_eq_mul]
  field_simp [Real.two_pi_pos.ne']

/-- **Example 3.2 (reduction to constant coefficients)** (`arXiv:2306.15578`, Section 3.2,
lines 741–747): for $a \in \mathbb{R}$ and $q \in \mathbb{C}$, the operator
$L_1 = \partial_t + a(\sin t + 1)\partial_x + q$ is Schwartz globally hypoelliptic on
$\mathbb{T}^1 \times \mathbb{R}$ if and only if the averaged constant-coefficient operator
$\partial_t + a\partial_x + q$ is Schwartz globally hypoelliptic. -/
theorem example3_2_isSchwartzGloballyHypoelliptic_iff_const (a : ℝ) (q : ℂ) :
    IsSchwartzGloballyHypoelliptic
        (varCoeffFirstOrderOp (example3_2_coeff_smooth a) (isSmoothTorus_const q)) ↔
      IsSchwartzGloballyHypoelliptic
        (varCoeffFirstOrderOp (isSmoothTorusReal_const a) (isSmoothTorus_const q)) := by
  have hcor := corollary3_3_isSchwartzGloballyHypoelliptic_iff
    (example3_2_coeff_smooth a) (isSmoothTorus_const q)
  have hmean_a := torusMeanReal_example3_2_coeff a
  have hmean_q := torusMeanComplex_const q
  have hop_eq : varCoeffFirstOrderOp
      (isSmoothTorusReal_const (torusMeanReal (example3_2_coeff a)))
      (isSmoothTorus_const (torusMeanComplex (fun _ : Torus 1 ↦ q))) =
    varCoeffFirstOrderOp (isSmoothTorusReal_const a) (isSmoothTorus_const q) := by
    ext u f
    simp [varCoeffFirstOrderOp_apply, hmean_a, hmean_q]
  rw [hop_eq] at hcor
  exact hcor

/-- **Example 3.2** (`arXiv:2306.15578`, Section 3.2, lines 741–747):
for $a \in \mathbb{R}$ and $q \in \mathbb{C}$, the variable-coefficient operator
$L_1 = \partial_t + a(\sin t + 1)\partial_x + q$ is Schwartz globally hypoelliptic on
$\mathbb{T}^1 \times \mathbb{R}$ if and only if $\mathrm{Re}(q) \neq 0$, or
$\mathrm{Re}(q) = a = 0$ and $\mathrm{Im}(q) \notin \mathbb{Z}$. -/
theorem example3_2_isSchwartzGloballyHypoelliptic_iff (a : ℝ) (q : ℂ) :
    IsSchwartzGloballyHypoelliptic
        (varCoeffFirstOrderOp (example3_2_coeff_smooth a) (isSmoothTorus_const q)) ↔
      q.re ≠ 0 ∨ (q.re = 0 ∧ a = 0 ∧ q.im ∉ Set.range (Int.cast : ℤ → ℝ)) := by
  rw [example3_2_isSchwartzGloballyHypoelliptic_iff_const]
  have hop : varCoeffFirstOrderOp (isSmoothTorusReal_const a) (isSmoothTorus_const q) =
      firstOrderConstOp 1 (a : ℂ) q := by
    have hmul_c : ∀ (c : ℂ) (hc : IsUniformTempGrowthSmooth (fun _ : Torus 1 × Euclid 1 ↦ c))
        (g : TorusEuclidSchwartz 1 1), mulTempGrowthCLM (fun _ ↦ c) hc g = c • g := fun c _ g ↦ by
      ext p; simp [mulTempGrowthCLM_apply]
    ext u f
    simp [varCoeffFirstOrderOp_apply, firstOrderConstOp_def, hmul_c]
  rw [hop, isSchwartzGloballyHypoelliptic_firstOrderT_real_iff]

end

end Papers.arxiv_2306_15578
