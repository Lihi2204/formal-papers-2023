module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Selimis, Kostas P. Peppas, George
   C. Alexandropoulos, Fotis I. Lazarakis, "On the Performance Analysis of RIS-Empowered
   Communications Over Nakagami-m Fading", arXiv:2309.11893 (v1),
   https://arxiv.org/abs/2309.11893. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2309_11893.RPSInversion
public import Papers.arxiv_2309_11893.RPSSNRStatistics
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.PfaffExtension
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Nakagami.Moments

/-!
# Higher-Order Moment Extraction for RPS (Eq. (8))

This module formalizes the $k$-th moment extraction identity from even-order derivatives of the
product Hankel characteristic function at the origin (Section III, Eq. (8))
for all $k \in \mathbb{N}$, together with the explicit $k = 1$ linear-$N$ closed forms and the
Erratum #2 counterexample for the missing $\rho^k$ prefactor, for Selimis, Peppas, Alexandropoulos,
and Lazarakis, *On the Performance Analysis of RIS-Empowered Communications Over Nakagami-$m$
Fading* (`arXiv:2309.11893v1`).

## Main declarations

- `rpsMomentFromHankel` & `rpsMomentFromHankelScaled`: Unscaled paper Eq. (8) expression and the
  repaired $\rho^k$-scaled moment formula.
- `integral_pow_mul_sq_norm_eq_rpsMomentFromHankelScaled`: General-order Eq. (8) moment identity
  $\mathbb{E}[(\rho\,\|V\|^2)^k] = \rho^k (-4)^k \frac{(k!)^2}{(2k)!} H^{(2k)}(0)$ for any 2D
  random vector $V$ with even radial characteristic function $H(\|\xi\|)$ and finite $2k$-th moment.
- `integral_pow_rpsSNR_eq_rpsMomentFromHankelScaled` &
  `integral_pow_rpsSNR_noDirect_eq_rpsMomentFromHankelScaled`: All-order ($k \in \mathbb{N}$)
  instantiation of Eq. (8) for `rpsSNR` with and without a direct link.
- `rpsMomentFromHankel_nakagami_one`, `rpsMomentFromHankel_doubleNakagami_one`,
  `rpsMomentFromHankel_rpsCharacteristicHankel_one`: Explicit $k = 1$ evaluations and linear-$N$
  scaling.
- `rpsMomentFromHankel_erratum_counterexample`: Explicit counterexample showing Eq. (8) as written
  omits the transmit-SNR factor $\rho^k$.

## Source correspondence

- Eq. (8) (`RISCOMMLsubmitted.tex:138-141`): `rpsMomentFromHankel`, `rpsMomentFromHankelScaled`,
  `integral_pow_mul_sq_norm_eq_rpsMomentFromHankelScaled`,
  `integral_pow_rpsSNR_eq_rpsMomentFromHankelScaled`,
  `integral_pow_rpsSNR_noDirect_eq_rpsMomentFromHankelScaled`,
  `rpsMomentFromHankel_nakagami_one`, `rpsMomentFromHankel_doubleNakagami_one`,
  `rpsMomentFromHankel_rpsCharacteristicHankel_one`, `rpsMomentFromHankel_erratum_counterexample`.
-/

namespace Papers.arxiv_2309_11893

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology NNReal ENNReal InnerProductSpace

public section

/-! ### Moment Extraction Formulas (Eq. (8)) -/

/-- Higher-order moment extraction formula from even-order derivatives of $\mathcal{H}(t)$
at $t = 0$: $(-4)^k \frac{(k!)^2}{(2k)!} \left.\frac{\mathrm{d}^{2k}}{\mathrm{d}t^{2k}}
\mathcal{H}(t)\right|_{t=0}$ (Section III, Eq. (8), verbatim without
$\rho^k$). -/
@[expose, nolint defsWithUnderscore]
noncomputable def rpsMomentFromHankel (H : ℝ → ℝ) (k : ℕ) : ℝ :=
  (-4 : ℝ) ^ k * ((k.factorial : ℝ) ^ 2 / ((2 * k).factorial : ℝ)) * iteratedDeriv (2 * k) H 0

/-- Unfolding lemma for `rpsMomentFromHankel`. -/
theorem rpsMomentFromHankel_def (H : ℝ → ℝ) (k : ℕ) :
    rpsMomentFromHankel H k =
      (-4 : ℝ) ^ k * ((k.factorial : ℝ) ^ 2 / ((2 * k).factorial : ℝ)) *
        iteratedDeriv (2 * k) H 0 :=
  rfl

/-- Repaired Eq. (8) moment formula including the transmit-SNR prefactor $\rho^k$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def rpsMomentFromHankelScaled (ρ : ℝ) (H : ℝ → ℝ) (k : ℕ) : ℝ :=
  ρ ^ k * rpsMomentFromHankel H k

/-- Unfolding lemma for `rpsMomentFromHankelScaled`. -/
theorem rpsMomentFromHankelScaled_def (ρ : ℝ) (H : ℝ → ℝ) (k : ℕ) :
    rpsMomentFromHankelScaled ρ H k = ρ ^ k * rpsMomentFromHankel H k :=
  rfl

/-! ### General-Order ($k \in \mathbb{N}$) Moment Extraction via Projected Cosine Derivatives -/

private lemma iteratedDeriv_add_two_cos :
    ∀ n : ℕ, iteratedDeriv (n + 2) Real.cos = fun x ↦ -iteratedDeriv n Real.cos x
  | 0 => by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv Real.cos = fun y ↦ -Real.sin y from funext fun y ↦ Real.deriv_cos]
    ext x
    simp
  | n + 1 => by
    rw [iteratedDeriv_succ, iteratedDeriv_add_two_cos n]
    ext x
    rw [deriv.fun_neg, iteratedDeriv_succ]

private lemma iteratedDeriv_cos_two_mul_zero :
    ∀ k : ℕ, iteratedDeriv (2 * k) Real.cos 0 = (-1 : ℝ) ^ k
  | 0 => by simp
  | k + 1 => by
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, iteratedDeriv_add_two_cos (2 * k)]
    dsimp only
    rw [iteratedDeriv_cos_two_mul_zero k, pow_succ]
    ring

private lemma abs_pow_le_one_add_pow {x : ℝ} {j m : ℕ} (hjm : j ≤ m) :
    |x| ^ j ≤ 1 + |x| ^ m := by
  by_cases hx : |x| ≤ 1
  · linarith [pow_le_one₀ (abs_nonneg x) hx (n := j), pow_nonneg (abs_nonneg x) m]
  · have h1 : 1 ≤ |x| := le_of_not_ge hx
    linarith [pow_le_pow_right₀ h1 hjm]

private lemma integrable_abs_pow_of_le {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {X : Ω₀ → ℝ} (hX_ae : AEMeasurable X P) {j m : ℕ} (hjm : j ≤ m)
    (hX_int : Integrable (fun ω ↦ |X ω| ^ m) P) : Integrable (fun ω ↦ |X ω| ^ j) P := by
  refine ((integrable_const (1 : ℝ)).add hX_int).mono'
    ((continuous_abs.pow j).aestronglyMeasurable.comp_aemeasurable hX_ae) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  exact abs_pow_le_one_add_pow hjm

private lemma iteratedDeriv_integral_cos_mul {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {X : Ω₀ → ℝ} (hX_ae : AEMeasurable X P) {m : ℕ}
    (hX_int : Integrable (fun ω ↦ |X ω| ^ m) P) :
    ∀ {n : ℕ}, n ≤ m → ∀ t : ℝ,
      iteratedDeriv n (fun s ↦ ∫ ω, Real.cos (s * X ω) ∂P) t =
        ∫ ω, iteratedDeriv n Real.cos (t * X ω) * X ω ^ n ∂P
  | 0, _, t => by simp
  | n + 1, hn, t => by
    have hfun : iteratedDeriv n (fun s ↦ ∫ ω, Real.cos (s * X ω) ∂P) =
        fun s ↦ ∫ ω, iteratedDeriv n Real.cos (s * X ω) * X ω ^ n ∂P :=
      funext (iteratedDeriv_integral_cos_mul hX_ae hX_int (Nat.le_of_succ_le hn))
    rw [iteratedDeriv_succ, hfun]
    let F : ℝ → Ω₀ → ℝ := fun s ω ↦ iteratedDeriv n Real.cos (s * X ω) * X ω ^ n
    let F' : ℝ → Ω₀ → ℝ := fun s ω ↦ iteratedDeriv (n + 1) Real.cos (s * X ω) * X ω ^ (n + 1)
    have hmeas_F : ∀ s : ℝ, AEStronglyMeasurable (F s) P := fun s ↦
      ((Real.differentiable_iteratedDeriv_cos n).continuous.comp
        (continuous_const.mul continuous_id) |>.mul (continuous_pow n)).aestronglyMeasurable
        |>.comp_aemeasurable hX_ae
    have hmeas_F' : AEStronglyMeasurable (F' t) P :=
      ((Real.differentiable_iteratedDeriv_cos (n + 1)).continuous.comp
        (continuous_const.mul continuous_id) |>.mul (continuous_pow (n + 1))).aestronglyMeasurable
        |>.comp_aemeasurable hX_ae
    have hF_int : Integrable (F t) P :=
      (integrable_abs_pow_of_le hX_ae (Nat.le_of_succ_le hn) hX_int).mono' (hmeas_F t)
        (ae_of_all _ fun ω ↦ by
          dsimp only [F]
          rw [Real.norm_eq_abs, abs_mul, abs_pow]
          exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg _) _)
            (Real.abs_iteratedDeriv_cos_le_one n _))
    have hbound : Integrable (fun ω ↦ |X ω| ^ (n + 1)) P :=
      integrable_abs_pow_of_le hX_ae hn hX_int
    have hdom : ∀ᵐ ω ∂P, ∀ s ∈ (Set.univ : Set ℝ), ‖F' s ω‖ ≤ |X ω| ^ (n + 1) :=
      ae_of_all _ fun ω s _ ↦ by
        dsimp only [F']
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg _) _)
          (Real.abs_iteratedDeriv_cos_le_one (n + 1) _)
    have hderiv : ∀ᵐ ω ∂P, ∀ s ∈ (Set.univ : Set ℝ), HasDerivAt (fun u ↦ F u ω) (F' s ω) s :=
      ae_of_all _ fun ω s _ ↦ by
        have h1 : HasDerivAt (iteratedDeriv n Real.cos)
            (iteratedDeriv (n + 1) Real.cos (s * X ω)) (s * X ω) := by
          rw [iteratedDeriv_succ]
          exact (Real.differentiable_iteratedDeriv_cos n (s * X ω)).hasDerivAt
        have h2 : HasDerivAt (fun u : ℝ ↦ u * X ω) (X ω) s := by
          simpa using (hasDerivAt_id' s).mul_const (X ω)
        have h3 := (h1.comp s h2).mul_const (X ω ^ n)
        exact h3.congr_deriv (by dsimp only [F']; rw [pow_succ]; ring)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
      (Eventually.of_forall hmeas_F) hF_int hmeas_F' hdom hbound hderiv).2.deriv

private lemma integral_cos_pow_two_mul_two_pi :
    ∀ k : ℕ, ∫ θ in (0 : ℝ)..(2 * π), Real.cos θ ^ (2 * k) =
      2 * π * ((2 * k).factorial : ℝ) / (4 ^ k * (k.factorial : ℝ) ^ 2)
  | 0 => by simp
  | k + 1 => by
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, integral_cos_pow, Real.sin_two_pi, Real.sin_zero,
      mul_zero, mul_zero, sub_zero, zero_div, zero_add, integral_cos_pow_two_mul_two_pi k]
    have hfac1 : ((2 * k + 2).factorial : ℝ) =
        ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hfac2 : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac1, hfac2, pow_succ]
    have hne1 : (4 : ℝ) ^ k ≠ 0 := by positivity
    have hne2 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hne3 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have hne4 : ((k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hne1, hne2, hne3, hne4]
    ring

private lemma integral_cos_sub_pow_two_mul_two_pi (k : ℕ) (φ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.cos (θ - φ) ^ (2 * k) =
      2 * π * ((2 * k).factorial : ℝ) / (4 ^ k * (k.factorial : ℝ) ^ 2) := by
  have hper : Function.Periodic (fun θ : ℝ ↦ Real.cos θ ^ (2 * k)) (2 * π) := fun θ ↦ by
    simp [Real.cos_add_two_pi]
  rw [intervalIntegral.integral_comp_sub_right (fun θ : ℝ ↦ Real.cos θ ^ (2 * k)) φ,
    show 0 - φ = -φ by ring, show 2 * π - φ = -φ + 2 * π by ring,
    hper.intervalIntegral_add_eq (-φ) 0, zero_add, integral_cos_pow_two_mul_two_pi k]

/-- General-order Eq. (8) moment identity: if $V$ is a 2D random vector whose characteristic
function equals $H(\|\xi\|)$ for an even function $H : \mathbb{R} \to \mathbb{R}$ and
$\mathbb{E}[\|V\|^{2k}] < \infty$, then
$\mathbb{E}[(\rho\,\|V\|^2)^k] = \rho^k (-4)^k \frac{(k!)^2}{(2k)!} H^{(2k)}(0)$. -/
theorem integral_pow_mul_sq_norm_eq_rpsMomentFromHankelScaled {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {V : Ω₀ → EuclideanSpace ℝ (Fin 2)}
    {H : ℝ → ℝ} (ρ : ℝ) (k : ℕ) (hV : AEMeasurable V P)
    (hcf : ∀ ξ : EuclideanSpace ℝ (Fin 2), charFun (P.map V) ξ = (H ‖ξ‖ : ℂ))
    (hH_even : ∀ t : ℝ, H (-t) = H t)
    (hV_int : Integrable (fun ω ↦ ‖V ω‖ ^ (2 * k)) P) :
    ∫ ω, (ρ * ‖V ω‖ ^ 2) ^ k ∂P = rpsMomentFromHankelScaled ρ H k := by
  have hH_eq_cos : ∀ θ : ℝ,
      H = fun t ↦ ∫ ω, Real.cos (t * ⟪MeasureTheory.polarVec2D 1 θ, V ω⟫_ℝ) ∂P := by
    intro θ; ext t
    have hH_abs : H |t| = H t := by
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]
      · rw [abs_of_nonpos ht, hH_even t]
    have hcf_t := congrArg Complex.re (hcf (MeasureTheory.polarVec2D t θ))
    rw [MeasureTheory.norm_polarVec2D, hH_abs, Complex.ofReal_re, charFun_apply,
      integral_map hV (by fun_prop)] at hcf_t
    have hint_exp : Integrable (fun ω ↦
        Complex.exp (⟪V ω, MeasureTheory.polarVec2D t θ⟫_ℝ * Complex.I)) P :=
      (integrable_const (1 : ℝ)).mono' ((by fun_prop : Continuous fun v :
          EuclideanSpace ℝ (Fin 2) ↦
          Complex.exp (⟪v, MeasureTheory.polarVec2D t θ⟫_ℝ * Complex.I)).aestronglyMeasurable
        |>.comp_aemeasurable hV) (ae_of_all _ fun ω ↦ by
          rw [Complex.norm_exp_ofReal_mul_I])
    have hre := Complex.reCLM.integral_comp_comm hint_exp
    simp only [Complex.reCLM_apply] at hre
    rw [← hcf_t, ← hre]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    have hsmul : MeasureTheory.polarVec2D t θ = t • MeasureTheory.polarVec2D 1 θ := by
      ext i; fin_cases i <;> simp [MeasureTheory.polarVec2D_apply_zero,
        MeasureTheory.polarVec2D_apply_one]
    rw [Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
      show (Complex.sin (⟪V ω, MeasureTheory.polarVec2D t θ⟫_ℝ : ℂ) * Complex.I).re = 0 by
        simp [Complex.sin_ofReal_im], add_zero, hsmul, real_inner_smul_right, real_inner_comm]
  have hderiv_θ : ∀ θ : ℝ, iteratedDeriv (2 * k) H 0 =
      (-1 : ℝ) ^ k * ∫ ω, ⟪MeasureTheory.polarVec2D 1 θ, V ω⟫_ℝ ^ (2 * k) ∂P := by
    intro θ
    let X : Ω₀ → ℝ := fun ω ↦ ⟪MeasureTheory.polarVec2D 1 θ, V ω⟫_ℝ
    have hX_ae : AEMeasurable X P :=
      (continuous_const.inner continuous_id).aestronglyMeasurable.aemeasurable.comp_aemeasurable hV
    have hX_int : Integrable (fun ω ↦ |X ω| ^ (2 * k)) P :=
      hV_int.mono' ((continuous_abs.pow (2 * k)).aestronglyMeasurable.comp_aemeasurable hX_ae)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
          have hcs : |X ω| ≤ ‖V ω‖ := by
            simpa [X, MeasureTheory.norm_polarVec2D] using
              abs_real_inner_le_norm (MeasureTheory.polarVec2D 1 θ) (V ω)
          exact pow_le_pow_left₀ (abs_nonneg _) hcs (2 * k))
    have hd := iteratedDeriv_integral_cos_mul hX_ae hX_int le_rfl 0
    rw [← hH_eq_cos θ] at hd
    rw [hd, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [zero_mul, iteratedDeriv_cos_two_mul_zero k]
  let μθ : Measure ℝ := volume.restrict (Ioc 0 (2 * π))
  have hprod_int : Integrable (Function.uncurry fun θ ω ↦
      ⟪MeasureTheory.polarVec2D 1 θ, V ω⟫_ℝ ^ (2 * k)) (μθ.prod P) := by
    have hcont_pair : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        ⟪MeasureTheory.polarVec2D 1 p.1, p.2⟫_ℝ ^ (2 * k) :=
      ((MeasureTheory.continuous_polarVec2D.comp
        (continuous_const.prodMk continuous_fst)).inner continuous_snd).pow (2 * k)
    have hae_pair : AEMeasurable (fun p : ℝ × Ω₀ ↦ (p.1, V p.2)) (μθ.prod P) :=
      aemeasurable_id.prodMap hV
    have hbound_prod : Integrable (fun p : ℝ × Ω₀ ↦ ‖V p.2‖ ^ (2 * k)) (μθ.prod P) := by
      have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μθ :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      simpa using h1.mul_prod hV_int
    refine hbound_prod.mono' (hcont_pair.aestronglyMeasurable.comp_aemeasurable hae_pair)
      (ae_of_all _ fun ⟨θ, ω⟩ ↦ ?_)
    dsimp only [Function.uncurry_apply_pair]
    rw [Real.norm_eq_abs, abs_pow]
    have hcs : |⟪MeasureTheory.polarVec2D 1 θ, V ω⟫_ℝ| ≤ ‖V ω‖ := by
      simpa [MeasureTheory.norm_polarVec2D] using
        abs_real_inner_le_norm (MeasureTheory.polarVec2D 1 θ) (V ω)
    exact pow_le_pow_left₀ (abs_nonneg _) hcs (2 * k)
  have hswap := integral_integral_swap hprod_int
  have havg_inner : ∀ ω : Ω₀,
      (∫ θ in Ioc (0 : ℝ) (2 * π), ⟪MeasureTheory.polarVec2D 1 θ, V ω⟫_ℝ ^ (2 * k)) =
        (2 * π * ((2 * k).factorial : ℝ) / (4 ^ k * (k.factorial : ℝ) ^ 2)) *
          ‖V ω‖ ^ (2 * k) := by
    intro ω
    obtain ⟨φ, _, _, hφ⟩ := exists_polarVec2D_Ico (V ω)
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    have hrew : (fun θ : ℝ ↦ ⟪MeasureTheory.polarVec2D 1 θ, V ω⟫_ℝ ^ (2 * k)) =
        fun θ : ℝ ↦ ‖V ω‖ ^ (2 * k) * Real.cos (θ - φ) ^ (2 * k) := by
      ext θ
      conv_lhs => rw [← hφ, MeasureTheory.inner_polarVec2D]
      rw [one_mul, mul_pow]
    rw [hrew, intervalIntegral.integral_const_mul, integral_cos_sub_pow_two_mul_two_pi k φ,
      mul_comm]
  have hconst_int : (∫ _ in Ioc (0 : ℝ) (2 * π), iteratedDeriv (2 * k) H 0) =
      2 * π * iteratedDeriv (2 * k) H 0 := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have hmain : 2 * π * iteratedDeriv (2 * k) H 0 =
      (-1 : ℝ) ^ k * (2 * π * ((2 * k).factorial : ℝ) / (4 ^ k * (k.factorial : ℝ) ^ 2)) *
        ∫ ω, ‖V ω‖ ^ (2 * k) ∂P := by
    rw [← hconst_int]
    calc ∫ θ in Ioc (0 : ℝ) (2 * π), iteratedDeriv (2 * k) H 0
      _ = ∫ θ in Ioc (0 : ℝ) (2 * π),
            (-1 : ℝ) ^ k * ∫ ω, ⟪MeasureTheory.polarVec2D 1 θ, V ω⟫_ℝ ^ (2 * k) ∂P :=
          setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ hderiv_θ θ
      _ = (-1 : ℝ) ^ k * ∫ θ in Ioc (0 : ℝ) (2 * π),
            ∫ ω, ⟪MeasureTheory.polarVec2D 1 θ, V ω⟫_ℝ ^ (2 * k) ∂P :=
          integral_const_mul _ _
      _ = (-1 : ℝ) ^ k * ∫ ω,
            (∫ θ in Ioc (0 : ℝ) (2 * π), ⟪MeasureTheory.polarVec2D 1 θ, V ω⟫_ℝ ^ (2 * k)) ∂P := by
          rw [hswap]
      _ = (-1 : ℝ) ^ k * ∫ ω,
            (2 * π * ((2 * k).factorial : ℝ) / (4 ^ k * (k.factorial : ℝ) ^ 2)) *
              ‖V ω‖ ^ (2 * k) ∂P := by
          congr 1; exact integral_congr_ae (ae_of_all _ havg_inner)
      _ = (-1 : ℝ) ^ k * (2 * π * ((2 * k).factorial : ℝ) / (4 ^ k * (k.factorial : ℝ) ^ 2)) *
            ∫ ω, ‖V ω‖ ^ (2 * k) ∂P := by
          rw [integral_const_mul]; ring
  have h_lhs : ∫ ω, (ρ * ‖V ω‖ ^ 2) ^ k ∂P = ρ ^ k * ∫ ω, ‖V ω‖ ^ (2 * k) ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [mul_pow, ← pow_mul]
  rw [h_lhs, rpsMomentFromHankelScaled_def, rpsMomentFromHankel_def]
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2kf : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
  have hderiv_val : iteratedDeriv (2 * k) H 0 =
      (-1 : ℝ) ^ k * (((2 * k).factorial : ℝ) / (4 ^ k * (k.factorial : ℝ) ^ 2)) *
        ∫ ω, ‖V ω‖ ^ (2 * k) ∂P := by
    apply mul_left_cancel₀ hpi
    rw [hmain]; ring
  rw [hderiv_val]
  have hsign : (-4 : ℝ) ^ k * (-1 : ℝ) ^ k = (4 : ℝ) ^ k := by
    rw [← mul_pow]; norm_num
  calc ρ ^ k * ∫ ω, ‖V ω‖ ^ (2 * k) ∂P
    _ = ρ ^ k * ((4 : ℝ) ^ k * ((k.factorial : ℝ) ^ 2 / ((2 * k).factorial : ℝ)) *
          (((2 * k).factorial : ℝ) / (4 ^ k * (k.factorial : ℝ) ^ 2)) *
          ∫ ω, ‖V ω‖ ^ (2 * k) ∂P) := by
        congr 1; field_simp [h4, hkf, h2kf]
    _ = ρ ^ k * ((-4 : ℝ) ^ k * ((k.factorial : ℝ) ^ 2 / ((2 * k).factorial : ℝ)) *
          ((-1 : ℝ) ^ k * (((2 * k).factorial : ℝ) / (4 ^ k * (k.factorial : ℝ) ^ 2)) *
            ∫ ω, ‖V ω‖ ^ (2 * k) ∂P)) := by
        rw [← hsign]; ring

/-! ### All-Order Moment Instantiation for `rpsSNR` (With and Without Direct Link) -/

private lemma integrable_abs_pow_of_hasLaw_nakagami {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {X : Ω₀ → ℝ} {m Ω : ℝ}
    (hX : HasLaw X (TauCeti.Probability.nakagamiMeasure m Ω) P) (p : ℕ) :
    Integrable (fun ω ↦ |X ω| ^ p) P := by
  have hint_law : Integrable (fun x : ℝ ↦ |x| ^ p) (TauCeti.Probability.nakagamiMeasure m Ω) := by
    refine (TauCeti.Probability.integrable_pow_nakagamiMeasure m Ω p).congr ?_
    filter_upwards [TauCeti.Probability.ae_pos_nakagamiMeasure m Ω] with x hx
    rw [abs_of_pos hx]
  exact (integrable_map_measure (by fun_prop) hX.aemeasurable).mp (hX.map_eq.symm ▸ hint_law)

private lemma integrable_abs_mul_pow_of_hasLaw_nakagami {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {H G : Ω₀ → ℝ} {mH mG ΩH ΩG : ℝ}
    (hH : HasLaw H (TauCeti.Probability.nakagamiMeasure mH ΩH) P)
    (hG : HasLaw G (TauCeti.Probability.nakagamiMeasure mG ΩG) P)
    (hindep : IndepFun H G P) (p : ℕ) :
    Integrable (fun ω ↦ |H ω * G ω| ^ p) P := by
  have h1 := integrable_abs_pow_of_hasLaw_nakagami hH p
  have h2 := integrable_abs_pow_of_hasLaw_nakagami hG p
  have hind : IndepFun (fun ω ↦ |H ω| ^ p) (fun ω ↦ |G ω| ^ p) P :=
    hindep.comp (continuous_abs.pow p).measurable (continuous_abs.pow p).measurable
  have hprod := hind.integrable_mul h1 h2
  refine hprod.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Pi.mul_apply]
  rw [abs_mul, mul_pow]

private lemma add_pow_le_two_pow_mul_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℕ) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  have h1 : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h2 : (a + b) ^ p ≤ (2 * max a b) ^ p := pow_le_pow_left₀ (add_nonneg ha hb) h1 p
  have h3 : max a b ^ p ≤ a ^ p + b ^ p := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; linarith [pow_nonneg ha p]
    · rw [max_eq_left hba]; linarith [pow_nonneg hb p]
  calc (a + b) ^ p ≤ (2 : ℝ) ^ p * max a b ^ p := by simpa [mul_pow] using h2
    _ ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := mul_le_mul_of_nonneg_left h3 (by positivity)

private lemma integrable_norm_add_pow {Ω₀ E : Type*} [MeasurableSpace Ω₀]
    [NormedAddCommGroup E] {P : Measure Ω₀} {U W : Ω₀ → E} {p : ℕ}
    (hU_ae : AEStronglyMeasurable U P) (hW_ae : AEStronglyMeasurable W P)
    (hU : Integrable (fun ω ↦ ‖U ω‖ ^ p) P) (hW : Integrable (fun ω ↦ ‖W ω‖ ^ p) P) :
    Integrable (fun ω ↦ ‖U ω + W ω‖ ^ p) P := by
  refine ((hU.add hW).const_mul ((2 : ℝ) ^ p)).mono'
    ((hU_ae.add hW_ae).norm.pow p) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) p).trans
    (add_pow_le_two_pow_mul_add (norm_nonneg _) (norm_nonneg _) p)

private lemma integrable_norm_finset_sum_pow {Ω₀ ι E : Type*} [MeasurableSpace Ω₀]
    [NormedAddCommGroup E] {P : Measure Ω₀} [IsProbabilityMeasure P] (s : Finset ι)
    {V : ι → Ω₀ → E} {p : ℕ} (hV_ae : ∀ n ∈ s, AEStronglyMeasurable (V n) P)
    (hV_int : ∀ n ∈ s, Integrable (fun ω ↦ ‖V n ω‖ ^ p) P) :
    Integrable (fun ω ↦ ‖∑ n ∈ s, V n ω‖ ^ p) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    have hsum_ae : AEStronglyMeasurable (fun ω ↦ ∑ n ∈ s', V n ω) P :=
      Finset.aestronglyMeasurable_fun_sum s' fun n hn ↦ hV_ae n (Finset.mem_insert_of_mem hn)
    have hsum_int : Integrable (fun ω ↦ ‖∑ n ∈ s', V n ω‖ ^ p) P :=
      ih (fun n hn ↦ hV_ae n (Finset.mem_insert_of_mem hn))
        (fun n hn ↦ hV_int n (Finset.mem_insert_of_mem hn))
    have hadd := integrable_norm_add_pow (hV_ae a (Finset.mem_insert_self a s')) hsum_ae
      (hV_int a (Finset.mem_insert_self a s')) hsum_int
    refine hadd.congr (ae_of_all _ fun ω ↦ ?_)
    simp [Finset.sum_insert ha]

private lemma rpsCharacteristicHankel_even {ι : Type*} (s : Finset ι)
    (mH mG ΩH ΩG : ι → ℝ) (mHd ΩHd t : ℝ) :
    rpsCharacteristicHankel s mH mG ΩH ΩG mHd ΩHd (-t) =
      rpsCharacteristicHankel s mH mG ΩH ΩG mHd ΩHd t := by
  simp [rpsCharacteristicHankel_def, nakagamiHankelTransform_def, doubleNakagamiHankelTransform_def]

private lemma rpsCharacteristicHankel_noDirect_even {ι : Type*} (s : Finset ι)
    (mH mG ΩH ΩG : ι → ℝ) (t : ℝ) :
    rpsCharacteristicHankelNoDirect s mH mG ΩH ΩG (-t) =
      rpsCharacteristicHankelNoDirect s mH mG ΩH ΩG t := by
  simp [rpsCharacteristicHankel_noDirect_def, doubleNakagamiHankelTransform_def]

/-- All-order ($k \in \mathbb{N}$) moment extraction theorem (repaired Eq. (8)) for `rpsSNR`
with a direct link:
$\mathbb{E}[\gamma_R^k] = \rho^k (-4)^k \frac{(k!)^2}{(2k)!}
\left.\frac{\mathrm{d}^{2k}}{\mathrm{d}t^{2k}} \mathcal{H}(t)\right|_{t=0}$. -/
theorem integral_pow_rpsSNR_eq_rpsMomentFromHankelScaled {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] (s : Finset ι) {H G phi : ι → Ω₀ → ℝ}
    {Hd phiD : Ω₀ → ℝ} {mH mG ΩH ΩG : ι → ℝ} {mHd ΩHd : ℝ} (ρ : ℝ) (k : ℕ)
    (hmH : ∀ n ∈ s, 0 < mH n) (hmG : ∀ n ∈ s, 0 < mG n) (hΩH : ∀ n ∈ s, 0 < ΩH n)
    (hΩG : ∀ n ∈ s, 0 < ΩG n) (hmHd : 0 < mHd) (hΩHd : 0 < ΩHd)
    (hH : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (mH n) (ΩH n)) P)
    (hG : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (mG n) (ΩG n)) P)
    (hphi : ∀ n ∈ s, HasLaw (phi n) (TauCeti.Probability.uniformMeasure 0 (2 * π)) P)
    (hHd : HasLaw Hd (TauCeti.Probability.nakagamiMeasure mHd ΩHd) P)
    (hphiD : HasLaw phiD (TauCeti.Probability.uniformMeasure 0 (2 * π)) P)
    (hindepHG : ∀ n ∈ s, IndepFun (H n) (G n) P)
    (hindepHGphi : ∀ n ∈ s, IndepFun (fun ω ↦ H n ω * G n ω) (phi n) P)
    (hindepD : IndepFun Hd phiD P)
    (hindepVec : iIndepFun (fun o : Option s ↦ o.elim
      (fun ω ↦ MeasureTheory.polarVec2D (Hd ω) (phiD ω))
      (fun n ω ↦ MeasureTheory.polarVec2D (H n.1 ω * G n.1 ω) (phi n.1 ω))) P) :
    ∫ ω, (rpsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) (fun n ↦ phi n ω)
        (Hd ω) (phiD ω)) ^ k ∂P =
      rpsMomentFromHankelScaled ρ (rpsCharacteristicHankel s mH mG ΩH ΩG mHd ΩHd) k := by
  simp_rw [rpsSNR_eq_mul_sq_norm_rpsVector]
  have hV_ae : AEMeasurable (rpsVector s H G phi Hd phiD) P :=
    aemeasurable_rpsVector s (fun n hn ↦ (hH n hn).aemeasurable)
      (fun n hn ↦ (hG n hn).aemeasurable) (fun n hn ↦ (hphi n hn).aemeasurable)
      hHd.aemeasurable hphiD.aemeasurable
  have hsum_ae : AEStronglyMeasurable
      (fun ω ↦ ∑ n ∈ s, MeasureTheory.polarVec2D (H n ω * G n ω) (phi n ω)) P := by
    rw [← rpsVector_noDirect_def]
    exact (aemeasurable_rpsVector_noDirect s (fun n hn ↦ (hH n hn).aemeasurable)
      (fun n hn ↦ (hG n hn).aemeasurable)
      (fun n hn ↦ (hphi n hn).aemeasurable)).aestronglyMeasurable
  have hdir_ae : AEStronglyMeasurable (fun ω ↦ MeasureTheory.polarVec2D (Hd ω) (phiD ω)) P :=
    (MeasureTheory.measurable_polarVec2D.comp_aemeasurable
      (hHd.aemeasurable.prodMk hphiD.aemeasurable)).aestronglyMeasurable
  have hsum_int : Integrable (fun ω ↦
      ‖∑ n ∈ s, MeasureTheory.polarVec2D (H n ω * G n ω) (phi n ω)‖ ^ (2 * k)) P :=
    integrable_norm_finset_sum_pow s
      (fun n hn ↦ (MeasureTheory.measurable_polarVec2D.comp_aemeasurable
        (((hH n hn).aemeasurable.mul (hG n hn).aemeasurable).prodMk
          (hphi n hn).aemeasurable)).aestronglyMeasurable)
      (fun n hn ↦ by
        simpa [MeasureTheory.norm_polarVec2D] using
          integrable_abs_mul_pow_of_hasLaw_nakagami (hH n hn) (hG n hn) (hindepHG n hn) (2 * k))
  have hdir_int : Integrable (fun ω ↦
      ‖MeasureTheory.polarVec2D (Hd ω) (phiD ω)‖ ^ (2 * k)) P := by
    simpa [MeasureTheory.norm_polarVec2D] using integrable_abs_pow_of_hasLaw_nakagami hHd (2 * k)
  have hV_int : Integrable (fun ω ↦ ‖rpsVector s H G phi Hd phiD ω‖ ^ (2 * k)) P := by
    simpa [rpsVector_apply] using integrable_norm_add_pow hsum_ae hdir_ae hsum_int hdir_int
  exact integral_pow_mul_sq_norm_eq_rpsMomentFromHankelScaled ρ k hV_ae
    (charFun_map_rpsVector s hmH hmG hΩH hΩG hmHd hΩHd hH hG hphi hHd hphiD
      hindepHG hindepHGphi hindepD hindepVec)
    (rpsCharacteristicHankel_even s mH mG ΩH ΩG mHd ΩHd) hV_int

/-- All-order ($k \in \mathbb{N}$) moment extraction theorem (repaired Eq. (8)) for `rpsSNR`
without a direct link (`Hd = 0`). -/
theorem integral_pow_rpsSNR_noDirect_eq_rpsMomentFromHankelScaled {Ω₀ ι : Type*}
    [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P] (s : Finset ι)
    {H G phi : ι → Ω₀ → ℝ} (phiD : Ω₀ → ℝ) {mH mG ΩH ΩG : ι → ℝ} (ρ : ℝ) (k : ℕ)
    (hmH : ∀ n ∈ s, 0 < mH n) (hmG : ∀ n ∈ s, 0 < mG n) (hΩH : ∀ n ∈ s, 0 < ΩH n)
    (hΩG : ∀ n ∈ s, 0 < ΩG n)
    (hH : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (mH n) (ΩH n)) P)
    (hG : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (mG n) (ΩG n)) P)
    (hphi : ∀ n ∈ s, HasLaw (phi n) (TauCeti.Probability.uniformMeasure 0 (2 * π)) P)
    (hindepHG : ∀ n ∈ s, IndepFun (H n) (G n) P)
    (hindepHGphi : ∀ n ∈ s, IndepFun (fun ω ↦ H n ω * G n ω) (phi n) P)
    (hindepVec : iIndepFun (fun (n : s) ω ↦
      MeasureTheory.polarVec2D (H n.1 ω * G n.1 ω) (phi n.1 ω)) P) :
    ∫ ω, (rpsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) (fun n ↦ phi n ω) 0 (phiD ω)) ^ k ∂P =
      rpsMomentFromHankelScaled ρ (rpsCharacteristicHankelNoDirect s mH mG ΩH ΩG) k := by
  simp_rw [rpsSNR_noDirect_eq_mul_sq_norm_rpsVector]
  have hV_ae : AEMeasurable (rpsVectorNoDirect s H G phi) P :=
    aemeasurable_rpsVector_noDirect s (fun n hn ↦ (hH n hn).aemeasurable)
      (fun n hn ↦ (hG n hn).aemeasurable) (fun n hn ↦ (hphi n hn).aemeasurable)
  have hV_int : Integrable (fun ω ↦ ‖rpsVectorNoDirect s H G phi ω‖ ^ (2 * k)) P := by
    simpa [rpsVector_noDirect_apply] using integrable_norm_finset_sum_pow s
      (fun n hn ↦ (MeasureTheory.measurable_polarVec2D.comp_aemeasurable
        (((hH n hn).aemeasurable.mul (hG n hn).aemeasurable).prodMk
          (hphi n hn).aemeasurable)).aestronglyMeasurable)
      (fun n hn ↦ by
        simpa [MeasureTheory.norm_polarVec2D] using
          integrable_abs_mul_pow_of_hasLaw_nakagami (hH n hn) (hG n hn) (hindepHG n hn) (2 * k))
  exact integral_pow_mul_sq_norm_eq_rpsMomentFromHankelScaled ρ k hV_ae
    (charFun_map_rpsVector_noDirect s hmH hmG hΩH hΩG hH hG hphi hindepHG hindepHGphi hindepVec)
    (rpsCharacteristicHankel_noDirect_even s mH mG ΩH ΩG) hV_int

/-! ### Explicit First-Order ($k = 1$) Evaluations and Erratum #2 Counterexample -/

private lemma hasDerivAt_nakagamiHankelTransform {m Ω : ℝ} (hm : 0 < m) (t : ℝ) :
    HasDerivAt (nakagamiHankelTransform m Ω)
      ((-0.5 * Ω) * (t * Real.kummerM (m + 1) 2 (-0.25 * (Ω / m) * t ^ 2))) t := by
  have hb1 : ∀ n : ℕ, (1 : ℝ) + n ≠ 0 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hq : HasDerivAt (fun x : ℝ ↦ -0.25 * (Ω / m) * x ^ 2) (-0.5 * (Ω / m) * t) t := by
    have hp := ((hasDerivAt_id' t).pow 2).const_mul (-0.25 * (Ω / m))
    refine hp.congr_deriv ?_
    ring
  have hcomp := (Real.hasDerivAt_kummerM m hb1 (-0.25 * (Ω / m) * t ^ 2)).comp t hq
  have hfun : (Real.kummerM m 1 ∘ fun x : ℝ ↦ -0.25 * (Ω / m) * x ^ 2) =
      nakagamiHankelTransform m Ω := by
    ext x; exact (nakagamiHankelTransform_def m Ω x).symm
  rw [hfun] at hcomp
  refine hcomp.congr_deriv ?_
  norm_num
  field_simp [hm.ne']

private lemma hasDerivAt_deriv_nakagamiHankelTransform {m Ω : ℝ} (hm : 0 < m) :
    HasDerivAt (deriv (nakagamiHankelTransform m Ω)) (-0.5 * Ω) 0 := by
  have hfun : deriv (nakagamiHankelTransform m Ω) =
      fun t ↦ (-0.5 * Ω) * (t * Real.kummerM (m + 1) 2 (-0.25 * (Ω / m) * t ^ 2)) :=
    funext fun t ↦ (hasDerivAt_nakagamiHankelTransform hm t).deriv
  rw [hfun]
  have hb2 : ∀ n : ℕ, (2 : ℝ) + n ≠ 0 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hf0 : DifferentiableAt ℝ
      (fun t : ℝ ↦ Real.kummerM (m + 1) 2 (-0.25 * (Ω / m) * t ^ 2)) 0 := by
    have hq : HasDerivAt (fun x : ℝ ↦ -0.25 * (Ω / m) * x ^ 2) 0 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul (-0.25 * (Ω / m))
    exact ((Real.hasDerivAt_kummerM (m + 1) hb2 _).comp 0 hq).differentiableAt
  have hd0 : HasDerivAt
      (fun t : ℝ ↦ t * Real.kummerM (m + 1) 2 (-0.25 * (Ω / m) * t ^ 2)) 1 0 := by
    have hmul := (hasDerivAt_id' (0 : ℝ)).mul hf0.hasDerivAt
    refine hmul.congr_deriv ?_
    simp
  simpa using hd0.const_mul (-0.5 * Ω)

private lemma hasDerivAt_doubleNakagamiHankelTransform {mH mG ΩH ΩG : ℝ}
    (hmH : 0 < mH) (hmG : 0 < mG) (hΩH : 0 ≤ ΩH) (hΩG : 0 ≤ ΩG) (t : ℝ) :
    HasDerivAt (doubleNakagamiHankelTransform mH mG ΩH ΩG)
      ((-0.5 * (ΩH * ΩG)) *
        (t * Real.ordinaryHypergeometricPfaff (mH + 1) (mG + 1) 2
          (-0.25 * doubleNakagamiScale mH mG ΩH ΩG * t ^ 2))) t := by
  have hc1 : ∀ n : ℕ, (1 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hΛ : 0 ≤ doubleNakagamiScale mH mG ΩH ΩG := by
    rw [doubleNakagamiScale_def]; positivity
  have harg : -0.25 * doubleNakagamiScale mH mG ΩH ΩG * t ^ 2 < 1 / 2 := by
    have hle : -0.25 * doubleNakagamiScale mH mG ΩH ΩG * t ^ 2 ≤ 0 := by
      have : 0 ≤ 0.25 * doubleNakagamiScale mH mG ΩH ΩG * t ^ 2 := by positivity
      linarith
    linarith
  have hq : HasDerivAt (fun x : ℝ ↦ -0.25 * doubleNakagamiScale mH mG ΩH ΩG * x ^ 2)
      (-0.5 * doubleNakagamiScale mH mG ΩH ΩG * t) t := by
    have hp := ((hasDerivAt_id' t).pow 2).const_mul (-0.25 * doubleNakagamiScale mH mG ΩH ΩG)
    refine hp.congr_deriv ?_
    ring
  have hcomp := (Real.hasDerivAt_ordinaryHypergeometricPfaff mH mG hc1 harg).comp t hq
  have hfun : (Real.ordinaryHypergeometricPfaff mH mG 1 ∘
        fun x : ℝ ↦ -0.25 * doubleNakagamiScale mH mG ΩH ΩG * x ^ 2) =
      doubleNakagamiHankelTransform mH mG ΩH ΩG := by
    ext x; exact (doubleNakagamiHankelTransform_def mH mG ΩH ΩG x).symm
  rw [hfun] at hcomp
  refine hcomp.congr_deriv ?_
  rw [doubleNakagamiScale_def]
  have hm : mH * mG ≠ 0 := (mul_pos hmH hmG).ne'
  norm_num
  field_simp [hm]

private lemma hasDerivAt_deriv_doubleNakagamiHankelTransform {mH mG ΩH ΩG : ℝ}
    (hmH : 0 < mH) (hmG : 0 < mG) (hΩH : 0 ≤ ΩH) (hΩG : 0 ≤ ΩG) :
    HasDerivAt (deriv (doubleNakagamiHankelTransform mH mG ΩH ΩG)) (-0.5 * (ΩH * ΩG)) 0 := by
  have hfun : deriv (doubleNakagamiHankelTransform mH mG ΩH ΩG) = fun t ↦
      (-0.5 * (ΩH * ΩG)) *
        (t * Real.ordinaryHypergeometricPfaff (mH + 1) (mG + 1) 2
          (-0.25 * doubleNakagamiScale mH mG ΩH ΩG * t ^ 2)) :=
    funext fun t ↦ (hasDerivAt_doubleNakagamiHankelTransform hmH hmG hΩH hΩG t).deriv
  rw [hfun]
  have hc2 : ∀ n : ℕ, (2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have harg0 : -0.25 * doubleNakagamiScale mH mG ΩH ΩG * (0 : ℝ) ^ 2 < 1 / 2 := by norm_num
  have hf0 : DifferentiableAt ℝ
      (fun t : ℝ ↦ Real.ordinaryHypergeometricPfaff (mH + 1) (mG + 1) 2
        (-0.25 * doubleNakagamiScale mH mG ΩH ΩG * t ^ 2)) 0 := by
    have hq : HasDerivAt
        (fun x : ℝ ↦ -0.25 * doubleNakagamiScale mH mG ΩH ΩG * x ^ 2) 0 0 := by
      simpa using
        ((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul (-0.25 * doubleNakagamiScale mH mG ΩH ΩG)
    exact ((Real.hasDerivAt_ordinaryHypergeometricPfaff (mH + 1) (mG + 1) hc2 harg0).comp
      0 hq).differentiableAt
  have hd0 : HasDerivAt
      (fun t : ℝ ↦ t * Real.ordinaryHypergeometricPfaff (mH + 1) (mG + 1) 2
        (-0.25 * doubleNakagamiScale mH mG ΩH ΩG * t ^ 2)) 1 0 := by
    have hmul := (hasDerivAt_id' (0 : ℝ)).mul hf0.hasDerivAt
    refine hmul.congr_deriv ?_
    simp
  simpa using hd0.const_mul (-0.5 * (ΩH * ΩG))

private lemma hasDerivAt_deriv_mul_at_zero {u v : ℝ → ℝ} {u2 v2 : ℝ}
    (hu0 : u 0 = 1) (hv0 : v 0 = 1)
    (hud : Differentiable ℝ u) (hvd : Differentiable ℝ v)
    (hud1 : deriv u 0 = 0) (hvd1 : deriv v 0 = 0)
    (hud2 : HasDerivAt (deriv u) u2 0) (hvd2 : HasDerivAt (deriv v) v2 0) :
    (u * v) 0 = 1 ∧ Differentiable ℝ (u * v) ∧ deriv (u * v) 0 = 0 ∧
      HasDerivAt (deriv (u * v)) (u2 + v2) 0 := by
  have huv0 : (u * v) 0 = 1 := by simp [hu0, hv0]
  have huvd : Differentiable ℝ (u * v) := hud.mul hvd
  have hderiv_eq : deriv (u * v) = deriv u * v + u * deriv v := by
    ext t; exact ((hud t).hasDerivAt.mul (hvd t).hasDerivAt).deriv
  have huvd1 : deriv (u * v) 0 = 0 := by rw [hderiv_eq]; simp [hud1, hvd1]
  have hmul1 : HasDerivAt (deriv u * v) u2 0 := by
    simpa [hv0, hud1] using hud2.mul (hvd 0).hasDerivAt
  have hmul2 : HasDerivAt (u * deriv v) v2 0 := by
    simpa [hu0, hvd1] using (hud 0).hasDerivAt.mul hvd2
  have huvd2 : HasDerivAt (deriv (u * v)) (u2 + v2) 0 := by rw [hderiv_eq]; exact hmul1.add hmul2
  exact ⟨huv0, huvd, huvd1, huvd2⟩

private lemma hasDerivAt_deriv_finset_prod_at_zero {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {d2 : ι → ℝ} (hf0 : ∀ n ∈ s, f n 0 = 1)
    (hfdiff : ∀ n ∈ s, Differentiable ℝ (f n)) (hfd1 : ∀ n ∈ s, deriv (f n) 0 = 0)
    (hfd2 : ∀ n ∈ s, HasDerivAt (deriv (f n)) (d2 n) 0) :
    (fun t ↦ ∏ n ∈ s, f n t) 0 = 1 ∧
      Differentiable ℝ (fun t ↦ ∏ n ∈ s, f n t) ∧
      deriv (fun t ↦ ∏ n ∈ s, f n t) 0 = 0 ∧
      HasDerivAt (deriv (fun t ↦ ∏ n ∈ s, f n t)) (∑ n ∈ s, d2 n) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, by fun_prop, by simp, ?_⟩
    have h0 : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := by ext t; simp
    simpa [h0] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | @insert a s' ha ih =>
    obtain ⟨hp0, hpdiff, hpd1, hpd2⟩ := ih
      (fun n hn ↦ hf0 n (Finset.mem_insert_of_mem hn))
      (fun n hn ↦ hfdiff n (Finset.mem_insert_of_mem hn))
      (fun n hn ↦ hfd1 n (Finset.mem_insert_of_mem hn))
      (fun n hn ↦ hfd2 n (Finset.mem_insert_of_mem hn))
    have hprod_eq : (fun t ↦ ∏ n ∈ insert a s', f n t) =
        f a * fun t ↦ ∏ n ∈ s', f n t := by
      ext t; exact Finset.prod_insert ha
    rw [hprod_eq, Finset.sum_insert ha]
    exact hasDerivAt_deriv_mul_at_zero (hf0 a (Finset.mem_insert_self a s')) hp0
      (hfdiff a (Finset.mem_insert_self a s')) hpdiff
      (hfd1 a (Finset.mem_insert_self a s')) hpd1
      (hfd2 a (Finset.mem_insert_self a s')) hpd2

/-- Exact first-order ($k = 1$) moment evaluation for a single Nakagami-$m$ link:
$\rho (-4)^1 \frac{(1!)^2}{2!} \left.\frac{\mathrm{d}^2}{\mathrm{d}t^2} \Phi_{|h_d|}(t)\right|_{t=0}
= \rho \Omega_{h_d}$ (Section III, Eq. (8) at $k = 1$). -/
theorem rpsMomentFromHankel_nakagami_one {m Ω : ℝ} (hm : 0 < m) (ρ : ℝ) :
    ρ * rpsMomentFromHankel (nakagamiHankelTransform m Ω) 1 = ρ * Ω := by
  rw [rpsMomentFromHankel_def]
  have h_deriv2 : iteratedDeriv 2 (nakagamiHankelTransform m Ω) 0 = -0.5 * Ω := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hasDerivAt_deriv_nakagamiHankelTransform hm).deriv
  rw [h_deriv2]
  simp only [Nat.factorial_one, Nat.cast_one, one_pow, mul_one, Nat.factorial_two, Nat.cast_ofNat]
  ring

/-- Exact first-order ($k = 1$) moment evaluation for a single double-Nakagami RIS path:
$\rho (-4)^1 \frac{(1!)^2}{2!} \left.\frac{\mathrm{d}^2}{\mathrm{d}t^2} \Phi_{X_n}(t)\right|_{t=0}
= \rho \Omega_{h_n}\Omega_{g_n}$ (Section III, Eq. (8) at $k = 1$). -/
theorem rpsMomentFromHankel_doubleNakagami_one {mH mG ΩH ΩG : ℝ}
    (hmH : 0 < mH) (hmG : 0 < mG) (hΩH : 0 ≤ ΩH) (hΩG : 0 ≤ ΩG) (ρ : ℝ) :
    ρ * rpsMomentFromHankel (doubleNakagamiHankelTransform mH mG ΩH ΩG) 1 = ρ * (ΩH * ΩG) := by
  rw [rpsMomentFromHankel_def]
  have h_deriv2 : iteratedDeriv 2 (doubleNakagamiHankelTransform mH mG ΩH ΩG) 0 =
      -0.5 * (ΩH * ΩG) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hasDerivAt_deriv_doubleNakagamiHankelTransform hmH hmG hΩH hΩG).deriv
  rw [h_deriv2]
  simp only [Nat.factorial_one, Nat.cast_one, one_pow, mul_one, Nat.factorial_two, Nat.cast_ofNat]
  ring

/-- Exact finite-$N$ linear $O(N)$ scaling of the first moment of $\gamma_R$ extracted from the
product Hankel transform $\mathcal{H}(t) = \Phi_{|h_d|}(t)\prod_{n \in s}\Phi_{X_n}(t)$
(Section III, Eq. (8) at $k = 1$):
$\rho \cdot \mu_{\gamma_R}^{\mathrm{unscaled}}(1) =
\rho\left(\Omega_{h_d} + \sum_{n \in s}\Omega_{h_n}\Omega_{g_n}\right)$. -/
theorem rpsMomentFromHankel_rpsCharacteristicHankel_one {ι : Type*} (s : Finset ι)
    {mH mG ΩH ΩG : ι → ℝ} (hmH : ∀ n ∈ s, 0 < mH n) (hmG : ∀ n ∈ s, 0 < mG n)
    (hΩH : ∀ n ∈ s, 0 ≤ ΩH n) (hΩG : ∀ n ∈ s, 0 ≤ ΩG n)
    {mHd : ℝ} (hmHd : 0 < mHd) (ΩHd ρ : ℝ) :
    ρ * rpsMomentFromHankel (rpsCharacteristicHankel s mH mG ΩH ΩG mHd ΩHd) 1 =
      ρ * (ΩHd + ∑ n ∈ s, ΩH n * ΩG n) := by
  have hprod := hasDerivAt_deriv_finset_prod_at_zero s
    (f := fun n t ↦ doubleNakagamiHankelTransform (mH n) (mG n) (ΩH n) (ΩG n) t)
    (d2 := fun n ↦ -0.5 * (ΩH n * ΩG n))
    (fun n _ ↦ doubleNakagamiHankelTransform_zero (mH n) (mG n) (ΩH n) (ΩG n))
    (fun n hn t ↦ (hasDerivAt_doubleNakagamiHankelTransform
      (hmH n hn) (hmG n hn) (hΩH n hn) (hΩG n hn) t).differentiableAt)
    (fun n hn ↦ by
      rw [(hasDerivAt_doubleNakagamiHankelTransform
        (hmH n hn) (hmG n hn) (hΩH n hn) (hΩG n hn) 0).deriv]
      ring)
    (fun n hn ↦ hasDerivAt_deriv_doubleNakagamiHankelTransform
      (hmH n hn) (hmG n hn) (hΩH n hn) (hΩG n hn))
  obtain ⟨hp0, hpdiff, hpd1, hpd2⟩ := hprod
  have hmul := hasDerivAt_deriv_mul_at_zero
    (nakagamiHankelTransform_zero mHd ΩHd) hp0
    (fun t ↦ (hasDerivAt_nakagamiHankelTransform hmHd t).differentiableAt) hpdiff
    (by rw [(hasDerivAt_nakagamiHankelTransform hmHd 0).deriv]; ring) hpd1
    (hasDerivAt_deriv_nakagamiHankelTransform hmHd) hpd2
  have hH_eq : rpsCharacteristicHankel s mH mG ΩH ΩG mHd ΩHd =
      nakagamiHankelTransform mHd ΩHd *
        fun t ↦ ∏ n ∈ s, doubleNakagamiHankelTransform (mH n) (mG n) (ΩH n) (ΩG n) t := by
    ext t; exact rpsCharacteristicHankel_def s mH mG ΩH ΩG mHd ΩHd t
  rw [rpsMomentFromHankel_def, hH_eq]
  have hderiv2 :
      iteratedDeriv 2 (nakagamiHankelTransform mHd ΩHd *
          fun t ↦ ∏ n ∈ s, doubleNakagamiHankelTransform (mH n) (mG n) (ΩH n) (ΩG n) t) 0 =
        -0.5 * ΩHd + ∑ n ∈ s, -0.5 * (ΩH n * ΩG n) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hmul.2.2.2.deriv
  rw [hderiv2]
  simp only [Nat.factorial_one, Nat.cast_one, one_pow, mul_one, Nat.factorial_two, Nat.cast_ofNat]
  rw [← Finset.mul_sum]
  ring

/-- Erratum counterexample (`RISCOMMLsubmitted.tex:138`, Eq. (8)): Eq. (8) omits the transmit SNR
prefactor $\rho^k$. For a genuine $N = 1$ RIS (`s = Finset.univ : Finset (Fin 1)`) with
independent Nakagami-$1$ channels $m_{h_0} = m_{g_0} = m_{h_d} = 1$,
$\Omega_{h_0} = \Omega_{g_0} = \Omega_{h_d} = 1$, uniform phases on $[0, 2\pi]$, $\rho = 2$,
and $k = 1$ on the product probability space `Measure.pi` over `Fin 5 → ℝ`, the true mean SNR
is $\mathbb{E}[\gamma_R] = 4$ (matching `rpsMomentFromHankelScaled 2 H 1`), whereas the unscaled
formula `rpsMomentFromHankel H 1` yields $2 \ne 4$. -/
theorem rpsMomentFromHankel_erratum_counterexample :
    let μ : Fin 5 → Measure ℝ := fun i ↦
      if i = 2 ∨ i = 4 then TauCeti.Probability.uniformMeasure 0 (2 * π)
      else TauCeti.Probability.nakagamiMeasure 1 1
    let P : Measure (Fin 5 → ℝ) := Measure.pi μ
    let s : Finset (Fin 1) := Finset.univ
    let H := rpsCharacteristicHankel s (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 1 1
    IsProbabilityMeasure P ∧
      (∫ ω, rpsSNR s 2 (fun _ ↦ ω 0) (fun _ ↦ ω 1) (fun _ ↦ ω 2) (ω 3) (ω 4) ∂P = 4) ∧
      rpsMomentFromHankel H 1 = 2 ∧
      rpsMomentFromHankelScaled 2 H 1 = 4 ∧
      rpsMomentFromHankel H 1 ≠
        ∫ ω, rpsSNR s 2 (fun _ ↦ ω 0) (fun _ ↦ ω 1) (fun _ ↦ ω 2) (ω 3) (ω 4) ∂P := by
  intro μ P s H
  have hμ_prob : ∀ i : Fin 5, IsProbabilityMeasure (μ i) := fun i ↦ by
    dsimp only [μ]
    split_ifs
    · exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by positivity)
    · exact TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure zero_lt_one zero_lt_one
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hH_law : ∀ n ∈ s,
      HasLaw (fun ω : Fin 5 → ℝ ↦ ω 0) (TauCeti.Probability.nakagamiMeasure 1 1) P :=
    fun _ _ ↦ (MeasureTheory.measurePreserving_eval μ 0).hasLaw
  have hG_law : ∀ n ∈ s,
      HasLaw (fun ω : Fin 5 → ℝ ↦ ω 1) (TauCeti.Probability.nakagamiMeasure 1 1) P :=
    fun _ _ ↦ (MeasureTheory.measurePreserving_eval μ 1).hasLaw
  have hphi_law : ∀ n ∈ s,
      HasLaw (fun ω : Fin 5 → ℝ ↦ ω 2) (TauCeti.Probability.uniformMeasure 0 (2 * π)) P :=
    fun _ _ ↦ (MeasureTheory.measurePreserving_eval μ 2).hasLaw
  have hHd_law : HasLaw (fun ω : Fin 5 → ℝ ↦ ω 3) (TauCeti.Probability.nakagamiMeasure 1 1) P :=
    (MeasureTheory.measurePreserving_eval μ 3).hasLaw
  have hphiD_law :
      HasLaw (fun ω : Fin 5 → ℝ ↦ ω 4) (TauCeti.Probability.uniformMeasure 0 (2 * π)) P :=
    (MeasureTheory.measurePreserving_eval μ 4).hasLaw
  have hindep_pi : iIndepFun (fun (i : Fin 5) (ω : Fin 5 → ℝ) ↦ ω i) P :=
    ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hindepHG : ∀ n ∈ s, IndepFun (fun ω : Fin 5 → ℝ ↦ ω 0) (fun ω : Fin 5 → ℝ ↦ ω 1) P :=
    fun _ _ ↦ hindep_pi.indepFun (by decide : (0 : Fin 5) ≠ 1)
  have hindepHGphi : ∀ n ∈ s,
      IndepFun (fun ω : Fin 5 → ℝ ↦ ω 0 * ω 1) (fun ω : Fin 5 → ℝ ↦ ω 2) P := fun _ _ ↦ by
    have h01_2 := hindep_pi.indepFun_finset ({0, 1} : Finset (Fin 5)) ({2} : Finset (Fin 5))
      (by decide) (fun i ↦ measurable_pi_apply i)
    have hf : Measurable (fun v : ({0, 1} : Finset (Fin 5)) → ℝ ↦
        v ⟨0, by decide⟩ * v ⟨1, by decide⟩) :=
      (measurable_pi_apply _).mul (measurable_pi_apply _)
    have hg : Measurable (fun v : ({2} : Finset (Fin 5)) → ℝ ↦ v ⟨2, by decide⟩) :=
      measurable_pi_apply _
    exact h01_2.comp hf hg
  have hindepD : IndepFun (fun ω : Fin 5 → ℝ ↦ ω 3) (fun ω : Fin 5 → ℝ ↦ ω 4) P :=
    hindep_pi.indepFun (by decide : (3 : Fin 5) ≠ 4)
  have hindep_pair : IndepFun
      (fun ω : Fin 5 → ℝ ↦ MeasureTheory.polarVec2D (ω 3) (ω 4))
      (fun ω : Fin 5 → ℝ ↦ MeasureTheory.polarVec2D (ω 0 * ω 1) (ω 2)) P := by
    have h34_012 := hindep_pi.indepFun_finset ({3, 4} : Finset (Fin 5)) ({0, 1, 2} : Finset (Fin 5))
      (by decide) (fun i ↦ measurable_pi_apply i)
    have hpair1 : Measurable (fun v : ({3, 4} : Finset (Fin 5)) → ℝ ↦
        (v ⟨3, by decide⟩, v ⟨4, by decide⟩)) :=
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have hf : Measurable (fun v : ({3, 4} : Finset (Fin 5)) → ℝ ↦
        MeasureTheory.polarVec2D (v ⟨3, by decide⟩) (v ⟨4, by decide⟩)) :=
      MeasureTheory.measurable_polarVec2D.comp hpair1
    have hmul : Measurable (fun v : ({0, 1, 2} : Finset (Fin 5)) → ℝ ↦
        v ⟨0, by decide⟩ * v ⟨1, by decide⟩) :=
      (measurable_pi_apply _).mul (measurable_pi_apply _)
    have hpair2 : Measurable (fun v : ({0, 1, 2} : Finset (Fin 5)) → ℝ ↦
        (v ⟨0, by decide⟩ * v ⟨1, by decide⟩, v ⟨2, by decide⟩)) :=
      hmul.prodMk (measurable_pi_apply _)
    have hg : Measurable (fun v : ({0, 1, 2} : Finset (Fin 5)) → ℝ ↦
        MeasureTheory.polarVec2D (v ⟨0, by decide⟩ * v ⟨1, by decide⟩) (v ⟨2, by decide⟩)) :=
      MeasureTheory.measurable_polarVec2D.comp hpair2
    exact h34_012.comp hf hg
  have hindepVec : iIndepFun (fun o : Option s ↦ o.elim
      (fun ω : Fin 5 → ℝ ↦ MeasureTheory.polarVec2D (ω 3) (ω 4))
      (fun _ ω ↦ MeasureTheory.polarVec2D (ω 0 * ω 1) (ω 2))) P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    let V : Option s → (Fin 5 → ℝ) → EuclideanSpace ℝ (Fin 2) := fun o ↦ o.elim
      (fun ω ↦ MeasureTheory.polarVec2D (ω 3) (ω 4))
      (fun _ ω ↦ MeasureTheory.polarVec2D (ω 0 * ω 1) (ω 2))
    let o0 : Option s := none
    let o1 : Option s := some ⟨0, Finset.mem_univ 0⟩
    have ho_eq : ∀ o : Option s, o = o0 ∨ o = o1 := fun o ↦ by
      cases o with
      | none => exact Or.inl rfl
      | some a =>
        rcases a with ⟨i, hi⟩
        fin_cases i
        exact Or.inr rfl
    by_cases h0 : o0 ∈ S <;> by_cases h1 : o1 ∈ S
    · have hS : S = {o0, o1} := Finset.ext fun o ↦ by
        rcases ho_eq o with rfl | rfl <;> simp [h0, h1]
      rw [hS, show (⋂ i ∈ ({o0, o1} : Finset (Option s)), V i ⁻¹' sets i) =
          V o0 ⁻¹' sets o0 ∩ V o1 ⁻¹' sets o1 by ext ω; simp,
        Finset.prod_pair (by simp [o0, o1])]
      exact (indepFun_iff_measure_inter_preimage_eq_mul.mp hindep_pair)
        (sets o0) (sets o1) (hsets o0 h0) (hsets o1 h1)
    · have hS : S = {o0} := Finset.ext fun o ↦ by
        rcases ho_eq o with rfl | rfl <;> simp [h0, h1]
      rw [hS]; simp
    · have hS : S = {o1} := Finset.ext fun o ↦ by
        rcases ho_eq o with rfl | rfl <;> simp [h0, h1]
      rw [hS]; simp
    · have hS : S = ∅ := Finset.ext fun o ↦ by
        rcases ho_eq o with rfl | rfl <;> simp [h0, h1]
      rw [hS]; simp [measure_univ]
  have h_mom : rpsMomentFromHankel H 1 = 2 := by
    have h1 := rpsMomentFromHankel_rpsCharacteristicHankel_one s
      (mH := fun _ ↦ 1) (mG := fun _ ↦ 1) (ΩH := fun _ ↦ 1) (ΩG := fun _ ↦ 1)
      (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)
      (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one)
      (mHd := 1) zero_lt_one 1 (1 : ℝ)
    have h1' : rpsMomentFromHankel H 1 = 1 + 1 := by simpa [H, s] using h1
    linarith
  have h_scaled : rpsMomentFromHankelScaled 2 H 1 = 4 := by
    rw [rpsMomentFromHankelScaled_def, h_mom]; norm_num
  have h_snr :
      ∫ ω, rpsSNR s 2 (fun _ ↦ ω 0) (fun _ ↦ ω 1) (fun _ ↦ ω 2) (ω 3) (ω 4) ∂P = 4 := by
    have hpow := integral_pow_rpsSNR_eq_rpsMomentFromHankelScaled (P := P) s (ρ := 2) (k := 1)
      (H := fun _ (ω : Fin 5 → ℝ) ↦ ω 0) (G := fun _ (ω : Fin 5 → ℝ) ↦ ω 1)
      (phi := fun _ (ω : Fin 5 → ℝ) ↦ ω 2)
      (Hd := fun (ω : Fin 5 → ℝ) ↦ ω 3) (phiD := fun (ω : Fin 5 → ℝ) ↦ ω 4)
      (mH := fun _ ↦ 1) (mG := fun _ ↦ 1) (ΩH := fun _ ↦ 1) (ΩG := fun _ ↦ 1)
      (mHd := 1) (ΩHd := 1)
      (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)
      (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)
      zero_lt_one zero_lt_one
      hH_law hG_law hphi_law hHd_law hphiD_law
      hindepHG hindepHGphi hindepD hindepVec
    simpa [H, h_scaled] using hpow
  refine ⟨hP_prob, h_snr, h_mom, h_scaled, ?_⟩
  rw [h_snr, h_mom]; norm_num

end

end Papers.arxiv_2309_11893
