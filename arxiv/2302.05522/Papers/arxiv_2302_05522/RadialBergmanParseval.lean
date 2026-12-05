module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton D. Baranov, Ilgiz R. Kayumov, Diana
   M. Khammatova, Ramis Sh. Khasyanov, "Weissler and Bernoulli type inequalities in Bergman
   spaces", arXiv:2302.05522 (v1), https://arxiv.org/abs/2302.05522v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05522.RadialBergman
import PaperLib.Analysis.Complex.AnalyticBesov.Parseval
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Parseval Expansions and Exponential Norms on Weighted Bergman Spaces

Develops Taylor-coefficient and $A^2(w)$ Parseval identities on the unit disc and series expansions
for exponential test functions $z \mapsto \exp(q\varphi(z))$ in radial weighted Bergman spaces
$A^p(w)$.

## Main declarations

* `diskTaylorCoeff`, `diskTaylorCoeff_pow`, `IsBergmanWeight.lintegral_norm_sq_eq_tsum`,
  `IsBergmanWeight.memWeightedBergman_two_iff_summable`,
  `IsBergmanWeight.weightedBergmanNorm_two_sq_eq_tsum`,
  `IsBergmanWeight.weightedBergmanNorm_radialDilation_exp_rpow`,
  `IsBergmanWeight.weightedBergmanNorm_exp_two_sq`, `expSeriesCoeff`,
  `hasSum_pow_mul_expSeriesCoeff`, `diskTaylorCoeff_exp_mul_comp`,
  `IsBergmanWeight.weightedBergmanNorm_radialDilation_exp_comp_rpow`,
  `IsBergmanWeight.weightedBergmanNorm_exp_comp_two_sq`:
  Taylor coefficients, $n$-fold Cauchy products, $A^2(w)$ Parseval identity, and exponential norms.

## Source correspondence

* `weissler2.tex` (`arXiv:2302.05522v1`):
  - Section 1 (`\eqref{bern}`): `expSeriesCoeff`,
    `IsBergmanWeight.weightedBergmanNorm_radialDilation_exp_comp_rpow`,
    `IsBergmanWeight.weightedBergmanNorm_exp_comp_two_sq`,
    `IsBergmanWeight.weightedBergmanNorm_radialDilation_exp_rpow`,
    `IsBergmanWeight.weightedBergmanNorm_exp_two_sq`.
  - Section 2 (`\eqref{bb}`): `diskTaylorCoeff_pow`,
    `IsBergmanWeight.weightedBergmanNorm_two_sq_eq_tsum`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace Papers.arxiv_2302_05522

/-! ### Section 1: $A^2(w)$ Parseval Identity, Nonvanishing Expansion, and Exponential Norms -/

section ParsevalAndExpansions

/-- The $k$-th Taylor coefficient $a_k = f^{(k)}(0) / k!$ of $f : \mathbb{C} \to \mathbb{C}$ at
$0$. -/
def diskTaylorCoeff (f : ℂ → ℂ) (k : ℕ) : ℂ := iteratedDeriv k f 0 / k.factorial

/-- Definitional unfolding of `diskTaylorCoeff`. -/
theorem diskTaylorCoeff_def (f : ℂ → ℂ) (k : ℕ) :
    diskTaylorCoeff f k = iteratedDeriv k f 0 / k.factorial := by rw [diskTaylorCoeff]

@[simp, grind =]
theorem diskTaylorCoeff_zero (f : ℂ → ℂ) :
    diskTaylorCoeff f 0 = f 0 := by simp [diskTaylorCoeff_def]

private lemma iteratedDeriv_comp_const_mul (c : ℂ) (f : ℂ → ℂ) :
    ∀ (k : ℕ) (z : ℂ), iteratedDeriv k (fun w ↦ f (c * w)) z = c ^ k * iteratedDeriv k f (c * z)
  | 0, z => by simp
  | k + 1, z => by
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun w ↦ f (c * w)) =
        fun w ↦ c ^ k * iteratedDeriv k f (c * w) from funext (iteratedDeriv_comp_const_mul c f k),
      deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul, pow_succ, mul_assoc,
      ← iteratedDeriv_succ]

@[simp, grind =]
theorem diskTaylorCoeff_radialDilation (r : ℝ) (f : ℂ → ℂ) (k : ℕ) :
    diskTaylorCoeff (radialDilation r f) k = (r : ℂ) ^ k * diskTaylorCoeff f k := by
  rw [diskTaylorCoeff_def, diskTaylorCoeff_def, radialDilation_def,
    iteratedDeriv_comp_const_mul (r : ℂ) f k 0, mul_zero, mul_div_assoc]

@[simp, grind =]
theorem diskTaylorCoeff_exp (k : ℕ) :
    diskTaylorCoeff Complex.exp k = (k.factorial : ℂ)⁻¹ := by
  have hexp : ∀ n : ℕ, iteratedDeriv n Complex.exp = Complex.exp := fun n ↦ by
    induction n with | zero => rfl | succ n ih => rw [iteratedDeriv_succ, ih, Complex.deriv_exp]
  rw [diskTaylorCoeff_def, hexp k, Complex.exp_zero, one_div]

@[simp]
theorem diskTaylorCoeff_one_add_mul (c : ℂ) (k : ℕ) :
    diskTaylorCoeff (fun z ↦ 1 + c * z) k = if k = 0 then 1 else if k = 1 then c else 0 := by
  have hd1 : deriv (fun z : ℂ ↦ 1 + c * z) = fun _ ↦ c := by ext z; simp
  rcases k with _ | _ | m
  · simp [diskTaylorCoeff_def]
  · simp [diskTaylorCoeff_def, hd1]
  · have hdm : iteratedDeriv (m + 2) (fun z : ℂ ↦ 1 + c * z) = 0 := by
      rw [show m + 2 = (m + 1) + 1 from rfl, iteratedDeriv_succ', hd1]
      induction m with | zero => ext z; simp | succ m ih => rw [iteratedDeriv_succ, ih]; ext z; simp
    simp [diskTaylorCoeff_def, hdm]

/-- Convergent Taylor power-series representation on `Metric.ball (0 : ℂ) 1` in terms of
`diskTaylorCoeff`. -/
theorem hasSum_diskTaylorCoeff_mul_pow {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ diskTaylorCoeff f k * z ^ k) (f z) :=
  (Complex.hasSum_taylorSeries_on_ball hf hz).congr_fun fun k ↦ by
    simp only [diskTaylorCoeff_def, sub_zero, smul_eq_mul]; ring

private lemma diskTaylorCoeff_mul {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (k : ℕ) :
    diskTaylorCoeff (fun z ↦ f z * g z) k =
      ∑ m ∈ Finset.range (k + 1), diskTaylorCoeff f m * diskTaylorCoeff g (k - m) := by
  have hfc : ContDiffAt ℂ k f 0 :=
    (hf.analyticOnNhd isOpen_ball 0 (mem_ball_self zero_lt_one)).contDiffAt.of_le le_top
  have hgc : ContDiffAt ℂ k g 0 :=
    (hg.analyticOnNhd isOpen_ball 0 (mem_ball_self zero_lt_one)).contDiffAt.of_le le_top
  rw [diskTaylorCoeff_def]
  change iteratedDeriv k (f * g) 0 / k.factorial = _
  rw [iteratedDeriv_mul hfc hgc, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_range_succ_iff] at hm
  rw [diskTaylorCoeff_def, diskTaylorCoeff_def]
  have hfac : ∀ n : ℕ, (n.factorial : ℂ) ≠ 0 :=
    fun n ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hchoose : ((k.choose m : ℕ) : ℂ) =
      (k.factorial : ℂ) / ((m.factorial : ℂ) * ((k - m).factorial : ℂ)) := by
    rw [eq_div_iff (mul_ne_zero (hfac m) (hfac (k - m))), ← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm
  rw [hchoose]; field_simp [hfac k, hfac m, hfac (k - m)]

private lemma sum_prod_antidiagonalTuple_succ {R : Type*} [CommSemiring R]
    (a : ℕ → R) (n k : ℕ) :
    ∑ j ∈ Finset.Nat.antidiagonalTuple (n + 1) k, ∏ i, a (j i) =
      ∑ m ∈ Finset.range (k + 1),
        a m * ∑ j ∈ Finset.Nat.antidiagonalTuple n (k - m), ∏ i, a (j i) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma' (Finset.range (k + 1))
    (fun m ↦ Finset.Nat.antidiagonalTuple n (k - m)) (fun m t ↦ a m * ∏ i, a (t i))]
  refine Finset.sum_bij' (fun j _ ↦ ⟨j 0, Fin.tail j⟩) (fun x _ ↦ Fin.cons x.1 x.2)
    (fun j hj ↦ ?_) (fun x hx ↦ ?_) (fun j _ ↦ Fin.cons_self_tail j)
    (fun x _ ↦ by rcases x with ⟨m, t⟩; ext <;> simp) (fun _ _ ↦ Fin.prod_univ_succ _)
  · rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ] at hj
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range_succ_iff.mpr (by dsimp; omega),
      Finset.Nat.mem_antidiagonalTuple.mpr (by dsimp [Fin.tail]; omega)⟩
  · rcases Finset.mem_sigma.mp hx with ⟨hm, ht⟩
    rw [Finset.mem_range_succ_iff] at hm; rw [Finset.Nat.mem_antidiagonalTuple] at ht ⊢
    rw [Fin.sum_cons, ht]; omega

/-- Taylor coefficients of an $n$-th power $z \mapsto f(z)^n$ of a function holomorphic on the unit
disc are given by the $n$-fold Cauchy product over `Finset.Nat.antidiagonalTuple n k`. -/
theorem diskTaylorCoeff_pow {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (n k : ℕ) :
    diskTaylorCoeff (fun z ↦ f z ^ n) k =
      ∑ j ∈ Finset.Nat.antidiagonalTuple n k, ∏ i, diskTaylorCoeff f (j i) := by
  induction n generalizing k with
  | zero =>
    simp only [pow_zero]
    rcases k with _ | k
    · simp [diskTaylorCoeff_def]
    · simp [diskTaylorCoeff_def, show iteratedDeriv (k + 1) (fun _ : ℂ ↦ (1 : ℂ)) 0 = 0 by
        rw [iteratedDeriv_succ']; simp]
  | succ n ih =>
    rw [show (fun z : ℂ ↦ f z ^ (n + 1)) = fun z ↦ f z * f z ^ n from funext fun z ↦ pow_succ' _ _,
      diskTaylorCoeff_mul (f := f) (g := fun z ↦ f z ^ n) hf (hf.pow n) k,
      sum_prod_antidiagonalTuple_succ]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [ih (k - m)]

private lemma summable_norm_diskTaylorCoeff_mul_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable fun k : ℕ ↦ ‖diskTaylorCoeff f k‖ * ρ ^ k := by
  let R : ℝ := (ρ + 1) / 2
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hsub : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hR1
  obtain ⟨z₀, _, hmax⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMaxOn
    (nonempty_closedBall.mpr hR_pos.le)
    (continuous_norm.comp_continuousOn (hf.continuousOn.mono hsub))
  have hdiff_cl : DiffContOnCl ℂ f (ball (0 : ℂ) R) :=
    ⟨hf.mono (ball_subset_ball hR1.le),
      hf.continuousOn.mono (closure_ball_subset_closedBall.trans hsub)⟩
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hρ0 k))
    (fun k ↦ ?_) ((summable_geometric_of_lt_one (div_nonneg hρ0 hR_pos.le)
      ((div_lt_one hR_pos).mpr (by dsimp [R]; linarith))).mul_left ‖f z₀‖)
  have hcauchy : ‖iteratedDeriv k f 0‖ ≤ k.factorial * ‖f z₀‖ / R ^ k :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR_pos hdiff_cl
      fun w hw ↦ hmax (sphere_subset_closedBall hw)
  have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [diskTaylorCoeff_def, norm_div, Complex.norm_natCast]
  calc ‖iteratedDeriv k f 0‖ / (k.factorial : ℝ) * ρ ^ k
      ≤ (k.factorial * ‖f z₀‖ / R ^ k) / (k.factorial : ℝ) * ρ ^ k :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcauchy hfac_pos.le)
          (pow_nonneg hρ0 k)
    _ = ‖f z₀‖ * (ρ / R) ^ k := by
        rw [div_right_comm, mul_div_cancel_left₀ _ hfac_pos.ne', div_mul_eq_mul_div, mul_div_assoc,
          ← div_pow]

private lemma circleAverage_norm_sq_eq_tsum {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 ρ =
      ∑' k : ℕ, ‖diskTaylorCoeff f k‖ ^ 2 * ρ ^ (2 * k) := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hrm := radialMean_two_eq_tsum_of_hasSum hρ0
    (summable_norm_diskTaylorCoeff_mul_pow hf hρ0 hρ1)
    (fun θ ↦ hasSum_diskTaylorCoeff_mul_pow hf (by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hρ0,
        PolydiscHardyCore.norm_circleChar, mul_one]; exact hρ1))
  have hhaar := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) (fun w ↦ ‖f w‖ ^ 2) 0 ρ
  simp only [add_zero] at hhaar
  rw [← hhaar, ← hrm, DiskHardySpace.radialMean_def, PolydiscHardyCore.unitCircleMeasure_def]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [show PolydiscHardyCore.circleChar t = (AddCircle.toCircle t : ℂ) by
    rw [PolydiscHardyCore.circleChar_def, fourier_apply, one_zsmul], Real.rpow_two]

private lemma measurable_indicator_of_continuousOn_open {U : Set ℂ} (hU : IsOpen U) {h : ℂ → ℝ}
    (hh : ContinuousOn h U) : Measurable (U.indicator h) := by
  refine measurable_of_Ioi fun a ↦ ?_
  by_cases ha : 0 ≤ a
  · rw [show U.indicator h ⁻¹' Ioi a = U ∩ h ⁻¹' Ioi a by
      ext z; by_cases hz : z ∈ U <;> simp [hz, not_lt.mpr ha]]
    exact (hh.isOpen_inter_preimage hU isOpen_Ioi).measurableSet
  · push Not at ha
    rw [show U.indicator h ⁻¹' Ioi a = (U ∩ h ⁻¹' Ioi a) ∪ Uᶜ by
      ext z; by_cases hz : z ∈ U <;> simp [hz, ha]]
    exact (hh.isOpen_inter_preimage hU isOpen_Ioi).measurableSet.union hU.measurableSet.compl

private lemma tsum_ofReal_ne_top_iff_summable {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) :
    (∑' k : ℕ, ENNReal.ofReal (g k)) ≠ ⊤ ↔ Summable g := by
  refine ⟨fun h ↦ ?_, Summable.tsum_ofReal_ne_top⟩
  lift g to ℕ → ℝ≥0 using hg
  simpa only [ENNReal.ofReal_coe_nnreal, ENNReal.tsum_coe_ne_top_iff_summable,
    NNReal.summable_coe] using h

namespace IsBergmanWeight

/-- **$A^2(w)$ Parseval identity in `ℝ≥0∞`**: for any function `f` holomorphic on
`Metric.ball (0 : ℂ) 1` and any radial Bergman weight `w`,
$\int_{\mathbb{D}} |f(z)|^2\,\mathrm{d}\mu_w(z) = \sum_{k=0}^\infty |a_k|^2 h_{2k}$. -/
theorem lintegral_norm_sq_eq_tsum {w : ℝ → ℝ} (hw : IsBergmanWeight w) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    ∫⁻ z, (‖f z‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂radialBergmanMeasure w =
      ∑' k : ℕ, ENNReal.ofReal (‖diskTaylorCoeff f k‖ ^ 2 * bergmanMoment w (2 * k)) := by
  let g : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ((ball (0 : ℂ) 1).indicator (fun u ↦ ‖f u‖ ^ 2) z)
  have hg_meas : Measurable g :=
    (measurable_indicator_of_continuousOn_open isOpen_ball
      ((continuous_norm.pow 2).comp_continuousOn hf.continuousOn)).ennreal_ofReal
  have hae_eq : (fun z : ℂ ↦ (‖f z‖₊ : ℝ≥0∞) ^ (2 : ℝ)) =ᵐ[radialBergmanMeasure w] g :=
    (ae_mem_ball_radialBergmanMeasure w).mono fun z hz ↦ by
      dsimp only [g]
      rw [indicator_of_mem hz, ← Real.rpow_two,
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, ENNReal.coe_nnreal_eq,
        coe_nnNorm]
  rw [lintegral_congr_ae hae_eq, hw.lintegral_radialBergmanMeasure_eq_polar hg_meas,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hslice : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (2 * Real.pi)⁻¹ *
          (ENNReal.ofReal (ρ * w ρ) * ∫⁻ θ in Ioo (-Real.pi) Real.pi, g (circleMap 0 ρ θ)) =
        ∑' k : ℕ, ENNReal.ofReal (‖diskTaylorCoeff f k‖ ^ 2 * (ρ ^ (2 * k + 1) * w ρ)) := by
    intro ρ hρ
    have hmem_c : ∀ θ : ℝ, circleMap 0 ρ θ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
      rw [mem_ball_zero_iff, circleMap_zero, norm_mul, Complex.norm_of_nonneg hρ.1.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ.2
    have hcont_c : Continuous (fun θ : ℝ ↦ ‖f (circleMap 0 ρ θ)‖ ^ 2) :=
      ((hf.continuousOn.comp_continuous (continuous_circleMap 0 ρ) hmem_c).norm).pow 2
    simp_rw [show ∀ θ : ℝ, g (circleMap 0 ρ θ) = ENNReal.ofReal (‖f (circleMap 0 ρ θ)‖ ^ 2) by
      intro θ; dsimp only [g]; rw [indicator_of_mem (hmem_c θ)]]
    rw [← ofReal_integral_eq_lintegral_ofReal
        ((hcont_c.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    have hshift := (show Function.Periodic (fun θ : ℝ ↦ ‖f (circleMap 0 ρ θ)‖ ^ 2) (2 * Real.pi)
      from fun θ ↦ congrArg (fun z ↦ ‖f z‖ ^ 2) (periodic_circleMap 0 ρ θ)).intervalIntegral_add_eq
        (-Real.pi) 0
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
    have hIoo_eq : ∫ θ in Ioo (-Real.pi) Real.pi, ‖f (circleMap 0 ρ θ)‖ ^ 2 =
        2 * Real.pi * Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 ρ := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), hshift,
        Real.circleAverage_def, smul_eq_mul]
      field_simp [Real.two_pi_pos.ne']
    rw [mul_left_comm, hIoo_eq, ← ENNReal.ofReal_mul (inv_pos.mpr Real.two_pi_pos).le,
      ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul,
      circleAverage_norm_sq_eq_tsum hf hρ.1.le hρ.2]
    have hs := summable_norm_diskTaylorCoeff_mul_pow hf hρ.1.le hρ.2
    have hsumm_sq : Summable fun k : ℕ ↦ ‖diskTaylorCoeff f k‖ ^ 2 * ρ ^ (2 * k) := by
      refine Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hρ.1.le _)) (fun k ↦ ?_)
        (hs.mul_left (∑' m : ℕ, ‖diskTaylorCoeff f m‖ * ρ ^ m))
      rw [show ‖diskTaylorCoeff f k‖ ^ 2 * ρ ^ (2 * k) =
        (‖diskTaylorCoeff f k‖ * ρ ^ k) * (‖diskTaylorCoeff f k‖ * ρ ^ k) by
          rw [mul_comm 2 k, pow_mul]; ring]
      exact mul_le_mul_of_nonneg_right
        (hs.le_tsum k fun _ _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hρ.1.le _))
        (mul_nonneg (norm_nonneg _) (pow_nonneg hρ.1.le _))
    rw [ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hρ.1.le _)) hsumm_sq,
      ← ENNReal.tsum_mul_left]
    exact tsum_congr fun k ↦ by
      rw [← ENNReal.ofReal_mul (mul_nonneg hρ.1.le (hw.nonneg ⟨hρ.1.le, hρ.2⟩))]
      congr 1; rw [pow_succ']; ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hslice,
    lintegral_tsum fun k ↦ (((hw.integrableOn_pow_mul (2 * k)).const_mul
      (‖diskTaylorCoeff f k‖ ^ 2)).aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
  refine tsum_congr fun k ↦ ?_
  simp_rw [ENNReal.ofReal_mul (sq_nonneg ‖diskTaylorCoeff f k‖)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal (hw.integrableOn_pow_mul (2 * k))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ ↦
        mul_nonneg (pow_nonneg hρ.1.le _) (hw.nonneg ⟨hρ.1.le, hρ.2⟩)), ← bergmanMoment_def]

/-- A holomorphic function `f` on `Metric.ball (0 : ℂ) 1` belongs to $A^2(w)$ if and only if
$\sum_{k=0}^\infty |a_k|^2 h_{2k} < \infty$. -/
theorem memWeightedBergman_two_iff_summable {w : ℝ → ℝ} (hw : IsBergmanWeight w) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    MemWeightedBergman 2 w f ↔
      Summable (fun k : ℕ ↦ ‖diskTaylorCoeff f k‖ ^ 2 * bergmanMoment w (2 * k)) := by
  have haesm : AEStronglyMeasurable f (radialBergmanMeasure w) :=
    aestronglyMeasurable_radialBergmanMeasure_of_continuousOn hf.continuousOn
  have hel : eLpNorm f (ENNReal.ofReal 2) (radialBergmanMeasure w) =
      (∫⁻ z, (‖f z‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂radialBergmanMeasure w) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofReal_ne_top haesm, eLpNorm',
      ENNReal.toReal_ofReal zero_le_two]; rfl
  rw [memWeightedBergman_iff]
  simp only [two_pos, hf, true_and, MemLp, hel]
  rw [ENNReal.rpow_lt_top_iff_of_pos (by positivity), hw.lintegral_norm_sq_eq_tsum hf,
    lt_top_iff_ne_top, tsum_ofReal_ne_top_iff_summable fun k ↦
      mul_nonneg (sq_nonneg _) (hw.bergmanMoment_pos (2 * k)).le]

private lemma weightedBergmanNorm_rpow_eq_tsum_of_lintegral {p : ℝ} {w : ℝ → ℝ} {f : ℂ → ℂ}
    {c : ℕ → ℝ} (hf : MemWeightedBergman p w f) (hc_nn : ∀ k, 0 ≤ c k)
    (hlin : ∫⁻ z, (‖f z‖₊ : ℝ≥0∞) ^ p ∂radialBergmanMeasure w =
      ∑' k : ℕ, ENNReal.ofReal (c k)) :
    weightedBergmanNorm p w f ^ p = ∑' k : ℕ, c k := by
  have hcongr : (∫⁻ z, ENNReal.ofReal (‖f z‖ ^ p) ∂radialBergmanMeasure w) =
      ∫⁻ z, (‖f z‖₊ : ℝ≥0∞) ^ p ∂radialBergmanMeasure w :=
    lintegral_congr fun z ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hf.pos.le,
        ENNReal.coe_nnreal_eq, coe_nnNorm]
  have hsumm : Summable c := (tsum_ofReal_ne_top_iff_summable hc_nn).mp <| by
    rw [← hlin, ← hcongr, ← ofReal_integral_eq_lintegral_ofReal hf.integrable_norm_rpow
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact ENNReal.ofReal_ne_top
  rw [hf.weightedBergmanNorm_rpow_eq_integral,
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      hf.integrable_norm_rpow.aestronglyMeasurable,
    hcongr, hlin, ← ENNReal.ofReal_tsum_of_nonneg hc_nn hsumm,
    ENNReal.toReal_ofReal (tsum_nonneg hc_nn)]

/-- **$A^2(w)$ Parseval norm identity**: for every `f ∈ A^2(w)`,
$\|f\|_{A^2(w)}^2 = \sum_{k=0}^\infty |a_k|^2 h_{2k}$. -/
theorem weightedBergmanNorm_two_sq_eq_tsum {w : ℝ → ℝ} (hw : IsBergmanWeight w) {f : ℂ → ℂ}
    (hf : MemWeightedBergman 2 w f) :
    weightedBergmanNorm 2 w f ^ 2 =
      ∑' k : ℕ, ‖diskTaylorCoeff f k‖ ^ 2 * bergmanMoment w (2 * k) := by
  rw [← Real.rpow_two]
  exact weightedBergmanNorm_rpow_eq_tsum_of_lintegral hf
    (fun k ↦ mul_nonneg (sq_nonneg _) (hw.bergmanMoment_pos (2 * k)).le)
    (hw.lintegral_norm_sq_eq_tsum hf.differentiableOn)

/-- Summability of the Bernoulli-moment series $\sum_{n=0}^\infty \frac{q^n}{(n!)^2} h_{2n}$ for
every $q \in \mathbb{R}$. -/
theorem summable_pow_div_factorial_sq_mul_moment {w : ℝ → ℝ} (hw : IsBergmanWeight w) (q : ℝ) :
    Summable fun n : ℕ ↦ q ^ n / ((n.factorial : ℝ) ^ 2) * bergmanMoment w (2 * n) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |q|) fun n ↦ ?_
  have hfac1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (sq_nonneg (n.factorial : ℝ)),
    abs_pow, abs_of_nonneg (hw.bergmanMoment_pos (2 * n)).le]
  calc |q| ^ n / ((n.factorial : ℝ) ^ 2) * bergmanMoment w (2 * n)
      ≤ |q| ^ n / ((n.factorial : ℝ) ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left (hw.bergmanMoment_le_one (2 * n))
          (div_nonneg (pow_nonneg (abs_nonneg q) n) (sq_nonneg _))
    _ ≤ |q| ^ n / (n.factorial : ℝ) := by
        rw [mul_one]
        exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg q) n) (by positivity) (by nlinarith)

/-- Strict inequality $1 < \sum_{n=0}^\infty \frac{h_{2n}}{(n!)^2}$ for any radial Bergman weight
`w`. -/
theorem one_lt_tsum_moment_div_factorial_sq {w : ℝ → ℝ} (hw : IsBergmanWeight w) :
    1 < ∑' n : ℕ, bergmanMoment w (2 * n) / ((n.factorial : ℝ) ^ 2) := by
  have hsumm : Summable fun n : ℕ ↦ bergmanMoment w (2 * n) / ((n.factorial : ℝ) ^ 2) :=
    (hw.summable_pow_div_factorial_sq_mul_moment 1).congr fun n ↦ by ring
  have hle := hsumm.sum_le_tsum ({0, 1} : Finset ℕ) fun n _ ↦
    div_nonneg (hw.bergmanMoment_pos (2 * n)).le (sq_nonneg _)
  rw [Finset.sum_pair zero_ne_one] at hle
  simp only [mul_zero, hw.bergmanMoment_zero, Nat.factorial_zero, Nat.cast_one, one_pow, div_one,
    mul_one, Nat.factorial_one] at hle
  linarith [hw.bergmanMoment_pos 2]

/-- Every radial dilation `radialDilation r Complex.exp` belongs to $A^p(w)$ for any `0 < p` and
`r : ℝ`. -/
theorem memWeightedBergman_radialDilation_exp {w : ℝ → ℝ} (hw : IsBergmanWeight w) {p : ℝ}
    (hp : 0 < p) (r : ℝ) :
    MemWeightedBergman p w (radialDilation r Complex.exp) := by
  have hent : Differentiable ℂ (fun z : ℂ ↦ Complex.exp ((r : ℂ) * z)) :=
    Complex.differentiable_exp.comp ((differentiable_const (r : ℂ)).mul differentiable_id)
  exact hw.memWeightedBergman_of_continuousOn_closedBall hp
    (by rw [radialDilation_def]; exact hent.differentiableOn)
    (by rw [radialDilation_def]; exact hent.continuous.continuousOn)

/-- Exact $A^{2q}(w)$ norm power of the dilated exponential $z \mapsto \exp(z / \sqrt{q})$ for
$0 < q$:
$\|(\exp)_{1/\sqrt{q}}\|_{A^{2q}(w)}^{2q} = \sum_{n=0}^\infty \frac{q^n}{(n!)^2} h_{2n}$. -/
theorem weightedBergmanNorm_radialDilation_exp_rpow {w : ℝ → ℝ} (hw : IsBergmanWeight w)
    {q : ℝ} (hq : 0 < q) :
    weightedBergmanNorm (2 * q) w (radialDilation (1 / Real.sqrt q) Complex.exp) ^ (2 * q) =
      ∑' n : ℕ, q ^ n / ((n.factorial : ℝ) ^ 2) * bergmanMoment w (2 * n) := by
  have hmem_2q := hw.memWeightedBergman_radialDilation_exp (p := 2 * q) (by positivity)
    (1 / Real.sqrt q)
  have hmem_2 := hw.memWeightedBergman_radialDilation_exp two_pos (Real.sqrt q)
  have hpt : ∀ z : ℂ,
      ‖radialDilation (1 / Real.sqrt q) Complex.exp z‖ ^ (2 * q) =
        ‖radialDilation (Real.sqrt q) Complex.exp z‖ ^ (2 : ℝ) := fun z ↦ by
    simp only [radialDilation_apply, Complex.norm_exp]
    rw [← Real.exp_mul, ← Real.exp_mul]; congr 1
    simp only [mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    field_simp [(Real.sqrt_pos.mpr hq).ne']; rw [Real.sq_sqrt hq.le]; ring
  rw [hmem_2q.weightedBergmanNorm_rpow_eq_integral, integral_congr_ae (Eventually.of_forall hpt),
    ← hmem_2.weightedBergmanNorm_rpow_eq_integral, Real.rpow_two,
    hw.weightedBergmanNorm_two_sq_eq_tsum hmem_2]
  refine tsum_congr fun n ↦ ?_
  rw [diskTaylorCoeff_radialDilation, diskTaylorCoeff_exp, norm_mul, norm_pow, norm_inv,
    Complex.norm_of_nonneg (Real.sqrt_nonneg q), Complex.norm_natCast, mul_pow, inv_pow,
    ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hq.le, div_eq_mul_inv]

/-- Exact squared $A^2(w)$ norm of `Complex.exp`:
$\|\exp\|_{A^2(w)}^2 = \sum_{n=0}^\infty \frac{h_{2n}}{(n!)^2}$. -/
theorem weightedBergmanNorm_exp_two_sq {w : ℝ → ℝ} (hw : IsBergmanWeight w) :
    weightedBergmanNorm 2 w Complex.exp ^ 2 =
      ∑' n : ℕ, bergmanMoment w (2 * n) / ((n.factorial : ℝ) ^ 2) := by
  have h := hw.weightedBergmanNorm_radialDilation_exp_rpow one_pos
  simp only [mul_one, Real.sqrt_one, div_one, radialDilation_one, Real.rpow_two, one_pow] at h
  rw [h]; exact tsum_congr fun n ↦ by ring

end IsBergmanWeight

/-- Combinatorial coefficient
$g_{nk} = \frac{1}{k!} \sum_{j_1 + \dots + j_k = n} a_{j_1} \cdots a_{j_k}$ arising in the Taylor
expansion of $\exp(q \varphi(z))$ when $\varphi(z) = \sum_{m=0}^\infty a_m z^m$. -/
def expSeriesCoeff (a : ℕ → ℝ) (n k : ℕ) : ℝ :=
  (k.factorial : ℝ)⁻¹ * ∑ j ∈ Finset.Nat.antidiagonalTuple k n, ∏ i, a (j i)

/-- Definitional unfolding of `expSeriesCoeff`. -/
theorem expSeriesCoeff_def (a : ℕ → ℝ) (n k : ℕ) :
    expSeriesCoeff a n k =
      (k.factorial : ℝ)⁻¹ * ∑ j ∈ Finset.Nat.antidiagonalTuple k n, ∏ i, a (j i) := by
  rw [expSeriesCoeff]

/-- If `a m ≥ 0` for all `m`, then `expSeriesCoeff a n k ≥ 0`. -/
theorem expSeriesCoeff_nonneg {a : ℕ → ℝ} (ha : ∀ m : ℕ, 0 ≤ a m) (n k : ℕ) :
    0 ≤ expSeriesCoeff a n k := by
  rw [expSeriesCoeff_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ ha _)

@[simp, grind =]
theorem expSeriesCoeff_single_one (n k : ℕ) :
    expSeriesCoeff (fun m ↦ if m = 1 then 1 else 0) n k =
      if n = k then (k.factorial : ℝ)⁻¹ else 0 := by
  rw [expSeriesCoeff_def]
  have hprod : ∀ j : Fin k → ℕ,
      (∏ i : Fin k, (if j i = 1 then (1 : ℝ) else 0)) = if j = fun _ ↦ 1 then 1 else 0 := fun j ↦ by
    split_ifs with hj
    · subst hj; simp
    · have ⟨i₀, hi₀⟩ : ∃ i, j i ≠ 1 := by by_contra h; push Not at h; exact hj (funext h)
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  simp_rw [hprod]; rw [Finset.sum_ite_eq']
  split_ifs with hmem hnk
  · exact mul_one _
  · exfalso; rw [Finset.Nat.mem_antidiagonalTuple] at hmem
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hmem
    exact hnk hmem.symm
  · exfalso; apply hmem; rw [Finset.Nat.mem_antidiagonalTuple]; simp [‹n = k›.symm]
  · simp

private lemma differentiableOn_iteratedDeriv {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) : ∀ n : ℕ, DifferentiableOn ℂ (iteratedDeriv n g) U
  | 0 => by simpa using hg
  | n + 1 => by rw [iteratedDeriv_succ]; exact (differentiableOn_iteratedDeriv hU hg n).deriv hU

private lemma tendstoLocallyUniformlyOn_iteratedDeriv {ι : Type*} {l : Filter ι}
    {G : ι → ℂ → ℂ} {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hG : ∀ i, DifferentiableOn ℂ (G i) U) (hlim : TendstoLocallyUniformlyOn G g l U) :
    ∀ n : ℕ, TendstoLocallyUniformlyOn (fun i w ↦ iteratedDeriv n (G i) w) (iteratedDeriv n g) l U
  | 0 => by simpa using hlim
  | n + 1 => by
    simpa [Function.comp_def, ← iteratedDeriv_succ] using
      (tendstoLocallyUniformlyOn_iteratedDeriv hU hG hlim n).deriv
        (Eventually.of_forall fun i ↦ differentiableOn_iteratedDeriv hU (hG i) n) hU

/-- Convergent series representation `∑_{k=0}^\infty q^k g_{nk}` for the $n$-th Taylor coefficient
of $z \mapsto \exp(q \varphi(z))$ when $\varphi$ is holomorphic on `Metric.ball (0 : ℂ) 1` with real
Taylor coefficients `a`. -/
theorem hasSum_pow_mul_expSeriesCoeff {φ : ℂ → ℂ} {a : ℕ → ℝ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (ha : ∀ m : ℕ, diskTaylorCoeff φ m = (a m : ℂ)) (q : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ ↦ ((q ^ k * expSeriesCoeff a n k : ℝ) : ℂ))
      (diskTaylorCoeff (fun z ↦ Complex.exp ((q : ℂ) * φ z)) n) := by
  let U : Set ℂ := ball (0 : ℂ) (1 / 2)
  have h0U : (0 : ℂ) ∈ U := mem_ball_self (by positivity)
  obtain ⟨z₀, _, hmax⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_isMaxOn
    (nonempty_closedBall.mpr (by positivity))
    (continuous_norm.comp_continuousOn
      (hφ.continuousOn.mono (closedBall_subset_ball (by norm_num))))
  let F : ℕ → ℂ → ℂ := fun k w ↦ ((q : ℂ) ^ k / k.factorial) * φ w ^ k
  have hF_diff : ∀ k : ℕ, DifferentiableOn ℂ (F k) U := fun k ↦
    (differentiableOn_const _).mul ((hφ.mono (ball_subset_ball (by norm_num))).pow k)
  have hF_le : ∀ (k : ℕ) (w : ℂ), w ∈ U → ‖F k w‖ ≤ (|q| * ‖φ z₀‖) ^ k / k.factorial :=
    fun k w hw ↦ by
      dsimp [F]; rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast, norm_pow, mul_pow, div_mul_eq_mul_div]
      gcongr; exact hmax (ball_subset_closedBall hw)
  let S : ℂ → ℂ := fun w ↦ ∑' k : ℕ, F k w
  have hiter := (tendstoLocallyUniformlyOn_iteratedDeriv isOpen_ball
    (fun s ↦ DifferentiableOn.fun_sum fun k _ ↦ hF_diff k)
    ((tendstoUniformlyOn_tsum (Real.summable_pow_div_factorial (|q| * ‖φ z₀‖))
      hF_le).tendstoLocallyUniformlyOn) n).tendsto_at h0U
  have hsum_eq : ∀ s : Finset ℕ,
      iteratedDeriv n (fun w ↦ ∑ k ∈ s, F k w) 0 = ∑ k ∈ s, iteratedDeriv n (F k) 0 := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert k s hks ih =>
      have h1 : ContDiffAt ℂ n (F k) 0 :=
        ((hF_diff k).analyticOnNhd isOpen_ball 0 h0U).contDiffAt.of_le le_top
      have h2 : ContDiffAt ℂ n (fun w ↦ ∑ i ∈ s, F i w) 0 :=
        ((DifferentiableOn.fun_sum fun i _ ↦ hF_diff i).analyticOnNhd
          isOpen_ball 0 h0U).contDiffAt.of_le le_top
      rw [show (fun w ↦ ∑ i ∈ insert k s, F i w) = F k + fun w ↦ ∑ i ∈ s, F i w from
        funext fun w ↦ Finset.sum_insert hks, iteratedDeriv_add h1 h2, Finset.sum_insert hks, ih]
  have hS_eq : S =ᶠ[𝓝 (0 : ℂ)] fun w ↦ Complex.exp ((q : ℂ) * φ w) := by
    filter_upwards [isOpen_ball.mem_nhds h0U] with w _
    dsimp [S, F]; rw [Complex.exp_eq_exp_ℂ]
    exact ((NormedSpace.expSeries_div_hasSum_exp ((q : ℂ) * φ w)).congr_fun fun k ↦ by
      rw [mul_pow]; ring).tsum_eq
  have hhas_iter : HasSum (fun k : ℕ ↦ iteratedDeriv n (F k) 0)
      (iteratedDeriv n (fun z ↦ Complex.exp ((q : ℂ) * φ z)) 0) := by
    rw [HasSum, ← hS_eq.iteratedDeriv_eq n]; exact hiter.congr hsum_eq
  refine (show HasSum (fun k : ℕ ↦ diskTaylorCoeff (F k) n)
      (diskTaylorCoeff (fun z ↦ Complex.exp ((q : ℂ) * φ z)) n) by
    simpa [diskTaylorCoeff_def, div_eq_mul_inv] using
      hhas_iter.mul_right (n.factorial : ℂ)⁻¹).congr_fun fun k ↦ ?_
  rw [show diskTaylorCoeff (F k) n = ((q : ℂ) ^ k / k.factorial) *
      diskTaylorCoeff (fun w ↦ φ w ^ k) n by
    dsimp [F]; rw [diskTaylorCoeff_def, diskTaylorCoeff_def, iteratedDeriv_const_mul_field,
      mul_div_assoc], diskTaylorCoeff_pow hφ k n]
  simp_rw [ha]; rw [expSeriesCoeff_def]; push_cast; ring

/-- Explicit formula for `diskTaylorCoeff (fun z ↦ Complex.exp ((q : ℂ) * φ z)) n` in terms of
`expSeriesCoeff`. -/
theorem diskTaylorCoeff_exp_mul_comp {φ : ℂ → ℂ} {a : ℕ → ℝ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (ha : ∀ m : ℕ, diskTaylorCoeff φ m = (a m : ℂ)) (q : ℝ) (n : ℕ) :
    diskTaylorCoeff (fun z ↦ Complex.exp ((q : ℂ) * φ z)) n =
      ((∑' k : ℕ, q ^ k * expSeriesCoeff a n k : ℝ) : ℂ) := by
  have h := hasSum_pow_mul_expSeriesCoeff hφ ha q n
  have hre : HasSum (fun k : ℕ ↦ q ^ k * expSeriesCoeff a n k)
      (diskTaylorCoeff (fun z ↦ Complex.exp ((q : ℂ) * φ z)) n).re :=
    (Complex.reCLM.hasSum h).congr_fun fun k ↦
      Complex.ofReal_re (q ^ k * expSeriesCoeff a n k)
  have him : HasSum (fun _ : ℕ ↦ (0 : ℝ))
      (diskTaylorCoeff (fun z ↦ Complex.exp ((q : ℂ) * φ z)) n).im :=
    (Complex.imCLM.hasSum h).congr_fun fun k ↦
      Complex.ofReal_im (q ^ k * expSeriesCoeff a n k)
  exact Complex.ext (by simp [← hre.tsum_eq]) (by simp [him.unique hasSum_zero])

namespace IsBergmanWeight

/-- Series representation in `ℝ≥0∞` for
$\int_{\mathbb{D}} |f(z / \sqrt{q})|^{2q}\, \mathrm{d}\mu_w(z)$ (`1 ≤ q`) when
$f(z) = \exp(\varphi(z))$ has real Taylor coefficients $(a_m)_{m \in \mathbb{N}}$. -/
theorem lintegral_radialDilation_exp_comp_rpow_eq_tsum {w : ℝ → ℝ} (hw : IsBergmanWeight w)
    {φ : ℂ → ℂ} {a : ℕ → ℝ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (ha : ∀ m : ℕ, diskTaylorCoeff φ m = (a m : ℂ)) {q : ℝ} (hq : 1 ≤ q) :
    ∫⁻ z, (‖radialDilation (1 / Real.sqrt q) (fun u ↦ Complex.exp (φ u)) z‖₊ : ℝ≥0∞) ^ (2 * q)
        ∂radialBergmanMeasure w =
      ∑' n : ℕ, ENNReal.ofReal
        ((∑' k : ℕ, q ^ k * expSeriesCoeff a n k) ^ 2 / q ^ n * bergmanMoment w (2 * n)) := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hr0 : 0 ≤ 1 / Real.sqrt q := by positivity
  have hr1 : 1 / Real.sqrt q ≤ 1 :=
    (div_le_one (Real.sqrt_pos.mpr hq_pos)).mpr (Real.one_le_sqrt.mpr hq)
  let G : ℂ → ℂ := radialDilation (1 / Real.sqrt q) (fun u ↦ Complex.exp ((q : ℂ) * φ u))
  have hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) 1) :=
    differentiableOn_radialDilation hr0 hr1
      (Complex.differentiable_exp.comp_differentiableOn (hφ.const_mul (q : ℂ)))
  have hpt : ∀ z : ℂ,
      (‖radialDilation (1 / Real.sqrt q) (fun u ↦ Complex.exp (φ u)) z‖₊ : ℝ≥0∞) ^ (2 * q) =
        (‖G z‖₊ : ℝ≥0∞) ^ (2 : ℝ) := fun z ↦ by
    rw [ENNReal.coe_nnreal_eq, ENNReal.coe_nnreal_eq, coe_nnNorm, coe_nnNorm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two]
    congr 1; dsimp [G]; simp only [radialDilation_apply, Complex.norm_exp]
    rw [← Real.exp_mul, ← Real.exp_mul]; congr 1
    simp only [mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
  simp_rw [hpt]; rw [hw.lintegral_norm_sq_eq_tsum hG_diff]
  refine tsum_congr fun n ↦ ?_
  dsimp [G]
  rw [diskTaylorCoeff_radialDilation, diskTaylorCoeff_exp_mul_comp hφ ha q n, norm_mul, norm_pow,
    Complex.norm_of_nonneg hr0, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    show ((1 / Real.sqrt q) ^ n) ^ 2 = 1 / q ^ n by
      rw [div_pow, one_pow, div_pow, one_pow, ← pow_mul, mul_comm n 2, pow_mul,
        Real.sq_sqrt hq_pos.le]]
  congr 1; ring

/-- Power-series moment representation for $\|f_{1/\sqrt{q}}\|_{A^{2q}(w)}^{2q}$ when
$f(z) = \exp(\varphi(z))$ has real Taylor coefficients $(a_m)_{m \in \mathbb{N}}$ and $1 \le q$. -/
theorem weightedBergmanNorm_radialDilation_exp_comp_rpow {w : ℝ → ℝ} (hw : IsBergmanWeight w)
    {φ : ℂ → ℂ} {a : ℕ → ℝ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (ha : ∀ m : ℕ, diskTaylorCoeff φ m = (a m : ℂ)) {q : ℝ} (hq : 1 ≤ q)
    (hf : MemWeightedBergman (2 * q) w
      (radialDilation (1 / Real.sqrt q) (fun u ↦ Complex.exp (φ u)))) :
    weightedBergmanNorm (2 * q) w
        (radialDilation (1 / Real.sqrt q) (fun u ↦ Complex.exp (φ u))) ^ (2 * q) =
      ∑' n : ℕ, (∑' k : ℕ, q ^ k * expSeriesCoeff a n k) ^ 2 / q ^ n * bergmanMoment w (2 * n) :=
  weightedBergmanNorm_rpow_eq_tsum_of_lintegral hf
    (fun n ↦ mul_nonneg (div_nonneg (sq_nonneg _)
      (pow_nonneg (lt_of_lt_of_le zero_lt_one hq).le n)) (hw.bergmanMoment_pos (2 * n)).le)
    (hw.lintegral_radialDilation_exp_comp_rpow_eq_tsum hφ ha hq)

/-- Power-series moment representation for $\|f\|_{A^2(w)}^2$ when $f(z) = \exp(\varphi(z))$ has
real Taylor coefficients $(a_m)_{m \in \mathbb{N}}$. -/
theorem weightedBergmanNorm_exp_comp_two_sq {w : ℝ → ℝ} (hw : IsBergmanWeight w)
    {φ : ℂ → ℂ} {a : ℕ → ℝ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (ha : ∀ m : ℕ, diskTaylorCoeff φ m = (a m : ℂ))
    (hf : MemWeightedBergman 2 w (fun u ↦ Complex.exp (φ u))) :
    weightedBergmanNorm 2 w (fun u ↦ Complex.exp (φ u)) ^ 2 =
      ∑' n : ℕ, (∑' k : ℕ, expSeriesCoeff a n k) ^ 2 * bergmanMoment w (2 * n) := by
  simpa only [mul_one, Real.sqrt_one, div_one, radialDilation_one, Real.rpow_two, one_pow,
    one_mul] using hw.weightedBergmanNorm_radialDilation_exp_comp_rpow hφ ha le_rfl
    (by simpa using hf)

end IsBergmanWeight

end ParsevalAndExpansions

end Papers.arxiv_2302_05522
