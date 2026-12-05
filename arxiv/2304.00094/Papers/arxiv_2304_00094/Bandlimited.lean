module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Kircheis, Daniel Potts, "Optimal
   density compensation factors for the reconstruction of the Fourier transform of bandlimited
   functions", arXiv:2304.00094, https://arxiv.org/abs/2304.00094. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00094.TrigPoly
public import Papers.arxiv_2304_00094.FourierKernel
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

import PaperLib.MeasureTheory.Integral.PeriodicCube
import TauCeti.Analysis.Fourier.Torus.Periodization
import TauCeti.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.PSeries

/-!
# Bandlimited Functions and Periodization Reconstruction

This module formalizes Section 3.1 and Remark 3.1 of Kircheis & Potts (`arXiv:2304.00094`) under
standard Lean axioms:

1. **De la Vallée Poussin kernel (`deLaValleePoussinSpec1D`, `deLaValleePoussinKernel`,
   `eq_convolution_deLaValleePoussin`)**: multivariate kernel whose Fourier transform equals `1` on
   `halfOpenFreqCube d M`, yielding `f x = ∫ y, f y * (deLaValleePoussinKernel M (x - y) : ℂ)`.
2. **Periodization and exact reconstruction (`summable_norm_comp_zLatticeVec_of_bandlimited`,
   `periodizeBandlimited`, `mFourierCoeff_periodizeBandlimited`, `periodizeBandlimited_eq_trigPoly`,
   `reconstr_exact_bandlimited`, `tendsto_cocompact_zero_of_bandlimited`)**: Tonelli lattice
   summability, continuous `ℤ^d`-periodization on `UnitAddTorus (Fin d)`, exact trigonometric
   polynomial reconstruction from doubled-grid weights, and automatic `C₀` decay.
3. **Symmetric Dirichlet partial sums (`rectSymmPartialSum`, `remark31BoundaryVal`,
   `tendsto_rectSymmPartialSum_exp_Ico`, `tendsto_rectSymmPartialSum_CF_eq_nfftMatrix`)**:
   pointwise Dirichlet convergence on `[-M / 2, M / 2)^d` and `C * F = A`.
-/

@[expose] public section

open scoped ENNReal FourierTransform ComplexConjugate Matrix ZeroAtInfty

namespace Papers.arxiv_2304_00094

private lemma sinc_sq_le_one (u : ℝ) : Real.sinc u ^ 2 ≤ 1 := by
  have h := abs_le.mp (Real.abs_sinc_le_one u); nlinarith

/-! ### De la Vallée Poussin kernel and convolution reproducing identity -/

section DeLaValleePoussin

/-- One-dimensional de la Vallée Poussin frequency window `2 * tri(v / M) - tri(2 * v / M)`. -/
noncomputable def deLaValleePoussinSpec1D (M v : ℝ) : ℝ :=
  2 * triangularPulse1D M v - triangularPulse1D (M / 2) v

/-- Definitional formula for `deLaValleePoussinSpec1D`. -/
theorem deLaValleePoussinSpec1D_def (M v : ℝ) :
    deLaValleePoussinSpec1D M v = 2 * triangularPulse1D M v - triangularPulse1D (M / 2) v := rfl

/-- On `[-M / 2, M / 2]`, `deLaValleePoussinSpec1D M v` equals `1` (for `0 < M`). -/
theorem deLaValleePoussinSpec1D_eq_one {M v : ℝ} (hM : 0 < M) (hv : |v| ≤ M / 2) :
    deLaValleePoussinSpec1D M v = 1 := by
  have h1 : triangularPulse1D M v = 1 - |v| / M := by
    rw [triangularPulse1D_def, max_eq_left]; rw [sub_nonneg, div_le_one hM]; linarith
  have h2 : triangularPulse1D (M / 2) v = 1 - |v| / (M / 2) := by
    rw [triangularPulse1D_def, max_eq_left]; rw [sub_nonneg, div_le_one (half_pos hM)]; exact hv
  rw [deLaValleePoussinSpec1D_def, h1, h2]; field_simp [hM.ne']; ring

/-- `deLaValleePoussinSpec1D M` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_deLaValleePoussinSpec1D (M : ℝ) : Continuous (deLaValleePoussinSpec1D M) := by
  unfold deLaValleePoussinSpec1D; fun_prop

/-- One-dimensional de la Vallée Poussin spatial kernel
`2 * M * sinc(M * π * x) ^ 2 - (M / 2) * sinc((M / 2) * π * x) ^ 2`. -/
noncomputable def deLaValleePoussinKernel1D (M x : ℝ) : ℝ :=
  2 * M * Real.sinc (M * Real.pi * x) ^ 2 - (M / 2) * Real.sinc ((M / 2) * Real.pi * x) ^ 2

/-- Definitional formula for `deLaValleePoussinKernel1D`. -/
theorem deLaValleePoussinKernel1D_def (M x : ℝ) :
    deLaValleePoussinKernel1D M x =
      2 * M * Real.sinc (M * Real.pi * x) ^ 2 - (M / 2) * Real.sinc ((M / 2) * Real.pi * x) ^ 2 :=
  rfl

/-- `deLaValleePoussinKernel1D M` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_deLaValleePoussinKernel1D (M : ℝ) :
    Continuous (deLaValleePoussinKernel1D M) := by
  unfold deLaValleePoussinKernel1D; fun_prop

/-- For `0 < M`, `deLaValleePoussinKernel1D M` is integrable on `ℝ`. -/
theorem integrable_deLaValleePoussinKernel1D {M : ℝ} (hM : 0 < M) :
    MeasureTheory.Integrable (deLaValleePoussinKernel1D M) := by
  rw [show deLaValleePoussinKernel1D M =
      (fun x : ℝ ↦ 2 * (M * Real.sinc (M * Real.pi * x) ^ 2)) -
        (fun x : ℝ ↦ (M / 2) * Real.sinc ((M / 2) * Real.pi * x) ^ 2) from
    funext fun x ↦ by simp only [Pi.sub_apply, deLaValleePoussinKernel1D_def]; ring]
  exact ((integrable_sinc_sq hM).const_mul M |>.const_mul 2).sub
    ((integrable_sinc_sq (half_pos hM)).const_mul (M / 2))

/-- Fourier transform of `deLaValleePoussinKernel1D M` equals `deLaValleePoussinSpec1D M` for
`0 < M`. -/
theorem fourier_deLaValleePoussinKernel1D {M : ℝ} (hM : 0 < M) (v : ℝ) :
    𝓕 (fun x : ℝ ↦ (deLaValleePoussinKernel1D M x : ℂ)) v =
      (deLaValleePoussinSpec1D M v : ℂ) := by
  let f1 : ℝ → ℂ := fun x ↦ ((M * Real.sinc (M * Real.pi * x) ^ 2 : ℝ) : ℂ)
  let f2 : ℝ → ℂ := fun x ↦ (((M / 2) * Real.sinc ((M / 2) * Real.pi * x) ^ 2 : ℝ) : ℂ)
  have hf1 : MeasureTheory.Integrable f1 := ((integrable_sinc_sq hM).const_mul M).ofReal
  have hf2 : MeasureTheory.Integrable f2 :=
    ((integrable_sinc_sq (half_pos hM)).const_mul (M / 2)).ofReal
  have hsplit : (fun x : ℝ ↦ (deLaValleePoussinKernel1D M x : ℂ)) =
      (fun x ↦ (2 : ℂ) * f1 x) - f2 := funext fun x ↦ by
    simp only [Pi.sub_apply, deLaValleePoussinKernel1D_def, f1, f2]; push_cast; ring
  rw [hsplit, Real.fourier_eq]
  have hint1 := (Real.fourierIntegral_convergent_iff v).2 hf1
  have hint2 := (Real.fourierIntegral_convergent_iff v).2 hf2
  have hsub : (fun x : ℝ ↦ 𝐞 (-inner ℝ x v) • (((fun x ↦ (2 : ℂ) * f1 x) - f2) x)) =
      fun x : ℝ ↦ (2 : ℂ) * (𝐞 (-inner ℝ x v) • f1 x) - 𝐞 (-inner ℝ x v) • f2 x :=
    funext fun x ↦ by simp only [Pi.sub_apply, smul_sub, Circle.smul_def, smul_eq_mul]; ring
  rw [hsub, MeasureTheory.integral_sub (hint1.const_mul (2 : ℂ)) hint2,
    MeasureTheory.integral_const_mul, ← Real.fourier_eq, ← Real.fourier_eq,
    fourier_sinc_sq hM v, fourier_sinc_sq (half_pos hM) v, deLaValleePoussinSpec1D_def]
  push_cast; ring

/-- Multivariate de la Vallée Poussin kernel on `EuclideanSpace ℝ (Fin d)` defined as the
coordinatewise product of `deLaValleePoussinKernel1D M`. -/
noncomputable def deLaValleePoussinKernel {d : ℕ} (M : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, deLaValleePoussinKernel1D M (x i)

/-- Definitional formula for `deLaValleePoussinKernel`. -/
theorem deLaValleePoussinKernel_def {d : ℕ} (M : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    deLaValleePoussinKernel M x = ∏ i : Fin d, deLaValleePoussinKernel1D M (x i) := rfl

/-- `deLaValleePoussinKernel M` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem continuous_deLaValleePoussinKernel {d : ℕ} (M : ℝ) :
    Continuous (deLaValleePoussinKernel (d := d) M) := by
  unfold deLaValleePoussinKernel; fun_prop

private lemma deLaValleePoussinKernel_coe_eq_prod {d : ℕ} (M : ℝ) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ (deLaValleePoussinKernel M x : ℂ)) =
      fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, (deLaValleePoussinKernel1D M (x i) : ℂ) :=
  funext fun x ↦ by rw [deLaValleePoussinKernel_def, Complex.ofReal_prod]

/-- For `0 < M`, `(x ↦ (deLaValleePoussinKernel M x : ℂ))` is integrable on
`EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_deLaValleePoussinKernel {d : ℕ} {M : ℝ} (hM : 0 < M) :
    MeasureTheory.Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (deLaValleePoussinKernel M x : ℂ)) := by
  rw [deLaValleePoussinKernel_coe_eq_prod]
  exact integrable_prod_euclidean _ fun _ ↦ (integrable_deLaValleePoussinKernel1D hM).ofReal

/-- Fourier transform of `deLaValleePoussinKernel M` equals the coordinatewise product of
`deLaValleePoussinSpec1D M`. -/
theorem fourier_deLaValleePoussinKernel {d : ℕ} {M : ℝ} (hM : 0 < M)
    (v : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ (deLaValleePoussinKernel M x : ℂ)) v =
      ∏ i : Fin d, (deLaValleePoussinSpec1D M (v i) : ℂ) := by
  rw [deLaValleePoussinKernel_coe_eq_prod]
  simpa using (fourierIntegral_prod_euclidean
    (fun (_ : Fin d) (t : ℝ) ↦ (deLaValleePoussinKernel1D M t : ℂ)) v).trans
    (Finset.prod_congr rfl fun i _ ↦ fourier_deLaValleePoussinKernel1D hM (v i))

/-- On `halfOpenFreqCube d M`, the Fourier transform of `deLaValleePoussinKernel M` equals `1`. -/
theorem fourier_deLaValleePoussinKernel_eq_one {d M : ℕ} (hM : 0 < M)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ halfOpenFreqCube d M) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ (deLaValleePoussinKernel M x : ℂ)) v = 1 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [fourier_deLaValleePoussinKernel hM_pos v]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hvi := mem_halfOpenFreqCube_iff.mp hv i
  rw [deLaValleePoussinSpec1D_eq_one hM_pos (abs_le.mpr ⟨by linarith, by linarith⟩),
    Complex.ofReal_one]

/-- Reproducing convolution identity: every continuous, integrable function whose Fourier transform
vanishes outside `halfOpenFreqCube d M` equals its convolution with `deLaValleePoussinKernel M`. -/
theorem eq_convolution_deLaValleePoussin {d M : ℕ} (hM : 0 < M)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf_cont : Continuous f)
    (hf_int : MeasureTheory.Integrable f)
    (hf_supp : ∀ v, v ∉ halfOpenFreqCube d M → 𝓕 f v = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    f x = ∫ y, f y * (deLaValleePoussinKernel M (x - y) : ℂ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let K : EuclideanSpace ℝ (Fin d) → ℂ := fun z ↦ (deLaValleePoussinKernel M z : ℂ)
  have hK_cont : Continuous K := by fun_prop
  have hK_int : MeasureTheory.Integrable K := integrable_deLaValleePoussinKernel hM_pos
  have hK_bd : ∀ z : EuclideanSpace ℝ (Fin d), ‖K z‖ ≤ (3 * (M : ℝ)) ^ d := fun z ↦ by
    simp only [K, Complex.norm_real, Real.norm_eq_abs, deLaValleePoussinKernel_def, Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_).trans_eq
      (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    have h1 : |2 * (M : ℝ) * Real.sinc ((M : ℝ) * Real.pi * z i) ^ 2| ≤ 2 * (M : ℝ) := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (sinc_sq_le_one _)
    have h2 : |((M : ℝ) / 2) * Real.sinc (((M : ℝ) / 2) * Real.pi * z i) ^ 2| ≤ (M : ℝ) / 2 := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (sinc_sq_le_one _)
    have htri := abs_sub (2 * (M : ℝ) * Real.sinc ((M : ℝ) * Real.pi * z i) ^ 2)
      (((M : ℝ) / 2) * Real.sinc (((M : ℝ) / 2) * Real.pi * z i) ^ 2)
    rw [← deLaValleePoussinKernel1D_def] at htri; linarith
  let g : EuclideanSpace ℝ (Fin d) → ℂ := fun z ↦ ∫ y, f y * K (z - y)
  have hg_cont : Continuous g := MeasureTheory.continuous_of_dominated
    (bound := fun y ↦ (3 * (M : ℝ)) ^ d * ‖f y‖)
    (fun z ↦ (hf_cont.mul (hK_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (fun z ↦ Filter.Eventually.of_forall fun y ↦ by
      rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hK_bd (z - y)) (norm_nonneg _))
    (hf_int.norm.const_mul _) (Filter.Eventually.of_forall fun y ↦ by fun_prop)
  have hprod_int : MeasureTheory.Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ f p.2 * K (p.1 - p.2)) := by
    change MeasureTheory.Integrable
      (Function.uncurry fun x y : EuclideanSpace ℝ (Fin d) ↦ f y * K (x - y))
      (MeasureTheory.volume.prod MeasureTheory.volume)
    rw [MeasureTheory.integrable_prod_iff' (by fun_prop : Continuous
      (Function.uncurry fun x y : EuclideanSpace ℝ (Fin d) ↦ f y * K (x - y))).aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun y ↦ (hK_int.comp_sub_right y).const_mul (f y), ?_⟩
    dsimp only [Function.uncurry]
    rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ ∫ z, ‖f y * K (z - y)‖) =
        fun y ↦ ‖f y‖ * ∫ u, ‖K u‖ from funext fun y ↦ by
      simp_rw [norm_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_sub_right_eq_self (fun u ↦ ‖K u‖) y]]
    exact hf_int.norm.mul_const _
  have hg_int : MeasureTheory.Integrable g := hprod_int.integral_prod_left
  have hfour_eq : 𝓕 g = 𝓕 f := by
    ext v; rw [Real.fourier_eq']
    have hprod_v : MeasureTheory.Integrable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          Complex.exp (↑(-2 * Real.pi * inner ℝ p.1 v) * Complex.I) • (f p.2 * K (p.1 - p.2))) :=
      hprod_int.mono ((Complex.continuous_exp.comp (by fun_prop)).smul
        (hf_cont.comp continuous_snd |>.mul
          (hK_cont.comp (continuous_fst.sub continuous_snd)))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ by
          rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦
      (MeasureTheory.integral_smul _ _).symm), MeasureTheory.integral_integral_swap hprod_v]
    have hinner : ∀ y : EuclideanSpace ℝ (Fin d),
        (∫ z : EuclideanSpace ℝ (Fin d),
          Complex.exp (↑(-2 * Real.pi * inner ℝ z v) * Complex.I) • (f y * K (z - y))) =
        (Complex.exp (↑(-2 * Real.pi * inner ℝ y v) * Complex.I) • f y) * 𝓕 K v := by
      intro y; rw [← MeasureTheory.integral_add_right_eq_self _ y]
      have hrew : (fun u : EuclideanSpace ℝ (Fin d) ↦
          Complex.exp (↑(-2 * Real.pi * inner ℝ (u + y) v) * Complex.I) • (f y * K (u + y - y))) =
          fun u : EuclideanSpace ℝ (Fin d) ↦
            (Complex.exp (↑(-2 * Real.pi * inner ℝ y v) * Complex.I) • f y) *
              (Complex.exp (↑(-2 * Real.pi * inner ℝ u v) * Complex.I) • K u) := funext fun u ↦ by
        rw [add_sub_cancel_right, inner_add_left]
        simp only [smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
          Complex.ofReal_ofNat]
        rw [show ((-2 * Real.pi * (inner ℝ u v + inner ℝ y v) : ℂ) * Complex.I) =
          ((-2 * Real.pi * inner ℝ y v : ℂ) * Complex.I) +
          ((-2 * Real.pi * inner ℝ u v : ℂ) * Complex.I) by ring, Complex.exp_add]; ring
      rw [hrew, MeasureTheory.integral_const_mul, ← Real.fourier_eq']
    simp_rw [hinner, MeasureTheory.integral_mul_const, ← Real.fourier_eq']
    by_cases hv : v ∈ halfOpenFreqCube d M
    · rw [fourier_deLaValleePoussinKernel_eq_one hM hv, mul_one]
    · rw [hf_supp v hv, zero_mul]
  have hsub_zero : f - g = 0 := by
    refine Continuous.eq_zero_of_fourier_eq_zero (hf_cont.sub hg_cont) (hf_int.sub hg_int) ?_
    ext v; simp only [Pi.zero_apply]
    rw [Real.fourier_eq]; simp_rw [Pi.sub_apply, smul_sub]
    rw [MeasureTheory.integral_sub ((Real.fourierIntegral_convergent_iff v).2 hf_int)
      ((Real.fourierIntegral_convergent_iff v).2 hg_int), ← Real.fourier_eq, ← Real.fourier_eq,
      hfour_eq, sub_self]
  exact sub_eq_zero.mp (congrFun hsub_zero x)

end DeLaValleePoussin

/-! ### Absolute summability of periodization, Fourier coefficients, and exact reconstruction -/

section PeriodizationAndReconstruction

private noncomputable def fejerBallMajorant1D (c : ℝ) (n : ℤ) : ℝ :=
  if |n| ≤ 2 then 1 else (c * ((|n| - 2 : ℤ) : ℝ))⁻¹ ^ 2

private lemma fejerBallMajorant1D_nonneg (c : ℝ) (n : ℤ) : 0 ≤ fejerBallMajorant1D c n := by
  unfold fejerBallMajorant1D; split_ifs <;> positivity

private lemma summable_fejerBallMajorant1D {c : ℝ} (hc : 0 < c) :
    Summable (fejerBallMajorant1D c) := by
  have hp : Summable (fun m : ℕ ↦ 1 / (m : ℝ) ^ 2) := Real.summable_one_div_nat_pow.mpr one_lt_two
  have hnat : Summable (fun k : ℕ ↦ fejerBallMajorant1D c k) := by
    rw [← summable_nat_add_iff 3]
    refine ((hp.comp_injective Nat.succ_injective).mul_left (c⁻¹ ^ 2)).congr fun k ↦ ?_
    dsimp only [fejerBallMajorant1D]
    have hk3 : ((k + 3 : ℕ) : ℤ) = (k : ℤ) + 3 := rfl
    rw [hk3, abs_of_nonneg (by omega : (0 : ℤ) ≤ (k : ℤ) + 3)]
    split_ifs with h
    · exfalso; omega
    · rw [show ((k : ℤ) + 3 - 2 : ℤ) = ((k + 1 : ℕ) : ℤ) by omega]
      have hcast : (((k + 1 : ℕ) : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast]; simp only [Function.comp_apply, Nat.cast_succ]; field_simp
  exact summable_int_iff_summable_nat_and_neg.mpr
    ⟨hnat, hnat.congr fun k ↦ by simp [fejerBallMajorant1D]⟩

private lemma sinc_sq_add_le_fejerBallMajorant1D {c : ℝ} (hc : 0 < c)
    {w δ : ℝ} (hδ : |δ| ≤ 1) (m : ℤ) :
    Real.sinc (c * (w + (m : ℝ) + δ)) ^ 2 ≤ fejerBallMajorant1D c (m + ⌊w⌋) := by
  set n : ℤ := m + ⌊w⌋
  rw [fejerBallMajorant1D]; split_ifs with hn
  · exact sinc_sq_le_one _
  · set θ : ℝ := Int.fract w
    have hθδ : |θ + δ| ≤ 2 := abs_le.mpr ⟨by linarith [Int.fract_nonneg w, (abs_le.mp hδ).1],
      by linarith [Int.fract_lt_one w, (abs_le.mp hδ).2]⟩
    have hsub_pos : (0 : ℝ) < ((|n| - 2 : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (0 : ℤ) < |n| - 2)
    have hdist : ((|n| - 2 : ℤ) : ℝ) ≤ |w + (m : ℝ) + δ| := by
      rw [show w + (m : ℝ) + δ = (n : ℝ) + (θ + δ) by
        rw [← Int.floor_add_fract w]; simp only [n, θ, Int.cast_add]; ring]
      have h1 := abs_sub_abs_le_abs_add (n : ℝ) (θ + δ)
      have h2 : ((|n| : ℤ) : ℝ) = |(n : ℝ)| := by simp
      push_cast; linarith
    rw [Real.sinc_of_ne_zero (mul_ne_zero hc.ne' (abs_pos.mp (lt_of_lt_of_le hsub_pos hdist))),
      div_pow, div_eq_mul_inv]
    have hden_le : (c * ((|n| - 2 : ℤ) : ℝ)) ^ 2 ≤ (c * (w + (m : ℝ) + δ)) ^ 2 := by
      rw [← sq_abs (c * (w + (m : ℝ) + δ)), abs_mul, abs_of_pos hc]
      exact pow_le_pow_left₀
        (mul_nonneg hc.le hsub_pos.le) (mul_le_mul_of_nonneg_left hdist hc.le) 2
    have hsin_sq : Real.sin (c * (w + (m : ℝ) + δ)) ^ 2 ≤ 1 := by
      have h := abs_le.mp (Real.abs_sin_le_one (c * (w + (m : ℝ) + δ))); nlinarith
    exact ((mul_le_of_le_one_left (by positivity) hsin_sq).trans
      (inv_anti₀ (pow_pos (mul_pos hc hsub_pos) 2) hden_le)).trans_eq (inv_pow _ 2).symm

private noncomputable def deLaValleeBallMajorant1D (M : ℝ) (n : ℤ) : ℝ :=
  2 * M * fejerBallMajorant1D (M * Real.pi) n + (M / 2) * fejerBallMajorant1D ((M / 2) * Real.pi) n

private lemma deLaValleeBallMajorant1D_nonneg {M : ℝ} (hM : 0 < M) (n : ℤ) :
    0 ≤ deLaValleeBallMajorant1D M n :=
  add_nonneg (mul_nonneg (by positivity) (fejerBallMajorant1D_nonneg _ _))
    (mul_nonneg (by positivity) (fejerBallMajorant1D_nonneg _ _))

private lemma summable_deLaValleeBallMajorant1D {M : ℝ} (hM : 0 < M) :
    Summable (deLaValleeBallMajorant1D M) :=
  ((summable_fejerBallMajorant1D (mul_pos hM Real.pi_pos)).mul_left (2 * M)).add
    ((summable_fejerBallMajorant1D (mul_pos (half_pos hM) Real.pi_pos)).mul_left (M / 2))

private lemma abs_deLaValleePoussinKernel1D_add_le {M : ℝ} (hM : 0 < M)
    {w δ : ℝ} (hδ : |δ| ≤ 1) (m : ℤ) :
    |deLaValleePoussinKernel1D M (w + (m : ℝ) + δ)| ≤ deLaValleeBallMajorant1D M (m + ⌊w⌋) := by
  rw [deLaValleePoussinKernel1D_def, deLaValleeBallMajorant1D]
  have ha1 : |2 * M * Real.sinc (M * Real.pi * (w + (m : ℝ) + δ)) ^ 2| ≤
      2 * M * fejerBallMajorant1D (M * Real.pi) (m + ⌊w⌋) := by
    rw [abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left
      (sinc_sq_add_le_fejerBallMajorant1D (mul_pos hM Real.pi_pos) hδ m) (by positivity)
  have ha2 : |(M / 2) * Real.sinc ((M / 2) * Real.pi * (w + (m : ℝ) + δ)) ^ 2| ≤
      (M / 2) * fejerBallMajorant1D ((M / 2) * Real.pi) (m + ⌊w⌋) := by
    rw [abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left
      (sinc_sq_add_le_fejerBallMajorant1D (mul_pos (half_pos hM) Real.pi_pos) hδ m) (by positivity)
  exact (abs_sub _ _).trans (add_le_add ha1 ha2)

private lemma abs_deLaValleePoussinKernel_add_le {d : ℕ} {M : ℝ} (hM : 0 < M)
    (z : EuclideanSpace ℝ (Fin d)) (r : Fin d → ℤ) :
    |deLaValleePoussinKernel M (z + MeasureTheory.zLatticeVec r)| ≤
      ∏ i : Fin d, deLaValleeBallMajorant1D M (r i + ⌊z i⌋) := by
  rw [deLaValleePoussinKernel_def, Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
  rw [show (z + MeasureTheory.zLatticeVec r) i = z i + (r i : ℝ) + 0 by simp]
  exact abs_deLaValleePoussinKernel1D_add_le hM (by norm_num) (r i)

private lemma summable_pi_int_prod_nonneg {g : ℤ → ℝ} (hg_nn : ∀ n, 0 ≤ g n) (hg_sum : Summable g) :
    ∀ d : ℕ, Summable fun r : Fin d → ℤ ↦ ∏ i : Fin d, g (r i)
  | 0 => Summable.of_finite
  | d + 1 => by
    let e : (Fin (d + 1) → ℤ) ≃ ℤ × (Fin d → ℤ) :=
      ⟨fun r ↦ (r 0, fun j ↦ r (Fin.succ j)), fun p ↦ Fin.cases p.1 p.2,
        fun r ↦ funext (Fin.cases rfl fun _ ↦ rfl), fun ⟨_, _⟩ ↦ rfl⟩
    rw [← e.symm.summable_iff]
    exact (summable_mul_of_summable_norm
      (hg_sum.congr fun n ↦ (Real.norm_of_nonneg (hg_nn n)).symm)
      ((summable_pi_int_prod_nonneg hg_nn hg_sum d).congr fun q ↦
        (Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ hg_nn (q j))).symm)).congr
      fun ⟨a, r⟩ ↦ by simp only [Fin.prod_univ_succ]; rfl

private lemma summable_abs_deLaValleePoussinKernel_add {d : ℕ} {M : ℝ} (hM : 0 < M)
    (z : EuclideanSpace ℝ (Fin d)) :
    Summable fun r : Fin d → ℤ ↦ |deLaValleePoussinKernel M (z + MeasureTheory.zLatticeVec r)| :=
  ((Equiv.addRight (fun i ↦ ⌊z i⌋)).summable_iff.mpr (summable_pi_int_prod_nonneg
    (deLaValleeBallMajorant1D_nonneg hM) (summable_deLaValleeBallMajorant1D hM) d)).of_nonneg_of_le
    (fun _ ↦ abs_nonneg _) (abs_deLaValleePoussinKernel_add_le hM z)

private noncomputable def deLaValleePoussinPeriodized {d : ℕ} (M : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑' r : Fin d → ℤ, deLaValleePoussinKernel M (z + MeasureTheory.zLatticeVec r)

private lemma tsum_abs_deLaValleePoussinKernel_le {d : ℕ} {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : EuclideanSpace ℝ (Fin d),
      (∑' r : Fin d → ℤ, |deLaValleePoussinKernel M (z + MeasureTheory.zLatticeVec r)|) ≤ C := by
  let g := deLaValleeBallMajorant1D M
  have hg_sum : Summable (fun n : Fin d → ℤ ↦ ∏ i : Fin d, g (n i)) := summable_pi_int_prod_nonneg
    (deLaValleeBallMajorant1D_nonneg hM) (summable_deLaValleeBallMajorant1D hM) d
  refine ⟨∑' n : Fin d → ℤ, ∏ i : Fin d, g (n i),
    tsum_nonneg fun n ↦ Finset.prod_nonneg fun i _ ↦ deLaValleeBallMajorant1D_nonneg hM (n i),
    fun z ↦ ?_⟩
  let σ : (Fin d → ℤ) ≃ (Fin d → ℤ) := Equiv.addRight (fun i ↦ ⌊z i⌋)
  exact (Summable.tsum_le_tsum (abs_deLaValleePoussinKernel_add_le hM z)
    (summable_abs_deLaValleePoussinKernel_add hM z)
    (σ.summable_iff.mpr hg_sum)).trans_eq (σ.tsum_eq fun n ↦ ∏ i : Fin d, g (n i))

private lemma continuous_deLaValleePoussinPeriodized {d : ℕ} {M : ℝ} (hM : 0 < M) :
    Continuous (deLaValleePoussinPeriodized (d := d) M) := by
  rw [continuous_iff_continuousAt]; intro z₀
  let σ : (Fin d → ℤ) ≃ (Fin d → ℤ) := Equiv.addRight (fun i ↦ ⌊z₀ i⌋)
  have hu_sum : Summable (fun r : Fin d → ℤ ↦ ∏ i : Fin d, deLaValleeBallMajorant1D M (σ r i)) :=
    σ.summable_iff.mpr (summable_pi_int_prod_nonneg
      (deLaValleeBallMajorant1D_nonneg hM) (summable_deLaValleeBallMajorant1D hM) d)
  have hcont_on : ContinuousOn (deLaValleePoussinPeriodized (d := d) M)
      (Metric.closedBall z₀ 1) := by
    refine continuousOn_tsum (fun r ↦ ((continuous_deLaValleePoussinKernel M).comp
      (continuous_id.add continuous_const)).continuousOn) hu_sum fun r z hz ↦ ?_
    rw [Real.norm_eq_abs, deLaValleePoussinKernel_def, Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
    have hcoord : (z + MeasureTheory.zLatticeVec r) i = z₀ i + (r i : ℝ) + (z i - z₀ i) := by
      simp only [PiLp.add_apply, MeasureTheory.zLatticeVec_apply]; ring
    have hδ : |z i - z₀ i| ≤ 1 := by
      simpa [Real.dist_eq] using
        (PiLp.norm_apply_le (z - z₀) i).trans (mem_closedBall_iff_norm.mp hz)
    rw [hcoord]; exact abs_deLaValleePoussinKernel1D_add_le hM hδ (r i)
  exact hcont_on.continuousAt (Metric.closedBall_mem_nhds z₀ zero_lt_one)

private lemma lintegral_tsum_bandlimited_ne_top {d M : ℕ} (hM : 0 < M)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf_cont : Continuous f)
    (hf_int : MeasureTheory.Integrable f) (x : EuclideanSpace ℝ (Fin d)) :
    (∑' r : Fin d → ℤ, ∫⁻ y : EuclideanSpace ℝ (Fin d),
      ‖f y * (deLaValleePoussinKernel (M : ℝ)
        (x - y + MeasureTheory.zLatticeVec r) : ℂ)‖ₑ) ≠ ⊤ := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  obtain ⟨C, _, hC_bd⟩ := tsum_abs_deLaValleePoussinKernel_le (d := d) hM_pos
  have hmeas : ∀ r : Fin d → ℤ, AEMeasurable
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        ‖f y * (deLaValleePoussinKernel (M : ℝ) (x - y + MeasureTheory.zLatticeVec r) : ℂ)‖ₑ)
      MeasureTheory.volume := fun r ↦
    (hf_cont.mul (Complex.continuous_ofReal.comp ((continuous_deLaValleePoussinKernel (M : ℝ)).comp
      ((continuous_const.sub continuous_id).add continuous_const)))).aestronglyMeasurable.eNorm
  rw [← MeasureTheory.lintegral_tsum hmeas]
  have hpoint : ∀ y : EuclideanSpace ℝ (Fin d),
      (∑' r : Fin d → ℤ,
        ‖f y * (deLaValleePoussinKernel (M : ℝ) (x - y + MeasureTheory.zLatticeVec r) : ℂ)‖ₑ) ≤
      ‖f y‖ₑ * ENNReal.ofReal C := fun y ↦ by
    simp_rw [fun r : Fin d → ℤ ↦ show
        ‖f y * (deLaValleePoussinKernel (M : ℝ) (x - y + MeasureTheory.zLatticeVec r) : ℂ)‖ₑ =
        ‖f y‖ₑ * ENNReal.ofReal
          |deLaValleePoussinKernel (M : ℝ) (x - y + MeasureTheory.zLatticeVec r)| by
      rw [eNorm_mul, ← Real.eNorm_eq_ofReal_abs]; congr 1; simp [eNorm_eq_nnNorm],
      ENNReal.tsum_mul_left]
    refine mul_le_mul' le_rfl ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _)
      (summable_abs_deLaValleePoussinKernel_add hM_pos (x - y))]
    exact ENNReal.ofReal_le_ofReal (hC_bd (x - y))
  exact (lt_of_le_of_lt ((MeasureTheory.lintegral_mono hpoint).trans_eq
    (MeasureTheory.lintegral_mul_const' (ENNReal.ofReal C) (fun y ↦ ‖f y‖ₑ) ENNReal.ofReal_ne_top))
    (ENNReal.mul_lt_top hf_int.hasFiniteIntegral ENNReal.ofReal_lt_top)).ne

/-- Lattice translates `r ↦ ‖f (x + r)‖` of a continuous, integrable bandlimited function are
summable over `ℤ^d`. -/
theorem summable_norm_comp_zLatticeVec_of_bandlimited {d M : ℕ} (hM : 0 < M)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf_cont : Continuous f)
    (hf_int : MeasureTheory.Integrable f) (hf_supp : ∀ v, v ∉ halfOpenFreqCube d M → 𝓕 f v = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    Summable fun r : Fin d → ℤ ↦ ‖f (x + WithLp.toLp 2 (fun i ↦ (r i : ℝ)))‖ := by
  have hle : (∑' r : Fin d → ℤ, (‖f (x + MeasureTheory.zLatticeVec r)‖₊ : ℝ≥0∞)) ≤
      ∑' r : Fin d → ℤ, ∫⁻ y : EuclideanSpace ℝ (Fin d),
        ‖f y * (deLaValleePoussinKernel (M : ℝ) (x - y + MeasureTheory.zLatticeVec r) : ℂ)‖ₑ := by
    refine tsum_le_tsum fun r ↦ ?_
    rw [eq_convolution_deLaValleePoussin hM hf_cont hf_int hf_supp
      (x + MeasureTheory.zLatticeVec r)]
    have hxy : ∀ y : EuclideanSpace ℝ (Fin d),
        x + MeasureTheory.zLatticeVec r - y = x - y + MeasureTheory.zLatticeVec r :=
      fun y ↦ by abel
    simp_rw [hxy]
    exact MeasureTheory.eNorm_integral_le_lintegral_eNorm _
  exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp
    (lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr
      (lintegral_tsum_bandlimited_ne_top hM hf_cont hf_int x))).ne)

/-- Lattice translates `r ↦ f (x + r)` of a continuous, integrable bandlimited function are
summable over `ℤ^d`. -/
theorem summable_comp_zLatticeVec_of_bandlimited {d M : ℕ} (hM : 0 < M)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf_cont : Continuous f)
    (hf_int : MeasureTheory.Integrable f) (hf_supp : ∀ v, v ∉ halfOpenFreqCube d M → 𝓕 f v = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    Summable fun r : Fin d → ℤ ↦ f (x + WithLp.toLp 2 (fun i ↦ (r i : ℝ))) :=
  (summable_norm_comp_zLatticeVec_of_bandlimited hM hf_cont hf_int hf_supp x).of_norm

/-- Unbundled `ℤ^d`-periodization `x ↦ ∑' r : Fin d → ℤ, f (x + r)`. -/
noncomputable def periodizeBandlimitedFun {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑' r : Fin d → ℤ, f (x + WithLp.toLp 2 (fun i ↦ (r i : ℝ)))

/-- Definitional formula for `periodizeBandlimitedFun`. -/
theorem periodizeBandlimitedFun_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    periodizeBandlimitedFun f x = ∑' r : Fin d → ℤ, f (x + WithLp.toLp 2 (fun i ↦ (r i : ℝ))) := rfl

/-- `periodizeBandlimitedFun f` is `ℤ^d`-periodic for every `f`. -/
theorem isZPeriodic_periodizeBandlimitedFun {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) :
    periodizeBandlimitedFun f (x + WithLp.toLp 2 (fun i ↦ (k i : ℝ))) =
      periodizeBandlimitedFun f x := by
  simp only [periodizeBandlimitedFun_def]
  have hshift : (fun r : Fin d → ℤ ↦
      f (x + WithLp.toLp 2 (fun i ↦ (k i : ℝ)) + WithLp.toLp 2 (fun i ↦ (r i : ℝ)))) =
      fun r : Fin d → ℤ ↦ f (x + WithLp.toLp 2 (fun i ↦ ((k + r) i : ℝ))) := by
    funext r; congr 1; apply PiLp.ext; intro i
    simp only [PiLp.add_apply, Pi.add_apply, Int.cast_add, add_assoc]
  rw [hshift]
  exact (Equiv.addLeft k).tsum_eq (fun r : Fin d → ℤ ↦ f (x + WithLp.toLp 2 (fun i ↦ (r i : ℝ))))

/-- Continuity of `periodizeBandlimitedFun f` for continuous, integrable bandlimited `f`. -/
theorem continuous_periodizeBandlimitedFun {d M : ℕ} (hM : 0 < M)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf_cont : Continuous f)
    (hf_int : MeasureTheory.Integrable f) (hf_supp : ∀ v, v ∉ halfOpenFreqCube d M → 𝓕 f v = 0) :
    Continuous (periodizeBandlimitedFun f) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  obtain ⟨C, _, hC_bd⟩ := tsum_abs_deLaValleePoussinKernel_le (d := d) hM_pos
  have hKper_cont : Continuous (deLaValleePoussinPeriodized (d := d) M) :=
    continuous_deLaValleePoussinPeriodized hM_pos
  have heq_int : ∀ x : EuclideanSpace ℝ (Fin d), periodizeBandlimitedFun f x =
      ∫ y : EuclideanSpace ℝ (Fin d), f y * (deLaValleePoussinPeriodized (M : ℝ) (x - y) : ℂ) := by
    intro x; rw [periodizeBandlimitedFun_def]
    have hconv : ∀ r : Fin d → ℤ,
        f (x + WithLp.toLp 2 (fun i ↦ (r i : ℝ))) = ∫ y : EuclideanSpace ℝ (Fin d),
          f y * (deLaValleePoussinKernel (M : ℝ) (x - y + MeasureTheory.zLatticeVec r) : ℂ) := by
      intro r
      have hz : WithLp.toLp 2 (fun i ↦ (r i : ℝ)) = MeasureTheory.zLatticeVec r := rfl
      rw [hz, eq_convolution_deLaValleePoussin hM hf_cont hf_int hf_supp
        (x + MeasureTheory.zLatticeVec r)]
      have hxy : ∀ y : EuclideanSpace ℝ (Fin d),
          x + MeasureTheory.zLatticeVec r - y = x - y + MeasureTheory.zLatticeVec r :=
        fun y ↦ by abel
      simp_rw [hxy]
    rw [tsum_congr hconv]
    have hmeas : ∀ r : Fin d → ℤ, MeasureTheory.AEStronglyMeasurable
        (fun y : EuclideanSpace ℝ (Fin d) ↦
          f y * (deLaValleePoussinKernel (M : ℝ) (x - y + MeasureTheory.zLatticeVec r) : ℂ))
        MeasureTheory.volume := fun r ↦
      (hf_cont.mul (Complex.continuous_ofReal.comp
        ((continuous_deLaValleePoussinKernel (M : ℝ)).comp
          ((continuous_const.sub continuous_id).add continuous_const)))).aestronglyMeasurable
    rw [← MeasureTheory.integral_tsum hmeas (lintegral_tsum_bandlimited_ne_top hM hf_cont hf_int x)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hsum_k : Summable (fun r : Fin d → ℤ ↦
        (deLaValleePoussinKernel (M : ℝ) (x - y + MeasureTheory.zLatticeVec r) : ℂ)) :=
      Summable.of_norm_bounded (summable_abs_deLaValleePoussinKernel_add hM_pos (x - y))
        fun r ↦ by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hsum_k.tsum_mul_left (f y), deLaValleePoussinPeriodized,
      ← Complex.ofReal_tsum fun r : Fin d → ℤ ↦
        deLaValleePoussinKernel (M : ℝ) (x - y + MeasureTheory.zLatticeVec r)]
  have hper_fun : periodizeBandlimitedFun f = fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ y : EuclideanSpace ℝ (Fin d),
        f y * (deLaValleePoussinPeriodized (M : ℝ) (x - y) : ℂ) := funext heq_int
  rw [hper_fun]
  refine MeasureTheory.continuous_of_dominated (bound := fun y ↦ C * ‖f y‖)
    (fun x ↦ (hf_cont.mul (Complex.continuous_ofReal.comp
      (hKper_cont.comp (continuous_const.sub continuous_id)))).aestronglyMeasurable)
    (fun x ↦ Filter.Eventually.of_forall fun y ↦ ?_)
    (hf_int.norm.const_mul C) (Filter.Eventually.of_forall fun y ↦ by fun_prop)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hsum_norm : Summable (fun r : Fin d → ℤ ↦
      ‖deLaValleePoussinKernel (M : ℝ) (x - y + MeasureTheory.zLatticeVec r)‖) :=
    summable_abs_deLaValleePoussinKernel_add hM_pos (x - y)
  have h1 : |deLaValleePoussinPeriodized (M : ℝ) (x - y)| ≤ ∑' r : Fin d → ℤ,
      |deLaValleePoussinKernel (M : ℝ) (x - y + MeasureTheory.zLatticeVec r)| :=
    norm_tsum_le_tsum_norm hsum_norm
  exact h1.trans (hC_bd (x - y))

/-- Bundled continuous `ℤ^d`-periodization of `f` on `UnitAddTorus (Fin d)`. -/
noncomputable def periodizeBandlimited {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    C(UnitAddTorus (Fin d), ℂ) :=
  @dite C(UnitAddTorus (Fin d), ℂ) (Continuous (periodizeBandlimitedFun f))
    (Classical.propDecidable _)
    (fun hcont ↦
      let h := TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq (d := Fin d)
        (G := fun x ↦ periodizeBandlimitedFun f ((EuclideanSpace.equiv (Fin d) ℝ).symm x))
        (hcont.comp (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous)
        fun m x ↦ by
          have hx : (EuclideanSpace.equiv (Fin d) ℝ).symm (x + fun i ↦ (m i : ℝ)) =
              (EuclideanSpace.equiv (Fin d) ℝ).symm x + WithLp.toLp 2 (fun i ↦ (m i : ℝ)) := by
            ext i; simp
          change periodizeBandlimitedFun f
            ((EuclideanSpace.equiv (Fin d) ℝ).symm (x + fun i ↦ (m i : ℝ))) =
            periodizeBandlimitedFun f ((EuclideanSpace.equiv (Fin d) ℝ).symm x)
          exact hx ▸ isZPeriodic_periodizeBandlimitedFun f
            ((EuclideanSpace.equiv (Fin d) ℝ).symm x) m
      ⟨Classical.choose h, (Classical.choose_spec h).1⟩)
    (fun _ ↦ 0)

/-- Evaluation of `periodizeBandlimited f` on `toTorus x` when `periodizeBandlimitedFun f` is
continuous. -/
theorem periodizeBandlimited_apply_toTorus_of_continuous {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hcont : Continuous (periodizeBandlimitedFun f))
    (x : EuclideanSpace ℝ (Fin d)) :
    periodizeBandlimited f (toTorus x) = periodizeBandlimitedFun f x := by
  rw [periodizeBandlimited, dite_eq_left hcont]
  have h : ∃ g : UnitAddTorus (Fin d) → ℂ, Continuous g ∧
      ∀ x : Fin d → ℝ, g (fun i ↦ (x i : UnitAddCircle)) =
        periodizeBandlimitedFun f ((EuclideanSpace.equiv (Fin d) ℝ).symm x) :=
    TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq (d := Fin d)
      (G := fun x ↦ periodizeBandlimitedFun f ((EuclideanSpace.equiv (Fin d) ℝ).symm x))
      (hcont.comp (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous)
      fun m x ↦ by
        have hx : (EuclideanSpace.equiv (Fin d) ℝ).symm (x + fun i ↦ (m i : ℝ)) =
            (EuclideanSpace.equiv (Fin d) ℝ).symm x + WithLp.toLp 2 (fun i ↦ (m i : ℝ)) := by
          ext i; simp
        change periodizeBandlimitedFun f
          ((EuclideanSpace.equiv (Fin d) ℝ).symm (x + fun i ↦ (m i : ℝ))) =
          periodizeBandlimitedFun f ((EuclideanSpace.equiv (Fin d) ℝ).symm x)
        exact hx ▸ isZPeriodic_periodizeBandlimitedFun f
          ((EuclideanSpace.equiv (Fin d) ℝ).symm x) m
  exact (Classical.choose_spec h).2 (fun i ↦ x i)

/-- Evaluation of `periodizeBandlimited f` on `toTorus x` coincides with
`periodizeBandlimitedFun f x` for continuous, integrable bandlimited functions. -/
theorem periodizeBandlimited_apply_toTorus {d M : ℕ} (hM : 0 < M)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf_cont : Continuous f)
    (hf_int : MeasureTheory.Integrable f) (hf_supp : ∀ v, v ∉ halfOpenFreqCube d M → 𝓕 f v = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    periodizeBandlimited f (toTorus x) = periodizeBandlimitedFun f x :=
  periodizeBandlimited_apply_toTorus_of_continuous
    (continuous_periodizeBandlimitedFun hM hf_cont hf_int hf_supp) x

private lemma fourierExp_add_zLatticeVec {d : ℕ} (k r : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fourierExp k (x + MeasureTheory.zLatticeVec r) = fourierExp k x := by
  rw [fourierExp_def, fourierExp_def,
    ← mul_one (Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (x i : ℂ))),
    ← Complex.exp_int_mul_two_pi_mul_I (∑ i : Fin d, k i * r i), ← Complex.exp_add]
  congr 1
  have hsum : (2 * Real.pi * Complex.I *
      ∑ i : Fin d, (k i : ℂ) * ((x + MeasureTheory.zLatticeVec r) i : ℂ)) =
      (2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (x i : ℂ)) +
      ∑ i : Fin d, (2 * Real.pi * Complex.I * (k i : ℂ) * (r i : ℂ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.add_apply, MeasureTheory.zLatticeVec_apply, Complex.ofReal_add,
      Complex.ofReal_intCast]
    ring
  rw [hsum]; congr 1
  rw [Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast; ring

private lemma unitCubeIoc_ae_eq_unitCube (d : ℕ) :
    ({x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1}) =ᵐ[MeasureTheory.volume]
      MeasureTheory.unitCubeIcc d := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1}
  have hsub : S ⊆ MeasureTheory.unitCubeIcc d := fun _ hx i ↦ Set.Ioc_subset_Icc_self (hx i)
  have hmeas : MeasurableSet S := by
    have heq : S = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
        (Set.univ.pi fun _ : Fin d ↦ Set.Ioc (0 : ℝ) 1) := by ext x; simp [S]
    rw [heq]
    exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).preimage
      (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable
  have hvol : MeasureTheory.volume S = 1 := by
    have he := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))
    have hpre : ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm) ⁻¹'
        (Set.univ.pi fun _ : Fin d ↦ Set.Ioc (0 : ℝ) 1) = S := by ext x; simp [S]
    rw [← hpre, he.measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).nullMeasurableSet,
      MeasureTheory.volume_pi_pi]; simp
  rw [MeasureTheory.ae_eq_set]
  exact ⟨by rw [Set.sdiff_eq_empty.mpr hsub, MeasureTheory.measure_empty], by
    rw [MeasureTheory.measure_sdiff hsub hmeas.nullMeasurableSet (by simp [hvol]),
      MeasureTheory.volume_unitCubeIcc, hvol, tsub_self]⟩

/-- Torus Fourier coefficients of `periodizeBandlimited f` coincide with samples of `𝓕 f` on
`ℤ^d`: `c_k(\tilde f) = \hat f(k)` (`\eqref{eq:fourier_coeffs_ftilde}`). -/
theorem mFourierCoeff_periodizeBandlimited {d M : ℕ} (hM : 0 < M)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf_cont : Continuous f)
    (hf_int : MeasureTheory.Integrable f) (hf_supp : ∀ v, v ∉ halfOpenFreqCube d M → 𝓕 f v = 0)
    (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (periodizeBandlimited f) k =
      𝓕 f (WithLp.toLp 2 (fun i ↦ (k i : ℝ))) := by
  let Φ : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ fourierExp (-k) x * f x
  have hcont_exp : Continuous (fourierExp (-k)) := by
    rw [show fourierExp (-k) = _ from funext (fourierExp_def (-k))]; fun_prop
  have hΦ_int : MeasureTheory.Integrable Φ :=
    hf_int.norm.mono' (hcont_exp.mul hf_cont).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by rw [norm_mul, norm_fourierExp, one_mul])
  have hfour : 𝓕 f (WithLp.toLp 2 (fun i ↦ (k i : ℝ))) = ∫ x, Φ x := by
    rw [Real.fourier_eq']
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hexp : Complex.exp
        (↑(-2 * Real.pi * inner ℝ x (WithLp.toLp 2 fun i ↦ (k i : ℝ))) * Complex.I) =
        fourierExp (-k) x := by
      rw [fourierExp_eq_exp_inner (-k) x, PiLp.inner_apply, PiLp.inner_apply]
      simp only [Pi.neg_apply, Int.cast_neg, RCLike.inner_apply, conj_trivial, Complex.ofReal_sum,
        Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_intCast, Complex.ofReal_ofNat]
      congr 1; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [smul_eq_mul, hexp]
  rw [hfour, (MeasureTheory.isAddFundamentalDomain_unitCubeIco d).integral_eq_tsum'' Φ hΦ_int,
    ← (MeasureTheory.zLatticeEquiv d).tsum_eq
      (f := fun g : MeasureTheory.zLattice d ↦ ∫ x in MeasureTheory.unitCubeIco d, Φ (g +ᵥ x))]
  have hterm : ∀ r : Fin d → ℤ,
      (∫ x in MeasureTheory.unitCubeIco d,
        Φ ((MeasureTheory.zLatticeEquiv d r : MeasureTheory.zLattice d) +ᵥ x)) =
      ∫ x in MeasureTheory.unitCubeIco d,
        fourierExp (-k) x * f (x + MeasureTheory.zLatticeVec r) := fun r ↦
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      change Φ ((MeasureTheory.zLatticeVec r) + x) = _
      rw [add_comm (MeasureTheory.zLatticeVec r) x]; simp only [Φ, fourierExp_add_zLatticeVec])
  simp_rw [hterm]
  have hmeas : ∀ r : Fin d → ℤ, MeasureTheory.AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ fourierExp (-k) x * f (x + MeasureTheory.zLatticeVec r))
      (MeasureTheory.volume.restrict (MeasureTheory.unitCubeIco d)) := fun r ↦
    (hcont_exp.mul (hf_cont.comp (continuous_id.add continuous_const))).aestronglyMeasurable
  have hne_top : (∑' r : Fin d → ℤ, ∫⁻ x in MeasureTheory.unitCubeIco d,
      ‖fourierExp (-k) x * f (x + MeasureTheory.zLatticeVec r)‖ₑ) ≠ ⊤ := by
    have heq_norm : ∀ r : Fin d → ℤ,
        (∫⁻ x in MeasureTheory.unitCubeIco d,
          ‖fourierExp (-k) x * f (x + MeasureTheory.zLatticeVec r)‖ₑ) =
        ∫⁻ x in MeasureTheory.unitCubeIco d,
          ‖f ((MeasureTheory.zLatticeEquiv d r : MeasureTheory.zLattice d) +ᵥ x)‖ₑ := fun r ↦
      MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        dsimp only
        have h1 : ‖fourierExp (-k) x‖ₑ = 1 := by rw [← eNorm_norm, norm_fourierExp, eNorm_one]
        rw [eNorm_mul, h1, one_mul]; congr 1; congr 1
        exact add_comm x (MeasureTheory.zLatticeVec r))
    simp_rw [heq_norm]
    rw [(MeasureTheory.zLatticeEquiv d).tsum_eq
        (f := fun g : MeasureTheory.zLattice d ↦
          ∫⁻ x in MeasureTheory.unitCubeIco d, ‖f (g +ᵥ x)‖ₑ),
      ← (MeasureTheory.isAddFundamentalDomain_unitCubeIco d).lintegral_eq_tsum'' fun x ↦ ‖f x‖ₑ]
    exact hf_int.hasFiniteIntegral.ne
  rw [← MeasureTheory.integral_tsum hmeas hne_top]
  have hinner : (∫ x in MeasureTheory.unitCubeIco d,
      ∑' r : Fin d → ℤ, fourierExp (-k) x * f (x + MeasureTheory.zLatticeVec r)) =
      ∫ x in MeasureTheory.unitCubeIco d,
        fourierExp (-k) x * periodizeBandlimited f (toTorus x) :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only
      have hsum : Summable fun r : Fin d → ℤ ↦ f (x + MeasureTheory.zLatticeVec r) :=
        summable_comp_zLatticeVec_of_bandlimited hM hf_cont hf_int hf_supp x
      rw [hsum.tsum_mul_left (fourierExp (-k) x)]
      change fourierExp (-k) x * periodizeBandlimitedFun f x =
        fourierExp (-k) x * periodizeBandlimited f (toTorus x)
      rw [periodizeBandlimited_apply_toTorus hM hf_cont hf_int hf_supp x])
  rw [hinner, MeasureTheory.setIntegral_congr_set (MeasureTheory.unitCubeIco_ae_eq_unitCubeIcc d),
    ← MeasureTheory.setIntegral_congr_set (unitCubeIoc_ae_eq_unitCube d),
    UnitAddTorus.mFourierCoeff_eq_integral (periodizeBandlimited f) k (fun _ ↦ 0)]
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have he := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))
  let S : Set (Fin d → ℝ) := {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) (0 + 1)}
  rw [← he.setIntegral_preimage_emb e.measurableEmbedding _ S,
    show e ⁻¹' S = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} by
      ext x; simp [S, e]]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [show (fun i : Fin d ↦ ((e x i : ℝ) : UnitAddCircle)) = toTorus x from rfl,
    ← fourierExp_eq_mFourier, smul_eq_mul]

/-- When `M` is even and `0 < M`, the periodization `periodizeBandlimited f (toTorus x)` is a
trigonometric polynomial of degree `M` (`\eqref{eq:periodization_f}`). -/
theorem periodizeBandlimited_eq_trigPoly {d M : ℕ} (hM : 0 < M) (hM_even : Even M)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf_cont : Continuous f)
    (hf_int : MeasureTheory.Integrable f) (hf_supp : ∀ v, v ∉ halfOpenFreqCube d M → 𝓕 f v = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    periodizeBandlimited f (toTorus x) =
      trigPoly d M (fun k ↦ 𝓕 f (WithLp.toLp 2 (fun i ↦ (k i : ℝ)))) x := by
  let g := periodizeBandlimited f
  have hsupp_g : ∀ k : Fin d → ℤ, k ∉ multiIndexBox d M →
      UnitAddTorus.mFourierCoeff g k = 0 := fun k hk ↦ by
    rw [mFourierCoeff_periodizeBandlimited hM hf_cont hf_int hf_supp k]
    exact hf_supp _ ((zLatticeVec_mem_halfOpenFreqCube_iff hM_even k).not.mpr hk)
  have hseries := (UnitAddTorus.hasSum_mFourier_series_apply_of_summable
    (summable_of_ne_finset_zero (s := multiIndexBox d M) hsupp_g) (toTorus x)).tsum_eq
  rw [← hseries, tsum_eq_sum (s := multiIndexBox d M) fun k hk ↦ by simp [hsupp_g k hk],
    trigPoly_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [smul_eq_mul, mFourierCoeff_periodizeBandlimited hM hf_cont hf_int hf_supp k,
      fourierExp_eq_mFourier]

/-- Exact reconstruction of Fourier coefficients of a bandlimited function from its periodization
samples and doubled-grid density compensation weights (`\eqref{eq:reconstr_exact_bandlim}`). -/
theorem reconstr_exact_bandlimited {d M N : ℕ} (hM : 0 < M) (hM_even : Even M)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {w : Fin N → ℂ} (hw : IsDoubleExactWeights M x w)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf_cont : Continuous f)
    (hf_int : MeasureTheory.Integrable f) (hf_supp : ∀ v, v ∉ halfOpenFreqCube d M → 𝓕 f v = 0)
    (k : Fin d → ℤ) (hk : k ∈ multiIndexBox d M) :
    𝓕 f (WithLp.toLp 2 (fun i ↦ (k i : ℝ))) =
      ∑ j : Fin N, w j * periodizeBandlimited f (toTorus (x j)) * fourierExp (-k) (x j) := by
  rw [exact_trig_poly hw (fun m ↦ 𝓕 f (WithLp.toLp 2 (fun i ↦ (m i : ℝ)))) k hk]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [periodizeBandlimited_eq_trigPoly hM hM_even hf_cont hf_int hf_supp (x j)]

/-- Exact reconstruction of Fourier coefficients stated for
`f : C₀(EuclideanSpace ℝ (Fin d), ℂ)`. -/
theorem reconstr_exact_bandlimited_c0 {d M N : ℕ} (hM : 0 < M) (hM_even : Even M)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {w : Fin N → ℂ} (hw : IsDoubleExactWeights M x w)
    (f : C₀(EuclideanSpace ℝ (Fin d), ℂ)) (hf_int : MeasureTheory.Integrable f)
    (hf_supp : ∀ v, v ∉ halfOpenFreqCube d M → 𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ) v = 0)
    (k : Fin d → ℤ) (hk : k ∈ multiIndexBox d M) :
    𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ) (WithLp.toLp 2 (fun i ↦ (k i : ℝ))) =
      ∑ j : Fin N, w j * periodizeBandlimited f (toTorus (x j)) * fourierExp (-k) (x j) :=
  reconstr_exact_bandlimited hM hM_even hw f.continuous hf_int hf_supp k hk

/-- Matrix-vector form of exact bandlimited Fourier coefficient reconstruction:
`\hat{\mathbf{f}} = \mathbf{A}^* \mathbf{W} \tilde{\mathbf{f}}`. -/
theorem reconstr_exact_bandlimited_mulVec {d M N : ℕ} (hM : 0 < M) (hM_even : Even M)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {w : Fin N → ℂ} (hw : IsDoubleExactWeights M x w)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf_cont : Continuous f)
    (hf_int : MeasureTheory.Integrable f) (hf_supp : ∀ v, v ∉ halfOpenFreqCube d M → 𝓕 f v = 0) :
    (fun k : {k : Fin d → ℤ // k ∈ multiIndexBox d M} ↦
      𝓕 f (WithLp.toLp 2 (fun i ↦ (k.1 i : ℝ)))) =
      ((nfftMatrix d M N x)ᴴ * Matrix.diagonal w) *ᵥ
        (fun j ↦ periodizeBandlimited f (toTorus (x j))) := by
  rw [exact_trig_poly_mulVec hw (fun m ↦ 𝓕 f (WithLp.toLp 2 (fun i ↦ (m i : ℝ))))]
  congr 1; ext j
  exact (periodizeBandlimited_eq_trigPoly hM hM_even hf_cont hf_int hf_supp (x j)).symm

/-- Matrix-vector identity `\tilde{\mathbf{f}} = \mathbf{A} \hat{\mathbf{f}}` relating node
samples of the periodization to the nonequispaced Fourier matrix `A`. -/
theorem periodize_nodes_mulVec {d M N : ℕ} (hM : 0 < M) (hM_even : Even M)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf_cont : Continuous f) (hf_int : MeasureTheory.Integrable f)
    (hf_supp : ∀ v, v ∉ halfOpenFreqCube d M → 𝓕 f v = 0) :
    (fun j : Fin N ↦ periodizeBandlimited f (toTorus (x j))) =
      (nfftMatrix d M N x) *ᵥ
        (fun k : {k : Fin d → ℤ // k ∈ multiIndexBox d M} ↦
          𝓕 f (WithLp.toLp 2 (fun i ↦ (k.1 i : ℝ)))) := by
  ext j
  rw [periodizeBandlimited_eq_trigPoly hM hM_even hf_cont hf_int hf_supp (x j), trigPoly_def,
    Matrix.mulVec, dotProduct, ← Finset.sum_coe_sort (multiIndexBox d M)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [nfftMatrix_apply, mul_comm]

/-- Every continuous, integrable bandlimited function automatically vanishes at infinity
(`f ∈ C₀(ℝ^d)`), via Fourier inversion and the Riemann–Lebesgue lemma. -/
theorem tendsto_cocompact_zero_of_bandlimited {d M : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf_cont : Continuous f)
    (hf_int : MeasureTheory.Integrable f)
    (hf_supp : ∀ v, v ∉ halfOpenFreqCube d M → 𝓕 f v = 0) :
    Filter.Tendsto f (Filter.cocompact (EuclideanSpace ℝ (Fin d))) (nhds 0) := by
  have hF_cont : Continuous (𝓕 f) := by
    rw [show 𝓕 f = fun w ↦ ∫ x, 𝐞 (-inner ℝ x w) • f x from funext (Real.fourier_eq f)]
    refine MeasureTheory.continuous_of_dominated (bound := fun x ↦ ‖f x‖)
      (fun v ↦ (Real.fourierIntegral_convergent_iff v).2 hf_int |>.aestronglyMeasurable)
      (fun v ↦ Filter.Eventually.of_forall fun x ↦ by simp) hf_int.norm
      (Filter.Eventually.of_forall fun x ↦ by fun_prop)
  have hF_supp : HasCompactSupport (𝓕 f) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d * ((M : ℝ) / 2)))
      fun v hv ↦ ?_
    have hv_cube : v ∈ halfOpenFreqCube d M :=
      by_contra fun hnot ↦ (Function.mem_support.mp hv) (hf_supp v hnot)
    rw [mem_closedBall_zero_iff]
    have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt d * ((M : ℝ) / 2)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc
        ∑ i : Fin d, ‖v i‖ ^ 2 ≤ ∑ _i : Fin d, ((M : ℝ) / 2) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by
            have hvi := mem_halfOpenFreqCube_iff.mp hv_cube i
            rw [Real.norm_eq_abs, sq_abs]; exact sq_le_sq' (by linarith) (by linarith)
        _ = (Real.sqrt d * ((M : ℝ) / 2)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hinv : 𝓕⁻ (𝓕 f) = f :=
    hf_cont.fourierInv_fourier_eq hf_int (hF_cont.integrable_of_hasCompactSupport hF_supp)
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ v : EuclideanSpace ℝ (Fin d), 𝐞 (inner ℝ v x) • 𝓕 f v) = f := by
    ext x; rw [← Real.fourierInv_eq (𝓕 f) x, hinv]
  simpa [Function.comp_def, heq] using (tendsto_integral_exp_inner_smul_cocompact (𝓕 f)).comp
    (Homeomorph.neg (EuclideanSpace ℝ (Fin d))).toCocompactMap.cocompact_tendsto'

/-- Bundles a continuous, integrable bandlimited function as an element of
`C₀(EuclideanSpace ℝ (Fin d), ℂ)`. -/
noncomputable def bandlimitedToC0 {d M : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf_cont : Continuous f) (hf_int : MeasureTheory.Integrable f)
    (hf_supp : ∀ v, v ∉ halfOpenFreqCube d M → 𝓕 f v = 0) :
    C₀(EuclideanSpace ℝ (Fin d), ℂ) where
  toFun := f; continuous_toFun := hf_cont
  zero_at_infty' := tendsto_cocompact_zero_of_bandlimited hf_cont hf_int hf_supp

end PeriodizationAndReconstruction

/-! ### Remark 3.1: Symmetric Dirichlet partial sums -/

section Remark31

/-- Rectangular symmetric partial sum `∑_{ℓ ∈ ∏_i [-L_i, L_i]} g ℓ` over `ℤ^d`. -/
noncomputable def rectSymmPartialSum {d : ℕ} (L : Fin d → ℕ) (g : (Fin d → ℤ) → ℂ) : ℂ :=
  ∑ ℓ ∈ Fintype.piFinset (fun i : Fin d ↦ Finset.Icc (-(L i : ℤ)) (L i : ℤ)), g ℓ

/-- Definitional formula for `rectSymmPartialSum`. -/
theorem rectSymmPartialSum_def {d : ℕ} (L : Fin d → ℕ) (g : (Fin d → ℤ) → ℂ) :
    rectSymmPartialSum L g =
      ∑ ℓ ∈ Fintype.piFinset (fun i : Fin d ↦ Finset.Icc (-(L i : ℤ)) (L i : ℤ)), g ℓ := rfl

/-- One-dimensional pointwise limit of the symmetric Dirichlet partial sum on `[-M / 2, M / 2)`:
`cos(π * M * x)` at the left endpoint `t = -M / 2` and `exp(2 * π * i * t * x)` in the
interior `(-M / 2, M / 2)`. -/
noncomputable def remark31BoundaryVal (M : ℕ) (t x : ℝ) : ℂ :=
  if t = -(M : ℝ) / 2 then ((Real.cos (Real.pi * M * x) : ℝ) : ℂ)
  else Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ))

/-- Definitional formula for `remark31BoundaryVal`. -/
theorem remark31BoundaryVal_def (M : ℕ) (t x : ℝ) :
    remark31BoundaryVal M t x =
      if t = -(M : ℝ) / 2 then ((Real.cos (Real.pi * M * x) : ℝ) : ℂ)
      else Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ)) := rfl

private noncomputable def dirichletKernel1D (L : ℕ) (v : ℝ) : ℂ :=
  ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
    Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * (v : ℂ))

private lemma continuous_dirichletKernel1D (L : ℕ) : Continuous (dirichletKernel1D L) := by
  unfold dirichletKernel1D; fun_prop

private lemma two_mul_I_mul_sin_ofReal (θ : ℝ) :
    2 * Complex.I * (Real.sin θ : ℂ) =
      Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

private lemma contDiff_cexp_linear (a b : ℂ) :
    ContDiff ℝ 1 (fun v : ℝ ↦ Complex.exp (a * (v : ℂ) + b)) :=
  (Complex.contDiff_exp.restrict_scalars ℝ (𝕜' := ℂ)).comp
    (((contDiff_const (𝕜 := ℝ) (E := ℝ) (c := a)).mul Complex.ofRealCLM.contDiff).add
      (contDiff_const (𝕜 := ℝ) (E := ℝ) (c := b)))

private lemma dirichletKernel1D_periodic (L : ℕ) (v : ℝ) :
    dirichletKernel1D L (v + 1) = dirichletKernel1D L v := by
  simp only [dirichletKernel1D]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [show (2 * Real.pi * Complex.I * (ℓ : ℂ) * ((v + 1 : ℝ) : ℂ)) =
    (2 * Real.pi * Complex.I * (ℓ : ℂ) * (v : ℂ)) + (ℓ : ℤ) * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma dirichletKernel1D_one_sub (L : ℕ) (v : ℝ) :
    dirichletKernel1D L (1 - v) = dirichletKernel1D L v := by
  rw [show (1 - v : ℝ) = (-v) + 1 by ring, dirichletKernel1D_periodic]
  simp only [dirichletKernel1D]
  refine Finset.sum_nbij' (fun ℓ ↦ -ℓ) (fun ℓ ↦ -ℓ)
    (fun ℓ hℓ ↦ Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hℓ).2],
      by linarith [(Finset.mem_Icc.mp hℓ).1]⟩)
    (fun ℓ hℓ ↦ Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hℓ).2],
      by linarith [(Finset.mem_Icc.mp hℓ).1]⟩)
    (fun _ _ ↦ neg_neg _) (fun _ _ ↦ neg_neg _) fun _ _ ↦ by push_cast; ring_nf

private lemma integral_dirichletKernel1D_zero_one (L : ℕ) :
    (∫ v in (0 : ℝ)..1, dirichletKernel1D L v) = 1 := by
  have hint_eq : (∫ v in (0 : ℝ)..1, dirichletKernel1D L v) =
      ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        ∫ v in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * (v : ℂ)) :=
    intervalIntegral.integral_finsetSum fun ℓ _ ↦ (by fun_prop : Continuous fun v : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * (v : ℂ))).intervalIntegrable 0 1
  rw [hint_eq]
  have hterm : ∀ ℓ : ℤ,
      (∫ v in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * (v : ℂ))) =
      if ℓ = 0 then 1 else 0 := fun ℓ ↦ by
    split_ifs with hℓ
    · subst hℓ; simp
    · set c : ℂ := 2 * Real.pi * Complex.I * (ℓ : ℂ)
      have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hℓ)
      let F : ℝ → ℂ := fun v ↦ Complex.exp (c * (v : ℂ)) / c
      have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Complex.exp (c * (v : ℂ))) v :=
        fun v _ ↦ by simpa [F, mul_div_cancel_right₀ _ hc] using
          ((Complex.hasDerivAt_exp (c * (v : ℂ))).comp v
            (Complex.ofRealCLM.hasDerivAt.const_mul c)).div_const c
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop :
        Continuous fun v : ℝ ↦ Complex.exp (c * (v : ℂ))).intervalIntegrable 0 1)]
      simp only [F, Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      rw [show c = (ℓ : ℤ) * (2 * Real.pi * Complex.I) by dsimp [c]; ring,
        Complex.exp_int_mul_two_pi_mul_I, sub_self]
  simp_rw [hterm]; rw [Finset.sum_ite_eq']; simp

private lemma integral_dirichletKernel1D_zero_half (L : ℕ) :
    (∫ v in (0 : ℝ)..(1 / 2), dirichletKernel1D L v) = 1 / 2 := by
  have h1 := integral_dirichletKernel1D_zero_one L
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((continuous_dirichletKernel1D L).intervalIntegrable 0 (1 / 2))
    ((continuous_dirichletKernel1D L).intervalIntegrable (1 / 2) 1)] at h1
  have hcomp : (∫ v in (1 / 2 : ℝ)..1, dirichletKernel1D L v) =
      ∫ w in (0 : ℝ)..(1 / 2), dirichletKernel1D L w := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun v ↦ dirichletKernel1D L (1 - v)) (1 : ℝ) (a := (1 / 2 : ℝ)) (b := 1)
    simp only [sub_self, dirichletKernel1D_one_sub] at h
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring] at h; exact h
  rw [hcomp] at h1; exact eq_div_of_mul_eq two_ne_zero (by linear_combination h1)

private lemma dirichletKernel1D_eq_sin_div (L : ℕ) {v : ℝ} (hv : Real.sin (Real.pi * v) ≠ 0) :
    dirichletKernel1D L v =
      ((Real.sin ((2 * L + 1 : ℕ) * Real.pi * v) / Real.sin (Real.pi * v) : ℝ) : ℂ) := by
  have hsin_eq : (2 * Complex.I * (Real.sin (Real.pi * v) : ℂ)) =
      Complex.exp (Real.pi * Complex.I * (v : ℂ)) -
        Complex.exp (-Real.pi * Complex.I * (v : ℂ)) := by
    rw [two_mul_I_mul_sin_ofReal (Real.pi * v)]; congr 2 <;> push_cast <;> ring
  have hreindex : dirichletKernel1D L v = ∑ k ∈ Finset.range (2 * L + 1),
      Complex.exp (2 * Real.pi * Complex.I * (((k : ℤ) - (L : ℤ)) : ℂ) * (v : ℂ)) := by
    rw [dirichletKernel1D]
    refine Finset.sum_nbij' (fun ℓ ↦ (ℓ + (L : ℤ)).toNat) (fun k ↦ (k : ℤ) - (L : ℤ))
      (fun ℓ hℓ ↦ Finset.mem_range.mpr (by have h := Finset.mem_Icc.mp hℓ; omega))
      (fun k hk ↦ Finset.mem_Icc.mpr (by have h := Finset.mem_range.mp hk; omega))
      (fun ℓ hℓ ↦ by have h := Finset.mem_Icc.mp hℓ; omega) (fun _ _ ↦ by omega) fun ℓ hℓ ↦ by
        have h := Finset.mem_Icc.mp hℓ
        rw [Int.ofNat_toNat, max_eq_left (by omega)]; congr 2; push_cast; ring
  let g : ℕ → ℂ := fun k ↦
    Complex.exp (((2 * (k : ℤ) - 2 * (L : ℤ) - 1 : ℤ) : ℂ) * Real.pi * Complex.I * (v : ℂ))
  have hmul : (2 * Complex.I * (Real.sin (Real.pi * v) : ℂ)) * dirichletKernel1D L v =
      2 * Complex.I * (Real.sin ((2 * L + 1 : ℕ) * Real.pi * v) : ℂ) := by
    rw [hsin_eq, hreindex, Finset.mul_sum]
    have hstep : ∀ k ∈ Finset.range (2 * L + 1),
        (Complex.exp (Real.pi * Complex.I * (v : ℂ)) -
          Complex.exp (-Real.pi * Complex.I * (v : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * (((k : ℤ) - (L : ℤ)) : ℂ) * (v : ℂ)) =
        g (k + 1) - g k := fun k _ ↦ by
      dsimp only [g]; rw [sub_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 2 <;> push_cast <;> ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub g (2 * L + 1),
      two_mul_I_mul_sin_ofReal ((2 * L + 1 : ℕ) * Real.pi * v)]
    dsimp only [g]; congr 2 <;> push_cast <;> ring
  rw [Complex.ofReal_div]; refine (eq_div_iff (Complex.ofReal_ne_zero.mpr hv)).mpr ?_
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  calc
    (2 * Complex.I) * (dirichletKernel1D L v * (Real.sin (Real.pi * v) : ℂ))
        = (2 * Complex.I * (Real.sin (Real.pi * v) : ℂ)) * dirichletKernel1D L v := by ring
    _ = 2 * Complex.I * (Real.sin ((2 * L + 1 : ℕ) * Real.pi * v) : ℂ) := hmul

private lemma two_mul_le_sin_pi_mul_of_mem_Icc {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2) :
    2 * v ≤ Real.sin (Real.pi * v) := by
  have hsin := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hv0) (by nlinarith [Real.pi_pos, hv1])
  have hmul : 2 / Real.pi * (Real.pi * v) = 2 * v := by field_simp [Real.pi_pos.ne']
  linarith

private lemma tendsto_intervalIntegral_dirichletKernel_Icc_of_Ioo {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hb : b < 1) {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 1 ψ) :
    Filter.Tendsto (fun L : ℕ ↦ ∫ v in a..b, ψ v * dirichletKernel1D L v)
      Filter.atTop (nhds 0) := by
  let s : Set ℝ := Set.Ioo (a / 2) ((b + 1) / 2)
  have hsub : Set.Icc a b ⊆ s := fun v hv ↦ ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hsin_ne : ∀ v ∈ s, Real.sin (Real.pi * v) ≠ 0 := fun v hv ↦
    (Real.sin_pos_of_mem_Ioo ⟨mul_pos Real.pi_pos (by linarith [hv.1]),
      by nlinarith [Real.pi_pos, hv.2]⟩).ne'
  have hsin_cd : ContDiff ℝ 1 (fun v : ℝ ↦ Real.sin (Real.pi * v)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  let g : ℝ → ℂ := fun v ↦ (Real.sin (Real.pi * v))⁻¹ • ψ v
  have hg_cd : ContDiffOn ℝ 1 g s := (hsin_cd.contDiffOn.inv hsin_ne).smul hψ.contDiffOn
  have hg_deriv : ∀ v ∈ Set.uIcc a b, HasDerivAt g (deriv g v) v := fun v hv ↦ by
    rw [Set.uIcc_of_le hab] at hv
    exact ((hg_cd.contDiffAt (isOpen_Ioo.mem_nhds (hsub hv))).differentiableAt
      one_ne_zero).hasDerivAt
  have hg'_cont : ContinuousOn (deriv g) (Set.Icc a b) := fun v hv ↦
    (((hg_cd.contDiffAt (isOpen_Ioo.mem_nhds (hsub hv))).continuousAt_fderiv
      one_ne_zero).clm_apply continuousAt_const).continuousWithinAt
  obtain ⟨K, hK⟩ := (isCompact_Icc.image_of_continuousOn hg'_cont.norm).bddAbove
  have hK_nn : 0 ≤ max K 0 := le_max_right K 0
  have hK_bd : ∀ v ∈ Set.Icc a b, ‖deriv g v‖ ≤ max K 0 :=
    fun v hv ↦ (hK ⟨v, hv, rfl⟩).trans (le_max_left K 0)
  have hbound_tendsto : Filter.Tendsto
      (fun L : ℕ ↦ (‖g b‖ + ‖g a‖ + max K 0 * (b - a)) / ((2 * L + 1 : ℕ) * Real.pi))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.Tendsto.atTop_mul_const Real.pi_pos
      (tendsto_natCast_atTop_atTop.comp
        (Filter.tendsto_atTop_mono (fun L : ℕ ↦ show L ≤ 2 * L + 1 by omega) Filter.tendsto_id)))
  refine squeeze_zero_norm (fun L ↦ ?_) hbound_tendsto
  set c : ℝ := ((2 * L + 1 : ℕ) : ℝ) * Real.pi
  have hc_pos : 0 < c := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) Real.pi_pos
  let F : ℝ → ℂ := fun v ↦ ((-Real.cos (c * v) / c : ℝ) : ℂ)
  have hF_deriv : ∀ v ∈ Set.uIcc a b, HasDerivAt F ((Real.sin (c * v) : ℝ) : ℂ) v :=
    fun v _ ↦ by
      have hd := ((Real.hasDerivAt_cos (c * v)).comp v
        ((hasDerivAt_id' v).const_mul c)).neg.div_const c
      have hder : -(-Real.sin (c * v) * (c * 1)) / c = Real.sin (c * v) := by
        field_simp [hc_pos.ne']
      exact (hder ▸ hd).ofReal_comp
  have hcongr : (∫ v in a..b, ψ v * dirichletKernel1D L v) =
      ∫ v in a..b, g v * ((Real.sin (c * v) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [Set.uIcc_of_le hab] at hv; rw [dirichletKernel1D_eq_sin_div L (hsin_ne v (hsub hv))]
    dsimp only [g, c]; rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_div]; ring
  rw [hcongr, intervalIntegral.integral_mul_deriv_eq_deriv_mul hg_deriv hF_deriv
    (hg'_cont.intervalIntegrable_of_Icc hab)
    ((by fun_prop : Continuous fun v : ℝ ↦ ((Real.sin (c * v) : ℝ) : ℂ)).intervalIntegrable a b)]
  have hF_bd : ∀ v : ℝ, ‖F v‖ ≤ c⁻¹ := fun v ↦ by
    simp only [F, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv, abs_mul, abs_neg,
      abs_inv, abs_of_pos hc_pos]
    exact mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _)
  have hint_bd : ‖∫ v in a..b, deriv g v * F v‖ ≤ (max K 0 / c) * (b - a) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun v hv ↦ ?_).trans_eq
      (by rw [abs_of_nonneg (sub_nonneg.mpr hab)])
    rw [Set.uIoc_of_le hab] at hv; rw [norm_mul]
    exact (mul_le_mul (hK_bd v (Set.Ioc_subset_Icc_self hv)) (hF_bd v)
      (norm_nonneg _) hK_nn).trans_eq (by ring)
  have h1 : ‖g b * F b‖ ≤ ‖g b‖ / c := by
    rw [norm_mul, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (hF_bd b) (norm_nonneg (g b))
  have h2 : ‖g a * F a‖ ≤ ‖g a‖ / c := by
    rw [norm_mul, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (hF_bd a) (norm_nonneg (g a))
  refine ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2))
    hint_bd)).trans_eq ?_
  dsimp only [c]; ring

private lemma tendsto_intervalIntegral_dirichletKernel_zero_right {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) :
    Filter.Tendsto (fun L : ℕ ↦ ∫ v in (0 : ℝ)..c, φ v * dirichletKernel1D L v)
      Filter.atTop (nhds ((1 / 2 : ℂ) * φ 0)) := by
  let η : ℝ → ℂ := fun v ↦ φ v - φ 0
  have hη_cd : ContDiff ℝ 1 η := hφ.sub contDiff_const
  have hsplit : ∀ L : ℕ, (∫ v in (0 : ℝ)..c, φ v * dirichletKernel1D L v) =
      φ 0 * (∫ v in (0 : ℝ)..c, dirichletKernel1D L v) +
        (∫ v in (0 : ℝ)..c, η v * dirichletKernel1D L v) := fun L ↦ by
    have hi1 : IntervalIntegrable (fun v ↦ φ 0 * dirichletKernel1D L v) MeasureTheory.volume 0 c :=
      (continuous_const.mul (continuous_dirichletKernel1D L)).intervalIntegrable 0 c
    have hi2 : IntervalIntegrable (fun v ↦ η v * dirichletKernel1D L v) MeasureTheory.volume 0 c :=
      (hη_cd.continuous.mul (continuous_dirichletKernel1D L)).intervalIntegrable 0 c
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_congr fun v _ ↦ by dsimp only [η]; ring
  have hconst_tendsto : Filter.Tendsto
      (fun L : ℕ ↦ φ 0 * ∫ v in (0 : ℝ)..c, dirichletKernel1D L v)
      Filter.atTop (nhds ((1 / 2 : ℂ) * φ 0)) := by
    have hdir : Filter.Tendsto (fun L : ℕ ↦ (∫ v in (0 : ℝ)..c, dirichletKernel1D L v) - 1 / 2)
        Filter.atTop (nhds 0) := by
      rcases le_total c (1 / 2) with hle | hle
      · have heq : (fun L : ℕ ↦ (∫ v in (0 : ℝ)..c, dirichletKernel1D L v) - 1 / 2) =
            fun L : ℕ ↦ - ∫ v in c..(1 / 2), (1 : ℂ) * dirichletKernel1D L v := funext fun L ↦ by
          rw [← integral_dirichletKernel1D_zero_half L,
            ← intervalIntegral.integral_add_adjacent_intervals
              ((continuous_dirichletKernel1D L).intervalIntegrable 0 c)
              ((continuous_dirichletKernel1D L).intervalIntegrable c (1 / 2))]; simp
        rw [heq, ← neg_zero]
        exact (tendsto_intervalIntegral_dirichletKernel_Icc_of_Ioo
          hc0 hle (by norm_num) contDiff_const).neg
      · have heq : (fun L : ℕ ↦ (∫ v in (0 : ℝ)..c, dirichletKernel1D L v) - 1 / 2) =
            fun L : ℕ ↦ ∫ v in (1 / 2)..c, (1 : ℂ) * dirichletKernel1D L v := funext fun L ↦ by
          rw [← integral_dirichletKernel1D_zero_half L,
            ← intervalIntegral.integral_add_adjacent_intervals
              ((continuous_dirichletKernel1D L).intervalIntegrable 0 (1 / 2))
              ((continuous_dirichletKernel1D L).intervalIntegrable (1 / 2) c)]; simp
        rw [heq]
        exact tendsto_intervalIntegral_dirichletKernel_Icc_of_Ioo
          (by norm_num) hle hc1 contDiff_const
    simpa [mul_comm] using (by simpa using hdir.add_const (1 / 2 : ℂ) :
      Filter.Tendsto (fun L : ℕ ↦ ∫ v in (0 : ℝ)..c, dirichletKernel1D L v)
        Filter.atTop (nhds (1 / 2 : ℂ))).const_mul (φ 0)
  have hrem_tendsto : Filter.Tendsto (fun L : ℕ ↦ ∫ v in (0 : ℝ)..c, η v * dirichletKernel1D L v)
      Filter.atTop (nhds 0) := by
    have hη'_cont : Continuous (deriv η) :=
      (hη_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
    obtain ⟨K, hK⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := c)).image hη'_cont.norm).bddAbove
    have hK_nn : 0 ≤ max K 0 := le_max_right K 0
    have hη_lip : ∀ v ∈ Set.Icc (0 : ℝ) c, ‖η v‖ ≤ max K 0 * v := fun v hv ↦ by
      simpa [η, Real.norm_of_nonneg hv.1] using
        (convex_Icc (0 : ℝ) c).norm_image_sub_le_of_norm_deriv_le
          (fun t _ ↦ hη_cd.differentiable one_ne_zero t)
          (fun t ht ↦ (hK ⟨t, ht, rfl⟩).trans (le_max_left K 0)) (Set.left_mem_Icc.mpr hc0.le) hv
    rw [Metric.tendsto_nhds]; intro ε hε
    let δ : ℝ := min (c / 2) (min (1 / 2) (ε / (2 * (max K 0 + 1))))
    have hδ_pos : 0 < δ := lt_min (half_pos hc0) (lt_min (by norm_num) (by positivity))
    have hδ_c : δ < c := (min_le_left _ _).trans_lt (half_lt_self hc0)
    have hδ_half : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_eps : max K 0 * δ / 2 < ε / 2 := by
      have h1 : max K 0 * δ ≤ max K 0 * (ε / (2 * (max K 0 + 1))) :=
        mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hK_nn
      have h2 : max K 0 * (ε / (2 * (max K 0 + 1))) < 1 * (ε / 2) := by
        rw [show max K 0 * (ε / (2 * (max K 0 + 1))) = (max K 0 / (max K 0 + 1)) * (ε / 2) by
          field_simp]
        exact mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr (by linarith)) (half_pos hε)
      linarith
    have htail := Metric.tendsto_nhds.mp
      (tendsto_intervalIntegral_dirichletKernel_Icc_of_Ioo hδ_pos hδ_c.le hc1 hη_cd)
      (ε / 2) (half_pos hε)
    filter_upwards [htail] with L hL
    rw [dist_zero_right] at hL ⊢
    have hsplit_int : (∫ v in (0 : ℝ)..c, η v * dirichletKernel1D L v) =
        (∫ v in (0 : ℝ)..δ, η v * dirichletKernel1D L v) +
        (∫ v in δ..c, η v * dirichletKernel1D L v) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hη_cd.continuous.mul (continuous_dirichletKernel1D L)).intervalIntegrable 0 δ)
        ((hη_cd.continuous.mul (continuous_dirichletKernel1D L)).intervalIntegrable δ c)).symm
    rw [hsplit_int]
    have hhead : ‖∫ v in (0 : ℝ)..δ, η v * dirichletKernel1D L v‖ ≤ max K 0 / 2 * (δ - 0) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun v hv ↦ ?_).trans_eq
        (by rw [abs_of_nonneg (sub_nonneg.mpr hδ_pos.le)])
      rw [Set.uIoc_of_le hδ_pos.le] at hv
      have hv' := Set.Ioc_subset_Icc_self hv; have hv_pos : 0 < v := hv.1; rw [norm_mul]
      have hsin_pos : 0 < Real.sin (Real.pi * v) := Real.sin_pos_of_mem_Ioo
        ⟨mul_pos Real.pi_pos hv_pos, by nlinarith [Real.pi_pos, hv'.2, hδ_half]⟩
      rw [dirichletKernel1D_eq_sin_div L hsin_pos.ne', Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_of_pos hsin_pos]
      have hdir_le : |Real.sin ((2 * L + 1 : ℕ) * Real.pi * v)| / Real.sin (Real.pi * v) ≤
          1 / (2 * v) :=
        (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hsin_pos.le).trans
          (one_div_le_one_div_of_le (by positivity)
            (two_mul_le_sin_pi_mul_of_mem_Icc hv'.1 (hv'.2.trans hδ_half)))
      exact (mul_le_mul (hη_lip v ⟨hv'.1, hv'.2.trans hδ_c.le⟩) hdir_le (by positivity)
        (mul_nonneg hK_nn hv'.1)).trans_eq (by field_simp [hv_pos.ne'])
    exact (norm_add_le _ _).trans_lt ((add_lt_add (hhead.trans_lt (by linarith)) hL).trans_eq
      (add_halves ε))
  simpa [hsplit] using hconst_tendsto.add hrem_tendsto

private lemma tendsto_intervalIntegral_dirichletKernel_left_one {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) :
    Filter.Tendsto (fun L : ℕ ↦ ∫ v in c..1, φ v * dirichletKernel1D L v)
      Filter.atTop (nhds ((1 / 2 : ℂ) * φ 1)) := by
  have heq : (fun L : ℕ ↦ ∫ v in c..1, φ v * dirichletKernel1D L v) =
      fun L : ℕ ↦ ∫ w in (0 : ℝ)..(1 - c), φ (1 - w) * dirichletKernel1D L w := funext fun L ↦ by
    simpa [dirichletKernel1D_one_sub] using (intervalIntegral.integral_comp_sub_left
      (fun v ↦ φ (1 - v) * dirichletKernel1D L (1 - v)) (1 : ℝ) (a := c) (b := 1))
  rw [heq]
  simpa using tendsto_intervalIntegral_dirichletKernel_zero_right
    (sub_pos.mpr hc1) (sub_lt_self 1 hc0) (hφ.comp (contDiff_const.sub contDiff_id))

private lemma tendsto_intervalIntegral_dirichletKernel_zero_one {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ 1 φ) :
    Filter.Tendsto (fun L : ℕ ↦ ∫ v in (0 : ℝ)..1, φ v * dirichletKernel1D L v)
      Filter.atTop (nhds ((1 / 2 : ℂ) * (φ 0 + φ 1))) := by
  have heq : (fun L : ℕ ↦ ∫ v in (0 : ℝ)..1, φ v * dirichletKernel1D L v) =
      fun L : ℕ ↦ (∫ v in (0 : ℝ)..(1 / 2), φ v * dirichletKernel1D L v) +
        (∫ v in (1 / 2)..1, φ v * dirichletKernel1D L v) := funext fun L ↦
    (intervalIntegral.integral_add_adjacent_intervals
      ((hφ.continuous.mul (continuous_dirichletKernel1D L)).intervalIntegrable 0 (1 / 2))
      ((hφ.continuous.mul (continuous_dirichletKernel1D L)).intervalIntegrable (1 / 2) 1)).symm
  rw [heq, mul_add]
  exact (tendsto_intervalIntegral_dirichletKernel_zero_right (by norm_num) (by norm_num) hφ).add
    (tendsto_intervalIntegral_dirichletKernel_left_one (by norm_num) (by norm_num) hφ)

/-- One-dimensional symmetric Dirichlet partial sum convergence on `[-M / 2, M / 2)`:
`∑_{ℓ = -L}^L exp(2 * π * i * t * (ℓ / M)) * sinc(M * π * (x - ℓ / M))` converges to
`remark31BoundaryVal M t x`. -/
theorem tendsto_symmPartialSum_exp_Ico_1d {M : ℕ} (hM : 0 < M)
    {t : ℝ} (ht : t ∈ Set.Ico (-(M : ℝ) / 2) ((M : ℝ) / 2)) (x : ℝ) :
    Filter.Tendsto
      (fun L : ℕ ↦ ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((ℓ : ℝ) / (M : ℝ) : ℂ)) *
          (Real.sinc ((M : ℝ) * Real.pi * (x - (ℓ : ℝ) / (M : ℝ))) : ℂ))
      Filter.atTop (nhds (remark31BoundaryVal M t x)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_c : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hM_rc : ((M : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos.ne'
  let α : ℝ := (M : ℝ) * x; let τ : ℝ := t / (M : ℝ)
  have hterm : ∀ ℓ : ℤ,
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((ℓ : ℝ) / (M : ℝ) : ℂ)) *
        (Real.sinc ((M : ℝ) * Real.pi * (x - (ℓ : ℝ) / (M : ℝ))) : ℂ) =
      ∫ u in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (u : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * ((τ - u : ℝ) : ℂ)) := fun ℓ ↦ by
    have hsinc : ((Real.sinc ((M : ℝ) * Real.pi * (x - (ℓ : ℝ) / (M : ℝ))) : ℝ) : ℂ) =
        𝓕⁻ (Set.indicator (Set.Ico (-1 / 2 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℂ))) (α - (ℓ : ℝ)) := by
      rw [fourierInv_indicator_Ico_real zero_lt_one (α - (ℓ : ℝ)), one_mul, one_mul]
      congr 1; dsimp only [α]; field_simp [hM_pos.ne']
    rw [hsinc, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
    have hfun : (fun u : ℝ ↦
        Complex.exp (↑(-2 * Real.pi * u * -(α - (ℓ : ℝ))) * Complex.I) •
          Set.indicator (Set.Ico (-1 / 2 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℂ)) u) =
        Set.indicator (Set.Ico (-1 / 2 : ℝ) (1 / 2)) (fun u : ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * ((α - (ℓ : ℝ) : ℝ) : ℂ))) := by
      ext u; by_cases hu : u ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2)
      · simp only [Set.indicator_of_mem hu, smul_eq_mul, mul_one, Complex.ofReal_sub,
          Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_intCast]
        congr 1; ring
      · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, smul_zero]
    rw [hfun, MeasureTheory.integral_indicator measurableSet_Ico,
      MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [← Complex.exp_add, ← Complex.exp_add]; dsimp only [α, τ]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_natCast,
      Complex.ofReal_intCast]; congr 1; ring
  have hsum_eq : ∀ L : ℕ,
      (∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((ℓ : ℝ) / (M : ℝ) : ℂ)) *
          (Real.sinc ((M : ℝ) * Real.pi * (x - (ℓ : ℝ) / (M : ℝ))) : ℂ)) =
      (∫ v in (0 : ℝ)..(τ + 1 / 2),
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * ((τ - v : ℝ) : ℂ)) *
          dirichletKernel1D L v) +
      (∫ w in (τ + 1 / 2)..1,
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * ((τ + 1 - w : ℝ) : ℂ)) *
          dirichletKernel1D L w) := fun L ↦ by
    simp_rw [hterm]
    rw [← intervalIntegral.integral_finsetSum (s := Finset.Icc (-(L : ℤ)) (L : ℤ))
      (f := fun (ℓ : ℤ) (u : ℝ) ↦ Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (u : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * ((τ - u : ℝ) : ℂ)))
      fun ℓ _ ↦ (by fun_prop : Continuous fun u : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (u : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * ((τ - u : ℝ) : ℂ))).intervalIntegrable
        (-1 / 2) (1 / 2)]
    simp_rw [← Finset.mul_sum]
    have hdk : ∀ w : ℝ, (∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * (w : ℂ))) = dirichletKernel1D L w :=
      fun _ ↦ rfl
    simp_rw [hdk]
    have hcont : Continuous (fun u : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (u : ℂ)) * dirichletKernel1D L (τ - u)) :=
      (Complex.continuous_exp.comp (by fun_prop)).mul
        ((continuous_dirichletKernel1D L).comp (continuous_const.sub continuous_id))
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-1 / 2) τ) (hcont.intervalIntegrable τ (1 / 2))]
    congr 1
    · have h1 := intervalIntegral.integral_comp_sub_left
        (fun v ↦ Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * ((τ - v : ℝ) : ℂ)) *
          dirichletKernel1D L v) τ (a := (-1 / 2 : ℝ)) (b := τ)
      rw [show τ - τ = 0 by ring, show τ - (-1 / 2 : ℝ) = τ + 1 / 2 by ring] at h1
      rw [← h1]; exact intervalIntegral.integral_congr fun u _ ↦ by simp [sub_sub_cancel]
    · have h2 := intervalIntegral.integral_comp_sub_left
        (fun w ↦ Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * ((τ + 1 - w : ℝ) : ℂ)) *
          dirichletKernel1D L w) (τ + 1) (a := τ) (b := (1 / 2 : ℝ))
      rw [show τ + 1 - (1 / 2 : ℝ) = τ + 1 / 2 by ring, show τ + 1 - τ = 1 by ring] at h2
      rw [← h2]; refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [show τ + 1 - (τ + 1 - u) = u by ring,
        show τ + 1 - u = (τ - u) + 1 by ring, dirichletKernel1D_periodic]
  simp_rw [hsum_eq]
  have hτ_ge : -1 / 2 ≤ τ := (le_div_iff₀ hM_pos).mpr (by linarith [ht.1])
  have hτ_lt : τ < 1 / 2 := (div_lt_iff₀ hM_pos).mpr (by linarith [ht.2])
  let φ₁ : ℝ → ℂ := fun v ↦ Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * ((τ - v : ℝ) : ℂ))
  let φ₂ : ℝ → ℂ := fun w ↦
    Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * ((τ + 1 - w : ℝ) : ℂ))
  have hφ₁_cd : ContDiff ℝ 1 φ₁ := by
    rw [show φ₁ = fun v : ℝ ↦ Complex.exp ((-2 * Real.pi * Complex.I * (α : ℂ)) * (v : ℂ) +
      2 * Real.pi * Complex.I * (α : ℂ) * (τ : ℂ)) by
        ext v; simp only [φ₁, Complex.ofReal_sub]; congr 1; ring]
    exact contDiff_cexp_linear _ _
  have hφ₂_cd : ContDiff ℝ 1 φ₂ := by
    rw [show φ₂ = fun w : ℝ ↦ Complex.exp ((-2 * Real.pi * Complex.I * (α : ℂ)) * (w : ℂ) +
      2 * Real.pi * Complex.I * (α : ℂ) * ((τ + 1 : ℝ) : ℂ)) by
        ext w; simp only [φ₂, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one]
        congr 1; ring]
    exact contDiff_cexp_linear _ _
  rw [remark31BoundaryVal_def]; split_ifs with ht_eq
  · have hτ_eq : τ = -1 / 2 := by dsimp only [τ]; rw [ht_eq]; field_simp [hM_pos.ne']
    have hc0 : τ + 1 / 2 = 0 := by linarith
    simp_rw [hc0, intervalIntegral.integral_same, zero_add]
    have hval : (1 / 2 : ℂ) * (φ₂ 0 + φ₂ 1) = ((Real.cos (Real.pi * (M : ℝ) * x) : ℝ) : ℂ) := by
      dsimp only [φ₂]; rw [hτ_eq]
      rw [show (2 * Real.pi * Complex.I * (α : ℂ) * ((-1 / 2 + 1 - 0 : ℝ) : ℂ)) =
          ((Real.pi * (M : ℝ) * x : ℝ) : ℂ) * Complex.I by dsimp only [α]; push_cast; ring,
        show (2 * Real.pi * Complex.I * (α : ℂ) * ((-1 / 2 + 1 - 1 : ℝ) : ℂ)) =
          ((-(Real.pi * (M : ℝ) * x) : ℝ) : ℂ) * Complex.I by dsimp only [α]; push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
        Complex.ofReal_neg]; ring
    exact hval ▸ tendsto_intervalIntegral_dirichletKernel_zero_one hφ₂_cd
  · have hτ_gt : -1 / 2 < τ := lt_of_le_of_ne hτ_ge fun heq ↦ ht_eq (by
      dsimp only [τ] at heq; rw [eq_div_iff hM_pos.ne'] at heq; linarith)
    have hc_pos : 0 < τ + 1 / 2 := by linarith
    have hc_lt : τ + 1 / 2 < 1 := by linarith
    have hsum_val : (1 / 2 : ℂ) * φ₁ 0 + (1 / 2 : ℂ) * φ₂ 1 =
        Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ)) := by
      dsimp only [φ₁, φ₂, α, τ]; simp only [sub_zero, add_sub_cancel_right, Complex.ofReal_mul,
        Complex.ofReal_div, Complex.ofReal_natCast]
      rw [show (2 * Real.pi * Complex.I * ((M : ℂ) * (x : ℂ)) * ((t : ℂ) / (M : ℂ))) =
        2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ) by field_simp [hM_c, hM_rc]]; ring
    exact hsum_val ▸ (tendsto_intervalIntegral_dirichletKernel_zero_right hc_pos hc_lt hφ₁_cd).add
      (tendsto_intervalIntegral_dirichletKernel_left_one hc_pos hc_lt hφ₂_cd)

/-- One-dimensional symmetric Dirichlet partial sum convergence on the open interval
`(-M / 2, M / 2)`. -/
theorem tendsto_symmPartialSum_exp_interior_1d {M : ℕ} (hM : 0 < M)
    {t : ℝ} (ht : t ∈ Set.Ioo (-(M : ℝ) / 2) ((M : ℝ) / 2)) (x : ℝ) :
    Filter.Tendsto
      (fun L : ℕ ↦ ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((ℓ : ℝ) / (M : ℝ) : ℂ)) *
          (Real.sinc ((M : ℝ) * Real.pi * (x - (ℓ : ℝ) / (M : ℝ))) : ℂ))
      Filter.atTop (nhds (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ)))) := by
  simpa [remark31BoundaryVal, ne_of_gt ht.1] using
    tendsto_symmPartialSum_exp_Ico_1d hM (Set.Ioo_subset_Ico_self ht) x

private lemma sum_piFinset_prod {d : ℕ} (t : Fin d → Finset ℤ) (h : Fin d → ℤ → ℂ) :
    (∑ ℓ ∈ Fintype.piFinset t, ∏ i : Fin d, h i (ℓ i)) = ∏ i : Fin d, ∑ a ∈ t i, h i a := by
  rw [Fintype.piFinset, Finset.sum_map, Finset.prod_sum]
  exact Finset.sum_congr rfl fun p _ ↦
    (Finset.prod_attach Finset.univ fun i ↦ h i (p i (Finset.mem_univ i))).symm

/-- Multivariate rectangular symmetric Dirichlet partial sum convergence on `halfOpenFreqCube d M`
(`\eqref{eq:fourier_series_exp}` with exact boundary behavior). -/
theorem tendsto_rectSymmPartialSum_exp_Ico {d M : ℕ} (hM : 0 < M)
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ halfOpenFreqCube d M) (x : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto
      (fun L : Fin d → ℕ ↦ rectSymmPartialSum L fun ℓ ↦
        Complex.exp (2 * Real.pi * Complex.I * (inner ℝ t (equispacedGrid d M ℓ) : ℝ)) *
          (dSinc ((M * Real.pi) • (x - equispacedGrid d M ℓ)) : ℂ))
      Filter.atTop (nhds (∏ i : Fin d, remark31BoundaryVal M (t i) (x i))) := by
  have hfactor : ∀ (L : Fin d → ℕ),
      (rectSymmPartialSum L fun ℓ ↦
        Complex.exp (2 * Real.pi * Complex.I * (inner ℝ t (equispacedGrid d M ℓ) : ℝ)) *
          (dSinc ((M * Real.pi) • (x - equispacedGrid d M ℓ)) : ℂ)) =
      ∏ i : Fin d, ∑ ℓi ∈ Finset.Icc (-(L i : ℤ)) (L i : ℤ),
        Complex.exp (2 * Real.pi * Complex.I * (t i : ℂ) * ((ℓi : ℝ) / (M : ℝ) : ℂ)) *
          (Real.sinc ((M : ℝ) * Real.pi * (x i - (ℓi : ℝ) / (M : ℝ))) : ℂ) := by
    intro L; rw [rectSymmPartialSum_def]
    simp_rw [fun ℓ : Fin d → ℤ ↦ show
        Complex.exp (2 * Real.pi * Complex.I * (inner ℝ t (equispacedGrid d M ℓ) : ℝ)) *
          (dSinc ((M * Real.pi) • (x - equispacedGrid d M ℓ)) : ℂ) =
        ∏ i : Fin d,
          (Complex.exp (2 * Real.pi * Complex.I * (t i : ℂ) * ((ℓ i : ℝ) / (M : ℝ) : ℂ)) *
            (Real.sinc ((M : ℝ) * Real.pi * (x i - (ℓ i : ℝ) / (M : ℝ))) : ℂ)) by
      rw [PiLp.inner_apply, dSinc_def]
      simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_sum, Complex.ofReal_mul,
        Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast,
        equispacedGrid_apply, Finset.mul_sum, Complex.exp_sum, Complex.ofReal_prod,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by congr 2; ring]
    exact sum_piFinset_prod (fun i : Fin d ↦ Finset.Icc (-(L i : ℤ)) (L i : ℤ))
      (fun (i : Fin d) (ℓi : ℤ) ↦
        Complex.exp (2 * Real.pi * Complex.I * (t i : ℂ) * ((ℓi : ℝ) / (M : ℝ) : ℂ)) *
          (Real.sinc ((M : ℝ) * Real.pi * (x i - (ℓi : ℝ) / (M : ℝ))) : ℂ))
  simp_rw [hfactor]
  exact tendsto_finsetProd Finset.univ fun i _ ↦
    (tendsto_symmPartialSum_exp_Ico_1d hM (mem_halfOpenFreqCube_iff.mp ht i) (x i)).comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨fun _ ↦ b, fun L hL ↦ hL i⟩)

/-- Multivariate rectangular symmetric Dirichlet partial sum convergence on `openFreqCube d M`
(`\eqref{eq:fourier_series_exp}`). -/
theorem tendsto_rectSymmPartialSum_exp_interior {d M : ℕ} (hM : 0 < M)
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ openFreqCube d M) (x : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto
      (fun L : Fin d → ℕ ↦ rectSymmPartialSum L fun ℓ ↦
        Complex.exp (2 * Real.pi * Complex.I * (inner ℝ t (equispacedGrid d M ℓ) : ℝ)) *
          (dSinc ((M * Real.pi) • (x - equispacedGrid d M ℓ)) : ℂ))
      Filter.atTop (nhds (Complex.exp (2 * Real.pi * Complex.I * (inner ℝ t x : ℝ)))) := by
  have hval : (∏ i : Fin d, remark31BoundaryVal M (t i) (x i)) =
      Complex.exp (2 * Real.pi * Complex.I * (inner ℝ t x : ℝ)) := by
    have hcoord : ∀ i : Fin d, remark31BoundaryVal M (t i) (x i) =
        Complex.exp (2 * Real.pi * Complex.I * (t i : ℂ) * (x i : ℂ)) := fun i ↦ by
      rw [remark31BoundaryVal_def,
        ite_eq_right (fun h ↦ absurd h (ne_of_gt (mem_openFreqCube_iff.mp ht i).1))]
    simp_rw [hcoord, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.mul_sum, Complex.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by congr 1; ring
  exact hval ▸ tendsto_rectSymmPartialSum_exp_Ico hM (openFreqCube_subset_halfOpenFreqCube d M ht) x

/-- Operator product identity `\mathcal{C} \mathcal{F} = \mathbf{A}` (`\eqref{eq:operator_CF}`)
via rectangular symmetric partial sums, valid for every interior mode `k` and for every
lattice-aligned node `x_j` (where `(M : ℝ) * x j i ∈ ℤ`). -/
theorem tendsto_rectSymmPartialSum_CF_eq_nfftMatrix {d M N : ℕ} (hM : 0 < M)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N)
    {k : Fin d → ℤ} (hk : k ∈ multiIndexBox d M)
    (hcase : (∀ i : Fin d, -(M : ℝ) / 2 < (k i : ℝ)) ∨
      (∀ i : Fin d, ∃ m : ℤ, (M : ℝ) * x j i = m)) :
    Filter.Tendsto
      (fun L : Fin d → ℕ ↦ rectSymmPartialSum L fun ℓ ↦
        fourierExp k (equispacedGrid d M ℓ) *
          (dSinc ((M * Real.pi) • (x j - equispacedGrid d M ℓ)) : ℂ))
      Filter.atTop (nhds (nfftMatrix d M N x j ⟨k, hk⟩)) := by
  let kv : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ (k i : ℝ))
  have hkv_cube : kv ∈ halfOpenFreqCube d M := by
    rw [mem_halfOpenFreqCube_iff]; intro i; have hki := mem_multiIndexBox_iff.mp hk i
    have hdiv : ((2 * (M / 2) : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at hdiv
    have hk1 : ((-((M / 2 : ℕ) : ℤ) : ℤ) : ℝ) ≤ (k i : ℝ) := Int.cast_le.mpr hki.1
    rw [Int.cast_neg, Int.cast_natCast] at hk1
    have hk2 : ((k i : ℤ) : ℝ) < ((M / 2 : ℕ) : ℝ) := Int.cast_lt.mpr hki.2
    exact ⟨by dsimp [kv]; linarith, by dsimp [kv]; linarith⟩
  rw [show (fun L : Fin d → ℕ ↦ rectSymmPartialSum L fun ℓ ↦
      fourierExp k (equispacedGrid d M ℓ) *
        (dSinc ((M * Real.pi) • (x j - equispacedGrid d M ℓ)) : ℂ)) =
      fun L : Fin d → ℕ ↦ rectSymmPartialSum L fun ℓ ↦
        Complex.exp (2 * Real.pi * Complex.I * (inner ℝ kv (equispacedGrid d M ℓ) : ℝ)) *
          (dSinc ((M * Real.pi) • (x j - equispacedGrid d M ℓ)) : ℂ) by
    ext L; simp_rw [rectSymmPartialSum_def, fourierExp_eq_exp_inner]; rfl]
  have hval : (∏ i : Fin d, remark31BoundaryVal M (kv i) (x j i)) =
      nfftMatrix d M N x j ⟨k, hk⟩ := by
    have hcoord : ∀ i : Fin d, remark31BoundaryVal M (kv i) (x j i) =
        Complex.exp (2 * Real.pi * Complex.I * (k i : ℂ) * (x j i : ℂ)) := fun i ↦ by
      dsimp only [kv]; rw [remark31BoundaryVal_def]
      rcases hcase with hint | hlatt
      · rw [ite_eq_right (fun h ↦ absurd h (ne_of_gt (hint i)))]; simp [Complex.ofReal_intCast]
      · split_ifs with hbd
        · obtain ⟨m, hm⟩ := hlatt i
          have hk_c : (k i : ℂ) = -(M : ℂ) / 2 := by exact_mod_cast hbd
          have hm_c : (M : ℂ) * (x j i : ℂ) = (m : ℂ) := by exact_mod_cast hm
          rw [show Real.pi * (M : ℝ) * x j i = (m : ℝ) * Real.pi by rw [mul_assoc, hm, mul_comm],
            show 2 * Real.pi * Complex.I * (k i : ℂ) * (x j i : ℂ) =
              ((-(m : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I by
                rw [hk_c, show 2 * Real.pi * Complex.I * (-(M : ℂ) / 2) * (x j i : ℂ) =
                  -((M : ℂ) * (x j i : ℂ)) * Real.pi * Complex.I by ring, hm_c]; push_cast; ring,
            Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, neg_mul,
            Real.cos_neg, Real.sin_neg, Real.sin_int_mul_pi m, neg_zero, Complex.ofReal_zero,
            zero_mul, add_zero]
        · simp [Complex.ofReal_intCast]
    simp_rw [hcoord, nfftMatrix_apply, fourierExp_def, Finset.mul_sum, Complex.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by congr 1; ring
  exact hval ▸ tendsto_rectSymmPartialSum_exp_Ico hM hkv_cube (x j)

/-- Benchmark sanity check for Remark 3.1 boundary behavior: at `M = 2`, `t = -1`, `x = 1 / 2`,
`remark31BoundaryVal 2 (-1) (1 / 2) = -1`. -/
theorem benchmark_remark31_boundary_eval :
    remark31BoundaryVal 2 (-1) (1 / 2) = -1 := by
  rw [remark31BoundaryVal_def]; split_ifs with h
  · rw [show Real.pi * (2 : ℕ) * (1 / 2 : ℝ) = Real.pi by norm_num; ring, Real.cos_pi]; norm_num
  · exfalso; apply h; norm_num

end Remark31

end Papers.arxiv_2304_00094
