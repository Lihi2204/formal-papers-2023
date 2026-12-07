module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nemanja Kosovalic, Brian Pigott, "Hopf-Like
   Bifurcation in a Wave Equation at a Removable Singularity", arXiv:2302.12092,
   https://arxiv.org/abs/2302.12092v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2302_12092.Algebra
public import Papers.arxiv_2302_12092.Trig

/-!
# Differential Operators, Real Synthesis, and $L^2$ Projections

Differential operators (`waveDt`, `waveDxx`, `waveDtt`, `waveDtxx`, `linWaveOp`, `linWaveOpV`),
real continuous synthesis `evalReal` with Dirichlet boundary conditions and classical PDE
compatibility, and $L^2((0, 2\pi)^2)$ projection formulas for Kosovalić--Pigott
(`revision_2023.tex`).

## Main declarations

* **Fourier multipliers & differential operators**: `Papers.arxiv_2302_12092.waveXMultiplier`,
  `Papers.arxiv_2302_12092.waveVMultiplier`, `Papers.arxiv_2302_12092.waveDt`,
  `Papers.arxiv_2302_12092.waveDtV`, `Papers.arxiv_2302_12092.waveDxx`,
  `Papers.arxiv_2302_12092.waveDxxV`, `Papers.arxiv_2302_12092.waveDtt`,
  `Papers.arxiv_2302_12092.waveDtxx`, `Papers.arxiv_2302_12092.linWaveSymbol`,
  `Papers.arxiv_2302_12092.linWaveOp`, `Papers.arxiv_2302_12092.linWaveOpV`,
  `Papers.arxiv_2302_12092.linWaveOp_crit_cosSinMode_one_one`,
  `Papers.arxiv_2302_12092.linWaveOp_crit_sinSinMode_one_one`,
  `Papers.arxiv_2302_12092.projV_eq_zero_of_linWaveOp_crit_eq_zero`,
  `Papers.arxiv_2302_12092.linWaveOp_crit_eq_zero_iff`.
* **Real synthesis & classical PDE**: `Papers.arxiv_2302_12092.evalReal`,
  `Papers.arxiv_2302_12092.evalReal_waveOddPow`, `Papers.arxiv_2302_12092.contDiff_evalReal`,
  `Papers.arxiv_2302_12092.evalReal_dirichlet_zero`,
  `Papers.arxiv_2302_12092.evalReal_dirichlet_pi`,
  `Papers.arxiv_2302_12092.evalReal_linWaveOp_eq_classical`,
  `Papers.arxiv_2302_12092.rescaled_classical_pde_of_linWaveOp`.
* **$L^2$ projections & high-mode vanishing**: `Papers.arxiv_2302_12092.cosSinCoeff`,
  `Papers.arxiv_2302_12092.sinSinCoeff`, `Papers.arxiv_2302_12092.cosSinCoeff_eq_integral`,
  `Papers.arxiv_2302_12092.sinSinCoeff_eq_integral`,
  `Papers.arxiv_2302_12092.projSpatialGt_projV_waveOddPow_sinSin`,
  `Papers.arxiv_2302_12092.sinSinCoeff_waveOddPow_dt_cosSinMode`,
  `Papers.arxiv_2302_12092.cosSinCoeff_waveOddPow_dt_cosSinMode`.
* **Nontriviality witnesses**: `Papers.arxiv_2302_12092.waveDt_cosSinMode_one_one_ne_zero`,
  `Papers.arxiv_2302_12092.waveOddPow_sinSinMode_one_one_ne_zero`,
  `Papers.arxiv_2302_12092.evalReal_cosSinMode_one_one_nonzero`.

## Source correspondence

* `revision_2023.tex`: `\eqref{dnlw}`, `\eqref{omegadnlw}`,
  `\eqref{linearization}`, , `\eqref{invlemmaeq1}`, , and
  `\eqref{bifeqLHS}`–`\eqref{be2}`.

## Formalization notes

* `\eqref{bifeqRHS}`–`\eqref{be2}` omit the $L^2((0, 2\pi)^2)$ normalization factor $\pi^{-2}$
  from the projection coefficients onto $\cos(t)\sin(x)$ and $\sin(t)\sin(x)$; see
  `Papers.arxiv_2302_12092.cosSinCoeff_eq_integral`,
  `Papers.arxiv_2302_12092.sinSinCoeff_eq_integral`, and `Papers.arxiv_2302_12092.thetaNorm`.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set Topology
open scoped Real
namespace Papers.arxiv_2302_12092

/-! ### 1. General Fourier Multiplier Operators on `WaveX` and `WaveV` -/
section Multipliers

/-- Weighted coefficientwise norm bound on `PeriodicBoxSobolev box2PiLen`. -/
theorem norm_le_of_weighted_bound {s t C : ℝ} (hC : 0 ≤ C)
    (u : PeriodicBox.PeriodicBoxSobolev box2PiLen s)
    (v : PeriodicBox.PeriodicBoxSobolev box2PiLen t)
    (hbd : ∀ μ, PeriodicBox.normWeight box2PiLen t μ * ‖v.coeff μ‖ ≤
      C * (PeriodicBox.normWeight box2PiLen s μ * ‖u.coeff μ‖)) : ‖v‖ ≤ C * ‖u‖ := by
  have hsq : ‖v‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
    rw [mul_pow]; refine hasSum_le (fun μ ↦ ?_) (PeriodicBox.hasSum_norm_sq v)
      ((PeriodicBox.hasSum_norm_sq u).mul_left (C ^ 2))
    rw [show PeriodicBox.boxVol box2PiLen * (1 + PeriodicBox.freqSq box2PiLen μ) ^ t *
        ‖v.coeff μ‖ ^ 2 = (PeriodicBox.normWeight box2PiLen t μ * ‖v.coeff μ‖) ^ 2 by
      rw [mul_pow, PeriodicBox.normWeight_sq],
      show PeriodicBox.boxVol box2PiLen * (1 + PeriodicBox.freqSq box2PiLen μ) ^ s *
        ‖u.coeff μ‖ ^ 2 = (PeriodicBox.normWeight box2PiLen s μ * ‖u.coeff μ‖) ^ 2 by
      rw [mul_pow, PeriodicBox.normWeight_sq], ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (PeriodicBox.normWeight_nonneg _ _ _) (norm_nonneg _))
      (hbd μ) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)) two_ne_zero).1 hsq

/-- `Memℓp` membership criterion for Fourier multipliers on `PeriodicBoxSobolev box2PiLen`. -/
theorem memℓp_of_weighted_bound {s t C : ℝ} (hC : 0 ≤ C)
    (u : PeriodicBox.PeriodicBoxSobolev box2PiLen s) (c : (Fin 2 → ℤ) → ℂ)
    (hbd : ∀ μ, PeriodicBox.normWeight box2PiLen t μ * ‖c μ‖ ≤
      C * (PeriodicBox.normWeight box2PiLen s μ * ‖u.coeff μ‖)) :
    Memℓp (fun μ ↦ PeriodicBox.normWeight box2PiLen t μ • c μ) 2 := by
  refine (u.memℓp.const_smul C).mono' fun μ ↦ ?_
  simp only [Pi.smul_apply, norm_smul,
    Real.norm_of_nonneg (PeriodicBox.normWeight_nonneg _ _ _), Real.norm_of_nonneg hC]
  exact hbd μ

/-- Preservation of Fourier reality and `x`-oddness under symmetric Fourier multipliers. -/
theorem conj_and_isOddInX_of_multiplier {s t : ℝ} (u : PeriodicBox.PeriodicBoxSobolev box2PiLen s)
    (hc_u : PeriodicBox.conj u = u) (ho_u : isOddInX u) (φ : (Fin 2 → ℤ) → ℂ)
    (hconj : ∀ μ, starRingEnd ℂ (φ (-μ)) = φ μ) (hodd : ∀ n k : ℤ, φ ![n, -k] = φ ![n, k])
    (w : PeriodicBox.PeriodicBoxSobolev box2PiLen t) (hw : ∀ μ, w.coeff μ = φ μ * u.coeff μ) :
    PeriodicBox.conj w = w ∧ isOddInX w := by
  refine ⟨PeriodicBox.PeriodicBoxSobolev.ext (funext fun μ ↦ ?_), fun n k ↦ ?_⟩
  · have hcu := congrArg (fun z : PeriodicBox.PeriodicBoxSobolev box2PiLen s ↦ z.coeff μ) hc_u
    rw [PeriodicBox.conj_coeff] at hcu
    rw [PeriodicBox.conj_coeff, hw (-μ), hw μ, map_mul, hconj μ, hcu]
  · rw [hw ![n, -k], hw ![n, k], hodd n k, ho_u n k]; ring

/-- Continuous `ℝ`-linear Fourier multiplier operator `WaveX s →L[ℝ] WaveX t`. -/
def waveXMultiplier (φ : (Fin 2 → ℤ) → ℂ) (s t C : ℝ) (hC : 0 ≤ C)
    (hconj : ∀ μ, starRingEnd ℂ (φ (-μ)) = φ μ) (hodd : ∀ n k : ℤ, φ ![n, -k] = φ ![n, k])
    (hbd : ∀ μ, PeriodicBox.normWeight box2PiLen t μ * ‖φ μ‖ ≤
      C * PeriodicBox.normWeight box2PiLen s μ) : WaveX s →L[ℝ] WaveX t :=
  have hbound (u : WaveX s) (μ : Fin 2 → ℤ) : PeriodicBox.normWeight box2PiLen t μ *
      ‖φ μ * u.1.coeff μ‖ ≤ C * (PeriodicBox.normWeight box2PiLen s μ * ‖u.1.coeff μ‖) := by
    rw [norm_mul, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (hbd μ) (norm_nonneg _)).trans_eq (by ring)
  let F : WaveX s → WaveX t := fun u ↦
    let w : PeriodicBox.PeriodicBoxSobolev box2PiLen t :=
      ⟨fun μ ↦ φ μ * u.1.coeff μ, memℓp_of_weighted_bound hC u.1 _ (hbound u)⟩
    ⟨w, conj_and_isOddInX_of_multiplier u.1 u.2.1 u.2.2 φ hconj hodd w fun _ ↦ rfl⟩
  LinearMap.mkContinuous
    { toFun := F
      map_add' := fun u v ↦ waveX_ext fun μ ↦ by
        change φ μ * (u + v).1.coeff μ = φ μ * u.1.coeff μ + φ μ * v.1.coeff μ; simp [mul_add]
      map_smul' := fun c u ↦ waveX_ext fun μ ↦ by
        change φ μ * (c • u).1.coeff μ = (c : ℂ) * (φ μ * u.1.coeff μ); simp [mul_left_comm] }
    C fun u ↦ norm_le_of_weighted_bound hC u.1 (F u).1 (hbound u)

@[simp] theorem waveXMultiplier_coeff (φ : (Fin 2 → ℤ) → ℂ) (s t C : ℝ) (hC : 0 ≤ C)
    (hconj : ∀ μ, starRingEnd ℂ (φ (-μ)) = φ μ) (hodd : ∀ n k : ℤ, φ ![n, -k] = φ ![n, k])
    (hbd : ∀ μ, PeriodicBox.normWeight box2PiLen t μ * ‖φ μ‖ ≤
      C * PeriodicBox.normWeight box2PiLen s μ) (u : WaveX s) (μ : Fin 2 → ℤ) :
    (waveXMultiplier φ s t C hC hconj hodd hbd u).1.coeff μ = φ μ * u.1.coeff μ := rfl

/-- Continuous `ℝ`-linear Fourier multiplier operator `WaveV s →L[ℝ] WaveV t`, requiring symbol
bounds only on non-kernel modes `¬ isKernelMode μ`. -/
def waveVMultiplier (φ : (Fin 2 → ℤ) → ℂ) (s t C : ℝ) (hC : 0 ≤ C)
    (hconj : ∀ μ, starRingEnd ℂ (φ (-μ)) = φ μ) (hodd : ∀ n k : ℤ, φ ![n, -k] = φ ![n, k])
    (hbd : ∀ μ, ¬ isKernelMode μ → PeriodicBox.normWeight box2PiLen t μ * ‖φ μ‖ ≤
      C * PeriodicBox.normWeight box2PiLen s μ) : WaveV s →L[ℝ] WaveV t :=
  have hbound (v : WaveV s) (μ : Fin 2 → ℤ) : PeriodicBox.normWeight box2PiLen t μ *
      ‖φ μ * v.1.coeff μ‖ ≤ C * (PeriodicBox.normWeight box2PiLen s μ * ‖v.1.coeff μ‖) := by
    by_cases hm : isKernelMode μ
    · simp [v.2.2.2 μ hm]
    · rw [norm_mul, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (hbd μ hm) (norm_nonneg _)).trans_eq (by ring)
  let F : WaveV s → WaveV t := fun v ↦
    let w : PeriodicBox.PeriodicBoxSobolev box2PiLen t :=
      ⟨fun μ ↦ φ μ * v.1.coeff μ, memℓp_of_weighted_bound hC v.1 _ (hbound v)⟩
    have hco := conj_and_isOddInX_of_multiplier v.1 v.2.1 v.2.2.1 φ hconj hodd w fun _ ↦ rfl
    ⟨w, hco.1, hco.2, fun μ hm ↦ by change φ μ * v.1.coeff μ = 0; rw [v.2.2.2 μ hm, mul_zero]⟩
  LinearMap.mkContinuous
    { toFun := F
      map_add' := fun u v ↦ waveV_ext fun μ ↦ by
        change φ μ * (u + v).1.coeff μ = φ μ * u.1.coeff μ + φ μ * v.1.coeff μ; simp [mul_add]
      map_smul' := fun c v ↦ waveV_ext fun μ ↦ by
        change φ μ * (c • v).1.coeff μ = (c : ℂ) * (φ μ * v.1.coeff μ); simp [mul_left_comm] }
    C fun v ↦ norm_le_of_weighted_bound hC v.1 (F v).1 (hbound v)

@[simp] theorem waveVMultiplier_coeff (φ : (Fin 2 → ℤ) → ℂ) (s t C : ℝ) (hC : 0 ≤ C)
    (hconj : ∀ μ, starRingEnd ℂ (φ (-μ)) = φ μ) (hodd : ∀ n k : ℤ, φ ![n, -k] = φ ![n, k])
    (hbd : ∀ μ, ¬ isKernelMode μ → PeriodicBox.normWeight box2PiLen t μ * ‖φ μ‖ ≤
      C * PeriodicBox.normWeight box2PiLen s μ) (v : WaveV s) (μ : Fin 2 → ℤ) :
    (waveVMultiplier φ s t C hC hconj hodd hbd v).1.coeff μ = φ μ * v.1.coeff μ := rfl

end Multipliers

/-! ### 2. Differential Operators and Linearized Wave Operator `L_{ω, α}` -/
section DifferentialOperators

private lemma normWeight_mul_rpow_le {φ : (Fin 2 → ℤ) → ℂ} {s r C : ℝ}
    (hbd : ∀ μ, ‖φ μ‖ ≤ C * (1 + (μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2) ^ (r / 2)) (μ : Fin 2 → ℤ) :
    PeriodicBox.normWeight box2PiLen (s - r) μ * ‖φ μ‖ ≤
      C * PeriodicBox.normWeight box2PiLen s μ := by
  have hpos : 0 < 1 + (μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2 := by positivity
  calc PeriodicBox.normWeight box2PiLen (s - r) μ * ‖φ μ‖
      ≤ PeriodicBox.normWeight box2PiLen (s - r) μ *
          (C * (1 + (μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2) ^ (r / 2)) :=
        mul_le_mul_of_nonneg_left (hbd μ) (PeriodicBox.normWeight_nonneg _ _ _)
    _ = C * PeriodicBox.normWeight box2PiLen s μ := by
        simp only [normWeight_box2PiLen]
        rw [mul_left_comm, mul_assoc (2 * Real.pi), ← Real.rpow_add hpos]; congr 3; ring

private lemma norm_waveX_op_le {s t C : ℝ} (hC : 0 ≤ C) (F : WaveX s →L[ℝ] WaveX t)
    (φ : (Fin 2 → ℤ) → ℂ) (hF : ∀ u μ, (F u).1.coeff μ = φ μ * u.1.coeff μ)
    (hbd : ∀ μ, PeriodicBox.normWeight box2PiLen t μ * ‖φ μ‖ ≤
      C * PeriodicBox.normWeight box2PiLen s μ) (u : WaveX s) : ‖F u‖ ≤ C * ‖u‖ := by
  refine norm_le_of_weighted_bound hC u.1 (F u).1 fun μ ↦ ?_
  rw [hF u μ, norm_mul, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (hbd μ) (norm_nonneg _)).trans_eq (by ring)

private lemma norm_waveV_op_le {s t C : ℝ} (hC : 0 ≤ C) (F : WaveV s →L[ℝ] WaveV t)
    (φ : (Fin 2 → ℤ) → ℂ) (hF : ∀ v μ, (F v).1.coeff μ = φ μ * v.1.coeff μ)
    (hbd : ∀ μ, ¬ isKernelMode μ → PeriodicBox.normWeight box2PiLen t μ * ‖φ μ‖ ≤
      C * PeriodicBox.normWeight box2PiLen s μ) (v : WaveV s) : ‖F v‖ ≤ C * ‖v‖ := by
  refine norm_le_of_weighted_bound hC v.1 (F v).1 fun μ ↦ ?_
  by_cases hm : isKernelMode μ
  · simp [hF v μ, v.2.2.2 μ hm]
  · rw [hF v μ, norm_mul, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (hbd μ hm) (norm_nonneg _)).trans_eq (by ring)

private lemma abs_fst_le_rpow_half (μ : Fin 2 → ℤ) :
    |(μ 0 : ℝ)| ≤ (1 + (μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2) ^ ((1 : ℝ) / 2) := by
  rw [← Real.sqrt_eq_rpow]
  refine (pow_le_pow_iff_left₀ (abs_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).1 ?_
  rw [sq_abs, Real.sq_sqrt (by positivity)]; linarith [sq_nonneg (μ 1 : ℝ)]

private lemma snd_sq_le_rpow_two (μ : Fin 2 → ℤ) :
    (μ 1 : ℝ) ^ 2 ≤ (1 + (μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2) ^ ((2 : ℝ) / 2) := by
  rw [div_self two_ne_zero, Real.rpow_one]; linarith [sq_nonneg (μ 0 : ℝ)]

private lemma fst_sq_le_rpow_two (μ : Fin 2 → ℤ) :
    (μ 0 : ℝ) ^ 2 ≤ (1 + (μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2) ^ ((2 : ℝ) / 2) := by
  rw [div_self two_ne_zero, Real.rpow_one]; linarith [sq_nonneg (μ 1 : ℝ)]

private lemma abs_fst_mul_snd_sq_le_rpow_three (μ : Fin 2 → ℤ) :
    |(μ 0 : ℝ)| * (μ 1 : ℝ) ^ 2 ≤ (1 + (μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2) ^ ((3 : ℝ) / 2) := by
  have h3 : (1 + (μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2) ^ ((3 : ℝ) / 2) =
      (1 + (μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2) ^ ((1 : ℝ) / 2) *
        (1 + (μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2) ^ ((2 : ℝ) / 2) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
  rw [h3]
  exact mul_le_mul (abs_fst_le_rpow_half μ) (snd_sq_le_rpow_two μ) (sq_nonneg _) (by positivity)

private lemma mul_ite_eval (φ : (Fin 2 → ℤ) → ℂ) (μ p : Fin 2 → ℤ) (c : ℂ) :
    φ μ * (if μ = p then c else 0) = if μ = p then φ p * c else 0 := by
  split_ifs with h <;> simp [h]

private lemma ite_sub_ite_zero (P : Prop) [Decidable P] (a b : ℂ) :
    (if P then a - b else 0) = (if P then a else 0) - if P then b else 0 := by split_ifs <;> ring

private lemma ite_add_ite_zero (P : Prop) [Decidable P] (a b : ℂ) :
    (if P then a + b else 0) = (if P then a else 0) + if P then b else 0 := by split_ifs <;> ring

private lemma waveX_op_cosSinMode {s t : ℝ} (F : WaveX s →L[ℝ] WaveX t) (φ : (Fin 2 → ℤ) → ℂ)
    (hF : ∀ u μ, (F u).1.coeff μ = φ μ * u.1.coeff μ) (hodd : ∀ n k : ℤ, φ ![n, -k] = φ ![n, k])
    (n k : ℤ) (a b : ℝ) (hp : φ ![n, k] = (a : ℂ) + Complex.I * b)
    (hm : φ ![-n, k] = (a : ℂ) - Complex.I * b) :
    F (cosSinMode s n k) = a • cosSinMode t n k - b • sinSinMode t n k := by
  ext μ; simp only [hF, Submodule.coe_sub, SetLike.val_smul, PeriodicBox.sub_coeff,
    PeriodicBox.real_smul_coeff, cosSinMode_coeff, sinSinMode_coeff, mul_add]
  rw [mul_ite_eval φ μ ![n, k], mul_ite_eval φ μ ![n, -k], mul_ite_eval φ μ ![-n, k],
    mul_ite_eval φ μ ![-n, -k], hodd n k, hodd (-n) k, hp, hm,
    show ((a : ℂ) + Complex.I * b) * (-Complex.I / 4) =
      (a : ℂ) * (-Complex.I / 4) - b * (-1 / 4) by ring_nf; rw [Complex.I_sq]; ring,
    show ((a : ℂ) + Complex.I * b) * (Complex.I / 4) =
      (a : ℂ) * (Complex.I / 4) - b * (1 / 4) by ring_nf; rw [Complex.I_sq]; ring,
    show ((a : ℂ) - Complex.I * b) * (-Complex.I / 4) =
      (a : ℂ) * (-Complex.I / 4) - b * (1 / 4) by ring_nf; rw [Complex.I_sq]; ring,
    show ((a : ℂ) - Complex.I * b) * (Complex.I / 4) =
      (a : ℂ) * (Complex.I / 4) - b * (-1 / 4) by ring_nf; rw [Complex.I_sq]; ring]
  simp only [ite_sub_ite_zero, mul_ite, mul_zero]; ring

private lemma waveX_op_sinSinMode {s t : ℝ} (F : WaveX s →L[ℝ] WaveX t) (φ : (Fin 2 → ℤ) → ℂ)
    (hF : ∀ u μ, (F u).1.coeff μ = φ μ * u.1.coeff μ) (hodd : ∀ n k : ℤ, φ ![n, -k] = φ ![n, k])
    (n k : ℤ) (a b : ℝ) (hp : φ ![n, k] = (a : ℂ) + Complex.I * b)
    (hm : φ ![-n, k] = (a : ℂ) - Complex.I * b) :
    F (sinSinMode s n k) = a • sinSinMode t n k + b • cosSinMode t n k := by
  ext μ; simp only [hF, Submodule.coe_add, SetLike.val_smul, PeriodicBox.add_coeff,
    PeriodicBox.real_smul_coeff, sinSinMode_coeff, cosSinMode_coeff, mul_add]
  rw [mul_ite_eval φ μ ![n, k], mul_ite_eval φ μ ![n, -k], mul_ite_eval φ μ ![-n, k],
    mul_ite_eval φ μ ![-n, -k], hodd n k, hodd (-n) k, hp, hm,
    show ((a : ℂ) + Complex.I * b) * (-1 / 4) = (a : ℂ) * (-1 / 4) + b * (-Complex.I / 4) by ring,
    show ((a : ℂ) + Complex.I * b) * (1 / 4) = (a : ℂ) * (1 / 4) + b * (Complex.I / 4) by ring,
    show ((a : ℂ) - Complex.I * b) * (1 / 4) = (a : ℂ) * (1 / 4) + b * (-Complex.I / 4) by ring,
    show ((a : ℂ) - Complex.I * b) * (-1 / 4) = (a : ℂ) * (-1 / 4) + b * (Complex.I / 4) by ring]
  simp only [ite_add_ite_zero, mul_ite, mul_zero]; ring

/-- Time-derivative Fourier weight bound `normWeight (s - 1) μ * ‖i μ₀‖ ≤ normWeight s μ`. -/
theorem normWeight_dt_le (s : ℝ) (μ : Fin 2 → ℤ) :
    PeriodicBox.normWeight box2PiLen (s - 1) μ * ‖Complex.I * (μ 0 : ℂ)‖ ≤
      1 * PeriodicBox.normWeight box2PiLen s μ :=
  normWeight_mul_rpow_le (φ := fun m ↦ Complex.I * (m 0 : ℂ)) (r := 1) (C := 1) (fun m ↦ by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, one_mul]
    exact abs_fst_le_rpow_half m) μ

/-- Time-derivative operator `∂_t : WaveX s →L[ℝ] WaveX (s - 1)`. -/
def waveDt (s : ℝ) : WaveX s →L[ℝ] WaveX (s - 1) :=
  waveXMultiplier (fun μ ↦ Complex.I * (μ 0 : ℂ)) s (s - 1) 1 zero_le_one
    (fun μ ↦ by simp [map_mul, Complex.conj_I]) (fun _ _ ↦ rfl) (normWeight_dt_le s)

@[simp] theorem waveDt_coeff (s : ℝ) (u : WaveX s) (μ : Fin 2 → ℤ) :
    (waveDt s u).1.coeff μ = Complex.I * (μ 0 : ℂ) * u.1.coeff μ := rfl

/-- Contraction bound `‖waveDt s u‖ ≤ ‖u‖`. -/
theorem norm_waveDt_le (s : ℝ) (u : WaveX s) : ‖waveDt s u‖ ≤ ‖u‖ :=
  (norm_waveX_op_le zero_le_one (waveDt s) _ (waveDt_coeff s) (normWeight_dt_le s) u).trans_eq
    (one_mul _)

/-- Compatibility of `waveDt` with Sobolev inclusions on `WaveX`. -/
theorem waveDt_comm_inclusion {r s : ℝ} (h : r ≤ s) (u : WaveX s) :
    waveXInclusion (by linarith : r - 1 ≤ s - 1) (waveDt s u) =
      waveDt r (waveXInclusion h u) := by ext μ; simp

@[simp] theorem waveDt_cosSinMode (s : ℝ) (n k : ℤ) :
    waveDt s (cosSinMode s n k) = -(n : ℝ) • sinSinMode (s - 1) n k := by
  simpa using waveX_op_cosSinMode (waveDt s) (fun μ ↦ Complex.I * (μ 0 : ℂ)) (waveDt_coeff s)
    (fun _ _ ↦ rfl) n k 0 n (by simp) (by simp)

@[simp] theorem waveDt_sinSinMode (s : ℝ) (n k : ℤ) :
    waveDt s (sinSinMode s n k) = (n : ℝ) • cosSinMode (s - 1) n k := by
  simpa using waveX_op_sinSinMode (waveDt s) (fun μ ↦ Complex.I * (μ 0 : ℂ)) (waveDt_coeff s)
    (fun _ _ ↦ rfl) n k 0 n (by simp) (by simp)

/-- Time-derivative operator `∂_t : WaveV s →L[ℝ] WaveV (s - 1)` on `WaveV`. -/
def waveDtV (s : ℝ) : WaveV s →L[ℝ] WaveV (s - 1) :=
  waveVMultiplier (fun μ ↦ Complex.I * (μ 0 : ℂ)) s (s - 1) 1 zero_le_one
    (fun μ ↦ by simp [map_mul, Complex.conj_I]) (fun _ _ ↦ rfl)
    (fun μ _ ↦ normWeight_dt_le s μ)

@[simp] theorem waveDtV_coeff (s : ℝ) (v : WaveV s) (μ : Fin 2 → ℤ) :
    (waveDtV s v).1.coeff μ = Complex.I * (μ 0 : ℂ) * v.1.coeff μ := rfl
/-- Contraction bound `‖waveDtV s v‖ ≤ ‖v‖`. -/
theorem norm_waveDtV_le (s : ℝ) (v : WaveV s) : ‖waveDtV s v‖ ≤ ‖v‖ :=
  (norm_waveV_op_le zero_le_one (waveDtV s) _ (waveDtV_coeff s) (fun μ _ ↦ normWeight_dt_le s μ)
    v).trans_eq (one_mul _)
@[simp] theorem waveVToX_waveDtV (s : ℝ) (v : WaveV s) :
    waveVToX (s - 1) (waveDtV s v) = waveDt s (waveVToX s v) := by ext μ; simp
@[simp] theorem projV_waveDt (s : ℝ) (u : WaveX s) :
    projV (s - 1) (waveDt s u) = waveDtV s (projV s u) := by
  ext μ; simp only [projV_apply_coeff, waveDt_coeff, waveDtV_coeff]; split_ifs <;> simp

/-- Spatial second-derivative weight bound `normWeight (s - 2) μ * ‖-μ₁²‖ ≤ normWeight s μ`. -/
theorem normWeight_dxx_le (s : ℝ) (μ : Fin 2 → ℤ) :
    PeriodicBox.normWeight box2PiLen (s - 2) μ * ‖((-( (μ 1 : ℝ) ^ 2) : ℝ) : ℂ)‖ ≤
      1 * PeriodicBox.normWeight box2PiLen s μ :=
  normWeight_mul_rpow_le (fun m ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg _), one_mul]
    exact snd_sq_le_rpow_two m) μ

/-- Spatial second-derivative operator `∂_x² : WaveX s →L[ℝ] WaveX (s - 2)`. -/
def waveDxx (s : ℝ) : WaveX s →L[ℝ] WaveX (s - 2) :=
  waveXMultiplier (fun μ ↦ ((-( (μ 1 : ℝ) ^ 2) : ℝ) : ℂ)) s (s - 2) 1 zero_le_one
    (fun μ ↦ by simp) (fun n k ↦ by simp) (normWeight_dxx_le s)

@[simp] theorem waveDxx_coeff (s : ℝ) (u : WaveX s) (μ : Fin 2 → ℤ) :
    (waveDxx s u).1.coeff μ = ((-( (μ 1 : ℝ) ^ 2) : ℝ) : ℂ) * u.1.coeff μ := rfl
/-- Contraction bound `‖waveDxx s u‖ ≤ ‖u‖`. -/
theorem norm_waveDxx_le (s : ℝ) (u : WaveX s) : ‖waveDxx s u‖ ≤ ‖u‖ :=
  (norm_waveX_op_le zero_le_one (waveDxx s) _ (waveDxx_coeff s) (normWeight_dxx_le s) u).trans_eq
    (one_mul _)
@[simp] theorem waveDxx_cosSinMode (s : ℝ) (n k : ℤ) :
    waveDxx s (cosSinMode s n k) = -((k : ℝ) ^ 2) • cosSinMode (s - 2) n k := by
  simpa using waveX_op_cosSinMode (waveDxx s) (fun μ ↦ ((-( (μ 1 : ℝ) ^ 2) : ℝ) : ℂ))
    (waveDxx_coeff s) (fun n k ↦ by simp) n k (-((k : ℝ) ^ 2)) 0 (by simp) (by simp)
@[simp] theorem waveDxx_sinSinMode (s : ℝ) (n k : ℤ) :
    waveDxx s (sinSinMode s n k) = -((k : ℝ) ^ 2) • sinSinMode (s - 2) n k := by
  simpa using waveX_op_sinSinMode (waveDxx s) (fun μ ↦ ((-( (μ 1 : ℝ) ^ 2) : ℝ) : ℂ))
    (waveDxx_coeff s) (fun n k ↦ by simp) n k (-((k : ℝ) ^ 2)) 0 (by simp) (by simp)

/-- Spatial second-derivative operator `∂_x² : WaveV s →L[ℝ] WaveV (s - 2)` on `WaveV`. -/
def waveDxxV (s : ℝ) : WaveV s →L[ℝ] WaveV (s - 2) :=
  waveVMultiplier (fun μ ↦ ((-( (μ 1 : ℝ) ^ 2) : ℝ) : ℂ)) s (s - 2) 1 zero_le_one
    (fun μ ↦ by simp) (fun n k ↦ by simp) (fun μ _ ↦ normWeight_dxx_le s μ)

@[simp] theorem waveDxxV_coeff (s : ℝ) (v : WaveV s) (μ : Fin 2 → ℤ) :
    (waveDxxV s v).1.coeff μ = ((-( (μ 1 : ℝ) ^ 2) : ℝ) : ℂ) * v.1.coeff μ := rfl
@[simp] theorem waveVToX_waveDxxV (s : ℝ) (v : WaveV s) :
    waveVToX (s - 2) (waveDxxV s v) = waveDxx s (waveVToX s v) := by ext μ; simp
@[simp] theorem projV_waveDxx (s : ℝ) (u : WaveX s) :
    projV (s - 2) (waveDxx s u) = waveDxxV s (projV s u) := by
  ext μ; simp only [projV_apply_coeff, waveDxx_coeff, waveDxxV_coeff]; split_ifs <;> simp

/-- Second time-derivative weight bound `normWeight (s - 2) μ * ‖-μ₀²‖ ≤ normWeight s μ`. -/
theorem normWeight_dtt_le (s : ℝ) (μ : Fin 2 → ℤ) :
    PeriodicBox.normWeight box2PiLen (s - 2) μ * ‖((-( (μ 0 : ℝ) ^ 2) : ℝ) : ℂ)‖ ≤
      1 * PeriodicBox.normWeight box2PiLen s μ :=
  normWeight_mul_rpow_le (fun m ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg _), one_mul]
    exact fst_sq_le_rpow_two m) μ

/-- Second time-derivative operator `∂_t² : WaveX s →L[ℝ] WaveX (s - 2)`. -/
def waveDtt (s : ℝ) : WaveX s →L[ℝ] WaveX (s - 2) :=
  waveXMultiplier (fun μ ↦ ((-( (μ 0 : ℝ) ^ 2) : ℝ) : ℂ)) s (s - 2) 1 zero_le_one
    (fun μ ↦ by simp) (fun _ _ ↦ rfl) (normWeight_dtt_le s)

@[simp] theorem waveDtt_coeff (s : ℝ) (u : WaveX s) (μ : Fin 2 → ℤ) :
    (waveDtt s u).1.coeff μ = ((-( (μ 0 : ℝ) ^ 2) : ℝ) : ℂ) * u.1.coeff μ := rfl

/-- Contraction bound `‖waveDtt s u‖ ≤ ‖u‖`. -/
theorem norm_waveDtt_le (s : ℝ) (u : WaveX s) : ‖waveDtt s u‖ ≤ ‖u‖ :=
  (norm_waveX_op_le zero_le_one (waveDtt s) _ (waveDtt_coeff s) (normWeight_dtt_le s) u).trans_eq
    (one_mul _)

/-- Identification of `waveDtt s u` with iterated `waveDt (s - 1) (waveDt s u)`. -/
theorem waveDt_waveDt_eq (s : ℝ) (u : WaveX s) :
    waveXInclusion (by linarith : s - 2 ≤ (s - 1) - 1) (waveDt (s - 1) (waveDt s u)) =
      waveDtt s u := by
  ext μ; simp only [waveXInclusion_coe, PeriodicBox.inclusion_coeff, waveDt_coeff, waveDtt_coeff,
    Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_intCast]
  ring_nf; rw [Complex.I_sq]; ring

/-- Mixed derivative weight bound `normWeight (s - 3) μ * ‖-i μ₀ μ₁²‖ ≤ normWeight s μ`. -/
theorem normWeight_dtxx_le (s : ℝ) (μ : Fin 2 → ℤ) :
    PeriodicBox.normWeight box2PiLen (s - 3) μ *
        ‖-Complex.I * (μ 0 : ℂ) * (((μ 1 : ℝ) ^ 2 : ℝ) : ℂ)‖ ≤
      1 * PeriodicBox.normWeight box2PiLen s μ :=
  normWeight_mul_rpow_le
    (φ := fun m ↦ -Complex.I * (m 0 : ℂ) * (((m 1 : ℝ) ^ 2 : ℝ) : ℂ)) (r := 3) (C := 1)
    (fun m ↦ by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_intCast,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (m 1 : ℝ)), one_mul]
      exact abs_fst_mul_snd_sq_le_rpow_three m) μ

/-- Mixed Kelvin--Voigt damping operator `∂_t ∂_x² : WaveX s →L[ℝ] WaveX (s - 3)`. -/
def waveDtxx (s : ℝ) : WaveX s →L[ℝ] WaveX (s - 3) :=
  waveXMultiplier (fun μ ↦ -Complex.I * (μ 0 : ℂ) * (((μ 1 : ℝ) ^ 2 : ℝ) : ℂ)) s (s - 3) 1
    zero_le_one
    (fun μ ↦ by
      simp only [Pi.neg_apply, Int.cast_neg, neg_sq, map_mul, map_neg, Complex.conj_I,
        Complex.conj_ofReal, map_intCast]; ring)
    (fun n k ↦ by simp) (normWeight_dtxx_le s)

@[simp] theorem waveDtxx_coeff (s : ℝ) (u : WaveX s) (μ : Fin 2 → ℤ) :
    (waveDtxx s u).1.coeff μ =
      -Complex.I * (μ 0 : ℂ) * (((μ 1 : ℝ) ^ 2 : ℝ) : ℂ) * u.1.coeff μ := rfl

/-- Contraction bound `‖waveDtxx s u‖ ≤ ‖u‖`. -/
theorem norm_waveDtxx_le (s : ℝ) (u : WaveX s) : ‖waveDtxx s u‖ ≤ ‖u‖ :=
  (norm_waveX_op_le zero_le_one (waveDtxx s) _ (waveDtxx_coeff s) (normWeight_dtxx_le s)
    u).trans_eq (one_mul _)

/-- Identification of `waveDtxx s u` with `waveDt (s - 2) (waveDxx s u)`. -/
theorem waveDt_waveDxx_eq (s : ℝ) (u : WaveX s) :
    waveXInclusion (by linarith : s - 3 ≤ (s - 2) - 1) (waveDt (s - 2) (waveDxx s u)) =
      waveDtxx s u := by
  ext μ; simp only [waveXInclusion_coe, PeriodicBox.inclusion_coeff, waveDt_coeff,
    waveDxx_coeff, waveDtxx_coeff, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_intCast]
  ring

/-- Complex Fourier symbol `ϑ(n, k, m, ω, α) = k² + m - ω² n² + i ω α n k²` of `L_{ω, α}`. -/
def linWaveSymbol (m ω α : ℝ) (μ : Fin 2 → ℤ) : ℂ :=
  (((μ 1 : ℝ) ^ 2 + m - ω ^ 2 * (μ 0 : ℝ) ^ 2 : ℝ) : ℂ) +
    Complex.I * ((ω * α * (μ 0 : ℝ) * (μ 1 : ℝ) ^ 2 : ℝ) : ℂ)

theorem linWaveSymbol_def (m ω α : ℝ) (μ : Fin 2 → ℤ) :
    linWaveSymbol m ω α μ = (((μ 1 : ℝ) ^ 2 + m - ω ^ 2 * (μ 0 : ℝ) ^ 2 : ℝ) : ℂ) +
      Complex.I * ((ω * α * (μ 0 : ℝ) * (μ 1 : ℝ) ^ 2 : ℝ) : ℂ) := rfl

@[simp] theorem linWaveSymbol_re (m ω α : ℝ) (μ : Fin 2 → ℤ) :
    (linWaveSymbol m ω α μ).re = (μ 1 : ℝ) ^ 2 + m - ω ^ 2 * (μ 0 : ℝ) ^ 2 := by
  rw [linWaveSymbol_def, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
@[simp] theorem linWaveSymbol_im (m ω α : ℝ) (μ : Fin 2 → ℤ) :
    (linWaveSymbol m ω α μ).im = ω * α * (μ 0 : ℝ) * (μ 1 : ℝ) ^ 2 := by
  rw [linWaveSymbol_def, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
@[simp] theorem linWaveSymbol_neg (m ω α : ℝ) (μ : Fin 2 → ℤ) :
    starRingEnd ℂ (linWaveSymbol m ω α (-μ)) = linWaveSymbol m ω α μ := by
  rw [linWaveSymbol_def, linWaveSymbol_def]
  simp only [Pi.neg_apply, Int.cast_neg, neg_sq, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I]; push_cast; ring
@[simp] theorem linWaveSymbol_neg_snd (m ω α : ℝ) (n k : ℤ) :
    linWaveSymbol m ω α ![n, -k] = linWaveSymbol m ω α ![n, k] := by
  rw [linWaveSymbol_def, linWaveSymbol_def]; simp

/-- Squared modulus `|ϑ(n, k, m, ω, α)|² = (k² + m - ω² n²)² + ω² α² n² k⁴`. -/
theorem normSq_linWaveSymbol (m ω α : ℝ) (μ : Fin 2 → ℤ) :
    ‖linWaveSymbol m ω α μ‖ ^ 2 =
      ((μ 1 : ℝ) ^ 2 + m - ω ^ 2 * (μ 0 : ℝ) ^ 2) ^ 2 +
        (ω * α * (μ 0 : ℝ) * (μ 1 : ℝ) ^ 2) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, linWaveSymbol_re, linWaveSymbol_im,
    ← sq, ← sq]

/-- Symbol growth bound for `linWaveSymbol m ω α`. -/
theorem norm_linWaveSymbol_le (m ω α : ℝ) (μ : Fin 2 → ℤ) :
    ‖linWaveSymbol m ω α μ‖ ≤
      (1 + |m| + ω ^ 2 + |ω * α|) * (1 + (μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2) ^ ((3 : ℝ) / 2) := by
  let W : ℝ := 1 + (μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2
  have h1 : (1 : ℝ) ≤ W := by
    change 1 ≤ 1 + (μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2
    linarith [sq_nonneg (μ 0 : ℝ), sq_nonneg (μ 1 : ℝ)]
  have hW1 : 1 ≤ W ^ ((3 : ℝ) / 2) := Real.one_le_rpow h1 (by norm_num)
  have hW2 : W ^ ((2 : ℝ) / 2) ≤ W ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hk2 : (μ 1 : ℝ) ^ 2 ≤ W ^ ((3 : ℝ) / 2) := (snd_sq_le_rpow_two μ).trans hW2
  have hn2 : (μ 0 : ℝ) ^ 2 ≤ W ^ ((3 : ℝ) / 2) := (fst_sq_le_rpow_two μ).trans hW2
  have hnk : |(μ 0 : ℝ)| * (μ 1 : ℝ) ^ 2 ≤ W ^ ((3 : ℝ) / 2) := abs_fst_mul_snd_sq_le_rpow_three μ
  have hre : |(linWaveSymbol m ω α μ).re| ≤ (μ 1 : ℝ) ^ 2 + |m| + ω ^ 2 * (μ 0 : ℝ) ^ 2 := by
    rw [linWaveSymbol_re]
    calc |(μ 1 : ℝ) ^ 2 + m - ω ^ 2 * (μ 0 : ℝ) ^ 2|
        ≤ |(μ 1 : ℝ) ^ 2 + m| + |ω ^ 2 * (μ 0 : ℝ) ^ 2| := abs_sub _ _
      _ ≤ (|(μ 1 : ℝ) ^ 2| + |m|) + (|ω ^ 2| * |(μ 0 : ℝ) ^ 2|) :=
          add_le_add (abs_add_le _ _) (abs_mul _ _).le
      _ = (μ 1 : ℝ) ^ 2 + |m| + ω ^ 2 * (μ 0 : ℝ) ^ 2 := by
          rw [abs_of_nonneg (sq_nonneg (μ 1 : ℝ)), abs_of_nonneg (sq_nonneg ω),
            abs_of_nonneg (sq_nonneg (μ 0 : ℝ))]
  have him : |(linWaveSymbol m ω α μ).im| = |ω * α| * (|(μ 0 : ℝ)| * (μ 1 : ℝ) ^ 2) := by
    rw [linWaveSymbol_im, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (μ 1 : ℝ)), mul_assoc]
  calc ‖linWaveSymbol m ω α μ‖
      ≤ |(linWaveSymbol m ω α μ).re| + |(linWaveSymbol m ω α μ).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ ((μ 1 : ℝ) ^ 2 + |m| + ω ^ 2 * (μ 0 : ℝ) ^ 2) +
          |ω * α| * (|(μ 0 : ℝ)| * (μ 1 : ℝ) ^ 2) := add_le_add hre him.le
    _ ≤ W ^ ((3 : ℝ) / 2) + |m| * W ^ ((3 : ℝ) / 2) + ω ^ 2 * W ^ ((3 : ℝ) / 2) +
          |ω * α| * W ^ ((3 : ℝ) / 2) := by
        gcongr; exact le_mul_of_one_le_right (abs_nonneg m) hW1
    _ = (1 + |m| + ω ^ 2 + |ω * α|) * W ^ ((3 : ℝ) / 2) := by ring

/-- Weighted Fourier bound for `linWaveSymbol m ω α`. -/
theorem normWeight_linWave_le (m ω α s : ℝ) (μ : Fin 2 → ℤ) :
    PeriodicBox.normWeight box2PiLen (s - 3) μ * ‖linWaveSymbol m ω α μ‖ ≤
      (1 + |m| + ω ^ 2 + |ω * α|) * PeriodicBox.normWeight box2PiLen s μ :=
  normWeight_mul_rpow_le (norm_linWaveSymbol_le m ω α) μ

/-- Linearized damped wave operator
`L_{ω, α} u = ω² ∂_t² u - ∂_x² u - ω α ∂_t ∂_x² u + m u : WaveX s →L[ℝ] WaveX (s - 3)`. -/
def linWaveOp (m ω α s : ℝ) : WaveX s →L[ℝ] WaveX (s - 3) :=
  waveXMultiplier (linWaveSymbol m ω α) s (s - 3) (1 + |m| + ω ^ 2 + |ω * α|)
    (by positivity) (linWaveSymbol_neg m ω α) (linWaveSymbol_neg_snd m ω α)
    (normWeight_linWave_le m ω α s)

@[simp] theorem linWaveOp_coeff (m ω α s : ℝ) (u : WaveX s) (μ : Fin 2 → ℤ) :
    (linWaveOp m ω α s u).1.coeff μ = linWaveSymbol m ω α μ * u.1.coeff μ := rfl

/-- Boundedness of `linWaveOp m ω α s : WaveX s →L[ℝ] WaveX (s - 3)`. -/
theorem norm_linWaveOp_le (m ω α s : ℝ) (u : WaveX s) :
    ‖linWaveOp m ω α s u‖ ≤ (1 + |m| + ω ^ 2 + |ω * α|) * ‖u‖ :=
  norm_waveX_op_le (by positivity) (linWaveOp m ω α s) _ (linWaveOp_coeff m ω α s)
    (normWeight_linWave_le m ω α s) u

/-- Differential operator identity `L_{ω, α} u = ω² ∂_t² u - ∂_x² u - ω α ∂_t ∂_x² u + m u`. -/
theorem linWaveOp_eq_diff (m ω α s : ℝ) (u : WaveX s) :
    linWaveOp m ω α s u =
      (ω ^ 2) • waveXInclusion (by linarith : s - 3 ≤ s - 2) (waveDtt s u) -
        waveXInclusion (by linarith : s - 3 ≤ s - 2) (waveDxx s u) -
        (ω * α) • waveDtxx s u +
        m • waveXInclusion (by linarith : s - 3 ≤ s) u := by
  ext μ
  simp only [linWaveOp_coeff, linWaveSymbol_def, Submodule.coe_add, Submodule.coe_sub,
    SetLike.val_smul, PeriodicBox.add_coeff, PeriodicBox.sub_coeff, PeriodicBox.real_smul_coeff,
    waveXInclusion_coe, PeriodicBox.inclusion_coeff, waveDtt_coeff, waveDxx_coeff, waveDtxx_coeff]
  push_cast; ring

/-- Compatibility of `linWaveOp` with Sobolev inclusions on `WaveX`. -/
theorem linWaveOp_comm_inclusion (m ω α : ℝ) {r s : ℝ} (h : r ≤ s) (u : WaveX s) :
    waveXInclusion (by linarith : r - 3 ≤ s - 3) (linWaveOp m ω α s u) =
      linWaveOp m ω α r (waveXInclusion h u) := by ext μ; simp

/-- Action of `L_{ω, α}` on `cos(t) sin(x)`:
`L_{ω, α}(cos(t) sin(x)) = (1 - ω² + m) cos(t) sin(x) - ω α sin(t) sin(x)`. -/
theorem linWaveOp_cosSinMode_one_one (m ω α s : ℝ) :
    linWaveOp m ω α s (cosSinMode s 1 1) =
      (1 - ω ^ 2 + m) • cosSinMode (s - 3) 1 1 - (ω * α) • sinSinMode (s - 3) 1 1 :=
  waveX_op_cosSinMode (linWaveOp m ω α s) (linWaveSymbol m ω α) (linWaveOp_coeff m ω α s)
    (linWaveSymbol_neg_snd m ω α) 1 1 (1 - ω ^ 2 + m) (ω * α)
    (by rw [linWaveSymbol_def]; simp; ring) (by rw [linWaveSymbol_def]; simp; ring)

/-- Action of `L_{ω, α}` on `sin(t) sin(x)`:
`L_{ω, α}(sin(t) sin(x)) = (1 - ω² + m) sin(t) sin(x) + ω α cos(t) sin(x)`. -/
theorem linWaveOp_sinSinMode_one_one (m ω α s : ℝ) :
    linWaveOp m ω α s (sinSinMode s 1 1) =
      (1 - ω ^ 2 + m) • sinSinMode (s - 3) 1 1 + (ω * α) • cosSinMode (s - 3) 1 1 :=
  waveX_op_sinSinMode (linWaveOp m ω α s) (linWaveSymbol m ω α) (linWaveOp_coeff m ω α s)
    (linWaveSymbol_neg_snd m ω α) 1 1 (1 - ω ^ 2 + m) (ω * α)
    (by rw [linWaveSymbol_def]; simp; ring) (by rw [linWaveSymbol_def]; simp; ring)

/-- At criticality `ω = √(1 + m)` (`-1 ≤ m`), `α = 0`, `cos(t) sin(x)` lies in `ker L_{ω₁, 0}`.
-/
@[simp] theorem linWaveOp_crit_cosSinMode_one_one {m : ℝ} (hm : -1 ≤ m) (s : ℝ) :
    linWaveOp m (Real.sqrt (1 + m)) 0 s (cosSinMode s 1 1) = 0 := by
  rw [linWaveOp_cosSinMode_one_one, Real.sq_sqrt (by linarith), mul_zero, zero_smul, sub_zero,
    show 1 - (1 + m) + m = 0 by ring, zero_smul]

/-- At criticality `ω = √(1 + m)` (`-1 ≤ m`), `α = 0`, `sin(t) sin(x)` lies in `ker L_{ω₁, 0}`.
-/
@[simp] theorem linWaveOp_crit_sinSinMode_one_one {m : ℝ} (hm : -1 ≤ m) (s : ℝ) :
    linWaveOp m (Real.sqrt (1 + m)) 0 s (sinSinMode s 1 1) = 0 := by
  rw [linWaveOp_sinSinMode_one_one, Real.sq_sqrt (by linarith), mul_zero, zero_smul, add_zero,
    show 1 - (1 + m) + m = 0 by ring, zero_smul]

/-- For irrational `m ≥ -1`, `linWaveSymbol m (√(1 + m)) 0 μ = 0 ↔ isKernelMode μ`. -/
theorem linWaveSymbol_crit_eq_zero_iff {m : ℝ} (hm : -1 ≤ m) (hm_irr : Irrational m)
    (μ : Fin 2 → ℤ) : linWaveSymbol m (Real.sqrt (1 + m)) 0 μ = 0 ↔ isKernelMode μ := by
  rw [linWaveSymbol_def, mul_zero, zero_mul, zero_mul, Complex.ofReal_zero, mul_zero, add_zero,
    Complex.ofReal_eq_zero, Real.sq_sqrt (by linarith)]
  constructor
  · intro h
    by_cases hn1 : μ 0 = 1 ∨ μ 0 = -1
    · have hsq1 : (μ 0 : ℝ) ^ 2 = 1 := by rcases hn1 with h0 | h0 <;> simp [h0]
      rw [hsq1, mul_one] at h
      exact ⟨hn1, sq_eq_one_iff.1 (by exact_mod_cast (by linarith : ((μ 1 : ℝ) ^ 2) = 1))⟩
    · have hne : (μ 0 : ℝ) ^ 2 - 1 ≠ 0 := fun h0 ↦
        hn1 (sq_eq_one_iff.1 (by exact_mod_cast (by linarith : ((μ 0 : ℝ) ^ 2) = 1)))
      have hm_eq : (((((μ 1 : ℤ) ^ 2 - (μ 0 : ℤ) ^ 2 : ℤ) : ℚ) /
          (((μ 0 : ℤ) ^ 2 - 1 : ℤ) : ℚ) : ℚ) : ℝ) = m := by
        push_cast; exact ((eq_div_iff hne).2 (by linarith)).symm
      exact False.elim (hm_irr ⟨_, hm_eq⟩)
  · rintro ⟨h0 | h0, h1 | h1⟩ <;> simp [h0, h1]

/-- Kernel characterization in `WaveX s`: for irrational `m ≥ -1`, every solution to
`L_{√(1 + m), 0} u = 0` has vanishing `WaveV s` projection. -/
theorem projV_eq_zero_of_linWaveOp_crit_eq_zero {m : ℝ} (hm : -1 ≤ m)
    (hm_irr : Irrational m) {s : ℝ} {u : WaveX s}
    (hu : linWaveOp m (Real.sqrt (1 + m)) 0 s u = 0) : projV s u = 0 := by
  ext μ; simp only [projV_apply_coeff, Submodule.coe_zero, PeriodicBox.zero_coeff]
  split_ifs with hker
  · rfl
  · have hc := congrArg (fun w : WaveX (s - 3) ↦ w.1.coeff μ) hu
    simp only [linWaveOp_coeff, Submodule.coe_zero, PeriodicBox.zero_coeff, mul_eq_zero] at hc
    exact hc.resolve_left fun hs ↦ hker ((linWaveSymbol_crit_eq_zero_iff hm hm_irr μ).1 hs)

/-- Full kernel characterization: for irrational `m ≥ -1`,
`L_{√(1 + m), 0} u = 0` in `WaveX s` iff `u ∈ Span {cos(t) sin(x), sin(t) sin(x)}`. -/
theorem linWaveOp_crit_eq_zero_iff {m : ℝ} (hm : -1 ≤ m) (hm_irr : Irrational m) {s : ℝ}
    (u : WaveX s) :
    linWaveOp m (Real.sqrt (1 + m)) 0 s u = 0 ↔
      ∃ a b : ℝ, u = a • cosSinMode s 1 1 + b • sinSinMode s 1 1 := by
  constructor
  · intro hu
    refine ⟨-4 * (u.1.coeff ![1, 1]).im, -4 * (u.1.coeff ![1, 1]).re, ?_⟩
    have hv := projV_eq_zero_of_linWaveOp_crit_eq_zero hm hm_irr hu
    simpa [hv] using waveX_decomp u
  · rintro ⟨a, b, rfl⟩
    simp [linWaveOp_crit_cosSinMode_one_one hm, linWaveOp_crit_sinSinMode_one_one hm]

/-- Restriction of the linearized damped wave operator to `WaveV`:
`L_{ω, α} : WaveV s →L[ℝ] WaveV (s - 3)`. -/
def linWaveOpV (m ω α s : ℝ) : WaveV s →L[ℝ] WaveV (s - 3) :=
  waveVMultiplier (linWaveSymbol m ω α) s (s - 3) (1 + |m| + ω ^ 2 + |ω * α|)
    (by positivity) (linWaveSymbol_neg m ω α) (linWaveSymbol_neg_snd m ω α)
    (fun μ _ ↦ normWeight_linWave_le m ω α s μ)

@[simp] theorem linWaveOpV_coeff (m ω α s : ℝ) (v : WaveV s) (μ : Fin 2 → ℤ) :
    (linWaveOpV m ω α s v).1.coeff μ = linWaveSymbol m ω α μ * v.1.coeff μ := rfl

/-- Boundedness of `linWaveOpV m ω α s : WaveV s →L[ℝ] WaveV (s - 3)`. -/
theorem norm_linWaveOpV_le (m ω α s : ℝ) (v : WaveV s) :
    ‖linWaveOpV m ω α s v‖ ≤ (1 + |m| + ω ^ 2 + |ω * α|) * ‖v‖ :=
  norm_waveV_op_le (by positivity) (linWaveOpV m ω α s) _ (linWaveOpV_coeff m ω α s)
    (fun μ _ ↦ normWeight_linWave_le m ω α s μ) v

@[simp] theorem waveVToX_linWaveOpV (m ω α s : ℝ) (v : WaveV s) :
    waveVToX (s - 3) (linWaveOpV m ω α s v) = linWaveOp m ω α s (waveVToX s v) := by ext μ; simp

@[simp] theorem projV_linWaveOp (m ω α s : ℝ) (u : WaveX s) :
    projV (s - 3) (linWaveOp m ω α s u) = linWaveOpV m ω α s (projV s u) := by
  ext μ; simp only [projV_apply_coeff, linWaveOp_coeff, linWaveOpV_coeff]; split_ifs <;> simp

/-- Compatibility of `linWaveOpV` with Sobolev inclusions on `WaveV`. -/
theorem linWaveOpV_comm_inclusion (m ω α : ℝ) {r s : ℝ} (h : r ≤ s) (v : WaveV s) :
    waveVInclusion (by linarith : r - 3 ≤ s - 3) (linWaveOpV m ω α s v) =
      linWaveOpV m ω α r (waveVInclusion h v) := by ext μ; simp

end DifferentialOperators

/-! ### 3. Real Fourier Synthesis, Dirichlet Boundary Conditions, and Classical PDE -/
section RealSynthesis

/-- Pointwise real-valued Fourier synthesis `evalReal u p = Re (eval (0, 0) (2π, 2π) u p)`. -/
def evalReal {s : ℝ} (u : WaveX s) (p : Fin 2 → ℝ) : ℝ :=
  (PeriodicBox.eval box2PiZero box2PiLen (toSubBox u.1) p).re

theorem evalReal_def {s : ℝ} (u : WaveX s) (p : Fin 2 → ℝ) :
    evalReal u p = (PeriodicBox.eval box2PiZero box2PiLen (toSubBox u.1) p).re := rfl

/-- Complex coercion of `evalReal u p` recovers `PeriodicBox.eval` since `conj u = u`. -/
@[simp] theorem ofReal_evalReal {s : ℝ} (u : WaveX s) (p : Fin 2 → ℝ) :
    ((evalReal u p : ℝ) : ℂ) = PeriodicBox.eval box2PiZero box2PiLen (toSubBox u.1) p := by
  have hconj : PeriodicBox.conj (toSubBox u.1) = toSubBox u.1 := by
    ext m
    have hu := congrArg (fun w : PeriodicBox.PeriodicBoxSobolev box2PiLen s ↦ w.coeff m) u.2.1
    rw [PeriodicBox.conj_coeff, toSubBox_coeff, toSubBox_coeff]
    simpa [PeriodicBox.conj_coeff] using hu
  have hc := PeriodicBox.eval_conj box2PiZero box2PiLen (toSubBox u.1) p
  rw [hconj] at hc
  exact Complex.ext rfl (Complex.conj_eq_iff_im.1 hc.symm).symm

@[simp] theorem evalReal_zero (s : ℝ) (p : Fin 2 → ℝ) : evalReal (0 : WaveX s) p = 0 := by
  simp [evalReal_def]
theorem evalReal_add {s : ℝ} (hs : 1 < s) (u v : WaveX s) (p : Fin 2 → ℝ) :
    evalReal (u + v) p = evalReal u p + evalReal v p := by
  simp only [evalReal_def, Submodule.coe_add, toSubBox_add]
  rw [PeriodicBox.eval_add box2PiZero box2PiLen (by norm_num; exact hs)]; rfl
theorem evalReal_sub {s : ℝ} (hs : 1 < s) (u v : WaveX s) (p : Fin 2 → ℝ) :
    evalReal (u - v) p = evalReal u p - evalReal v p := by
  simp only [evalReal_def, Submodule.coe_sub, toSubBox_sub]
  rw [PeriodicBox.eval_sub box2PiZero box2PiLen (by norm_num; exact hs)]; rfl
@[simp] theorem evalReal_neg {s : ℝ} (u : WaveX s) (p : Fin 2 → ℝ) :
    evalReal (-u) p = -evalReal u p := by
  simp only [evalReal_def, Submodule.coe_neg, toSubBox_neg]; rw [PeriodicBox.eval_neg]; rfl
@[simp] theorem evalReal_real_smul {s : ℝ} (c : ℝ) (u : WaveX s) (p : Fin 2 → ℝ) :
    evalReal (c • u) p = c * evalReal u p := by
  simp only [evalReal_def, SetLike.val_smul, ← Complex.coe_smul]
  rw [toSubBox_smul, PeriodicBox.eval_smul]; simp
@[simp] theorem evalReal_inclusion {r s : ℝ} (h : r ≤ s) (u : WaveX s) (p : Fin 2 → ℝ) :
    evalReal (waveXInclusion h u) p = evalReal u p := by
  rw [evalReal_def, evalReal_def, waveXInclusion_coe]
  have heq : toSubBox (PeriodicBox.inclusion h u.1) = PeriodicBox.inclusion h (toSubBox u.1) := by
    ext k; rw [toSubBox_coeff, PeriodicBox.inclusion_coeff, PeriodicBox.inclusion_coeff,
      toSubBox_coeff]
  rw [heq, PeriodicBox.eval_inclusion]

/-- Pointwise uniform bound `|evalReal u p| ≤ embeddingConst box2PiLen s * ‖u‖` for `1 < s`. -/
theorem abs_evalReal_le {s : ℝ} (hs : 1 < s) (u : WaveX s) (p : Fin 2 → ℝ) :
    |evalReal u p| ≤ PeriodicBox.embeddingConst box2PiLen s * ‖u‖ := by
  rw [evalReal_def]
  have h1 := Complex.abs_re_le_norm (PeriodicBox.eval box2PiZero box2PiLen (toSubBox u.1) p)
  have h2 := PeriodicBox.norm_eval_le box2PiZero box2PiLen
    (by norm_num; exact hs : (2 : ℝ) / 2 < s) (toSubBox u.1) p
  rw [norm_toSubBox, box2PiLen_sub_box2PiZero] at h2
  exact h1.trans h2

/-- Pointwise power compatibility `evalReal (waveOddPow hs n hn u) q = (evalReal u q) ^ n`. -/
@[simp] theorem evalReal_waveOddPow {s : ℝ} (hs : 1 < s) (n : ℕ) (hn : Odd n) (u : WaveX s)
    (q : Fin 2 → ℝ) : evalReal (waveOddPow hs n hn u) q = evalReal u q ^ n := by
  apply Complex.ofReal_injective
  rw [ofReal_evalReal, eval_waveOddPow, ← ofReal_evalReal, Complex.ofReal_pow]

private lemma ofReal_cos_exp (θ : ℝ) :
    (Real.cos θ : ℂ) = (Complex.exp (Complex.I * θ) + Complex.exp (-Complex.I * θ)) / 2 := by
  have hp := Complex.exp_mul_I (θ : ℂ); have hm := Complex.exp_mul_I (-θ : ℂ)
  rw [mul_comm (θ : ℂ) Complex.I] at hp
  rw [mul_comm (-θ : ℂ) Complex.I, mul_neg, ← neg_mul] at hm
  simp only [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos] at hp hm ⊢
  rw [hp, hm]; ring

private lemma ofReal_sin_exp (θ : ℝ) : (Real.sin θ : ℂ) =
    (Complex.exp (Complex.I * θ) - Complex.exp (-Complex.I * θ)) / (2 * Complex.I) := by
  have hp := Complex.exp_mul_I (θ : ℂ); have hm := Complex.exp_mul_I (-θ : ℂ)
  rw [mul_comm (θ : ℂ) Complex.I] at hp
  rw [mul_comm (-θ : ℂ) Complex.I, mul_neg, ← neg_mul] at hm
  simp only [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin] at hp hm ⊢
  rw [hp, hm]; have hi := Complex.I_ne_zero; field_simp [hi]; ring

private lemma eval_four_single (s : ℝ) (hs : (2 : ℝ) / 2 < s) (n k : ℤ) (a b c d : ℂ)
    (t x : ℝ) :
    PeriodicBox.eval box2PiZero box2PiLen
      (PeriodicBox.single (fun j ↦ box2PiLen j - box2PiZero j) s ![n, k] a +
        PeriodicBox.single (fun j ↦ box2PiLen j - box2PiZero j) s ![n, -k] b +
        PeriodicBox.single (fun j ↦ box2PiLen j - box2PiZero j) s ![-n, k] c +
        PeriodicBox.single (fun j ↦ box2PiLen j - box2PiZero j) s ![-n, -k] d) ![t, x] =
      a * (Complex.exp (Complex.I * ((n : ℝ) * t : ℝ)) *
          Complex.exp (Complex.I * ((k : ℝ) * x : ℝ))) +
        b * (Complex.exp (Complex.I * ((n : ℝ) * t : ℝ)) *
          Complex.exp (-Complex.I * ((k : ℝ) * x : ℝ))) +
        c * (Complex.exp (-Complex.I * ((n : ℝ) * t : ℝ)) *
          Complex.exp (Complex.I * ((k : ℝ) * x : ℝ))) +
        d * (Complex.exp (-Complex.I * ((n : ℝ) * t : ℝ)) *
          Complex.exp (-Complex.I * ((k : ℝ) * x : ℝ))) := by
  rw [PeriodicBox.eval_add _ _ hs, PeriodicBox.eval_add _ _ hs, PeriodicBox.eval_add _ _ hs,
    PeriodicBox.eval_single, PeriodicBox.eval_single, PeriodicBox.eval_single,
    PeriodicBox.eval_single, boxChar_box2Pi, boxChar_box2Pi, boxChar_box2Pi, boxChar_box2Pi]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg, neg_mul]
  rw [show Complex.exp (Complex.I * (((n : ℝ) * t + (k : ℝ) * x : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((n : ℝ) * t : ℝ)) * Complex.exp (Complex.I * ((k : ℝ) * x : ℝ)) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring,
    show Complex.exp (Complex.I * (((n : ℝ) * t + -((k : ℝ) * x) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((n : ℝ) * t : ℝ)) * Complex.exp (-Complex.I * ((k : ℝ) * x : ℝ)) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring,
    show Complex.exp (Complex.I * ((-((n : ℝ) * t) + (k : ℝ) * x : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((n : ℝ) * t : ℝ)) * Complex.exp (Complex.I * ((k : ℝ) * x : ℝ)) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring,
    show Complex.exp (Complex.I * ((-((n : ℝ) * t) + -((k : ℝ) * x) : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((n : ℝ) * t : ℝ)) *
        Complex.exp (-Complex.I * ((k : ℝ) * x : ℝ)) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]
  simp_rw [← neg_mul]

/-- Exact trigonometric formula `evalReal (cosSinMode s n k) ![t, x] = cos(n t) sin(k x)`. -/
@[simp] theorem evalReal_cosSinMode (s : ℝ) (n k : ℤ) (t x : ℝ) :
    evalReal (cosSinMode s n k) ![t, x] = Real.cos (n * t) * Real.sin (k * x) := by
  rw [← waveXInclusion_cosSinMode (le_max_left s 2) n k, evalReal_inclusion]
  apply Complex.ofReal_injective; rw [ofReal_evalReal]
  have hsub : toSubBox (cosSinMode (max s 2) n k).1 =
      PeriodicBox.single (fun j ↦ box2PiLen j - box2PiZero j) (max s 2) ![n, k]
          (-Complex.I / 4) +
        PeriodicBox.single (fun j ↦ box2PiLen j - box2PiZero j) (max s 2) ![n, -k]
          (Complex.I / 4) +
        PeriodicBox.single (fun j ↦ box2PiLen j - box2PiZero j) (max s 2) ![-n, k]
          (-Complex.I / 4) +
        PeriodicBox.single (fun j ↦ box2PiLen j - box2PiZero j) (max s 2) ![-n, -k]
          (Complex.I / 4) := by
    ext μ; rw [toSubBox_coeff, cosSinMode_coeff]
    simp only [PeriodicBox.add_coeff, PeriodicBox.single_coeff]
  rw [hsub, eval_four_single (max s 2) (by linarith [le_max_right s 2]),
    Complex.ofReal_mul (Real.cos _), ofReal_cos_exp, ofReal_sin_exp]
  push_cast; have hi := Complex.I_ne_zero; field_simp [hi]; ring_nf; rw [Complex.I_sq]; ring

/-- Exact trigonometric formula `evalReal (sinSinMode s n k) ![t, x] = sin(n t) sin(k x)`. -/
@[simp] theorem evalReal_sinSinMode (s : ℝ) (n k : ℤ) (t x : ℝ) :
    evalReal (sinSinMode s n k) ![t, x] = Real.sin (n * t) * Real.sin (k * x) := by
  rw [← waveXInclusion_sinSinMode (le_max_left s 2) n k, evalReal_inclusion]
  apply Complex.ofReal_injective; rw [ofReal_evalReal]
  have hsub : toSubBox (sinSinMode (max s 2) n k).1 =
      PeriodicBox.single (fun j ↦ box2PiLen j - box2PiZero j) (max s 2) ![n, k] (-1 / 4 : ℂ) +
        PeriodicBox.single (fun j ↦ box2PiLen j - box2PiZero j) (max s 2) ![n, -k] (1 / 4 : ℂ) +
        PeriodicBox.single (fun j ↦ box2PiLen j - box2PiZero j) (max s 2) ![-n, k] (1 / 4 : ℂ) +
        PeriodicBox.single (fun j ↦ box2PiLen j - box2PiZero j) (max s 2) ![-n, -k]
          (-1 / 4 : ℂ) := by
    ext μ; rw [toSubBox_coeff, sinSinMode_coeff]
    simp only [PeriodicBox.add_coeff, PeriodicBox.single_coeff]
  rw [hsub, eval_four_single (max s 2) (by linarith [le_max_right s 2]),
    Complex.ofReal_mul (Real.sin _), ofReal_sin_exp, ofReal_sin_exp]
  push_cast; have hi := Complex.I_ne_zero; field_simp [hi]; ring_nf; rw [Complex.I_sq]; ring

/-- Global `ContDiff ℝ m` regularity of `evalReal u` when `(m : ℝ) + 1 < s`. -/
theorem contDiff_evalReal {m : ℕ} {s : ℝ} (hs : (m : ℝ) + 1 < s) (u : WaveX s) :
    ContDiff ℝ m (evalReal u) :=
  Complex.reCLM.contDiff.comp <|
    PeriodicBox.contDiff_eval box2PiZero box2PiLen (by norm_num; linarith) (toSubBox u.1)

/-- `2π`-periodicity of `evalReal u` in both time and space. -/
theorem evalReal_periodic {s : ℝ} (u : WaveX s) (t x : ℝ) (n k : ℤ) :
    evalReal u ![t + (n : ℝ) * (2 * Real.pi), x + (k : ℝ) * (2 * Real.pi)] =
      evalReal u ![t, x] := by
  rw [evalReal_def, evalReal_def]
  have hper := PeriodicBox.eval_periodic box2PiZero_lt_box2PiLen (toSubBox u.1) ![t, x] ![n, k]
  have harg : (fun j : Fin 2 ↦ (![t, x] j : ℝ) + ((![n, k] j : ℤ) : ℝ) *
        (box2PiLen j - box2PiZero j)) =
      ![t + (n : ℝ) * (2 * Real.pi), x + (k : ℝ) * (2 * Real.pi)] := by
    ext i; fin_cases i <;> simp
  rw [harg] at hper; rw [hper]

/-- Spatial oddness of `evalReal u`: `evalReal u ![t, -x] = -evalReal u ![t, x]`. -/
theorem evalReal_neg_x {s : ℝ} (u : WaveX s) (t x : ℝ) :
    evalReal u ![t, -x] = -evalReal u ![t, x] := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_neg, ofReal_evalReal, ofReal_evalReal, PeriodicBox.eval_def,
    PeriodicBox.eval_def, ← tsum_neg]
  let swapX : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) :=
    ⟨fun m ↦ ![m 0, -m 1], fun m ↦ ![m 0, -m 1],
      fun m ↦ by ext i; fin_cases i <;> simp, fun m ↦ by ext i; fin_cases i <;> simp⟩
  rw [← swapX.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  have hm : m = ![m 0, m 1] := by ext i; fin_cases i <;> rfl
  have hcoeff : (toSubBox u.1).coeff (swapX m) = -(toSubBox u.1).coeff m := by
    calc (toSubBox u.1).coeff (swapX m) = u.1.coeff ![m 0, -m 1] := rfl
      _ = -u.1.coeff ![m 0, m 1] := u.2.2 (m 0) (m 1)
      _ = -(toSubBox u.1).coeff m := by rw [← hm]; rfl
  have hchar : PeriodicBox.boxChar box2PiZero box2PiLen (swapX m) ![t, -x] =
      PeriodicBox.boxChar box2PiZero box2PiLen m ![t, x] := by
    rw [boxChar_box2Pi, boxChar_box2Pi]; congr 2; simp [swapX]
  rw [hcoeff, hchar]; ring

/-- Dirichlet boundary condition at `x = 0`: `evalReal u ![t, 0] = 0`. -/
theorem evalReal_dirichlet_zero {s : ℝ} (u : WaveX s) (t : ℝ) : evalReal u ![t, 0] = 0 := by
  have h := evalReal_neg_x u t 0; rw [neg_zero] at h; linarith

/-- Dirichlet boundary condition at `x = π`: `evalReal u ![t, π] = 0`. -/
theorem evalReal_dirichlet_pi {s : ℝ} (u : WaveX s) (t : ℝ) : evalReal u ![t, Real.pi] = 0 := by
  have hneg := evalReal_neg_x u t Real.pi
  have hper := evalReal_periodic u t (-Real.pi) 0 1
  simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_one, one_mul] at hper
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hper; linarith

private lemma hasDerivAt_eval_t {s : ℝ} (hs : 2 < s) (u : WaveX s) (t x : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ PeriodicBox.eval box2PiZero box2PiLen (toSubBox u.1) ![τ, x])
      (PeriodicBox.eval box2PiZero box2PiLen (toSubBox (waveDt s u).1) ![t, x]) t := by
  have hcd := PeriodicBox.contDiff_eval box2PiZero box2PiLen (m := 1) (by norm_num; linarith)
    (toSubBox u.1)
  have hline : ContDiff ℝ 1 (fun τ : ℝ ↦ ![τ, x]) := by
    rw [contDiff_pi]; intro i; fin_cases i <;> [exact contDiff_id; exact contDiff_const]
  have hdiff : DifferentiableAt ℝ
      (fun τ : ℝ ↦ PeriodicBox.eval box2PiZero box2PiLen (toSubBox u.1) ![τ, x]) t :=
    ((hcd.comp hline).differentiable one_ne_zero).differentiableAt
  have hder := PeriodicBox.deriv_eval_update box2PiZero box2PiLen
    (by norm_num; linarith) (toSubBox u.1) ![t, x] 0
  have hupd (τ : ℝ) : Function.update ![t, x] 0 τ = ![τ, x] := by ext i; fin_cases i <;> rfl
  simp_rw [hupd, Matrix.cons_val_zero] at hder
  have hfreq (k : Fin 2 → ℤ) :
      PeriodicBox.freq (fun i ↦ box2PiLen i - box2PiZero i) k 0 = (k 0 : ℝ) := by
    rw [box2PiLen_sub_box2PiZero, freq_box2PiLen]
  have hrhs : (∑' k : Fin 2 → ℤ, Complex.I * (PeriodicBox.freq (fun i ↦ box2PiLen i -
        box2PiZero i) k 0 : ℂ) * ((toSubBox u.1).coeff k *
        PeriodicBox.boxChar box2PiZero box2PiLen k ![t, x])) =
      PeriodicBox.eval box2PiZero box2PiLen (toSubBox (waveDt s u).1) ![t, x] := by
    rw [PeriodicBox.eval_def]
    refine tsum_congr fun k ↦ ?_
    rw [hfreq k, toSubBox_coeff, toSubBox_coeff, waveDt_coeff]; push_cast; ring
  rw [hrhs] at hder; exact hder ▸ hdiff.hasDerivAt

/-- Exact first time partial derivative of `evalReal u` for `2 < s`. -/
theorem deriv_t_evalReal {s : ℝ} (hs : 2 < s) (u : WaveX s) (t x : ℝ) :
    deriv (fun τ : ℝ ↦ evalReal u ![τ, x]) t = evalReal (waveDt s u) ![t, x] := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_eval_t hs u t x)
  simpa [Function.comp_def, evalReal_def] using h.deriv

/-- Exact second time partial derivative of `evalReal u` for `3 < s`. -/
theorem iteratedDeriv_two_t_evalReal {s : ℝ} (hs : 3 < s) (u : WaveX s) (t x : ℝ) :
    iteratedDeriv 2 (fun τ : ℝ ↦ evalReal u ![τ, x]) t = evalReal (waveDtt s u) ![t, x] := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfn : deriv (fun σ : ℝ ↦ evalReal u ![σ, x]) = fun τ ↦ evalReal (waveDt s u) ![τ, x] :=
    funext fun τ ↦ deriv_t_evalReal (by linarith) u τ x
  rw [hfn, deriv_t_evalReal (by linarith) (waveDt s u) t x, ← waveDt_waveDt_eq s u,
    evalReal_inclusion]

/-- Exact second spatial partial derivative of `evalReal u` for `3 < s`. -/
theorem iteratedDeriv_two_x_evalReal {s : ℝ} (hs : 3 < s) (u : WaveX s) (t x : ℝ) :
    iteratedDeriv 2 (fun ξ : ℝ ↦ evalReal u ![t, ξ]) x = evalReal (waveDxx s u) ![t, x] := by
  have hcd := PeriodicBox.contDiff_eval box2PiZero box2PiLen (m := 2) (by norm_num; linarith)
    (toSubBox u.1)
  have hline : ContDiff ℝ 2 (fun ξ : ℝ ↦ ![t, ξ]) := by
    rw [contDiff_pi]; intro i; fin_cases i <;> [exact contDiff_const; exact contDiff_id]
  let g : ℝ → ℂ := fun ξ ↦ PeriodicBox.eval box2PiZero box2PiLen (toSubBox u.1) ![t, ξ]
  have hc2 : ContDiff ℝ 2 g := hcd.comp hline
  have h1 : deriv (fun ξ ↦ (g ξ).re) = fun ξ ↦ (deriv g ξ).re := funext fun ξ ↦ by
    simpa [Function.comp_def] using
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt ξ
        ((hc2.differentiable (by norm_num) ξ).hasDerivAt)).deriv
  have hg' : Differentiable ℝ (deriv g) :=
    ((contDiff_succ_iff_deriv.1 hc2).2.2).differentiable one_ne_zero
  have h2 : deriv (fun ξ ↦ (deriv g ξ).re) x = (deriv (deriv g) x).re := by
    simpa [Function.comp_def] using
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((hg' x).hasDerivAt)).deriv
  have hder := PeriodicBox.iteratedDeriv_two_eval_update box2PiZero box2PiLen
    (by norm_num; linarith) (toSubBox u.1) ![t, x] 1
  have hupd (ξ : ℝ) : Function.update ![t, x] 1 ξ = ![t, ξ] := by ext i; fin_cases i <;> rfl
  simp_rw [hupd, Matrix.cons_val_one, Matrix.cons_val_zero] at hder
  rw [iteratedDeriv_succ, iteratedDeriv_one] at hder
  have hfreq (k : Fin 2 → ℤ) :
      PeriodicBox.freq (fun i ↦ box2PiLen i - box2PiZero i) k 1 = (k 1 : ℝ) := by
    rw [box2PiLen_sub_box2PiZero, freq_box2PiLen]
  have hrhs : (∑' k : Fin 2 → ℤ, -((PeriodicBox.freq (fun i ↦ box2PiLen i -
        box2PiZero i) k 1 : ℂ) ^ 2) * ((toSubBox u.1).coeff k *
        PeriodicBox.boxChar box2PiZero box2PiLen k ![t, x])) =
      PeriodicBox.eval box2PiZero box2PiLen (toSubBox (waveDxx s u).1) ![t, x] := by
    rw [PeriodicBox.eval_def]
    refine tsum_congr fun k ↦ ?_
    rw [hfreq k, toSubBox_coeff, toSubBox_coeff, waveDxx_coeff]; push_cast; ring
  rw [hrhs] at hder
  change iteratedDeriv 2 (fun ξ ↦ (g ξ).re) x = _
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1, h2]; exact congrArg Complex.re hder

/-- Exact mixed derivative `∂_t ∂_x² (evalReal u) = evalReal (waveDtxx s u)` for `4 < s`. -/
theorem deriv_t_iteratedDeriv_two_x_evalReal {s : ℝ} (hs : 4 < s) (u : WaveX s) (t x : ℝ) :
    deriv (fun τ : ℝ ↦ iteratedDeriv 2 (fun ξ : ℝ ↦ evalReal u ![τ, ξ]) x) t =
      evalReal (waveDtxx s u) ![t, x] := by
  have hfn : (fun τ : ℝ ↦ iteratedDeriv 2 (fun ξ : ℝ ↦ evalReal u ![τ, ξ]) x) =
      fun τ ↦ evalReal (waveDxx s u) ![τ, x] :=
    funext fun τ ↦ iteratedDeriv_two_x_evalReal (by linarith) u τ x
  rw [hfn, deriv_t_evalReal (by linarith) (waveDxx s u) t x, ← waveDt_waveDxx_eq s u,
    evalReal_inclusion]

/-- Classical differential operator identity for `linWaveOp m ω α s` (`4 < s`). -/
theorem evalReal_linWaveOp_eq_classical (m ω α : ℝ) {s : ℝ} (hs : 4 < s) (u : WaveX s)
    (t x : ℝ) :
    evalReal (linWaveOp m ω α s u) ![t, x] =
      ω ^ 2 * iteratedDeriv 2 (fun τ : ℝ ↦ evalReal u ![τ, x]) t -
        iteratedDeriv 2 (fun ξ : ℝ ↦ evalReal u ![t, ξ]) x -
        ω * α * deriv (fun τ : ℝ ↦ iteratedDeriv 2 (fun ξ : ℝ ↦ evalReal u ![τ, ξ]) x) t +
        m * evalReal u ![t, x] := by
  rw [linWaveOp_eq_diff, evalReal_add (by linarith), evalReal_sub (by linarith),
    evalReal_sub (by linarith), evalReal_real_smul, evalReal_real_smul, evalReal_real_smul,
    evalReal_inclusion, evalReal_inclusion, evalReal_inclusion,
    iteratedDeriv_two_t_evalReal (by linarith), iteratedDeriv_two_x_evalReal (by linarith),
    deriv_t_iteratedDeriv_two_x_evalReal hs]

private lemma deriv_comp_const_mul {f : ℝ → ℝ} (hf : Differentiable ℝ f) (ω t : ℝ) :
    deriv (fun τ : ℝ ↦ f (ω * τ)) t = ω * deriv f (ω * t) := by
  have hc : HasDerivAt (fun τ : ℝ ↦ ω * τ) ω t := by simpa using (hasDerivAt_id t).const_mul ω
  rw [show (fun τ : ℝ ↦ f (ω * τ)) = f ∘ (fun τ ↦ ω * τ) from rfl,
    ((hf (ω * t)).hasDerivAt.comp t hc).deriv, mul_comm]

private lemma iteratedDeriv_two_comp_const_mul {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (ω t : ℝ) :
    iteratedDeriv 2 (fun τ : ℝ ↦ f (ω * τ)) t = ω ^ 2 * iteratedDeriv 2 f (ω * t) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf' : Differentiable ℝ (deriv f) :=
    ((contDiff_succ_iff_deriv.1 hf).2.2).differentiable one_ne_zero
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  have hfn : deriv (fun σ : ℝ ↦ f (ω * σ)) = fun τ ↦ ω * deriv f (ω * τ) :=
    funext fun τ ↦ deriv_comp_const_mul hf1 ω τ
  rw [hfn]
  have hc : HasDerivAt (fun τ : ℝ ↦ ω * deriv f (ω * τ))
      (ω * (deriv (deriv f) (ω * t) * ω)) t :=
    ((hf' (ω * t)).hasDerivAt.comp t (by simpa using (hasDerivAt_id t).const_mul ω)).const_mul ω
  rw [hc.deriv]; ring

/-- Classical PDE, boundary conditions, time periodicity, and `C^{m₀}` smoothness for a rescaled
solution `v(t, x) = evalReal u ![ω * t, x]` of
`linWaveOp m ω α s u = ω ^ (2p + 1) • (waveDt s u) ^ (2p + 1)`. -/
theorem rescaled_classical_pde_of_linWaveOp {m ω α : ℝ} {p : ℕ} {s : ℝ} (hs : 4 < s)
    {u : WaveX s}
    (hpde : linWaveOp m ω α s u =
      (ω ^ (2 * p + 1)) • waveXInclusion (by linarith : s - 3 ≤ s - 1)
        (waveOddPow (by linarith : 1 < s - 1) (2 * p + 1) (odd_two_mul_add_one p)
          (waveDt s u))) :
    (∀ t x : ℝ,
      iteratedDeriv 2 (fun τ : ℝ ↦ evalReal u ![ω * τ, x]) t -
        iteratedDeriv 2 (fun ξ : ℝ ↦ evalReal u ![ω * t, ξ]) x -
        α * deriv (fun τ : ℝ ↦ iteratedDeriv 2 (fun ξ : ℝ ↦ evalReal u ![ω * τ, ξ]) x) t +
        m * evalReal u ![ω * t, x] =
      (deriv (fun τ : ℝ ↦ evalReal u ![ω * τ, x]) t) ^ (2 * p + 1)) ∧
    (∀ t : ℝ, evalReal u ![ω * t, 0] = 0 ∧ evalReal u ![ω * t, Real.pi] = 0) ∧
    (ω ≠ 0 → ∀ t x : ℝ, evalReal u ![ω * (t + 2 * Real.pi / ω), x] = evalReal u ![ω * t, x]) ∧
    (∀ m₀ : ℕ, (m₀ : ℝ) + 1 < s →
      ContDiff ℝ m₀ (fun q : ℝ × ℝ ↦ evalReal u ![ω * q.1, q.2])) := by
  have hs_c2 : ContDiff ℝ 2 (evalReal u) := contDiff_evalReal (m := 2) (by norm_num; linarith) u
  have hline_t (x : ℝ) : ContDiff ℝ 2 (fun τ : ℝ ↦ ![τ, x]) := by
    rw [contDiff_pi]; intro i; fin_cases i <;> [exact contDiff_id; exact contDiff_const]
  refine ⟨fun t x ↦ ?_, fun t ↦ ⟨evalReal_dirichlet_zero u _, evalReal_dirichlet_pi u _⟩,
    fun hω t x ↦ ?_, fun m₀ hm₀ ↦ ?_⟩
  · have hlin := congrArg (fun w : WaveX (s - 3) ↦ evalReal w ![ω * t, x]) hpde
    rw [evalReal_linWaveOp_eq_classical m ω α hs u (ω * t) x, evalReal_real_smul,
      evalReal_inclusion, evalReal_waveOddPow] at hlin
    have hft : ContDiff ℝ 2 (fun τ : ℝ ↦ evalReal u ![τ, x]) := hs_c2.comp (hline_t x)
    have hdt : deriv (fun τ ↦ evalReal u ![ω * τ, x]) t =
        ω * evalReal (waveDt s u) ![ω * t, x] := by
      rw [deriv_comp_const_mul (hft.differentiable (by norm_num)) ω t,
        deriv_t_evalReal (by linarith) u (ω * t) x]
    have hdtt : iteratedDeriv 2 (fun τ ↦ evalReal u ![ω * τ, x]) t =
        ω ^ 2 * iteratedDeriv 2 (fun τ ↦ evalReal u ![τ, x]) (ω * t) :=
      iteratedDeriv_two_comp_const_mul hft ω t
    have hg : ContDiff ℝ 1 (fun τ ↦ evalReal (waveDxx s u) ![τ, x]) :=
      (contDiff_evalReal (m := 1) (by norm_num; linarith) (waveDxx s u)).comp
        (by rw [contDiff_pi]; intro i; fin_cases i <;> [exact contDiff_id; exact contDiff_const])
    have hdtxx : deriv (fun τ ↦ iteratedDeriv 2 (fun ξ ↦ evalReal u ![ω * τ, ξ]) x) t =
        ω * deriv (fun τ ↦ iteratedDeriv 2 (fun ξ ↦ evalReal u ![τ, ξ]) x) (ω * t) := by
      rw [show (fun τ ↦ iteratedDeriv 2 (fun ξ ↦ evalReal u ![ω * τ, ξ]) x) =
          fun τ ↦ evalReal (waveDxx s u) ![ω * τ, x] from
            funext fun τ ↦ iteratedDeriv_two_x_evalReal (by linarith) u (ω * τ) x,
        show (fun τ ↦ iteratedDeriv 2 (fun ξ ↦ evalReal u ![τ, ξ]) x) =
          fun τ ↦ evalReal (waveDxx s u) ![τ, x] from
            funext fun τ ↦ iteratedDeriv_two_x_evalReal (by linarith) u τ x,
        deriv_comp_const_mul (hg.differentiable one_ne_zero) ω t]
    rw [hdtt, hdtxx, hdt, mul_pow, ← mul_assoc α ω]; linarith [hlin]
  · have harg : ω * (t + 2 * Real.pi / ω) = ω * t + (1 : ℤ) * (2 * Real.pi) := by
      field_simp [hω]; ring
    simpa [harg] using evalReal_periodic u (ω * t) x 1 0
  · exact (contDiff_evalReal hm₀ u).comp <| by
      rw [contDiff_pi]; intro i; fin_cases i
      · exact contDiff_const.mul contDiff_fst
      · exact contDiff_snd

end RealSynthesis

/-! ### 4. $L^2((0, 2\pi)^2)$ Projections, High-Mode Vanishing, and Bifurcation Integrals -/
section ProjectionsAndIntegrals

/-- Normalized $L^2((0, 2\pi)^2)$ projection coefficient onto `cos(t) sin(x)`. -/
def cosSinCoeff {s : ℝ} (u : WaveX s) : ℝ := -4 * (u.1.coeff ![1, 1]).im

/-- Normalized $L^2((0, 2\pi)^2)$ projection coefficient onto `sin(t) sin(x)`. -/
def sinSinCoeff {s : ℝ} (u : WaveX s) : ℝ := -4 * (u.1.coeff ![1, 1]).re

theorem cosSinCoeff_def {s : ℝ} (u : WaveX s) :
    cosSinCoeff u = -4 * (u.1.coeff ![1, 1]).im := rfl

theorem sinSinCoeff_def {s : ℝ} (u : WaveX s) :
    sinSinCoeff u = -4 * (u.1.coeff ![1, 1]).re := rfl

@[simp] theorem cosSinCoeff_cosSinMode (s : ℝ) :
    cosSinCoeff (cosSinMode s 1 1) = 1 := by
  rw [cosSinCoeff_def]; simp [funext_iff, Fin.forall_fin_two]; norm_num
@[simp] theorem cosSinCoeff_sinSinMode (s : ℝ) :
    cosSinCoeff (sinSinMode s 1 1) = 0 := by
  rw [cosSinCoeff_def]; simp [funext_iff, Fin.forall_fin_two]
@[simp] theorem sinSinCoeff_cosSinMode (s : ℝ) :
    sinSinCoeff (cosSinMode s 1 1) = 0 := by
  rw [sinSinCoeff_def]; simp [funext_iff, Fin.forall_fin_two]
@[simp] theorem sinSinCoeff_sinSinMode (s : ℝ) :
    sinSinCoeff (sinSinMode s 1 1) = 1 := by
  rw [sinSinCoeff_def]; simp [funext_iff, Fin.forall_fin_two]; norm_num
@[simp] theorem cosSinCoeff_real_smul {s : ℝ} (c : ℝ) (u : WaveX s) :
    cosSinCoeff (c • u) = c * cosSinCoeff u := by simp [cosSinCoeff_def]; ring
@[simp] theorem sinSinCoeff_real_smul {s : ℝ} (c : ℝ) (u : WaveX s) :
    sinSinCoeff (c • u) = c * sinSinCoeff u := by simp [sinSinCoeff_def]; ring
@[simp] theorem cosSinCoeff_add {s : ℝ} (u v : WaveX s) :
    cosSinCoeff (u + v) = cosSinCoeff u + cosSinCoeff v := by
  simp [cosSinCoeff_def]; ring
@[simp] theorem sinSinCoeff_add {s : ℝ} (u v : WaveX s) :
    sinSinCoeff (u + v) = sinSinCoeff u + sinSinCoeff v := by
  simp [sinSinCoeff_def]; ring
@[simp] theorem cosSinCoeff_sub {s : ℝ} (u v : WaveX s) :
    cosSinCoeff (u - v) = cosSinCoeff u - cosSinCoeff v := by
  simp [cosSinCoeff_def]; ring
@[simp] theorem sinSinCoeff_sub {s : ℝ} (u v : WaveX s) :
    sinSinCoeff (u - v) = sinSinCoeff u - sinSinCoeff v := by
  simp [sinSinCoeff_def]; ring
@[simp] theorem cosSinCoeff_neg {s : ℝ} (u : WaveX s) :
    cosSinCoeff (-u) = -cosSinCoeff u := by simp [cosSinCoeff_def]
@[simp] theorem sinSinCoeff_neg {s : ℝ} (u : WaveX s) :
    sinSinCoeff (-u) = -sinSinCoeff u := by simp [sinSinCoeff_def]
@[simp] theorem cosSinCoeff_waveVToX (s : ℝ) (v : WaveV s) :
    cosSinCoeff (waveVToX s v) = 0 := by
  simp [cosSinCoeff_def, v.2.2.2 ![1, 1] isKernelMode_one_one]
@[simp] theorem sinSinCoeff_waveVToX (s : ℝ) (v : WaveV s) :
    sinSinCoeff (waveVToX s v) = 0 := by
  simp [sinSinCoeff_def, v.2.2.2 ![1, 1] isKernelMode_one_one]
@[simp] theorem cosSinCoeff_inclusion {r s : ℝ} (h : r ≤ s) (u : WaveX s) :
    cosSinCoeff (waveXInclusion h u) = cosSinCoeff u := by simp [cosSinCoeff_def]
@[simp] theorem sinSinCoeff_inclusion {r s : ℝ} (h : r ≤ s) (u : WaveX s) :
    sinSinCoeff (waveXInclusion h u) = sinSinCoeff u := by simp [sinSinCoeff_def]

/-- Exact Lyapunov--Schmidt decomposition in terms of `cosSinCoeff` and `sinSinCoeff`.
-/
theorem waveX_decomp_coeff {s : ℝ} (u : WaveX s) :
    u = cosSinCoeff u • cosSinMode s 1 1 + sinSinCoeff u • sinSinMode s 1 1 +
      waveVToX s (projV s u) := waveX_decomp u

private lemma abs_four_component_le {s : ℝ} (hs : 0 ≤ s) (u : WaveX s) {r : ℝ}
    (hr : |r| ≤ ‖u.1.coeff ![1, 1]‖) : |-4 * r| ≤ (2 / Real.pi) * ‖u‖ := by
  have hwt : 2 * Real.pi ≤ PeriodicBox.normWeight box2PiLen s ![1, 1] := by
    rw [normWeight_box2PiLen]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by norm_num) (by linarith))
  have h2pi : 2 * Real.pi * ‖u.1.coeff ![1, 1]‖ ≤ ‖u‖ :=
    (mul_le_mul_of_nonneg_right hwt (norm_nonneg _)).trans (PeriodicBox.norm_coeff_le u.1 ![1, 1])
  rw [abs_mul, show |(-4 : ℝ)| = 4 by norm_num, div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
  calc 4 * |r| * Real.pi = 2 * (2 * Real.pi * |r|) := by ring
    _ ≤ 2 * (2 * Real.pi * ‖u.1.coeff ![1, 1]‖) := by gcongr
    _ ≤ 2 * ‖u‖ := by linarith

/-- Kernel coefficient bound `|cosSinCoeff u| ≤ (2 / π) * ‖u‖` for `0 ≤ s`. -/
theorem abs_cosSinCoeff_le {s : ℝ} (hs : 0 ≤ s) (u : WaveX s) :
    |cosSinCoeff u| ≤ (2 / Real.pi) * ‖u‖ :=
  abs_four_component_le hs u (Complex.abs_im_le_norm _)

/-- Kernel coefficient bound `|sinSinCoeff u| ≤ (2 / π) * ‖u‖` for `0 ≤ s`. -/
theorem abs_sinSinCoeff_le {s : ℝ} (hs : 0 ≤ s) (u : WaveX s) :
    |sinSinCoeff u| ≤ (2 / Real.pi) * ‖u‖ :=
  abs_four_component_le hs u (Complex.abs_re_le_norm _)

private lemma twoPiBox_fourier_evalReal {s : ℝ} (hs : 1 < s) (u : WaveX s) (σ τ : ℤ) :
    ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ z in twoPiBox, (evalReal u z : ℂ) *
        Complex.exp (-Complex.I * ((σ : ℤ) * z 0 + (τ : ℤ) * z 1)) = u.1.coeff ![σ, τ] := by
  have hfc := PeriodicBox.boxFourierCoeff_eval box2PiZero box2PiLen box2PiZero_lt_box2PiLen
    (by norm_num; exact hs : (2 : ℝ) / 2 < s) (toSubBox u.1) ![σ, τ]
  rw [toSubBox_coeff, PeriodicBox.boxFourierCoeff_def, boxDomain_box2Pi, ← twoPiBox_def,
    box2PiLen_sub_box2PiZero, boxVol_box2PiLen] at hfc
  rw [← hfc]; congr 1
  · push_cast; ring
  · refine setIntegral_congr_fun measurableSet_twoPiBox fun z _ ↦ ?_
    rw [ofReal_evalReal, boxChar_box2Pi_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal]; congr 2; push_cast; ring

private lemma integrableOn_twoPiBox_of_continuous {f : (Fin 2 → ℝ) → ℝ} (hf : Continuous f) :
    IntegrableOn f twoPiBox :=
  (hf.continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set fun z hz ↦ by
      rw [mem_twoPiBox] at hz; intro i _; exact ⟨(hz i).1.le, (hz i).2.le⟩

private lemma ofReal_integral_twoPiBox_mul {s : ℝ} (hs : 1 < s) (u : WaveX s)
    {w : (Fin 2 → ℝ) → ℝ} (hw : Continuous w) :
    ((∫ z in twoPiBox, evalReal u z * w z : ℝ) : ℂ) =
      ∫ z in twoPiBox, (evalReal u z : ℂ) * (w z : ℂ) := by
  have hc_u : Continuous (evalReal u) :=
    (contDiff_evalReal (m := 0) (by norm_num; exact hs) u).continuous
  simpa [Complex.ofReal_mul] using
    (Complex.ofRealCLM.integral_comp_comm (integrableOn_twoPiBox_of_continuous (hc_u.mul hw))).symm

private lemma kernel_coeff_rel {s : ℝ} (u : WaveX s) :
    u.1.coeff ![1, -1] = -u.1.coeff ![1, 1] ∧
      u.1.coeff ![-1, -1] = starRingEnd ℂ (u.1.coeff ![1, 1]) ∧
      u.1.coeff ![-1, 1] = -starRingEnd ℂ (u.1.coeff ![1, 1]) := by
  have hc := congrArg (fun w : PeriodicBox.PeriodicBoxSobolev box2PiLen s ↦ w.coeff ![-1, -1])
    u.2.1
  have hneg : -(![(-1 : ℤ), -1]) = ![1, 1] := by ext i; fin_cases i <;> rfl
  rw [PeriodicBox.conj_coeff, hneg] at hc
  have h2 := u.2.2 (-1) 1; rw [← hc] at h2
  exact ⟨u.2.2 1 1, hc.symm, neg_eq_iff_eq_neg.1 h2.symm⟩

/-- Exact normalized $L^2((0, 2\pi)^2)$ integral formula for `cosSinCoeff` (`1 < s`). -/
theorem cosSinCoeff_eq_integral {s : ℝ} (hs : 1 < s) (u : WaveX s) :
    (Real.pi ^ 2)⁻¹ * ∫ z in twoPiBox, evalReal u z * (Real.cos (z 0) * Real.sin (z 1)) =
      cosSinCoeff u := by
  apply Complex.ofReal_injective
  have hc_u : Continuous (evalReal u) :=
    (contDiff_evalReal (m := 0) (by norm_num; exact hs) u).continuous
  have hc_trig : Continuous fun z : Fin 2 → ℝ ↦ Real.cos (z 0) * Real.sin (z 1) :=
    (Real.continuous_cos.comp (continuous_apply 0)).mul
      (Real.continuous_sin.comp (continuous_apply 1))
  rw [Complex.ofReal_mul, Complex.ofReal_inv, ofReal_integral_twoPiBox_mul hs u hc_trig]
  have hint := integral_twoPiBox_mul_cos_sin_eq_fourier (integrableOn_twoPiBox_of_continuous hc_u)
  simp_rw [twoPiBox_fourier_evalReal hs u] at hint
  rcases kernel_coeff_rel u with ⟨h1, h2, h3⟩
  rw [hint, h1, h2, h3, cosSinCoeff_def]
  apply Complex.ext
  · simp [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  · simp [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]

/-- Exact normalized $L^2((0, 2\pi)^2)$ integral formula for `sinSinCoeff` (`1 < s`). -/
theorem sinSinCoeff_eq_integral {s : ℝ} (hs : 1 < s) (u : WaveX s) :
    (Real.pi ^ 2)⁻¹ * ∫ z in twoPiBox, evalReal u z * (Real.sin (z 0) * Real.sin (z 1)) =
      sinSinCoeff u := by
  apply Complex.ofReal_injective
  have hc_u : Continuous (evalReal u) :=
    (contDiff_evalReal (m := 0) (by norm_num; exact hs) u).continuous
  have hc_trig : Continuous fun z : Fin 2 → ℝ ↦ Real.sin (z 0) * Real.sin (z 1) :=
    (Real.continuous_sin.comp (continuous_apply 0)).mul
      (Real.continuous_sin.comp (continuous_apply 1))
  rw [Complex.ofReal_mul, Complex.ofReal_inv, ofReal_integral_twoPiBox_mul hs u hc_trig]
  have hint := integral_twoPiBox_mul_sin_sin_eq_fourier (integrableOn_twoPiBox_of_continuous hc_u)
  simp_rw [twoPiBox_fourier_evalReal hs u] at hint
  rcases kernel_coeff_rel u with ⟨h1, h2, h3⟩
  rw [hint, h1, h2, h3, sinSinCoeff_def]
  apply Complex.ext
  · simp [Complex.add_re, Complex.mul_re, Complex.conj_re]; ring
  · simp [Complex.add_im, Complex.mul_im, Complex.conj_im]

/-- High-mode vanishing: for `1 < s` and `kpVal p ≤ K`,
`projSpatialGt K s (projV s (waveOddPow hs (2 * p + 1) (odd_two_mul_add_one p)
  (sinSinMode s 1 1))) = 0`. -/
theorem projSpatialGt_projV_waveOddPow_sinSin {s : ℝ} (hs : 1 < s) (p : ℕ) {K : ℕ}
    (hK : kpVal p ≤ K) :
    projSpatialGt K s
      (projV s (waveOddPow hs (2 * p + 1) (odd_two_mul_add_one p) (sinSinMode s 1 1))) = 0 := by
  ext μ
  simp only [projSpatialGt_coeff, projV_apply_coeff, Submodule.coe_zero, PeriodicBox.zero_coeff]
  split_ifs with hgt hker
  · rfl
  · rw [show μ = ![μ 0, μ 1] from by ext i; fin_cases i <;> rfl,
      ← twoPiBox_fourier_evalReal hs
        (waveOddPow hs (2 * p + 1) (odd_two_mul_add_one p) (sinSinMode s 1 1)) (μ 0) (μ 1)]
    have hpt : (fun z : Fin 2 → ℝ ↦
        (evalReal (waveOddPow hs (2 * p + 1) (odd_two_mul_add_one p) (sinSinMode s 1 1)) z : ℂ) *
          Complex.exp (-Complex.I * (((μ 0 : ℤ) : ℂ) * z 0 + ((μ 1 : ℤ) : ℂ) * z 1))) =
        fun z ↦ ((Real.sin (z 0) ^ (2 * p + 1) * Real.sin (z 1) ^ (2 * p + 1) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (((μ 0 : ℤ) : ℝ) * z 0 + ((μ 1 : ℤ) : ℝ) * z 1)) := by
      ext z; rw [show z = ![z 0, z 1] from by ext i; fin_cases i <;> rfl,
        evalReal_waveOddPow, evalReal_sinSinMode]
      simp [mul_pow]
    rw [hpt, integral_twoPiBox_sin_pow_mul_exp_eq_zero p (Or.inr (by omega)), mul_zero]
  · rfl

/-- Exact $\sin(t)\sin(x)$ projection coefficient of `(sin(t) sin(x))^(2p+1)`: equals
`thetaNorm p`. -/
@[simp] theorem sinSinCoeff_waveOddPow_sinSinMode {s : ℝ} (hs : 1 < s) (p : ℕ) :
    sinSinCoeff
        (waveOddPow hs (2 * p + 1) (odd_two_mul_add_one p) (sinSinMode s 1 1)) =
      thetaNorm p := by
  rw [← sinSinCoeff_eq_integral hs]
  have hpt : (fun z : Fin 2 → ℝ ↦
      evalReal (waveOddPow hs (2 * p + 1) (odd_two_mul_add_one p) (sinSinMode s 1 1)) z *
        (Real.sin (z 0) * Real.sin (z 1))) =
      fun z ↦ Real.sin (z 0) ^ (2 * p + 1) * Real.sin (z 1) ^ (2 * p + 1) *
        (Real.sin (z 0) * Real.sin (z 1)) := by
    ext z; rw [show z = ![z 0, z 1] from by ext i; fin_cases i <;> rfl,
      evalReal_waveOddPow, evalReal_sinSinMode]; simp [mul_pow]
  rw [hpt, integral_twoPiBox_sin_pow_mul_sin_sin p, thetaNorm_def, div_eq_inv_mul]

/-- Exact $\cos(t)\sin(x)$ projection coefficient of `(sin(t) sin(x))^(2p+1)`: vanishes. -/
@[simp] theorem cosSinCoeff_waveOddPow_sinSinMode {s : ℝ} (hs : 1 < s) (p : ℕ) :
    cosSinCoeff
        (waveOddPow hs (2 * p + 1) (odd_two_mul_add_one p) (sinSinMode s 1 1)) = 0 := by
  rw [← cosSinCoeff_eq_integral hs]
  have hpt : (fun z : Fin 2 → ℝ ↦
      evalReal (waveOddPow hs (2 * p + 1) (odd_two_mul_add_one p) (sinSinMode s 1 1)) z *
        (Real.cos (z 0) * Real.sin (z 1))) =
      fun z ↦ Real.sin (z 0) ^ (2 * p + 1) * Real.sin (z 1) ^ (2 * p + 1) *
        (Real.cos (z 0) * Real.sin (z 1)) := by
    ext z; rw [show z = ![z 0, z 1] from by ext i; fin_cases i <;> rfl,
      evalReal_waveOddPow, evalReal_sinSinMode]; simp [mul_pow]
  rw [hpt, integral_twoPiBox_sin_pow_mul_cos_sin p, mul_zero]

/-- Exact $\sin(t)\sin(x)$ bifurcation coefficient of `(∂_t (ρ cos(t) sin(x))) ^ (2p + 1)`. -/
theorem sinSinCoeff_waveOddPow_dt_cosSinMode {s : ℝ} (hs : 2 < s) (p : ℕ) (ρ : ℝ) :
    sinSinCoeff (waveOddPow (by linarith : 1 < s - 1) (2 * p + 1) (odd_two_mul_add_one p)
      (waveDt s (ρ • cosSinMode s 1 1))) = -(ρ ^ (2 * p + 1)) * thetaNorm p := by
  rw [map_smul, waveDt_cosSinMode, Int.cast_one, neg_smul, smul_neg, ← neg_smul, one_smul,
    waveOddPow_real_smul, sinSinCoeff_real_smul, sinSinCoeff_waveOddPow_sinSinMode,
    (odd_two_mul_add_one p).neg_pow]

/-- Exact $\cos(t)\sin(x)$ bifurcation coefficient of `(∂_t (ρ cos(t) sin(x))) ^ (2p + 1)`. -/
theorem cosSinCoeff_waveOddPow_dt_cosSinMode {s : ℝ} (hs : 2 < s) (p : ℕ) (ρ : ℝ) :
    cosSinCoeff (waveOddPow (by linarith : 1 < s - 1) (2 * p + 1) (odd_two_mul_add_one p)
      (waveDt s (ρ • cosSinMode s 1 1))) = 0 := by
  rw [map_smul, waveDt_cosSinMode, Int.cast_one, neg_smul, smul_neg, ← neg_smul, one_smul,
    waveOddPow_real_smul, cosSinCoeff_real_smul, cosSinCoeff_waveOddPow_sinSinMode,
    mul_zero]

end ProjectionsAndIntegrals

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/
section Witnesses

/-- Positive witness: `∂_t (cos(t) sin(x)) = -sin(t) sin(x) ≠ 0` in `WaveX (s - 1)`. -/
theorem waveDt_cosSinMode_one_one_ne_zero (s : ℝ) : waveDt s (cosSinMode s 1 1) ≠ 0 := by
  intro h; have hc := congrArg (fun w : WaveX (s - 1) ↦ w.1.coeff ![1, 1]) h
  simp [funext_iff, Fin.forall_fin_two] at hc

/-- Positive witness: `(sin(t) sin(x))^(2p+1) ≠ 0` in `WaveX s` for `1 < s`. -/
theorem waveOddPow_sinSinMode_one_one_ne_zero {s : ℝ} (hs : 1 < s) (p : ℕ) :
    waveOddPow hs (2 * p + 1) (odd_two_mul_add_one p) (sinSinMode s 1 1) ≠ 0 := by
  intro h; have h1 := congrArg (fun w : WaveX s ↦ sinSinCoeff w) h
  rw [sinSinCoeff_waveOddPow_sinSinMode hs p] at h1
  have hz : sinSinCoeff (0 : WaveX s) = 0 := by simp [sinSinCoeff_def]
  rw [hz] at h1; exact (thetaNorm_pos p).ne' h1

/-- Concrete evaluation witness: `evalReal (cosSinMode s 1 1) ![0, π / 2] = 1`. -/
theorem evalReal_cosSinMode_one_one_nonzero (s : ℝ) :
    evalReal (cosSinMode s 1 1) ![0, Real.pi / 2] = 1 := by simp

end Witnesses

end Papers.arxiv_2302_12092
end
