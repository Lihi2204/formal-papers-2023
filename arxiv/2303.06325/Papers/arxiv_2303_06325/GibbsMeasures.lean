module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksis Vuoksenmaa, "Dynamics of the
   infinite discrete nonlinear Schr\"odinger equation", arXiv:2303.06325 (v1),
   https://arxiv.org/abs/2303.06325v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2303_06325.Defs
public import Papers.arxiv_2303_06325.MicrocanonicalMeasures

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Finite-Box Grand Canonical Gibbs Measures

Definition and basic properties of the finite-box grand canonical Gibbs weight
`exp(-β (H_L(ψ) - ν N_L(ψ)))`, partition function `Z_{L,β,ν}`, and normalized probability measure
`ν_{L,β,ν}` on `Λ_L → ℂ` (`Definition 7.5`), including polynomial moment integrability and torus
translation invariance under standard Lean axioms.

## Source correspondence

* `arXiv:2303.06325v1`, Section 7 (`sec:random-initial-data`), lines 947–956:
  Definition 7.5 (`eq:def-gibbs-measure`).

## Formalization Notes

* `L948, L950`: the source prose names the chemical potential `ν` (`L948`) and then writes `μ` in
  `eq:def-gibbs-measure` (`L950`) and `ν_{L,β,μ}` (`L950`); the formalization denotes the chemical
  potential consistently as `nu` (`ν`).
-/

public section

open scoped BigOperators ComplexConjugate ENNReal NNReal
open Complex Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2303_06325

/-! ### Finite-box grand canonical Gibbs weight, partition function, and measure -/

/-- Unnormalized finite-box grand canonical Gibbs weight
`exp(-β (H_L(ψ) - ν N_L(ψ)))` on `Λ_L → ℂ` (`Definition 7.5`). -/
noncomputable def finiteGibbsWeight {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam beta nu : ℝ) (L : ℕ)
    (ψ : PeriodicBox d L → ℂ) : ℝ :=
  Real.exp (-beta * (finiteHamiltonian α lam L ψ - nu * finiteParticleNumber ψ))

theorem finiteGibbsWeight_def {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam beta nu : ℝ) (L : ℕ)
    (ψ : PeriodicBox d L → ℂ) :
    finiteGibbsWeight α lam beta nu L ψ =
      Real.exp (-beta * (finiteHamiltonian α lam L ψ - nu * finiteParticleNumber ψ)) := by rfl

@[simp]
theorem finiteGibbsWeight_apply {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam beta nu : ℝ) (L : ℕ)
    (ψ : PeriodicBox d L → ℂ) :
    finiteGibbsWeight α lam beta nu L ψ =
      Real.exp (-beta * (finiteHamiltonian α lam L ψ - nu * finiteParticleNumber ψ)) := by rfl

theorem finiteGibbsWeight_pos {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam beta nu : ℝ) (L : ℕ)
    (ψ : PeriodicBox d L → ℂ) : 0 < finiteGibbsWeight α lam beta nu L ψ := Real.exp_pos _

theorem continuous_finiteGibbsWeight {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam beta nu : ℝ) (L : ℕ) :
    Continuous (finiteGibbsWeight α lam beta nu L) := by
  rw [show finiteGibbsWeight α lam beta nu L = fun ψ ↦
      Real.exp (-beta * (finiteHamiltonian α lam L ψ - nu * finiteParticleNumber ψ))
    from funext (finiteGibbsWeight_def α lam beta nu L)]
  exact Real.continuous_exp.comp (continuous_const.mul
    ((continuous_finiteHamiltonian α lam L).sub
      (continuous_const.mul continuous_finiteParticleNumber)))

theorem measurable_finiteGibbsWeight {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam beta nu : ℝ) (L : ℕ) :
    Measurable (finiteGibbsWeight α lam beta nu L) :=
  (continuous_finiteGibbsWeight α lam beta nu L).measurable

theorem finiteGibbsWeight_torusShift {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam beta nu : ℝ) (L : ℕ)
    (a : PeriodicBox d L) (ψ : PeriodicBox d L → ℂ) :
    finiteGibbsWeight α lam beta nu L (torusShift a ψ) = finiteGibbsWeight α lam beta nu L ψ := by
  rw [finiteGibbsWeight_apply, finiteHamiltonian_torusShift, finiteParticleNumber_torusShift,
    ← finiteGibbsWeight_apply]

theorem abs_pow_le_one_add {m N : ℕ} (hm : m ≤ N) (x : ℝ) : |x| ^ m ≤ 1 + |x| ^ N := by
  by_cases h : |x| ≤ 1
  · linarith [pow_le_one₀ (abs_nonneg x) h (n := m), pow_nonneg (abs_nonneg x) N]
  · linarith [pow_le_pow_right₀ (not_le.mp h).le hm]

theorem pow_succ_mul_le_add_pow (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ m * b ≤ a ^ (m + 1) + b ^ (m + 1) := by
  by_cases hab : a ≤ b
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab m) hb).trans
      ((pow_succ b m).symm ▸ le_add_of_nonneg_left (pow_nonneg ha _))
  · exact (mul_le_mul_of_nonneg_left (not_le.mp hab).le (pow_nonneg ha m)).trans
      ((pow_succ a m).symm ▸ le_add_of_nonneg_right (pow_nonneg hb _))

private lemma integrable_complex_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : ℂ ↦ Real.exp (-c * ‖z‖ ^ 2)) (volume : Measure ℂ) := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-c * p.1 ^ 2) * Real.exp (-c * p.2 ^ 2))
      (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    exact (integrable_exp_neg_mul_sq hc).mul_prod (integrable_exp_neg_mul_sq hc)
  have heq : (fun z : ℂ ↦ Real.exp (-c * ‖z‖ ^ 2)) =
      (fun p : ℝ × ℝ ↦ Real.exp (-c * p.1 ^ 2) * Real.exp (-c * p.2 ^ 2)) ∘
        Complex.measurableEquivRealProd := by
    ext z; simp only [Function.comp_apply, Complex.measurableEquivRealProd_apply, ← Real.exp_add]
    congr 1; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [heq]
  exact (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding).mpr hprod

private lemma abs_pow_mul_exp_neg_sq_le (m : ℕ) (x : ℝ) :
    |x| ^ m * Real.exp (-x ^ 2) ≤
      (1 + (2 * ((m : ℝ) + 1)) ^ m) * Real.exp (-(1 / 2) * x ^ 2) := by
  have hx_le := abs_pow_le_one_add (by omega : m ≤ 2 * m) x
  have hden : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
  have hexp_ge : x ^ 2 / (2 * ((m : ℝ) + 1)) ≤ Real.exp (x ^ 2 / (2 * ((m : ℝ) + 1))) := by
    linarith [Real.add_one_le_exp (x ^ 2 / (2 * ((m : ℝ) + 1)))]
  have h1 : (x ^ 2 / (2 * ((m : ℝ) + 1))) ^ m ≤ Real.exp ((1 / 2) * x ^ 2) := by
    have ha := pow_le_pow_left₀ (by positivity) hexp_ge m
    rw [← Real.exp_nat_mul] at ha
    refine ha.trans (Real.exp_le_exp.mpr ?_)
    have hm_le : (m : ℝ) / (2 * ((m : ℝ) + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hden two_pos]; linarith
    calc (m : ℝ) * (x ^ 2 / (2 * ((m : ℝ) + 1)))
        = ((m : ℝ) / (2 * ((m : ℝ) + 1))) * x ^ 2 := by ring
      _ ≤ (1 / 2) * x ^ 2 := mul_le_mul_of_nonneg_right hm_le (sq_nonneg x)
  have hpow : |x| ^ (2 * m) ≤ (2 * ((m : ℝ) + 1)) ^ m * Real.exp ((1 / 2) * x ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg hden.le m)
    have heq : (2 * ((m : ℝ) + 1)) ^ m * (x ^ 2 / (2 * ((m : ℝ) + 1))) ^ m = |x| ^ (2 * m) := by
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero m hden.ne'), ← sq_abs x, ← pow_mul]
    exact heq.symm.trans_le hmul
  have hone : (1 : ℝ) ≤ Real.exp ((1 / 2) * x ^ 2) := Real.one_le_exp_iff.mpr (by positivity)
  have hexp_eq : Real.exp ((1 / 2) * x ^ 2) * Real.exp (-x ^ 2) = Real.exp (-(1 / 2) * x ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  calc |x| ^ m * Real.exp (-x ^ 2)
      ≤ (1 * Real.exp ((1 / 2) * x ^ 2) +
          (2 * ((m : ℝ) + 1)) ^ m * Real.exp ((1 / 2) * x ^ 2)) * Real.exp (-x ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = (1 + (2 * ((m : ℝ) + 1)) ^ m) * Real.exp (-(1 / 2) * x ^ 2) := by
        rw [← hexp_eq]; ring

private lemma finiteGibbsWeight_le_prod_exp {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_range : HasInteractionRange ℓ α) {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    (nu : ℝ) (L : ℕ) (ψ : PeriodicBox d L → ℂ) :
    finiteGibbsWeight α lam beta nu L ψ ≤
      Real.exp (Fintype.card (PeriodicBox d L) *
        ((beta * ((∑ w ∈ latticeBall d 0 ℓ, |α w|) + |nu|) + 1) ^ 2 / (2 * beta * lam))) *
        ∏ x : PeriodicBox d L, Real.exp (-‖ψ x‖ ^ 2) := by
  let L1 : ℝ := ∑ w ∈ latticeBall d 0 ℓ, |α w|
  let a : ℝ := beta * lam / 2
  let b : ℝ := beta * (L1 + |nu|)
  let C0 : ℝ := (b + 1) ^ 2 / (4 * a)
  have ha : 0 < a := by positivity
  have hquad_ge := (abs_le.mp (abs_periodicHopping_quad_le hα_range L ψ)).1
  have hnu_ge : -(|nu| * finiteParticleNumber ψ) ≤ -(nu * finiteParticleNumber ψ) := by
    linarith [mul_le_mul_of_nonneg_right (le_abs_self nu) (finiteParticleNumber_nonneg ψ)]
  have h1 : (lam / 2) * ∑ x : PeriodicBox d L, ‖ψ x‖ ^ 4 -
      (L1 + |nu|) * ∑ x : PeriodicBox d L, ‖ψ x‖ ^ 2 ≤
      finiteHamiltonian α lam L ψ - nu * finiteParticleNumber ψ := by
    rw [finiteHamiltonian_def, ← finiteParticleNumber_apply ψ]; linarith
  have hH_ge : a * ∑ x : PeriodicBox d L, ‖ψ x‖ ^ 4 - b * ∑ x : PeriodicBox d L, ‖ψ x‖ ^ 2 ≤
      beta * (finiteHamiltonian α lam L ψ - nu * finiteParticleNumber ψ) := by
    have h2 := mul_le_mul_of_nonneg_left h1 hbeta.le; dsimp [a, b]; linarith
  have hsite : ∀ x : PeriodicBox d L, -a * ‖ψ x‖ ^ 4 + b * ‖ψ x‖ ^ 2 ≤ C0 - ‖ψ x‖ ^ 2 := fun x ↦ by
    have hsq : 0 ≤ a * (‖ψ x‖ ^ 2 - (b + 1) / (2 * a)) ^ 2 := mul_nonneg ha.le (sq_nonneg _)
    have hid : a * (‖ψ x‖ ^ 2 - (b + 1) / (2 * a)) ^ 2 =
        a * ‖ψ x‖ ^ 4 - (b + 1) * ‖ψ x‖ ^ 2 + C0 := by dsimp [C0]; field_simp [ha.ne']; ring
    linarith
  have hexp_bound : -beta * (finiteHamiltonian α lam L ψ - nu * finiteParticleNumber ψ) ≤
      Fintype.card (PeriodicBox d L) * C0 + ∑ x : PeriodicBox d L, (-‖ψ x‖ ^ 2) := by
    calc -beta * (finiteHamiltonian α lam L ψ - nu * finiteParticleNumber ψ)
        ≤ ∑ x : PeriodicBox d L, (-a * ‖ψ x‖ ^ 4 + b * ‖ψ x‖ ^ 2) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; linarith
      _ ≤ ∑ x : PeriodicBox d L, (C0 - ‖ψ x‖ ^ 2) := Finset.sum_le_sum fun x _ ↦ hsite x
      _ = Fintype.card (PeriodicBox d L) * C0 + ∑ x : PeriodicBox d L, (-‖ψ x‖ ^ 2) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [finiteGibbsWeight_apply]
  calc Real.exp (-beta * (finiteHamiltonian α lam L ψ - nu * finiteParticleNumber ψ))
      ≤ Real.exp (Fintype.card (PeriodicBox d L) * C0 + ∑ x : PeriodicBox d L, (-‖ψ x‖ ^ 2)) :=
        Real.exp_le_exp.mpr hexp_bound
    _ = Real.exp (Fintype.card (PeriodicBox d L) * C0) *
          ∏ x : PeriodicBox d L, Real.exp (-‖ψ x‖ ^ 2) := by rw [Real.exp_add, Real.exp_sum]
    _ = _ := by
        rw [show C0 = (beta * (L1 + |nu|) + 1) ^ 2 / (2 * beta * lam) by
          dsimp [C0, a, b]; ring]

/-- Integrability of `‖ψ x‖ ^ m * finiteGibbsWeight α lam beta nu L ψ` on `Λ_L → ℂ` for every
`m : ℕ` when `λ > 0`, `β > 0`, and `α` is finite-range. -/
theorem integrable_norm_pow_mul_finiteGibbsWeight {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_range : HasInteractionRange ℓ α) {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    (nu : ℝ) (L m : ℕ) (x : PeriodicBox d L) :
    Integrable (fun ψ : PeriodicBox d L → ℂ ↦ ‖ψ x‖ ^ m * finiteGibbsWeight α lam beta nu L ψ)
      volume := by
  let Cw : ℝ := Real.exp (Fintype.card (PeriodicBox d L) *
    ((beta * ((∑ w ∈ latticeBall d 0 ℓ, |α w|) + |nu|) + 1) ^ 2 / (2 * beta * lam)))
  let Cm : ℝ := 1 + (2 * ((m : ℝ) + 1)) ^ m
  let g : PeriodicBox d L → ℂ → ℝ := fun _ z ↦ Real.exp (-(1 / 2) * ‖z‖ ^ 2)
  have hprod_int :
      Integrable (fun ψ : PeriodicBox d L → ℂ ↦ (Cw * Cm) * ∏ y : PeriodicBox d L, g y (ψ y))
        volume := by
    rw [volume_pi]
    exact (Integrable.fintype_prod fun _ ↦
      integrable_complex_exp_neg_mul_sq (by norm_num)).const_mul (Cw * Cm)
  refine hprod_int.mono' (((continuous_apply x).norm.pow m).mul
    (continuous_finiteGibbsWeight α lam beta nu L)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ψ ↦ ?_)
  rw [Real.norm_of_nonneg
    (mul_nonneg (pow_nonneg (norm_nonneg _) m) (finiteGibbsWeight_pos _ _ _ _ _ _).le)]
  have hw := finiteGibbsWeight_le_prod_exp hα_range hlam hbeta nu L ψ
  have hxm : ‖ψ x‖ ^ m * Real.exp (-‖ψ x‖ ^ 2) ≤ Cm * Real.exp (-(1 / 2) * ‖ψ x‖ ^ 2) := by
    simpa [abs_of_nonneg (norm_nonneg (ψ x)), sq_abs] using abs_pow_mul_exp_neg_sq_le m ‖ψ x‖
  have hsplit := (Finset.mul_prod_erase Finset.univ (fun y ↦ Real.exp (-‖ψ y‖ ^ 2))
    (Finset.mem_univ x)).symm
  have hsplit_g := (Finset.mul_prod_erase Finset.univ (fun y ↦ g y (ψ y))
    (Finset.mem_univ x)).symm
  have hrem_le : (∏ y ∈ Finset.univ.erase x, Real.exp (-‖ψ y‖ ^ 2)) ≤
      ∏ y ∈ Finset.univ.erase x, g y (ψ y) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun y _ ↦
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖ψ y‖])
  calc ‖ψ x‖ ^ m * finiteGibbsWeight α lam beta nu L ψ
      ≤ ‖ψ x‖ ^ m * (Cw * ∏ y : PeriodicBox d L, Real.exp (-‖ψ y‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hw (pow_nonneg (norm_nonneg _) m)
    _ = Cw * (‖ψ x‖ ^ m * Real.exp (-‖ψ x‖ ^ 2)) *
          ∏ y ∈ Finset.univ.erase x, Real.exp (-‖ψ y‖ ^ 2) := by rw [hsplit]; ring
    _ ≤ Cw * (Cm * Real.exp (-(1 / 2) * ‖ψ x‖ ^ 2)) *
          ∏ y ∈ Finset.univ.erase x, g y (ψ y) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hxm (Real.exp_pos _).le) hrem_le
          (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) (by positivity)
    _ = (Cw * Cm) * ∏ y : PeriodicBox d L, g y (ψ y) := by rw [hsplit_g]; ring

theorem integrable_finiteGibbsWeight {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_range : HasInteractionRange ℓ α) {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    (nu : ℝ) (L : ℕ) : Integrable (finiteGibbsWeight α lam beta nu L) volume := by
  simpa only [pow_zero, one_mul] using
    integrable_norm_pow_mul_finiteGibbsWeight hα_range hlam hbeta nu L 0 0

/-- Partition function `Z_{L, β, ν} = ∫ exp(-β (H_L(ψ) - ν N_L(ψ))) dψ` of the finite-box
grand canonical Gibbs measure (`Definition 7.5`). -/
noncomputable def finiteGibbsPartition {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam beta nu : ℝ)
    (L : ℕ) : ℝ :=
  ∫ ψ : PeriodicBox d L → ℂ, finiteGibbsWeight α lam beta nu L ψ

theorem finiteGibbsPartition_def {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam beta nu : ℝ) (L : ℕ) :
    finiteGibbsPartition α lam beta nu L =
      ∫ ψ : PeriodicBox d L → ℂ, finiteGibbsWeight α lam beta nu L ψ := by rfl

theorem finiteGibbsPartition_pos {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_range : HasInteractionRange ℓ α) {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    (nu : ℝ) (L : ℕ) : 0 < finiteGibbsPartition α lam beta nu L := by
  rw [finiteGibbsPartition_def,
    integral_pos_iff_support_of_nonneg (fun ψ ↦ (finiteGibbsWeight_pos α lam beta nu L ψ).le)
      (integrable_finiteGibbsWeight hα_range hlam hbeta nu L)]
  have hsupp : Function.support (finiteGibbsWeight α lam beta nu L) = Set.univ := by
    ext ψ; exact iff_of_true (finiteGibbsWeight_pos α lam beta nu L ψ).ne' trivial
  rw [hsupp, pos_iff_ne_zero]
  intro hzero
  let S : Set ℂ := Complex.measurableEquivRealProd ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
  have hS_vol : (volume : Measure ℂ) S = 1 := by
    have hmeas : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
      measurableSet_Ioo.prod measurableSet_Ioo
    rw [Complex.volume_preserving_equiv_real_prod.measure_preimage hmeas.nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    simp
  have hbox_one : (volume : Measure (PeriodicBox d L → ℂ)) (Set.pi Set.univ fun _ ↦ S) = 1 := by
    rw [volume_pi_pi]; simp [hS_vol]
  exact one_ne_zero (hbox_one ▸ measure_mono_null (Set.subset_univ _) hzero)

/-- Finite-box grand canonical Gibbs measure `ν_{L, β, ν}` on `Λ_L → ℂ` (`Definition 7.5`). -/
noncomputable def finiteGibbsMeasure {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam beta nu : ℝ)
    (L : ℕ) : Measure (PeriodicBox d L → ℂ) :=
  (ENNReal.ofReal (finiteGibbsPartition α lam beta nu L)⁻¹) •
    volume.withDensity (fun ψ ↦ ENNReal.ofReal (finiteGibbsWeight α lam beta nu L ψ))

theorem finiteGibbsMeasure_def {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam beta nu : ℝ) (L : ℕ) :
    finiteGibbsMeasure α lam beta nu L =
      (ENNReal.ofReal (finiteGibbsPartition α lam beta nu L)⁻¹) •
        volume.withDensity (fun ψ ↦ ENNReal.ofReal (finiteGibbsWeight α lam beta nu L ψ)) := by rfl

theorem isProbabilityMeasure_finiteGibbsMeasure {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_range : HasInteractionRange ℓ α) {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    (nu : ℝ) (L : ℕ) : IsProbabilityMeasure (finiteGibbsMeasure α lam beta nu L) := by
  refine ⟨?_⟩
  have hZ := finiteGibbsPartition_pos hα_range hlam hbeta nu L
  have hlint :
      (∫⁻ ψ : PeriodicBox d L → ℂ, ENNReal.ofReal (finiteGibbsWeight α lam beta nu L ψ)) =
        ENNReal.ofReal (finiteGibbsPartition α lam beta nu L) := by
    rw [finiteGibbsPartition_def,
      ofReal_integral_eq_lintegral_ofReal (integrable_finiteGibbsWeight hα_range hlam hbeta nu L)
        (Filter.Eventually.of_forall fun ψ ↦ (finiteGibbsWeight_pos α lam beta nu L ψ).le)]
  rw [finiteGibbsMeasure_def, smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ, hlint, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), inv_mul_cancel₀ hZ.ne',
    ENNReal.ofReal_one]

/-- Finite-box grand canonical Gibbs measure packaged as a `ProbabilityMeasure`. -/
noncomputable def finiteGibbsProbabilityMeasure {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_range : HasInteractionRange ℓ α) {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    (nu : ℝ) (L : ℕ) : ProbabilityMeasure (PeriodicBox d L → ℂ) :=
  ⟨finiteGibbsMeasure α lam beta nu L,
    isProbabilityMeasure_finiteGibbsMeasure hα_range hlam hbeta nu L⟩

@[simp]
theorem coe_finiteGibbsProbabilityMeasure {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_range : HasInteractionRange ℓ α) {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    (nu : ℝ) (L : ℕ) :
    (finiteGibbsProbabilityMeasure hα_range hlam hbeta nu L).toMeasure =
      finiteGibbsMeasure α lam beta nu L := by rfl

theorem isTorusTranslationInvariant_finiteGibbsMeasure {d : ℕ} (α : (Fin d → ℤ) → ℝ)
    (lam beta nu : ℝ) (L : ℕ) :
    IsTorusTranslationInvariant (finiteGibbsMeasure α lam beta nu L) := by
  rw [isTorusTranslationInvariant_iff]; intro a; rw [finiteGibbsMeasure_def]; ext s hs
  rw [Measure.map_apply (measurable_torusShift a) hs, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, withDensity_apply _ ((measurable_torusShift a) hs), withDensity_apply _ hs,
    ← lintegral_indicator ((measurable_torusShift a) hs), ← lintegral_indicator hs]
  congr 1
  have hcomp :
      (∫⁻ ψ, (torusShift a ⁻¹' s).indicator
          (fun φ ↦ ENNReal.ofReal (finiteGibbsWeight α lam beta nu L φ)) ψ) =
        ∫⁻ ψ, s.indicator (fun φ ↦ ENNReal.ofReal (finiteGibbsWeight α lam beta nu L φ))
          (torusShiftEquiv a ψ) := by
    refine lintegral_congr fun ψ ↦ ?_
    rw [coe_torusShiftEquiv a]
    by_cases hmem : torusShift a ψ ∈ s
    · simp only [Set.mem_preimage, hmem, Set.indicator_of_mem, finiteGibbsWeight_torusShift]
    · simp only [Set.mem_preimage, hmem, not_false_eq_true, Set.indicator_of_notMem]
  rw [hcomp]
  exact (measurePreserving_torusShiftEquiv a).lintegral_comp_emb
    (torusShiftEquiv a).measurableEmbedding
    (fun φ ↦ s.indicator (fun ψ ↦ ENNReal.ofReal (finiteGibbsWeight α lam beta nu L ψ)) φ)

theorem integrable_finiteGibbsMeasure {d : ℕ} (α : (Fin d → ℤ) → ℝ)
    (lam beta nu : ℝ) (L : ℕ) {f : (PeriodicBox d L → ℂ) → ℝ}
    (hf : Integrable (fun ψ ↦ finiteGibbsWeight α lam beta nu L ψ * f ψ) volume) :
    Integrable f (finiteGibbsMeasure α lam beta nu L) := by
  rw [finiteGibbsMeasure_def]; refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  rw [integrable_withDensity_iff
    (f := fun ψ ↦ ENNReal.ofReal (finiteGibbsWeight α lam beta nu L ψ))
    (ENNReal.measurable_ofReal.comp (measurable_finiteGibbsWeight α lam beta nu L))
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq : (fun ψ ↦ f ψ * (ENNReal.ofReal (finiteGibbsWeight α lam beta nu L ψ)).toReal) =
      fun ψ ↦ finiteGibbsWeight α lam beta nu L ψ * f ψ := by
    ext ψ; rw [ENNReal.toReal_ofReal (finiteGibbsWeight_pos α lam beta nu L ψ).le, mul_comm]
  rwa [heq]

theorem integral_finiteGibbsMeasure {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_range : HasInteractionRange ℓ α) {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    (nu : ℝ) (L : ℕ) (f : (PeriodicBox d L → ℂ) → ℝ) :
    (∫ ψ, f ψ ∂finiteGibbsMeasure α lam beta nu L) =
      (finiteGibbsPartition α lam beta nu L)⁻¹ *
        ∫ ψ, finiteGibbsWeight α lam beta nu L ψ * f ψ := by
  have hZ := finiteGibbsPartition_pos hα_range hlam hbeta nu L
  rw [finiteGibbsMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hZ.le),
    smul_eq_mul, integral_withDensity_eq_integral_toReal_smul
      (f := fun ψ ↦ ENNReal.ofReal (finiteGibbsWeight α lam beta nu L ψ))
      (ENNReal.measurable_ofReal.comp (measurable_finiteGibbsWeight α lam beta nu L))
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun ψ ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (finiteGibbsWeight_pos α lam beta nu L ψ).le, smul_eq_mul]

end Papers.arxiv_2303_06325
