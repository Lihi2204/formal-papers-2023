module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiling Yue, Howard H. Yang, Meng Zhang,
   Nikolaos Pappas, "Age of Information Under Frame Slotted ALOHA-Based Status Updating
   Protocol", arXiv:2303.03895 (v1), https://arxiv.org/abs/2303.03895. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.Probability.PointProcess.Poisson.Basic

import PaperLib.Probability.PointProcess.KingmanCharacteristic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Data.ENNReal.Inv
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Stochastic Geometry and Analytic Tools

Develops the spatial integration, Euler-Beta improper integral, power-series summation, and
Poisson probability generating functional (PGFL) infrastructure used in the stochastic-geometry
analysis of Frame Slotted ALOHA networks over the Euclidean plane.

## Main declarations

- `Papers.arxiv_2303_03895.Plane`, `Papers.arxiv_2303_03895.planeLebesgue`,
  `Papers.arxiv_2303_03895.sigmaFinite_planeLebesgue`: canonical Euclidean plane and
  scaled planar Lebesgue intensity measure.
- `Papers.arxiv_2303_03895.lintegral_radial_plane`,
  `Papers.arxiv_2303_03895.integrable_radial_plane_iff`,
  `Papers.arxiv_2303_03895.integral_radial_plane`: polar-coordinate integration of radial
  functions on the Euclidean plane.
- `Papers.arxiv_2303_03895.realChoose`, `Papers.arxiv_2303_03895.realChoose_eq_gamma_div`,
  `Papers.arxiv_2303_03895.integrableOn_rpow_div_add`,
  `Papers.arxiv_2303_03895.integrableOn_rpow_div_add_pow`,
  `Papers.arxiv_2303_03895.integral_rpow_div_add`,
  `Papers.arxiv_2303_03895.integral_rpow_div_add_gamma`,
  `Papers.arxiv_2303_03895.integral_rpow_div_add_pow`,
  `Papers.arxiv_2303_03895.integral_rpow_div_add_pow_gamma`,
  `Papers.arxiv_2303_03895.hasSum_bipolar_var_series`: real binomial coefficients, Euler-Beta
  improper integrals on `(0, ∞)`, and the binomial variance series identity.
- `Papers.arxiv_2303_03895.poisson_pgfl_le_one`, `Papers.arxiv_2303_03895.ennExp`,
  `Papers.arxiv_2303_03895.poisson_lintegral_exp_ge_one`,
  `Papers.arxiv_2303_03895.poisson_pgfl_ge_one`,
  `Papers.arxiv_2303_03895.exp_integral_log_sum_dirac`: Poisson point process PGFLs for test
  functions bounded above or below by `1`, and the exponential-of-log-integral product bridge for
  countable Dirac sums.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_03895

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Real Topology

/-! ### Canonical Euclidean plane and homogeneous intensity -/

/-- The canonical two-dimensional Euclidean plane `ℝ²`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Homogeneous planar intensity measure `lam • volume` on `Plane`. -/
def planeLebesgue (lam : ℝ) : Measure Plane :=
  ENNReal.ofReal lam • (volume : Measure Plane)

/-- Defining equation for `planeLebesgue`. -/
theorem planeLebesgue_def (lam : ℝ) :
    planeLebesgue lam = ENNReal.ofReal lam • (volume : Measure Plane) := by rfl

/-- The homogeneous planar intensity measure `planeLebesgue lam` is sigma-finite. -/
theorem sigmaFinite_planeLebesgue (lam : ℝ) : SigmaFinite (planeLebesgue lam) := by
  rw [planeLebesgue_def]
  change SigmaFinite (lam.toNNReal • (volume : Measure Plane))
  infer_instance

/-- Scoped sigma-finiteness instance for `planeLebesgue`. -/
scoped instance instSigmaFinitePlaneLebesgue (lam : ℝ) : SigmaFinite (planeLebesgue lam) :=
  sigmaFinite_planeLebesgue lam

/-! ### Radial polar-coordinate integration on `Plane` -/

private def prodToPlaneEquiv : ℝ × ℝ ≃ᵐ Plane :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma measurePreserving_prodToPlaneEquiv :
    MeasurePreserving prodToPlaneEquiv (volume : Measure (ℝ × ℝ)) (volume : Measure Plane) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
    (volume_preserving_finTwoArrow ℝ).symm

private lemma norm_prodToPlaneEquiv_polarCoord_symm {ρ φ : ℝ} (hρ : 0 < ρ) :
    ‖prodToPlaneEquiv (polarCoord.symm (ρ, φ))‖ = ρ := by
  rw [EuclideanSpace.norm_eq]
  simp only [prodToPlaneEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_toLp,
    MeasurableEquiv.finTwoArrow_symm_apply, polarCoord_symm_apply, Fin.sum_univ_two,
    Fin.cons_zero, Fin.cons_one, Real.norm_eq_abs, sq_abs]
  have hsq : (ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2 = ρ ^ 2 := by
    calc (ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2
        = ρ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = ρ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [hsq, Real.sqrt_sq hρ.le]

/-- Lebesgue integration of a radial extended nonnegative function on `Plane` in polar
coordinates. -/
theorem lintegral_radial_plane {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : Plane, g ‖x‖ =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal ρ * g ρ := by
  rw [← measurePreserving_prodToPlaneEquiv.lintegral_comp_emb
    prodToPlaneEquiv.measurableEmbedding, ← lintegral_comp_polarCoord_symm]
  have hcongr :
      ∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 • g ‖prodToPlaneEquiv (polarCoord.symm p)‖ =
        ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal p.1 * g p.1 := by
    refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp ↦ ?_
    simp only [smul_eq_mul, norm_prodToPlaneEquiv_polarCoord_symm hp.1]
  rw [hcongr, Measure.volume_eq_prod (α := ℝ) (β := ℝ), ← Measure.prod_restrict,
    lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * g p.1)
      ((ENNReal.measurable_ofReal.comp measurable_fst).mul (hg.comp measurable_fst)).aemeasurable]
  simp_rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add,
    ← two_mul]
  rw [lintegral_mul_const (f := fun ρ ↦ ENNReal.ofReal ρ * g ρ) _
    (ENNReal.measurable_ofReal.mul hg), mul_comm]

/-- A measurable radial real function on `Plane` is integrable iff `ρ ↦ ρ * g ρ` is integrable on
`(0, ∞)`. -/
theorem integrable_radial_plane_iff {g : ℝ → ℝ} (hg : Measurable g) :
    Integrable (fun x : Plane ↦ g ‖x‖) ↔ IntegrableOn (fun ρ ↦ ρ * g ρ) (Set.Ioi 0) := by
  have hm1 : AEStronglyMeasurable (fun x : Plane ↦ g ‖x‖) volume :=
    (hg.comp continuous_norm.measurable).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun ρ : ℝ ↦ ρ * g ρ) (volume.restrict (Set.Ioi 0)) :=
    (measurable_id.mul hg).aestronglyMeasurable
  have hlin :
      ∫⁻ x : Plane, ‖g ‖x‖‖ₑ =
        ENNReal.ofReal (2 * Real.pi) * ∫⁻ ρ in Set.Ioi (0 : ℝ), ‖ρ * g ρ‖ₑ := by
    have h1 := lintegral_radial_plane (g := fun r ↦ ENNReal.ofReal |g r|)
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hg))
    have hlhs : (fun x : Plane ↦ ‖g ‖x‖‖ₑ) = fun x : Plane ↦ ENNReal.ofReal |g ‖x‖| := by
      ext x; rw [Real.eNorm_eq_ofReal_abs]
    rw [hlhs, h1]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_pos hρ, ENNReal.ofReal_mul (le_of_lt hρ)]
  constructor
  · intro h
    refine ⟨hm2, ?_⟩
    have hlt : ∫⁻ x : Plane, ‖g ‖x‖‖ₑ < ∞ := h.hasFiniteIntegral
    rw [hlin] at hlt
    exact (ENNReal.mul_lt_top_iff.mp hlt).elim (fun h' ↦ h'.2) fun h' ↦
      h'.elim (fun h0 ↦ absurd h0 (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne')
        (fun h0 ↦ by rw [HasFiniteIntegral, h0]; exact ENNReal.zero_lt_top)
  · intro h
    refine ⟨hm1, ?_⟩
    rw [HasFiniteIntegral, hlin]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.hasFiniteIntegral

/-- Bochner integration of a radial integrable function on `Plane` in polar coordinates. -/
theorem integral_radial_plane {g : ℝ → ℝ} (hg : Measurable g)
    (hint : IntegrableOn (fun ρ ↦ ρ * g ρ) (Set.Ioi 0)) :
    ∫ x : Plane, g ‖x‖ = 2 * Real.pi * ∫ ρ in Set.Ioi (0 : ℝ), ρ * g ρ := by
  have hplane : Integrable (fun x : Plane ↦ g ‖x‖) := (integrable_radial_plane_iff hg).mpr hint
  have hpos :
      ∫⁻ x : Plane, ENNReal.ofReal (g ‖x‖) =
        ENNReal.ofReal (2 * Real.pi) * ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal (ρ * g ρ) := by
    rw [lintegral_radial_plane (g := fun r ↦ ENNReal.ofReal (g r)) hg.ennreal_ofReal]
    congr 1
    exact setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦
      (ENNReal.ofReal_mul (le_of_lt hρ)).symm
  have hneg :
      ∫⁻ x : Plane, ENNReal.ofReal (-g ‖x‖) =
        ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal (-(ρ * g ρ)) := by
    rw [lintegral_radial_plane (g := fun r ↦ ENNReal.ofReal (-g r)) hg.neg.ennreal_ofReal]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
    rw [← ENNReal.ofReal_mul (le_of_lt hρ), mul_neg]
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hplane,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint, hpos, hneg,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal Real.two_pi_pos.le, mul_sub]

/-! ### Real binomial coefficients and Euler-Beta improper integrals -/

/-- Generalized real binomial coefficient `x * (x - 1) * ... * (x - n + 1) / n!`. -/
def realChoose (x : ℝ) (n : ℕ) : ℝ :=
  (∏ j ∈ Finset.range n, (x - j)) / (n.factorial : ℝ)

/-- Defining equation for `realChoose`. -/
theorem realChoose_def (x : ℝ) (n : ℕ) :
    realChoose x n = (∏ j ∈ Finset.range n, (x - j)) / (n.factorial : ℝ) := by rfl

/-- At `n = 0`, the real binomial coefficient equals `1`. -/
@[simp]
theorem realChoose_zero (x : ℝ) : realChoose x 0 = 1 := by simp [realChoose_def]

/-- Recurrence relation for the real binomial coefficient. -/
theorem realChoose_succ (x : ℝ) (n : ℕ) :
    realChoose x (n + 1) = realChoose x n * (x - n) / (n + 1) := by
  rw [realChoose_def, realChoose_def, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), (by positivity : (n : ℝ) + 1 ≠ 0)]

private lemma sub_nat_ne_zero_of_Ioo {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (m : ℕ) :
    δ - (m : ℝ) ≠ 0 := by
  cases m with
  | zero => simp [hδ0.ne']
  | succ k => have : (1 : ℝ) ≤ (k + 1 : ℕ) := (by exact_mod_cast Nat.succ_pos k); linarith

private lemma Gamma_sub_nat_ne_zero_of_Ioo {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (m : ℕ) :
    Real.Gamma (δ - (m : ℝ)) ≠ 0 := by
  refine Real.Gamma_ne_zero fun j h ↦ ?_
  have hlt : (m : ℤ) - (j : ℤ) < 1 := by
    exact_mod_cast (show (((m : ℤ) - (j : ℤ) : ℤ) : ℝ) < ((1 : ℤ) : ℝ) by push_cast; linarith)
  have hgt : (0 : ℤ) < (m : ℤ) - (j : ℤ) := by
    exact_mod_cast (show ((0 : ℤ) : ℝ) < (((m : ℤ) - (j : ℤ) : ℤ) : ℝ) by push_cast; linarith)
  omega

/-- Representation of `realChoose (δ - 1) (k - 1)` as a ratio of Gamma values for `0 < δ < 1` and
`1 ≤ k`. -/
theorem realChoose_eq_gamma_div {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {k : ℕ} (hk : 1 ≤ k) :
    realChoose (δ - 1) (k - 1) = Real.Gamma δ / (Real.Gamma k * Real.Gamma (δ - k + 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  simp only [Nat.add_sub_cancel]
  induction n with
  | zero => simp [Real.Gamma_one, (Real.Gamma_pos_of_pos hδ0).ne']
  | succ n ih =>
    rw [realChoose_succ, ih]
    have hfac1 : Real.Gamma ((n + 1 + 1 : ℕ) : ℝ) =
        ((n + 1 : ℕ) : ℝ) * Real.Gamma ((n + 1 : ℕ) : ℝ) := by
      rw [show ((n + 1 + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity)]
    have hsimp : δ - ((n + 1 + 1 : ℕ) : ℝ) + 1 = δ - ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    have hne : δ - ((n + 1 + 1 : ℕ) : ℝ) + 1 ≠ 0 := hsimp ▸ sub_nat_ne_zero_of_Ioo hδ0 hδ1 (n + 1)
    have hgam : Real.Gamma (δ - ((n + 1 : ℕ) : ℝ) + 1) =
        (δ - ((n + 1 + 1 : ℕ) : ℝ) + 1) * Real.Gamma (δ - ((n + 1 + 1 : ℕ) : ℝ) + 1) := by
      rw [show δ - ((n + 1 : ℕ) : ℝ) + 1 = (δ - ((n + 1 + 1 : ℕ) : ℝ) + 1) + 1 by
        push_cast; ring, Real.Gamma_add_one hne]
    have hgk : Real.Gamma ((n + 1 : ℕ) : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hgd : Real.Gamma (δ - ((n + 1 + 1 : ℕ) : ℝ) + 1) ≠ 0 :=
      hsimp ▸ Gamma_sub_nat_ne_zero_of_Ioo hδ0 hδ1 (n + 1)
    rw [hfac1, hgam, show δ - 1 - (n : ℝ) = δ - ((n + 1 + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring]
    field_simp [hgk, hgd, hne]

private lemma mobius_image_Ioo {m : ℝ} (hm : 0 < m) :
    (fun t : ℝ ↦ m * t / (1 - t)) '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (0 : ℝ) := by
  ext u
  refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ div_pos (mul_pos hm ht.1) (sub_pos.mpr ht.2), fun hu ↦ ?_⟩
  have hum : 0 < u + m := add_pos hu hm
  refine ⟨u / (u + m), ⟨div_pos hu hum, (div_lt_one hum).mpr (by linarith)⟩, ?_⟩
  field_simp [hum.ne', hm.ne']; ring

private lemma mobius_injOn_Ioo {m : ℝ} (hm : 0 < m) :
    Set.InjOn (fun t : ℝ ↦ m * t / (1 - t)) (Set.Ioo (0 : ℝ) 1) := fun t₁ ht₁ t₂ ht₂ h ↦ by
  have heq := (div_eq_div_iff (sub_pos.mpr ht₁.2).ne' (sub_pos.mpr ht₂.2).ne').mp h
  nlinarith

private lemma mobius_hasDerivWithinAt {m t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (fun s : ℝ ↦ m * s / (1 - s)) (m / (1 - t) ^ 2) (Set.Ioo 0 1) t := by
  have hnum : HasDerivAt (fun s : ℝ ↦ m * s) m t := by simpa using (hasDerivAt_id t).const_mul m
  have hden : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  exact ((hnum.div hden (sub_pos.mpr ht.2).ne').congr_deriv (by ring)).hasDerivWithinAt

private lemma beta_sub_pointwise {δ m t : ℝ} (hm : 0 < m) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    |m / (1 - t) ^ 2| * ((m * t / (1 - t)) ^ (δ - 1) / (m * t / (1 - t) + m) ^ k) =
      m ^ (δ - (k : ℝ)) * (t ^ (δ - 1) * (1 - t) ^ ((k : ℝ) - δ - 1)) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hadd : m * t / (1 - t) + m = m / (1 - t) := by field_simp [h1t.ne']; ring
  rw [abs_of_pos (div_pos hm (sq_pos_of_pos h1t)), hadd,
    Real.div_rpow (mul_nonneg hm.le ht.1.le) h1t.le, Real.mul_rpow hm.le ht.1.le, div_pow]
  have hmp : m ^ (δ - (k : ℝ)) = m * m ^ (δ - 1) / m ^ k := by
    calc m ^ (δ - (k : ℝ)) = m ^ ((1 : ℝ) + (δ - 1) - (k : ℝ)) := by congr 1; ring
      _ = m * m ^ (δ - 1) / m ^ k := by
          rw [Real.rpow_sub hm, Real.rpow_add hm, Real.rpow_one, Real.rpow_natCast]
  have h1tp : (1 - t) ^ ((k : ℝ) - δ - 1) = (1 - t) ^ k / ((1 - t) ^ 2 * (1 - t) ^ (δ - 1)) := by
    rw [← Real.rpow_natCast (1 - t) k, ← Real.rpow_natCast (1 - t) 2,
      ← Real.rpow_add h1t, ← Real.rpow_sub h1t]
    congr 1; push_cast; ring
  rw [hmp, h1tp]
  field_simp [pow_ne_zero k hm.ne', pow_ne_zero 2 h1t.ne',
    (Real.rpow_pos_of_pos h1t _).ne', pow_ne_zero k h1t.ne']

private lemma beta_ofReal_integrand {a b t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ((t ^ (a - 1) * (1 - t) ^ (b - 1) : ℝ) : ℂ) =
      (t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((b : ℂ) - 1) := by
  rw [show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
    show (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) by push_cast; rfl,
    show (b : ℂ) - 1 = ((b - 1 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow ht.1.le, ← Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le),
    Complex.ofReal_mul]

private lemma integrableOn_beta_real {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1)) (Set.Ioo 0 1) := by
  have hc := Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (b : ℂ))
    (by simpa using ha) (by simpa using hb)
  have hioo : IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((b : ℂ) - 1)) (Set.Ioo 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hc).mono_set
      Set.Ioo_subset_Ioc_self
  refine IntegrableOn.congr_fun (Complex.reCLM.integrable_comp hioo) (fun t ht ↦ ?_)
    measurableSet_Ioo
  simp only [Complex.reCLM_apply, ← beta_ofReal_integrand ht, Complex.ofReal_re]

private lemma integral_beta_real {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (b - 1) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  apply Complex.ofReal_injective
  have h1 : ((∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (b - 1) : ℝ) : ℂ) =
      Complex.betaIntegral a b := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, ← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ beta_ofReal_integrand ht
  rw [h1, Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ)
    (by simpa using ha) (by simpa using hb)]
  simp only [Complex.Gamma_ofReal, ← Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div]

private lemma Gamma_nat_add_one_sub {δ : ℝ} (hδ1 : δ < 1) (n : ℕ) :
    Real.Gamma ((n + 1 : ℕ) - δ) =
      ((-1 : ℝ) ^ n * ∏ j ∈ Finset.range n, (δ - 1 - (j : ℝ))) * Real.Gamma (1 - δ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcast : (((n + 1 + 1 : ℕ) : ℝ) - δ) = (((n + 1 : ℕ) : ℝ) - δ) + 1 := by
      push_cast; ring
    have hpos : 0 < ((n + 1 : ℕ) : ℝ) - δ := by
      have : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
      linarith
    rw [hcast, Real.Gamma_add_one hpos.ne', ih, Finset.prod_range_succ, pow_succ]
    have hneg : ((n + 1 : ℕ) : ℝ) - δ = -(δ - 1 - (n : ℝ)) := by push_cast; ring
    rw [hneg]; ring

/-- Integrability of `u ↦ u ^ (δ - 1) / (u + m) ^ k` on `(0, ∞)` for `0 < δ < 1`, `0 < m`, and
`1 ≤ k`. -/
theorem integrableOn_rpow_div_add_pow {δ m : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hm : 0 < m)
    {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun u : ℝ ↦ u ^ (δ - 1) / (u + m) ^ k) (Set.Ioi 0) := by
  rw [← mobius_image_Ioo hm,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun t ht ↦ mobius_hasDerivWithinAt ht) (mobius_injOn_Ioo hm)]
  have hkδ : 0 < (k : ℝ) - δ := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  exact IntegrableOn.congr_fun
    ((integrableOn_beta_real hδ0 hkδ).const_mul (m ^ (δ - (k : ℝ))))
    (fun t ht ↦ by simpa only [smul_eq_mul] using (beta_sub_pointwise hm ht k).symm)
    measurableSet_Ioo

/-- Integrability of `u ↦ u ^ (δ - 1) / (u + m)` on `(0, ∞)` for `0 < δ < 1` and `0 < m`. -/
theorem integrableOn_rpow_div_add {δ m : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hm : 0 < m) :
    IntegrableOn (fun u : ℝ ↦ u ^ (δ - 1) / (u + m)) (Set.Ioi 0) := by
  simpa only [pow_one] using integrableOn_rpow_div_add_pow hδ0 hδ1 hm (k := 1) le_rfl

/-- Evaluation of the improper Euler-Beta integral `∫_{0}^{∞} u ^ (δ - 1) / (u + m) ^ k du` in
terms of `realChoose (δ - 1) (k - 1)`. -/
theorem integral_rpow_div_add_pow {δ m : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hm : 0 < m)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ (δ - 1) / (u + m) ^ k =
      m ^ (δ - k) * ((-1 : ℝ) ^ (k + 1) * Real.pi / Real.sin (Real.pi * δ)) *
        realChoose (δ - 1) (k - 1) := by
  rw [← mobius_image_Ioo hm,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun t ht ↦ mobius_hasDerivWithinAt ht) (mobius_injOn_Ioo hm)]
  have hcongr :
      ∫ t in Set.Ioo (0 : ℝ) 1,
          |m / (1 - t) ^ 2| • ((m * t / (1 - t)) ^ (δ - 1) / (m * t / (1 - t) + m) ^ k) =
        ∫ t in Set.Ioo (0 : ℝ) 1,
          m ^ (δ - (k : ℝ)) * (t ^ (δ - 1) * (1 - t) ^ ((k : ℝ) - δ - 1)) :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      simpa only [smul_eq_mul] using beta_sub_pointwise hm ht k
  have hkδ : 0 < (k : ℝ) - δ := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [hcongr, integral_const_mul, integral_beta_real hδ0 hkδ, add_sub_cancel]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have hgn : Real.Gamma ((n + 1 : ℕ) : ℝ) = (n.factorial : ℝ) := by
    push_cast; exact Real.Gamma_nat_eq_factorial n
  have hsign : (-1 : ℝ) ^ (n + 1 + 1) = (-1 : ℝ) ^ n := by
    rw [add_assoc, pow_add]; norm_num
  rw [Gamma_nat_add_one_sub hδ1 n, hgn, hsign, realChoose_def]
  have hrefl := Real.Gamma_mul_Gamma_one_sub δ
  calc m ^ (δ - ((n + 1 : ℕ) : ℝ)) *
        (Real.Gamma δ *
          (((-1 : ℝ) ^ n * ∏ j ∈ Finset.range n, (δ - 1 - (j : ℝ))) * Real.Gamma (1 - δ)) /
          (n.factorial : ℝ))
      = m ^ (δ - ((n + 1 : ℕ) : ℝ)) *
        ((-1 : ℝ) ^ n * (Real.Gamma δ * Real.Gamma (1 - δ))) *
        ((∏ j ∈ Finset.range n, (δ - 1 - (j : ℝ))) / (n.factorial : ℝ)) := by ring
    _ = m ^ (δ - ((n + 1 : ℕ) : ℝ)) *
        ((-1 : ℝ) ^ n * Real.pi / Real.sin (Real.pi * δ)) *
        ((∏ j ∈ Finset.range n, (δ - 1 - (j : ℝ))) / (n.factorial : ℝ)) := by
        rw [hrefl]; ring

/-- Evaluation of `∫_{0}^{∞} u ^ (δ - 1) / (u + m) ^ k du` in terms of Gamma values. -/
theorem integral_rpow_div_add_pow_gamma {δ m : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hm : 0 < m)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ (δ - 1) / (u + m) ^ k =
      m ^ (δ - k) * ((-1 : ℝ) ^ (k + 1) * Real.pi / Real.sin (Real.pi * δ)) *
        (Real.Gamma δ / (Real.Gamma k * Real.Gamma (δ - k + 1))) := by
  rw [integral_rpow_div_add_pow hδ0 hδ1 hm hk, realChoose_eq_gamma_div hδ0 hδ1 hk]

/-- Evaluation of `∫_{0}^{∞} u ^ (δ - 1) / (u + m) du` via Euler's reflection formula. -/
theorem integral_rpow_div_add {δ m : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hm : 0 < m) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ (δ - 1) / (u + m) =
      m ^ (δ - 1) * (Real.pi / Real.sin (Real.pi * δ)) := by
  simpa using integral_rpow_div_add_pow hδ0 hδ1 hm (k := 1) le_rfl

/-- Evaluation of `∫_{0}^{∞} u ^ (δ - 1) / (u + m) du` in terms of `Real.Gamma`. -/
theorem integral_rpow_div_add_gamma {δ m : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hm : 0 < m) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ (δ - 1) / (u + m) =
      m ^ (δ - 1) * (Real.Gamma δ * Real.Gamma (1 - δ)) := by
  rw [integral_rpow_div_add hδ0 hδ1 hm, Real.Gamma_mul_Gamma_one_sub δ]

private lemma hasSum_add_two_mul_pow_succ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun j : ℕ ↦ ((j : ℝ) + 2) * r ^ (j + 1)) (2 * r / (1 - r) + r ^ 2 / (1 - r) ^ 2) := by
  have h1 : HasSum (fun n : ℕ ↦ (n : ℝ) * r ^ n) (r / (1 - r) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hr0])
  have h2 : HasSum (fun n : ℕ ↦ r ^ n) (1 - r)⁻¹ := hasSum_geometric_of_lt_one hr0 hr1
  have h12 : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * r ^ n) (r / (1 - r) ^ 2 + (1 - r)⁻¹) := by
    convert h1.add h2 using 1
    ext n; ring
  have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ ((n : ℝ) + 1) * r ^ n) 1).mpr h12
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_zero, mul_one] at hshift
  convert hshift using 1
  · ext j; push_cast; ring
  · have hne : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
    field_simp [hne]; ring

/-- Closed-form evaluation of the alternating real-binomial variance series for `0 < δ < 1` and
`0 ≤ β < 1`. -/
theorem hasSum_bipolar_var_series {δ β : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    HasSum (fun j : ℕ ↦ (j + 2 : ℝ) * realChoose (δ - 1) j * (-β) ^ (j + 1))
      (-(2 * β * (1 - β) ^ (δ - 1) + (1 - δ) * β ^ 2 * (1 - β) ^ (δ - 2))) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hsin : 0 < Real.sin (Real.pi * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hδ0) (by nlinarith [Real.pi_pos])
  have hc_pos : 0 < Real.pi / Real.sin (Real.pi * δ) := div_pos Real.pi_pos hsin
  let g : ℕ → ℝ → ℝ := fun j u ↦ ((j : ℝ) + 2) * β ^ (j + 1) * (u ^ (δ - 1) / (u + 1) ^ (j + 1))
  let F : ℝ → ℝ := fun u ↦
    2 * β * (u ^ (δ - 1) / (u + (1 - β))) + β ^ 2 * (u ^ (δ - 1) / (u + (1 - β)) ^ 2)
  have hg_meas (j : ℕ) : Measurable (g j) := by dsimp only [g]; fun_prop
  have hg_nonneg (j : ℕ) {u : ℝ} (hu : 0 < u) : 0 ≤ g j u :=
    mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hβ0 _))
      (div_nonneg (Real.rpow_pos_of_pos hu _).le (pow_pos (by linarith) _).le)
  have hF_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ F u :=
    add_nonneg
      (mul_nonneg (by positivity) (div_nonneg (Real.rpow_pos_of_pos hu _).le (by linarith)))
      (mul_nonneg (sq_nonneg β) (div_nonneg (Real.rpow_pos_of_pos hu _).le (sq_nonneg _)))
  have hpt {u : ℝ} (hu : 0 < u) : ENNReal.ofReal (F u) = ∑' j : ℕ, ENNReal.ofReal (g j u) := by
    have hr0 : 0 ≤ β / (u + 1) := div_nonneg hβ0 (by linarith)
    have hr1 : β / (u + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hsum_u := (hasSum_add_two_mul_pow_succ hr0 hr1).mul_left (u ^ (δ - 1))
    have hsum_eq : u ^ (δ - 1) *
        (2 * (β / (u + 1)) / (1 - β / (u + 1)) +
          (β / (u + 1)) ^ 2 / (1 - β / (u + 1)) ^ 2) = F u := by
      have hu1 : u + 1 ≠ 0 := by linarith
      have huβ : u + (1 - β) ≠ 0 := by linarith
      have h1r : 1 - β / (u + 1) = (u + (1 - β)) / (u + 1) := by field_simp [hu1]; ring
      rw [h1r]
      dsimp only [F]
      field_simp [hu1, huβ]
    have hterm_eq : (fun j : ℕ ↦ u ^ (δ - 1) * (((j : ℝ) + 2) * (β / (u + 1)) ^ (j + 1))) =
        fun j ↦ g j u := by
      ext j; dsimp only [g]; rw [div_pow]; ring
    rw [hsum_eq, hterm_eq] at hsum_u
    rw [← hsum_u.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hg_nonneg j hu) hsum_u.summable]
  have hlin_eq :
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (F u) =
        ∑' j : ℕ, ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (g j u) := by
    rw [← lintegral_tsum (f := fun j u ↦ ENNReal.ofReal (g j u))
      fun j ↦ (ENNReal.measurable_ofReal.comp (hg_meas j)).aemeasurable]
    exact setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ hpt hu
  have hF_int : IntegrableOn F (Set.Ioi 0) :=
    ((integrableOn_rpow_div_add hδ0 hδ1 h1β).const_mul (2 * β)).add
      ((integrableOn_rpow_div_add_pow hδ0 hδ1 h1β (k := 2) (by decide)).const_mul (β ^ 2))
  have hg_int (j : ℕ) : IntegrableOn (g j) (Set.Ioi 0) :=
    (integrableOn_rpow_div_add_pow hδ0 hδ1 zero_lt_one (k := j + 1) (Nat.succ_pos j)).const_mul _
  let S : ℝ := (Real.pi / Real.sin (Real.pi * δ)) *
    (2 * β * (1 - β) ^ (δ - 1) + (1 - δ) * β ^ 2 * (1 - β) ^ (δ - 2))
  have hlhs_val : ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (F u) = ENNReal.ofReal S := by
    rw [← ofReal_integral_eq_lintegral_ofReal hF_int
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun _ hu ↦ hF_nonneg hu))]
    congr 1
    dsimp only [F, S]
    rw [integral_add ((integrableOn_rpow_div_add hδ0 hδ1 h1β).const_mul (2 * β))
      ((integrableOn_rpow_div_add_pow hδ0 hδ1 h1β (k := 2) (by decide)).const_mul (β ^ 2)),
      integral_const_mul, integral_const_mul, integral_rpow_div_add hδ0 hδ1 h1β,
      integral_rpow_div_add_pow hδ0 hδ1 h1β (k := 2) (by decide)]
    have hrc1 : realChoose (δ - 1) (2 - 1) = δ - 1 := by simp [realChoose_def]
    rw [hrc1]; push_cast; ring
  let a : ℕ → ℝ := fun j ↦
    (Real.pi / Real.sin (Real.pi * δ)) *
      (-(((j : ℝ) + 2) * realChoose (δ - 1) j * (-β) ^ (j + 1)))
  have hg_val (j : ℕ) : ∫ u in Set.Ioi (0 : ℝ), g j u = a j := by
    dsimp only [g, a]
    rw [integral_const_mul,
      integral_rpow_div_add_pow hδ0 hδ1 zero_lt_one (k := j + 1) (Nat.succ_pos j),
      Real.one_rpow, one_mul, Nat.add_sub_cancel]
    have hpow : (-β) ^ (j + 1) = (-1 : ℝ) ^ (j + 1) * β ^ (j + 1) := by
      rw [← mul_pow, neg_one_mul]
    rw [hpow, pow_succ (-1 : ℝ) (j + 1)]; ring
  have hg_ae_nonneg (j : ℕ) : ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 ≤ g j u :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun _ hu ↦ hg_nonneg j hu)
  have hrhs_val (j : ℕ) :
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (g j u) = ENNReal.ofReal (a j) :=
    (ofReal_integral_eq_lintegral_ofReal (hg_int j) (hg_ae_nonneg j)).symm.trans
      (congrArg ENNReal.ofReal (hg_val j))
  have ha_nonneg (j : ℕ) : 0 ≤ a j := hg_val j ▸ integral_nonneg_of_ae (hg_ae_nonneg j)
  simp_rw [hrhs_val] at hlin_eq
  rw [hlhs_val] at hlin_eq
  have ha_summable : Summable a :=
    (ENNReal.summable_toReal (hlin_eq ▸ ENNReal.ofReal_ne_top)).congr
      fun j ↦ ENNReal.toReal_ofReal (ha_nonneg j)
  have hS_nonneg : 0 ≤ S := mul_nonneg hc_pos.le (add_nonneg
    (mul_nonneg (by positivity) (Real.rpow_pos_of_pos h1β _).le)
    (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg β)) (Real.rpow_pos_of_pos h1β _).le))
  have htsum_eq : ∑' j : ℕ, a j = S := by
    have h1 := congrArg ENNReal.toReal hlin_eq.symm
    rw [ENNReal.toReal_ofReal hS_nonneg, ← ENNReal.ofReal_tsum_of_nonneg ha_nonneg ha_summable,
      ENNReal.toReal_ofReal (tsum_nonneg ha_nonneg)] at h1
    exact h1
  have hcancel :
      -(Real.sin (Real.pi * δ) / Real.pi) * (Real.pi / Real.sin (Real.pi * δ)) = -1 := by
    field_simp [Real.pi_pos.ne', hsin.ne']
  have hscaled := (htsum_eq ▸ ha_summable.hasSum).mul_left (-(Real.sin (Real.pi * δ) / Real.pi))
  convert hscaled using 1
  · ext j; dsimp only [a]; rw [← mul_assoc, hcancel]; ring
  · dsimp only [S]; rw [← mul_assoc, hcancel]; ring

/-! ### Poisson Point Process PGFL and Dirac-sum bridge -/

/-- Probability generating functional of a Poisson random measure for measurable test functions
`0 < v x ≤ 1` with `1 - v ∈ L¹(Λ)`. -/
theorem poisson_pgfl_le_one {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N Λ)
    {v : X → ℝ} (hv_meas : Measurable v) (hv_pos : ∀ x, 0 < v x) (hv_le : ∀ x, v x ≤ 1)
    (hv_int : Integrable (fun x ↦ 1 - v x) Λ) :
    (∀ᵐ ω ∂P, Integrable (fun x ↦ Real.log (v x)) (N ω)) ∧
      Integrable (fun ω ↦ Real.exp (∫ x, Real.log (v x) ∂N ω)) P ∧
      ∫ ω, Real.exp (∫ x, Real.log (v x) ∂N ω) ∂P = Real.exp (- ∫ x, (1 - v x) ∂Λ) := by
  let := hN.isProbabilityMeasure
  let f : X → ℝ := fun x ↦ -Real.log (v x)
  have hf_meas : Measurable f := hv_meas.log.neg
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ neg_nonneg.mpr (Real.log_nonpos (hv_pos x).le (hv_le x))
  have h1sub (x : X) : 1 - Real.exp (-f x) = 1 - v x := by
    simp only [f, neg_neg, Real.exp_log (hv_pos x)]
  have hf_min : Integrable (fun x ↦ min |f x| 1) Λ := by
    refine (hv_int.const_mul 2).mono'
      ((continuous_abs.measurable.comp hf_meas).min measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (le_min (abs_nonneg _) zero_le_one), abs_of_nonneg (hf0 x), ← h1sub x]
    exact Real.min_le_two_mul_one_sub_exp_neg (hf0 x)
  have hae : ∀ᵐ ω ∂P, Integrable (fun x ↦ Real.log (v x)) (N ω) :=
    (hN.ae_integrable_of_integrable_min hf_meas hf_min).mono fun ω hω ↦
      hω.neg.congr (Eventually.of_forall fun x ↦ by simp [f])
  have hmeas_exp : Measurable fun ω ↦ Real.exp (∫ x, Real.log (v x) ∂N ω) :=
    ((hv_meas.log.stronglyMeasurable.integral_kernel (κ := ⟨N, hN.measurable⟩)).measurable).exp
  have hint_exp : Integrable (fun ω ↦ Real.exp (∫ x, Real.log (v x) ∂N ω)) P :=
    (integrable_const (1 : ℝ)).mono' hmeas_exp.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
        exact integral_nonpos fun x ↦ Real.log_nonpos (hv_pos x).le (hv_le x))
  have hlap := hN.laplace_eq_neg hf_meas hf0 hf_min
  simp_rw [h1sub] at hlap
  rw [show (fun ω ↦ Real.exp (- ∫ x, f x ∂N ω)) =
      fun ω ↦ Real.exp (∫ x, Real.log (v x) ∂N ω) by
    ext ω; dsimp only [f]; rw [integral_neg, neg_neg]] at hlap
  exact ⟨hae, hint_exp, hlap⟩

/-- Extended nonnegative exponential `x ↦ exp(x)` on `ℝ≥0∞`, taking `⊤` to `⊤`. -/
def ennExp (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = ⊤ then ⊤ else ENNReal.ofReal (Real.exp x.toReal)

/-- Defining equation for `ennExp`. -/
theorem ennExp_def (x : ℝ≥0∞) :
    ennExp x = if x = ⊤ then ⊤ else ENNReal.ofReal (Real.exp x.toReal) := by rfl

private lemma ennExp_eq_erealExp (x : ℝ≥0∞) : ennExp x = EReal.exp x.toEReal := by
  by_cases hx : x = ⊤
  · simp [ennExp_def, hx]
  · rw [ennExp_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hx), ← ENNReal.ofReal_toReal hx]
    simp [ENNReal.toReal_ofReal ENNReal.toReal_nonneg, EReal.coe_ennreal_ofReal]

/-- The extended exponential of `0` is `1`. -/
@[simp] theorem ennExp_zero : ennExp 0 = 1 := by simp [ennExp_def]

/-- The extended exponential of `⊤` is `⊤`. -/
@[simp] theorem ennExp_top : ennExp ⊤ = ⊤ := by simp [ennExp_def]

/-- On finite real `r ≥ 0`, `ennExp (ENNReal.ofReal r) = ENNReal.ofReal (Real.exp r)`. -/
@[simp] theorem ennExp_ofReal {r : ℝ} (hr : 0 ≤ r) :
    ennExp (ENNReal.ofReal r) = ENNReal.ofReal (Real.exp r) := by
  rw [ennExp_def, ite_eq_right_iff.mpr (fun h ↦ absurd h ENNReal.ofReal_ne_top),
    ENNReal.toReal_ofReal hr]

/-- The extended exponential converts addition to multiplication on `ℝ≥0∞`. -/
theorem ennExp_add (a b : ℝ≥0∞) : ennExp (a + b) = ennExp a * ennExp b := by
  simp_rw [ennExp_eq_erealExp]; rw [EReal.coe_ennreal_add, EReal.exp_add]

/-- Every value of `ennExp` is at least `1`. -/
theorem one_le_ennExp (x : ℝ≥0∞) : 1 ≤ ennExp x := by
  rw [ennExp_eq_erealExp, ← EReal.exp_zero]
  exact EReal.exp_monotone (EReal.coe_ennreal_nonneg x)

/-- `ennExp` is monotone on `ℝ≥0∞`. -/
theorem monotone_ennExp : Monotone ennExp := fun _ _ hab ↦ by
  simp_rw [ennExp_eq_erealExp]
  exact EReal.exp_monotone (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hab)

/-- `ennExp` is continuous on `ℝ≥0∞`. -/
@[fun_prop] theorem continuous_ennExp : Continuous ennExp := by
  rw [show ennExp = fun x : ℝ≥0∞ ↦ EReal.exp x.toEReal from funext ennExp_eq_erealExp]
  exact ENNReal.continuous_exp.comp continuous_coe_ennreal_ereal

/-- `ennExp` is measurable on `ℝ≥0∞`. -/
@[fun_prop] theorem measurable_ennExp : Measurable ennExp := continuous_ennExp.measurable

private lemma ennExp_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) :
    ennExp (∑ i ∈ s, a i) = ∏ i ∈ s, ennExp (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, ennExp_add, ih, Finset.prod_insert hi]

private lemma ennExp_eq_top_iff {x : ℝ≥0∞} : ennExp x = ⊤ ↔ x = ⊤ := by
  rw [ennExp_def]; split_ifs with hx <;> simp [hx, ENNReal.ofReal_ne_top]

private lemma one_lt_ennExp {x : ℝ≥0∞} (hx : x ≠ 0) : 1 < ennExp x := by
  rw [ennExp_eq_erealExp, ← EReal.exp_zero]
  exact EReal.exp_strictMono (EReal.coe_ennreal_pos_iff_ne_zero.mpr hx)

private lemma ennExp_iSup_of_monotone {a : ℕ → ℝ≥0∞} (ha : Monotone a) :
    ennExp (⨆ n, a n) = ⨆ n, ennExp (a n) :=
  tendsto_nhds_unique (continuous_ennExp.continuousAt.tendsto.comp (tendsto_atTop_iSup ha))
    (tendsto_atTop_iSup (monotone_ennExp.comp ha))

private lemma lintegral_ennExp_mul_natCast_poissonMeasure (r : ℝ≥0) (c : ℝ≥0∞) :
    ∫⁻ k : ℕ, ennExp (c * k) ∂poissonMeasure r = ennExp ((r : ℝ≥0∞) * (ennExp c - 1)) := by
  by_cases hc : c = ⊤
  · subst hc
    by_cases hr : r = 0
    · subst hr; simp [poissonMeasure_zero]
    · have h1 : (⊤ : ℝ≥0∞) ≤ ∫⁻ k : ℕ, ennExp (⊤ * k) ∂poissonMeasure r := by
        have hpos : poissonMeasure r {1} ≠ 0 :=
          (poissonMeasure_singleton_ne_zero_iff r 1).mpr (Or.inl hr)
        calc (⊤ : ℝ≥0∞) = ennExp (⊤ * (1 : ℕ)) * poissonMeasure r {1} := by
              simp [ENNReal.top_mul hpos]
          _ = ∫⁻ k in ({1} : Set ℕ), ennExp (⊤ * k) ∂poissonMeasure r := by
              rw [lintegral_singleton]
          _ ≤ ∫⁻ k : ℕ, ennExp (⊤ * k) ∂poissonMeasure r := setLIntegral_le_lintegral _ _
      have hsub : (⊤ : ℝ≥0∞) - 1 = ⊤ := by simp
      rw [top_unique h1, ennExp_top, hsub,
        ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hr), ennExp_top]
  · lift c to ℝ≥0 using hc
    have hterm (k : ℕ) : ennExp ((c : ℝ≥0∞) * k) = ENNReal.ofReal ((Real.exp c) ^ k) := by
      have harg : (c : ℝ≥0∞) * k = ENNReal.ofReal ((c : ℝ) * (k : ℝ)) := by
        rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast]
      rw [harg, ennExp_ofReal (by positivity), ← Real.exp_nat_mul, mul_comm]
    simp_rw [hterm]
    rw [lintegral_ofReal_poissonMeasure (fun _ ↦ by positivity) r
      (hasSum_pow_poissonMeasure r (Real.exp c))]
    have hsub : ennExp (c : ℝ≥0∞) - 1 = ENNReal.ofReal (Real.exp c - 1) := by
      rw [← ENNReal.ofReal_coe_nnreal, ennExp_ofReal c.coe_nonneg,
        ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one]
    have hexp1 : 0 ≤ Real.exp (c : ℝ) - 1 := sub_nonneg.mpr (Real.one_le_exp c.coe_nonneg)
    rw [hsub, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul r.coe_nonneg,
      ennExp_ofReal (mul_nonneg r.coe_nonneg hexp1), mul_comm (r : ℝ)]

private lemma poisson_lintegral_exp_simple {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [IsFiniteMeasure Λ]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) (f : SimpleFunc X ℝ≥0∞) :
    ∫⁻ ω, ennExp (∫⁻ x, f x ∂N ω) ∂P = ennExp (∫⁻ x, (ennExp (f x) - 1) ∂Λ) := by
  classical
  let e := Fintype.equivFin f.range
  let A (i : f.range) : Set X := f ⁻¹' {i.val}
  have hm (i : f.range) : MeasurableSet (A i) := f.measurableSet_preimage _
  have hi : iIndepFun (fun i : f.range ↦ fun ω ↦ N ω (A i)) P := by
    apply iIndepFun.of_precomp e.symm.surjective
    exact hN.iIndepFun (fun i ↦ hm (e.symm i)) (fun _ ↦ measure_lt_top _ _)
      (fun i j hij ↦ (Set.disjoint_singleton.mpr
        (fun heq ↦ hij (e.symm.injective (Subtype.ext heq)))).preimage f)
  have heval (μ : Measure X) : ∫⁻ x, f x ∂μ = ∑ i : f.range, i.val * μ (A i) := by
    rw [f.lintegral_eq_lintegral, SimpleFunc.lintegral]
    exact (Finset.sum_coe_sort f.range (fun y ↦ y * μ (f ⁻¹' {y}))).symm
  have htransform (i : f.range) :
      ∫⁻ ω, ennExp (i.val * N ω (A i)) ∂P = ennExp (Λ (A i) * (ennExp i.val - 1)) := by
    rw [(hN.hasLaw (hm i) (measure_lt_top _ _)).lintegral_comp
      (f := fun t ↦ ennExp (i.val * t)) (by fun_prop),
      lintegral_map (by fun_prop) Measurable.of_discrete,
      lintegral_ennExp_mul_natCast_poissonMeasure, ENNReal.coe_toNNReal (measure_ne_top _ _)]
  simp_rw [heval, ennExp_sum]
  have hmeas (i : f.range) : Measurable (fun ω ↦ ennExp (i.val * N ω (A i))) :=
    measurable_ennExp.comp
      (measurable_const.mul ((Measure.measurable_coe (hm i)).comp hN.measurable))
  have hi' : iIndepFun (fun i : f.range ↦ fun ω ↦ ennExp (i.val * N ω (A i))) P := by
    simpa only [Function.comp_def] using
      hi.comp (fun i ↦ fun t ↦ ennExp (i.val * t)) (fun _ ↦ by fun_prop)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hi' hmeas]
  simp_rw [htransform]
  rw [← ennExp_sum]
  congr 1
  have hmap := (f.map (fun t ↦ ennExp t - 1)).lintegral_eq_lintegral Λ
  simp only [SimpleFunc.map_apply] at hmap
  rw [hmap, SimpleFunc.map_lintegral,
    ← Finset.sum_coe_sort f.range (fun t ↦ (ennExp t - 1) * Λ (f ⁻¹' {t}))]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma poisson_lintegral_exp_monotone {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (hN : Measurable N) {f : ℕ → X → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) (hmono : Monotone f)
    (hformula : ∀ n,
      ∫⁻ ω, ennExp (∫⁻ x, f n x ∂N ω) ∂P = ennExp (∫⁻ x, (ennExp (f n x) - 1) ∂Λ)) :
    ∫⁻ ω, ennExp (∫⁻ x, (⨆ n, f n x) ∂N ω) ∂P =
      ennExp (∫⁻ x, (ennExp (⨆ n, f n x) - 1) ∂Λ) := by
  have hlhs :
      ∫⁻ ω, ennExp (∫⁻ x, (⨆ n, f n x) ∂N ω) ∂P =
        ⨆ n, ∫⁻ ω, ennExp (∫⁻ x, f n x ∂N ω) ∂P := by
    have hpt (ω : Ω) :
        ennExp (∫⁻ x, (⨆ n, f n x) ∂N ω) = ⨆ n, ennExp (∫⁻ x, f n x ∂N ω) := by
      rw [lintegral_iSup hf hmono,
        ennExp_iSup_of_monotone (fun m n hmn ↦ lintegral_mono fun x ↦ hmono hmn x)]
    simp_rw [hpt]
    exact lintegral_iSup
      (fun n ↦ measurable_ennExp.comp ((Measure.measurable_lintegral (hf n)).comp hN))
      (fun m n hmn ω ↦ monotone_ennExp (lintegral_mono fun x ↦ hmono hmn x))
  have hrhs_pt (x : X) : ennExp (⨆ n, f n x) - 1 = ⨆ n, (ennExp (f n x) - 1) := by
    have hm : Monotone fun n ↦ ennExp (f n x) - 1 :=
      fun m n hmn ↦ tsub_le_tsub_right (monotone_ennExp (hmono hmn x)) 1
    refine tendsto_nhds_unique ?_ (tendsto_atTop_iSup hm)
    exact (ENNReal.continuous_sub_right 1).continuousAt.tendsto.comp
      (continuous_ennExp.continuousAt.tendsto.comp (tendsto_atTop_iSup fun m n hmn ↦ hmono hmn x))
  have hrhs :
      ennExp (∫⁻ x, (ennExp (⨆ n, f n x) - 1) ∂Λ) =
        ⨆ n, ennExp (∫⁻ x, (ennExp (f n x) - 1) ∂Λ) := by
    simp_rw [hrhs_pt]
    rw [lintegral_iSup (f := fun n x ↦ ennExp (f n x) - 1)
      (fun n ↦ (measurable_ennExp.comp (hf n)).sub measurable_const)
      (fun m n hmn x ↦ tsub_le_tsub_right (monotone_ennExp (hmono hmn x)) 1),
      ennExp_iSup_of_monotone (fun m n hmn ↦ lintegral_mono fun x ↦
        tsub_le_tsub_right (monotone_ennExp (hmono hmn x)) 1)]
  rw [hlhs, hrhs]
  exact iSup_congr hformula

private lemma poisson_lintegral_exp_finite {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [IsFiniteMeasure Λ]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ennExp (∫⁻ x, f x ∂N ω) ∂P = ennExp (∫⁻ x, (ennExp (f x) - 1) ∂Λ) := by
  simpa only [SimpleFunc.iSup_eapprox_apply hf] using
    poisson_lintegral_exp_monotone hN.measurable (fun n ↦ (SimpleFunc.eapprox f n).measurable)
      (SimpleFunc.monotone_eapprox f)
      (fun n ↦ poisson_lintegral_exp_simple hN (SimpleFunc.eapprox f n))

private lemma poisson_lintegral_exp_infinite_level {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) {f : X → ℝ≥0∞} (hf : Measurable f)
    {c : ℝ≥0∞} (hc : c ≠ 0) (hΛ : Λ {x | c ≤ f x} = ⊤) :
    ∫⁻ ω, ennExp (∫⁻ x, f x ∂N ω) ∂P = ennExp (∫⁻ x, (ennExp (f x) - 1) ∂Λ) := by
  let := hN.isProbabilityMeasure
  have hA : MeasurableSet {x | c ≤ f x} := measurableSet_le measurable_const hf
  have hlhs : ∫⁻ ω, ennExp (∫⁻ x, f x ∂N ω) ∂P = ⊤ := by
    have hae : ∀ᵐ ω ∂P, ennExp (∫⁻ x, f x ∂N ω) = ⊤ := by
      filter_upwards [hN.ae_eq_top hA hΛ] with ω hω
      have hbound := mul_meas_ge_le_lintegral (μ := N ω) hf c
      rw [hω, ENNReal.mul_top hc] at hbound
      rw [top_unique hbound, ennExp_top]
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  have hpos : 0 < ennExp c - 1 := tsub_pos_iff_lt.mpr (one_lt_ennExp hc)
  have hbound : (ennExp c - 1) * Λ {x | c ≤ f x} ≤ ∫⁻ x, (ennExp (f x) - 1) ∂Λ := by
    rw [← lintegral_indicator_const hA]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : c ≤ f x
    · simpa [hx] using tsub_le_tsub_right (monotone_ennExp hx) 1
    · simp [hx]
  rw [hΛ, ENNReal.mul_top hpos.ne'] at hbound
  rw [hlhs, top_unique hbound, ennExp_top]

/-- Extended nonnegative exponential moment formula (positive-exponent Laplace / PGFL identity)
for a Poisson random measure with arbitrary intensity `Λ` and arbitrary measurable `f : X → ℝ≥0∞`.
No integrability or sigma-finiteness assumption on `Λ` is required. -/
theorem poisson_lintegral_exp_ge_one {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N Λ)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ennExp (∫⁻ x, f x ∂N ω) ∂P = ennExp (∫⁻ x, (ennExp (f x) - 1) ∂Λ) := by
  classical
  let A (n : ℕ) : Set X := {x | (n + 1 : ℝ≥0∞)⁻¹ ≤ f x}
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_le measurable_const hf
  by_cases hfin : ∀ n, Λ (A n) < ⊤
  swap
  · obtain ⟨n, hn⟩ := not_forall.mp hfin
    exact poisson_lintegral_exp_infinite_level hN hf (by simp) (top_unique (not_lt.mp hn))
  let g (n : ℕ) : X → ℝ≥0∞ := (A n).indicator f
  have hg (n : ℕ) : Measurable (g n) := hf.indicator (hA n)
  rw [← ENNReal.iSup_indicator_inv_natCast_add_one_le f]
  refine poisson_lintegral_exp_monotone hN.measurable hg
    (ENNReal.monotone_indicator_inv_natCast_add_one_le f) fun n ↦ ?_
  let : IsFiniteMeasure (Λ.restrict (A n)) := isFiniteMeasure_restrict.mpr (hfin n).ne
  have hn := poisson_lintegral_exp_finite (hN.restrict (hA n)) hf
  convert hn using 2
  · ext ω; congr 1; rw [← lintegral_indicator (hA n)]
  · rw [← lintegral_indicator (hA n)]
    exact lintegral_congr fun x ↦ by by_cases hx : x ∈ A n <;> simp [A, hx]

/-- Probability generating functional of a Poisson random measure for measurable test functions
`1 ≤ v x` with `v - 1 ∈ L¹(Λ)`. -/
theorem poisson_pgfl_ge_one {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N Λ)
    {v : X → ℝ} (hv_meas : Measurable v) (hv_ge : ∀ x, 1 ≤ v x)
    (hv_int : Integrable (fun x ↦ v x - 1) Λ) :
    (∀ᵐ ω ∂P, Integrable (fun x ↦ Real.log (v x)) (N ω)) ∧
      Integrable (fun ω ↦ Real.exp (∫ x, Real.log (v x) ∂N ω)) P ∧
      ∫ ω, Real.exp (∫ x, Real.log (v x) ∂N ω) ∂P = Real.exp (∫ x, (v x - 1) ∂Λ) := by
  have hlog_nonneg (x : X) : 0 ≤ Real.log (v x) := Real.log_nonneg (hv_ge x)
  have hsub_nonneg (x : X) : 0 ≤ v x - 1 := sub_nonneg.mpr (hv_ge x)
  let f : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.log (v x))
  have hf_meas : Measurable f := hv_meas.log.ennreal_ofReal
  have hpgfl := poisson_lintegral_exp_ge_one hN hf_meas
  have hrhs_pt (x : X) : ennExp (f x) - 1 = ENNReal.ofReal (v x - 1) := by
    dsimp only [f]
    rw [ennExp_ofReal (hlog_nonneg x), Real.exp_log (zero_lt_one.trans_le (hv_ge x)),
      ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one]
  simp_rw [hrhs_pt] at hpgfl
  rw [← ofReal_integral_eq_lintegral_ofReal hv_int (Eventually.of_forall hsub_nonneg),
    ennExp_ofReal (integral_nonneg hsub_nonneg)] at hpgfl
  have hae_int : ∀ᵐ ω ∂P, Integrable (fun x ↦ Real.log (v x)) (N ω) := by
    have hlt : ∫⁻ ω, ennExp (∫⁻ x, f x ∂N ω) ∂P < ⊤ := hpgfl ▸ ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top
      (measurable_ennExp.comp ((Measure.measurable_lintegral hf_meas).comp hN.measurable))
      hlt.ne] with ω hω
    refine ⟨hv_meas.log.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_eq_of_lt (lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (hlog_nonneg x))
      (lt_top_iff_ne_top.mpr fun htop ↦ hω.ne (ennExp_eq_top_iff.mpr htop))
  have hlhs_ae :
      (fun ω ↦ ennExp (∫⁻ x, f x ∂N ω)) =ᵐ[P]
        fun ω ↦ ENNReal.ofReal (Real.exp (∫ x, Real.log (v x) ∂N ω)) :=
    hae_int.mono fun ω hω ↦ by
      dsimp only [f]
      rw [← ofReal_integral_eq_lintegral_ofReal hω (Eventually.of_forall hlog_nonneg),
        ennExp_ofReal (integral_nonneg hlog_nonneg)]
  have hlin_ofReal :
      ∫⁻ ω, ENNReal.ofReal (Real.exp (∫ x, Real.log (v x) ∂N ω)) ∂P =
        ENNReal.ofReal (Real.exp (∫ x, (v x - 1) ∂Λ)) := by
    rw [← lintegral_congr_ae hlhs_ae, hpgfl]
  have hmeas_exp : Measurable fun ω ↦ Real.exp (∫ x, Real.log (v x) ∂N ω) :=
    ((hv_meas.log.stronglyMeasurable.integral_kernel (κ := ⟨N, hN.measurable⟩)).measurable).exp
  exact ⟨hae_int, ⟨hmeas_exp.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)).mpr
      (hlin_ofReal ▸ ENNReal.ofReal_lt_top)⟩,
    by rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
      hmeas_exp.aestronglyMeasurable, hlin_ofReal, ENNReal.toReal_ofReal (Real.exp_nonneg _)]⟩

/-- Exponential of a log-integral against a countable sum of Dirac measures equals the infinite
product of the positive test function over the support points. -/
theorem exp_integral_log_sum_dirac {X : Type*} [MeasurableSpace X] {x : ℕ → X} {v : X → ℝ}
    (hv_meas : Measurable v) (hv_pos : ∀ y, 0 < v y)
    (hsum : Summable (fun i ↦ |Real.log (v (x i))|)) :
    Real.exp (∫ y, Real.log (v y) ∂Measure.sum (fun i ↦ Measure.dirac (x i))) =
      ∏' i, v (x i) := by
  have hlog_sm : StronglyMeasurable fun y ↦ Real.log (v y) := hv_meas.log.stronglyMeasurable
  have hnorm (i : ℕ) : ∫ y, ‖Real.log (v y)‖ ∂Measure.dirac (x i) = |Real.log (v (x i))| := by
    rw [integral_dirac' _ _ hlog_sm.norm, Real.norm_eq_abs]
  have hint :
      Integrable (fun y ↦ Real.log (v y)) (Measure.sum (fun i ↦ Measure.dirac (x i))) := by
    refine integrable_sum_measure (fun i ↦ integrable_dirac' hlog_sm (by simp)) ?_
    simp_rw [hnorm]; exact hsum
  rw [integral_sum_measure hint]
  simp_rw [integral_dirac' _ _ hlog_sm]
  exact Real.rexp_tsum_eq_tprod (fun i ↦ hv_pos (x i)) hsum.of_abs

end Papers.arxiv_2303_03895
