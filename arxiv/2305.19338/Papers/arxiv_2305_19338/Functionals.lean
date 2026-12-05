module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Zargar, "The union-closed sets
   conjecture for non-uniform distributions", arXiv:2305.19338,
   https://arxiv.org/abs/2305.19338v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entropy Functionals `h_{k,m}`, `g_{k,m}`, `F_{k,m}` and Moment Space `M_φ`

This module defines the functions `h_{k,m}`, `g_{k,m}`, the entropy difference functional
`F_{k,m} : ProbabilityMeasure [0, 1] → ℝ`, and the compact convex moment slice
`M_φ = {μ : ProbabilityMeasure [0, 1] | ∫ x dμ = φ}` from `arXiv:2305.19338v1` (Sections 1 & 3),
together with continuity, compactness, convexity, and closed-form Dirac / two-point evaluations.

## Main declarations

* `Papers.arxiv_2305_19338.h_km`, `g_km`, `F_km`: the kernel functions and functional `F_{k,m}`.
* `Papers.arxiv_2305_19338.continuous_h_km`, `continuous_g_km`, `continuous_F_km`.
* `Papers.arxiv_2305_19338.M_phi`, `isCompact_M_phi`, `convex_M_phi`.
* `Papers.arxiv_2305_19338.diracProb`, `twoPointProb`, `F_km_diracProb`, `F_km_twoPointProb`.

## Source correspondence

* Section 1 (`arXiv:2305.19338v1`, lines 266–273): `h_km`, `g_km`, `F_km`, `M_phi`.
* Section 3 (`arXiv:2305.19338v1`, lines 434–438): `continuous_F_km`, `isCompact_M_phi`.
* Sections 4–6 (`arXiv:2305.19338v1`, lines 620–624, 690–695, 788–796): `F_km_diracProb`,
  `F_km_twoPointProb`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_19338

open MeasureTheory
open scoped ENNReal NNReal

section KernelFunctions

/-- The conditional entropy kernel
`h_{k,m}(t) = -k t log t - (1 - k t) log(1 - k t) + (1 - k t) log m`,
expressed globally via `Real.negMulLog`. -/
@[expose] noncomputable def h_km (k m : ℕ) (t : ℝ) : ℝ :=
  (k : ℝ) * Real.negMulLog t + Real.negMulLog (1 - (k : ℝ) * t) + (1 - (k : ℝ) * t) * Real.log m

lemma h_km_apply (k m : ℕ) (t : ℝ) :
    h_km k m t =
      (k : ℝ) * Real.negMulLog t + Real.negMulLog (1 - (k : ℝ) * t) +
        (1 - (k : ℝ) * t) * Real.log m := rfl

/-- The two-copy product entropy kernel `g_{k,m}(x, y)` expressed globally via `Real.negMulLog`. -/
@[expose] noncomputable def g_km (k m : ℕ) (x y : ℝ) : ℝ :=
  Real.negMulLog ((1 - (k : ℝ) * x) * (1 - (k : ℝ) * y)) +
    Real.negMulLog (x + y + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) * x * y) +
    (∑ j ∈ Finset.Ico 1 k,
      Real.negMulLog (x + y - (2 * (k : ℝ) - (j : ℝ) + 1) * x * y)) +
    (1 - (k : ℝ) * x) * (1 - (k : ℝ) * y) * Real.log m

lemma g_km_apply (k m : ℕ) (x y : ℝ) :
    g_km k m x y =
      Real.negMulLog ((1 - (k : ℝ) * x) * (1 - (k : ℝ) * y)) +
        Real.negMulLog (x + y + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) * x * y) +
        (∑ j ∈ Finset.Ico 1 k,
          Real.negMulLog (x + y - (2 * (k : ℝ) - (j : ℝ) + 1) * x * y)) +
        (1 - (k : ℝ) * x) * (1 - (k : ℝ) * y) * Real.log m := rfl

@[fun_prop]
theorem continuous_h_km (k m : ℕ) : Continuous (h_km k m) := by
  rw [show h_km k m = fun t ↦
      (k : ℝ) * Real.negMulLog t + Real.negMulLog (1 - (k : ℝ) * t) +
        (1 - (k : ℝ) * t) * Real.log m from funext (h_km_apply k m)]
  fun_prop

@[fun_prop]
theorem continuous_g_km (k m : ℕ) : Continuous (fun p : ℝ × ℝ ↦ g_km k m p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ g_km k m p.1 p.2) = fun p ↦
      Real.negMulLog ((1 - (k : ℝ) * p.1) * (1 - (k : ℝ) * p.2)) +
        Real.negMulLog (p.1 + p.2 + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) * p.1 * p.2) +
        (∑ j ∈ Finset.Ico 1 k,
          Real.negMulLog (p.1 + p.2 - (2 * (k : ℝ) - (j : ℝ) + 1) * p.1 * p.2)) +
        (1 - (k : ℝ) * p.1) * (1 - (k : ℝ) * p.2) * Real.log m from
    funext fun p ↦ g_km_apply k m p.1 p.2]
  refine Continuous.add (Continuous.add (Continuous.add ?_ ?_) ?_) ?_
  · fun_prop
  · fun_prop
  · induction Finset.Ico 1 k using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact Continuous.add (by fun_prop) ih
  · fun_prop

theorem g_km_symm (k m : ℕ) (x y : ℝ) : g_km k m x y = g_km k m y x := by
  simp only [g_km_apply]
  have h1 : (1 - (k : ℝ) * x) * (1 - (k : ℝ) * y) = (1 - (k : ℝ) * y) * (1 - (k : ℝ) * x) := by
    ring
  have h2 : x + y + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) * x * y =
      y + x + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) * y * x := by ring
  have h3 : ∀ j ∈ Finset.Ico 1 k,
      x + y - (2 * (k : ℝ) - (j : ℝ) + 1) * x * y =
        y + x - (2 * (k : ℝ) - (j : ℝ) + 1) * y * x := fun _ _ ↦ by ring
  rw [h1, h2, Finset.sum_congr rfl fun j hj ↦ congrArg Real.negMulLog (h3 j hj)]

theorem h_km_div (k m : ℕ) (hk : 1 ≤ k) (x : ℝ) :
    h_km k m (x / k) =
      Real.negMulLog x + x * Real.log k + Real.negMulLog (1 - x) + (1 - x) * Real.log m := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [h_km_apply, div_eq_mul_inv, Real.negMulLog_mul, mul_add, ← mul_assoc,
    mul_inv_cancel₀ hk_ne, one_mul, mul_left_comm (k : ℝ) x (k : ℝ)⁻¹,
    mul_inv_cancel₀ hk_ne, mul_one]
  have hinv : Real.negMulLog (k : ℝ)⁻¹ = (k : ℝ)⁻¹ * Real.log k := by
    rw [Real.negMulLog_def]; dsimp only; rw [Real.log_inv]; ring
  rw [hinv]
  field_simp

@[simp]
theorem h_km_zero (k m : ℕ) : h_km k m 0 = Real.log m := by
  simp [h_km_apply]

@[simp]
theorem g_km_zero_zero (k m : ℕ) : g_km k m 0 0 = Real.log m := by
  simp [g_km_apply]

theorem g_km_div_zero (k m : ℕ) (hk : 1 ≤ k) (x : ℝ) :
    g_km k m (x / k) 0 = h_km k m (x / k) := by
  rw [g_km_apply, h_km_apply]
  have h1 : (1 - (k : ℝ) * (x / k)) * (1 - (k : ℝ) * 0) = 1 - (k : ℝ) * (x / k) := by ring
  have h2 : x / k + 0 + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) * (x / k) * 0 = x / k := by ring
  have h3 : (∑ j ∈ Finset.Ico 1 k,
      Real.negMulLog (x / k + 0 - (2 * (k : ℝ) - (j : ℝ) + 1) * (x / k) * 0)) =
      ((k : ℝ) - 1) * Real.negMulLog (x / k) := by
    have hcon : ∀ j ∈ Finset.Ico 1 k,
        Real.negMulLog (x / k + 0 - (2 * (k : ℝ) - (j : ℝ) + 1) * (x / k) * 0) =
          Real.negMulLog (x / k) := fun _ _ ↦ by ring_nf
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      Nat.cast_sub hk, Nat.cast_one]
  rw [h1, h2, h3]
  ring

theorem g_km_zero_div (k m : ℕ) (hk : 1 ≤ k) (y : ℝ) :
    g_km k m 0 (y / k) = h_km k m (y / k) := by
  rw [g_km_symm, g_km_div_zero k m hk y]

end KernelFunctions

section FunctionalAndMomentSlice

/-- The entropy difference functional `F_{k,m} : ProbabilityMeasure [0, 1] → ℝ` defined by
`F_{k,m}(μ) = 𝔼_{(x,y) ∼ μ × μ}[g_{k,m}(x/k, y/k)] - 𝔼_{x ∼ μ}[h_{k,m}(x/k)]`. -/
@[expose] noncomputable def F_km (k m : ℕ) (μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) : ℝ :=
  (∫ p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
      g_km k m ((p.1 : ℝ) / k) ((p.2 : ℝ) / k) ∂(μ.prod μ)) -
    ∫ x : Set.Icc (0 : ℝ) 1, h_km k m ((x : ℝ) / k) ∂μ

lemma F_km_apply (k m : ℕ) (μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) :
    F_km k m μ =
      (∫ p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
          g_km k m ((p.1 : ℝ) / k) ((p.2 : ℝ) / k) ∂(μ.prod μ)) -
        ∫ x : Set.Icc (0 : ℝ) 1, h_km k m ((x : ℝ) / k) ∂μ := rfl

private noncomputable def gMap (k m : ℕ) :
    C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ) where
  toFun p := g_km k m ((p.1 : ℝ) / k) ((p.2 : ℝ) / k)
  continuous_toFun := by
    have h1 : Continuous fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ (p.1 : ℝ) / k :=
      (continuous_subtype_val.comp continuous_fst).div_const _
    have h2 : Continuous fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ (p.2 : ℝ) / k :=
      (continuous_subtype_val.comp continuous_snd).div_const _
    exact (continuous_g_km k m).comp (h1.prodMk h2)

private noncomputable def hMap (k m : ℕ) : C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun x := h_km k m ((x : ℝ) / k)
  continuous_toFun := (continuous_h_km k m).comp (continuous_subtype_val.div_const _)

/-- `F_{k,m}` is continuous on `ProbabilityMeasure (Set.Icc (0 : ℝ) 1)` in the weak topology. -/
@[fun_prop]
theorem continuous_F_km (k m : ℕ) : Continuous (F_km k m) := by
  rw [show F_km k m = fun μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) ↦
      (∫ p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
          g_km k m ((p.1 : ℝ) / k) ((p.2 : ℝ) / k) ∂(μ.prod μ)) -
        ∫ x : Set.Icc (0 : ℝ) 1, h_km k m ((x : ℝ) / k) ∂μ from
    funext (F_km_apply k m)]
  have hg : Continuous fun μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) ↦
      ∫ p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
        g_km k m ((p.1 : ℝ) / k) ((p.2 : ℝ) / k) ∂(μ.prod μ) := by
    have h1 := ProbabilityMeasure.continuous_integral_continuousMap (gMap k m)
    have h2 : Continuous fun μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) ↦ μ.prod μ :=
      ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
    exact h1.comp h2
  have hh : Continuous fun μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) ↦
      ∫ x : Set.Icc (0 : ℝ) 1, h_km k m ((x : ℝ) / k) ∂μ :=
    ProbabilityMeasure.continuous_integral_continuousMap (hMap k m)
  exact hg.sub hh

/-- The moment space `M_φ` of Borel probability measures on `[0, 1]` with expectation `φ`. -/
@[expose] noncomputable def M_phi (φ : ℝ) : Set (ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) :=
  {μ | ∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ∂μ = φ}

@[simp]
theorem mem_M_phi_iff (φ : ℝ) (μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) :
    μ ∈ M_phi φ ↔ ∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ∂μ = φ := Iff.rfl

private noncomputable def idMap : C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun x := (x : ℝ)
  continuous_toFun := continuous_subtype_val

theorem isClosed_M_phi (φ : ℝ) : IsClosed (M_phi φ) := by
  have hcont : Continuous fun μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) ↦
      ∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ∂μ :=
    ProbabilityMeasure.continuous_integral_continuousMap idMap
  exact isClosed_eq hcont continuous_const

theorem isCompact_M_phi (φ : ℝ) : IsCompact (M_phi φ) :=
  (isClosed_M_phi φ).isCompact

theorem convexComb_mem_M_phi {φ : ℝ} {a b : ℝ≥0∞} (hab : a + b = 1)
    {μ ν : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)} (hμ : μ ∈ M_phi φ) (hν : ν ∈ M_phi φ) :
    ProbabilityMeasure.convexComb hab μ ν ∈ M_phi φ := by
  rw [mem_M_phi_iff] at hμ hν ⊢
  have ha_top : a ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).1
  have hb_top : b ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).2
  have ha_real : a.toReal + b.toReal = 1 := by
    rw [← ENNReal.toReal_add ha_top hb_top, hab, ENNReal.toReal_one]
  have hint_μ : Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ))
      (μ : Measure (Set.Icc (0 : ℝ) 1)) :=
    continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_ν : Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ))
      (ν : Measure (Set.Icc (0 : ℝ) 1)) :=
    continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h_smul_a : Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ))
      (a • (μ : Measure (Set.Icc (0 : ℝ) 1))) := hint_μ.smul_measure ha_top
  have h_smul_b : Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ))
      (b • (ν : Measure (Set.Icc (0 : ℝ) 1))) := hint_ν.smul_measure hb_top
  change ∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ)
      ∂((ProbabilityMeasure.convexComb hab μ ν : ProbabilityMeasure _) : Measure _) = φ
  rw [ProbabilityMeasure.toMeasure_convexComb, integral_add_measure h_smul_a h_smul_b,
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul, hμ, hν]
  calc a.toReal * φ + b.toReal * φ = (a.toReal + b.toReal) * φ := by ring
    _ = φ := by rw [ha_real, one_mul]

end FunctionalAndMomentSlice

section PointMeasures

/-- Dirac probability measure on `[0, 1]` at `x ∈ [0, 1]`. -/
@[expose] noncomputable def diracProb (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityMeasure (Set.Icc (0 : ℝ) 1) :=
  ⟨Measure.dirac ⟨x, hx⟩, Measure.dirac.isProbabilityMeasure⟩

@[simp]
theorem toMeasure_diracProb (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((diracProb x hx : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) : Measure (Set.Icc (0 : ℝ) 1)) =
      Measure.dirac ⟨x, hx⟩ := rfl

theorem integral_diracProb (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (f : Set.Icc (0 : ℝ) 1 → ℝ) :
    ∫ y : Set.Icc (0 : ℝ) 1, f y ∂(diracProb x hx) = f ⟨x, hx⟩ := by
  change ∫ y, f y ∂(Measure.dirac ⟨x, hx⟩) = f ⟨x, hx⟩
  exact integral_dirac f ⟨x, hx⟩

theorem diracProb_mem_M_phi (φ : ℝ) (hφ : φ ∈ Set.Icc (0 : ℝ) 1) :
    diracProb φ hφ ∈ M_phi φ := by
  rw [mem_M_phi_iff, integral_diracProb]

/-- Two-point probability measure `(1 - p) δ_a + p δ_b` on `[0, 1]` for `a, b, p ∈ [0, 1]`. -/
@[expose] noncomputable def twoPointProb (a b p : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityMeasure (Set.Icc (0 : ℝ) 1) :=
  ProbabilityMeasure.convexComb (a := ENNReal.ofReal (1 - p)) (b := ENNReal.ofReal p)
    (by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp.2) hp.1]
      simp)
    (diracProb a ha) (diracProb b hb)

@[simp]
theorem toMeasure_twoPointProb (a b p : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ((twoPointProb a b p ha hb hp : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) :
        Measure (Set.Icc (0 : ℝ) 1)) =
      ENNReal.ofReal (1 - p) • Measure.dirac ⟨a, ha⟩ +
        ENNReal.ofReal p • Measure.dirac ⟨b, hb⟩ := by
  rw [twoPointProb, ProbabilityMeasure.toMeasure_convexComb, toMeasure_diracProb,
    toMeasure_diracProb]

theorem twoPointProb_self (a p : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    twoPointProb a a p ha ha hp = diracProb a ha := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_twoPointProb, toMeasure_diracProb, ← add_smul,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hp.2) hp.1]
  simp

theorem twoPointProb_zero (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩) :
    twoPointProb a b 0 ha hb h0 = diracProb a ha := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_twoPointProb, toMeasure_diracProb]
  simp

theorem twoPointProb_one (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩) :
    twoPointProb a b 1 ha hb h1 = diracProb b hb := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_twoPointProb, toMeasure_diracProb]
  simp

theorem integral_twoPointProb {a b p : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {f : Set.Icc (0 : ℝ) 1 → ℝ} (hf : Continuous f) :
    ∫ x : Set.Icc (0 : ℝ) 1, f x ∂(twoPointProb a b p ha hb hp) =
      (1 - p) * f ⟨a, ha⟩ + p * f ⟨b, hb⟩ := by
  have hint : ∀ y : Set.Icc (0 : ℝ) 1, Integrable f (Measure.dirac y) := fun y ↦
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsmul1 : Integrable f (ENNReal.ofReal (1 - p) • Measure.dirac ⟨a, ha⟩) :=
    (hint ⟨a, ha⟩).smul_measure ENNReal.ofReal_ne_top
  have hsmul2 : Integrable f (ENNReal.ofReal p • Measure.dirac ⟨b, hb⟩) :=
    (hint ⟨b, hb⟩).smul_measure ENNReal.ofReal_ne_top
  change ∫ x, f x ∂((twoPointProb a b p ha hb hp : ProbabilityMeasure _) : Measure _) = _
  rw [toMeasure_twoPointProb, integral_add_measure hsmul1 hsmul2, integral_smul_measure,
    integral_smul_measure, integral_dirac f ⟨a, ha⟩, integral_dirac f ⟨b, hb⟩,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2),
    ENNReal.toReal_ofReal hp.1]

theorem twoPointProb_mem_M_phi {a b p φ : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hmean : (1 - p) * a + p * b = φ) :
    twoPointProb a b p ha hb hp ∈ M_phi φ := by
  rw [mem_M_phi_iff, integral_twoPointProb ha hb hp continuous_subtype_val]
  exact hmean

theorem F_km_diracProb (k m : ℕ) (φ : ℝ) (hφ : φ ∈ Set.Icc (0 : ℝ) 1) :
    F_km k m (diracProb φ hφ) = g_km k m (φ / k) (φ / k) - h_km k m (φ / k) := by
  rw [F_km_apply]
  have hprod : ((diracProb φ hφ).prod (diracProb φ hφ) : Measure _) =
      Measure.dirac ((⟨φ, hφ⟩, ⟨φ, hφ⟩) : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) := by
    rw [ProbabilityMeasure.toMeasure_prod, toMeasure_diracProb, Measure.dirac_prod_dirac]
  have h1 : (∫ p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
      g_km k m ((p.1 : ℝ) / k) ((p.2 : ℝ) / k) ∂((diracProb φ hφ).prod (diracProb φ hφ))) =
      g_km k m (φ / k) (φ / k) := by
    rw [hprod, integral_dirac]
  have h2 : ∫ x : Set.Icc (0 : ℝ) 1, h_km k m ((x : ℝ) / k) ∂(diracProb φ hφ) =
      h_km k m (φ / k) := integral_diracProb φ hφ _
  rw [h1, h2]

theorem F_km_twoPointProb (k m : ℕ) {a b p : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    F_km k m (twoPointProb a b p ha hb hp) =
      (1 - p) ^ 2 * g_km k m (a / k) (a / k) +
      2 * p * (1 - p) * g_km k m (a / k) (b / k) +
      p ^ 2 * g_km k m (b / k) (b / k) -
      ((1 - p) * h_km k m (a / k) + p * h_km k m (b / k)) := by
  let μ := twoPointProb a b p ha hb hp
  have hcont_g : Continuous (fun z : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
      g_km k m ((z.1 : ℝ) / k) ((z.2 : ℝ) / k)) := (gMap k m).continuous
  have hcont_h : Continuous (fun x : Set.Icc (0 : ℝ) 1 ↦ h_km k m ((x : ℝ) / k)) :=
    (hMap k m).continuous
  have hint_g : Integrable (fun z : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
      g_km k m ((z.1 : ℝ) / k) ((z.2 : ℝ) / k)) ((μ : Measure _).prod (μ : Measure _)) :=
    hcont_g.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hprod : (∫ z : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
      g_km k m ((z.1 : ℝ) / k) ((z.2 : ℝ) / k) ∂(μ.prod μ)) =
      (1 - p) ^ 2 * g_km k m (a / k) (a / k) +
      2 * p * (1 - p) * g_km k m (a / k) (b / k) +
      p ^ 2 * g_km k m (b / k) (b / k) := by
    rw [ProbabilityMeasure.toMeasure_prod, integral_prod _ hint_g]
    have hinner : ∀ x : Set.Icc (0 : ℝ) 1,
        (∫ y : Set.Icc (0 : ℝ) 1, g_km k m ((x : ℝ) / k) ((y : ℝ) / k) ∂(μ : Measure _)) =
          (1 - p) * g_km k m ((x : ℝ) / k) (a / k) + p * g_km k m ((x : ℝ) / k) (b / k) :=
      fun x ↦ integral_twoPointProb ha hb hp ((continuous_g_km k m).comp
        (continuous_const.prodMk (continuous_subtype_val.div_const _)))
    simp_rw [hinner]
    have hcont_out : Continuous fun x : Set.Icc (0 : ℝ) 1 ↦
        (1 - p) * g_km k m ((x : ℝ) / k) (a / k) + p * g_km k m ((x : ℝ) / k) (b / k) := by
      refine Continuous.add (continuous_const.mul ?_) (continuous_const.mul ?_)
      · exact (continuous_g_km k m).comp
          ((continuous_subtype_val.div_const _).prodMk continuous_const)
      · exact (continuous_g_km k m).comp
          ((continuous_subtype_val.div_const _).prodMk continuous_const)
    rw [show (∫ x : Set.Icc (0 : ℝ) 1,
          ((1 - p) * g_km k m ((x : ℝ) / k) (a / k) + p * g_km k m ((x : ℝ) / k) (b / k))
            ∂(μ : Measure _)) =
          (1 - p) * ((1 - p) * g_km k m (a / k) (a / k) + p * g_km k m (a / k) (b / k)) +
          p * ((1 - p) * g_km k m (b / k) (a / k) + p * g_km k m (b / k) (b / k)) from
      integral_twoPointProb ha hb hp hcont_out]
    rw [g_km_symm k m (b / k) (a / k)]
    ring
  have hh : ∫ x : Set.Icc (0 : ℝ) 1, h_km k m ((x : ℝ) / k) ∂μ =
      (1 - p) * h_km k m (a / k) + p * h_km k m (b / k) :=
    integral_twoPointProb ha hb hp hcont_h
  rw [F_km_apply, hprod, hh]

end PointMeasures

end Papers.arxiv_2305_19338
