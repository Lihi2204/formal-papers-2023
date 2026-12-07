module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pierre-David Letourneau, Dalton Jones, Matthew Morse, M. Harper Langston, "An Efficient Framework
for Global Non-Convex Polynomial Optimization over the Hypercube", arXiv:2308.16731
(arXiv:2308.16731v2), https://arxiv.org/abs/2308.16731. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2308_16731.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Papers.arxiv_2308_16731.MeasureExtension

/-!
# Measure-Space Descent Paths and Total-Variation Local-to-Global Optimality

Factorized descent paths in the two-product measure mixture set `measureMixtureSet D 2`
(`\mathcal{S}_2`) and sharp total-variation local-to-global optimality characterizations for
polynomial optimization over `[-1, 1]^D` (`arXiv:2308.16731v2`,
`main.tex`):

1. **Descent paths in `measureMixtureSet D 2` (`\mathcal{S}_2`)**:
   `Papers.«arxiv-2308.16731».exists_descent_path_measureMixtureSet_two` constructs explicit
   factorized paths `π(t) = ∑ l : Fin 2, Measure.pi (πf t l)` in `measureMixtureSet D 2`
   originating at any suboptimal mixture `μ = Measure.pi m₀ + Measure.pi m₁` whenever either
   `α₀ ∈ {0, 1}` (interpolating toward a Dirac global minimizer `δ_{x^*}` via `(1 - t)^{1 / D}`
   and `t^{1 / D}`) or `0 < α₀ < 1` with unequal normalized component objectives (reweighting via
   `(1 - t)^{1 / D}` and `(1 + t α / (1 - α))^{1 / D}`), establishing the total-variation bound
   `tvDist (π t) μ ≤ 2 * t`, strict monotonic decrease on `[0, 1]`, and constant negative
   derivative along `[0, 1]` (two-sided on `(0, 1)`).
2. **Total-variation local optimality and normalized component characterization**:
   `IsTVLocalMinOn`,
   `isTVLocalMinOn_measureMixtureSet_iff_isLocalMinOn_measureMixtureTVSet`,
   `measureProductWeight`, and `scaledProductMeasure`, proving equivalence of local and global
   optimality on single normalized product measures
   (`Papers.«arxiv-2308.16731».isMinOn_of_isTVLocalMinOn_scaledProductMeasure`), the sharp
   universal component characterization
   `Papers.«arxiv-2308.16731».isMinOn_measureMixtureSet_two_iff_forall_isTVLocalMinOn`, exact
   component value attainment
   `Papers.«arxiv-2308.16731».measurePolyObj_scaledProductMeasure_eq_sInf_of_isMinOn`, the
   existential forward implication
   `Papers.«arxiv-2308.16731».exists_isTVLocalMinOn_scaledProductMeasure_of_isMinOn`, and the
   explicit counterexample `Papers.«arxiv-2308.16731».counterexample_cor_descentmeasure_or`
   refuting the disjunctive converse.

## Main declarations

- `Papers.«arxiv-2308.16731».exists_descent_path_measureMixtureSet_two`.
- `Papers.«arxiv-2308.16731».IsTVLocalMinOn`,
  `Papers.«arxiv-2308.16731».isTVLocalMinOn_measureMixtureSet_iff_isLocalMinOn_measureMixtureTVSet`,
  `Papers.«arxiv-2308.16731».measureProductWeight`,
  `Papers.«arxiv-2308.16731».scaledProductMeasure`,
  `Papers.«arxiv-2308.16731».scaledProductMeasure_mem_measureMixtureSet`,
  `Papers.«arxiv-2308.16731».measurePolyObj_scaledProductMeasure`,
  `Papers.«arxiv-2308.16731».isMinOn_of_isTVLocalMinOn_scaledProductMeasure`,
  `Papers.«arxiv-2308.16731».isMinOn_measureMixtureSet_two_iff_forall_isTVLocalMinOn`,
  `Papers.«arxiv-2308.16731».measurePolyObj_scaledProductMeasure_eq_sInf_of_isMinOn`,
  `Papers.«arxiv-2308.16731».exists_isTVLocalMinOn_scaledProductMeasure_of_isMinOn`,
  `Papers.«arxiv-2308.16731».counterexample_cor_descentmeasure_or`.

## Source correspondence

- `\label{prop:descentmeasure}`, `\label{eq:descent_case2}` (`arXiv:2308.16731v2`):
  `Papers.«arxiv-2308.16731».exists_descent_path_measureMixtureSet_two`.
- `\label{cor:descentmeasure}`, `\label{eq:measure_equal_val}`:
  `Papers.«arxiv-2308.16731».IsTVLocalMinOn`,
  `Papers.«arxiv-2308.16731».isTVLocalMinOn_measureMixtureSet_iff_isLocalMinOn_measureMixtureTVSet`,
  `Papers.«arxiv-2308.16731».measureProductWeight`,
  `Papers.«arxiv-2308.16731».scaledProductMeasure`,
  `Papers.«arxiv-2308.16731».isMinOn_of_isTVLocalMinOn_scaledProductMeasure`,
  `Papers.«arxiv-2308.16731».isMinOn_measureMixtureSet_two_iff_forall_isTVLocalMinOn`,
  `Papers.«arxiv-2308.16731».measurePolyObj_scaledProductMeasure_eq_sInf_of_isMinOn`,
  `Papers.«arxiv-2308.16731».exists_isTVLocalMinOn_scaledProductMeasure_of_isMinOn`,
  `Papers.«arxiv-2308.16731».counterexample_cor_descentmeasure_or`.

## Formalization Notes

- In `\label{cor:descentmeasure}` (`arXiv:2308.16731v2`), the first sentence states that a
  two-product mixture `μ = μ^{(0)} + μ^{(1)} ∈ \mathcal{S}_2` is a global minimum if and only if
  *either* `α^{(0)} ≠ 0` and `(1 / α^{(0)}) μ^{(0)}` is a local minimum *or* `α^{(1)} ≠ 0` and
  `(1 / α^{(1)}) μ^{(1)}` is a local minimum. As the second sentence of `\label{cor:descentmeasure}`
  and `\label{eq:measure_equal_val}` in its proof show, global optimality of `μ` implies local (and
  global) optimality of `(1 / α^{(l)}) μ^{(l)}` for *every* `l ∈ {0, 1}` with `α^{(l)} ≠ 0`, while
  requiring local optimality for only one nonzero component (`∃ l`) does not imply global (or even
  local) optimality of `μ` when both `α^{(0)}, α^{(1)} > 0`
  (`Papers.«arxiv-2308.16731».counterexample_cor_descentmeasure_or`). Replacing the disjunction
  over `l` by universal quantification over all `l` with `α^{(l)} ≠ 0` gives the exact
  characterization
  `Papers.«arxiv-2308.16731».isMinOn_measureMixtureSet_two_iff_forall_isTVLocalMinOn`.
-/

public section

open MeasureTheory MvPolynomial Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2308_16731

/-! ### 1. Measure-space helpers and descent paths in `measureMixtureSet D 2` -/

section DescentMeasure

private lemma isFiniteMeasure_ofReal_smul {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (c : ℝ) :
    IsFiniteMeasure (ENNReal.ofReal c • ν) :=
  ⟨by simpa using ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν Set.univ)⟩

private lemma isUnitIntervalMeasure_ofReal_smul {m : Measure ℝ}
    (hm : IsUnitIntervalMeasure m) (c : ℝ) :
    IsUnitIntervalMeasure (ENNReal.ofReal c • m) := by
  rw [isUnitIntervalMeasure_iff] at hm
  have hfin : IsFiniteMeasure m := hm.1
  have hfin' : IsFiniteMeasure (ENNReal.ofReal c • m) := isFiniteMeasure_ofReal_smul m c
  exact isUnitIntervalMeasure_of_isFiniteMeasure _ (by simp [hm.2.2])

private lemma rpow_inv_nat_pow {D : ℕ} (hD : 0 < D) {r : ℝ} (hr : 0 ≤ r) :
    (r ^ (1 / (D : ℝ))) ^ D = r := by
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr, one_div_mul_cancel hD_ne, Real.rpow_one]

private lemma measure_pi_ofReal_rpow_smul {D : ℕ} (hD : 0 < D) {r : ℝ} (hr : 0 ≤ r)
    {m : Fin D → Measure ℝ} (hm : ∀ i, IsUnitIntervalMeasure (m i)) :
    Measure.pi (fun i ↦ ENNReal.ofReal (r ^ (1 / (D : ℝ))) • m i) =
      ENNReal.ofReal r • Measure.pi m := by
  have hfin : ∀ i, IsFiniteMeasure (m i) := fun i ↦ (isUnitIntervalMeasure_iff.mp (hm i)).1
  have hfin_smul : ∀ i, IsFiniteMeasure (ENNReal.ofReal (r ^ (1 / (D : ℝ))) • m i) :=
    fun i ↦ isFiniteMeasure_ofReal_smul (m i) _
  refine Measure.pi_eq fun s hs ↦ ?_
  simp only [smul_apply, smul_eq_mul, Measure.pi_pi]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (by positivity), rpow_inv_nat_pow hD hr]

private lemma measure_pi_dirac {D : ℕ} (x : Fin D → ℝ) :
    Measure.pi (fun i ↦ Measure.dirac (x i)) = Measure.dirac x := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.dirac_apply' x (MeasurableSet.univ_pi hs)]
  by_cases hmem : x ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem hmem, Pi.one_apply]
    refine (Finset.prod_eq_one fun i _ ↦ ?_).symm
    rw [Measure.dirac_apply' (x i) (hs i), Set.indicator_of_mem (hmem i trivial), Pi.one_apply]
  · rw [Set.indicator_of_notMem hmem]
    rw [Set.mem_univ_pi, not_forall] at hmem
    obtain ⟨i, hi⟩ := hmem
    refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
    rw [Measure.dirac_apply' (x i) (hs i), Set.indicator_of_notMem hi]

private lemma measure_pi_eq_zero_of_eq_zero {D : ℕ} {m : Fin D → Measure ℝ}
    [∀ i, SigmaFinite (m i)] {i₀ : Fin D} (hi₀ : m i₀ = 0) :
    Measure.pi m = 0 := by
  rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

private lemma measure_pi_eq_zero_of_real_hypercube_eq_zero {D : ℕ} {m : Fin D → Measure ℝ}
    (hm : ∀ i, IsUnitIntervalMeasure (m i))
    (h0 : (Measure.pi m).real (hypercube D) = 0) :
    Measure.pi m = 0 := by
  have hfin : ∀ i, IsFiniteMeasure (m i) := fun i ↦ (isUnitIntervalMeasure_iff.mp (hm i)).1
  have hhyp : Measure.pi m (hypercube D) = 0 := by
    change (Measure.pi m (hypercube D)).toReal = 0 at h0
    exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)
  rw [← Measure.measure_univ_eq_zero,
    ← measure_add_measure_compl (s := hypercube D) (measurableSet_hypercube D),
    hhyp, measure_pi_compl_hypercube_eq_zero hm, add_zero]

private lemma finset_sum_measure_apply {X ι : Type*} [MeasurableSpace X] (s : Finset ι)
    (μ : ι → Measure X) (t : Set X) : (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma measureReal_add_eq {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (s : Set X) :
    (μ + ν).real s = μ.real s + ν.real s := by
  simp only [Measure.real, add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

private lemma measurePolyObj_zero {D : ℕ} (p : MvPolynomial (Fin D) ℝ) :
    measurePolyObj p 0 = 0 := by
  simp [measurePolyObj_def]

private lemma measurePolyObj_add {D : ℕ} (p : MvPolynomial (Fin D) ℝ)
    (ν₁ ν₂ : Measure (Fin D → ℝ)) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] :
    measurePolyObj p (ν₁ + ν₂) = measurePolyObj p ν₁ + measurePolyObj p ν₂ := by
  have hint₁ : Integrable (fun x ↦ MvPolynomial.eval x p) (ν₁.restrict (hypercube D)) :=
    (MvPolynomial.continuous_eval p).continuousOn.integrableOn_compact (isCompact_hypercube D)
  have hint₂ : Integrable (fun x ↦ MvPolynomial.eval x p) (ν₂.restrict (hypercube D)) :=
    (MvPolynomial.continuous_eval p).continuousOn.integrableOn_compact (isCompact_hypercube D)
  rw [measurePolyObj_def, Measure.restrict_add, integral_add_measure hint₁ hint₂,
    ← measurePolyObj_def, ← measurePolyObj_def]

private lemma measurePolyObj_ofReal_smul {D : ℕ} (p : MvPolynomial (Fin D) ℝ)
    {c : ℝ} (hc : 0 ≤ c) (ν : Measure (Fin D → ℝ)) :
    measurePolyObj p (ENNReal.ofReal c • ν) = c * measurePolyObj p ν := by
  rw [measurePolyObj_def, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal hc, smul_eq_mul, ← measurePolyObj_def]

private lemma measurePolyObj_dirac {D : ℕ} (p : MvPolynomial (Fin D) ℝ)
    {x : Fin D → ℝ} (hx : x ∈ hypercube D) :
    measurePolyObj p (Measure.dirac x) = MvPolynomial.eval x p := by
  have hcompl : (Measure.dirac x) (hypercube D)ᶜ = 0 := by simp [hx]
  have hrest : (Measure.dirac x).restrict (hypercube D) = Measure.dirac x :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcompl)
  rw [measurePolyObj_def, hrest, integral_dirac]

private lemma strictAntiOn_and_deriv_of_affine {f : ℝ → ℝ} {c slope : ℝ}
    (hslope : slope < 0) (heq : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = c + t * slope) :
    StrictAntiOn f (Set.Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f slope (Set.Icc (0 : ℝ) 1) t) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f slope t) := by
  have hg_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ c + s * slope) slope t := fun t ↦ by
    simpa only [one_mul, id_eq] using ((hasDerivAt_id t).mul_const slope).const_add c
  refine ⟨fun a ha b hb hab ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [heq a ha, heq b hb]
    nlinarith
  · exact (hg_deriv t).hasDerivWithinAt.congr (fun s hs ↦ heq s hs) (heq t ht)
  · refine (hg_deriv t).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using heq s hs

private lemma tvDist_convex_comb_le {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    MeasureTheory.tvDist (ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν) μ ≤ 2 * t := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  let ξ : Measure X := ENNReal.ofReal (1 - t) • μ
  let η : Measure X := ENNReal.ofReal t • ν
  have hξ_fin : IsFiniteMeasure ξ := isFiniteMeasure_ofReal_smul μ (1 - t)
  have hη_fin : IsFiniteMeasure η := isFiniteMeasure_ofReal_smul ν t
  have hξ_le_sum : ξ ≤ ξ + η := Measure.le_add_right le_rfl
  have hle1 : ENNReal.ofReal (1 - t) ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith [ht.1])
  have hξ_le_μ : ξ ≤ μ := fun s ↦ by
    calc (ENNReal.ofReal (1 - t) • μ) s = ENNReal.ofReal (1 - t) * μ s := rfl
      _ ≤ 1 * μ s := by gcongr
      _ = μ s := one_mul _
  have hξ_univ : ξ.real Set.univ = 1 - t := by
    simp [ξ, Measure.real, ENNReal.toReal_ofReal h1t]
  have hη_univ : η.real Set.univ = t := by
    simp [η, Measure.real, ENNReal.toReal_ofReal ht.1]
  have hsum_univ : (ξ + η).real Set.univ = 1 := by
    rw [measureReal_add_eq, hξ_univ, hη_univ]
    ring
  calc MeasureTheory.tvDist (ξ + η) μ
      ≤ MeasureTheory.tvDist (ξ + η) ξ + MeasureTheory.tvDist ξ μ :=
        MeasureTheory.tvDist_triangle (ξ + η) ξ μ
    _ = ((ξ + η).real Set.univ - ξ.real Set.univ) + (μ.real Set.univ - ξ.real Set.univ) := by
        rw [MeasureTheory.tvDist_of_ge hξ_le_sum, MeasureTheory.tvDist_of_le hξ_le_μ]
    _ = 2 * t := by
        rw [hsum_univ, hξ_univ]
        simp only [probReal_univ]
        ring

private lemma tvDist_reweight_le {X : Type*} [MeasurableSpace X]
    (ν₀ ν₁ : Measure X) [IsFiniteMeasure ν₀] [IsFiniteMeasure ν₁]
    {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hν₀ : ν₀.real Set.univ = α) (hν₁ : ν₁.real Set.univ = 1 - α) :
    MeasureTheory.tvDist
      (ENNReal.ofReal (1 - t) • ν₀ + ENNReal.ofReal (1 + t * α / (1 - α)) • ν₁)
      (ν₀ + ν₁) ≤ 2 * t := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hc_ge_one : 1 ≤ 1 + t * α / (1 - α) := by
    have hnn : 0 ≤ t * α / (1 - α) := div_nonneg (mul_nonneg ht.1 hα0.le) h1α.le
    linarith
  have hge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + t * α / (1 - α)) :=
    ENNReal.one_le_ofReal.mpr hc_ge_one
  have hle1 : ENNReal.ofReal (1 - t) ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith [ht.1])
  let a : Measure X := ENNReal.ofReal (1 - t) • ν₀
  let b : Measure X := ENNReal.ofReal (1 + t * α / (1 - α)) • ν₁
  let ξ : Measure X := a + ν₁
  have ha_fin : IsFiniteMeasure a := isFiniteMeasure_ofReal_smul ν₀ _
  have hb_fin : IsFiniteMeasure b := isFiniteMeasure_ofReal_smul ν₁ _
  have hξ_le_ab : ξ ≤ a + b := fun s ↦ add_le_add le_rfl (by
    calc ν₁ s = 1 * ν₁ s := (one_mul _).symm
      _ ≤ ENNReal.ofReal (1 + t * α / (1 - α)) * ν₁ s := by gcongr
      _ = b s := rfl)
  have hξ_le_μ : ξ ≤ ν₀ + ν₁ := fun s ↦ add_le_add (by
    calc a s = ENNReal.ofReal (1 - t) * ν₀ s := rfl
      _ ≤ 1 * ν₀ s := by gcongr
      _ = ν₀ s := one_mul _) le_rfl
  have ha_univ : a.real Set.univ = (1 - t) * α := by
    simp [a, Measure.real, ENNReal.toReal_ofReal h1t, ← hν₀]
  have hb_univ : b.real Set.univ = (1 + t * α / (1 - α)) * (1 - α) := by
    change ((ENNReal.ofReal (1 + t * α / (1 - α)) • ν₁) Set.univ).toReal = _
    rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 + t * α / (1 - α))]
    exact congrArg ((1 + t * α / (1 - α)) * ·) hν₁
  have hξ_univ : ξ.real Set.univ = (1 - t) * α + (1 - α) := by
    rw [measureReal_add_eq, ha_univ, hν₁]
  have hab_univ : (a + b).real Set.univ = 1 := by
    rw [measureReal_add_eq, ha_univ, hb_univ]
    field_simp [h1α.ne']
    ring
  have hμ_univ : (ν₀ + ν₁).real Set.univ = 1 := by
    rw [measureReal_add_eq, hν₀, hν₁]; ring
  calc MeasureTheory.tvDist (a + b) (ν₀ + ν₁)
      ≤ MeasureTheory.tvDist (a + b) ξ + MeasureTheory.tvDist ξ (ν₀ + ν₁) :=
        MeasureTheory.tvDist_triangle (a + b) ξ (ν₀ + ν₁)
    _ = ((a + b).real Set.univ - ξ.real Set.univ) +
          ((ν₀ + ν₁).real Set.univ - ξ.real Set.univ) := by
        rw [MeasureTheory.tvDist_of_ge hξ_le_ab, MeasureTheory.tvDist_of_le hξ_le_μ]
    _ = 2 * t * α := by
        rw [hab_univ, hμ_univ, hξ_univ]; ring
    _ ≤ 2 * t := by nlinarith [ht.1, hα1]

private def ExistsDescentPathTwo {D : ℕ} (p : MvPolynomial (Fin D) ℝ)
    (μ : Measure (Fin D → ℝ)) : Prop :=
  ∃ (πf : ℝ → Fin 2 → Fin D → Measure ℝ),
    let π : ℝ → Measure (Fin D → ℝ) := fun t ↦ ∑ l : Fin 2, Measure.pi (πf t l)
    π 0 = μ ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∀ l i, IsUnitIntervalMeasure (πf t l i)) ∧ π t ∈ measureMixtureSet D 2) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, MeasureTheory.tvDist (π t) μ ≤ 2 * t) ∧
    StrictAntiOn (fun t ↦ measurePolyObj p (π t)) (Set.Icc (0 : ℝ) 1) ∧
    ∃ slope < 0,
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s ↦ measurePolyObj p (π s)) slope (Set.Icc (0 : ℝ) 1) t) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun s ↦ measurePolyObj p (π s)) slope t)

private lemma exists_descent_path_single_product {D : ℕ} (hD : 0 < D)
    (p : MvPolynomial (Fin D) ℝ) {m : Fin D → Measure ℝ}
    (hm : ∀ i, IsUnitIntervalMeasure (m i))
    {μ : Measure (Fin D → ℝ)} (hμ_eq : μ = Measure.pi m)
    (hμ : μ ∈ measureMixtureSet D 2) (hlt_μ : polyMinValue D p < measurePolyObj p μ) :
    ExistsDescentPathTwo p μ := by
  have hμ_prob : IsProbabilityMeasure μ := (mem_measureMixtureSet_iff.mp hμ).isProbabilityMeasure
  have hμ_hyp : μ (hypercube D) = 1 := (mem_measureMixtureSet_iff.mp hμ).choose_spec.2.2
  obtain ⟨xStar, hxStar, hevalStar⟩ := exists_eval_eq_polyMinValue D p
  let πf : ℝ → Fin 2 → Fin D → Measure ℝ := fun t l i ↦
    if l = 0 then ENNReal.ofReal ((1 - t) ^ (1 / (D : ℝ))) • m i
    else ENNReal.ofReal (t ^ (1 / (D : ℝ))) • Measure.dirac (xStar i)
  have hπf_unit : ∀ t, ∀ l i, IsUnitIntervalMeasure (πf t l i) := fun t l i ↦ by
    dsimp only [πf]
    by_cases hl : l = 0
    · rw [ite_eq_left hl]; exact isUnitIntervalMeasure_ofReal_smul (hm i) _
    · rw [ite_eq_right hl]
      exact isUnitIntervalMeasure_ofReal_smul
        (isUnitIntervalMeasure_dirac (mem_hypercube_iff.mp hxStar i)) _
  have hπ_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∑ l : Fin 2, Measure.pi (πf t l)) =
        ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • Measure.dirac xStar := fun t ht ↦ by
    rw [Fin.sum_univ_two]
    have h0 : Measure.pi (πf t 0) = ENNReal.ofReal (1 - t) • μ := by
      change Measure.pi (fun i ↦ ENNReal.ofReal ((1 - t) ^ (1 / (D : ℝ))) • m i) = _
      rw [measure_pi_ofReal_rpow_smul hD (sub_nonneg.mpr ht.2) hm, hμ_eq]
    have h1 : Measure.pi (πf t 1) = ENNReal.ofReal t • Measure.dirac xStar := by
      change Measure.pi (fun i ↦ ENNReal.ofReal (t ^ (1 / (D : ℝ))) • Measure.dirac (xStar i)) = _
      rw [measure_pi_ofReal_rpow_smul hD ht.1
        (fun i ↦ isUnitIntervalMeasure_dirac (mem_hypercube_iff.mp hxStar i)), measure_pi_dirac]
    rw [h0, h1]
  refine ⟨πf, ?_, fun t ht ↦ ⟨hπf_unit t, ?_⟩, fun t ht ↦ ?_, ?_⟩
  · dsimp only; rw [hπ_eq 0 ⟨le_rfl, zero_le_one⟩]; simp
  · dsimp only; refine ⟨πf t, hπf_unit t, rfl, ?_⟩
    rw [hπ_eq t ht, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      hμ_hyp, Measure.dirac_apply' xStar (measurableSet_hypercube D), Set.indicator_of_mem hxStar,
      Pi.one_apply, mul_one, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1]
    norm_num
  · dsimp only; rw [hπ_eq t ht]
    exact tvDist_convex_comb_le μ (Measure.dirac xStar) ht
  · let slope : ℝ := polyMinValue D p - measurePolyObj p μ
    have hslope : slope < 0 := sub_neg.mpr hlt_μ
    have haff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        measurePolyObj p (∑ l : Fin 2, Measure.pi (πf t l)) =
          measurePolyObj p μ + t * slope := fun t ht ↦ by
      have hfin_a : IsFiniteMeasure (ENNReal.ofReal (1 - t) • μ) :=
        isFiniteMeasure_ofReal_smul μ _
      have hfin_b : IsFiniteMeasure (ENNReal.ofReal t • Measure.dirac xStar) :=
        isFiniteMeasure_ofReal_smul (Measure.dirac xStar) _
      rw [hπ_eq t ht, measurePolyObj_add, measurePolyObj_ofReal_smul p (sub_nonneg.mpr ht.2),
        measurePolyObj_ofReal_smul p ht.1, measurePolyObj_dirac p hxStar, hevalStar]
      dsimp [slope]; ring
    obtain ⟨hanti, hd_within, hd_at⟩ := strictAntiOn_and_deriv_of_affine hslope haff
    exact ⟨hanti, slope, hslope, hd_within, hd_at⟩

private lemma exists_descent_path_reweight_lt {D : ℕ} (hD : 0 < D)
    (p : MvPolynomial (Fin D) ℝ) {m₀ m₁ : Fin D → Measure ℝ}
    (hm₀ : ∀ i, IsUnitIntervalMeasure (m₀ i)) (hm₁ : ∀ i, IsUnitIntervalMeasure (m₁ i))
    (hα_sum : (Measure.pi m₀).real (hypercube D) + (Measure.pi m₁).real (hypercube D) = 1)
    (hα₀_pos : 0 < (Measure.pi m₀).real (hypercube D))
    (hα₀_lt : (Measure.pi m₀).real (hypercube D) < 1)
    (hgt : (1 / (Measure.pi m₁).real (hypercube D)) * measurePolyObj p (Measure.pi m₁) <
      (1 / (Measure.pi m₀).real (hypercube D)) * measurePolyObj p (Measure.pi m₀)) :
    ExistsDescentPathTwo p (Measure.pi m₀ + Measure.pi m₁) := by
  have hfin₀ : ∀ i, IsFiniteMeasure (m₀ i) := fun i ↦ (isUnitIntervalMeasure_iff.mp (hm₀ i)).1
  have hfin₁ : ∀ i, IsFiniteMeasure (m₁ i) := fun i ↦ (isUnitIntervalMeasure_iff.mp (hm₁ i)).1
  set α₀ : ℝ := (Measure.pi m₀).real (hypercube D)
  set α₁ : ℝ := (Measure.pi m₁).real (hypercube D)
  have hα₁_eq : α₁ = 1 - α₀ := by linarith
  have hα₁_pos : 0 < α₁ := by linarith
  have hpi₀_univ : (Measure.pi m₀).real Set.univ = α₀ := by
    rw [← restrict_hypercube_measure_pi_eq hm₀]; simp [Measure.real, α₀]
  have hpi₁_univ : (Measure.pi m₁).real Set.univ = α₁ := by
    rw [← restrict_hypercube_measure_pi_eq hm₁]; simp [Measure.real, α₁]
  have hpi₀_hyp : Measure.pi m₀ (hypercube D) = ENNReal.ofReal α₀ := by
    change Measure.pi m₀ (hypercube D) = ENNReal.ofReal (Measure.pi m₀ (hypercube D)).toReal
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hpi₁_hyp : Measure.pi m₁ (hypercube D) = ENNReal.ofReal α₁ := by
    change Measure.pi m₁ (hypercube D) = ENNReal.ofReal (Measure.pi m₁ (hypercube D)).toReal
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  let πf : ℝ → Fin 2 → Fin D → Measure ℝ := fun t l i ↦
    if l = 0 then ENNReal.ofReal ((1 - t) ^ (1 / (D : ℝ))) • m₀ i
    else ENNReal.ofReal ((1 + t * α₀ / α₁) ^ (1 / (D : ℝ))) • m₁ i
  have hπf_unit : ∀ t, ∀ l i, IsUnitIntervalMeasure (πf t l i) := fun t l i ↦ by
    dsimp only [πf]
    by_cases hl : l = 0
    · rw [ite_eq_left hl]; exact isUnitIntervalMeasure_ofReal_smul (hm₀ i) _
    · rw [ite_eq_right hl]; exact isUnitIntervalMeasure_ofReal_smul (hm₁ i) _
  have hπ_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∑ l : Fin 2, Measure.pi (πf t l)) =
        ENNReal.ofReal (1 - t) • Measure.pi m₀ +
          ENNReal.ofReal (1 + t * α₀ / α₁) • Measure.pi m₁ := fun t ht ↦ by
    have hc_nn : 0 ≤ 1 + t * α₀ / α₁ :=
      add_nonneg zero_le_one (div_nonneg (mul_nonneg ht.1 hα₀_pos.le) hα₁_pos.le)
    rw [Fin.sum_univ_two]
    congr 1
    · exact measure_pi_ofReal_rpow_smul hD (sub_nonneg.mpr ht.2) hm₀
    · exact measure_pi_ofReal_rpow_smul hD hc_nn hm₁
  refine ⟨πf, ?_, fun t ht ↦ ⟨hπf_unit t, ?_⟩, fun t ht ↦ ?_, ?_⟩
  · dsimp only; rw [hπ_eq 0 ⟨le_rfl, zero_le_one⟩]; simp
  · dsimp only
    have hc_nn : 0 ≤ 1 + t * α₀ / α₁ :=
      add_nonneg zero_le_one (div_nonneg (mul_nonneg ht.1 hα₀_pos.le) hα₁_pos.le)
    refine ⟨πf t, hπf_unit t, rfl, ?_⟩
    rw [hπ_eq t ht, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      hpi₀_hyp, hpi₁_hyp, ← ENNReal.ofReal_mul (sub_nonneg.mpr ht.2),
      ← ENNReal.ofReal_mul hc_nn,
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr ht.2) hα₀_pos.le)
        (mul_nonneg hc_nn hα₁_pos.le)]
    have hsum1 : (1 - t) * α₀ + (1 + t * α₀ / α₁) * α₁ = 1 := by
      field_simp [hα₁_pos.ne']; linarith
    rw [hsum1, ENNReal.ofReal_one]
  · dsimp only
    rw [hπ_eq t ht, show 1 + t * α₀ / α₁ = 1 + t * α₀ / (1 - α₀) by rw [← hα₁_eq]]
    exact tvDist_reweight_le (Measure.pi m₀) (Measure.pi m₁) hα₀_pos hα₀_lt ht
      hpi₀_univ (by linarith [hpi₁_univ])
  · let slope : ℝ :=
      α₀ * ((1 / α₁) * measurePolyObj p (Measure.pi m₁) -
        (1 / α₀) * measurePolyObj p (Measure.pi m₀))
    have hslope : slope < 0 := mul_neg_of_pos_of_neg hα₀_pos (sub_neg.mpr hgt)
    have haff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        measurePolyObj p (∑ l : Fin 2, Measure.pi (πf t l)) =
          measurePolyObj p (Measure.pi m₀ + Measure.pi m₁) + t * slope := fun t ht ↦ by
      have hc_nn : 0 ≤ 1 + t * α₀ / α₁ :=
        add_nonneg zero_le_one (div_nonneg (mul_nonneg ht.1 hα₀_pos.le) hα₁_pos.le)
      have hfin_a : IsFiniteMeasure (ENNReal.ofReal (1 - t) • Measure.pi m₀) :=
        isFiniteMeasure_ofReal_smul (Measure.pi m₀) _
      have hfin_b : IsFiniteMeasure (ENNReal.ofReal (1 + t * α₀ / α₁) • Measure.pi m₁) :=
        isFiniteMeasure_ofReal_smul (Measure.pi m₁) _
      rw [hπ_eq t ht, measurePolyObj_add, measurePolyObj_ofReal_smul p (sub_nonneg.mpr ht.2),
        measurePolyObj_ofReal_smul p hc_nn, measurePolyObj_add]
      dsimp [slope]; field_simp [hα₀_pos.ne', hα₁_pos.ne']; ring
    obtain ⟨hanti, hd_within, hd_at⟩ := strictAntiOn_and_deriv_of_affine hslope haff
    exact ⟨hanti, slope, hslope, hd_within, hd_at⟩

/-- Existence of a factorized descent path in `measureMixtureSet D 2` starting at a suboptimal
two-product mixture `μ = Measure.pi m₀ + Measure.pi m₁`: when `0 < D` and either
`α₀ ∈ {0, 1}` or `0 < α₀ < 1` with unequal normalized component objectives, there exists a path
`π t = ∑ l : Fin 2, Measure.pi (πf t l)` in `measureMixtureSet D 2` starting at `μ`, satisfying
`tvDist (π t) μ ≤ 2 * t`, strictly decreasing on `[0, 1]`, and having constant negative derivative
along `[0, 1]` (two-sided on `(0, 1)`). -/
theorem exists_descent_path_measureMixtureSet_two {D : ℕ} (hD : 0 < D)
    (p : MvPolynomial (Fin D) ℝ) {m₀ m₁ : Fin D → Measure ℝ}
    (hm₀ : ∀ i, IsUnitIntervalMeasure (m₀ i)) (hm₁ : ∀ i, IsUnitIntervalMeasure (m₁ i))
    (hμ : Measure.pi m₀ + Measure.pi m₁ ∈ measureMixtureSet D 2)
    (hnotMin : ¬ IsMinOn (measurePolyObj p) (measureMixtureSet D 2)
      (Measure.pi m₀ + Measure.pi m₁))
    (hcases :
      ((Measure.pi m₀).real (hypercube D) = 0 ∨ (Measure.pi m₀).real (hypercube D) = 1) ∨
        (0 < (Measure.pi m₀).real (hypercube D) ∧
          (Measure.pi m₀).real (hypercube D) < 1 ∧
          (1 / (Measure.pi m₀).real (hypercube D)) * measurePolyObj p (Measure.pi m₀) ≠
            (1 / (Measure.pi m₁).real (hypercube D)) * measurePolyObj p (Measure.pi m₁))) :
    ∃ (πf : ℝ → Fin 2 → Fin D → Measure ℝ),
      let π : ℝ → Measure (Fin D → ℝ) := fun t ↦ ∑ l : Fin 2, Measure.pi (πf t l)
      π 0 = Measure.pi m₀ + Measure.pi m₁ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        (∀ l i, IsUnitIntervalMeasure (πf t l i)) ∧ π t ∈ measureMixtureSet D 2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        MeasureTheory.tvDist (π t) (Measure.pi m₀ + Measure.pi m₁) ≤ 2 * t) ∧
      StrictAntiOn (fun t ↦ measurePolyObj p (π t)) (Set.Icc (0 : ℝ) 1) ∧
      ∃ slope < 0,
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun s ↦ measurePolyObj p (π s)) slope (Set.Icc (0 : ℝ) 1) t) ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) 1,
          HasDerivAt (fun s ↦ measurePolyObj p (π s)) slope t) := by
  let μ : Measure (Fin D → ℝ) := Measure.pi m₀ + Measure.pi m₁
  have hfin₀ : ∀ i, IsFiniteMeasure (m₀ i) := fun i ↦ (isUnitIntervalMeasure_iff.mp (hm₀ i)).1
  have hfin₁ : ∀ i, IsFiniteMeasure (m₁ i) := fun i ↦ (isUnitIntervalMeasure_iff.mp (hm₁ i)).1
  have hμ_hyp : μ (hypercube D) = 1 := (mem_measureMixtureSet_iff.mp hμ).choose_spec.2.2
  have hα_sum : (Measure.pi m₀).real (hypercube D) + (Measure.pi m₁).real (hypercube D) = 1 := by
    have h1 : ((Measure.pi m₀ + Measure.pi m₁) (hypercube D)).toReal = 1 := by
      rw [hμ_hyp, ENNReal.toReal_one]
    rw [add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h1
    exact h1
  have hlt_μ : polyMinValue D p < measurePolyObj p μ := by
    refine lt_of_le_of_ne (polyMinValue_le_measurePolyObj hμ) fun heq ↦ hnotMin ?_
    exact isMinOn_iff.mpr fun ν hν ↦ heq.symm.trans_le (polyMinValue_le_measurePolyObj hν)
  rcases hcases with (hα₀_zero | hα₀_one) | ⟨hα₀_pos, hα₀_lt, hne⟩
  · have hpi₀ : Measure.pi m₀ = 0 := measure_pi_eq_zero_of_real_hypercube_eq_zero hm₀ hα₀_zero
    exact exists_descent_path_single_product hD p hm₁ (by simp [hpi₀]) hμ hlt_μ
  · have hα₁_zero : (Measure.pi m₁).real (hypercube D) = 0 := by linarith
    have hpi₁ : Measure.pi m₁ = 0 := measure_pi_eq_zero_of_real_hypercube_eq_zero hm₁ hα₁_zero
    exact exists_descent_path_single_product hD p hm₀ (by simp [hpi₁]) hμ hlt_μ
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [add_comm (Measure.pi m₀) (Measure.pi m₁)]
      exact exists_descent_path_reweight_lt hD p hm₁ hm₀ (by linarith) (by linarith)
        (by linarith) hlt
    · exact exists_descent_path_reweight_lt hD p hm₀ hm₁ hα_sum hα₀_pos hα₀_lt hgt

end DescentMeasure

/-! ### 2. Total-variation local optimality and normalized component characterization -/

section MeasureMixtureOptimality

/-- Local minimality of `f` on `S` at `μ` with respect to total variation distance `tvDist`. -/
def IsTVLocalMinOn {D : ℕ} (f : Measure (Fin D → ℝ) → ℝ) (S : Set (Measure (Fin D → ℝ)))
    (μ : Measure (Fin D → ℝ)) : Prop :=
  μ ∈ S ∧ ∃ ε > 0, ∀ ν ∈ S, MeasureTheory.tvDist ν μ < ε → f μ ≤ f ν

theorem isTVLocalMinOn_def {D : ℕ} (f : Measure (Fin D → ℝ) → ℝ)
    (S : Set (Measure (Fin D → ℝ))) (μ : Measure (Fin D → ℝ)) :
    IsTVLocalMinOn f S μ =
      (μ ∈ S ∧ ∃ ε > 0, ∀ ν ∈ S, MeasureTheory.tvDist ν μ < ε → f μ ≤ f ν) := by rfl

@[simp, grind =]
theorem isTVLocalMinOn_iff {D : ℕ} {f : Measure (Fin D → ℝ) → ℝ}
    {S : Set (Measure (Fin D → ℝ))} {μ : Measure (Fin D → ℝ)} :
    IsTVLocalMinOn f S μ ↔
      μ ∈ S ∧ ∃ ε > 0, ∀ ν ∈ S, MeasureTheory.tvDist ν μ < ε → f μ ≤ f ν := by rfl

/-- Every global minimizer `μ ∈ S` of `f` on `S` is a total-variation local minimizer. -/
theorem IsTVLocalMinOn.of_isMinOn {D : ℕ} {f : Measure (Fin D → ℝ) → ℝ}
    {S : Set (Measure (Fin D → ℝ))} {μ : Measure (Fin D → ℝ)} (hμ : μ ∈ S)
    (hmin : IsMinOn f S μ) : IsTVLocalMinOn f S μ := by
  exact ⟨hμ, 1, zero_lt_one, fun ν hν _ ↦ isMinOn_iff.mp hmin ν hν⟩

/-- Equivalence between `IsTVLocalMinOn` on `measureMixtureSet D L` and `IsLocalMinOn` on
`measureMixtureTVSet D L` in the total-variation metric space `TVFiniteMeasure (Fin D → ℝ)`. -/
theorem isTVLocalMinOn_measureMixtureSet_iff_isLocalMinOn_measureMixtureTVSet {D L : ℕ}
    {p : MvPolynomial (Fin D) ℝ} {ν : Measure (Fin D → ℝ)}
    (hν : ν ∈ measureMixtureSet D L) :
    IsTVLocalMinOn (measurePolyObj p) (measureMixtureSet D L) ν ↔
      IsLocalMinOn (fun ξ : TVFiniteMeasure (Fin D → ℝ) ↦ measurePolyObj p ξ.measure)
        (measureMixtureTVSet D L) (mem_measureMixtureSet_iff.mp hν).toTVFiniteMeasure := by
  let hmix : IsProductMeasureMixture D L ν := mem_measureMixtureSet_iff.mp hν
  refine ⟨fun htvloc ↦ ?_, fun hloc ↦ ?_⟩
  · obtain ⟨_, ε, hε, hball⟩ := isTVLocalMinOn_iff.mp htvloc
    refine Metric.mem_nhdsWithin_iff.mpr ⟨ε, hε, fun ξ ⟨hdist, hξ⟩ ↦ ?_⟩
    rw [Metric.mem_ball, TVFiniteMeasure.dist_eq, hmix.toTVFiniteMeasure_measure] at hdist
    change measurePolyObj p hmix.toTVFiniteMeasure.measure ≤ measurePolyObj p ξ.measure
    rw [hmix.toTVFiniteMeasure_measure]
    exact hball ξ.measure (mem_measureMixtureTVSet_iff.mp hξ) hdist
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hloc
    refine isTVLocalMinOn_iff.mpr ⟨hν, ε, hε, fun ν' hν' htv ↦ ?_⟩
    let hmix' : IsProductMeasureMixture D L ν' := mem_measureMixtureSet_iff.mp hν'
    have hdist : hmix'.toTVFiniteMeasure ∈ Metric.ball hmix.toTVFiniteMeasure ε := by
      rw [Metric.mem_ball, TVFiniteMeasure.dist_eq, hmix'.toTVFiniteMeasure_measure,
        hmix.toTVFiniteMeasure_measure]
      exact htv
    have hmem' : hmix'.toTVFiniteMeasure ∈ measureMixtureTVSet D L := by
      rw [mem_measureMixtureTVSet_iff, hmix'.toTVFiniteMeasure_measure]
      exact hν'
    have hle : measurePolyObj p hmix.toTVFiniteMeasure.measure ≤
        measurePolyObj p hmix'.toTVFiniteMeasure.measure := hball ⟨hdist, hmem'⟩
    simpa only [IsProductMeasureMixture.toTVFiniteMeasure_measure] using hle

/-- The product mass `\alpha^{(l)} = \prod_{i = 1}^D m^{(l)}_i([-1, 1])` of the `l`-th factor
tuple `m l`. -/
noncomputable def measureProductWeight {D L : ℕ} (m : Fin L → Fin D → Measure ℝ)
    (l : Fin L) : ℝ :=
  ∏ i : Fin D, (m l i).real (Set.Icc (-1 : ℝ) 1)

theorem measureProductWeight_def {D L : ℕ} (m : Fin L → Fin D → Measure ℝ) (l : Fin L) :
    measureProductWeight m l = ∏ i : Fin D, (m l i).real (Set.Icc (-1 : ℝ) 1) := by rfl

@[simp, grind =]
theorem measureProductWeight_apply {D L : ℕ} (m : Fin L → Fin D → Measure ℝ) (l : Fin L) :
    measureProductWeight m l = ∏ i : Fin D, (m l i).real (Set.Icc (-1 : ℝ) 1) := by rfl

/-- `measureProductWeight m l` is always nonnegative. -/
theorem measureProductWeight_nonneg {D L : ℕ} (m : Fin L → Fin D → Measure ℝ) (l : Fin L) :
    0 ≤ measureProductWeight m l := by
  rw [measureProductWeight_def]
  exact Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg

/-- When `∀ i, IsUnitIntervalMeasure (m l i)`, `measureProductWeight m l` equals
`(Measure.pi (m l)).real (hypercube D)`. -/
theorem measureProductWeight_eq_real_hypercube {D L : ℕ} {m : Fin L → Fin D → Measure ℝ}
    {l : Fin L} (hm : ∀ i, IsUnitIntervalMeasure (m l i)) :
    measureProductWeight m l = (Measure.pi (m l)).real (hypercube D) := by
  have hfin : ∀ i, IsFiniteMeasure (m l i) := fun i ↦ (isUnitIntervalMeasure_iff.mp (hm i)).1
  rw [measureProductWeight_def, Measure.real, hypercube_def, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

/-- The normalized single-product measure `(1 / α^{(l)}) • Measure.pi (m l)` associated with
component `l` of `m`. -/
noncomputable def scaledProductMeasure {D L : ℕ} (m : Fin L → Fin D → Measure ℝ)
    (l : Fin L) : Measure (Fin D → ℝ) :=
  ENNReal.ofReal (measureProductWeight m l)⁻¹ • Measure.pi (m l)

theorem scaledProductMeasure_def {D L : ℕ} (m : Fin L → Fin D → Measure ℝ) (l : Fin L) :
    scaledProductMeasure m l =
      ENNReal.ofReal (measureProductWeight m l)⁻¹ • Measure.pi (m l) := by rfl

private lemma prod_ennreal_scaled_first_coord {D : ℕ} (hD : 0 < D) (c : ℝ≥0∞)
    (f : Fin D → ℝ≥0∞) :
    (∏ i : Fin D, if i.1 = 0 then c * f i else f i) = c * ∏ i : Fin D, f i := by
  let i0 : Fin D := ⟨0, hD⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
  have hi0 : (if i0.1 = 0 then c * f i0 else f i0) = c * f i0 := ite_eq_left rfl
  have herase : (∏ i ∈ Finset.univ.erase i0, if i.1 = 0 then c * f i else f i) =
      ∏ i ∈ Finset.univ.erase i0, f i :=
    Finset.prod_congr rfl fun i hi ↦
      ite_eq_right fun hval ↦ (Finset.ne_of_mem_erase hi) (Fin.ext hval)
  rw [hi0, herase, mul_assoc, Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i0)]

private lemma measure_pi_scaled_first_coord {D : ℕ} (hD : 0 < D) (c : ℝ)
    {m : Fin D → Measure ℝ} (hm : ∀ i, IsUnitIntervalMeasure (m i)) :
    Measure.pi (fun i : Fin D ↦ if i.1 = 0 then ENNReal.ofReal c • m i else m i) =
      ENNReal.ofReal c • Measure.pi m := by
  have hfin : ∀ i, IsFiniteMeasure (m i) := fun i ↦ (isUnitIntervalMeasure_iff.mp (hm i)).1
  have hfin' : ∀ i : Fin D,
      IsFiniteMeasure (if i.1 = 0 then ENNReal.ofReal c • m i else m i) := fun i ↦ by
    by_cases hi : i.1 = 0
    · simp only [hi, ↓reduceIte]; exact isFiniteMeasure_ofReal_smul (m i) c
    · simp only [hi, ↓reduceIte]; exact hfin i
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.pi_pi, ← prod_ennreal_scaled_first_coord hD]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i.1 = 0 <;> simp [hi]

/-- When `0 < D`, `0 < L`, `∀ i, IsUnitIntervalMeasure (m l i)`, and
`measureProductWeight m l ≠ 0`, the normalized measure `scaledProductMeasure m l` belongs to
`measureMixtureSet D L`. -/
theorem scaledProductMeasure_mem_measureMixtureSet {D L : ℕ} (hD : 0 < D) (hL : 0 < L)
    {m : Fin L → Fin D → Measure ℝ} {l : Fin L} (hm : ∀ i, IsUnitIntervalMeasure (m l i))
    (hl : measureProductWeight m l ≠ 0) :
    scaledProductMeasure m l ∈ measureMixtureSet D L := by
  have hfin : ∀ i, IsFiniteMeasure (m l i) := fun i ↦ (isUnitIntervalMeasure_iff.mp (hm i)).1
  have hpos : 0 < measureProductWeight m l :=
    lt_of_le_of_ne (measureProductWeight_nonneg m l) hl.symm
  let l0 : Fin L := ⟨0, hL⟩
  let m' : Fin L → Fin D → Measure ℝ := fun r i ↦
    if r = l0 then
      if i.1 = 0 then ENNReal.ofReal (measureProductWeight m l)⁻¹ • m l i else m l i
    else 0
  have hm'_unit : ∀ r i, IsUnitIntervalMeasure (m' r i) := fun r i ↦ by
    by_cases hr : r = l0
    · by_cases hi : i.1 = 0
      · simp only [m', hr, hi, ↓reduceIte]
        exact isUnitIntervalMeasure_ofReal_smul (hm i) _
      · simp only [m', hr, hi, ↓reduceIte]; exact hm i
    · simp only [m', hr, ↓reduceIte]; exact isUnitIntervalMeasure_zero
  have hsum : (∑ r : Fin L, Measure.pi (m' r)) = scaledProductMeasure m l := by
    rw [Finset.sum_eq_single l0]
    · simp only [m', ↓reduceIte]
      rw [measure_pi_scaled_first_coord hD _ hm, ← scaledProductMeasure_def]
    · intro r _ hr
      have hfin_r : ∀ i, IsFiniteMeasure (m' r i) :=
        fun i ↦ (isUnitIntervalMeasure_iff.mp (hm'_unit r i)).1
      exact measure_pi_eq_zero_of_eq_zero (i₀ := ⟨0, hD⟩) (by simp [m', hr])
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ l0))
  refine mem_measureMixtureSet_iff.mpr ⟨m', hm'_unit, hsum.symm, ?_⟩
  rw [scaledProductMeasure_def, smul_apply, smul_eq_mul]
  have hhyp : Measure.pi (m l) (hypercube D) = ENNReal.ofReal (measureProductWeight m l) := by
    rw [measureProductWeight_eq_real_hypercube hm, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hhyp, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hl, ENNReal.ofReal_one]

/-- Evaluation of `measurePolyObj p` on `scaledProductMeasure m l`. -/
theorem measurePolyObj_scaledProductMeasure {D L : ℕ} (p : MvPolynomial (Fin D) ℝ)
    (m : Fin L → Fin D → Measure ℝ) (l : Fin L) :
    measurePolyObj p (scaledProductMeasure m l) =
      (measureProductWeight m l)⁻¹ * measurePolyObj p (Measure.pi (m l)) :=
  measurePolyObj_ofReal_smul p (inv_nonneg.mpr (measureProductWeight_nonneg m l)) _

/-- For a nonzero product component (`measureProductWeight m l ≠ 0`) in positive dimension `0 < D`,
total-variation local minimality of `scaledProductMeasure m l` on `measureMixtureSet D 2` is
equivalent to global minimality on `measureMixtureSet D 2`. -/
theorem isMinOn_of_isTVLocalMinOn_scaledProductMeasure {D : ℕ} (hD : 0 < D)
    (p : MvPolynomial (Fin D) ℝ) {m : Fin 2 → Fin D → Measure ℝ} {l : Fin 2}
    (hm : ∀ i, IsUnitIntervalMeasure (m l i)) (hl : measureProductWeight m l ≠ 0) :
    IsTVLocalMinOn (measurePolyObj p) (measureMixtureSet D 2) (scaledProductMeasure m l) ↔
      IsMinOn (measurePolyObj p) (measureMixtureSet D 2) (scaledProductMeasure m l) := by
  have hmem : scaledProductMeasure m l ∈ measureMixtureSet D 2 :=
    scaledProductMeasure_mem_measureMixtureSet hD (by decide) hm hl
  refine ⟨fun hloc ↦ ?_, IsTVLocalMinOn.of_isMinOn hmem⟩
  by_contra hnotMin
  let m₀' : Fin D → Measure ℝ := fun i ↦
    if i.1 = 0 then ENNReal.ofReal (measureProductWeight m l)⁻¹ • m l i else m l i
  have hm₀'_unit : ∀ i, IsUnitIntervalMeasure (m₀' i) := fun i ↦ by
    by_cases hi : i.1 = 0
    · simp only [m₀', hi, ↓reduceIte]; exact isUnitIntervalMeasure_ofReal_smul (hm i) _
    · simp only [m₀', hi, ↓reduceIte]; exact hm i
  have hpi₀' : Measure.pi m₀' = scaledProductMeasure m l := by
    rw [measure_pi_scaled_first_coord hD _ hm, ← scaledProductMeasure_def]
  let m₁' : Fin D → Measure ℝ := fun _ ↦ 0
  have hm₁'_unit : ∀ i, IsUnitIntervalMeasure (m₁' i) := fun _ ↦ isUnitIntervalMeasure_zero
  have hpi₁' : Measure.pi m₁' = 0 :=
    measure_pi_eq_zero_of_eq_zero (i₀ := ⟨0, hD⟩) rfl
  have hsum_eq : Measure.pi m₀' + Measure.pi m₁' = scaledProductMeasure m l := by
    rw [hpi₀', hpi₁', add_zero]
  have hα₀_one : (Measure.pi m₀').real (hypercube D) = 1 := by
    rw [hpi₀', Measure.real, (mem_measureMixtureSet_iff.mp hmem).choose_spec.2.2,
      ENNReal.toReal_one]
  obtain ⟨πf, hπ0, hπ_mem, hπ_tv, hπ_anti, _⟩ :=
    exists_descent_path_measureMixtureSet_two hD p hm₀'_unit hm₁'_unit
      (by rwa [hsum_eq]) (by rwa [hsum_eq]) (Or.inl (Or.inr hα₀_one))
  obtain ⟨_, ε, hε, hloc_ball⟩ := isTVLocalMinOn_iff.mp hloc
  let t : ℝ := min 1 (ε / 4)
  have ht_pos : 0 < t := lt_min zero_lt_one (by linarith)
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_pos.le, min_le_left _ _⟩
  have htv_lt : MeasureTheory.tvDist (∑ r : Fin 2, Measure.pi (πf t r))
      (scaledProductMeasure m l) < ε := by
    have hle := hπ_tv t ht_mem
    dsimp only at hle
    rw [hsum_eq] at hle
    have ht_le : t ≤ ε / 4 := min_le_right _ _
    linarith
  have hge := hloc_ball _ (hπ_mem t ht_mem).2 htv_lt
  have hlt := hπ_anti ⟨le_rfl, zero_le_one⟩ ht_mem ht_pos
  dsimp only at hπ0 hge hlt
  rw [hπ0, hsum_eq] at hlt
  linarith

private lemma measurePolyObj_sum_two_eq_sum_scaled {D : ℕ} (p : MvPolynomial (Fin D) ℝ)
    {m : Fin 2 → Fin D → Measure ℝ} (hm : ∀ l i, IsUnitIntervalMeasure (m l i)) :
    measurePolyObj p (∑ l : Fin 2, Measure.pi (m l)) =
      ∑ l : Fin 2, measureProductWeight m l * measurePolyObj p (scaledProductMeasure m l) := by
  have hfin : ∀ l i, IsFiniteMeasure (m l i) := fun l i ↦ (isUnitIntervalMeasure_iff.mp (hm l i)).1
  have hcomp : ∀ l : Fin 2, measurePolyObj p (Measure.pi (m l)) =
      measureProductWeight m l * measurePolyObj p (scaledProductMeasure m l) := fun l ↦ by
    by_cases hl : measureProductWeight m l = 0
    · have hzero : Measure.pi (m l) = 0 :=
        measure_pi_eq_zero_of_real_hypercube_eq_zero (hm l)
          (by rwa [← measureProductWeight_eq_real_hypercube (hm l)])
      rw [hl, zero_mul, hzero, measurePolyObj_zero]
    · rw [measurePolyObj_scaledProductMeasure, ← mul_assoc, mul_inv_cancel₀ hl, one_mul]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, measurePolyObj_add, hcomp 0, hcomp 1]

private lemma sum_measureProductWeight_eq_one {D L : ℕ} {m : Fin L → Fin D → Measure ℝ}
    (hm : ∀ l i, IsUnitIntervalMeasure (m l i))
    (hμ : (∑ l : Fin L, Measure.pi (m l)) ∈ measureMixtureSet D L) :
    ∑ l : Fin L, measureProductWeight m l = 1 := by
  have hfin : ∀ l i, IsFiniteMeasure (m l i) := fun l i ↦ (isUnitIntervalMeasure_iff.mp (hm l i)).1
  have hhyp : (∑ l : Fin L, Measure.pi (m l)) (hypercube D) = 1 :=
    (mem_measureMixtureSet_iff.mp hμ).choose_spec.2.2
  have hreal : ((∑ l : Fin L, Measure.pi (m l)) (hypercube D)).toReal = 1 := by
    rw [hhyp, ENNReal.toReal_one]
  rw [finset_sum_measure_apply, ENNReal.toReal_sum fun l _ ↦ measure_ne_top _ _] at hreal
  refine Eq.trans (Finset.sum_congr rfl fun l _ ↦ ?_) hreal
  exact measureProductWeight_eq_real_hypercube (hm l)

/-- Sharp global optimality characterization for two-product measure mixtures: in positive dimension
`0 < D`, a mixture `μ = ∑ l : Fin 2, Measure.pi (m l) ∈ measureMixtureSet D 2` is a global
minimizer of `measurePolyObj p` on `measureMixtureSet D 2` if and only if for every `l : Fin 2`
with `measureProductWeight m l ≠ 0`, the normalized single-product measure
`scaledProductMeasure m l` is a total-variation local minimizer on `measureMixtureSet D 2`. -/
theorem isMinOn_measureMixtureSet_two_iff_forall_isTVLocalMinOn {D : ℕ} (hD : 0 < D)
    (p : MvPolynomial (Fin D) ℝ) {m : Fin 2 → Fin D → Measure ℝ}
    (hm : ∀ l i, IsUnitIntervalMeasure (m l i))
    (hμ : (∑ l : Fin 2, Measure.pi (m l)) ∈ measureMixtureSet D 2) :
    IsMinOn (measurePolyObj p) (measureMixtureSet D 2) (∑ l : Fin 2, Measure.pi (m l)) ↔
      ∀ l : Fin 2, measureProductWeight m l ≠ 0 →
        IsTVLocalMinOn (measurePolyObj p) (measureMixtureSet D 2) (scaledProductMeasure m l) := by
  have hsum_wt : ∑ l : Fin 2, measureProductWeight m l = 1 :=
    sum_measureProductWeight_eq_one hm hμ
  rw [isMinOn_measureMixtureSet_iff_eq_polyMinValue hD (by decide) hμ]
  refine ⟨fun hmin l hl ↦ ?_, fun hall ↦ ?_⟩
  · refine (isMinOn_of_isTVLocalMinOn_scaledProductMeasure hD p (hm l) hl).mpr ?_
    have hmem_l : scaledProductMeasure m l ∈ measureMixtureSet D 2 :=
      scaledProductMeasure_mem_measureMixtureSet hD (by decide) (hm l) hl
    rw [isMinOn_measureMixtureSet_iff_eq_polyMinValue hD (by decide) hmem_l]
    have hterm_nonneg : ∀ r : Fin 2,
        0 ≤ measureProductWeight m r *
          (measurePolyObj p (scaledProductMeasure m r) - polyMinValue D p) := fun r ↦ by
      by_cases hr : measureProductWeight m r = 0
      · rw [hr, zero_mul]
      · exact mul_nonneg (measureProductWeight_nonneg m r)
          (sub_nonneg.mpr (polyMinValue_le_measurePolyObj
            (scaledProductMeasure_mem_measureMixtureSet hD (by decide) (hm r) hr)))
    have hsum_zero : ∑ r : Fin 2, measureProductWeight m r *
        (measurePolyObj p (scaledProductMeasure m r) - polyMinValue D p) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_wt, one_mul,
        ← measurePolyObj_sum_two_eq_sum_scaled p hm, hmin, sub_self]
    have hl_zero := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hterm_nonneg r).mp
      hsum_zero l (Finset.mem_univ l)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hl_zero).resolve_left hl)
  · rw [measurePolyObj_sum_two_eq_sum_scaled p hm]
    have hterm : ∀ l : Fin 2,
        measureProductWeight m l * measurePolyObj p (scaledProductMeasure m l) =
          measureProductWeight m l * polyMinValue D p := fun l ↦ by
      by_cases hl : measureProductWeight m l = 0
      · rw [hl, zero_mul, zero_mul]
      · have hmin_l :=
          (isMinOn_of_isTVLocalMinOn_scaledProductMeasure hD p (hm l) hl).mp (hall l hl)
        have hmem_l := scaledProductMeasure_mem_measureMixtureSet hD (by decide) (hm l) hl
        rw [(isMinOn_measureMixtureSet_iff_eq_polyMinValue hD (by decide) hmem_l).mp hmin_l]
    rw [Finset.sum_congr rfl fun l _ ↦ hterm l, ← Finset.sum_mul, hsum_wt, one_mul]

/-- If `μ = ∑ l : Fin 2, Measure.pi (m l) ∈ measureMixtureSet D 2` globally minimizes
`measurePolyObj p` on `measureMixtureSet D 2` (`0 < D`), then every component `l : Fin 2` with
`measureProductWeight m l ≠ 0` achieves `sInf (measurePolyObj p '' measureMixtureSet D 2)`. -/
theorem measurePolyObj_scaledProductMeasure_eq_sInf_of_isMinOn {D : ℕ} (hD : 0 < D)
    (p : MvPolynomial (Fin D) ℝ) {m : Fin 2 → Fin D → Measure ℝ}
    (hm : ∀ l i, IsUnitIntervalMeasure (m l i))
    (hμ : (∑ l : Fin 2, Measure.pi (m l)) ∈ measureMixtureSet D 2)
    (hmin : IsMinOn (measurePolyObj p) (measureMixtureSet D 2) (∑ l : Fin 2, Measure.pi (m l)))
    {l : Fin 2} (hl : measureProductWeight m l ≠ 0) :
    measurePolyObj p (scaledProductMeasure m l) =
      sInf (measurePolyObj p '' measureMixtureSet D 2) := by
  have hloc :=
    (isMinOn_measureMixtureSet_two_iff_forall_isTVLocalMinOn hD p hm hμ).mp hmin l hl
  have hmin_l := (isMinOn_of_isTVLocalMinOn_scaledProductMeasure hD p (hm l) hl).mp hloc
  have hmem_l := scaledProductMeasure_mem_measureMixtureSet hD (by decide) (hm l) hl
  rw [sInf_measurePolyObj_eq_polyMinValue hD (by decide) p]
  exact (isMinOn_measureMixtureSet_iff_eq_polyMinValue hD (by decide) hmem_l).mp hmin_l

/-- Forward implication of the disjunctive component condition: if
`μ = ∑ l : Fin 2, Measure.pi (m l)` is a global minimizer on `measureMixtureSet D 2` (`0 < D`),
then there exists `l : Fin 2` with `measureProductWeight m l ≠ 0` such that
`scaledProductMeasure m l` is a total-variation local minimizer on `measureMixtureSet D 2`. -/
theorem exists_isTVLocalMinOn_scaledProductMeasure_of_isMinOn {D : ℕ} (hD : 0 < D)
    (p : MvPolynomial (Fin D) ℝ) {m : Fin 2 → Fin D → Measure ℝ}
    (hm : ∀ l i, IsUnitIntervalMeasure (m l i))
    (hμ : (∑ l : Fin 2, Measure.pi (m l)) ∈ measureMixtureSet D 2)
    (hmin : IsMinOn (measurePolyObj p) (measureMixtureSet D 2) (∑ l : Fin 2, Measure.pi (m l))) :
    ∃ l : Fin 2, measureProductWeight m l ≠ 0 ∧
      IsTVLocalMinOn (measurePolyObj p) (measureMixtureSet D 2) (scaledProductMeasure m l) := by
  have hsum_wt : ∑ l : Fin 2, measureProductWeight m l = 1 :=
    sum_measureProductWeight_eq_one hm hμ
  have hex : ∃ l : Fin 2, measureProductWeight m l ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ l : Fin 2, measureProductWeight m l = 0 :=
      Finset.sum_eq_zero fun l _ ↦ hall l
    linarith
  obtain ⟨l, hl⟩ := hex
  exact ⟨l, hl,
    (isMinOn_measureMixtureSet_two_iff_forall_isTVLocalMinOn hD p hm hμ).mp hmin l hl⟩

private lemma measure_pi_fin_one_nnreal_smul_dirac (c : ℝ≥0) (a : ℝ) :
    Measure.pi (fun _ : Fin 1 ↦ c • Measure.dirac a) =
      ENNReal.ofReal (c : ℝ) • Measure.dirac (fun _ : Fin 1 ↦ a) := by
  let f : Fin 1 → Measure ℝ := fun _ ↦ c • Measure.dirac a
  have hfin : ∀ i : Fin 1, IsFiniteMeasure (f i) := fun _ ↦ inferInstance
  refine Measure.pi_eq (μ := f) fun s hs ↦ ?_
  dsimp only [f]
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Fin.prod_univ_one,
    smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.ofReal_coe_nnreal,
    Measure.dirac_apply' a (hs 0)]
  by_cases h0 : a ∈ s 0
  · have hmem : (fun _ : Fin 1 ↦ a) ∈ Set.univ.pi s :=
      Set.mem_univ_pi.mpr fun i ↦ by rwa [Subsingleton.elim i 0]
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem h0, Pi.one_apply, Pi.one_apply]
  · have hnot : (fun _ : Fin 1 ↦ a) ∉ Set.univ.pi s :=
      fun hm ↦ h0 (Set.mem_univ_pi.mp hm 0)
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem h0]

/-- Counterexample showing that the disjunctive (`∃ l`) converse fails on `measureMixtureSet 1 2`:
for `p = X_0^2`, `m 0 0 = (1 / 2) • δ_0`, and `m 1 0 = (1 / 2) • δ_1`, every factor satisfies
`IsUnitIntervalMeasure`, `μ = ∑ l : Fin 2, Measure.pi (m l)` belongs to `measureMixtureSet 1 2`,
and `measureProductWeight m 0 = 1 / 2 ≠ 0` with `scaledProductMeasure m 0` globally (hence TV
locally) optimal, yet `μ` is neither globally optimal nor TV locally optimal on
`measureMixtureSet 1 2`. -/
theorem counterexample_cor_descentmeasure_or :
    let p : MvPolynomial (Fin 1) ℝ := (MvPolynomial.X 0) ^ 2
    let m : Fin 2 → Fin 1 → Measure ℝ := fun l _ ↦
      if l = 0 then (1 / 2 : ℝ≥0) • Measure.dirac 0 else (1 / 2 : ℝ≥0) • Measure.dirac 1
    let μ : Measure (Fin 1 → ℝ) := ∑ l : Fin 2, Measure.pi (m l)
    (∀ l i, IsUnitIntervalMeasure (m l i)) ∧
      μ ∈ measureMixtureSet 1 2 ∧
      measureProductWeight m 0 = 1 / 2 ∧
      measureProductWeight m 0 ≠ 0 ∧
      IsMinOn (measurePolyObj p) (measureMixtureSet 1 2) (scaledProductMeasure m 0) ∧
      IsTVLocalMinOn (measurePolyObj p) (measureMixtureSet 1 2) (scaledProductMeasure m 0) ∧
      polyMinValue 1 p = 0 ∧
      measurePolyObj p μ = 1 / 2 ∧
      ¬ IsMinOn (measurePolyObj p) (measureMixtureSet 1 2) μ ∧
      ¬ IsTVLocalMinOn (measurePolyObj p) (measureMixtureSet 1 2) μ := by
  intro p m μ
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hm_unit : ∀ l i, IsUnitIntervalMeasure (m l i) := fun l _ ↦ by
    dsimp only [m]
    by_cases hl : l = 0
    · rw [ite_eq_left hl]; exact (isUnitIntervalMeasure_dirac h0_mem).smul _
    · rw [ite_eq_right hl]; exact (isUnitIntervalMeasure_dirac h1_mem).smul _
  have hfin : ∀ l i, IsFiniteMeasure (m l i) :=
    fun l i ↦ (isUnitIntervalMeasure_iff.mp (hm_unit l i)).1
  have hhalf_coe : (((1 / 2 : ℝ≥0) : ℝ)) = 1 / 2 := by norm_num
  have hpi0 : Measure.pi (m 0) = ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (0 : Fin 1 → ℝ) := by
    have hm0 : m 0 = fun _ : Fin 1 ↦ (1 / 2 : ℝ≥0) • Measure.dirac (0 : ℝ) := rfl
    rw [hm0, measure_pi_fin_one_nnreal_smul_dirac, hhalf_coe]
    rfl
  have hpi1 : Measure.pi (m 1) =
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    have hm1 : m 1 = fun _ : Fin 1 ↦ (1 / 2 : ℝ≥0) • Measure.dirac (1 : ℝ) := rfl
    rw [hm1, measure_pi_fin_one_nnreal_smul_dirac, hhalf_coe]
  have hone_hc : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ hypercube 1 := mem_hypercube_iff.mpr fun _ ↦ h1_mem
  have hμ_add : Measure.pi (m 0) + Measure.pi (m 1) = μ :=
    (Fin.sum_univ_two fun l ↦ Measure.pi (m l)).symm
  have hμ_mem : μ ∈ measureMixtureSet 1 2 := by
    refine mem_measureMixtureSet_iff.mpr ⟨m, hm_unit, rfl, ?_⟩
    rw [← hμ_add, hpi0, hpi1, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_hypercube 1),
      Set.indicator_of_mem (zero_mem_hypercube 1),
      Measure.dirac_apply' _ (measurableSet_hypercube 1), Set.indicator_of_mem hone_hc,
      Pi.one_apply, Pi.one_apply, mul_one,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num
  have hwt0 : measureProductWeight m 0 = 1 / 2 := by
    rw [measureProductWeight_eq_real_hypercube (hm_unit 0), hpi0, Measure.real,
      smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_hypercube 1),
      Set.indicator_of_mem (zero_mem_hypercube 1), Pi.one_apply, mul_one,
      ENNReal.toReal_ofReal (by positivity)]
  have hwt1 : measureProductWeight m 1 = 1 / 2 := by
    rw [measureProductWeight_eq_real_hypercube (hm_unit 1), hpi1, Measure.real,
      smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_hypercube 1),
      Set.indicator_of_mem hone_hc, Pi.one_apply, mul_one,
      ENNReal.toReal_ofReal (by positivity)]
  have hwt0_ne : measureProductWeight m 0 ≠ 0 := by rw [hwt0]; norm_num
  have hp_min : polyMinValue 1 p = 0 := by
    refine le_antisymm ?_ (le_polyMinValue_iff.mpr fun x _ ↦ by
      simp only [p, map_pow, MvPolynomial.eval_X]; positivity)
    simpa [p] using polyMinValue_le_eval p (zero_mem_hypercube 1)
  have hobj_pi0 : measurePolyObj p (Measure.pi (m 0)) = 0 := by
    rw [hpi0, measurePolyObj_ofReal_smul p (by positivity),
      measurePolyObj_dirac p (zero_mem_hypercube 1)]
    simp [p]
  have hobj_pi1 : measurePolyObj p (Measure.pi (m 1)) = 1 / 2 := by
    rw [hpi1, measurePolyObj_ofReal_smul p (by positivity), measurePolyObj_dirac p hone_hc]
    simp [p]
  have hmin_scaled0 : IsMinOn (measurePolyObj p) (measureMixtureSet 1 2)
      (scaledProductMeasure m 0) := by
    have hmem0 := scaledProductMeasure_mem_measureMixtureSet Nat.one_pos (by decide)
      (hm_unit 0) hwt0_ne
    rw [isMinOn_measureMixtureSet_iff_eq_polyMinValue Nat.one_pos (by decide) hmem0,
      measurePolyObj_scaledProductMeasure, hobj_pi0, mul_zero, hp_min]
  have hloc_scaled0 : IsTVLocalMinOn (measurePolyObj p) (measureMixtureSet 1 2)
      (scaledProductMeasure m 0) :=
    IsTVLocalMinOn.of_isMinOn
      (scaledProductMeasure_mem_measureMixtureSet Nat.one_pos (by decide) (hm_unit 0) hwt0_ne)
      hmin_scaled0
  have hobj_μ : measurePolyObj p μ = 1 / 2 := by
    have hfin_pi0 : IsFiniteMeasure (Measure.pi (m 0)) := by
      rw [hpi0]; exact isFiniteMeasure_ofReal_smul _ _
    have hfin_pi1 : IsFiniteMeasure (Measure.pi (m 1)) := by
      rw [hpi1]; exact isFiniteMeasure_ofReal_smul _ _
    rw [← hμ_add, measurePolyObj_add, hobj_pi0, hobj_pi1, zero_add]
  have hnotMin_μ : ¬ IsMinOn (measurePolyObj p) (measureMixtureSet 1 2) μ := by
    rw [isMinOn_measureMixtureSet_iff_eq_polyMinValue Nat.one_pos (by decide) hμ_mem, hobj_μ,
      hp_min]
    norm_num
  have hnotLoc_μ : ¬ IsTVLocalMinOn (measurePolyObj p) (measureMixtureSet 1 2) μ := by
    intro hloc
    have hα0_real : (Measure.pi (m 0)).real (hypercube 1) = 1 / 2 := by
      rw [← measureProductWeight_eq_real_hypercube (hm_unit 0), hwt0]
    have hα1_real : (Measure.pi (m 1)).real (hypercube 1) = 1 / 2 := by
      rw [← measureProductWeight_eq_real_hypercube (hm_unit 1), hwt1]
    obtain ⟨πf, hπ0, hπ_mem, hπ_tv, hπ_anti, _⟩ :=
      exists_descent_path_measureMixtureSet_two Nat.one_pos p (hm_unit 0) (hm_unit 1)
        (by rwa [hμ_add]) (by rwa [hμ_add])
        (Or.inr ⟨by rw [hα0_real]; norm_num, by rw [hα0_real]; norm_num,
          by rw [hα0_real, hα1_real, hobj_pi0, hobj_pi1]; norm_num⟩)
    obtain ⟨_, ε, hε, hball⟩ := isTVLocalMinOn_iff.mp hloc
    let t : ℝ := min 1 (ε / 4)
    have ht_pos : 0 < t := lt_min zero_lt_one (by linarith)
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_pos.le, min_le_left _ _⟩
    have htv_lt : MeasureTheory.tvDist (∑ l : Fin 2, Measure.pi (πf t l)) μ < ε := by
      have hle := hπ_tv t ht_mem
      dsimp only at hle
      rw [hμ_add] at hle
      have ht_le : t ≤ ε / 4 := min_le_right _ _
      linarith
    have hge := hball _ (hπ_mem t ht_mem).2 htv_lt
    have hlt := hπ_anti ⟨le_rfl, zero_le_one⟩ ht_mem ht_pos
    dsimp only at hπ0 hge hlt
    rw [hπ0, hμ_add] at hlt
    linarith
  exact ⟨hm_unit, hμ_mem, hwt0, hwt0_ne, hmin_scaled0, hloc_scaled0, hp_min, hobj_μ,
    hnotMin_μ, hnotLoc_μ⟩

end MeasureMixtureOptimality

end Papers.arxiv_2308_16731
