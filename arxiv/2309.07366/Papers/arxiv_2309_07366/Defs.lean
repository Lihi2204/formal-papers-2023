/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas T. Pfeffer, J. Darby Smith, William
   Severa, "Induced Distributions from Generalized Unfair Dice", arXiv:2309.07366 (v1),
   https://arxiv.org/abs/2309.07366. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.RadixExpansion
public import PaperLib.NumberTheory.NormalNumber.Cylinders
public import PaperLib.Probability.Cdf.Basic
public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Real.OfDigits
import TauCeti.Probability.Independence.InfinitePi

/-!
# Core Definitions and Canonical Carriers for Generalized Unfair Dice

This module defines the shared probability, radix-expansion, cumulative-distribution, and
operator carriers for the formalization of `arXiv:2309.07366v1` (*Induced Distributions from
Generalized Unfair Dice* by Douglas T. Pfeffer, J. Darby Smith, and William Severa).

## Main declarations

* `dieSpaceMeasure`, `dieMeasure`, `dieCdf`: canonical product probability space on `ℕ → Fin q`,
  pushforward law of `X = ∑_{i=1}^∞ x_i q^{-i}` (`Real.ofDigits`), and cumulative distribution
  function `F(x) = P[X ≤ x]`, plus bridging lemmas to arbitrary i.i.d. random sequences.
* `pmfOfWeights`, `uniformDiePMF`, `IsUnfairDie`, `HasSubunitWeights`, `pMax`, `tupleProd`:
  die weight APIs.
* `prefixCylinder`, `nonTerminatingDigits`, `digitFreqCount`: base-`q` prefix cylinders,
  non-terminating digit expansions on `(0, 1]`, and finite digit counts.
* `DisjointSupports`: disjoint-support predicate on `[0, 1]` and equivalence with restricted
  mutual singularity.
* `coinPMF`, `noniidCoinSpaceMeasure`, `noniidCoinMeasure`, `noniidCoinCdf`: independent
  non-identically distributed coin flip model.
* `boundaryUnitSet`, `unitIdentityMap`, `unitExtend`, `dieOperatorFun`, `dieRecOp`:
  piecewise-affine recursion operator on `{f ∈ C([0, 1], ℝ) | f 0 = 0 ∧ f 1 = 1}`.

## Source correspondence

* `_c_bernoulli.tex`
* `_d_main_dice.tex`
* `_e_comparisons.tex`

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2309_07366

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology unitInterval

/-! ### Die Weight Helpers and Canonical Probability Measures -/

section DieWeights

/-- Construct a probability mass function on `Fin q` from nonnegative real weights summing to
`1`. -/
noncomputable def pmfOfWeights {q : ℕ} (w : Fin q → ℝ) (hw₀ : ∀ j, 0 ≤ w j)
    (hw₁ : ∑ j, w j = 1) : PMF (Fin q) :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (w j)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hw₀ j), hw₁, ENNReal.ofReal_one]

/-- Definitional expansion of `pmfOfWeights`. -/
theorem pmfOfWeights_def {q : ℕ} (w : Fin q → ℝ) (hw₀ : ∀ j, 0 ≤ w j)
    (hw₁ : ∑ j, w j = 1) :
    pmfOfWeights w hw₀ hw₁ =
      PMF.ofFintype (fun j ↦ ENNReal.ofReal (w j)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hw₀ j), hw₁, ENNReal.ofReal_one]) :=
  (rfl)

/-- Pointwise value of `pmfOfWeights`. -/
@[simp]
theorem pmfOfWeights_apply {q : ℕ} (w : Fin q → ℝ) (hw₀ : ∀ j, 0 ≤ w j)
    (hw₁ : ∑ j, w j = 1) (j : Fin q) :
    pmfOfWeights w hw₀ hw₁ j = ENNReal.ofReal (w j) :=
  (rfl)

/-- Real value of `pmfOfWeights` at `j`. -/
theorem toReal_pmfOfWeights {q : ℕ} (w : Fin q → ℝ) (hw₀ : ∀ j, 0 ≤ w j)
    (hw₁ : ∑ j, w j = 1) (j : Fin q) :
    (pmfOfWeights w hw₀ hw₁ j).toReal = w j := by
  simp [pmfOfWeights_apply, ENNReal.toReal_ofReal (hw₀ j)]

/-- Uniform probability mass function on `Fin q` assigning weight `1 / q` to every face. -/
noncomputable def uniformDiePMF (q : ℕ) [NeZero q] : PMF (Fin q) :=
  pmfOfWeights (fun _ : Fin q ↦ 1 / (q : ℝ)) (fun _ ↦ by positivity) (by
    have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    simp [hq])

/-- Definitional expansion of `uniformDiePMF`. -/
theorem uniformDiePMF_def (q : ℕ) [NeZero q] :
    uniformDiePMF q =
      pmfOfWeights (fun _ : Fin q ↦ 1 / (q : ℝ)) (fun _ ↦ by positivity) (by
        have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
        simp [hq]) :=
  (rfl)

/-- Real weight of `uniformDiePMF q` at every face `j`. -/
@[simp]
theorem toReal_uniformDiePMF (q : ℕ) [NeZero q] (j : Fin q) :
    (uniformDiePMF q j).toReal = 1 / (q : ℝ) := by
  rw [uniformDiePMF_def, toReal_pmfOfWeights]

/-- Sum of real weights of any `p : PMF (Fin q)` equals `1`. -/
@[simp]
theorem sum_toReal_pmf {q : ℕ} (p : PMF (Fin q)) : ∑ j : Fin q, (p j).toReal = 1 := by
  have hts : ∑' j : Fin q, p j = 1 := p.tsum_coe
  rw [tsum_fintype] at hts
  have hne : ∀ j ∈ (Finset.univ : Finset (Fin q)), p j ≠ ⊤ := fun j _ ↦ p.apply_ne_top j
  rw [← ENNReal.toReal_sum hne, hts, ENNReal.toReal_one]

/-- Each real weight `(p j).toReal` lies in `[0, 1]`. -/
theorem toReal_pmf_le_one {q : ℕ} (p : PMF (Fin q)) (j : Fin q) : (p j).toReal ≤ 1 := by
  calc
    (p j).toReal ≤ ∑ i : Fin q, (p i).toReal :=
      Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ j)
    _ = 1 := sum_toReal_pmf p

/-- A `q`-sided die distribution is *unfair* if some face has probability not equal to `1 / q`. -/
def IsUnfairDie {q : ℕ} (p : PMF (Fin q)) : Prop :=
  ∃ j : Fin q, (p j).toReal ≠ 1 / (q : ℝ)

/-- Definitional expansion of `IsUnfairDie`. -/
theorem isUnfairDie_def {q : ℕ} (p : PMF (Fin q)) :
    IsUnfairDie p = ∃ j : Fin q, (p j).toReal ≠ 1 / (q : ℝ) :=
  (rfl)

/-- Characterization of `IsUnfairDie`. -/
@[simp]
theorem isUnfairDie_iff {q : ℕ} (p : PMF (Fin q)) :
    IsUnfairDie p ↔ ∃ j : Fin q, (p j).toReal ≠ 1 / (q : ℝ) :=
  Iff.rfl

/-- `IsUnfairDie p` holds iff `p ≠ uniformDiePMF q` when `[NeZero q]`. -/
theorem isUnfairDie_iff_ne_uniform {q : ℕ} [NeZero q] (p : PMF (Fin q)) :
    IsUnfairDie p ↔ p ≠ uniformDiePMF q := by
  rw [isUnfairDie_iff, ne_eq, PMF.ext_iff, not_forall]
  refine exists_congr fun j ↦ ?_
  have hunif : (uniformDiePMF q j).toReal = 1 / (q : ℝ) := toReal_uniformDiePMF q j
  constructor
  · intro hne heq
    apply hne
    rw [heq, hunif]
  · intro hne heq
    apply hne
    rw [← ENNReal.ofReal_toReal (p.apply_ne_top j),
      ← ENNReal.ofReal_toReal ((uniformDiePMF q).apply_ne_top j), heq, hunif]

/-- A `q`-sided die satisfies the standing non-degeneracy hypothesis (`p_j < 1` for all `j`). -/
def HasSubunitWeights {q : ℕ} (p : PMF (Fin q)) : Prop :=
  ∀ j : Fin q, (p j).toReal < 1

/-- Definitional expansion of `HasSubunitWeights`. -/
theorem hasSubunitWeights_def {q : ℕ} (p : PMF (Fin q)) :
    HasSubunitWeights p = ∀ j : Fin q, (p j).toReal < 1 :=
  (rfl)

/-- Characterization of `HasSubunitWeights`. -/
@[simp]
theorem hasSubunitWeights_iff {q : ℕ} (p : PMF (Fin q)) :
    HasSubunitWeights p ↔ ∀ j : Fin q, (p j).toReal < 1 :=
  Iff.rfl

/-- The uniform die on `q > 1` faces satisfies `HasSubunitWeights`. -/
theorem hasSubunitWeights_uniform {q : ℕ} (hq : 1 < q) :
    have : NeZero q := ⟨by omega⟩
    HasSubunitWeights (uniformDiePMF q) := by
  have : NeZero q := ⟨by omega⟩
  rw [hasSubunitWeights_iff]
  intro j
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [toReal_uniformDiePMF, div_lt_one (by positivity)]
  exact hq1

/-- Maximum face probability `p_max = max {p_0, ..., p_{q-1}}`. -/
noncomputable def pMax {q : ℕ} [NeZero q] (p : PMF (Fin q)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦ (p j).toReal

/-- Definitional expansion of `pMax`. -/
theorem pMax_def {q : ℕ} [NeZero q] (p : PMF (Fin q)) :
    pMax p = Finset.univ.sup' Finset.univ_nonempty fun j ↦ (p j).toReal :=
  (rfl)

/-- Every face probability is at most `pMax p`. -/
theorem le_pMax {q : ℕ} [NeZero q] (p : PMF (Fin q)) (j : Fin q) : (p j).toReal ≤ pMax p :=
  Finset.le_sup' (fun i ↦ (p i).toReal) (Finset.mem_univ j)

/-- `pMax p` is nonnegative. -/
theorem pMax_nonneg {q : ℕ} [NeZero q] (p : PMF (Fin q)) : 0 ≤ pMax p :=
  ENNReal.toReal_nonneg.trans (le_pMax p 0)

/-- `pMax p` is strictly positive whenever `0 < q`. -/
theorem pMax_pos {q : ℕ} [NeZero q] (p : PMF (Fin q)) : 0 < pMax p := by
  by_contra hle
  push Not at hle
  have hzero : ∀ j : Fin q, (p j).toReal = 0 := fun j ↦
    le_antisymm ((le_pMax p j).trans hle) ENNReal.toReal_nonneg
  have hsum : ∑ j : Fin q, (p j).toReal = 0 := Finset.sum_eq_zero fun j _ ↦ hzero j
  linarith [sum_toReal_pmf p]

/-- `pMax p` is at most `1`. -/
theorem pMax_le_one {q : ℕ} [NeZero q] (p : PMF (Fin q)) : pMax p ≤ 1 :=
  Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ toReal_pmf_le_one p j

/-- `pMax p < 1` if and only if `HasSubunitWeights p`. -/
theorem pMax_lt_one_iff {q : ℕ} [NeZero q] (p : PMF (Fin q)) :
    pMax p < 1 ↔ HasSubunitWeights p := by
  rw [pMax_def, Finset.sup'_lt_iff, hasSubunitWeights_iff]
  simp

/-- Product of probabilities `Π_n(v) = ∏ i, p (v i)` associated with a length-`n` tuple `v`. -/
noncomputable def tupleProd {q n : ℕ} (p : PMF (Fin q)) (v : Fin n → Fin q) : ℝ :=
  ∏ i : Fin n, (p (v i)).toReal

/-- Definitional expansion of `tupleProd`. -/
theorem tupleProd_def {q n : ℕ} (p : PMF (Fin q)) (v : Fin n → Fin q) :
    tupleProd p v = ∏ i : Fin n, (p (v i)).toReal :=
  (rfl)

/-- Every `tupleProd` is nonnegative. -/
theorem tupleProd_nonneg {q n : ℕ} (p : PMF (Fin q)) (v : Fin n → Fin q) :
    0 ≤ tupleProd p v :=
  Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Every `tupleProd` is at most `1`. -/
theorem tupleProd_le_one {q n : ℕ} (p : PMF (Fin q)) (v : Fin n → Fin q) :
    tupleProd p v ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ ENNReal.toReal_nonneg) fun i _ ↦ toReal_pmf_le_one p (v i)

/-- At `n = 0`, `tupleProd` equals `1`. -/
@[simp]
theorem tupleProd_zero {q : ℕ} (p : PMF (Fin q)) (v : Fin 0 → Fin q) : tupleProd p v = 1 := by
  simp [tupleProd_def]

/-- Splitting off the leading coordinate of `tupleProd` on `Fin (n + 1)`. -/
theorem tupleProd_succ_zero {q n : ℕ} (p : PMF (Fin q)) (v : Fin (n + 1) → Fin q) :
    tupleProd p v = (p (v 0)).toReal * tupleProd p (fun i : Fin n ↦ v i.succ) := by
  rw [tupleProd_def, Fin.prod_univ_succ, tupleProd_def]

/-- Sum of `tupleProd p v` over all `v : Fin n → Fin q` equals `1`. -/
@[simp]
theorem sum_tupleProd {q n : ℕ} (p : PMF (Fin q)) :
    ∑ v : Fin n → Fin q, tupleProd p v = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprod :
        (∑ x : Fin q × (Fin n → Fin q), (p x.1).toReal * tupleProd p x.2) =
          ∑ a : Fin q, ∑ w : Fin n → Fin q, (p a).toReal * tupleProd p w :=
      Fintype.sum_prod_type (fun x : Fin q × (Fin n → Fin q) ↦ (p x.1).toReal * tupleProd p x.2)
    have heq :
        (∑ v : Fin (n + 1) → Fin q, tupleProd p v) =
          ∑ a : Fin q, ∑ w : Fin n → Fin q, (p a).toReal * tupleProd p w := by
      rw [← hprod]
      refine Fintype.sum_equiv (Fin.consEquiv fun _ ↦ Fin q).symm _
        (fun x : Fin q × (Fin n → Fin q) ↦ (p x.1).toReal * tupleProd p x.2) fun v ↦ ?_
      rw [tupleProd_succ_zero]
      rfl
    rw [heq]
    simp_rw [← Finset.mul_sum, ih, mul_one, sum_toReal_pmf]

end DieWeights

/-! ### Canonical Product Space, Induced Law, and CDF -/

section CanonicalDieModel

/-- Canonical product probability measure on `ℕ → Fin q` for i.i.d. rolls of a `q`-sided die. -/
noncomputable def dieSpaceMeasure {q : ℕ} (p : PMF (Fin q)) : Measure (ℕ → Fin q) :=
  Measure.infinitePi fun _ : ℕ ↦ p.toMeasure

/-- Definitional expansion of `dieSpaceMeasure`. -/
theorem dieSpaceMeasure_def {q : ℕ} (p : PMF (Fin q)) :
    dieSpaceMeasure p = Measure.infinitePi fun _ : ℕ ↦ p.toMeasure :=
  (rfl)

/-- `dieSpaceMeasure p` is a probability measure. -/
instance instIsProbabilityMeasureDieSpaceMeasure {q : ℕ} (p : PMF (Fin q)) :
    IsProbabilityMeasure (dieSpaceMeasure p) := by
  rw [dieSpaceMeasure_def]
  infer_instance

/-- Induced Borel probability measure `μ` of `X = Real.ofDigits x` on `ℝ`. -/
noncomputable def dieMeasure {q : ℕ} (p : PMF (Fin q)) : Measure ℝ :=
  (dieSpaceMeasure p).map (Real.ofDigits (b := q))

/-- Definitional expansion of `dieMeasure`. -/
theorem dieMeasure_def {q : ℕ} (p : PMF (Fin q)) :
    dieMeasure p = (dieSpaceMeasure p).map (Real.ofDigits (b := q)) :=
  (rfl)

/-- `Real.ofDigits` is measurable for the product σ-algebra on `ℕ → Fin q`. -/
@[fun_prop]
theorem measurable_ofDigits {q : ℕ} : Measurable (Real.ofDigits (b := q)) :=
  Real.continuous_ofDigits.measurable

/-- `dieMeasure p` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureDieMeasure {q : ℕ} (p : PMF (Fin q)) :
    IsProbabilityMeasure (dieMeasure p) := by
  rw [dieMeasure_def]
  infer_instance

/-- `dieMeasure p` is supported on `[0, 1]`. -/
@[simp]
theorem dieMeasure_Icc_zero_one {q : ℕ} (p : PMF (Fin q)) :
    dieMeasure p (Set.Icc 0 1) = 1 := by
  rw [dieMeasure_def, Measure.map_apply measurable_ofDigits measurableSet_Icc]
  have huniv :
      (Real.ofDigits (b := q)) ⁻¹' Set.Icc (0 : ℝ) 1 = (Set.univ : Set (ℕ → Fin q)) := by
    ext ω
    simp [Real.ofDigits_nonneg, Real.ofDigits_le_one]
  rw [huniv, measure_univ]

/-- Complement of `[0, 1]` has `dieMeasure p`-measure `0`. -/
@[simp]
theorem dieMeasure_compl_Icc_zero_one {q : ℕ} (p : PMF (Fin q)) :
    dieMeasure p (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [measure_compl measurableSet_Icc (measure_ne_top _ _), dieMeasure_Icc_zero_one, measure_univ,
    tsub_self]

/-- Cumulative distribution function `F(x) = P[X ≤ x]` of `X = ∑_{i=1}^∞ x_i q^{-i}`. -/
noncomputable def dieCdf {q : ℕ} (p : PMF (Fin q)) : ℝ → ℝ :=
  ProbabilityTheory.cdf (dieMeasure p)

/-- Definitional expansion of `dieCdf`. -/
theorem dieCdf_def {q : ℕ} (p : PMF (Fin q)) :
    dieCdf p = ProbabilityTheory.cdf (dieMeasure p) :=
  (rfl)

/-- Pointwise probability interpretation `F(x) = μ.real (-∞, x]`. -/
theorem dieCdf_eq_real {q : ℕ} (p : PMF (Fin q)) (x : ℝ) :
    dieCdf p x = (dieMeasure p).real (Set.Iic x) :=
  ProbabilityTheory.cdf_eq_real (dieMeasure p) x

/-- Pointwise sample-space interpretation `F(x) = P[ofDigits ω ≤ x]`. -/
theorem dieCdf_eq_prob_le {q : ℕ} (p : PMF (Fin q)) (x : ℝ) :
    dieCdf p x = (dieSpaceMeasure p).real {ω : ℕ → Fin q | Real.ofDigits ω ≤ x} := by
  rw [dieCdf_eq_real, dieMeasure_def, measureReal_def,
    Measure.map_apply measurable_ofDigits measurableSet_Iic]
  rfl

/-- `dieCdf p` satisfies `ProbabilityTheory.IsCdf`. -/
theorem isCdf_dieCdf {q : ℕ} (p : PMF (Fin q)) : ProbabilityTheory.IsCdf (dieCdf p) :=
  ProbabilityTheory.isCdf_cdf (dieMeasure p)

/-- `dieCdf p` takes values in `[0, 1]`. -/
theorem dieCdf_nonneg {q : ℕ} (p : PMF (Fin q)) (x : ℝ) : 0 ≤ dieCdf p x :=
  (isCdf_dieCdf p).nonneg x

/-- `dieCdf p` is bounded above by `1`. -/
theorem dieCdf_le_one {q : ℕ} (p : PMF (Fin q)) (x : ℝ) : dieCdf p x ≤ 1 :=
  (isCdf_dieCdf p).le_one x

/-- `dieCdf p` is monotone non-decreasing on `ℝ`. -/
theorem monotone_dieCdf {q : ℕ} (p : PMF (Fin q)) : Monotone (dieCdf p) :=
  (isCdf_dieCdf p).monotone

/-- `dieCdf p` is right-continuous at every real number. -/
theorem continuousWithinAt_Ici_dieCdf {q : ℕ} (p : PMF (Fin q)) (x : ℝ) :
    ContinuousWithinAt (dieCdf p) (Set.Ici x) x :=
  (isCdf_dieCdf p).continuousWithinAt_Ici x

/-- For `x < 0`, `dieCdf p x = 0`. -/
@[simp]
theorem dieCdf_of_lt_zero {q : ℕ} (p : PMF (Fin q)) {x : ℝ} (hx : x < 0) : dieCdf p x = 0 := by
  rw [dieCdf_eq_prob_le]
  have hempty : {ω : ℕ → Fin q | Real.ofDigits ω ≤ x} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact hx.trans_le (Real.ofDigits_nonneg ω)
  rw [hempty, measureReal_empty]

/-- For `1 ≤ x`, `dieCdf p x = 1`. -/
@[simp]
theorem dieCdf_of_one_le {q : ℕ} (p : PMF (Fin q)) {x : ℝ} (hx : 1 ≤ x) : dieCdf p x = 1 := by
  rw [dieCdf_eq_prob_le]
  have huniv : {ω : ℕ → Fin q | Real.ofDigits ω ≤ x} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact (Real.ofDigits_le_one ω).trans hx
  rw [huniv, probReal_univ]

/-- The Stieltjes measure of `dieCdf p` recovers `dieMeasure p`. -/
@[simp]
theorem measure_toStieltjesFunction_dieCdf {q : ℕ} (p : PMF (Fin q)) :
    (isCdf_dieCdf p).toStieltjesFunction.measure = dieMeasure p := by
  simpa [dieCdf_def, ProbabilityTheory.IsCdf.toStieltjesFunction_def] using
    ProbabilityTheory.measure_cdf (dieMeasure p)

/-- Half-open interval measure identity `μ (a, b] = F(b) - F(a)`. -/
theorem dieMeasure_Ioc {q : ℕ} (p : PMF (Fin q)) (a b : ℝ) :
    dieMeasure p (Set.Ioc a b) = ENNReal.ofReal (dieCdf p b - dieCdf p a) := by
  have h := (ProbabilityTheory.cdf (dieMeasure p)).measure_Ioc a b
  rw [ProbabilityTheory.measure_cdf] at h
  simpa [dieCdf_def] using h

/-- Singleton measure identity `μ {a} = F(a) - leftLim F a`. -/
theorem dieMeasure_singleton {q : ℕ} (p : PMF (Fin q)) (a : ℝ) :
    dieMeasure p {a} = ENNReal.ofReal (dieCdf p a - Function.leftLim (dieCdf p) a) := by
  have h := (ProbabilityTheory.cdf (dieMeasure p)).measure_singleton a
  rw [ProbabilityTheory.measure_cdf] at h
  simpa [dieCdf_def] using h

/-- Any i.i.d. sequence `x : ℕ → Ω → Fin q` with marginal `p.toMeasure` induces joint law
`dieSpaceMeasure p`. -/
theorem map_eval_eq_dieSpaceMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q : ℕ} (p : PMF (Fin q)) {x : ℕ → Ω → Fin q}
    (hx_meas : ∀ i, Measurable (x i)) (hx_indep : iIndepFun x P)
    (hx_law : ∀ i, P.map (x i) = p.toMeasure) :
    P.map (fun ω i ↦ x i ω) = dieSpaceMeasure p := by
  have hm : AEMeasurable (fun ω i ↦ x i ω) P :=
    (Measurable.of_eval hx_meas).aemeasurable
  have hlaw : ∀ i, HasLaw (x i) p.toMeasure P := fun i ↦ ⟨(hx_meas i).aemeasurable, hx_law i⟩
  exact ((iIndepFun_iff_hasLaw_Pi_infinitePi hlaw hm).mp hx_indep).map_eq

/-- Any i.i.d. sequence `x : ℕ → Ω → Fin q` with marginal `p.toMeasure` induces the same
distribution `dieMeasure p` for `ω ↦ Real.ofDigits (fun i ↦ x i ω)`. -/
theorem map_ofDigits_eq_dieMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q : ℕ} (p : PMF (Fin q)) {x : ℕ → Ω → Fin q}
    (hx_meas : ∀ i, Measurable (x i)) (hx_indep : iIndepFun x P)
    (hx_law : ∀ i, P.map (x i) = p.toMeasure) :
    P.map (fun ω ↦ Real.ofDigits (fun i ↦ x i ω)) = dieMeasure p := by
  have hm : Measurable (fun ω i ↦ x i ω) := Measurable.of_eval hx_meas
  change P.map (Real.ofDigits ∘ fun ω i ↦ x i ω) = _
  rw [← Measure.map_map measurable_ofDigits hm,
    map_eval_eq_dieSpaceMeasure p hx_meas hx_indep hx_law, dieMeasure_def]

/-- Consequently, the CDF of `ω ↦ Real.ofDigits (fun i ↦ x i ω)` equals `dieCdf p`. -/
theorem cdf_map_ofDigits_eq_dieCdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q : ℕ} (p : PMF (Fin q)) {x : ℕ → Ω → Fin q}
    (hx_meas : ∀ i, Measurable (x i)) (hx_indep : iIndepFun x P)
    (hx_law : ∀ i, P.map (x i) = p.toMeasure) :
    ProbabilityTheory.cdf (P.map (fun ω ↦ Real.ofDigits (fun i ↦ x i ω))) = dieCdf p := by
  rw [map_ofDigits_eq_dieMeasure p hx_meas hx_indep hx_law, dieCdf_def]

end CanonicalDieModel

/-! ### Prefix Cylinders, Non-Terminating Digits, and Disjoint Supports -/

section CylindersAndDigits

/-- Prefix cylinder in `ℕ → Fin q` fixing the first `n` coordinates to `w : Fin n → Fin q`. -/
def prefixCylinder {q n : ℕ} (w : Fin n → Fin q) : Set (ℕ → Fin q) :=
  {ω | ∀ i : Fin n, ω i = w i}

/-- Definitional expansion of `prefixCylinder`. -/
theorem prefixCylinder_def {q n : ℕ} (w : Fin n → Fin q) :
    prefixCylinder w = {ω | ∀ i : Fin n, ω i = w i} :=
  (rfl)

/-- Membership characterization for `prefixCylinder`. -/
@[simp]
theorem mem_prefixCylinder_iff {q n : ℕ} {w : Fin n → Fin q} {ω : ℕ → Fin q} :
    ω ∈ prefixCylinder w ↔ ∀ i : Fin n, ω i = w i :=
  Iff.rfl

/-- `prefixCylinder w` expressed as a finite `Set.pi`. -/
theorem prefixCylinder_eq_pi {q n : ℕ} (w : Fin n → Fin q) :
    prefixCylinder w =
      Set.pi (Finset.range n : Set ℕ) fun i ↦
        if h : i < n then {w ⟨i, h⟩} else Set.univ := by
  ext ω
  simp only [mem_prefixCylinder_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
  constructor
  · intro h i hi
    simpa [hi] using h ⟨i, hi⟩
  · intro h i
    simpa [i.isLt] using h i.1 i.isLt

/-- Every `prefixCylinder` is measurable in the product σ-algebra. -/
theorem measurableSet_prefixCylinder {q n : ℕ} (w : Fin n → Fin q) :
    MeasurableSet (prefixCylinder w) := by
  rw [prefixCylinder_eq_pi]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun i _ ↦ by split_ifs <;> simp

/-- Product measure of a `prefixCylinder` under `Measure.infinitePi μ`. -/
theorem infinitePi_prefixCylinder {q n : ℕ} (μ : ℕ → Measure (Fin q))
    [∀ i, IsProbabilityMeasure (μ i)] (w : Fin n → Fin q) :
    Measure.infinitePi μ (prefixCylinder w) = ∏ i : Fin n, μ i.1 {w i} := by
  rw [prefixCylinder_eq_pi, Measure.infinitePi_pi (μ := μ) (s := Finset.range n)
    (mt := fun i _ ↦ by split_ifs <;> simp)]
  rw [← Fin.prod_univ_eq_prod_range (fun i ↦ μ i (if h : i < n then {w ⟨i, h⟩} else Set.univ)) n]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [i.isLt]

/-- Measure of a `prefixCylinder` under `dieSpaceMeasure p`. -/
@[simp]
theorem dieSpaceMeasure_prefixCylinder {q n : ℕ} (p : PMF (Fin q)) (w : Fin n → Fin q) :
    dieSpaceMeasure p (prefixCylinder w) = ∏ i : Fin n, p (w i) := by
  rw [dieSpaceMeasure_def, infinitePi_prefixCylinder]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact PMF.toMeasure_apply_singleton p (w i) (measurableSet_singleton _)

/-- Real probability of a `prefixCylinder` equals `tupleProd p w`. -/
@[simp]
theorem dieSpaceMeasure_real_prefixCylinder {q n : ℕ} (p : PMF (Fin q)) (w : Fin n → Fin q) :
    (dieSpaceMeasure p).real (prefixCylinder w) = tupleProd p w := by
  rw [measureReal_def, dieSpaceMeasure_prefixCylinder, ENNReal.toReal_prod, tupleProd_def]

/-- Partial base-`q` sum of the first `n` digits equals `Fin.radixBlockToNat / q ^ n`. -/
theorem sum_ofDigitsTerm_eq_radixBlockToNat {q n : ℕ} (hq : 0 < q) (ω : ℕ → Fin q) :
    (∑ i ∈ Finset.range n, Real.ofDigitsTerm ω i) =
      (Fin.radixBlockToNat (fun i : Fin n ↦ ω i.1) : ℝ) / (q : ℝ) ^ n := by
  have hqR : (q : ℝ) ≠ 0 := by positivity
  rw [Fin.radixBlockToNat_def, Nat.cast_sum, Finset.sum_div, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Real.ofDigitsTerm, Nat.cast_mul, Nat.cast_pow]
  have hexp : n - 1 - (i : ℕ) + ((i : ℕ) + 1) = n := by omega
  have hpow : (q : ℝ) ^ n = (q : ℝ) ^ (n - 1 - (i : ℕ)) * (q : ℝ) ^ ((i : ℕ) + 1) := by
    rw [← pow_add, hexp]
  rw [hpow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hqR)]
  field_simp [hqR]

/-- Any sequence in `prefixCylinder w` maps under `Real.ofDigits` into the closed rank-`n`
base-`q` interval `[Fin.radixBlockToNat w / q ^ n, (Fin.radixBlockToNat w + 1) / q ^ n]`. -/
theorem ofDigits_mem_Icc_of_mem_prefixCylinder {q n : ℕ} (hq : 0 < q) (w : Fin n → Fin q)
    {ω : ℕ → Fin q} (hω : ω ∈ prefixCylinder w) :
    Real.ofDigits ω ∈
      Set.Icc ((Fin.radixBlockToNat w : ℝ) / (q : ℝ) ^ n)
        (((Fin.radixBlockToNat w : ℝ) + 1) / (q : ℝ) ^ n) := by
  have hprefix : (fun i : Fin n ↦ ω i.1) = w := funext fun i ↦ hω i
  have hsum :
      (∑ i ∈ Finset.range n, Real.ofDigitsTerm ω i) =
        (Fin.radixBlockToNat w : ℝ) / (q : ℝ) ^ n := by
    rw [sum_ofDigitsTerm_eq_radixBlockToNat hq ω, hprefix]
  refine ⟨?_, ?_⟩
  · rw [← hsum]
    exact Real.sum_ofDigitsTerm_le_ofDigits ω n
  · have hle := Real.ofDigits_le_sum_ofDigitsTerm_add ω n
    rw [hsum] at hle
    simpa [add_div, one_div] using hle

/-- Conversely, if `Real.ofDigits ω` lies strictly inside the open rank-`n` interval
`(k / q ^ n, (k + 1) / q ^ n)`, then `ω` belongs to the corresponding `prefixCylinder`. -/
theorem mem_prefixCylinder_of_ofDigits_mem_Ioo {q n : ℕ} [NeZero q] (_hq : 1 < q)
    (k : Fin (q ^ n)) {ω : ℕ → Fin q}
    (hmem : Real.ofDigits ω ∈
      Set.Ioo ((k : ℝ) / (q : ℝ) ^ n) (((k : ℝ) + 1) / (q : ℝ) ^ n)) :
    ω ∈ prefixCylinder ((Fin.radixBlockEquiv q n).symm k) := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  set w' : Fin n → Fin q := fun i : Fin n ↦ ω i.1
  set m : ℕ := Fin.radixBlockToNat w'
  have hω_mem := ofDigits_mem_Icc_of_mem_prefixCylinder hq0 w' (fun _ ↦ rfl)
  have hk_lt_m1 : (k : ℕ) < m + 1 := by
    have hlt : (k : ℝ) / (q : ℝ) ^ n < ((m : ℝ) + 1) / (q : ℝ) ^ n :=
      hmem.1.trans_le hω_mem.2
    rw [div_lt_div_iff_of_pos_right hqn_pos] at hlt
    exact_mod_cast hlt
  have hm_lt_k1 : m < (k : ℕ) + 1 := by
    have hlt : (m : ℝ) / (q : ℝ) ^ n < ((k : ℝ) + 1) / (q : ℝ) ^ n :=
      hω_mem.1.trans_lt hmem.2
    rw [div_lt_div_iff_of_pos_right hqn_pos] at hlt
    exact_mod_cast hlt
  have hmk : m = (k : ℕ) := by omega
  intro i
  have heqv : Fin.radixBlockEquiv q n w' = k := by
    ext
    simpa [Fin.val_radixBlockEquiv_apply] using hmk
  have hsymm := congrArg (fun u ↦ u i) ((Fin.radixBlockEquiv q n).symm_apply_apply w')
  rw [heqv] at hsymm
  exact hsymm.symm

/-- Number of occurrences of digit `j : Fin q` in the first `n` terms of `ω : ℕ → Fin q`. -/
def digitFreqCount {q : ℕ} (ω : ℕ → Fin q) (j : Fin q) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun i ↦ ω i = j).card

/-- Definitional expansion of `digitFreqCount`. -/
theorem digitFreqCount_def {q : ℕ} (ω : ℕ → Fin q) (j : Fin q) (n : ℕ) :
    digitFreqCount ω j n = ((Finset.range n).filter fun i ↦ ω i = j).card :=
  (rfl)

/-- At `n = 0`, `digitFreqCount` is `0`. -/
@[simp]
theorem digitFreqCount_zero {q : ℕ} (ω : ℕ → Fin q) (j : Fin q) :
    digitFreqCount ω j 0 = 0 := by
  simp [digitFreqCount_def]

/-- `digitFreqCount` as a real sum of indicators over `Finset.range n`. -/
theorem digitFreqCount_cast_eq_sum {q : ℕ} (ω : ℕ → Fin q) (j : Fin q) (n : ℕ) :
    (digitFreqCount ω j n : ℝ) = ∑ i ∈ Finset.range n, if ω i = j then (1 : ℝ) else 0 := by
  rw [digitFreqCount_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- Non-terminating base-`q` digit sequence of `x ∈ (0, 1]`. -/
noncomputable def nonTerminatingDigits (q : ℕ) [NeZero q] (x : ℝ) (i : ℕ) : Fin q :=
  let lastNonzero := fun m : ℕ ↦
    (Real.digits x q m : ℕ) ≠ 0 ∧ ∀ n > m, (Real.digits x q n : ℕ) = 0
  @ite _ (x = 1) (Classical.propDecidable _) ⟨q - 1, Nat.sub_one_lt (NeZero.ne q)⟩ <|
    @ite _ (∃ m, m > i ∧ lastNonzero m) (Classical.propDecidable _) (Real.digits x q i) <|
      @ite _ (lastNonzero i) (Classical.propDecidable _)
        ⟨(Real.digits x q i : ℕ) - 1, by have := (Real.digits x q i).isLt; omega⟩ <|
        @ite _ (∃ m, m < i ∧ lastNonzero m) (Classical.propDecidable _)
          ⟨q - 1, Nat.sub_one_lt (NeZero.ne q)⟩ (Real.digits x q i)

/-- Every coordinate map `x ↦ Real.digits x q i` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_digits_apply (q : ℕ) [NeZero q] (i : ℕ) :
    Measurable (fun x : ℝ ↦ Real.digits x q i) :=
  measurable_from_top.comp (measurable_id.mul_const _).nat_floor

/-- Every coordinate map `x ↦ nonTerminatingDigits q x i` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_nonTerminatingDigits_apply (q : ℕ) [NeZero q] (i : ℕ) :
    Measurable (fun x : ℝ ↦ nonTerminatingDigits q x i) := by
  classical
  let lastNonzero : ℕ → Set ℝ := fun m ↦
    {x | (Real.digits x q m : ℕ) ≠ 0} ∩
      ⋂ n : ℕ, ⋂ (_ : n > m), {x | (Real.digits x q n : ℕ) = 0}
  have hval : ∀ m, Measurable (fun x : ℝ ↦ (Real.digits x q m : ℕ)) := fun m ↦
    measurable_from_top.comp (measurable_digits_apply q m)
  have hlast : ∀ m, MeasurableSet (lastNonzero m) := fun m ↦ by
    refine MeasurableSet.inter ?_ ?_
    · exact (measurableSet_singleton (0 : ℕ)).compl.preimage (hval m)
    · refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
      exact (measurableSet_singleton (0 : ℕ)).preimage (hval n)
  have hgt_eq :
      {x : ℝ | ∃ m, m > i ∧ (Real.digits x q m : ℕ) ≠ 0 ∧
          ∀ n > m, (Real.digits x q n : ℕ) = 0} =
        ⋃ m, ⋃ (_ : m > i), lastNonzero m := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, lastNonzero]
    exact exists_congr fun m ↦ ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
  have hgt :
      MeasurableSet {x : ℝ | ∃ m, m > i ∧ (Real.digits x q m : ℕ) ≠ 0 ∧
        ∀ n > m, (Real.digits x q n : ℕ) = 0} := by
    rw [hgt_eq]
    exact MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦ hlast m
  have hlt_eq :
      {x : ℝ | ∃ m, m < i ∧ (Real.digits x q m : ℕ) ≠ 0 ∧
          ∀ n > m, (Real.digits x q n : ℕ) = 0} =
        ⋃ m, ⋃ (_ : m < i), lastNonzero m := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, lastNonzero]
    exact exists_congr fun m ↦ ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
  have hlt :
      MeasurableSet {x : ℝ | ∃ m, m < i ∧ (Real.digits x q m : ℕ) ≠ 0 ∧
        ∀ n > m, (Real.digits x q n : ℕ) = 0} := by
    rw [hlt_eq]
    exact MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦ hlast m
  have hlast_eq :
      {x : ℝ | (Real.digits x q i : ℕ) ≠ 0 ∧ ∀ n > i, (Real.digits x q n : ℕ) = 0} =
        lastNonzero i := by
    ext x
    simp [lastNonzero]
  have hcur_meas :
      MeasurableSet {x : ℝ | (Real.digits x q i : ℕ) ≠ 0 ∧
        ∀ n > i, (Real.digits x q n : ℕ) = 0} :=
    hlast_eq ▸ hlast i
  have hdec : Measurable (fun x : ℝ ↦
      (⟨(Real.digits x q i : ℕ) - 1,
        by have := (Real.digits x q i).isLt; omega⟩ : Fin q)) :=
    (measurable_from_top (f := fun d : Fin q ↦
      (⟨(d : ℕ) - 1, by have := d.isLt; omega⟩ : Fin q))).comp (measurable_digits_apply q i)
  unfold nonTerminatingDigits
  dsimp only
  refine Measurable.ite (measurableSet_singleton 1) measurable_const ?_
  refine Measurable.ite hgt (measurable_digits_apply q i) ?_
  refine Measurable.ite hcur_meas hdec ?_
  exact Measurable.ite hlt measurable_const (measurable_digits_apply q i)

/-- The sequence-valued map `nonTerminatingDigits q : ℝ → (ℕ → Fin q)` is Borel measurable. -/
@[fun_prop]
theorem measurable_nonTerminatingDigits (q : ℕ) [NeZero q] :
    Measurable (nonTerminatingDigits q) :=
  Measurable.of_eval (measurable_nonTerminatingDigits_apply q)

/-- On `x ∈ (0, 1]`, `nonTerminatingDigits q x` is non-terminating and evaluates to `x`. -/
theorem nonTerminatingDigits_spec {q : ℕ} [NeZero q] (hq : 1 < q) {x : ℝ}
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    Real.ofDigits (nonTerminatingDigits q x) = x ∧
      ¬ Real.IsTerminatingDigits (nonTerminatingDigits q x) := by
  classical
  have hlast_ne : q - 1 ≠ 0 := by omega
  by_cases h1 : x = 1
  · subst h1
    have heq : nonTerminatingDigits q 1 = fun _ ↦ ⟨q - 1, Nat.sub_one_lt (NeZero.ne q)⟩ := by
      ext i
      simp [nonTerminatingDigits]
    rw [heq]
    refine ⟨Real.ofDigits_const_last_eq_one' hq, ?_⟩
    rintro ⟨N, hN⟩
    exact hlast_ne (hN N le_rfl)
  · have hx_co : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx.1.le, lt_of_le_of_ne hx.2 h1⟩
    by_cases hterm : Real.IsTerminatingDigits (Real.digits x q)
    · obtain ⟨N, hN⟩ := hterm
      have hpos : ∃ n, (Real.digits x q n : ℕ) ≠ 0 := by
        by_contra hzero
        push Not at hzero
        have h0 : Real.ofDigits (Real.digits x q) = 0 := Real.ofDigits_eq_zero_iff.mpr hzero
        rw [Real.ofDigits_digits hq hx_co] at h0
        exact hx.1.ne' h0
      let S := (Finset.range N).filter fun n ↦ (Real.digits x q n : ℕ) ≠ 0
      have hS : S.Nonempty := by
        obtain ⟨n, hn⟩ := hpos
        refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hn⟩⟩
        by_contra hge
        exact hn (hN n (Nat.le_of_not_lt hge))
      let m := S.max' hS
      have hm_ne : (Real.digits x q m : ℕ) ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
      have hm_gt : ∀ n > m, (Real.digits x q n : ℕ) = 0 := by
        intro n hn
        by_contra hne
        by_cases hnN : n < N
        · exact absurd (Finset.le_max' S n (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnN, hne⟩))
            hn.not_ge
        · exact hne (hN n (Nat.le_of_not_lt hnN))
      have hm_uniq : ∀ k, ((Real.digits x q k : ℕ) ≠ 0 ∧ ∀ n > k, (Real.digits x q n : ℕ) = 0) →
          k = m := by
        rintro k ⟨hk_ne, hk_gt⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hkm | hmk
        · exact hm_ne (hk_gt m hkm)
        · exact hk_ne (hm_gt k hmk)
      have heq_i : ∀ i, nonTerminatingDigits q x i =
          if i < m then Real.digits x q i
          else if i = m then
            ⟨(Real.digits x q m : ℕ) - 1, by have := (Real.digits x q m).isLt; omega⟩
          else ⟨q - 1, Nat.sub_one_lt (NeZero.ne q)⟩ := by
        intro i
        dsimp only [nonTerminatingDigits]
        rw [ite_eq_right h1]
        by_cases him : i < m
        · have hex : ∃ k, k > i ∧ (Real.digits x q k : ℕ) ≠ 0 ∧
              ∀ n > k, (Real.digits x q n : ℕ) = 0 := ⟨m, him, hm_ne, hm_gt⟩
          rw [ite_eq_left hex, ite_eq_left him]
        · have hno_gt : ¬ ∃ k, k > i ∧ (Real.digits x q k : ℕ) ≠ 0 ∧
              ∀ n > k, (Real.digits x q n : ℕ) = 0 := by
            rintro ⟨k, hki, hk⟩
            rw [hm_uniq k hk] at hki
            exact him hki
          rw [ite_eq_right hno_gt, ite_eq_right him]
          by_cases hieq : i = m
          · subst hieq
            have hcur : (Real.digits x q m : ℕ) ≠ 0 ∧ ∀ n > m, (Real.digits x q n : ℕ) = 0 :=
              ⟨hm_ne, hm_gt⟩
            rw [ite_eq_left hcur, ite_eq_left rfl]
          · have hm_lt : m < i := lt_of_le_of_ne (not_lt.mp him) (Ne.symm hieq)
            have hnot_cur : ¬ ((Real.digits x q i : ℕ) ≠ 0 ∧
                ∀ n > i, (Real.digits x q n : ℕ) = 0) :=
              fun hk ↦ hieq (hm_uniq i hk)
            have hex_lt : ∃ k, k < i ∧ (Real.digits x q k : ℕ) ≠ 0 ∧
                ∀ n > k, (Real.digits x q n : ℕ) = 0 := ⟨m, hm_lt, hm_ne, hm_gt⟩
            rw [ite_eq_right hnot_cur, ite_eq_left hex_lt, ite_eq_right hieq]
      have hof : Real.ofDigits (nonTerminatingDigits q x) = Real.ofDigits (Real.digits x q) := by
        rw [Real.ofDigits_eq_ofDigits_iff hq]
        refine Or.inr ⟨m, ?_, Or.inl ⟨?_, ?_, hm_gt⟩⟩
        · intro i hi
          rw [heq_i i, ite_eq_left hi]
        · rw [heq_i m, ite_eq_right (lt_irrefl m), ite_eq_left rfl]
          change (Real.digits x q m : ℕ) = (Real.digits x q m : ℕ) - 1 + 1
          omega
        · intro i hi
          rw [heq_i i, ite_eq_right hi.not_gt, ite_eq_right hi.ne']
          change q - 1 + 1 = q
          omega
      rw [hof, Real.ofDigits_digits hq hx_co]
      refine ⟨rfl, ?_⟩
      rintro ⟨K, hK⟩
      have hgt := hK (max K (m + 1)) (le_max_left K (m + 1))
      have hm_lt : m < max K (m + 1) := lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right K (m + 1))
      rw [heq_i (max K (m + 1)), ite_eq_right hm_lt.not_gt, ite_eq_right hm_lt.ne'] at hgt
      exact hlast_ne hgt
    · have hno_last : ∀ m, ¬ ((Real.digits x q m : ℕ) ≠ 0 ∧
          ∀ n > m, (Real.digits x q n : ℕ) = 0) := by
        rintro m ⟨_, hm_gt⟩
        exact hterm ⟨m + 1, fun n hn ↦ hm_gt n hn⟩
      have heq : nonTerminatingDigits q x = Real.digits x q := by
        ext i
        dsimp only [nonTerminatingDigits]
        have c1 : ¬ ∃ m, m > i ∧ (Real.digits x q m : ℕ) ≠ 0 ∧
            ∀ n > m, (Real.digits x q n : ℕ) = 0 := by rintro ⟨m, _, hm⟩; exact hno_last m hm
        have c2 : ¬ ((Real.digits x q i : ℕ) ≠ 0 ∧
            ∀ n > i, (Real.digits x q n : ℕ) = 0) := hno_last i
        have c3 : ¬ ∃ m, m < i ∧ (Real.digits x q m : ℕ) ≠ 0 ∧
            ∀ n > m, (Real.digits x q n : ℕ) = 0 := by rintro ⟨m, _, hm⟩; exact hno_last m hm
        rw [ite_eq_right h1, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3]
      rw [heq]
      exact ⟨Real.ofDigits_digits hq hx_co, hterm⟩

/-- Any non-terminating expansion `a` of `x ∈ (0, 1]` equals `nonTerminatingDigits q x`. -/
theorem eq_nonTerminatingDigits_of_ofDigits_eq {q : ℕ} [NeZero q] (hq : 1 < q) {x : ℝ}
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) {a : ℕ → Fin q} (hof : Real.ofDigits a = x)
    (hnt : ¬ Real.IsTerminatingDigits a) :
    a = nonTerminatingDigits q x := by
  obtain ⟨hof', hnt'⟩ := nonTerminatingDigits_spec hq hx
  have heq := (Real.ofDigits_eq_ofDigits_iff hq).mp (hof.trans hof'.symm)
  rcases heq with rfl | ⟨n, _, ⟨_, _, h2⟩ | ⟨_, _, h2⟩⟩
  · rfl
  · exact False.elim (hnt' ⟨n + 1, fun i hi ↦ h2 i hi⟩)
  · exact False.elim (hnt ⟨n + 1, fun i hi ↦ h2 i hi⟩)

/-- Outside `q`-adic rationals and `{1}`, `nonTerminatingDigits q x` equals `Real.digits x q`. -/
theorem nonTerminatingDigits_eq_digits_of_not_qadic {q : ℕ} [NeZero q] (hq : 1 < q) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hnq : ¬ ∃ m N : ℕ, x = (m : ℝ) / (q : ℝ) ^ N) :
    nonTerminatingDigits q x = Real.digits x q := by
  classical
  have hnt : ¬ Real.IsTerminatingDigits (Real.digits x q) := by
    rwa [Real.isTerminatingDigits_digits_iff hq ⟨hx.1.le, hx.2⟩]
  have hno_last : ∀ m, ¬ ((Real.digits x q m : ℕ) ≠ 0 ∧
      ∀ n > m, (Real.digits x q n : ℕ) = 0) := by
    rintro m ⟨_, hm_gt⟩
    exact hnt ⟨m + 1, fun n hn ↦ hm_gt n hn⟩
  ext i
  dsimp only [nonTerminatingDigits]
  have c1 : ¬ ∃ m, m > i ∧ (Real.digits x q m : ℕ) ≠ 0 ∧
      ∀ n > m, (Real.digits x q n : ℕ) = 0 := by rintro ⟨m, _, hm⟩; exact hno_last m hm
  have c2 : ¬ ((Real.digits x q i : ℕ) ≠ 0 ∧
      ∀ n > i, (Real.digits x q n : ℕ) = 0) := hno_last i
  have c3 : ¬ ∃ m, m < i ∧ (Real.digits x q m : ℕ) ≠ 0 ∧
      ∀ n > m, (Real.digits x q n : ℕ) = 0 := by rintro ⟨m, _, hm⟩; exact hno_last m hm
  rw [ite_eq_right hx.2.ne, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3]

/-- Two measures `μ` and `ν` have *disjoint supports* on `[0, 1]` if there exist disjoint Borel
sets `Sμ` and `Sν` with `μ([0, 1] \ Sμ) = 0` and `ν([0, 1] \ Sν) = 0`. -/
def DisjointSupports (μ ν : Measure ℝ) : Prop :=
  ∃ Sμ Sν : Set ℝ, MeasurableSet Sμ ∧ MeasurableSet Sν ∧
    μ (Set.Icc 0 1 \ Sμ) = 0 ∧ ν (Set.Icc 0 1 \ Sν) = 0 ∧ Disjoint Sμ Sν

/-- Definitional expansion of `DisjointSupports`. -/
theorem disjointSupports_def (μ ν : Measure ℝ) :
    DisjointSupports μ ν =
      ∃ Sμ Sν : Set ℝ, MeasurableSet Sμ ∧ MeasurableSet Sν ∧
        μ (Set.Icc 0 1 \ Sμ) = 0 ∧ ν (Set.Icc 0 1 \ Sν) = 0 ∧ Disjoint Sμ Sν :=
  (rfl)

/-- Characterization of `DisjointSupports`. -/
@[simp]
theorem disjointSupports_iff (μ ν : Measure ℝ) :
    DisjointSupports μ ν ↔
      ∃ Sμ Sν : Set ℝ, MeasurableSet Sμ ∧ MeasurableSet Sν ∧
        μ (Set.Icc 0 1 \ Sμ) = 0 ∧ ν (Set.Icc 0 1 \ Sν) = 0 ∧ Disjoint Sμ Sν :=
  Iff.rfl

/-- `DisjointSupports μ ν` is equivalent to mutual singularity of the restrictions to `[0, 1]`. -/
theorem disjointSupports_iff_mutuallySingular_restrict (μ ν : Measure ℝ) :
    DisjointSupports μ ν ↔ μ.restrict (Set.Icc 0 1) ⟂ₘ ν.restrict (Set.Icc 0 1) := by
  constructor
  · rintro ⟨Sμ, Sν, hSμ, hSν, hμ, hν, hdisj⟩
    refine Measure.MutuallySingular.mk (s := Sμᶜ) (t := Sμ) ?_ ?_ (by simp)
    · rw [Measure.restrict_apply hSμ.compl]
      refine measure_mono_null ?_ hμ
      rintro x ⟨hx1, hx2⟩
      exact ⟨hx2, hx1⟩
    · rw [Measure.restrict_apply hSμ]
      refine measure_mono_null ?_ hν
      rintro x ⟨hx1, hx2⟩
      exact ⟨hx2, Set.disjoint_left.mp hdisj hx1⟩
  · intro h
    refine ⟨h.nullSetᶜ, h.nullSet, h.measurableSet_nullSet.compl, h.measurableSet_nullSet, ?_, ?_,
      disjoint_compl_left⟩
    · have h0 := h.measure_nullSet
      rw [Measure.restrict_apply h.measurableSet_nullSet] at h0
      refine measure_mono_null ?_ h0
      rintro x ⟨hx1, hx2⟩
      exact ⟨by simpa using hx2, hx1⟩
    · have h0 := h.measure_compl_nullSet
      rw [Measure.restrict_apply h.measurableSet_nullSet.compl] at h0
      refine measure_mono_null ?_ h0
      rintro x ⟨hx1, hx2⟩
      exact ⟨hx2, hx1⟩

end CylindersAndDigits

/-! ### Non-i.i.d. Coin Flip Model -/

section NonIidCoins

/-- Probability mass function on `Fin 2` assigning mass `clamp p0 0 1` to `0` (`tails`) and
`1 - clamp p0 0 1` to `1` (`heads`). -/
noncomputable def coinPMF (p0 : ℝ) : PMF (Fin 2) :=
  pmfOfWeights (fun b : Fin 2 ↦ if b = 0 then max 0 (min p0 1) else 1 - max 0 (min p0 1))
    (fun b ↦ by
      split_ifs
      · exact le_max_left _ _
      · exact sub_nonneg.mpr (max_le zero_le_one (min_le_right _ _)))
    (by simp [Fin.sum_univ_two])

/-- Definitional expansion of `coinPMF`. -/
theorem coinPMF_def (p0 : ℝ) :
    coinPMF p0 =
      pmfOfWeights (fun b : Fin 2 ↦ if b = 0 then max 0 (min p0 1) else 1 - max 0 (min p0 1))
        (fun b ↦ by
          split_ifs
          · exact le_max_left _ _
          · exact sub_nonneg.mpr (max_le zero_le_one (min_le_right _ _)))
        (by simp [Fin.sum_univ_two]) :=
  (rfl)

/-- Value of `coinPMF p0` at `0` when `p0 ∈ [0, 1]`. -/
@[simp]
theorem toReal_coinPMF_zero {p0 : ℝ} (h0 : 0 ≤ p0) (h1 : p0 ≤ 1) :
    (coinPMF p0 0).toReal = p0 := by
  rw [coinPMF_def, toReal_pmfOfWeights]
  simp [min_eq_left h1, max_eq_right h0]

/-- Value of `coinPMF p0` at `1` when `p0 ∈ [0, 1]`. -/
@[simp]
theorem toReal_coinPMF_one {p0 : ℝ} (h0 : 0 ≤ p0) (h1 : p0 ≤ 1) :
    (coinPMF p0 1).toReal = 1 - p0 := by
  rw [coinPMF_def, toReal_pmfOfWeights]
  simp [min_eq_left h1, max_eq_right h0]

/-- Canonical product probability measure on `ℕ → Fin 2` for independent coin flips with step-`i`
tails probability `p i`. -/
noncomputable def noniidCoinSpaceMeasure (p : ℕ → ℝ) : Measure (ℕ → Fin 2) :=
  Measure.infinitePi fun i ↦ (coinPMF (p i)).toMeasure

/-- Definitional expansion of `noniidCoinSpaceMeasure`. -/
theorem noniidCoinSpaceMeasure_def (p : ℕ → ℝ) :
    noniidCoinSpaceMeasure p = Measure.infinitePi fun i ↦ (coinPMF (p i)).toMeasure :=
  (rfl)

/-- `noniidCoinSpaceMeasure p` is a probability measure. -/
instance instIsProbabilityMeasureNoniidCoinSpaceMeasure (p : ℕ → ℝ) :
    IsProbabilityMeasure (noniidCoinSpaceMeasure p) := by
  rw [noniidCoinSpaceMeasure_def]
  infer_instance

/-- Measure of a `prefixCylinder` under `noniidCoinSpaceMeasure p`. -/
@[simp]
theorem noniidCoinSpaceMeasure_prefixCylinder (p : ℕ → ℝ) {n : ℕ} (w : Fin n → Fin 2) :
    noniidCoinSpaceMeasure p (prefixCylinder w) = ∏ i : Fin n, coinPMF (p i.1) (w i) := by
  rw [noniidCoinSpaceMeasure_def, infinitePi_prefixCylinder]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact PMF.toMeasure_apply_singleton (coinPMF (p i.1)) (w i) (measurableSet_singleton _)

/-- Induced Borel probability measure of `X = ∑_{i=1}^∞ x_i 2^{-i}` for non-i.i.d. coins. -/
noncomputable def noniidCoinMeasure (p : ℕ → ℝ) : Measure ℝ :=
  (noniidCoinSpaceMeasure p).map (Real.ofDigits (b := 2))

/-- Definitional expansion of `noniidCoinMeasure`. -/
theorem noniidCoinMeasure_def (p : ℕ → ℝ) :
    noniidCoinMeasure p = (noniidCoinSpaceMeasure p).map (Real.ofDigits (b := 2)) :=
  (rfl)

/-- `noniidCoinMeasure p` is a probability measure. -/
instance instIsProbabilityMeasureNoniidCoinMeasure (p : ℕ → ℝ) :
    IsProbabilityMeasure (noniidCoinMeasure p) := by
  rw [noniidCoinMeasure_def]
  infer_instance

/-- `noniidCoinMeasure p` is supported on `[0, 1]`. -/
@[simp]
theorem noniidCoinMeasure_Icc_zero_one (p : ℕ → ℝ) :
    noniidCoinMeasure p (Set.Icc 0 1) = 1 := by
  rw [noniidCoinMeasure_def, Measure.map_apply measurable_ofDigits measurableSet_Icc]
  have huniv :
      (Real.ofDigits (b := 2)) ⁻¹' Set.Icc (0 : ℝ) 1 = (Set.univ : Set (ℕ → Fin 2)) := by
    ext ω
    simp [Real.ofDigits_nonneg, Real.ofDigits_le_one]
  rw [huniv, measure_univ]

/-- Cumulative distribution function `F(x) = P[X ≤ x]` for non-i.i.d. coin flips. -/
noncomputable def noniidCoinCdf (p : ℕ → ℝ) : ℝ → ℝ :=
  ProbabilityTheory.cdf (noniidCoinMeasure p)

/-- Definitional expansion of `noniidCoinCdf`. -/
theorem noniidCoinCdf_def (p : ℕ → ℝ) :
    noniidCoinCdf p = ProbabilityTheory.cdf (noniidCoinMeasure p) :=
  (rfl)

/-- `noniidCoinCdf p` satisfies `ProbabilityTheory.IsCdf`. -/
theorem isCdf_noniidCoinCdf (p : ℕ → ℝ) : ProbabilityTheory.IsCdf (noniidCoinCdf p) :=
  ProbabilityTheory.isCdf_cdf (noniidCoinMeasure p)

/-- Half-open interval measure identity for `noniidCoinMeasure p`. -/
theorem noniidCoinMeasure_Ioc (p : ℕ → ℝ) (a b : ℝ) :
    noniidCoinMeasure p (Set.Ioc a b) = ENNReal.ofReal (noniidCoinCdf p b - noniidCoinCdf p a) := by
  have h := (ProbabilityTheory.cdf (noniidCoinMeasure p)).measure_Ioc a b
  rw [ProbabilityTheory.measure_cdf] at h
  simpa [noniidCoinCdf_def] using h

/-- Any independent sequence `x : ℕ → Ω → Fin 2` with `P.map (x i) = (coinPMF (p i)).toMeasure`
has induced `Real.ofDigits` distribution `noniidCoinMeasure p`. -/
theorem map_ofDigits_eq_noniidCoinMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (p : ℕ → ℝ) {x : ℕ → Ω → Fin 2}
    (hx_meas : ∀ i, Measurable (x i)) (hx_indep : iIndepFun x P)
    (hx_law : ∀ i, P.map (x i) = (coinPMF (p i)).toMeasure) :
    P.map (fun ω ↦ Real.ofDigits (fun i ↦ x i ω)) = noniidCoinMeasure p := by
  have hm : AEMeasurable (fun ω i ↦ x i ω) P :=
    (Measurable.of_eval hx_meas).aemeasurable
  have hlaw : ∀ i, HasLaw (x i) (coinPMF (p i)).toMeasure P := fun i ↦
    ⟨(hx_meas i).aemeasurable, hx_law i⟩
  have hpi : P.map (fun ω i ↦ x i ω) = noniidCoinSpaceMeasure p :=
    ((iIndepFun_iff_hasLaw_Pi_infinitePi hlaw hm).mp hx_indep).map_eq
  have hm' : Measurable (fun ω i ↦ x i ω) := Measurable.of_eval hx_meas
  change P.map (Real.ofDigits ∘ fun ω i ↦ x i ω) = _
  rw [← Measure.map_map measurable_ofDigits hm', hpi, noniidCoinMeasure_def]

end NonIidCoins

/-! ### Piecewise-Affine Recursion Operator on `C([0, 1], ℝ)` -/

section ComparisonOperator

/-- Closed subspace `{f ∈ C([0, 1], ℝ) | f 0 = 0 ∧ f 1 = 1}` on which the recursion operator
`T` is well-defined and continuous. -/
def boundaryUnitSet : Set C(I, ℝ) :=
  {f : C(I, ℝ) | f 0 = 0 ∧ f 1 = 1}

/-- Definitional expansion of `boundaryUnitSet`. -/
theorem boundaryUnitSet_def :
    boundaryUnitSet = {f : C(I, ℝ) | f 0 = 0 ∧ f 1 = 1} :=
  (rfl)

/-- Membership characterization for `boundaryUnitSet`. -/
@[simp]
theorem mem_boundaryUnitSet_iff {f : C(I, ℝ)} :
    f ∈ boundaryUnitSet ↔ f 0 = 0 ∧ f 1 = 1 :=
  Iff.rfl

/-- `boundaryUnitSet` is closed in `C(I, ℝ)`. -/
theorem isClosed_boundaryUnitSet : IsClosed boundaryUnitSet := by
  have h0 : Continuous fun f : C(I, ℝ) ↦ f 0 := continuous_eval_const (0 : I)
  have h1 : Continuous fun f : C(I, ℝ) ↦ f 1 := continuous_eval_const (1 : I)
  exact (isClosed_eq h0 continuous_const).inter (isClosed_eq h1 continuous_const)

/-- `boundaryUnitSet` is complete in `C(I, ℝ)`. -/
theorem isComplete_boundaryUnitSet : IsComplete boundaryUnitSet :=
  isClosed_boundaryUnitSet.isComplete

/-- The identity CDF `f₀(x) = x` on `[0, 1]`. -/
def unitIdentityMap : C(I, ℝ) where
  toFun x := (x : ℝ)
  continuous_toFun := continuous_subtype_val

/-- Evaluation of `unitIdentityMap`. -/
@[simp]
theorem unitIdentityMap_apply (x : I) : unitIdentityMap x = (x : ℝ) :=
  (rfl)

/-- `unitIdentityMap` lies in `boundaryUnitSet`. -/
theorem unitIdentityMap_mem_boundaryUnitSet : unitIdentityMap ∈ boundaryUnitSet := by
  rw [mem_boundaryUnitSet_iff, unitIdentityMap_apply, unitIdentityMap_apply,
    Set.Icc.coe_zero, Set.Icc.coe_one]
  exact ⟨rfl, rfl⟩

/-- Canonical extension of `f : I → ℝ` by `0` below `0` and `1` above `1`, used to evaluate
the recursion formula cleanly on `ℝ`. -/
noncomputable def unitExtend (f : I → ℝ) (x : ℝ) : ℝ :=
  Set.IccExtend zero_le_one f x

/-- Function-level definitional expansion of `unitExtend`. -/
theorem unitExtend_def (f : I → ℝ) :
    unitExtend f = Set.IccExtend zero_le_one f :=
  (rfl)

/-- Evaluation of `unitExtend` on `I`. -/
@[simp]
theorem unitExtend_coe (f : I → ℝ) (x : I) : unitExtend f x = f x :=
  Set.IccExtend_of_mem zero_le_one f x.2

/-- Piecewise operator `(T f)(x)` defined on `ℝ → ℝ` by splitting `[0, 1]` into rank-1
base-`q` subintervals. -/
noncomputable def dieOperatorFun {q : ℕ} (p : PMF (Fin q)) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < 0 then 0
  else if 1 ≤ x then 1
  else
    let k : ℕ := ⌊(q : ℝ) * x⌋₊
    (∑ j ∈ Finset.univ.filter fun j : Fin q ↦ j.1 < k, (p j).toReal) +
      if hk : k < q then (p ⟨k, hk⟩).toReal * f ((q : ℝ) * x - k) else 0

/-- Definitional expansion of `dieOperatorFun`. -/
theorem dieOperatorFun_def {q : ℕ} (p : PMF (Fin q)) (f : ℝ → ℝ) (x : ℝ) :
    dieOperatorFun p f x =
      if x < 0 then 0
      else if 1 ≤ x then 1
      else
        let k : ℕ := ⌊(q : ℝ) * x⌋₊
        (∑ j ∈ Finset.univ.filter fun j : Fin q ↦ j.1 < k, (p j).toReal) +
          if hk : k < q then (p ⟨k, hk⟩).toReal * f ((q : ℝ) * x - k) else 0 :=
  (rfl)

/-- For any `f : ℝ → ℝ` satisfying `f 0 = 0` and `f 1 = 1` and any `k : Fin q` (`0 < q`),
`dieOperatorFun p f` agrees on `[k / q, (k + 1) / q]` with the `k`-th affine piece
`(∑ j < k, p j) + p k * f (q * x - k)`. -/
theorem dieOperatorFun_eq_on_Icc {q : ℕ} (hq : 0 < q) (p : PMF (Fin q)) {f : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (k : Fin q) {x : ℝ}
    (hx : x ∈ Set.Icc ((k : ℝ) / q) (((k : ℝ) + 1) / q)) :
    dieOperatorFun p f x =
      (∑ j ∈ Finset.univ.filter (· < k), (p j).toReal) +
        (p k).toReal * f ((q : ℝ) * x - (k : ℝ)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hx0 : ¬ x < 0 := not_lt.mpr (le_trans (by positivity) hx.1)
  have hle_mul : (k : ℝ) ≤ (q : ℝ) * x := (div_le_iff₀' hqR).mp hx.1
  have hmul_le : (q : ℝ) * x ≤ (k : ℝ) + 1 := (le_div_iff₀' hqR).mp hx.2
  have hfilter_eq :
      (Finset.univ.filter fun j : Fin q ↦ j.1 < (k : ℕ)) = Finset.univ.filter (· < k) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Fin.lt_def.symm
  rcases eq_or_lt_of_le hmul_le with htop | hstrict
  · have hx_top : x = ((k : ℝ) + 1) / q := (eq_div_iff hqR.ne').mpr (by linarith)
    have hsub1 : (q : ℝ) * x - (k : ℝ) = 1 := by linarith
    rw [hsub1, hf1, mul_one]
    by_cases hkq : (k : ℕ) + 1 = q
    · have hx1 : x = 1 := by
        rw [hx_top, show ((k : ℝ) + 1) = ((q : ℕ) : ℝ) by exact_mod_cast hkq, div_self hqR.ne']
      rw [dieOperatorFun_def, ite_eq_right hx0, ite_eq_left hx1.ge]
      have hsplit : ∑ j : Fin q, (p j).toReal =
          (∑ j ∈ Finset.univ.filter (· < k), (p j).toReal) + (p k).toReal := by
        have hpart : (Finset.univ : Finset (Fin q)) =
            insert k (Finset.univ.filter (· < k)) := by
          ext j
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
          have hj : (j : ℕ) < q := j.isLt
          have : (j : ℕ) ≤ (k : ℕ) := by omega
          exact eq_or_lt_of_le (Fin.le_def.mpr this)
        have hnot : k ∉ Finset.univ.filter (· < k) := by simp
        conv_lhs => rw [hpart, Finset.sum_insert hnot, add_comm]
      rw [← hsplit, sum_toReal_pmf]
    · have hlt_q : (k : ℕ) + 1 < q := by have := k.isLt; omega
      have hx_lt1 : ¬ 1 ≤ x := by
        rw [not_le, hx_top, div_lt_one hqR]
        exact_mod_cast hlt_q
      have hfl : ⌊(q : ℝ) * x⌋₊ = (k : ℕ) + 1 := by
        rw [htop]
        exact_mod_cast Nat.floor_natCast ((k : ℕ) + 1)
      rw [dieOperatorFun_def, ite_eq_right hx0, ite_eq_right hx_lt1]
      dsimp only
      rw [hfl, dite_eq_left hlt_q, htop,
        show (k : ℝ) + 1 - (((k : ℕ) + 1 : ℕ) : ℝ) = 0 by push_cast; ring,
        hf0, mul_zero, add_zero]
      have hpart : (Finset.univ.filter fun j : Fin q ↦ j.1 < (k : ℕ) + 1) =
          insert k (Finset.univ.filter (· < k)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hj
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.lt_def.mpr h)
        · rintro (rfl | hj)
          · exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (Fin.lt_def.mp hj)
      have hnot : k ∉ Finset.univ.filter (· < k) := by simp
      rw [hpart, Finset.sum_insert hnot, add_comm]
  · have hx_lt1 : ¬ 1 ≤ x := by
      rw [not_le]
      have h1 : (q : ℝ) * x < (q : ℝ) :=
        hstrict.trans_le (by exact_mod_cast (show (k : ℕ) + 1 ≤ q by exact k.isLt))
      have hlt : x < (q : ℝ) / (q : ℝ) := (lt_div_iff₀' hqR).mpr h1
      rwa [div_self hqR.ne'] at hlt
    have hfl : ⌊(q : ℝ) * x⌋₊ = (k : ℕ) :=
      (Nat.floor_eq_iff (le_trans (by positivity) hle_mul)).mpr
        ⟨by exact_mod_cast hle_mul, by exact_mod_cast hstrict⟩
    rw [dieOperatorFun_def, ite_eq_right hx0, ite_eq_right hx_lt1]
    dsimp only
    rw [hfl, dite_eq_left k.isLt, hfilter_eq]

private lemma continuousOn_biUnion_finset_of_isClosed {ι α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (s : Finset ι) {f : α → β} {t : ι → Set α}
    (ht : ∀ i ∈ s, IsClosed (t i)) (hf : ∀ i ∈ s, ContinuousOn f (t i)) :
    ContinuousOn f (⋃ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_empty]
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    have ha_closed : IsClosed (t a) := ht a (Finset.mem_insert_self a s)
    have hs_closed : IsClosed (⋃ i ∈ s, t i) :=
      s.finite_toSet.isClosed_biUnion fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
    refine ContinuousOn.union_of_isClosed (hf a (Finset.mem_insert_self a s)) ?_ ha_closed
      hs_closed
    exact ih (fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuous operator `dieRecOp` on `C(I, ℝ)` sending `f ∈ boundaryUnitSet` to the
piecewise-affine recursion function `(T f)(x)` (and acting as identity off `boundaryUnitSet`). -/
noncomputable def dieRecOp {q : ℕ} (hq : 1 < q) (p : PMF (Fin q)) (f : C(I, ℝ)) : C(I, ℝ) :=
  @dite _ (f ∈ boundaryUnitSet) (Classical.propDecidable _) (fun hf ↦
    { toFun x := dieOperatorFun p (unitExtend f) x
      continuous_toFun := by
        have hq0 : 0 < q := by omega
        have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
        let g := fun x : ℝ ↦ dieOperatorFun p (unitExtend f) x
        have hcontOn : ContinuousOn g (Set.Icc 0 1) := by
          have hunion : Set.Icc (0 : ℝ) 1 =
              ⋃ k ∈ (Finset.univ : Finset (Fin q)),
                Set.Icc ((k : ℝ) / q) (((k : ℝ) + 1) / q) := by
            ext x
            have hbi : (x ∈ ⋃ k ∈ (Finset.univ : Finset (Fin q)),
                Set.Icc ((k : ℝ) / q) (((k : ℝ) + 1) / q)) ↔
                ∃ k : Fin q, (k : ℝ) / q ≤ x ∧ x ≤ ((k : ℝ) + 1) / q := by
              simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_Icc]
            rw [Set.mem_Icc, hbi]
            constructor
            · rintro ⟨hx0, hx1⟩
              rcases eq_or_lt_of_le hx1 with rfl | hlt1
              · refine ⟨⟨q - 1, Nat.sub_one_lt hq0.ne'⟩, ?_, ?_⟩
                · rw [Nat.cast_sub hq0, Nat.cast_one, div_le_one hqR]
                  linarith
                · rw [Nat.cast_sub hq0, Nat.cast_one, sub_add_cancel, div_self hqR.ne']
              · have hqx0 : 0 ≤ (q : ℝ) * x := mul_nonneg hqR.le hx0
                have hfl_lt : ⌊(q : ℝ) * x⌋₊ < q := by
                  rw [Nat.floor_lt hqx0]
                  calc
                    (q : ℝ) * x < (q : ℝ) * 1 := mul_lt_mul_of_pos_left hlt1 hqR
                    _ = (q : ℝ) := mul_one _
                refine ⟨⟨⌊(q : ℝ) * x⌋₊, hfl_lt⟩, ?_, ?_⟩
                · rw [div_le_iff₀' hqR]
                  exact Nat.floor_le hqx0
                · rw [le_div_iff₀' hqR]
                  exact (Nat.lt_floor_add_one ((q : ℝ) * x)).le
            · rintro ⟨k, hk1, hk2⟩
              exact ⟨le_trans (by positivity) hk1, hk2.trans (by
                rw [div_le_one hqR]
                exact_mod_cast (show (k : ℕ) + 1 ≤ q by exact k.isLt))⟩
          rw [hunion]
          refine continuousOn_biUnion_finset_of_isClosed Finset.univ (fun _ _ ↦ isClosed_Icc)
            fun k _ ↦ ?_
          have hf0 : unitExtend f 0 = 0 := by
            change unitExtend f ((0 : I) : ℝ) = 0
            rw [unitExtend_coe, hf.1]
          have hf1 : unitExtend f 1 = 1 := by
            change unitExtend f ((1 : I) : ℝ) = 1
            rw [unitExtend_coe, hf.2]
          have hpiece : Set.EqOn g (fun x ↦
              (∑ j ∈ Finset.univ.filter (· < k), (p j).toReal) +
                (p k).toReal * unitExtend f ((q : ℝ) * x - k))
              (Set.Icc ((k : ℝ) / q) (((k : ℝ) + 1) / q)) := fun x hx ↦
            dieOperatorFun_eq_on_Icc hq0 p hf0 hf1 k hx
          refine ContinuousOn.congr ?_ hpiece
          have hf_cont : Continuous (unitExtend f) := by
            rw [unitExtend_def]
            exact continuous_IccExtend_iff.mpr f.continuous
          have haff : Continuous fun x : ℝ ↦
              (∑ j ∈ Finset.univ.filter (· < k), (p j).toReal) +
                (p k).toReal * unitExtend f ((q : ℝ) * x - k) :=
            continuous_const.add (continuous_const.mul
              (hf_cont.comp ((continuous_const.mul continuous_id).sub continuous_const)))
          exact haff.continuousOn
        exact hcontOn.domRestrict }) (fun _ ↦ f)

/-- On `boundaryUnitSet`, evaluating `dieRecOp hq p f x` agrees with `dieOperatorFun`. -/
@[simp]
theorem dieRecOp_apply_of_mem {q : ℕ} (hq : 1 < q) (p : PMF (Fin q)) {f : C(I, ℝ)}
    (hf : f ∈ boundaryUnitSet) (x : I) :
    dieRecOp hq p f x = dieOperatorFun p (unitExtend f) x := by
  classical
  unfold dieRecOp
  rw [dite_eq_left hf]
  rfl

/-- On `boundaryUnitSet` and `[k / q, (k + 1) / q]`, `dieRecOp hq p f` matches the affine piece
explicitly. -/
theorem dieRecOp_apply_on_Icc {q : ℕ} (hq : 1 < q) (p : PMF (Fin q)) {f : C(I, ℝ)}
    (hf : f ∈ boundaryUnitSet) (k : Fin q) {x : I}
    (hx : (x : ℝ) ∈ Set.Icc ((k : ℝ) / q) (((k : ℝ) + 1) / q)) :
    dieRecOp hq p f x =
      (∑ j ∈ Finset.univ.filter (· < k), (p j).toReal) +
        (p k).toReal * unitExtend f ((q : ℝ) * x - k) := by
  rw [dieRecOp_apply_of_mem hq p hf]
  have hf0 : unitExtend f 0 = 0 := by
    change unitExtend f ((0 : I) : ℝ) = 0
    rw [unitExtend_coe, hf.1]
  have hf1 : unitExtend f 1 = 1 := by
    change unitExtend f ((1 : I) : ℝ) = 1
    rw [unitExtend_coe, hf.2]
  exact dieOperatorFun_eq_on_Icc (by omega) p hf0 hf1 k hx

/-- `dieRecOp hq p` maps `boundaryUnitSet` into `boundaryUnitSet`. -/
theorem mapsTo_dieRecOp {q : ℕ} (hq : 1 < q) (p : PMF (Fin q)) :
    Set.MapsTo (dieRecOp hq p) boundaryUnitSet boundaryUnitSet := by
  intro f hf
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  let k0 : Fin q := ⟨0, hq0⟩
  let kLast : Fin q := ⟨q - 1, Nat.sub_one_lt hq0.ne'⟩
  refine ⟨?_, ?_⟩
  · have h0_mem : ((0 : I) : ℝ) ∈ Set.Icc ((k0 : ℝ) / q) (((k0 : ℝ) + 1) / q) := by
      simp [k0, Set.Icc.coe_zero]
    have h0 := dieRecOp_apply_on_Icc hq p hf k0 h0_mem
    have hlt0 : Finset.univ.filter (· < k0) = ∅ := by
      ext j
      simp [k0, Fin.lt_def]
    have hk0_val : ((k0 : Fin q) : ℝ) = 0 := by simp [k0]
    have h0' : unitExtend f ((q : ℝ) * ((0 : I) : ℝ) - (k0 : ℝ)) = f 0 := by
      rw [Set.Icc.coe_zero, mul_zero, hk0_val, sub_zero]
      change unitExtend f ((0 : I) : ℝ) = f 0
      rw [unitExtend_coe]
    rw [h0, hlt0, Finset.sum_empty, zero_add, h0', hf.1, mul_zero]
  · have h1_mem : ((1 : I) : ℝ) ∈ Set.Icc ((kLast : ℝ) / q) (((kLast : ℝ) + 1) / q) := by
      simp only [Set.Icc.coe_one, Set.mem_Icc, kLast, Nat.cast_sub hq0, Nat.cast_one]
      constructor
      · rw [div_le_one hqR]
        linarith
      · rw [sub_add_cancel, div_self hqR.ne']
    have h1 := dieRecOp_apply_on_Icc hq p hf kLast h1_mem
    have hsub1 : (q : ℝ) * ((1 : I) : ℝ) - (kLast : ℝ) = 1 := by
      simp only [Set.Icc.coe_one, mul_one, kLast, Nat.cast_sub hq0, Nat.cast_one]
      ring
    rw [h1, hsub1, show unitExtend f 1 = f 1 from unitExtend_coe f 1, hf.2, mul_one]
    have hpart :
        (Finset.univ : Finset (Fin q)) = insert kLast (Finset.univ.filter (· < kLast)) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      have hj : (j : ℕ) < q := j.isLt
      have : (j : ℕ) ≤ (kLast : ℕ) := by dsimp [kLast]; omega
      exact eq_or_lt_of_le (Fin.le_def.mpr this)
    have hnot : kLast ∉ Finset.univ.filter (· < kLast) := by simp
    have hsum_ins :
        (p kLast).toReal + ∑ j ∈ Finset.univ.filter (· < kLast), (p j).toReal =
          ∑ j ∈ insert kLast (Finset.univ.filter (· < kLast)), (p j).toReal :=
      (Finset.sum_insert (f := fun j : Fin q ↦ (p j).toReal) hnot).symm
    rw [add_comm, hsum_ins, ← hpart, sum_toReal_pmf]

end ComparisonOperator

end Papers.arxiv_2309_07366
