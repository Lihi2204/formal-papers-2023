module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanshen Xiao, Jun Wan, Srinivas Devadas,
   "Geometry of Sensitivity: Twice Sampling and Hybrid Clipping in Differential Privacy with
   Optimal Gaussian Noise and Application to Deep Learning", arXiv:2309.02672 (v2),
   https://arxiv.org/abs/2309.02672v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02672.Preliminaries

import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Hellinger
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Poisson Subsampling Weights, Finite-Mixture Convexity, and Reverse Subsampled Hellinger Bounds

This module establishes three measure-theoretic and analytic building blocks used in the
subsampling privacy amplification analysis of `arXiv:2309.02672v2` under standard Lean axioms:

1. **Poisson subset weights**: combinatorial identities for the independent inclusion weight
   $q^{|Y|}(1 - q)^{|D| - |Y|}$ over the powerset of a finite dataset `D : Finset X`, including
   powerset insertion splitting and normalization to $1$.
2. **Finite-mixture convexity of Hellinger integrals**: extension of two-point joint convexity
   of `InformationTheory.hellingerIntegral` ($\alpha > 1$) to arbitrary finite convex combinations
   of probability measures.
3. **Universal reverse subsampled mixture inequality**: for integer order $\alpha \ge 2$,
   sampling rate $q \in [0, 1]$, and arbitrary probability measures $P_0, P_1$, the reverse
   subsampled Hellinger integral $H_\alpha(P_0 \Vert (1 - q) P_0 + q P_1)$ is bounded by a
   universal convex combination of the two forward subsampled Hellinger integrals
   $H_\alpha((1 - q) P_0 + q P_1 \Vert P_0)$ and $H_\alpha((1 - q) P_1 + q P_0 \Vert P_1)$, and
   consequently by their maximum.

## Main declarations

* `Papers.arxiv_2309_02672.poissonSubsetWeight`,
  `Papers.arxiv_2309_02672.sum_powerset_insert`,
  `Papers.arxiv_2309_02672.poissonSubsetWeight_insert_of_subset`,
  `Papers.arxiv_2309_02672.poissonSubsetWeight_insert_insert_of_subset`,
  `Papers.arxiv_2309_02672.sum_poissonSubsetWeight_powerset`
* `Papers.arxiv_2309_02672.isProbabilityMeasure_finset_sum`,
  `Papers.arxiv_2309_02672.hellingerIntegral_finset_sum_le`
* `Papers.arxiv_2309_02672.reverseSubsampledWeight`,
  `Papers.arxiv_2309_02672.hellingerIntegral_reverse_subsampled_le`,
  `Papers.arxiv_2309_02672.hellingerIntegral_reverse_subsampled_le_max`

## Formalization Notes

None.
-/

public section

open MeasureTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2309_02672

/-! ### 1. Poisson subset weights on finite datasets -/

section PoissonSubsetWeights

/-- The Poisson subsampling weight $q^{|Y|} (1 - q)^{|D| - |Y|}$ of a subset `Y` of a finite
dataset `D` under independent inclusion probability `q`. -/
noncomputable def poissonSubsetWeight {X : Type*} (q : ℝ) (D Y : Finset X) : ℝ :=
  q ^ Y.card * (1 - q) ^ (D.card - Y.card)

/-- Definitional unfolding of `poissonSubsetWeight`. -/
theorem poissonSubsetWeight_def {X : Type*} (q : ℝ) (D Y : Finset X) :
    poissonSubsetWeight q D Y = q ^ Y.card * (1 - q) ^ (D.card - Y.card) := by rfl

/-- Nonnegativity of `poissonSubsetWeight` for $q \in [0, 1]$. -/
theorem poissonSubsetWeight_nonneg {X : Type*} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (D Y : Finset X) : 0 ≤ poissonSubsetWeight q D Y := by
  rw [poissonSubsetWeight_def]
  exact mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (sub_nonneg.mpr hq1) _)

/-- Splitting a sum over the powerset of `insert x D` (with `x ∉ D`) into subsets excluding `x`
and subsets containing `x`. -/
theorem sum_powerset_insert {X E : Type*} [DecidableEq X] [AddCommMonoid E]
    {D : Finset X} {x : X} (hx : x ∉ D) (f : Finset X → E) :
    ∑ Y ∈ (insert x D).powerset, f Y = ∑ Y ∈ D.powerset, (f Y + f (insert x Y)) := by
  have hdisj : Disjoint D.powerset (D.powerset.image (insert x)) := by
    rw [Finset.disjoint_left]
    intro Y hYD hYimg
    rw [Finset.mem_powerset] at hYD
    rw [Finset.mem_image] at hYimg
    rcases hYimg with ⟨Z, _, rfl⟩
    exact hx (hYD (Finset.mem_insert_self x Z))
  have hinj : Set.InjOn (insert x) (D.powerset : Set (Finset X)) := by
    intro Y₁ hY₁ Y₂ hY₂ heq
    rw [Finset.mem_coe, Finset.mem_powerset] at hY₁ hY₂
    have hx₁ : x ∉ Y₁ := fun h ↦ hx (hY₁ h)
    have hx₂ : x ∉ Y₂ := fun h ↦ hx (hY₂ h)
    have herase := congrArg (fun s ↦ s.erase x) heq
    simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using herase
  rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj,
    Finset.sum_add_distrib]

/-- Inserting an element `x ∉ D` scales the Poisson weight of any subset `Y ⊆ D` by $1 - q$. -/
theorem poissonSubsetWeight_insert_of_subset {X : Type*} [DecidableEq X] (q : ℝ)
    {D Y : Finset X} {x : X} (hx : x ∉ D) (hYD : Y ⊆ D) :
    poissonSubsetWeight q (insert x D) Y = (1 - q) * poissonSubsetWeight q D Y := by
  rw [poissonSubsetWeight_def, poissonSubsetWeight_def, Finset.card_insert_of_notMem hx,
    Nat.sub_add_comm (Finset.card_le_card hYD), pow_succ]
  ring

/-- Inserting an element `x ∉ D` into both `D` and `Y ⊆ D` scales the Poisson weight by $q$. -/
theorem poissonSubsetWeight_insert_insert_of_subset {X : Type*} [DecidableEq X] (q : ℝ)
    {D Y : Finset X} {x : X} (hx : x ∉ D) (hYD : Y ⊆ D) :
    poissonSubsetWeight q (insert x D) (insert x Y) = q * poissonSubsetWeight q D Y := by
  have hxY : x ∉ Y := fun h ↦ hx (hYD h)
  rw [poissonSubsetWeight_def, poissonSubsetWeight_def, Finset.card_insert_of_notMem hx,
    Finset.card_insert_of_notMem hxY, Nat.add_sub_add_right, pow_succ]
  ring

/-- The Poisson subset weights over all subsets of a finite dataset `D` sum to $1$. -/
@[simp]
theorem sum_poissonSubsetWeight_powerset {X : Type*} (q : ℝ) (D : Finset X) :
    ∑ Y ∈ D.powerset, poissonSubsetWeight q D Y = 1 := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [poissonSubsetWeight_def]
  | @insert x D hx ih =>
    rw [sum_powerset_insert hx]
    have hcongr : ∑ Y ∈ D.powerset,
        (poissonSubsetWeight q (insert x D) Y +
          poissonSubsetWeight q (insert x D) (insert x Y)) =
        ∑ Y ∈ D.powerset, poissonSubsetWeight q D Y := by
      refine Finset.sum_congr rfl fun Y hY ↦ ?_
      rw [Finset.mem_powerset] at hY
      rw [poissonSubsetWeight_insert_of_subset q hx hY,
        poissonSubsetWeight_insert_insert_of_subset q hx hY]
      ring
    rw [hcongr, ih]

end PoissonSubsetWeights

/-! ### 2. Finite-mixture convexity of supercritical Hellinger integrals -/

section FiniteMixtureConvexity

/-- A finite convex combination of probability measures is a probability measure. -/
theorem isProbabilityMeasure_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] :
    IsProbabilityMeasure (∑ i ∈ s, ENNReal.ofReal (w i) • μ i) := by
  refine ⟨?_⟩
  rw [sum_apply]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg hw, hw_sum, ENNReal.ofReal_one]

/-- **Finite-mixture joint convexity of supercritical Hellinger integrals ($\alpha > 1$)**: for
any finite nonempty convex combination of probability measures $\sum_{i \in s} w_i \mu_i$ and
$\sum_{i \in s} w_i \nu_i$,
$H_\alpha(\sum_{i \in s} w_i \mu_i \Vert \sum_{i \in s} w_i \nu_i) \le
\sum_{i \in s} w_i H_\alpha(\mu_i \Vert \nu_i)$. -/
theorem hellingerIntegral_finset_sum_le {Ω ι : Type*} [MeasurableSpace Ω] {α : ℝ} (hα : 1 < α)
    (s : Finset ι) (hs : s.Nonempty) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hw_sum : ∑ i ∈ s, w i = 1) (μ ν : ι → Measure Ω)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    InformationTheory.hellingerIntegral α
        (∑ i ∈ s, ENNReal.ofReal (w i) • μ i)
        (∑ i ∈ s, ENNReal.ofReal (w i) • ν i) ≤
      ∑ i ∈ s, ENNReal.ofReal (w i) * InformationTheory.hellingerIntegral α (μ i) (ν i) := by
  induction s using Finset.cons_induction generalizing w with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | cons a s ha ih =>
    simp only [Finset.sum_cons] at hw_sum ⊢
    have hwa0 : 0 ≤ w a := hw a (Finset.mem_cons_self a s)
    have hws : ∀ i ∈ s, 0 ≤ w i := fun i hi ↦ hw i (Finset.mem_cons_of_mem hi)
    have hsum_s_nonneg : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg hws
    have hwa1 : w a ≤ 1 := by linarith
    rcases hwa1.eq_or_lt with hwa_eq | hwa_lt
    · have hsum_s_zero : ∑ i ∈ s, w i = 0 := by linarith
      have hwi_zero : ∀ i ∈ s, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hws).mp hsum_s_zero
      have hμ_zero : ∑ i ∈ s, ENNReal.ofReal (w i) • μ i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hwi_zero i hi]
      have hν_zero : ∑ i ∈ s, ENNReal.ofReal (w i) • ν i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hwi_zero i hi]
      have hH_zero : ∑ i ∈ s, ENNReal.ofReal (w i) *
          InformationTheory.hellingerIntegral α (μ i) (ν i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hwi_zero i hi]
      rw [hwa_eq, ENNReal.ofReal_one, one_smul, one_smul, one_mul, hμ_zero, hν_zero, hH_zero,
        add_zero, add_zero, add_zero]
    · set r : ℝ := 1 - w a
      have hr : 0 < r := sub_pos.mpr hwa_lt
      have hsum_s_eq : ∑ i ∈ s, w i = r := by linarith
      have hs_ne : s.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [h, Finset.sum_empty] at hsum_s_eq
        linarith
      let w' : ι → ℝ := fun i ↦ r⁻¹ * w i
      have hw' : ∀ i ∈ s, 0 ≤ w' i := fun i hi ↦ mul_nonneg (inv_nonneg.mpr hr.le) (hws i hi)
      have hw'_sum : ∑ i ∈ s, w' i = 1 := by
        simp only [w', ← Finset.mul_sum, hsum_s_eq, inv_mul_cancel₀ hr.ne']
      have hmul_w' : ∀ i ∈ s, ENNReal.ofReal r * ENNReal.ofReal (w' i) = ENNReal.ofReal (w i) :=
        fun i hi ↦ by
          rw [← ENNReal.ofReal_mul hr.le]
          dsimp only [w']
          rw [mul_inv_cancel_left₀ hr.ne']
      let P : Measure Ω := ∑ i ∈ s, ENNReal.ofReal (w' i) • μ i
      let Q : Measure Ω := ∑ i ∈ s, ENNReal.ofReal (w' i) • ν i
      have : IsProbabilityMeasure P := isProbabilityMeasure_finset_sum s w' hw' hw'_sum μ
      have : IsProbabilityMeasure Q := isProbabilityMeasure_finset_sum s w' hw' hw'_sum ν
      have hP : ∑ i ∈ s, ENNReal.ofReal (w i) • μ i = ENNReal.ofReal r • P := by
        dsimp only [P]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [smul_smul, hmul_w' i hi]
      have hQ : ∑ i ∈ s, ENNReal.ofReal (w i) • ν i = ENNReal.ofReal r • Q := by
        dsimp only [Q]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [smul_smul, hmul_w' i hi]
      rw [hP, hQ]
      have hstep := InformationTheory.hellingerIntegral_smul_add_smul_le
        (P₁ := μ a) (P₂ := P) (Q₁ := ν a) (Q₂ := Q) hwa0 hr.le (add_sub_cancel (w a) 1) hα
      refine hstep.trans ?_
      have hih := ih hs_ne w' hw' hw'_sum
      refine add_le_add le_rfl ?_
      calc ENNReal.ofReal r * InformationTheory.hellingerIntegral α P Q
          ≤ ENNReal.ofReal r *
              ∑ i ∈ s, ENNReal.ofReal (w' i) *
                InformationTheory.hellingerIntegral α (μ i) (ν i) :=
            mul_le_mul_right hih _
        _ = ∑ i ∈ s, ENNReal.ofReal (w i) *
              InformationTheory.hellingerIntegral α (μ i) (ν i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [← mul_assoc, hmul_w' i hi]

end FiniteMixtureConvexity

/-! ### 3. Universal reverse subsampled mixture inequality -/

section ReverseSubsampledMixture

/-- The universal convex-combination weight $\lambda(\alpha, q) =
\frac{(2\alpha - 1) q}{(2\alpha - 4) q + 3}$ appearing in the reverse subsampled Hellinger
inequality for integer order $\alpha \ge 2$ and subsampling rate $q \in [0, 1]$. -/
noncomputable def reverseSubsampledWeight (α : ℕ) (q : ℝ) : ℝ :=
  ((2 * (α : ℝ) - 1) * q) / ((2 * (α : ℝ) - 4) * q + 3)

/-- Definitional unfolding of `reverseSubsampledWeight`. -/
theorem reverseSubsampledWeight_def (α : ℕ) (q : ℝ) :
    reverseSubsampledWeight α q =
      ((2 * (α : ℝ) - 1) * q) / ((2 * (α : ℝ) - 4) * q + 3) := by rfl

private lemma reverseSubsampledWeight_denom_pos {α : ℕ} (hα : 2 ≤ α) {q : ℝ} (hq0 : 0 ≤ q) :
    0 < (2 * (α : ℝ) - 4) * q + 3 := by
  have ha : (2 : ℝ) ≤ (α : ℝ) := Nat.ofNat_le_cast.mpr hα
  have h1 : 0 ≤ (2 * (α : ℝ) - 4) * q := mul_nonneg (by linarith) hq0
  linarith

/-- Nonnegativity of `reverseSubsampledWeight` for $\alpha \ge 2$ and $q \ge 0$. -/
theorem reverseSubsampledWeight_nonneg {α : ℕ} (hα : 2 ≤ α) {q : ℝ} (hq0 : 0 ≤ q) :
    0 ≤ reverseSubsampledWeight α q := by
  rw [reverseSubsampledWeight_def]
  have ha : (2 : ℝ) ≤ (α : ℝ) := Nat.ofNat_le_cast.mpr hα
  exact div_nonneg (mul_nonneg (by linarith) hq0) (reverseSubsampledWeight_denom_pos hα hq0).le

/-- Explicit formula for $1 - \lambda(\alpha, q)$ when $\alpha \ge 2$ and $q \ge 0$. -/
theorem one_sub_reverseSubsampledWeight {α : ℕ} (hα : 2 ≤ α) {q : ℝ} (hq0 : 0 ≤ q) :
    1 - reverseSubsampledWeight α q = (3 * (1 - q)) / ((2 * (α : ℝ) - 4) * q + 3) := by
  rw [reverseSubsampledWeight_def]
  have hden := (reverseSubsampledWeight_denom_pos hα hq0).ne'
  apply mul_right_cancel₀ hden
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden]
  ring

/-- Upper bound $\lambda(\alpha, q) \le 1$ for $\alpha \ge 2$ and $q \in [0, 1]$. -/
theorem reverseSubsampledWeight_le_one {α : ℕ} (hα : 2 ≤ α) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    reverseSubsampledWeight α q ≤ 1 := by
  have hsub : 0 ≤ 1 - reverseSubsampledWeight α q := by
    rw [one_sub_reverseSubsampledWeight hα hq0]
    exact div_nonneg (by linarith) (reverseSubsampledWeight_denom_pos hα hq0).le
  linarith

private lemma scalar_reverse_log_nonneg {α : ℕ} (hα : 2 ≤ α) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {t : ℝ} (ht : 0 < t) :
    0 ≤ (1 - reverseSubsampledWeight α q) * (((α : ℝ) - 2) * Real.log (1 - q + q * t)) +
      reverseSubsampledWeight α q *
        (-(((α : ℝ) + 1) * Real.log t) + ((α : ℝ) - 2) * Real.log ((1 - q) * t + q)) +
      ((α : ℝ) + 1) * Real.log (1 - q + q * t) := by
  set a : ℝ := (α : ℝ)
  set lam : ℝ := reverseSubsampledWeight α q
  have ha : (2 : ℝ) ≤ a := Nat.ofNat_le_cast.mpr hα
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hden : 0 < (2 * a - 4) * q + 3 := reverseSubsampledWeight_denom_pos hα hq0.le
  have hlam_pos : 0 < lam := by
    dsimp only [lam]
    rw [reverseSubsampledWeight_def]
    exact div_pos (mul_pos (by linarith) hq0) hden
  have hcoeff : ((1 - lam) * (a - 2) + (a + 1)) * q = lam * ((a - 2) * q + 3) := by
    dsimp only [lam, a]
    rw [one_sub_reverseSubsampledWeight hα hq0.le, reverseSubsampledWeight_def]
    set d : ℝ := (2 * (α : ℝ) - 4) * q + 3
    have hd : d ≠ 0 := hden.ne'
    apply mul_right_cancel₀ hd
    calc ((3 * (1 - q)) / d * ((α : ℝ) - 2) + ((α : ℝ) + 1)) * q * d
        = ((3 * (1 - q)) / d * d) * (((α : ℝ) - 2) * q) + ((α : ℝ) + 1) * q * d := by ring
      _ = (3 * (1 - q)) * (((α : ℝ) - 2) * q) + ((α : ℝ) + 1) * q * d := by
          rw [div_mul_cancel₀ _ hd]
      _ = ((2 * (α : ℝ) - 1) * q) * (((α : ℝ) - 2) * q + 3) := by dsimp only [d]; ring
      _ = (((2 * (α : ℝ) - 1) * q) / d * d) * (((α : ℝ) - 2) * q + 3) := by
          rw [div_mul_cancel₀ _ hd]
      _ = ((2 * (α : ℝ) - 1) * q) / d * (((α : ℝ) - 2) * q + 3) * d := by ring
  let h : ℝ → ℝ := fun x ↦
    (1 - lam) * ((a - 2) * Real.log (1 - q + q * x)) +
      lam * (-((a + 1) * Real.log x) + (a - 2) * Real.log ((1 - q) * x + q)) +
      (a + 1) * Real.log (1 - q + q * x)
  let h' : ℝ → ℝ := fun x ↦
    lam * (x - 1) * (1 - q) * (((a - 5) * q + 3) * x + (a + 1) * q) /
      ((1 - q + q * x) * ((1 - q) * x + q) * x)
  have hh_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt h (h' x) x := by
    intro x hx
    have hx_pos : 0 < x := hx
    have hu_pos : 0 < 1 - q + q * x := by nlinarith
    have hv_pos : 0 < (1 - q) * x + q := by nlinarith
    have hu : HasDerivAt (fun y ↦ 1 - q + q * y) q x := by
      simpa using ((hasDerivAt_id x).const_mul q).const_add (1 - q)
    have hv : HasDerivAt (fun y ↦ (1 - q) * y + q) (1 - q) x := by
      simpa using ((hasDerivAt_id x).const_mul (1 - q)).add_const q
    have hlog_u : HasDerivAt (fun y ↦ Real.log (1 - q + q * y)) (q / (1 - q + q * x)) x :=
      hu.log hu_pos.ne'
    have hlog_v : HasDerivAt (fun y ↦ Real.log ((1 - q) * y + q))
        ((1 - q) / ((1 - q) * x + q)) x :=
      hv.log hv_pos.ne'
    have hlog_x : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx_pos.ne'
    have h1 := ((hlog_u.const_mul (a - 2)).const_mul (1 - lam)).add
      ((((hlog_x.const_mul (a + 1)).neg).add (hlog_v.const_mul (a - 2))).const_mul lam)
    have h2 := h1.add (hlog_u.const_mul (a + 1))
    refine h2.congr_deriv ?_
    dsimp only [h']
    have heq : (1 - lam) * ((a - 2) * (q / (1 - q + q * x))) +
        lam * (-((a + 1) * x⁻¹) + (a - 2) * ((1 - q) / ((1 - q) * x + q))) +
        (a + 1) * (q / (1 - q + q * x)) =
      (((1 - lam) * (a - 2) + (a + 1)) * q) / (1 - q + q * x) +
        lam * (a - 2) * (1 - q) / ((1 - q) * x + q) - lam * (a + 1) / x := by
      field_simp [hu_pos.ne', hv_pos.ne', hx_pos.ne']
      ring
    rw [heq, hcoeff]
    field_simp [hu_pos.ne', hv_pos.ne', hx_pos.ne']
    ring
  have hh_cont : ContinuousOn h (Ioi 0) :=
    fun x hx ↦ (hh_deriv x hx).continuousAt.continuousWithinAt
  have hfac_pos : ∀ x : ℝ, 0 < x → 0 < ((a - 5) * q + 3) * x + (a + 1) * q := by
    intro x hx
    have hc1 : 0 ≤ (a - 5) * q + 3 := by nlinarith
    have hc2 : 0 < (a + 1) * q := mul_pos (by linarith) hq0
    nlinarith
  have hh_one : h 1 = 0 := by
    dsimp only [h]
    have h1 : 1 - q + q * 1 = 1 := by ring
    have h2 : (1 - q) * 1 + q = 1 := by ring
    rw [h1, h2, Real.log_one]
    ring
  change 0 ≤ h t
  rw [← hh_one]
  rcases le_total t 1 with ht1 | h1t
  · have hanti : AntitoneOn h (Ioc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
        (hh_cont.mono Ioc_subset_Ioi_self) ?_ ?_
      · rw [interior_Ioc]
        intro x hx
        exact (hh_deriv x hx.1).differentiableAt.differentiableWithinAt
      · rw [interior_Ioc]
        intro x hx
        rw [(hh_deriv x hx.1).deriv]
        dsimp only [h']
        have hnum : lam * (x - 1) * (1 - q) * (((a - 5) * q + 3) * x + (a + 1) * q) ≤ 0 := by
          have h1 : lam * (x - 1) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hlam_pos.le (by linarith [hx.2])
          have h2 : 0 ≤ (1 - q) * (((a - 5) * q + 3) * x + (a + 1) * q) :=
            mul_nonneg h1q.le (hfac_pos x hx.1).le
          nlinarith
        have hd : 0 < (1 - q + q * x) * ((1 - q) * x + q) * x :=
          mul_pos (mul_pos (by nlinarith [hx.1]) (by nlinarith [hx.1])) hx.1
        exact div_nonpos_of_nonpos_of_nonneg hnum hd.le
    exact hanti ⟨ht, ht1⟩ ⟨zero_lt_one, le_rfl⟩ ht1
  · have hmono : MonotoneOn h (Ici 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
        (hh_cont.mono (fun x hx ↦ lt_of_lt_of_le zero_lt_one hx)) ?_ ?_
      · rw [interior_Ici]
        intro x hx
        exact (hh_deriv x (zero_lt_one.trans hx)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]
        intro x hx
        have hx0 : 0 < x := zero_lt_one.trans hx
        rw [(hh_deriv x hx0).deriv]
        dsimp only [h']
        have hnum : 0 ≤ lam * (x - 1) * (1 - q) * (((a - 5) * q + 3) * x + (a + 1) * q) := by
          have h1 : 0 ≤ lam * (x - 1) :=
            mul_nonneg hlam_pos.le (by linarith [Set.mem_Ioi.mp hx])
          have h2 : 0 ≤ (1 - q) * (((a - 5) * q + 3) * x + (a + 1) * q) :=
            mul_nonneg h1q.le (hfac_pos x hx0).le
          nlinarith
        have hd : 0 < (1 - q + q * x) * ((1 - q) * x + q) * x :=
          mul_pos (mul_pos (by nlinarith) (by nlinarith)) hx0
        exact div_nonneg hnum hd.le
    exact hmono le_rfl h1t h1t

private lemma scalar_reverse_second_deriv_nonneg {α : ℕ} (hα : 2 ≤ α) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) {t : ℝ} (ht : 0 < t) :
    (1 - q + q * t) ^ (-((α : ℝ) + 1)) ≤
      (1 - reverseSubsampledWeight α q) * (1 - q + q * t) ^ ((α : ℝ) - 2) +
        reverseSubsampledWeight α q *
          (t ^ (-((α : ℝ) + 1)) * ((1 - q) * t + q) ^ ((α : ℝ) - 2)) := by
  set a : ℝ := (α : ℝ)
  set lam : ℝ := reverseSubsampledWeight α q
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hu_pos : 0 < 1 - q + q * t := by nlinarith
  have hv_pos : 0 < (1 - q) * t + q := by nlinarith
  have hlam0 : 0 ≤ lam := reverseSubsampledWeight_nonneg hα hq0.le
  have hlam1 : lam ≤ 1 := reverseSubsampledWeight_le_one hα hq0.le hq1.le
  have hlog := scalar_reverse_log_nonneg hα hq0 hq1 ht
  have hlog_le : -((a + 1) * Real.log (1 - q + q * t)) ≤
      (1 - lam) * ((a - 2) * Real.log (1 - q + q * t)) +
        lam * (-((a + 1) * Real.log t) + (a - 2) * Real.log ((1 - q) * t + q)) := by
    linarith
  have hexp1 := Real.exp_le_exp.mpr hlog_le
  have hexp2 := convexOn_exp.2
    (x := (a - 2) * Real.log (1 - q + q * t))
    (y := -((a + 1) * Real.log t) + (a - 2) * Real.log ((1 - q) * t + q))
    (mem_univ _) (mem_univ _) (sub_nonneg.mpr hlam1) hlam0 (sub_add_cancel 1 lam)
  have hconv := hexp1.trans hexp2
  have hlhs : Real.exp (-((a + 1) * Real.log (1 - q + q * t))) =
      (1 - q + q * t) ^ (-(a + 1)) := by
    rw [Real.rpow_def_of_pos hu_pos]; congr 1; ring
  have hrhs1 : Real.exp ((a - 2) * Real.log (1 - q + q * t)) = (1 - q + q * t) ^ (a - 2) := by
    rw [Real.rpow_def_of_pos hu_pos]; congr 1; ring
  have hrhs2 : Real.exp (-((a + 1) * Real.log t) + (a - 2) * Real.log ((1 - q) * t + q)) =
      t ^ (-(a + 1)) * ((1 - q) * t + q) ^ (a - 2) := by
    rw [Real.exp_add, Real.rpow_def_of_pos ht, Real.rpow_def_of_pos hv_pos]
    congr 1 <;> (congr 1; ring)
  simpa only [smul_eq_mul, hlhs, hrhs1, hrhs2] using hconv

private lemma scalar_reverse_ineq {α : ℕ} (hα : 2 ≤ α) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {t : ℝ} (ht : 0 < t) :
    (1 - q + q * t) ^ (1 - (α : ℝ)) +
      ((1 - reverseSubsampledWeight α q) * (α : ℝ) * q +
        reverseSubsampledWeight α q * (1 - (α : ℝ) * q) + ((α : ℝ) - 1) * q) * (t - 1) ≤
      (1 - reverseSubsampledWeight α q) * (1 - q + q * t) ^ (α : ℝ) +
        reverseSubsampledWeight α q * (t ^ (1 - (α : ℝ)) * ((1 - q) * t + q) ^ (α : ℝ)) := by
  set a : ℝ := (α : ℝ)
  set lam : ℝ := reverseSubsampledWeight α q
  set c : ℝ := (1 - lam) * a * q + lam * (1 - a * q) + (a - 1) * q
  have ha : (2 : ℝ) ≤ a := Nat.ofNat_le_cast.mpr hα
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  let D : ℝ → ℝ := fun x ↦
    (1 - lam) * (1 - q + q * x) ^ a +
      lam * (x * (1 - q + q * x⁻¹) ^ a) -
      (1 - q + q * x) ^ (1 - a) - c * (x - 1)
  let D' : ℝ → ℝ := fun x ↦
    (1 - lam) * (a * q * (1 - q + q * x) ^ (a - 1)) +
      lam * ((1 - q + q * x⁻¹) ^ a - a * q * x⁻¹ * (1 - q + q * x⁻¹) ^ (a - 1)) -
      (1 - a) * q * (1 - q + q * x) ^ (-a) - c
  let D'' : ℝ → ℝ := fun x ↦
    a * (a - 1) * q ^ 2 *
      ((1 - lam) * (1 - q + q * x) ^ (a - 2) +
        lam * (x ^ (-(a + 1)) * ((1 - q) * x + q) ^ (a - 2)) -
        (1 - q + q * x) ^ (-(a + 1)))
  have hD_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt D (D' x) x := by
    intro x hx
    have hx_pos : 0 < x := hx
    have hu_pos : 0 < 1 - q + q * x := by nlinarith
    have hw_pos : 0 < 1 - q + q * x⁻¹ := by
      have : 0 < q * x⁻¹ := mul_pos hq0 (inv_pos.mpr hx_pos)
      linarith
    have hu : HasDerivAt (fun y ↦ 1 - q + q * y) q x := by
      simpa using ((hasDerivAt_id x).const_mul q).const_add (1 - q)
    have hw : HasDerivAt (fun y ↦ 1 - q + q * y⁻¹) (q * -(x ^ 2)⁻¹) x := by
      simpa using ((hasDerivAt_inv hx_pos.ne').const_mul q).const_add (1 - q)
    have hf1 : HasDerivAt (fun y ↦ (1 - q + q * y) ^ a)
        (q * a * (1 - q + q * x) ^ (a - 1)) x :=
      hu.rpow_const (Or.inl hu_pos.ne')
    have hf2 : HasDerivAt (fun y ↦ y * (1 - q + q * y⁻¹) ^ a)
        (1 * (1 - q + q * x⁻¹) ^ a +
          x * ((q * -(x ^ 2)⁻¹) * a * (1 - q + q * x⁻¹) ^ (a - 1))) x :=
      (hasDerivAt_id x).mul (hw.rpow_const (Or.inl hw_pos.ne'))
    have hg : HasDerivAt (fun y ↦ (1 - q + q * y) ^ (1 - a))
        (q * (1 - a) * (1 - q + q * x) ^ (1 - a - 1)) x :=
      hu.rpow_const (Or.inl hu_pos.ne')
    have hlin : HasDerivAt (fun y ↦ c * (y - 1)) c x := by
      simpa using ((hasDerivAt_id x).sub_const 1).const_mul c
    have hcomb := (((hf1.const_mul (1 - lam)).add (hf2.const_mul lam)).sub hg).sub hlin
    refine hcomb.congr_deriv ?_
    dsimp only [D']
    have hexp : 1 - a - 1 = -a := by ring
    have hxx : x * (x ^ 2)⁻¹ = x⁻¹ := by
      rw [pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul]
    rw [hexp]
    calc (1 - lam) * (q * a * (1 - q + q * x) ^ (a - 1)) +
          lam * (1 * (1 - q + q * x⁻¹) ^ a +
            x * ((q * -(x ^ 2)⁻¹) * a * (1 - q + q * x⁻¹) ^ (a - 1))) -
          q * (1 - a) * (1 - q + q * x) ^ (-a) - c
        = (1 - lam) * (a * q * (1 - q + q * x) ^ (a - 1)) +
            lam * ((1 - q + q * x⁻¹) ^ a -
              a * q * (x * (x ^ 2)⁻¹) * (1 - q + q * x⁻¹) ^ (a - 1)) -
            (1 - a) * q * (1 - q + q * x) ^ (-a) - c := by ring
      _ = _ := by rw [hxx]
  have hD'_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt D' (D'' x) x := by
    intro x hx
    have hx_pos : 0 < x := hx
    have hu_pos : 0 < 1 - q + q * x := by nlinarith
    have hv_pos : 0 < (1 - q) * x + q := by nlinarith
    have hw_pos : 0 < 1 - q + q * x⁻¹ := by
      have : 0 < q * x⁻¹ := mul_pos hq0 (inv_pos.mpr hx_pos)
      linarith
    have hu : HasDerivAt (fun y ↦ 1 - q + q * y) q x := by
      simpa using ((hasDerivAt_id x).const_mul q).const_add (1 - q)
    have hw : HasDerivAt (fun y ↦ 1 - q + q * y⁻¹) (q * -(x ^ 2)⁻¹) x := by
      simpa using ((hasDerivAt_inv hx_pos.ne').const_mul q).const_add (1 - q)
    have h1 : HasDerivAt (fun y ↦ (1 - q + q * y) ^ (a - 1))
        (q * (a - 1) * (1 - q + q * x) ^ (a - 1 - 1)) x :=
      hu.rpow_const (Or.inl hu_pos.ne')
    have h2a : HasDerivAt (fun y ↦ (1 - q + q * y⁻¹) ^ a)
        ((q * -(x ^ 2)⁻¹) * a * (1 - q + q * x⁻¹) ^ (a - 1)) x :=
      hw.rpow_const (Or.inl hw_pos.ne')
    have h2b : HasDerivAt (fun y ↦ y⁻¹ * (1 - q + q * y⁻¹) ^ (a - 1))
        (-(x ^ 2)⁻¹ * (1 - q + q * x⁻¹) ^ (a - 1) +
          x⁻¹ * ((q * -(x ^ 2)⁻¹) * (a - 1) * (1 - q + q * x⁻¹) ^ (a - 1 - 1))) x :=
      (hasDerivAt_inv hx_pos.ne').mul (hw.rpow_const (Or.inl hw_pos.ne'))
    have h2 : HasDerivAt (fun y ↦ (1 - q + q * y⁻¹) ^ a -
        a * q * y⁻¹ * (1 - q + q * y⁻¹) ^ (a - 1))
        ((q * -(x ^ 2)⁻¹) * a * (1 - q + q * x⁻¹) ^ (a - 1) -
          a * q * (-(x ^ 2)⁻¹ * (1 - q + q * x⁻¹) ^ (a - 1) +
            x⁻¹ * ((q * -(x ^ 2)⁻¹) * (a - 1) * (1 - q + q * x⁻¹) ^ (a - 1 - 1)))) x :=
      (h2a.sub (h2b.const_mul (a * q))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp [Pi.sub_apply, mul_assoc])
    have h3 : HasDerivAt (fun y ↦ (1 - q + q * y) ^ (-a))
        (q * (-a) * (1 - q + q * x) ^ (-a - 1)) x :=
      hu.rpow_const (Or.inl hu_pos.ne')
    have hcomb : HasDerivAt D' _ x :=
      (((((h1.const_mul (a * q)).const_mul (1 - lam)).add (h2.const_mul lam)).sub
        (h3.const_mul ((1 - a) * q))).sub_const c).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by
          dsimp only [D']
          simp only [Pi.add_apply, Pi.sub_apply])
    refine hcomb.congr_deriv ?_
    dsimp only [D'']
    have hexp1 : a - 1 - 1 = a - 2 := by ring
    have hexp2 : -a - 1 = -(a + 1) := by ring
    have hw_eq : 1 - q + q * x⁻¹ = ((1 - q) * x + q) / x := by
      field_simp [hx_pos.ne']
    have hw_pow : (1 - q + q * x⁻¹) ^ (a - 2) =
        ((1 - q) * x + q) ^ (a - 2) * x ^ (-(a - 2)) := by
      rw [hw_eq, Real.div_rpow hv_pos.le hx_pos.le, div_eq_mul_inv, ← Real.rpow_neg hx_pos.le]
    have hx_pow : x⁻¹ * (x ^ 2)⁻¹ * x ^ (-(a - 2)) = x ^ (-(a + 1)) := by
      have hsq : (x ^ 2)⁻¹ = x ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hx_pos.le, Real.rpow_two]
      have hinv : x⁻¹ = x ^ (-1 : ℝ) := (Real.rpow_neg_one x).symm
      rw [hinv, hsq, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
      congr 1; ring
    rw [hexp1, hexp2, hw_pow]
    calc (1 - lam) * (a * q * (q * (a - 1) * (1 - q + q * x) ^ (a - 2))) +
          lam * ((q * -(x ^ 2)⁻¹) * a * (1 - q + q * x⁻¹) ^ (a - 1) -
            a * q * (-(x ^ 2)⁻¹ * (1 - q + q * x⁻¹) ^ (a - 1) +
              x⁻¹ * ((q * -(x ^ 2)⁻¹) * (a - 1) *
                (((1 - q) * x + q) ^ (a - 2) * x ^ (-(a - 2)))))) -
          (1 - a) * q * (q * (-a) * (1 - q + q * x) ^ (-(a + 1)))
        = a * (a - 1) * q ^ 2 *
          ((1 - lam) * (1 - q + q * x) ^ (a - 2) +
            lam * ((x⁻¹ * (x ^ 2)⁻¹ * x ^ (-(a - 2))) * ((1 - q) * x + q) ^ (a - 2)) -
            (1 - q + q * x) ^ (-(a + 1))) := by ring
      _ = _ := by rw [hx_pow]
  have hD'_mono : MonotoneOn D' (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun x hx ↦ (hD'_deriv x hx).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioi]
      exact fun x hx ↦ (hD'_deriv x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro x hx
      rw [(hD'_deriv x hx).deriv]
      dsimp only [D'']
      have ha1 : 0 ≤ a - 1 := by linarith
      have hfac : 0 ≤ a * (a - 1) * q ^ 2 := by positivity
      have hbr : 0 ≤ (1 - lam) * (1 - q + q * x) ^ (a - 2) +
          lam * (x ^ (-(a + 1)) * ((1 - q) * x + q) ^ (a - 2)) -
          (1 - q + q * x) ^ (-(a + 1)) :=
        sub_nonneg.mpr (scalar_reverse_second_deriv_nonneg hα hq0 hq1 hx)
      exact mul_nonneg hfac hbr
  have hD'_one : D' 1 = 0 := by
    dsimp only [D', c]
    have h1 : 1 - q + q * 1 = 1 := by ring
    have h2 : 1 - q + q * (1 : ℝ)⁻¹ = 1 := by ring
    rw [h1, h2, inv_one, Real.one_rpow, Real.one_rpow, Real.one_rpow]
    ring
  have hD_one : D 1 = 0 := by
    dsimp only [D]
    have h1 : 1 - q + q * 1 = 1 := by ring
    have h2 : 1 - q + q * (1 : ℝ)⁻¹ = 1 := by ring
    rw [h1, h2, Real.one_rpow, Real.one_rpow]
    ring
  have hD_cont : ContinuousOn D (Ioi 0) :=
    fun x hx ↦ (hD_deriv x hx).continuousAt.continuousWithinAt
  have hD_nonneg : 0 ≤ D t := by
    rw [← hD_one]
    rcases le_total t 1 with ht1 | h1t
    · have hanti : AntitoneOn D (Ioc 0 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
          (hD_cont.mono Ioc_subset_Ioi_self) ?_ ?_
        · rw [interior_Ioc]
          exact fun x hx ↦ (hD_deriv x hx.1).differentiableAt.differentiableWithinAt
        · rw [interior_Ioc]
          intro x hx
          rw [(hD_deriv x hx.1).deriv, ← hD'_one]
          exact hD'_mono hx.1 zero_lt_one hx.2.le
      exact hanti ⟨ht, ht1⟩ ⟨zero_lt_one, le_rfl⟩ ht1
    · have hmono : MonotoneOn D (Ici 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
          (hD_cont.mono (fun x hx ↦ lt_of_lt_of_le zero_lt_one hx)) ?_ ?_
        · rw [interior_Ici]
          exact fun x hx ↦
            (hD_deriv x (zero_lt_one.trans hx)).differentiableAt.differentiableWithinAt
        · rw [interior_Ici]
          intro x hx
          rw [(hD_deriv x (zero_lt_one.trans hx)).deriv, ← hD'_one]
          exact hD'_mono zero_lt_one (zero_lt_one.trans hx) hx.le
      exact hmono le_rfl h1t h1t
  have hrewrite : t * (1 - q + q * t⁻¹) ^ a = t ^ (1 - a) * ((1 - q) * t + q) ^ a := by
    have hv_pos : 0 < (1 - q) * t + q := by nlinarith
    have hw_eq : 1 - q + q * t⁻¹ = ((1 - q) * t + q) / t := by field_simp [ht.ne']
    rw [hw_eq, Real.div_rpow hv_pos.le ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le]
    have htp : t * t ^ (-a) = t ^ (1 - a) := by
      conv_lhs => arg 1; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht, sub_eq_add_neg]
    calc t * (((1 - q) * t + q) ^ a * t ^ (-a))
        = (t * t ^ (-a)) * ((1 - q) * t + q) ^ a := by ring
      _ = t ^ (1 - a) * ((1 - q) * t + q) ^ a := by rw [htp]
  dsimp only [D] at hD_nonneg
  rw [hrewrite] at hD_nonneg
  linarith

/-- **Universal reverse subsampled mixture inequality for Hellinger integrals**: for any integer
order $\alpha \ge 2$, subsampling rate $q \in [0, 1]$, and probability measures $P_0, P_1$,
$H_\alpha(P_0 \Vert (1 - q) P_0 + q P_1) \le
(1 - \lambda) H_\alpha((1 - q) P_0 + q P_1 \Vert P_0) +
\lambda H_\alpha((1 - q) P_1 + q P_0 \Vert P_1)$,
where $\lambda = \mathrm{reverseSubsampledWeight}(\alpha, q)$. -/
theorem hellingerIntegral_reverse_subsampled_le {Ω : Type*} [MeasurableSpace Ω]
    (P₀ P₁ : Measure Ω) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {α : ℕ} (hα : 2 ≤ α) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    InformationTheory.hellingerIntegral (α : ℝ)
        P₀ (ENNReal.ofReal (1 - q) • P₀ + ENNReal.ofReal q • P₁) ≤
      ENNReal.ofReal (1 - reverseSubsampledWeight α q) *
        InformationTheory.hellingerIntegral (α : ℝ)
          (ENNReal.ofReal (1 - q) • P₀ + ENNReal.ofReal q • P₁) P₀ +
      ENNReal.ofReal (reverseSubsampledWeight α q) *
        InformationTheory.hellingerIntegral (α : ℝ)
          (ENNReal.ofReal (1 - q) • P₁ + ENNReal.ofReal q • P₀) P₁ := by
  set a : ℝ := (α : ℝ)
  set lam : ℝ := reverseSubsampledWeight α q
  have ha2 : (2 : ℝ) ≤ a := Nat.ofNat_le_cast.mpr hα
  have hα_gt1 : 1 < a := by linarith
  have hα_pos : 0 < a := by linarith
  rcases hq0.eq_or_lt with rfl | hq0_pos
  · have hlam0 : lam = 0 := by simp [lam, reverseSubsampledWeight_def]
    simp [hlam0]
  rcases hq1.eq_or_lt with rfl | hq1_lt
  · have hlam1 : lam = 1 := by
      dsimp only [lam]
      rw [reverseSubsampledWeight_def]
      have hden := (reverseSubsampledWeight_denom_pos hα zero_le_one).ne'
      apply mul_right_cancel₀ hden
      rw [div_mul_cancel₀ _ hden]
      ring
    simp [hlam1]
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1_lt
  have hden_pos : 0 < (2 * a - 4) * q + 3 := reverseSubsampledWeight_denom_pos hα hq0_pos.le
  have hlam_pos : 0 < lam := by
    dsimp only [lam]
    rw [reverseSubsampledWeight_def]
    exact div_pos (mul_pos (by linarith) hq0_pos) hden_pos
  have h1lam_pos : 0 < 1 - lam := by
    dsimp only [lam]
    rw [one_sub_reverseSubsampledWeight hα hq0_pos.le]
    exact div_pos (by linarith) hden_pos
  set Q₁₀ : Measure Ω := ENNReal.ofReal (1 - q) • P₀ + ENNReal.ofReal q • P₁
  set Q₀₁ : Measure Ω := ENNReal.ofReal (1 - q) • P₁ + ENNReal.ofReal q • P₀
  by_cases h10 : P₁ ≪ P₀
  swap
  · have hnot : ¬ Q₁₀ ≪ P₀ := by
      intro hac
      refine h10 (Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_)
      have hQs := hac hs
      simp only [Q₁₀, add_apply, smul_apply, smul_eq_mul, hs, mul_zero, zero_add,
        mul_eq_zero] at hQs
      exact hQs.resolve_left (ENNReal.ofReal_pos.mpr hq0_pos).ne'
    rw [InformationTheory.hellingerIntegral_of_one_lt_of_not_ac hα_gt1 hnot,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr h1lam_pos).ne', top_add]
    exact le_top
  by_cases h01 : P₀ ≪ P₁
  swap
  · have hnot : ¬ Q₀₁ ≪ P₁ := by
      intro hac
      refine h01 (Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_)
      have hQs := hac hs
      simp only [Q₀₁, add_apply, smul_apply, smul_eq_mul, hs, mul_zero, zero_add,
        mul_eq_zero] at hQs
      exact hQs.resolve_left (ENNReal.ofReal_pos.mpr hq0_pos).ne'
    rw [InformationTheory.hellingerIntegral_of_one_lt_of_not_ac hα_gt1 hnot,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hlam_pos).ne', add_top]
    exact le_top
  -- Both `P₁ ≪ P₀` and `P₀ ≪ P₁` hold; express all three Hellinger integrals over `P₀`.
  let r : Ω → ℝ := fun x ↦ (P₁.rnDeriv P₀ x).toReal
  have hr_meas : Measurable r := (Measure.measurable_rnDeriv P₁ P₀).ennreal_toReal
  have hr_nonneg : ∀ x, 0 ≤ r x := fun _ ↦ ENNReal.toReal_nonneg
  have hr_ne_zero : ∀ᵐ x ∂P₀, P₁.rnDeriv P₀ x ≠ 0 := by
    let Z : Set Ω := {x | P₁.rnDeriv P₀ x = 0}
    have hZ : MeasurableSet Z :=
      measurableSet_eq_fun (Measure.measurable_rnDeriv P₁ P₀) measurable_const
    have hP1Z : P₁ Z = 0 := by
      rw [← Measure.withDensity_rnDeriv_eq P₁ P₀ h10, withDensity_apply _ hZ,
        setLIntegral_eq_zero_iff hZ (Measure.measurable_rnDeriv P₁ P₀)]
      exact Filter.Eventually.of_forall fun _ hx ↦ hx
    exact ae_iff.mpr (by simpa [Z] using h01 hP1Z)
  have hr_pos_ae : ∀ᵐ x ∂P₀, 0 < r x := by
    filter_upwards [hr_ne_zero, Measure.rnDeriv_ne_top P₁ P₀] with x hx0 hxtop
    exact ENNReal.toReal_pos hx0 hxtop
  have hr_ofReal_ae : (fun x ↦ ENNReal.ofReal (r x)) =ᵐ[P₀] P₁.rnDeriv P₀ := by
    filter_upwards [Measure.rnDeriv_ne_top P₁ P₀] with x hxtop
    exact ENNReal.ofReal_toReal hxtop
  have hP1_eq : P₁ = P₀.withDensity (fun x ↦ ENNReal.ofReal (r x)) := by
    rw [← Measure.withDensity_rnDeriv_eq P₁ P₀ h10]
    exact withDensity_congr_ae hr_ofReal_ae.symm
  have hQ10_eq : Q₁₀ = P₀.withDensity (fun x ↦ ENNReal.ofReal (1 - q + q * r x)) := by
    have h1 : ENNReal.ofReal (1 - q) • P₀ = P₀.withDensity (fun _ ↦ ENNReal.ofReal (1 - q)) :=
      (withDensity_const _).symm
    have h2 : ENNReal.ofReal q • P₁ =
        P₀.withDensity (fun x ↦ ENNReal.ofReal q * ENNReal.ofReal (r x)) := by
      rw [hP1_eq, ← withDensity_smul _ hr_meas.ennreal_ofReal]; rfl
    dsimp only [Q₁₀]
    rw [h1, h2, ← withDensity_add_left measurable_const]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Pi.add_apply, ← ENNReal.ofReal_mul hq0_pos.le,
      ← ENNReal.ofReal_add h1q_pos.le (mul_nonneg hq0_pos.le (hr_nonneg x))]
  have hQ10_prob : IsProbabilityMeasure Q₁₀ := ⟨by
    simp only [Q₁₀, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add h1q_pos.le hq0_pos.le, sub_add_cancel, ENNReal.ofReal_one]⟩
  have hQ01_eq : Q₀₁ = P₀.withDensity (fun x ↦ ENNReal.ofReal ((1 - q) * r x + q)) := by
    have h1 : ENNReal.ofReal (1 - q) • P₁ =
        P₀.withDensity (fun x ↦ ENNReal.ofReal (1 - q) * ENNReal.ofReal (r x)) := by
      rw [hP1_eq, ← withDensity_smul _ hr_meas.ennreal_ofReal]; rfl
    have h2 : ENNReal.ofReal q • P₀ = P₀.withDensity (fun _ ↦ ENNReal.ofReal q) :=
      (withDensity_const _).symm
    dsimp only [Q₀₁]
    rw [h1, h2, ← withDensity_add_right _ measurable_const]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Pi.add_apply, ← ENNReal.ofReal_mul h1q_pos.le,
      ← ENNReal.ofReal_add (mul_nonneg h1q_pos.le (hr_nonneg x)) hq0_pos.le]
  have hQ01_P1 : Q₀₁ = P₁.withDensity (fun x ↦ ENNReal.ofReal (1 - q + q * (r x)⁻¹)) := by
    have hm_w : Measurable (fun x ↦ ENNReal.ofReal (1 - q + q * (r x)⁻¹)) :=
      ((hr_meas.inv.const_mul q).const_add (1 - q)).ennreal_ofReal
    rw [hQ01_eq, hP1_eq, ← withDensity_mul _ hr_meas.ennreal_ofReal hm_w]
    refine withDensity_congr_ae ?_
    filter_upwards [hr_pos_ae] with x hx
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul hx.le]
    congr 1
    field_simp [hx.ne']
  have hP0_Q10 : P₀ = Q₁₀.withDensity (fun x ↦ (ENNReal.ofReal (1 - q + q * r x))⁻¹) := by
    have hm_g : Measurable (fun x ↦ ENNReal.ofReal (1 - q + q * r x)) :=
      ((hr_meas.const_mul q).const_add (1 - q)).ennreal_ofReal
    have hm_ginv : Measurable (fun x ↦ (ENNReal.ofReal (1 - q + q * r x))⁻¹) := hm_g.inv
    rw [hQ10_eq, ← withDensity_mul _ hm_g hm_ginv]
    have hone : ((fun x ↦ ENNReal.ofReal (1 - q + q * r x)) *
        fun x ↦ (ENNReal.ofReal (1 - q + q * r x))⁻¹) = 1 := by
      ext x
      rw [Pi.mul_apply, Pi.one_apply]
      have hpos : 0 < 1 - q + q * r x := by
        have := mul_nonneg hq0_pos.le (hr_nonneg x); linarith
      exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top
    rw [hone, withDensity_one]
  let fRev : Ω → ℝ := fun x ↦ (1 - q + q * r x) ^ (1 - a)
  let f10 : Ω → ℝ := fun x ↦ (1 - q + q * r x) ^ a
  let f01 : Ω → ℝ := fun x ↦ r x ^ (1 - a) * ((1 - q) * r x + q) ^ a
  have hfRev_meas : Measurable fRev := ((hr_meas.const_mul q).const_add (1 - q)).pow_const (1 - a)
  have hf10_meas : Measurable f10 := ((hr_meas.const_mul q).const_add (1 - q)).pow_const a
  have hf01_meas : Measurable f01 :=
    (hr_meas.pow_const (1 - a)).mul (((hr_meas.const_mul (1 - q)).add_const q).pow_const a)
  have hH_rev : InformationTheory.hellingerIntegral a P₀ Q₁₀ =
      ∫⁻ x, ENNReal.ofReal (fRev x) ∂P₀ := by
    have hm_g : Measurable (fun x ↦ ENNReal.ofReal (1 - q + q * r x)) :=
      ((hr_meas.const_mul q).const_add (1 - q)).ennreal_ofReal
    have hm_ginv : Measurable (fun x ↦ (ENNReal.ofReal (1 - q + q * r x))⁻¹) := hm_g.inv
    conv_lhs => rw [hP0_Q10]
    rw [InformationTheory.hellingerIntegral_withDensity hm_ginv.aemeasurable hα_pos,
      hQ10_eq, lintegral_withDensity_eq_lintegral_mul _ hm_g (hm_ginv.pow_const a)]
    refine lintegral_congr fun x ↦ ?_
    have hpos : 0 < 1 - q + q * r x := by
      have := mul_nonneg hq0_pos.le (hr_nonneg x); linarith
    rw [Pi.mul_apply, ENNReal.inv_rpow, ENNReal.ofReal_rpow_of_pos hpos,
      ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hpos a), ← ENNReal.ofReal_mul hpos.le,
      ← Real.rpow_neg hpos.le]
    congr 1
    dsimp only [fRev]
    conv_lhs => arg 1; rw [← Real.rpow_one (1 - q + q * r x)]
    rw [← Real.rpow_add hpos, (sub_eq_add_neg 1 a).symm]
  have hH_10 : InformationTheory.hellingerIntegral a Q₁₀ P₀ =
      ∫⁻ x, ENNReal.ofReal (f10 x) ∂P₀ := by
    have hm_g : Measurable (fun x ↦ ENNReal.ofReal (1 - q + q * r x)) :=
      ((hr_meas.const_mul q).const_add (1 - q)).ennreal_ofReal
    rw [hQ10_eq, InformationTheory.hellingerIntegral_withDensity hm_g.aemeasurable hα_pos]
    refine lintegral_congr fun x ↦ ?_
    have hpos : 0 < 1 - q + q * r x := by
      have := mul_nonneg hq0_pos.le (hr_nonneg x); linarith
    rw [ENNReal.ofReal_rpow_of_pos hpos]
  have hH_01 : InformationTheory.hellingerIntegral a Q₀₁ P₁ =
      ∫⁻ x, ENNReal.ofReal (f01 x) ∂P₀ := by
    have hm_w : Measurable (fun x ↦ ENNReal.ofReal (1 - q + q * (r x)⁻¹)) :=
      ((hr_meas.inv.const_mul q).const_add (1 - q)).ennreal_ofReal
    rw [hQ01_P1, InformationTheory.hellingerIntegral_withDensity hm_w.aemeasurable hα_pos,
      hP1_eq, lintegral_withDensity_eq_lintegral_mul _ hr_meas.ennreal_ofReal (hm_w.pow_const a)]
    refine lintegral_congr_ae ?_
    filter_upwards [hr_pos_ae] with x hx
    have hw_pos : 0 < 1 - q + q * (r x)⁻¹ := by
      have : 0 < q * (r x)⁻¹ := mul_pos hq0_pos (inv_pos.mpr hx); linarith
    have hv_pos : 0 < (1 - q) * r x + q := by nlinarith
    rw [Pi.mul_apply, ENNReal.ofReal_rpow_of_pos hw_pos, ← ENNReal.ofReal_mul hx.le]
    congr 1
    dsimp only [f01]
    have hw_eq : 1 - q + q * (r x)⁻¹ = ((1 - q) * r x + q) / r x := by field_simp [hx.ne']
    rw [hw_eq, Real.div_rpow hv_pos.le hx.le, div_eq_mul_inv, ← Real.rpow_neg hx.le]
    have htp : r x * r x ^ (-a) = r x ^ (1 - a) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (r x)]
      rw [← Real.rpow_add hx, sub_eq_add_neg]
    calc r x * (((1 - q) * r x + q) ^ a * r x ^ (-a))
        = (r x * r x ^ (-a)) * ((1 - q) * r x + q) ^ a := by ring
      _ = r x ^ (1 - a) * ((1 - q) * r x + q) ^ a := by rw [htp]
  rw [hH_rev, hH_10, hH_01]
  by_cases h10_top : ∫⁻ x, ENNReal.ofReal (f10 x) ∂P₀ = ∞
  · rw [h10_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr h1lam_pos).ne', top_add]; exact le_top
  by_cases h01_top : ∫⁻ x, ENNReal.ofReal (f01 x) ∂P₀ = ∞
  · rw [h01_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hlam_pos).ne', add_top]; exact le_top
  have hr_lint : ∫⁻ x, ENNReal.ofReal (r x) ∂P₀ = 1 := by
    rw [lintegral_congr_ae hr_ofReal_ae, Measure.lintegral_rnDeriv h10, measure_univ]
  have hr_int : Integrable r P₀ := by
    refine ⟨hr_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hr_nonneg), hr_lint]
    exact ENNReal.one_lt_top
  have hr_mean : ∫ x, r x ∂P₀ = 1 := by
    have h := ofReal_integral_eq_lintegral_ofReal hr_int (Filter.Eventually.of_forall hr_nonneg)
    rw [hr_lint] at h
    have hnn : 0 ≤ ∫ x, r x ∂P₀ := integral_nonneg hr_nonneg
    simpa [ENNReal.toReal_ofReal hnn] using congrArg ENNReal.toReal h
  have hf10_nonneg : ∀ x, 0 ≤ f10 x := fun x ↦
    Real.rpow_nonneg (by have := mul_nonneg hq0_pos.le (hr_nonneg x); linarith) a
  have hf10_int : Integrable f10 P₀ := by
    refine ⟨hf10_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf10_nonneg)]
    exact lt_top_iff_ne_top.mpr h10_top
  have hf01_nonneg_ae : ∀ᵐ x ∂P₀, 0 ≤ f01 x := by
    filter_upwards [hr_pos_ae] with x hx
    exact mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg (by nlinarith) _)
  have hf01_int : Integrable f01 P₀ := by
    refine ⟨hf01_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hf01_nonneg_ae]
    exact lt_top_iff_ne_top.mpr h01_top
  have hfRev_nonneg : ∀ x, 0 ≤ fRev x := fun x ↦
    Real.rpow_nonneg (by have := mul_nonneg hq0_pos.le (hr_nonneg x); linarith) (1 - a)
  have hfRev_int : Integrable fRev P₀ := by
    refine Integrable.of_bound hfRev_meas.aestronglyMeasurable ((1 - q) ^ (1 - a)) ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (hfRev_nonneg x)]
    have hle : 1 - q ≤ 1 - q + q * r x := by
      have := mul_nonneg hq0_pos.le (hr_nonneg x); linarith
    exact Real.rpow_le_rpow_of_nonpos h1q_pos hle (by linarith)
  set c : ℝ := (1 - lam) * a * q + lam * (1 - a * q) + (a - 1) * q
  have hpt : ∀ᵐ x ∂P₀, fRev x + c * (r x - 1) ≤ (1 - lam) * f10 x + lam * f01 x := by
    filter_upwards [hr_pos_ae] with x hx
    exact scalar_reverse_ineq hα hq0_pos hq1_lt hx
  have hint_le : ∫ x, fRev x ∂P₀ ≤
      (1 - lam) * ∫ x, f10 x ∂P₀ + lam * ∫ x, f01 x ∂P₀ := by
    have hlin_int : Integrable (fun x ↦ c * (r x - 1)) P₀ :=
      (hr_int.sub (integrable_const 1)).const_mul c
    have hmono := integral_mono_ae (hfRev_int.add hlin_int)
      ((hf10_int.const_mul (1 - lam)).add (hf01_int.const_mul lam)) hpt
    simp only [Pi.add_apply] at hmono
    rw [integral_add hfRev_int hlin_int, integral_const_mul,
      integral_sub hr_int (integrable_const 1), hr_mean, integral_const, probReal_univ,
      smul_eq_mul, mul_one, sub_self, mul_zero, add_zero,
      integral_add (hf10_int.const_mul (1 - lam)) (hf01_int.const_mul lam),
      integral_const_mul, integral_const_mul] at hmono
    exact hmono
  have hI_rev := ofReal_integral_eq_lintegral_ofReal hfRev_int
    (Filter.Eventually.of_forall hfRev_nonneg)
  have hI_10 := ofReal_integral_eq_lintegral_ofReal hf10_int
    (Filter.Eventually.of_forall hf10_nonneg)
  have hI_01 := ofReal_integral_eq_lintegral_ofReal hf01_int hf01_nonneg_ae
  rw [← hI_rev, ← hI_10, ← hI_01]
  refine (ENNReal.ofReal_le_ofReal hint_le).trans_eq ?_
  rw [ENNReal.ofReal_add (mul_nonneg h1lam_pos.le (integral_nonneg hf10_nonneg))
      (mul_nonneg hlam_pos.le (integral_nonneg_of_ae hf01_nonneg_ae)),
    ENNReal.ofReal_mul h1lam_pos.le, ENNReal.ofReal_mul hlam_pos.le]

/-- **Maximum form of the reverse subsampled Hellinger inequality**: for $\alpha \ge 2$ and
$q \in [0, 1]$, if both forward subsampled Hellinger integrals
$H_\alpha((1 - q) P_0 + q P_1 \Vert P_0)$ and $H_\alpha((1 - q) P_1 + q P_0 \Vert P_1)$ are
bounded by $M$, then the reverse subsampled Hellinger integral
$H_\alpha(P_0 \Vert (1 - q) P_0 + q P_1)$ is also bounded by $M$. -/
theorem hellingerIntegral_reverse_subsampled_le_max {Ω : Type*} [MeasurableSpace Ω]
    (P₀ P₁ : Measure Ω) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {α : ℕ} (hα : 2 ≤ α) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {M : ℝ≥0∞}
    (h₁ : InformationTheory.hellingerIntegral (α : ℝ)
        (ENNReal.ofReal (1 - q) • P₀ + ENNReal.ofReal q • P₁) P₀ ≤ M)
    (h₂ : InformationTheory.hellingerIntegral (α : ℝ)
        (ENNReal.ofReal (1 - q) • P₁ + ENNReal.ofReal q • P₀) P₁ ≤ M) :
    InformationTheory.hellingerIntegral (α : ℝ)
        P₀ (ENNReal.ofReal (1 - q) • P₀ + ENNReal.ofReal q • P₁) ≤ M := by
  have hlam0 := reverseSubsampledWeight_nonneg hα hq0
  have hlam1 := reverseSubsampledWeight_le_one hα hq0 hq1
  refine (hellingerIntegral_reverse_subsampled_le P₀ P₁ hα hq0 hq1).trans ?_
  calc ENNReal.ofReal (1 - reverseSubsampledWeight α q) *
          InformationTheory.hellingerIntegral (α : ℝ)
            (ENNReal.ofReal (1 - q) • P₀ + ENNReal.ofReal q • P₁) P₀ +
        ENNReal.ofReal (reverseSubsampledWeight α q) *
          InformationTheory.hellingerIntegral (α : ℝ)
            (ENNReal.ofReal (1 - q) • P₁ + ENNReal.ofReal q • P₀) P₁
      ≤ ENNReal.ofReal (1 - reverseSubsampledWeight α q) * M +
        ENNReal.ofReal (reverseSubsampledWeight α q) * M :=
          add_le_add (mul_le_mul_right h₁ _) (mul_le_mul_right h₂ _)
    _ = M := by
          rw [← add_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr hlam1) hlam0,
            sub_add_cancel, ENNReal.ofReal_one, one_mul]

end ReverseSubsampledMixture

end Papers.arxiv_2309_02672
