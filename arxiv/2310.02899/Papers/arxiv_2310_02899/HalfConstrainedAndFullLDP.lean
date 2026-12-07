module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalle Koskinen, "Infinite volume Gibbs
   states of the generalized mean-field orthoplicial model", arXiv:2310.02899 (v2),
   https://arxiv.org/abs/2310.02899v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.LogConcave
public import Papers.arxiv_2310_02899.Defs
public import Papers.arxiv_2310_02899.LorentzianEntropy
public import Papers.arxiv_2310_02899.MicrocanonicalKernel
public import TauCeti.Probability.LargeDeviations.Basic

import PaperLib.Optimization.VariationalAnalysis.EssentialSmoothness
import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
import PaperLib.Probability.LargeDeviations.Basic
import PaperLib.Probability.LargeDeviations.Varadhan
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2310_02899.EntropyConvergenceGeneral
import Papers.arxiv_2310_02899.FreeEnergyBasic
import Papers.arxiv_2310_02899.FreeEnergyLegendre
import Papers.arxiv_2310_02899.MultiDimGartnerEllis
import Papers.arxiv_2310_02899.SimplexBasic
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.LogConcave
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

/-!
# Half-Constrained Free Energy, Tilted Free Energy, and Full Mixture LDP

Formalizes the unit-density entropy `limitEntropyUnit` (`s(m, 1)` on `[-1, 1]`), the Gibbs and
half-constrained rate functions (`gibbsRateFn`, `halfConstrainedRateFn`), the Beta integral
identity and Prékopa–Leindler log-concavity for `halfConstrainedBulk`, the half-constrained free
energy and LDP (`thm:half-constrained ensemble free energy`, `main.tex:412-424`, `1271-1372`),
and the full tilted free energy and LDP (`thm:full free energy`, `main.tex:430-439`) via
Varadhan's integral lemma, all proved under standard Lean axioms (`arXiv:2310.02899v2`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2310_02899

/-! ### Continuous Unit-Density Entropy and Rate Functions -/

section LimitEntropyAndRate

/-- Continuous unit-density limiting entropy `s(m, 1)` on `[-1, 1]` (`main.tex:1360-1362`). -/
noncomputable def limitEntropyUnit (m : ℝ) : ℝ :=
  1 + Real.log ((Real.sqrt ((1 + m) / 2) + Real.sqrt ((1 - m) / 2)) ^ 2)

/-- Definitional expansion of `limitEntropyUnit`. -/
theorem limitEntropyUnit_def : limitEntropyUnit = fun m ↦
    1 + Real.log ((Real.sqrt ((1 + m) / 2) + Real.sqrt ((1 - m) / 2)) ^ 2) := by rfl

/-- Evaluation of `limitEntropyUnit`. -/
@[simp] theorem limitEntropyUnit_apply (m : ℝ) : limitEntropyUnit m =
    1 + Real.log ((Real.sqrt ((1 + m) / 2) + Real.sqrt ((1 - m) / 2)) ^ 2) := by rfl

/-- Agreement `limitEntropyUnit m = limitEntropy m 1` (in particular on `Ioo (-1) 1`). -/
theorem limitEntropyUnit_eq_limitEntropy (m : ℝ) : limitEntropyUnit m = limitEntropy m 1 := by
  rw [limitEntropyUnit_apply, limitEntropy_apply]

/-- Boundary value `limitEntropyUnit 1 = 1` (`main.tex:1360-1362`). -/
theorem limitEntropyUnit_one : limitEntropyUnit 1 = 1 := by
  rw [limitEntropyUnit_eq_limitEntropy, limitEntropy_boundary zero_lt_one (by simp)]; simp

/-- Boundary value `limitEntropyUnit (-1) = 1` (`main.tex:1360-1362`). -/
theorem limitEntropyUnit_neg_one : limitEntropyUnit (-1) = 1 := by
  rw [limitEntropyUnit_eq_limitEntropy, limitEntropy_boundary zero_lt_one (by simp)]; simp

/-- Spin-flip symmetry `limitEntropyUnit (-m) = limitEntropyUnit m`. -/
theorem limitEntropyUnit_neg (m : ℝ) : limitEntropyUnit (-m) = limitEntropyUnit m := by
  rw [limitEntropyUnit_eq_limitEntropy, limitEntropyUnit_eq_limitEntropy, limitEntropy_neg]

/-- Continuity of `limitEntropyUnit` on `[-1, 1]`. -/
theorem continuousOn_limitEntropyUnit : ContinuousOn limitEntropyUnit (Icc (-1 : ℝ) 1) := by
  rw [show limitEntropyUnit = (fun p : ℝ × ℝ ↦ limitEntropy p.1 p.2) ∘ fun m ↦ (m, (1 : ℝ)) from
    funext limitEntropyUnit_eq_limitEntropy]
  exact continuousOn_limitEntropy.comp (continuous_id.prodMk continuous_const).continuousOn
    fun m hm ↦ mem_domainAClosureNZ_iff.mpr ⟨zero_lt_one, abs_le.mpr hm⟩

/-- Lower bound `1 ≤ limitEntropyUnit m` on `[-1, 1]`. -/
theorem limitEntropyUnit_ge_one {m : ℝ} (hm : m ∈ Icc (-1 : ℝ) 1) : 1 ≤ limitEntropyUnit m := by
  rw [limitEntropyUnit_eq_limitEntropy,
    limitEntropy_eq_add_sqrt_sub_sq (mem_domainAClosureNZ_iff.mpr ⟨zero_lt_one, abs_le.mpr hm⟩)]
  linarith [Real.log_nonneg (show 1 ≤ 1 + Real.sqrt (1 ^ 2 - m ^ 2) by
    linarith [Real.sqrt_nonneg (1 ^ 2 - m ^ 2)])]

private lemma strictConcaveOn_one_add_sqrt_sub_sq :
    StrictConcaveOn ℝ (Icc (-1 : ℝ) 1) (fun m : ℝ ↦ 1 + Real.sqrt (1 - m ^ 2)) := by
  refine ⟨convex_Icc (-1 : ℝ) 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hx2 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hy2 : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  have hxy_pos : 0 < 1 - x * y := lt_of_le_of_ne (by nlinarith [hx.1, hx.2, hy.1, hy.2])
    fun heq ↦ by nlinarith [mul_nonneg hx2 hy2]
  have hsqrt_lt : Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) < 1 - x * y := by
    rw [← Real.sqrt_mul hx2]; exact (Real.sqrt_lt' hxy_pos).mpr (by nlinarith)
  have hcomb_sq : (a * Real.sqrt (1 - x ^ 2) + b * Real.sqrt (1 - y ^ 2)) ^ 2 <
      1 - (a * x + b * y) ^ 2 := by
    have heq : 1 - (a * x + b * y) ^ 2 - (a * Real.sqrt (1 - x ^ 2) + b * Real.sqrt (1 - y ^ 2)) ^ 2
        = 2 * a * b * (1 - x * y - Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) := by
      linear_combination -(a + b + 1) * hab - a ^ 2 * Real.sq_sqrt hx2 - b ^ 2 * Real.sq_sqrt hy2
    nlinarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) ha) hb]
  simp only [smul_eq_mul]; nlinarith [Real.lt_sqrt_of_sq_lt hcomb_sq]

/-- Strict concavity of `limitEntropyUnit` on `[-1, 1]`. -/
theorem strictConcaveOn_limitEntropyUnit : StrictConcaveOn ℝ (Icc (-1 : ℝ) 1) limitEntropyUnit := by
  refine ⟨convex_Icc (-1 : ℝ) 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  let f : ℝ → ℝ := fun m ↦ 1 + Real.sqrt (1 - m ^ 2)
  have hfx : 0 < f x := by dsimp [f]; linarith [Real.sqrt_nonneg (1 - x ^ 2)]
  have hfy : 0 < f y := by dsimp [f]; linarith [Real.sqrt_nonneg (1 - y ^ 2)]
  have hcomb : a * x + b * y ∈ Icc (-1 : ℝ) 1 := by
    simpa [smul_eq_mul] using convex_Icc (-1 : ℝ) 1 hx hy ha.le hb.le hab
  have hEq : ∀ m ∈ Icc (-1 : ℝ) 1, limitEntropyUnit m = 1 + Real.log (f m) := fun m hm ↦ by
    rw [limitEntropyUnit_eq_limitEntropy,
      limitEntropy_eq_add_sqrt_sub_sq (mem_domainAClosureNZ_iff.mpr ⟨zero_lt_one, abs_le.mpr hm⟩),
      one_pow]
  simp only [smul_eq_mul]; rw [hEq x hx, hEq y hy, hEq _ hcomb]
  have hf_lt : a * f x + b * f y < f (a * x + b * y) := by
    simpa [smul_eq_mul] using strictConcaveOn_one_add_sqrt_sub_sq.2 hx hy hxy ha hb hab
  have hlog_conc : a * Real.log (f x) + b * Real.log (f y) ≤ Real.log (a * f x + b * f y) := by
    simpa [smul_eq_mul] using strictConcaveOn_log_Ioi.concaveOn.2 hfx hfy ha.le hb.le hab
  nlinarith [Real.log_lt_log (by positivity) hf_lt]

/-- Gibbs mixture large deviation rate function `I^g` (`main.tex:436-438`). -/
noncomputable def gibbsRateFn (g : ℝ → ℝ) (m : ℝ) : ℝ≥0∞ :=
  if m ∈ Icc (-1 : ℝ) 1 then
    ENNReal.ofReal
      (sSup ((fun x ↦ g x + limitEntropyUnit x) '' Icc (-1 : ℝ) 1) - (g m + limitEntropyUnit m))
  else ⊤

/-- Definitional expansion of `gibbsRateFn`. -/
theorem gibbsRateFn_def (g : ℝ → ℝ) : gibbsRateFn g = fun m ↦ if m ∈ Icc (-1 : ℝ) 1 then
    ENNReal.ofReal (sSup ((fun x ↦ g x + limitEntropyUnit x) '' Icc (-1 : ℝ) 1) -
      (g m + limitEntropyUnit m)) else ⊤ := by rfl

/-- Evaluation of `gibbsRateFn` on `[-1, 1]`. -/
@[simp] theorem gibbsRateFn_of_mem (g : ℝ → ℝ) {m : ℝ} (hm : m ∈ Icc (-1 : ℝ) 1) :
    gibbsRateFn g m = ENNReal.ofReal (sSup ((fun x ↦ g x + limitEntropyUnit x) '' Icc (-1 : ℝ) 1) -
        (g m + limitEntropyUnit m)) := by
  rw [gibbsRateFn_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hm h

/-- Evaluation of `gibbsRateFn` outside `[-1, 1]`. -/
@[simp] theorem gibbsRateFn_of_notMem (g : ℝ → ℝ) {m : ℝ} (hm : m ∉ Icc (-1 : ℝ) 1) :
    gibbsRateFn g m = ⊤ := by rw [gibbsRateFn_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hm

private lemma bddAbove_image_add_limitEntropyUnit {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    BddAbove ((fun x ↦ g x + limitEntropyUnit x) '' Icc (-1 : ℝ) 1) :=
  (isCompact_Icc.image_of_continuousOn (hg.add continuousOn_limitEntropyUnit)).bddAbove

/-- `gibbsRateFn g` is a good rate function whenever `g` is continuous on `[-1, 1]`. -/
theorem isGoodRateFunction_gibbsRateFn {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    TauCeti.Probability.IsGoodRateFunction (gibbsRateFn g) := by
  let S : ℝ := sSup ((fun x ↦ g x + limitEntropyUnit x) '' Icc (-1 : ℝ) 1)
  have hsub_closed : ∀ α : ℝ≥0∞, IsClosed {m : ℝ | gibbsRateFn g m ≤ α} := fun α ↦ by
    rcases eq_or_ne α ⊤ with rfl | hα
    · simp
    · rw [show {m : ℝ | gibbsRateFn g m ≤ α} =
          Icc (-1 : ℝ) 1 ∩ (fun m ↦ S - (g m + limitEntropyUnit m)) ⁻¹' Iic α.toReal by
        ext m; simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic]
        by_cases hm : m ∈ Icc (-1 : ℝ) 1
        · simp only [hm, true_and, gibbsRateFn_of_mem g hm]
          exact ENNReal.ofReal_le_iff_le_toReal hα
        · simp [hm, hα]]
      exact (continuousOn_const.sub (hg.add continuousOn_limitEntropyUnit)
        ).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  refine ⟨lowerSemicontinuous_iff_isClosed_preimage.mpr hsub_closed, fun α hα ↦
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset (hsub_closed α) fun m hm ↦ ?_⟩
  by_contra hnot
  exact hα (top_le_iff.mp (by rwa [mem_ofPred_eq, gibbsRateFn_of_notMem g hnot] at hm))

/-- Characterization of the zero set of `gibbsRateFn g` (`main.tex:445`). -/
theorem gibbsRateFn_eq_zero_iff {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) (m : ℝ) :
    gibbsRateFn g m = 0 ↔ m ∈ Icc (-1 : ℝ) 1 ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, g x + limitEntropyUnit x ≤ g m + limitEntropyUnit m := by
  by_cases hm : m ∈ Icc (-1 : ℝ) 1
  · rw [gibbsRateFn_of_mem g hm, ENNReal.ofReal_eq_zero, sub_nonpos]
    exact ⟨fun hle ↦ ⟨hm, fun x hx ↦
        (le_csSup (bddAbove_image_add_limitEntropyUnit hg) (mem_image_of_mem _ hx)).trans hle⟩,
      fun ⟨_, hall⟩ ↦ csSup_le ((nonempty_Icc.mpr (by norm_num)).image _)
        (by rintro _ ⟨x, hx, rfl⟩; exact hall x hx)⟩
  · simp [hm]

/-- Half-constrained rate function `I^β = gibbsRateFn (fun m ↦ -β * m)` (`main.tex:421-423`). -/
noncomputable def halfConstrainedRateFn (β : ℝ) : ℝ → ℝ≥0∞ := gibbsRateFn (fun m ↦ -β * m)

/-- Definitional expansion of `halfConstrainedRateFn`. -/
theorem halfConstrainedRateFn_def (β : ℝ) :
    halfConstrainedRateFn β = gibbsRateFn (fun m ↦ -β * m) := by rfl

/-- Evaluation of `halfConstrainedRateFn`. -/
@[simp] theorem halfConstrainedRateFn_apply (β m : ℝ) :
    halfConstrainedRateFn β m = gibbsRateFn (fun x ↦ -β * x) m := by rfl

/-- `halfConstrainedRateFn β` is a good rate function. -/
theorem isGoodRateFunction_halfConstrainedRateFn (β : ℝ) :
    TauCeti.Probability.IsGoodRateFunction (halfConstrainedRateFn β) :=
  isGoodRateFunction_gibbsRateFn (continuous_const.mul continuous_id).continuousOn

end LimitEntropyAndRate

/-! ### Half-Constrained Bulk Integral, Beta Identity, Prékopa–Leindler, and LDP -/

section HalfConstrainedEnsemble

/-- Bulk integral term of the half-constrained partition function (`main.tex:1277, 1285`). -/
noncomputable def halfConstrainedBulk (n : ℕ) (β ρ : ℝ) : ℝ :=
  ∫ m in Ioo (-ρ) ρ, (n : ℝ) * Real.exp (-β * m * n) * microPartitionFn n (m * n) (ρ * n)

/-- Definitional expansion of `halfConstrainedBulk`. -/
theorem halfConstrainedBulk_def : halfConstrainedBulk = fun (n : ℕ) (β ρ : ℝ) ↦
    ∫ m in Ioo (-ρ) ρ, (n : ℝ) * Real.exp (-β * m * n) * microPartitionFn n (m * n) (ρ * n) := by
  rfl

/-- Evaluation of `halfConstrainedBulk`. -/
@[simp] theorem halfConstrainedBulk_apply (n : ℕ) (β ρ : ℝ) : halfConstrainedBulk n β ρ =
    ∫ m in Ioo (-ρ) ρ, (n : ℝ) * Real.exp (-β * m * n) * microPartitionFn n (m * n) (ρ * n) := by
  rfl

private lemma beta_nat_eq_factorial {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ProbabilityTheory.beta (a : ℝ) (b : ℝ) =
      ((a - 1).factorial : ℝ) * ((b - 1).factorial : ℝ) / ((a + b - 1).factorial : ℝ) := by
  have hfac : ∀ m : ℕ, 1 ≤ m → (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
    rintro (_ | m') hm'; · omega
    · exact_mod_cast Nat.factorial_succ m'
  induction a, ha using Nat.le_induction with
  | base =>
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
    rw [Nat.cast_one, ProbabilityTheory.beta_one_left hb_pos, Nat.sub_self, Nat.factorial_zero,
      Nat.cast_one, one_mul, show 1 + b - 1 = b by omega, hfac b hb]
    field_simp [hb_pos.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (b - 1))]
  | succ k hk ih =>
    have hkb_ne : (k : ℝ) + (b : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_succ, ProbabilityTheory.beta_add_one_left (Nat.cast_ne_zero.mpr (by omega)) hkb_ne,
      ih, Nat.add_sub_cancel, hfac k hk, show k + 1 + b - 1 = k + b by omega,
      hfac (k + b) (by omega)]
    push_cast; field_simp [hkb_ne, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + b - 1))]

private lemma setIntegral_Ioo_comp_mul_left {a b c : ℝ} (hab : a ≤ b) (hc : 0 < c) (f : ℝ → ℝ) :
    ∫ x in Ioo a b, f (c * x) = c⁻¹ * ∫ y in Ioo (c * a) (c * b), f y := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left hab hc.le),
    intervalIntegral.integral_comp_mul_left f hc.ne', smul_eq_mul]

/-- Beta integral identity `∫_{-1}^1 Z_n(m, 1) dm = (2^n - 2) / (n - 1)!` (`main.tex:1320`). -/
theorem integral_microPartitionFn_unit {n : ℕ} (hn : 2 ≤ n) :
    ∫ m in Icc (-1 : ℝ) 1, microPartitionFn n m 1 =
      ((2 : ℝ) ^ n - 2) / ((n - 1).factorial : ℝ) := by
  rw [← setIntegral_congr_set Ioo_ae_eq_Icc, setIntegral_congr_fun measurableSet_Ioo fun m hm ↦
    microPartitionFn_eq_sum_of_mem_domainA_raw hn
      (mem_domainA_iff.mpr ⟨zero_lt_one, abs_lt.mpr hm⟩), integral_const_mul,
    integral_finsetSum _ fun _ _ ↦
      ((by fun_prop : Continuous _).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self,
    Finset.mul_sum,
    Finset.sum_congr rfl (g := fun k ↦ (Nat.choose n k : ℝ) / ((n - 1).factorial : ℝ)) fun k hk ↦ by
      rw [Finset.mem_Icc] at hk; have hnk : 1 ≤ n - k := by omega
      rw [show (fun m : ℝ ↦ (Nat.choose n k : ℝ) *
          (((1 + m) / 2) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
          (((1 - m) / 2) ^ (n - k - 1) / ((n - k - 1).factorial : ℝ))) = fun m ↦
          ((Nat.choose n k : ℝ) / (((k - 1).factorial : ℝ) * ((n - k - 1).factorial : ℝ))) *
            (((1 + m) / 2) ^ (k - 1) * ((1 - m) / 2) ^ (n - k - 1)) from funext fun _ ↦ by ring,
        integral_const_mul, ← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc]
      have hbeta_int : (1 / 2 : ℝ) * ∫ m in Ioo (-1 : ℝ) 1,
          ((1 + m) / 2) ^ (k - 1) * ((1 - m) / 2) ^ (n - k - 1) =
          ProbabilityTheory.beta (k : ℝ) ((n - k : ℕ) : ℝ) := by
        have hsub := intervalIntegral.integral_comp_mul_add
          (f := fun m : ℝ ↦ ((1 + m) / 2) ^ (k - 1) * ((1 - m) / 2) ^ (n - k - 1))
          (a := (0 : ℝ)) (b := 1) (c := 2) (by norm_num) (-1)
        norm_num at hsub; rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← hsub]
        refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans
          (TauCeti.integral_rpow_mul_one_sub_rpow (Nat.cast_pos.mpr (by omega : 0 < k))
            (Nat.cast_pos.mpr (by omega : 0 < n - k)))
        rw [show (1 - (2 * t + -1)) / 2 = 1 - t by ring,
          show ((k : ℝ) - 1) = ((k - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hk.1, Nat.cast_one],
          show (((n - k : ℕ) : ℝ) - 1) = ((n - k - 1 : ℕ) : ℝ) by
            rw [Nat.cast_sub hnk, Nat.cast_one], Real.rpow_natCast, Real.rpow_natCast]
      have hbeta := beta_nat_eq_factorial hk.1 hnk
      rw [show k + (n - k) = n by omega] at hbeta; rw [hbeta_int, hbeta]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1)),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k - 1))], ← Finset.sum_div]; congr 1
  have hsum_all : ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one,
    show Finset.range n = Finset.range ((n - 1) + 1) by congr 1; omega,
    Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one] at hsum_all
  have hshift : ∑ k ∈ Finset.range (n - 1), (Nat.choose n (k + 1) : ℝ) =
      ∑ k ∈ Finset.Icc 1 (n - 1), (Nat.choose n k : ℝ) :=
    Finset.sum_bij (fun k _ ↦ k + 1) (fun _ hk ↦ Finset.mem_Icc.mpr ⟨by omega, by
      have := Finset.mem_range.mp hk; omega⟩) (fun _ _ _ _ h ↦ Nat.succ_inj.mp h)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩) (fun _ _ ↦ rfl)
  linarith

private lemma continuous_exp_mul_microPoly {n : ℕ} (β R : ℝ) :
    Continuous (fun M : ℝ ↦ Real.exp (-β * M) *
      ((1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (n - 1), (Nat.choose n k : ℝ) *
        (((R + M) / 2) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
        (((R - M) / 2) ^ (n - k - 1) / ((n - k - 1).factorial : ℝ)))) := by fun_prop

private lemma integrableOn_exp_mul_microPartitionFn_Ioo {n : ℕ} (hn : 2 ≤ n) (β : ℝ)
    {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun M : ℝ ↦ Real.exp (-β * M) * microPartitionFn n M R) (Ioo (-R) R) volume :=
  ((continuous_exp_mul_microPoly (n := n) β R).continuousOn.integrableOn_Icc.mono_set
    Ioo_subset_Icc_self).congr_fun (fun M hM ↦ by
      rw [microPartitionFn_eq_sum_of_mem_domainA_raw hn (mem_domainA_iff.mpr ⟨hR, abs_lt.mpr hM⟩)])
    measurableSet_Ioo

private lemma microPartitionFn_pos_raw {n : ℕ} (hn : 2 ≤ n) {M R : ℝ} (h : (M, R) ∈ domainA) :
    0 < microPartitionFn n M R := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hA : (M / (n : ℝ), R / (n : ℝ)) ∈ domainA := by
    rw [mem_domainA_iff] at h ⊢; exact ⟨div_pos h.1 hn_pos,
      by rw [abs_div, abs_of_pos hn_pos]; exact div_lt_div_of_pos_right h.2 hn_pos⟩
  simpa [div_mul_cancel₀ _ hn_pos.ne'] using microPartitionFn_pos_of_mem_domainA hn hA

private lemma integral_exp_mul_microPartitionFn_pos {n : ℕ} (hn : 2 ≤ n) (β : ℝ)
    {R : ℝ} (hR : 0 < R) :
    0 < ∫ M in Ioo (-R) R, Real.exp (-β * M) * microPartitionFn n M R := by
  have hcont : ContinuousOn (fun M : ℝ ↦ Real.exp (-β * M) * microPartitionFn n M R) (Ioo (-R) R) :=
    (continuous_exp_mul_microPoly (n := n) β R).continuousOn.congr fun M hM ↦ by
      rw [microPartitionFn_eq_sum_of_mem_domainA_raw hn (mem_domainA_iff.mpr ⟨hR, abs_lt.mpr hM⟩)]
  refine (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioo fun M _ ↦
      mul_nonneg (Real.exp_pos _).le (microPartitionFn_nonneg n M R))
    (integrableOn_exp_mul_microPartitionFn_Ioo hn β hR)).mpr ?_
  have hopen : IsOpen (Ioo (-R) R ∩ {M | 0 < Real.exp (-β * M) * microPartitionFn n M R}) :=
    isOpen_iff_mem_nhds.mpr fun M ⟨hMI, hMp⟩ ↦ inter_mem (isOpen_Ioo.mem_nhds hMI)
      ((hcont.continuousAt (isOpen_Ioo.mem_nhds hMI)).preimage_mem_nhds (isOpen_Ioi.mem_nhds hMp))
  exact lt_of_lt_of_le (hopen.measure_pos volume ⟨0, ⟨neg_lt_zero.mpr hR, hR⟩,
      mul_pos (Real.exp_pos _) (microPartitionFn_pos_raw hn (mem_domainA_iff.mpr ⟨hR, by simpa⟩))⟩)
    (measure_mono fun M ⟨hMI, hMp⟩ ↦ ⟨ne_of_gt hMp, hMI⟩)

/-- Prékopa–Leindler log-concavity of the unscaled half-constrained bulk integral on `(0, ∞)`
(`main.tex:1285-1295`). -/
theorem logConcaveOn_halfConstrainedBulk {n : ℕ} (hn : 2 ≤ n) (β : ℝ) :
    Convex.LogConcaveOn (Ioi (0 : ℝ))
      (fun R ↦ ∫ M in Ioo (-R) R, Real.exp (-β * M) * microPartitionFn n M R) := by
  classical
  let f : ℝ × ℝ → ℝ := fun r ↦ Real.exp (-β * r.1) * microPartitionFn n r.1 r.2
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦ if (p.2, p.1) ∈ domainA then ENNReal.ofReal (f (p.2, p.1)) else 0
  have hf_pos : ∀ {r}, r ∈ domainA → 0 < f r := fun hr ↦
    mul_pos (Real.exp_pos _) (microPartitionFn_pos_raw hn hr)
  have hF_meas : Measurable F := (ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd)).mul
        ((measurable_microPartitionFn n).comp measurable_swap))).ite
    (isOpen_domainA.measurableSet.preimage continuous_swap.measurable) measurable_const
  have hF_lc : TauCeti.LogConcave F := by
    rw [TauCeti.logConcave_def]; intro p q a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos; · have : b = 1 := (by linarith); subst this; simp
    rcases eq_or_lt_of_le hb with rfl | hb_pos; · have : a = 1 := (by linarith); subst this; simp
    by_cases hp : (p.2, p.1) ∈ domainA
    · by_cases hq : (q.2, q.1) ∈ domainA
      · have hcomb : ((a • p + b • q).2, (a • p + b • q).1) ∈ domainA := by
          simpa [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] using
            convex_domainA hp hq ha hb hab
        have hlc_real := Convex.ConcaveOn.logConcaveOn_of_log (fun _ hr ↦ hf_pos hr)
          ((ConcaveOn.add (⟨convex_domainA, fun _ _ _ _ _ _ _ _ _ ↦ by
              simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]; exact le_of_eq (by ring)⟩ :
              ConcaveOn ℝ domainA (fun r : ℝ × ℝ ↦ -β * r.1))
            (concaveOn_log_microPartitionFn hn)).congr fun r hr ↦ by
            change -β * r.1 + Real.log (microPartitionFn n r.1 r.2) = Real.log (f r)
            rw [Real.log_mul (Real.exp_pos _).ne' (microPartitionFn_pos_raw hn hr).ne',
              Real.log_exp])
        simp only [F, hp, hq, hcomb, ↓reduceIte, ENNReal.ofReal_rpow_of_pos (hf_pos hp),
          ENNReal.ofReal_rpow_of_pos (hf_pos hq),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (hf_pos hp).le _)]
        exact ENNReal.ofReal_le_ofReal (by
          simpa [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] using
            hlc_real.apply_ge hp hq ha hb hab)
      · simp only [F, hq, ↓reduceIte, ENNReal.zero_rpow_of_pos hb_pos, mul_zero, zero_le]
    · simp only [F, hp, ↓reduceIte, ENNReal.zero_rpow_of_pos ha_pos, zero_mul, zero_le]
  have hG_lc := hF_lc.lintegral_prod_right
    (fun _ h0 h1 ↦ TauCeti.Real.hasPrekopaLeindler_volume h0 h1) hF_meas
  have hG_eq : ∀ R ∈ Ioi (0 : ℝ), (∫⁻ M : ℝ, F (R, M) ∂volume) =
      ENNReal.ofReal (∫ M in Ioo (-R) R, f (M, R)) := fun R hR ↦ by
    rw [show (fun M : ℝ ↦ F (R, M)) = (Ioo (-R) R).indicator (fun M ↦ ENNReal.ofReal (f (M, R)))
      from funext fun M ↦ by
        dsimp only [F]
        by_cases hM : M ∈ Ioo (-R) R
        · simp [hM, mem_domainA_iff.mpr ⟨hR, abs_lt.mpr hM⟩]
        · simp [hM, show (M, R) ∉ domainA from fun h ↦ hM (abs_lt.mp (mem_domainA_iff.mp h).2)],
      lintegral_indicator measurableSet_Ioo]
    exact (ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_microPartitionFn_Ioo hn β hR)
      (ae_of_all _ fun M ↦ mul_nonneg (Real.exp_pos _).le (microPartitionFn_nonneg n M R))).symm
  let hpos := fun {R} (hR : R ∈ Ioi (0 : ℝ)) ↦ integral_exp_mul_microPartitionFn_pos hn β hR
  rw [Convex.logConcaveOn_iff]
  refine ⟨convex_Ioi 0, fun _ hR ↦ hpos hR, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ Ioi (0 : ℝ) := convex_Ioi 0 hx hy ha hb hab
  have hle := hG_lc.rpow_mul_rpow_le (x := x) (y := y) ha hb hab
  rw [hG_eq x hx, hG_eq y hy, hG_eq _ hxy, ENNReal.ofReal_rpow_of_pos (hpos hx),
    ENNReal.ofReal_rpow_of_pos (hpos hy),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (hpos hx).le _)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (hpos hxy).le).mp hle

private lemma halfConstrainedBulk_eq_unscaled {n : ℕ} (hn : 1 ≤ n) (β : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    halfConstrainedBulk n β ρ =
      ∫ M in Ioo (-(ρ * n)) (ρ * n), Real.exp (-β * M) * microPartitionFn n M (ρ * n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsub := setIntegral_Ioo_comp_mul_left (a := -ρ) (b := ρ) (by linarith) hn_pos
    (fun M : ℝ ↦ Real.exp (-β * M) * microPartitionFn n M (ρ * n))
  rw [show (n : ℝ) * -ρ = -(ρ * n) by ring, show (n : ℝ) * ρ = ρ * n by ring] at hsub
  rw [halfConstrainedBulk_apply,
    show ∫ m in Ioo (-ρ) ρ, (n : ℝ) * Real.exp (-β * m * n) * microPartitionFn n (m * n) (ρ * n) =
      (n : ℝ) * ∫ m in Ioo (-ρ) ρ,
        Real.exp (-β * ((n : ℝ) * m)) * microPartitionFn n ((n : ℝ) * m) (ρ * n) by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun m _ ↦ by rw [mul_comm (n : ℝ) m]; ring,
    hsub, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]

private lemma halfConstrainedBulk_bounds {n : ℕ} (hn : 2 ≤ n) (β : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Real.exp (-|β| * ρ * n) * ((ρ * n) ^ (n - 1) * (((2 : ℝ) ^ n - 2) / ((n - 1).factorial : ℝ)))
      ≤ halfConstrainedBulk n β ρ ∧ halfConstrainedBulk n β ρ ≤
      Real.exp (|β| * ρ * n) * ((ρ * n) ^ (n - 1) * (((2 : ℝ) ^ n - 2) / ((n - 1).factorial : ℝ)))
    := by
  have hρn : 0 < ρ * n := mul_pos hρ (Nat.cast_pos.mpr (by omega))
  have hzero : ∫ M in Ioo (-(ρ * n)) (ρ * n), microPartitionFn n M (ρ * n) =
      (ρ * n) ^ (n - 1) * (((2 : ℝ) ^ n - 2) / ((n - 1).factorial : ℝ)) := by
    have hsub := setIntegral_Ioo_comp_mul_left (a := -1) (b := 1) (by norm_num) hρn
      (fun M : ℝ ↦ microPartitionFn n M (ρ * n))
    rw [mul_neg_one, mul_one] at hsub
    rw [show ∫ M in Ioo (-(ρ * n)) (ρ * n), microPartitionFn n M (ρ * n) =
        (ρ * n) * ∫ u in Ioo (-1 : ℝ) 1, microPartitionFn n ((ρ * n) * u) (ρ * n) by
          rw [hsub, ← mul_assoc, mul_inv_cancel₀ hρn.ne', one_mul],
      show ∫ u in Ioo (-1 : ℝ) 1, microPartitionFn n ((ρ * n) * u) (ρ * n) =
        (ρ * n) ^ (n - 2) * ∫ u in Ioo (-1 : ℝ) 1, microPartitionFn n u 1 by
          rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
            simpa [mul_one] using microPartitionFn_smul hn hρn
              (mem_domainA_iff.mpr ⟨zero_lt_one, abs_lt.mpr hu⟩),
      ← mul_assoc, ← pow_succ', show n - 2 + 1 = n - 1 by omega,
      setIntegral_congr_set Ioo_ae_eq_Icc, integral_microPartitionFn_unit hn]
  have hint0 : IntegrableOn (fun M : ℝ ↦ microPartitionFn n M (ρ * n))
      (Ioo (-(ρ * n)) (ρ * n)) volume := by
    simpa using integrableOn_exp_mul_microPartitionFn_Ioo hn 0 hρn
  have hintβ := integrableOn_exp_mul_microPartitionFn_Ioo hn β hρn
  have hMb : ∀ M ∈ Ioo (-(ρ * n)) (ρ * n), |β * M| ≤ |β| * (ρ * n) := fun M hM ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_lt.mpr hM).le (abs_nonneg _)
  rw [← hzero, halfConstrainedBulk_eq_unscaled (by omega) β hρ]; refine ⟨?_, ?_⟩
  · rw [← integral_const_mul]
    exact setIntegral_mono_on (hint0.const_mul _) hintβ measurableSet_Ioo fun M hM ↦
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hMb M hM)).2]))
        (microPartitionFn_nonneg n M (ρ * n))
  · rw [← integral_const_mul]
    exact setIntegral_mono_on hintβ (hint0.const_mul _) measurableSet_Ioo fun M hM ↦
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hMb M hM)).1]))
        (microPartitionFn_nonneg n M (ρ * n))

private lemma pow_div_factorial_le_exp (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ) ≤ Real.exp n :=
  (Finset.single_le_sum (fun _ _ ↦ by positivity)
    (Finset.mem_range.mpr (by omega : n - 1 < n))).trans
    (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) n)

private lemma bddAbove_scaled_log_halfConstrainedBulk (β : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    BddAbove (Set.range fun n : ℕ ↦ |(n : ℝ)⁻¹ * Real.log (∫ M in Ioo (-(n * ρ)) (n * ρ),
      Real.exp (-β * M) * microPartitionFn n M (n * ρ))|) := by
  let f : ℕ → ℝ := fun n ↦ |(n : ℝ)⁻¹ * Real.log (∫ M in Ioo (-(n * ρ)) (n * ρ),
    Real.exp (-β * M) * microPartitionFn n M (n * ρ))|
  refine ⟨max (max (f 0) (f 1)) (|β| * ρ + |Real.log ρ| + 1 + Real.log 2), ?_⟩
  rintro _ ⟨n, rfl⟩; change f n ≤ _; by_cases hn2 : 2 ≤ n
  · refine le_trans ?_ (le_max_right _ _); dsimp only [f]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [mul_comm (n : ℝ) ρ, ← halfConstrainedBulk_eq_unscaled (by omega) β hρ]
    obtain ⟨hlb, hub⟩ := halfConstrainedBulk_bounds hn2 β hρ
    have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ n - 2 := by
      linarith [(show (4 : ℝ) = 2 ^ 2 by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) hn2)]
    have hfac : 1 ≤ (n : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ) :=
      (one_le_div (Nat.cast_pos.mpr (Nat.factorial_pos _))).mpr (by
        exact_mod_cast (Nat.factorial_le_pow (n - 1)).trans (Nat.pow_le_pow_left (by omega) _))
    have hc_lo : 1 ≤ (n : ℝ) ^ (n - 1) * (((2 : ℝ) ^ n - 2) / ((n - 1).factorial : ℝ)) := by
      rw [mul_div_assoc', ← div_mul_eq_mul_div]
      linarith [mul_le_mul hfac hpow2 (by norm_num) (by positivity)]
    have hc_hi : (n : ℝ) ^ (n - 1) * (((2 : ℝ) ^ n - 2) / ((n - 1).factorial : ℝ)) ≤
        Real.exp n * (2 : ℝ) ^ n := by
      rw [mul_div_assoc', ← div_mul_eq_mul_div]
      exact mul_le_mul (pow_div_factorial_le_exp n (by omega)) (by linarith) (by linarith)
        (Real.exp_pos _).le
    have hbulk_lo : Real.exp (-|β| * ρ * n) * ρ ^ (n - 1) ≤ halfConstrainedBulk n β ρ := by
      refine le_trans ?_ hlb; rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith [pow_pos hρ (n - 1)]) (Real.exp_pos _).le
    have hbulk_hi : halfConstrainedBulk n β ρ ≤
        Real.exp (|β| * ρ * n) * (ρ ^ (n - 1) * (Real.exp n * (2 : ℝ) ^ n)) := by
      refine le_trans hub ?_; rw [mul_pow, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc_hi (pow_nonneg hρ.le _))
        (Real.exp_pos _).le
    have hlog_lo := Real.log_le_log (by positivity) hbulk_lo
    have hlog_hi := Real.log_le_log (lt_of_lt_of_le (by positivity) hbulk_lo) hbulk_hi
    rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hρ _).ne', Real.log_exp, Real.log_pow] at hlog_lo
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity),
      Real.log_mul (pow_pos hρ _).ne' (by positivity),
      Real.log_mul (Real.exp_pos _).ne' (by positivity),
      Real.log_exp, Real.log_exp, Real.log_pow, Real.log_pow] at hlog_hi
    have hrat : |(((n - 1 : ℕ) : ℝ) / (n : ℝ)) * Real.log ρ| ≤ |Real.log ρ| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]; exact mul_le_of_le_one_left (abs_nonneg _)
        ((div_le_one hn_pos).mpr (by exact_mod_cast Nat.sub_le n 1))
    rw [abs_le]; constructor
    · have h := mul_le_mul_of_nonneg_left hlog_lo (inv_nonneg.mpr hn_pos.le)
      rw [show (n : ℝ)⁻¹ * (-|β| * ρ * n + (n - 1 : ℕ) * Real.log ρ) =
        -|β| * ρ + (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * Real.log ρ by field_simp [hn_pos.ne']] at h
      linarith [(abs_le.mp hrat).1, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    · have h := mul_le_mul_of_nonneg_left hlog_hi (inv_nonneg.mpr hn_pos.le)
      rw [show (n : ℝ)⁻¹ * (|β| * ρ * n + ((n - 1 : ℕ) * Real.log ρ + (n + n * Real.log 2))) =
        |β| * ρ + (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * Real.log ρ + 1 + Real.log 2 by
        field_simp [hn_pos.ne']; ring] at h
      linarith [(abs_le.mp hrat).2]
  · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)

/-! #### 1D Free Energy Slice and Variational Duality -/

private lemma mem_domainA_of_abs_lt {β μ : ℝ} (h : |β| < μ) : (β, μ) ∈ domainA :=
  mem_domainA_iff.mpr ⟨lt_of_le_of_lt (abs_nonneg β) h, h⟩

private lemma inner_prodToE2_eq (a b c d : ℝ) :
    ⟪prodToE2 (a, b), prodToE2 (c, d)⟫_ℝ = a * c + b * d := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    prodToE2_apply_zero, prodToE2_apply_one]; ring

private lemma continuous_coord0 : Continuous (fun t : EuclideanSpace ℝ (Fin 1) ↦ t 0) :=
  (continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ))

private noncomputable def freeEnergySlice (β : ℝ) (t : EuclideanSpace ℝ (Fin 1)) : EReal :=
  grandCanonicalFreeEnergy (prodToE2 (β, t 0))

private lemma freeEnergySlice_of_gt (β : ℝ) {t : EuclideanSpace ℝ (Fin 1)} (ht : |β| < t 0) :
    freeEnergySlice β t = (Real.log (grandCanonicalZ β (t 0)) : EReal) :=
  grandCanonicalFreeEnergy_prodToE2 (mem_domainA_of_abs_lt ht)

private lemma freeEnergySlice_of_le (β : ℝ) {t : EuclideanSpace ℝ (Fin 1)} (ht : t 0 ≤ |β|) :
    freeEnergySlice β t = ⊤ :=
  grandCanonicalFreeEnergy_of_notMem (by
    rw [mem_domainAE2_iff, prodToE2_apply_zero, prodToE2_apply_one, mem_domainA_iff]
    exact fun ⟨_, h⟩ ↦ not_lt_of_ge ht h)

private lemma effDom_freeEnergySlice (β : ℝ) :
    {t : EuclideanSpace ℝ (Fin 1) | freeEnergySlice β t ≠ ⊤} = {t | |β| < t 0} := by
  ext t; simp only [mem_ofPred_eq]; by_cases ht : |β| < t 0
  · simp [ht, freeEnergySlice_of_gt β ht]
  · simp [ht, freeEnergySlice_of_le β (not_lt.mp ht)]

private lemma inGamma0_freeEnergySlice (β : ℝ) :
    VariationalAnalysis.InGamma0 (freeEnergySlice β) := by
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := fun t ↦ prodToE2 (β, t 0)
  have hg_aff : ∀ (x y : EuclideanSpace ℝ (Fin 1)) (a b : ℝ), a + b = 1 →
      g (a • x + b • y) = a • g x + b • g y := fun x y a b hab ↦ by
    ext i; fin_cases i
    · change prodToE2 (β, _) 0 = a * prodToE2 (β, _) 0 + b * prodToE2 (β, _) 0
      simp only [prodToE2_apply_zero]; linear_combination -β * hab
    · simp [g]
  rw [VariationalAnalysis.inGamma0_iff, VariationalAnalysis.isProperPotential_iff]
  refine ⟨⟨fun t ↦ inGamma0_grandCanonicalFreeEnergy.ne_bot (g t), ⟨WithLp.toLp 2 ![|β| + 1], by
      rw [freeEnergySlice_of_gt β (by simp)]; exact EReal.coe_ne_top _⟩⟩,
    inGamma0_grandCanonicalFreeEnergy.lowerSemicontinuous.comp
      (prodToE2.continuous.comp (continuous_const.prodMk continuous_coord0)),
    fun ⟨x, r⟩ hx ⟨y, s⟩ hy a b ha hb hab ↦ by
      change grandCanonicalFreeEnergy (g (a • x + b • y)) ≤ ((a * r + b * s : ℝ) : EReal)
      rw [hg_aff x y a b hab]; exact inGamma0_grandCanonicalFreeEnergy.convex_epigraph
        (show (g x, r) ∈ _ from hx) (show (g y, s) ∈ _ from hy) ha hb hab⟩

private lemma hasDerivAt_log_grandCanonicalZ (β : ℝ) {μ : ℝ} (hμ : |β| < μ) :
    HasDerivAt (fun w : ℝ ↦ Real.log (grandCanonicalZ β w))
      (-(((μ + β) ^ 2)⁻¹ + ((μ - β) ^ 2)⁻¹) / grandCanonicalZ β μ) μ := by
  have hd1 : HasDerivAt (fun w : ℝ ↦ (w + β)⁻¹) (-((μ + β) ^ 2)⁻¹) μ := by
    simpa [neg_div, one_div] using
      HasDerivAt.fun_inv ((hasDerivAt_id' μ).add_const β) (by linarith [(abs_lt.mp hμ).1])
  have hd2 : HasDerivAt (fun w : ℝ ↦ (w - β)⁻¹) (-((μ - β) ^ 2)⁻¹) μ := by
    simpa [neg_div, one_div] using
      HasDerivAt.fun_inv ((hasDerivAt_id' μ).sub_const β) (by linarith [(abs_lt.mp hμ).2])
  have hdZ : HasDerivAt (grandCanonicalZ β) (-(((μ + β) ^ 2)⁻¹ + ((μ - β) ^ 2)⁻¹)) μ := by
    rw [show grandCanonicalZ β = fun w ↦ (w + β)⁻¹ + (w - β)⁻¹ from
      funext (grandCanonicalZ_apply β)]
    convert hd1.add hd2 using 1; ring
  exact hdZ.log (grandCanonicalZ_pos (mem_domainA_of_abs_lt hμ)).ne'

private lemma hasGradientAt_freeEnergySlice (β : ℝ) {t : EuclideanSpace ℝ (Fin 1)}
    (ht : |β| < t 0) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ (freeEnergySlice β w).toReal)
      (WithLp.toLp 2 ![-(((t 0 + β) ^ 2)⁻¹ + ((t 0 - β) ^ 2)⁻¹) / grandCanonicalZ β (t 0)]) t := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap
  have hcomp := (hasDerivAt_log_grandCanonicalZ β ht).comp_hasFDerivAt t L.hasFDerivAt
  have hev : (fun w : EuclideanSpace ℝ (Fin 1) ↦ (freeEnergySlice β w).toReal) =ᶠ[𝓝 t]
      (fun w : ℝ ↦ Real.log (grandCanonicalZ β w)) ∘ L :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_coord0).mem_nhds ht)
      fun w hw ↦ by dsimp only [Function.comp_apply, L]; rw [freeEnergySlice_of_gt β hw]; rfl
  rw [hasGradientAt_iff_hasFDerivAt]; refine (hcomp.congr_of_eventuallyEq hev).congr_fderiv ?_
  ext v; simp only [smul_apply, L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_one,
    RCLike.inner_apply, conj_trivial, smul_eq_mul, Matrix.cons_val_zero]
  change _ * v 0 = v 0 * _; ring

private lemma neg_deriv_freeEnergySlice_lower {β μ : ℝ} (hμ : |β| < μ) :
    (2 * (μ - |β|))⁻¹ ≤ (((μ + β) ^ 2)⁻¹ + ((μ - β) ^ 2)⁻¹) / grandCanonicalZ β μ := by
  have h1 : 0 < μ + β := by linarith [(abs_lt.mp hμ).1]
  have h2 : 0 < μ - β := by linarith [(abs_lt.mp hμ).2]
  have hmax : max (μ + β)⁻¹ (μ - β)⁻¹ / 2 ≤
      (((μ + β) ^ 2)⁻¹ + ((μ - β) ^ 2)⁻¹) / grandCanonicalZ β μ := by
    rw [grandCanonicalZ_apply, ← inv_pow, ← inv_pow,
      div_le_div_iff₀ (by norm_num) (add_pos (inv_pos.mpr h1) (inv_pos.mpr h2))]
    rcases le_total (μ + β)⁻¹ (μ - β)⁻¹ with hle | hle
    · rw [max_eq_right hle]; nlinarith
    · rw [max_eq_left hle]; nlinarith
  have hinv_eq : (μ - |β|)⁻¹ = max (μ + β)⁻¹ (μ - β)⁻¹ := by
    rw [show μ - |β| = min (μ + β) (μ - β) from by
      rcases le_total 0 β with hβ | hβ
      · rw [abs_of_nonneg hβ, min_eq_right (by linarith)]
      · rw [abs_of_nonpos hβ, min_eq_left (by linarith)]; ring]
    rcases le_total (μ + β) (μ - β) with hle | hle
    · rw [min_eq_left hle, max_eq_left ((inv_le_inv₀ h2 h1).mpr hle)]
    · rw [min_eq_right hle, max_eq_right ((inv_le_inv₀ h1 h2).mpr hle)]
  rw [mul_inv, mul_comm, ← div_eq_mul_inv, hinv_eq]; exact hmax

private lemma isEssentiallySmooth_freeEnergySlice (β : ℝ) :
    VariationalAnalysis.IsEssentiallySmooth (freeEnergySlice β) := by
  have hopen : IsOpen {t : EuclideanSpace ℝ (Fin 1) | |β| < t 0} :=
    isOpen_lt continuous_const continuous_coord0
  refine VariationalAnalysis.IsRockafellarEssentiallySmooth.isEssentiallySmooth ?_
    (inGamma0_freeEnergySlice β)
  rw [VariationalAnalysis.isRockafellarEssentiallySmooth_iff, effDom_freeEnergySlice,
    hopen.interior_eq]
  refine ⟨⟨WithLp.toLp 2 ![|β| + 1], by simp⟩,
    fun t ht ↦ (hasGradientAt_freeEnergySlice β ht).differentiableAt, fun x hx u hu hu_tend ↦ ?_⟩
  have hx0 : x 0 = |β| := le_antisymm (not_lt.mp (by simpa [hopen.interior_eq] using hx.2))
    (closure_minimal (show {t : EuclideanSpace ℝ (Fin 1) | |β| < t 0} ⊆ {t | |β| ≤ t 0} from
      fun _ ht ↦ show |β| ≤ _ from le_of_lt ht) (isClosed_le continuous_const continuous_coord0)
      hx.1)
  have hu0 : Tendsto (fun n ↦ u n 0 - |β|) atTop (𝓝 0) := by
    simpa [hx0] using (continuous_coord0.continuousAt.tendsto.comp hu_tend).sub
      (tendsto_const_nhds (x := |β|))
  rw [Filter.tendsto_atTop]; intro M
  filter_upwards [Eventually.of_forall fun n ↦ sub_pos.mpr (hu n),
    hu0.eventually (Iio_mem_nhds (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * (max M 0 + 1))))]
    with n hpos hlt
  rw [(hasGradientAt_freeEnergySlice β (hu n)).gradient, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs,
    Matrix.cons_val_zero, neg_div, abs_neg]
  rw [abs_of_nonneg (div_nonneg (by positivity)
    (grandCanonicalZ_pos (mem_domainA_of_abs_lt (hu n))).le)]
  have hinv : max M 0 + 1 ≤ (2 * (u n 0 - |β|))⁻¹ :=
    (le_inv_comm₀ (by positivity) (by positivity)).mpr (by
      rw [show (2 * (max M 0 + 1))⁻¹ = (2 : ℝ)⁻¹ * (max M 0 + 1)⁻¹ by rw [mul_inv]] at hlt
      linarith)
  exact (le_trans (by linarith [le_max_left M 0]) hinv).trans
    (neg_deriv_freeEnergySlice_lower (hu n))

private lemma image_neg_gradient_freeEnergySlice (β : ℝ) :
    (fun z : EuclideanSpace ℝ (Fin 1) ↦ -gradient (fun w ↦ (freeEnergySlice β w).toReal) z) ''
        {t : EuclideanSpace ℝ (Fin 1) | |β| < t 0} = {x | 0 < x 0} := by
  let h : ℝ → ℝ := fun μ ↦ (((μ + β) ^ 2)⁻¹ + ((μ - β) ^ 2)⁻¹) / grandCanonicalZ β μ
  have hh_cont : ContinuousOn h (Ioi |β|) := by
    have h1 : ∀ μ ∈ Ioi |β|, μ + β ≠ 0 := fun μ hμ ↦ by linarith [(abs_lt.mp hμ).1]
    have h2 : ∀ μ ∈ Ioi |β|, μ - β ≠ 0 := fun μ hμ ↦ by linarith [(abs_lt.mp hμ).2]
    exact ((ContinuousOn.inv₀ ((continuousOn_id.add continuousOn_const).pow 2)
        fun μ hμ ↦ pow_ne_zero 2 (h1 μ hμ)).add
      (ContinuousOn.inv₀ ((continuousOn_id.sub continuousOn_const).pow 2)
        fun μ hμ ↦ pow_ne_zero 2 (h2 μ hμ))).div
      (((ContinuousOn.inv₀ (continuousOn_id.add continuousOn_const) h1).add
        (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) h2)).congr
        fun μ _ ↦ grandCanonicalZ_apply β μ)
      fun μ hμ ↦ (grandCanonicalZ_pos (mem_domainA_of_abs_lt hμ)).ne'
  have hh_surj : ∀ r : ℝ, 0 < r → ∃ μ : ℝ, |β| < μ ∧ h μ = r := fun r hr ↦ by
    let μ₁ : ℝ := |β| + (2 * (r + 1))⁻¹
    have hμ₁ : |β| < μ₁ := lt_add_of_pos_right _ (inv_pos.mpr (by positivity))
    have hge : r < h μ₁ := by
      have : (2 * (μ₁ - |β|))⁻¹ = r + 1 := by
        dsimp [μ₁]; rw [add_sub_cancel_left]; field_simp [(by positivity : r + 1 ≠ 0)]
      linarith [neg_deriv_freeEnergySlice_lower hμ₁]
    let μ₂ : ℝ := max (μ₁ + 1) (|β| + 2 / r + 1)
    have hμ₂ : |β| < μ₂ := lt_of_lt_of_le hμ₁ (le_trans (by linarith) (le_max_left _ _))
    have hle : h μ₂ < r := by
      have h1 : 0 < μ₂ + β := by linarith [(abs_lt.mp hμ₂).1]
      have h2 : 0 < μ₂ - β := by linarith [(abs_lt.mp hμ₂).2]
      have hbound : h μ₂ ≤ (μ₂ + β)⁻¹ + (μ₂ - β)⁻¹ := by
        dsimp only [h]; rw [grandCanonicalZ_apply, ← inv_pow, ← inv_pow]
        exact (div_le_iff₀ (add_pos (inv_pos.mpr h1) (inv_pos.mpr h2))).mpr
          (by nlinarith [inv_pos.mpr h1, inv_pos.mpr h2])
      have hinv_lt : 2 * (μ₂ - |β|)⁻¹ < r := by
        rw [← div_eq_mul_inv, div_lt_iff₀ (sub_pos.mpr hμ₂)]
        linarith [(div_lt_iff₀ hr).mp (show 2 / r < μ₂ - |β| by
          linarith [le_max_right (μ₁ + 1) (|β| + 2 / r + 1)])]
      linarith [(inv_le_inv₀ h1 (sub_pos.mpr hμ₂)).mpr (by linarith [neg_abs_le β]),
        (inv_le_inv₀ h2 (sub_pos.mpr hμ₂)).mpr (by linarith [le_abs_self β])]
    have hIcc : Icc μ₁ μ₂ ⊆ Ioi |β| := fun _ hμ ↦ lt_of_lt_of_le hμ₁ hμ.1
    obtain ⟨μ, hμ_mem, hμ_eq⟩ := intermediate_value_Icc'
      (le_trans (by linarith) (le_max_left _ _)) (hh_cont.mono hIcc) ⟨hle.le, hge.le⟩
    exact ⟨μ, hIcc hμ_mem, hμ_eq⟩
  ext x; simp only [mem_image, mem_ofPred_eq]; constructor
  · rintro ⟨z, hz, rfl⟩
    rw [(hasGradientAt_freeEnergySlice β hz).gradient, show (-WithLp.toLp 2
      ![-(((z 0 + β) ^ 2)⁻¹ + ((z 0 - β) ^ 2)⁻¹) / grandCanonicalZ β (z 0)] :
        EuclideanSpace ℝ (Fin 1)) 0 = h (z 0) by
          simp only [PiLp.neg_apply, Matrix.cons_val_zero, h]; ring]
    exact lt_of_lt_of_le (inv_pos.mpr (by linarith)) (neg_deriv_freeEnergySlice_lower hz)
  · intro hx; obtain ⟨μ, hμ, hμ_eq⟩ := hh_surj (x 0) hx
    refine ⟨WithLp.toLp 2 ![μ], by simpa using hμ, ?_⟩
    rw [(hasGradientAt_freeEnergySlice β (by simpa using hμ)).gradient]; ext i; fin_cases i
    change -(-(((μ + β) ^ 2)⁻¹ + ((μ - β) ^ 2)⁻¹) / grandCanonicalZ β μ) = x 0
    rw [← hμ_eq]; dsimp only [h]; ring

private lemma bddAbove_sub_mul (β : ℝ) :
    BddAbove ((fun m : ℝ ↦ limitEntropyUnit m - β * m) '' Icc (-1 : ℝ) 1) :=
  (isCompact_Icc.image_of_continuousOn
    (continuousOn_limitEntropyUnit.sub (continuous_const.mul continuous_id).continuousOn)).bddAbove

private lemma sInf_freeEnergySlice_eq_sSup_unit (β : ℝ) :
    sInf {r : ℝ | ∃ t : EuclideanSpace ℝ (Fin 1),
        freeEnergySlice β t ≠ ⊤ ∧ r = ⟪t, WithLp.toLp 2 ![1]⟫_ℝ + (freeEnergySlice β t).toReal} =
      sSup ((fun m : ℝ ↦ limitEntropyUnit m - β * m) '' Icc (-1 : ℝ) 1) := by
  let S : Set ℝ := {r : ℝ | ∃ t : EuclideanSpace ℝ (Fin 1),
    freeEnergySlice β t ≠ ⊤ ∧ r = ⟪t, WithLp.toLp 2 ![1]⟫_ℝ + (freeEnergySlice β t).toReal}
  let M : ℝ := sSup ((fun m : ℝ ↦ limitEntropyUnit m - β * m) '' Icc (-1 : ℝ) 1)
  have hlb : ∀ r ∈ S, M ≤ r := by
    rintro r ⟨t, ht_top, rfl⟩
    have ht_gt : |β| < t 0 := by
      have h : t ∈ {z | freeEnergySlice β z ≠ ⊤} := ht_top; rwa [effDom_freeEnergySlice] at h
    rw [show ⟪t, WithLp.toLp 2 ![1]⟫_ℝ = t 0 by simp [PiLp.inner_apply],
      freeEnergySlice_of_gt β ht_gt, EReal.toReal_coe]
    refine csSup_le ((nonempty_Icc.mpr (by norm_num)).image _) fun _ ⟨m, hm, hm_eq⟩ ↦ ?_
    subst hm_eq; dsimp only
    have hle_conj := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      grandCanonicalFreeEnergy (prodToE2 (β, t 0)) (-prodToE2 (m, 1))
    rw [innerₗ_apply_apply, inner_neg_right, inner_prodToE2_eq,
      grandCanonicalFreeEnergy_prodToE2 (mem_domainA_of_abs_lt ht_gt)] at hle_conj
    rcases lt_or_eq_of_le (abs_le.mpr hm) with hlt | heq
    · rw [fenchelConjugate_grandCanonicalFreeEnergy_eq (mem_domainA_iff.mpr ⟨zero_lt_one, hlt⟩),
        ← EReal.coe_sub, ← EReal.coe_one, ← EReal.coe_add, ← EReal.coe_neg,
        EReal.coe_le_coe_iff] at hle_conj; rw [limitEntropyUnit_apply]; linarith
    · rw [fenchelConjugate_grandCanonicalFreeEnergy_boundary
          (mem_domainABoundary_iff.mpr ⟨zero_lt_one, heq⟩),
        Real.log_one, add_zero, ← EReal.coe_sub, ← EReal.coe_neg, EReal.coe_le_coe_iff] at hle_conj
      rw [limitEntropyUnit_eq_limitEntropy, limitEntropy_boundary zero_lt_one heq, Real.log_one,
        add_zero]; linarith
  have hex : ∃ r ∈ S, r ≤ M := by
    obtain ⟨t, ht_gt, ht_grad⟩ := (image_neg_gradient_freeEnergySlice β).symm.subset
      (show (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) ∈ {x | 0 < x 0} by simp)
    let μ : ℝ := t 0; have hμ_gt : |β| < μ := ht_gt; have hA := mem_domainA_of_abs_lt hμ_gt
    have hμ_eq : (((μ + β) ^ 2)⁻¹ + ((μ - β) ^ 2)⁻¹) / grandCanonicalZ β μ = 1 := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) ht_grad
      dsimp only at h0; rw [(hasGradientAt_freeEnergySlice β hμ_gt).gradient] at h0
      simp only [PiLp.neg_apply, Matrix.cons_val_zero] at h0; rwa [neg_div, neg_neg] at h0
    let m : ℝ := -(2 * β) / (μ ^ 2 - β ^ 2)
    have hρ_eq : (μ ^ 2 + β ^ 2) / (μ * (μ ^ 2 - β ^ 2)) = 1 := by
      have h1 : 0 < μ + β := by linarith [(abs_lt.mp hμ_gt).1]
      have h2 : 0 < μ - β := by linarith [(abs_lt.mp hμ_gt).2]
      rw [← hμ_eq, grandCanonicalZ_eq_two_mul_div hA]
      field_simp [h1.ne', h2.ne', (mem_domainA_iff.mp hA).1.ne', (by nlinarith : μ ^ 2 - β ^ 2 ≠ 0)]
      ring
    have hgrad2 : -gradient (fun w ↦ (grandCanonicalFreeEnergy w).toReal) (prodToE2 (β, μ)) =
        prodToE2 (m, 1) := by
      rw [gradient_grandCanonicalFreeEnergy hA]; ext i; fin_cases i
      · change -(prodToE2 _ 0) = prodToE2 _ 0; simp only [prodToE2_apply_zero, m]; ring
      · change -(prodToE2 _ 1) = prodToE2 _ 1
        simp only [prodToE2_apply_one]; rw [neg_div, neg_neg, hρ_eq]
    have hAE2 : prodToE2 (β, μ) ∈ domainAE2 :=
      mem_domainAE2_iff.mpr (by rw [prodToE2_apply_zero, prodToE2_apply_one]; exact hA)
    have hmA : (m, (1 : ℝ)) ∈ domainA := by
      simpa using mem_domainAE2_iff.mp (show prodToE2 (m, 1) ∈ domainAE2 by
        rw [← hgrad2, ← image_neg_gradient_grandCanonicalFreeEnergy]; exact mem_image_of_mem _ hAE2)
    have hsubdiff : -prodToE2 (m, 1) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          grandCanonicalFreeEnergy (prodToE2 (β, μ)) :=
      TauCeti.mem_subdifferential_of_hasFDerivAt (innerₗ _)
        inGamma0_grandCanonicalFreeEnergy.convex_epigraph inGamma0_grandCanonicalFreeEnergy.ne_bot
        (by rw [grandCanonicalFreeEnergy_prodToE2 hA]; exact EReal.coe_ne_top _) (by
          have hd := (differentiableAt_grandCanonicalFreeEnergy hAE2).hasGradientAt
          rw [show gradient (fun w ↦ (grandCanonicalFreeEnergy w).toReal) (prodToE2 (β, μ)) =
            -prodToE2 (m, 1) by rw [← hgrad2, neg_neg]] at hd; exact hd.hasFDerivAt)
        fun _ ↦ by rw [InnerProductSpace.toDual_apply_apply, innerₗ_apply_apply, real_inner_comm]
    have heq_conj := TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ _) hsubdiff
    rw [fenchelConjugate_grandCanonicalFreeEnergy_eq hmA, innerₗ_apply_apply, inner_neg_right,
      inner_prodToE2_eq, grandCanonicalFreeEnergy_prodToE2 hA, ← EReal.coe_sub, ← EReal.coe_one,
      ← EReal.coe_add, ← EReal.coe_neg, EReal.coe_eq_coe_iff] at heq_conj
    refine ⟨μ + Real.log (grandCanonicalZ β μ),
      ⟨t, by rw [freeEnergySlice_of_gt β hμ_gt]; exact EReal.coe_ne_top _, by
        rw [freeEnergySlice_of_gt β hμ_gt, EReal.toReal_coe]; simp [μ, PiLp.inner_apply]⟩, ?_⟩
    rw [show μ + Real.log (grandCanonicalZ β μ) = limitEntropyUnit m - β * m by
      rw [limitEntropyUnit_apply]; linarith]
    exact le_csSup (bddAbove_sub_mul β)
      (mem_image_of_mem _ (abs_le.mp (mem_domainA_iff.mp hmA).2.le))
  obtain ⟨r₀, hr₀S, hr₀M⟩ := hex
  exact le_antisymm ((csInf_le ⟨M, hlb⟩ hr₀S).trans hr₀M) (le_csInf ⟨r₀, hr₀S⟩ hlb)

private lemma lintegral_laplace_halfConstrainedBulk {n : ℕ} (hn : 2 ≤ n) (β μ : ℝ) :
    (∫⁻ X in {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0},
      ENNReal.ofReal (Real.exp (-⟪WithLp.toLp 2 ![μ], X⟫_ℝ) *
        ∫ M in Ioo (-(X 0)) (X 0), Real.exp (-β * M) * microPartitionFn n M (X 0))) =
      ∫⁻ p in domainA,
        ENNReal.ofReal (Real.exp (-β * p.1 - μ * p.2) * microPartitionFn n p.1 p.2) := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toHomeomorph.toMeasurableEquiv.trans
      (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he_mp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  let G : ℝ × ℝ → ℝ≥0∞ := domainA.indicator
    (fun p ↦ ENNReal.ofReal (Real.exp (-β * p.1 - μ * p.2) * microPartitionFn n p.1 p.2))
  have hG_meas : Measurable G :=
    (ENNReal.measurable_ofReal.comp ((Real.continuous_exp.measurable.comp
      ((measurable_const.mul measurable_fst).sub (measurable_const.mul measurable_snd))).mul
      (measurable_microPartitionFn n))).indicator isOpen_domainA.measurableSet
  calc _ = ∫⁻ R in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-μ * R) *
            ∫ M in Ioo (-R) R, Real.exp (-β * M) * microPartitionFn n M R) := by
        rw [show {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0} = e ⁻¹' Ioi (0 : ℝ) from rfl,
          ← he_mp.setLIntegral_comp_preimage_emb e.measurableEmbedding]
        refine setLIntegral_congr_fun (measurableSet_Ioi.preimage e.measurable) fun X _ ↦ ?_
        rw [show -⟪WithLp.toLp 2 ![μ], X⟫_ℝ = -μ * e X from by
          change -(⟪WithLp.toLp 2 ![μ], X⟫_ℝ) = -μ * X 0
          simp only [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial,
            Matrix.cons_val_zero]; ring]; rfl
    _ = ∫⁻ R in Ioi (0 : ℝ), ∫⁻ M in Ioo (-R) R,
          ENNReal.ofReal (Real.exp (-β * M - μ * R) * microPartitionFn n M R) :=
        setLIntegral_congr_fun measurableSet_Ioi fun R hR ↦ by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
            ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_microPartitionFn_Ioo hn β hR)
              (ae_of_all _ fun M ↦ mul_nonneg (Real.exp_pos _).le (microPartitionFn_nonneg n M R)),
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact setLIntegral_congr_fun measurableSet_Ioo fun M _ ↦ by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
            congr 2; ring
    _ = ∫⁻ R : ℝ, ∫⁻ M : ℝ, G (M, R) ∂volume ∂volume := by
        rw [← lintegral_indicator measurableSet_Ioi]; refine lintegral_congr fun R ↦ ?_
        by_cases hR : 0 < R
        · rw [Set.indicator_of_mem hR, ← lintegral_indicator measurableSet_Ioo]
          refine lintegral_congr fun M ↦ ?_; by_cases hM : M ∈ Ioo (-R) R
          · simp [G, hM, mem_domainA_iff.mpr ⟨hR, abs_lt.mpr hM⟩]
          · simp [G, hM, show (M, R) ∉ domainA from fun h ↦ hM (abs_lt.mp (mem_domainA_iff.mp h).2)]
        · rw [Set.indicator_of_notMem hR]; symm
          exact (lintegral_eq_zero_iff (hG_meas.comp (measurable_id.prodMk measurable_const))).mpr
            (ae_of_all _ fun M ↦ by
              simp [G, show (M, R) ∉ domainA from fun h ↦ hR (mem_domainA_iff.mp h).1])
    _ = _ := by
        rw [lintegral_lintegral_swap (f := fun R M ↦ G (M, R))
            (hG_meas.comp measurable_swap).aemeasurable,
          ← MeasureTheory.lintegral_prod G hG_meas.aemeasurable, ← Measure.volume_eq_prod,
          lintegral_indicator isOpen_domainA.measurableSet]

private lemma laplace_pos_and_integrable {n : ℕ} (hn : 2 ≤ n) {β μ : ℝ} (h : (β, μ) ∈ domainA) :
    IntegrableOn (fun p : ℝ × ℝ ↦ Real.exp (-β * p.1 - μ * p.2) * microPartitionFn n p.1 p.2)
        domainA ∧
      0 < ∫ p in domainA, Real.exp (-β * p.1 - μ * p.2) * microPartitionFn n p.1 p.2 := by
  have h1 : 0 < (μ + β)⁻¹ := inv_pos.mpr (by linarith [(abs_lt.mp (mem_domainA_iff.mp h).2).1])
  have h2 : 0 < (μ - β)⁻¹ := inv_pos.mpr (by linarith [(abs_lt.mp (mem_domainA_iff.mp h).2).2])
  have hpos : 0 < grandCanonicalZ β μ ^ n - (μ + β)⁻¹ ^ n - (μ - β)⁻¹ ^ n := by
    rw [grandCanonicalZ_apply]
    suffices (μ + β)⁻¹ ^ n + (μ - β)⁻¹ ^ n < ((μ + β)⁻¹ + (μ - β)⁻¹) ^ n by linarith
    induction n, hn using Nat.le_induction with
    | base => nlinarith
    | succ k hk ih =>
      rw [pow_succ', pow_succ', pow_succ']
      nlinarith [mul_lt_mul_of_pos_left ih (add_pos h1 h2), pow_pos h1 k, pow_pos h2 k]
  have hl := laplaceMicroPartitionFn hn h
  exact ⟨by by_contra hnot; rw [integral_undef hnot] at hl; linarith, by rw [hl]; exact hpos⟩

/-- Limiting specific free energy of the bulk integral `halfConstrainedBulk n β 1`
(`main.tex:1343-1352`). -/
theorem tendsto_halfConstrainedBulk_freeEnergy (β : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (halfConstrainedBulk n β 1)) atTop
      (𝓝 (sSup ((fun m : ℝ ↦ limitEntropyUnit m - β * m) '' Icc (-1 : ℝ) 1))) := by
  let C : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 < x 0}
  let B : Set (EuclideanSpace ℝ (Fin 1)) := {t | |β| < t 0}
  let Z : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun n X ↦
    ∫ M in Ioo (-(X 0)) (X 0), Real.exp (-β * M) * microPartitionFn n M (X 0)
  have hC_conv : Convex ℝ C := fun x hx y hy a b ha hb hab ↦ by
    change 0 < a * x 0 + b * y 0; rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have : b = 1 := (by linarith); subst this; simpa using (show 0 < y 0 from hy)
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb (le_of_lt hy))
  have hsmul_C : ∀ {c : ℝ}, 0 < c → c • C = C := fun {c} hc ↦ by
    ext X; rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne']
    exact mul_pos_iff_of_pos_left (inv_pos.mpr hc)
  have hZ_lc : ∀ n : ℕ, 2 ≤ n → Convex.LogConcaveOn ((n : ℝ) • C) (Z n) := fun n hn ↦ by
    rw [hsmul_C (Nat.cast_pos.mpr (by omega))]
    exact (logConcaveOn_halfConstrainedBulk hn β).comp_linearMap
      ({ toFun := fun X : EuclideanSpace ℝ (Fin 1) ↦ X 0, map_add' := fun _ _ ↦ rfl,
         map_smul' := fun _ _ ↦ rfl } : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ)
  have hQ_eq : ∀ (n : ℕ), 2 ≤ n → ∀ t : EuclideanSpace ℝ (Fin 1),
      (∫⁻ X in (n : ℝ) • C, ENNReal.ofReal (Real.exp (-⟪t, X⟫_ℝ) * Z n X)) = ∫⁻ p in domainA,
        ENNReal.ofReal (Real.exp (-β * p.1 - t 0 * p.2) * microPartitionFn n p.1 p.2) :=
    fun n hn t ↦ by
      rw [hsmul_C (Nat.cast_pos.mpr (by omega)),
        show t = WithLp.toLp 2 ![t 0] by ext i; fin_cases i; rfl]
      exact lintegral_laplace_halfConstrainedBulk hn β (t 0)
  have hB_sub : B ⊆ {t : EuclideanSpace ℝ (Fin 1) | freeEnergySlice β t ≠ ⊤} := by
    rw [effDom_freeEnergySlice]
  have hpt := tendsto_entropy_of_logConcave_eventually
    ⟨WithLp.toLp 2 ![1], by simp⟩ (isOpen_lt continuous_const continuous_coord0) hC_conv
    ⟨WithLp.toLp 2 ![|β| + 1], by simp⟩ (isOpen_lt continuous_const continuous_coord0)
    (n₀ := 2) (by omega) hZ_lc (fun x hx ↦ by
      simpa [Z, PiLp.smul_apply, smul_eq_mul] using bddAbove_scaled_log_halfConstrainedBulk β hx)
    (fun n hn t ht ↦ by
      rw [hQ_eq n hn t, ← ofReal_integral_eq_lintegral_ofReal
        (laplace_pos_and_integrable hn (mem_domainA_of_abs_lt ht)).1
        (ae_of_all _ fun p ↦ mul_nonneg (Real.exp_pos _).le (microPartitionFn_nonneg n p.1 p.2))]
      exact ENNReal.ofReal_lt_top)
    (fun t ↦ by
      by_cases ht : |β| < t 0
      · have hA := mem_domainA_of_abs_lt ht; rw [freeEnergySlice_of_gt β ht]
        refine (EReal.tendsto_coe.mpr (tendsto_log_laplaceMicroPartitionFn hA)).congr' ?_
        filter_upwards [eventually_ge_atTop 2] with n hn
        obtain ⟨hint, hpos⟩ := laplace_pos_and_integrable hn hA
        rw [hQ_eq n hn t, ← ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun p ↦ mul_nonneg (Real.exp_pos _).le (microPartitionFn_nonneg n p.1 p.2)),
          ENNReal.log_ofReal_of_pos hpos, EReal.coe_mul, EReal.coe_inv]
      · rw [freeEnergySlice_of_le β (not_lt.mp ht)]; refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 2] with n hn
        rw [hQ_eq n hn t, lintegral_laplaceMicroPartitionFn_of_notMem_domainA hn
            (fun h ↦ ht (mem_domainA_iff.mp h).2), ENNReal.log_top, ← EReal.coe_inv,
          EReal.coe_mul_top_of_pos (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))])
    hB_sub (inGamma0_freeEnergySlice β) (isEssentiallySmooth_freeEnergySlice β)
    (image_neg_gradient_freeEnergySlice β) (x := WithLp.toLp 2 ![1]) (by simp)
  have hlim_eq : -(TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (freeEnergySlice β) (-(WithLp.toLp 2 ![1]))).toReal =
      sSup ((fun m : ℝ ↦ limitEntropyUnit m - β * m) '' Icc (-1 : ℝ) 1) := by
    rw [neg_fenchelConjugate_toReal_eq_sInf (inGamma0_freeEnergySlice β) ?_,
      sInf_freeEnergySlice_eq_sSup_unit β]
    obtain ⟨t, htB, ht_grad⟩ := (image_neg_gradient_freeEnergySlice β).symm.subset
      (show (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) ∈ C by simp [C])
    have hsub : -(WithLp.toLp 2 ![1]) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1))) (freeEnergySlice β) t :=
      TauCeti.mem_subdifferential_of_hasFDerivAt (innerₗ _)
        (inGamma0_freeEnergySlice β).convex_epigraph (inGamma0_freeEnergySlice β).ne_bot
        (hB_sub htB) (by
          have hd := (hasGradientAt_freeEnergySlice β htB).differentiableAt.hasGradientAt
          rw [show gradient (fun w ↦ (freeEnergySlice β w).toReal) t = -(WithLp.toLp 2 ![1]) by
            rw [← ht_grad, neg_neg]] at hd; exact hd.hasFDerivAt)
        fun _ ↦ by rw [InnerProductSpace.toDual_apply_apply, innerₗ_apply_apply, real_inner_comm]
    rw [TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ _) hsub,
      freeEnergySlice_of_gt β htB, ← EReal.coe_sub]; exact EReal.coe_ne_top _
  rw [hlim_eq] at hpt; refine hpt.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  dsimp only; rw [halfConstrainedBulk_eq_unscaled hn β zero_lt_one, one_mul]; simp [Z]

/-- Limiting specific free energy of `halfConstrainedPartitionFn n β 1`
(`thm:half-constrained ensemble free energy`, `main.tex:1277-1352`). -/
theorem tendsto_halfConstrainedPartitionFn_freeEnergy (β : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (halfConstrainedPartitionFn n β 1)) atTop
      (𝓝 (sSup ((fun m : ℝ ↦ limitEntropyUnit m - β * m) '' Icc (-1 : ℝ) 1))) := by
  let M : ℝ := sSup ((fun m : ℝ ↦ limitEntropyUnit m - β * m) '' Icc (-1 : ℝ) 1)
  have hbd_le : ∀ {s : ℝ}, |s| = 1 → 1 - β * s ≤ M := fun {s} hs ↦ by
    have h := le_csSup (bddAbove_sub_mul β) (mem_image_of_mem _ (abs_le.mp hs.le))
    rwa [show limitEntropyUnit s = 1 from by
      rcases eq_or_eq_neg_of_abs_eq hs with rfl | rfl <;> simp] at h
  have hbulk := tendsto_halfConstrainedBulk_freeEnergy β
  have hup_lim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log 3 +
      max M ((n : ℝ)⁻¹ * Real.log (halfConstrainedBulk n β 1))) atTop (𝓝 M) := by
    have hmax := (tendsto_const_nhds (x := M)).max hbulk; rw [max_self] at hmax
    simpa only [Function.comp_def, zero_add, zero_mul] using
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (Real.log 3)).add hmax
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbulk hup_lim
    (eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_) (eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_)
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hbulk_pos : 0 < halfConstrainedBulk n β 1 := by
      rw [halfConstrainedBulk_eq_unscaled (by omega) β zero_lt_one, one_mul]
      exact integral_exp_mul_microPartitionFn_pos hn β hn_pos
    refine mul_le_mul_of_nonneg_left (Real.log_le_log hbulk_pos ?_) (inv_nonneg.mpr hn_pos.le)
    rw [halfConstrainedPartitionFn_def, ← halfConstrainedBulk_apply]
    linarith [mul_nonneg (Real.exp_pos (-β * 1 * n)).le (microPartitionFn_nonneg n (1 * n) (1 * n)),
      mul_nonneg (Real.exp_pos (β * 1 * n)).le (microPartitionFn_nonneg n (-1 * n) (1 * n))]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hbd : ∀ {s : ℝ}, |s| = 1 →
        Real.exp (-β * s * n) * microPartitionFn n (s * n) (1 * n) ≤ Real.exp (M * n) :=
      fun {s} hs ↦ by
        rw [microPartitionFn_boundary (by omega) zero_lt_one (m := s) (by simpa using hs), one_mul]
        calc Real.exp (-β * s * n) * ((n : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ))
            ≤ Real.exp (-β * s * n) * Real.exp n :=
              mul_le_mul_of_nonneg_left (pow_div_factorial_le_exp n (by omega)) (Real.exp_pos _).le
          _ = Real.exp ((1 - β * s) * n) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (M * n) := Real.exp_le_exp.mpr (by nlinarith [hbd_le hs])
    have hle : halfConstrainedPartitionFn n β 1 ≤
        3 * max (Real.exp (M * n)) (halfConstrainedBulk n β 1) := by
      rw [halfConstrainedPartitionFn_def, ← halfConstrainedBulk_apply]
      linarith [(hbd (s := 1) (by simp)).trans (le_max_left _ (halfConstrainedBulk n β 1)),
        (show Real.exp (β * 1 * n) * microPartitionFn n (-1 * n) (1 * n) ≤ Real.exp (M * n) by
          simpa using hbd (s := -1) (by simp)).trans (le_max_left _ (halfConstrainedBulk n β 1)),
        le_max_right (Real.exp (M * n)) (halfConstrainedBulk n β 1)]
    have hlog := Real.log_le_log (halfConstrainedPartitionFn_pos (by omega) β zero_lt_one) hle
    rw [Real.log_mul (by norm_num) (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)).ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hn_pos.le)
    rw [mul_add] at hmul; refine hmul.trans (add_le_add le_rfl ?_)
    rcases le_total (Real.exp (M * n)) (halfConstrainedBulk n β 1) with hcmp | hcmp
    · rw [max_eq_right hcmp]; exact le_max_right _ _
    · rw [max_eq_left hcmp, Real.log_exp, ← mul_assoc, mul_comm (n : ℝ)⁻¹ M, mul_assoc,
        inv_mul_cancel₀ hn_pos.ne', mul_one]; exact le_max_left _ _

/-- Half-constrained ensemble limiting free energy
(`thm:half-constrained ensemble free energy`, `main.tex:417`). -/
theorem tendsto_halfConstrainedFreeEnergy (β : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (gibbsPartitionFn n (fun m ↦ -β * m))) atTop
      (𝓝 (sSup ((fun m : ℝ ↦ limitEntropyUnit m - β * m) '' Icc (-1 : ℝ) 1))) := by
  have hQ := tendsto_halfConstrainedPartitionFn_freeEnergy β
  have hlogn : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, div_eq_inv_mul] using
      (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hQ (by simpa only [zero_add] using hlogn.add hQ)
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ mul_le_mul_of_nonneg_left
      (Real.log_le_log (halfConstrainedPartitionFn_pos hn β zero_lt_one)
        (halfConstrainedPartitionFn_le_gibbsPartitionFn hn β)) (inv_nonneg.mpr (Nat.cast_nonneg n)))
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog := Real.log_le_log
    (gibbsPartitionFn_pos hn (g := fun m : ℝ ↦ -β * m) (by fun_prop : Continuous _).continuousOn)
    (gibbsPartitionFn_le_mul_halfConstrainedPartitionFn hn β)
  rw [Real.log_mul hn_pos.ne' (halfConstrainedPartitionFn_pos hn β zero_lt_one).ne'] at hlog
  simpa [mul_add] using mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hn_pos.le)

private lemma hasLDP_congr_measure {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {ε : ℕ → ℝ≥0} {P Q : ℕ → Measure X} {I : X → ℝ≥0∞}
    (hPQ : P =ᶠ[atTop] Q) (hP : TauCeti.Probability.HasLDP atTop ε P I) :
    TauCeti.Probability.HasLDP atTop ε Q I where
  lowerSemicontinuous := hP.lowerSemicontinuous
  lower_bound G hG := by
    rw [liminf_congr (hPQ.symm.mono fun i hi ↦ by rw [hi])]; exact hP.lower_bound G hG
  upper_bound F hF := by
    rw [limsup_congr (hPQ.symm.mono fun i hi ↦ by rw [hi])]; exact hP.upper_bound F hF

private lemma gibbsMixtureMeasureRaw_tilt {n : ℕ} {g h : ℝ → ℝ}
    (hg_m : Measurable g) (hh_m : Measurable h) {A : Set ℝ} (hA : MeasurableSet A) :
    gibbsMixtureMeasureRaw n (fun m ↦ g m + h m) A =
      ∫⁻ m in A, ENNReal.ofReal (Real.exp ((n : ℝ) * h m)) ∂(gibbsMixtureMeasureRaw n g) := by
  let φ : ℝ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal (Real.exp ((n : ℝ) * h m))
  have hφ_m : Measurable φ :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul hh_m))
  have hdens_m : Measurable (fun m : ℝ ↦ ENNReal.ofReal
      ((n : ℝ) * Real.exp ((n : ℝ) * g m) * microPartitionFn n (m * n) n)) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul hg_m))).mul
        ((measurable_microPartitionFn n).comp
          ((measurable_id.mul measurable_const).prodMk measurable_const)))
  have hterm : ∀ m R : ℝ,
      ENNReal.ofReal ((n : ℝ) * Real.exp ((n : ℝ) * (g m + h m)) * microPartitionFn n R n) =
        ENNReal.ofReal ((n : ℝ) * Real.exp ((n : ℝ) * g m) * microPartitionFn n R n) * φ m :=
    fun m R ↦ by
      rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.exp_pos _).le)
        (microPartitionFn_nonneg _ _ _))]; congr 1; rw [mul_add, Real.exp_add]; ring
  rw [gibbsMixtureMeasureRaw_def, gibbsMixtureMeasureRaw_def, add_apply, add_apply,
    Measure.restrict_add, Measure.restrict_add, lintegral_add_measure, lintegral_add_measure,
    Measure.restrict_smul, Measure.restrict_smul, lintegral_smul_measure, lintegral_smul_measure,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    withDensity_apply _ hA, setLIntegral_withDensity_eq_setLIntegral_mul _ hdens_m hφ_m hA]
  have hdirac : ∀ c R : ℝ,
      ENNReal.ofReal ((n : ℝ) * Real.exp ((n : ℝ) * (g c + h c)) * microPartitionFn n R n) *
          Measure.dirac c A =
        ENNReal.ofReal ((n : ℝ) * Real.exp ((n : ℝ) * g c) * microPartitionFn n R n) *
          ∫⁻ m in A, φ m ∂(Measure.dirac c) := fun c R ↦ by
    rw [Measure.dirac_apply' _ hA, ← lintegral_indicator hA, lintegral_dirac' _ (hφ_m.indicator hA)]
    by_cases hc : c ∈ A
    · simp only [Set.indicator_of_mem hc, Pi.one_apply, mul_one]; exact hterm c R
    · simp [Set.indicator_of_notMem hc]
  rw [setLIntegral_congr_fun hA fun m _ ↦ hterm m (m * n), hdirac 1 n, hdirac (-1) (-n)]; rfl

private lemma tendsto_inv_nat_nnreal : Tendsto (fun n : ℕ ↦ ((n : ℝ≥0))⁻¹) atTop (𝓝 0) :=
  NNReal.tendsto_coe.mp (by
    simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

private lemma eventually_inv_nat_nnreal_pos : ∀ᶠ n : ℕ in atTop, (0 : ℝ≥0) < ((n : ℝ≥0))⁻¹ :=
  eventually_atTop.mpr ⟨1, fun n hn ↦ inv_pos.mpr (Nat.cast_pos.mpr (by omega))⟩

private lemma ereal_add_coe_add_neg (x : EReal) (c : ℝ) :
    x + (c : EReal) + ((-c : ℝ) : EReal) = x := by
  rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]

/-- Large deviation principle for the half-constrained Gibbs mixture measures `κ_n^β`
(`thm:half-constrained ensemble free energy`, `main.tex:419-423, 1353-1371`). -/
theorem hasLDP_gibbsMixtureProb_linear (β : ℝ) :
    TauCeti.Probability.HasLDP atTop (fun n : ℕ ↦ ((n : ℝ≥0))⁻¹)
      (fun n ↦ gibbsMixtureProb n (fun m ↦ -β * m)) (halfConstrainedRateFn β) := by
  let P : ℕ → Measure ℝ := fun n ↦
    if n = 0 then Measure.dirac 0 else gibbsMixtureProb n (fun m ↦ -β * m)
  have hP_prob : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ by
    by_cases hn : n = 0 <;> simp only [P, hn, ↓reduceIte]
    · infer_instance
    · exact isProbabilityMeasure_gibbsMixtureProb (Nat.pos_of_ne_zero hn)
        (continuous_const.mul continuous_id).continuousOn
  let ε : ℕ → ℝ≥0 := fun n ↦ ((n : ℝ≥0))⁻¹
  let S : ℝ → ℝ := fun α ↦ sSup ((fun m : ℝ ↦ limitEntropyUnit m - α * m) '' Icc (-1 : ℝ) 1)
  let φ : ℝ → EReal := fun m ↦ (halfConstrainedRateFn β m : EReal)
  have hS_eq : ∀ α : ℝ,
      sSup ((fun x : ℝ ↦ -α * x + limitEntropyUnit x) '' Icc (-1 : ℝ) 1) = S α := fun α ↦ by
    dsimp only [S]; congr 1; ext v; simp [sub_eq_add_neg, add_comm]
  have hφ_mem : ∀ m ∈ Icc (-1 : ℝ) 1,
      φ m = ((S β - (limitEntropyUnit m - β * m) : ℝ) : EReal) := fun m hm ↦ by
    have hnn : 0 ≤ S β - (limitEntropyUnit m - β * m) :=
      sub_nonneg.mpr (le_csSup (bddAbove_sub_mul β) (mem_image_of_mem _ hm))
    simp only [φ, halfConstrainedRateFn_apply, gibbsRateFn_of_mem _ hm, hS_eq β,
      show -β * m + limitEntropyUnit m = limitEntropyUnit m - β * m by ring,
      EReal.coe_ennreal_ofReal, max_eq_left hnn]
  have hφ_inGamma0 : VariationalAnalysis.InGamma0 φ := by
    rw [VariationalAnalysis.inGamma0_iff, VariationalAnalysis.isProperPotential_iff]
    refine ⟨⟨fun _ ↦ EReal.coe_ennreal_ne_bot _,
        ⟨0, by rw [hφ_mem 0 (by norm_num)]; exact EReal.coe_ne_top _⟩⟩,
      lowerSemicontinuous_iff_isClosed_preimage.mpr fun a ↦ by
        by_cases ha : 0 ≤ a
        · rw [show φ ⁻¹' Iic a = halfConstrainedRateFn β ⁻¹' Iic a.toENNReal by
            ext m; simp only [mem_preimage, mem_Iic, φ]
            conv_lhs => rw [← EReal.coe_toENNReal ha]
            exact EReal.coe_ennreal_le_coe_ennreal_iff]
          exact lowerSemicontinuous_iff_isClosed_preimage.mp
            (isGoodRateFunction_halfConstrainedRateFn β).lowerSemicontinuous a.toENNReal
        · rw [show φ ⁻¹' Iic a = ∅ from eq_empty_of_forall_notMem fun m hm ↦
            not_le_of_gt (not_le.mp ha) ((EReal.coe_ennreal_nonneg _).trans hm)]
          exact isClosed_empty,
      fun ⟨x, r⟩ hx ⟨y, s⟩ hy a b ha hb hab ↦ by
        have hmem : ∀ {z u : ℝ}, φ z ≤ (u : EReal) → z ∈ Icc (-1 : ℝ) 1 := fun {z u} hz ↦ by
          by_contra hnot; exact EReal.coe_ne_top u (top_unique (by
            simpa only [φ, halfConstrainedRateFn_apply, gibbsRateFn_of_notMem _ hnot,
              EReal.coe_ennreal_top] using hz))
        have hxI := hmem hx; have hyI := hmem hy
        have hcomb : a • x + b • y ∈ Icc (-1 : ℝ) 1 := convex_Icc (-1 : ℝ) 1 hxI hyI ha hb hab
        dsimp only [mem_ofPred_eq] at hx hy
        rw [hφ_mem x hxI, EReal.coe_le_coe_iff] at hx; rw [hφ_mem y hyI, EReal.coe_le_coe_iff] at hy
        change φ (a • x + b • y) ≤ ((a * r + b * s : ℝ) : EReal)
        rw [hφ_mem _ hcomb, EReal.coe_le_coe_iff]
        have hconc := strictConcaveOn_limitEntropyUnit.concaveOn.2 hxI hyI ha hb hab
        simp only [smul_eq_mul] at hconc ⊢
        linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
          show a * S β + b * S β = S β by linear_combination S β * hab]⟩
  let Λ : ℝ → EReal := TauCeti.fenchelConjugate (innerₗ ℝ) φ
  have hΛ_eq : ∀ t : ℝ, Λ t = ((S (β - t) - S β : ℝ) : EReal) := fun t ↦ by
    refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ ℝ) fun m ↦ ?_) ?_
    · by_cases hm : m ∈ Icc (-1 : ℝ) 1
      · rw [hφ_mem m hm, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub,
          EReal.coe_le_coe_iff]
        have hle := le_csSup (bddAbove_sub_mul (β - t))
          (mem_image_of_mem (fun x ↦ limitEntropyUnit x - (β - t) * x) hm)
        dsimp only [S]; linarith
      · simp [φ, halfConstrainedRateFn_apply, gibbsRateFn_of_notMem _ hm]
    · obtain ⟨m₀, hm₀, hm₀_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num))
        (continuousOn_limitEntropyUnit.sub (continuous_const.mul continuous_id).continuousOn)
      have hS_max : S (β - t) = limitEntropyUnit m₀ - (β - t) * m₀ :=
        le_antisymm (csSup_le ((nonempty_Icc.mpr (by norm_num)).image _)
          (by rintro _ ⟨m, hm, rfl⟩; exact hm₀_max hm))
          (le_csSup (bddAbove_sub_mul (β - t)) (mem_image_of_mem _ hm₀))
      have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) φ m₀ t
      rw [hφ_mem m₀ hm₀, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub]
        at hsub
      exact (EReal.coe_le_coe_iff.mpr (by rw [hS_max]; linarith)).trans hsub
  have hbiconj : TauCeti.fenchelConjugate (innerₗ ℝ) Λ = φ :=
    TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
      hφ_inGamma0.convex_epigraph hφ_inGamma0.lowerSemicontinuous hφ_inGamma0.ne_bot
  have hΛ_inGamma0 : VariationalAnalysis.InGamma0 Λ := hφ_inGamma0.fenchelConjugate
  have hΛ_smooth : VariationalAnalysis.IsEssentiallySmooth Λ := by
    rw [hΛ_inGamma0.isEssentiallySmooth_iff_isEssentiallyStrictlyConvex_fenchelConjugate, hbiconj,
      hφ_inGamma0.isEssentiallyStrictlyConvex_iff_isSetStrictlyMonotone_subdifferential,
      hφ_inGamma0.isSetStrictlyMonotone_subdifferential_iff_forall_strictConvexOn]
    intro s hs_conv hs_sub
    have hs_Icc : s ⊆ Icc (-1 : ℝ) 1 := fun x hx ↦ by
      obtain ⟨y, hy⟩ := hs_sub hx; by_contra hnot
      exact TauCeti.ne_top_of_mem_subdifferential (innerₗ ℝ) hy
        (by simp only [φ, halfConstrainedRateFn_apply, gibbsRateFn_of_notMem _ hnot]; rfl)
    have hlin : ConvexOn ℝ (Icc (-1 : ℝ) 1) (fun x : ℝ ↦ S β + β * x) :=
      ⟨convex_Icc (-1 : ℝ) 1, fun _ _ _ _ a b _ _ hab ↦ by
        simp only [smul_eq_mul]; exact le_of_eq (by linear_combination -S β * hab)⟩
    exact ((hlin.add_strictConvexOn strictConcaveOn_limitEntropyUnit.neg).congr fun x hx ↦ by
      change S β + β * x + (-limitEntropyUnit x) = (φ x).toReal
      rw [hφ_mem x hx, EReal.toReal_coe]; ring).subset hs_Icc hs_conv
  have h0_int : (0 : ℝ) ∈ interior {t : ℝ | Λ t ≠ ⊤} := by
    rw [show {t : ℝ | Λ t ≠ ⊤} = Set.univ from by
      ext t; simp only [mem_ofPred_eq, mem_univ, iff_true, hΛ_eq t]; exact EReal.coe_ne_top _,
      interior_univ]; trivial
  have hΛ_tendsto : ∀ t : ℝ, Tendsto (scaledLogMGF P ε t) atTop (𝓝 (Λ t)) := fun t ↦ by
    rw [hΛ_eq t]; refine (EReal.tendsto_coe.mpr ((tendsto_halfConstrainedFreeEnergy (β - t)).sub
      (tendsto_halfConstrainedFreeEnergy β))).congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    have hε_val : (ε n : ℝ) = (n : ℝ)⁻¹ := by simp [ε]
    have hc1 : ContinuousOn (fun m : ℝ ↦ -(β - t) * m) (Icc (-1 : ℝ) 1) := by fun_prop
    have hc2 : ContinuousOn (fun m : ℝ ↦ -β * m) (Icc (-1 : ℝ) 1) := by fun_prop
    have hpos1 := gibbsPartitionFn_pos hn hc1; have hpos2 := gibbsPartitionFn_pos hn hc2
    have := isFiniteMeasure_gibbsMixtureMeasureRaw n hc2
    have := isFiniteMeasure_gibbsMixtureMeasureRaw n hc1
    rw [scaledLogMGF_apply, show P n = gibbsMixtureProb n (fun m ↦ -β * m) from by
      dsimp only [P]; rw [ite_eq_right_iff.mpr fun h ↦ by omega]]
    simp_rw [show ∀ x : ℝ, ⟪t, x⟫_ℝ / (ε n : ℝ) = (n : ℝ) * (t * x) from fun x ↦ by
      rw [hε_val, RCLike.inner_apply, conj_trivial, div_inv_eq_mul]; ring]
    have htilt := gibbsMixtureMeasureRaw_tilt (n := n) (g := fun x : ℝ ↦ -β * x)
      (h := fun x : ℝ ↦ t * x) (measurable_const.mul measurable_id)
      (measurable_const.mul measurable_id) MeasurableSet.univ
    rw [show (fun m : ℝ ↦ -β * m + t * m) = fun m ↦ -(β - t) * m from funext fun m ↦ by ring]
      at htilt
    rw [show (∫⁻ m : ℝ, ENNReal.ofReal (Real.exp ((n : ℝ) * (t * m)))
          ∂(gibbsMixtureProb n (fun x ↦ -β * x))) =
        ENNReal.ofReal (gibbsPartitionFn n (fun x ↦ -(β - t) * x) /
          gibbsPartitionFn n (fun x ↦ -β * x)) from by
      rw [gibbsMixtureProb_def, lintegral_smul_measure, smul_eq_mul, ← setLIntegral_univ, ← htilt,
        div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hpos2.le),
        ENNReal.ofReal_inv_of_pos hpos2, gibbsPartitionFn_def, gibbsPartitionFn_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)],
      ENNReal.log_ofReal_of_pos (div_pos hpos1 hpos2), Real.log_div hpos1.ne' hpos2.ne',
      hε_val, ← EReal.coe_mul, mul_sub]
  have hLDP_P := @hasLDP_gartnerEllis ℝ _ _ _ _ _ P hP_prob ε tendsto_inv_nat_nnreal
    eventually_inv_nat_nnreal_pos Λ hΛ_tendsto h0_int hΛ_inGamma0 hΛ_smooth
  rw [show legendreRate Λ = halfConstrainedRateFn β from funext fun m ↦ by
    rw [legendreRate_apply, hbiconj]; exact EReal.toENNReal_coe] at hLDP_P
  exact hasLDP_congr_measure (eventually_atTop.mpr ⟨1, fun n hn ↦ by
    dsimp only [P]; rw [ite_eq_right_iff.mpr fun h ↦ by omega]⟩) hLDP_P

end HalfConstrainedEnsemble

/-! ### Full Gibbs Free Energy and Full LDP via Varadhan's Integral Lemma -/

section FullGibbsLDP

private noncomputable def extendContinuousOnUnit {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) : ℝ →ᵇ ℝ :=
  let clamp : ℝ → ℝ := fun m ↦ max (-1 : ℝ) (min (1 : ℝ) m)
  have hclamp : ∀ m : ℝ, clamp m ∈ Icc (-1 : ℝ) 1 := fun m ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hbdd := (isCompact_Icc.image_of_continuousOn hg).isBounded.subset_closedBall (0 : ℝ)
  BoundedContinuousFunction.mkOfBound
    ⟨fun m ↦ g (clamp m), hg.comp_continuous (by fun_prop) hclamp⟩ (2 * max hbdd.choose 0)
    fun x y ↦ by
      have hb : ∀ z : ℝ, ‖g (clamp z)‖ ≤ max hbdd.choose 0 := fun z ↦
        (mem_closedBall_zero_iff.mp (hbdd.choose_spec (mem_image_of_mem g (hclamp z)))).trans
          (le_max_left _ _)
      have htri := dist_triangle (g (clamp x)) 0 (g (clamp y))
      rw [dist_zero_right, dist_zero_left] at htri; exact htri.trans (by linarith [hb x, hb y])

private lemma extendContinuousOnUnit_of_mem {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1 : ℝ) 1))
    {m : ℝ} (hm : m ∈ Icc (-1 : ℝ) 1) : extendContinuousOnUnit hg m = g m := by
  change g (max (-1 : ℝ) (min (1 : ℝ) m)) = g m; rw [min_eq_right hm.2, max_eq_right hm.1]

private lemma gibbsMixtureMeasureRaw_eq_setLIntegral_zero {n : ℕ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) {A : Set ℝ} (hA : MeasurableSet A) :
    gibbsMixtureMeasureRaw n g A =
      ∫⁻ m in A, ENNReal.ofReal (Real.exp ((n : ℝ) * extendContinuousOnUnit hg m))
        ∂(gibbsMixtureMeasureRaw n (fun _ ↦ 0)) := by
  rw [← gibbsMixtureMeasureRaw_tilt (n := n) (g := fun _ ↦ (0 : ℝ))
    (h := fun m ↦ extendContinuousOnUnit hg m) measurable_const
    (extendContinuousOnUnit hg).continuous.measurable hA,
    gibbsMixtureMeasureRaw_def, gibbsMixtureMeasureRaw_def, add_apply, add_apply, add_apply,
    add_apply, withDensity_apply _ hA, withDensity_apply _ hA, Measure.restrict_restrict hA]
  congr 1
  · congr 1
    · exact setLIntegral_congr_fun (hA.inter measurableSet_Icc) fun m hm ↦ by
        rw [zero_add, extendContinuousOnUnit_of_mem hg hm.2]
    · rw [zero_add, extendContinuousOnUnit_of_mem hg (right_mem_Icc.mpr (by norm_num))]
  · rw [zero_add, extendContinuousOnUnit_of_mem hg (left_mem_Icc.mpr (by norm_num))]

private lemma setLIntegral_exp_gibbsMixtureProb_zero {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) {A : Set ℝ} (hA : MeasurableSet A) :
    ∫⁻ m in A, ENNReal.ofReal
          (Real.exp (extendContinuousOnUnit hg m / ((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ)))
        ∂(gibbsMixtureProb n (fun m ↦ -(0 : ℝ) * m)) =
      gibbsMixtureProb n g A *
        ENNReal.ofReal (gibbsPartitionFn n g / gibbsPartitionFn n (fun _ ↦ 0)) := by
  have hpos_g := gibbsPartitionFn_pos hn hg
  have hpos_0 := gibbsPartitionFn_pos hn (g := fun _ ↦ (0 : ℝ)) continuousOn_const
  have := isFiniteMeasure_gibbsMixtureMeasureRaw n hg
  have := isFiniteMeasure_gibbsMixtureMeasureRaw n (g := fun _ ↦ (0 : ℝ)) continuousOn_const
  have hne0_g : gibbsMixtureMeasureRaw n g Set.univ ≠ 0 := fun h0 ↦ by
    rw [gibbsPartitionFn_def, h0, ENNReal.toReal_zero] at hpos_g; exact lt_irrefl 0 hpos_g
  rw [show (fun m : ℝ ↦
        ENNReal.ofReal (Real.exp (extendContinuousOnUnit hg m / ((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ)))) =
      fun m ↦ ENNReal.ofReal (Real.exp ((n : ℝ) * extendContinuousOnUnit hg m)) from
    funext fun m ↦ by simp [div_inv_eq_mul, mul_comm],
    show (fun m : ℝ ↦ -(0 : ℝ) * m) = fun _ ↦ (0 : ℝ) from funext fun _ ↦ by simp,
    gibbsMixtureProb_def, gibbsMixtureProb_def, Measure.restrict_smul, lintegral_smul_measure,
    smul_apply, smul_eq_mul, smul_eq_mul, ← gibbsMixtureMeasureRaw_eq_setLIntegral_zero hg hA,
    div_eq_mul_inv, ENNReal.ofReal_mul hpos_g.le, ENNReal.ofReal_inv_of_pos hpos_0,
    gibbsPartitionFn_def, gibbsPartitionFn_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  calc (gibbsMixtureMeasureRaw n (fun _ ↦ 0) Set.univ)⁻¹ * gibbsMixtureMeasureRaw n g A
      = ((gibbsMixtureMeasureRaw n g Set.univ)⁻¹ * gibbsMixtureMeasureRaw n g Set.univ) *
          ((gibbsMixtureMeasureRaw n (fun _ ↦ 0) Set.univ)⁻¹ * gibbsMixtureMeasureRaw n g A) := by
          rw [ENNReal.inv_mul_cancel hne0_g (measure_ne_top _ _), one_mul]
    _ = _ := by ring

private lemma sSup_neg_coe_ennreal (f : ℝ → ℝ≥0∞) (S : Set ℝ) :
    sSup ((fun m : ℝ ↦ -(f m : EReal)) '' S) = -((⨅ m ∈ S, f m : ℝ≥0∞) : EReal) := by
  refine le_antisymm (sSup_le fun _ ⟨m, hmS, hm⟩ ↦
    hm ▸ EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (biInf_le f hmS))) ?_
  set L : EReal := sSup ((fun m : ℝ ↦ -(f m : EReal)) '' S)
  have hL : ∀ m ∈ S, -L ≤ (f m : EReal) := fun m hmS ↦
    EReal.neg_le_of_neg_le (le_sSup (mem_image_of_mem _ hmS))
  refine EReal.neg_le_of_neg_le ?_
  by_cases hneg : 0 ≤ -L
  · have hle : (-L).toENNReal ≤ ⨅ m ∈ S, f m := le_iInf₂ fun m hmS ↦ by
      rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_toENNReal hneg]; exact hL m hmS
    have h2 := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle
    rwa [EReal.coe_toENNReal hneg] at h2
  · exact (not_le.mp hneg).le.trans (EReal.coe_ennreal_nonneg _)

private lemma sSup_add_coe_ereal (u : ℝ → EReal) (S : Set ℝ) (c : ℝ) :
    sSup ((fun m : ℝ ↦ u m + (c : EReal)) '' S) = sSup (u '' S) + (c : EReal) := by
  refine le_antisymm (sSup_le fun _ ⟨m, hmS, hm⟩ ↦
      hm ▸ add_le_add (le_sSup (mem_image_of_mem _ hmS)) le_rfl) ?_
  have hsub : sSup (u '' S) ≤ sSup ((fun m : ℝ ↦ u m + (c : EReal)) '' S) + ((-c : ℝ) : EReal) :=
    sSup_le fun _ ⟨m, hmS, hm⟩ ↦ by
      have h2 := add_le_add (le_sSup (mem_image_of_mem (fun x : ℝ ↦ u x + (c : EReal)) hmS))
        (le_refl ((-c : ℝ) : EReal))
      rw [ereal_add_coe_add_neg] at h2; exact hm ▸ h2
  have h3 := add_le_add hsub (le_refl (c : EReal))
  rwa [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero] at h3

private lemma varadhanDualOn_zero_eq {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1 : ℝ) 1))
    (S : Set ℝ) :
    TauCeti.Probability.varadhanDualOn S (halfConstrainedRateFn 0) (extendContinuousOnUnit hg) =
      -((⨅ m ∈ S, gibbsRateFn g m : ℝ≥0∞) : EReal) +
        ((sSup ((fun m : ℝ ↦ g m + limitEntropyUnit m) '' Icc (-1 : ℝ) 1) -
          sSup (limitEntropyUnit '' Icc (-1 : ℝ) 1) : ℝ) : EReal) := by
  let S₀ : ℝ := sSup (limitEntropyUnit '' Icc (-1 : ℝ) 1)
  let Sg : ℝ := sSup ((fun m : ℝ ↦ g m + limitEntropyUnit m) '' Icc (-1 : ℝ) 1)
  have hS₀ : sSup ((fun x : ℝ ↦ -(0 : ℝ) * x + limitEntropyUnit x) '' Icc (-1 : ℝ) 1) = S₀ := by
    dsimp only [S₀]; congr 1; ext v; simp
  have hbdd0 : BddAbove (limitEntropyUnit '' Icc (-1 : ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn continuousOn_limitEntropyUnit).bddAbove
  have hterm : (fun m : ℝ ↦ (extendContinuousOnUnit hg m : EReal) -
        (halfConstrainedRateFn 0 m : EReal)) =
      fun m ↦ -(gibbsRateFn g m : EReal) + ((Sg - S₀ : ℝ) : EReal) := funext fun m ↦ by
    by_cases hm : m ∈ Icc (-1 : ℝ) 1
    · have hnn0 : 0 ≤ S₀ - limitEntropyUnit m :=
        sub_nonneg.mpr (le_csSup hbdd0 (mem_image_of_mem _ hm))
      have hnng : 0 ≤ Sg - (g m + limitEntropyUnit m) :=
        sub_nonneg.mpr (le_csSup (bddAbove_image_add_limitEntropyUnit hg) (mem_image_of_mem _ hm))
      rw [extendContinuousOnUnit_of_mem hg hm, halfConstrainedRateFn_apply,
        gibbsRateFn_of_mem _ hm, gibbsRateFn_of_mem _ hm, hS₀,
        show -(0 : ℝ) * m + limitEntropyUnit m = limitEntropyUnit m by ring,
        EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal, max_eq_left hnn0, max_eq_left hnng,
        ← EReal.coe_sub, ← EReal.coe_neg, ← EReal.coe_add]; congr 1; ring
    · simp [halfConstrainedRateFn_apply, gibbsRateFn_of_notMem _ hm]
  rw [TauCeti.Probability.varadhanDualOn_eq_sSup_image, hterm, sSup_add_coe_ereal,
    sSup_neg_coe_ennreal]

private lemma limsup_add_tendsto_coe {u v : ℕ → EReal} {c : ℝ}
    (hv : Tendsto v atTop (𝓝 (c : EReal))) :
    limsup (fun n ↦ u n + v n) atTop ≤ limsup u atTop + (c : EReal) := by
  have h := EReal.limsup_add_le (u := u) (v := v) (f := atTop)
    (Or.inr (by rw [hv.limsup_eq]; exact EReal.coe_ne_top c))
    (Or.inr (by rw [hv.limsup_eq]; exact EReal.coe_ne_bot c))
  rwa [hv.limsup_eq] at h

private lemma liminf_add_tendsto_coe {u v : ℕ → EReal} {c : ℝ}
    (hv : Tendsto v atTop (𝓝 (c : EReal))) :
    liminf u atTop + (c : EReal) ≤ liminf (fun n ↦ u n + v n) atTop := by
  have hneg_sup : limsup (fun n ↦ -v n) atTop = ((-c : ℝ) : EReal) := by
    rw [EReal.coe_neg]; exact hv.neg.limsup_eq
  have heq : u =ᶠ[atTop] (fun n ↦ -v n) + (fun n ↦ u n + v n) := by
    filter_upwards [hv.eventually (isOpen_Ioo.mem_nhds
      (show (c : EReal) ∈ Ioo ((c - 1 : ℝ) : EReal) ((c + 1 : ℝ) : EReal) from
        ⟨EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_coe_iff.mpr (by linarith)⟩))]
      with n hn
    change u n = -v n + (u n + v n)
    rw [← EReal.coe_toReal (x := v n) (fun ht ↦ not_top_lt (ht ▸ hn.2))
        (fun hb ↦ not_lt_bot (hb ▸ hn.1)),
      add_comm (-(_ : EReal)), ← EReal.coe_neg, ereal_add_coe_add_neg]
  have hle := EReal.liminf_add_le (u := fun n ↦ -v n) (v := fun n ↦ u n + v n) (f := atTop)
    (Or.inl (by rw [hneg_sup]; exact EReal.coe_ne_bot _))
    (Or.inl (by rw [hneg_sup]; exact EReal.coe_ne_top _))
  rw [hneg_sup, ← liminf_congr heq] at hle; have hadd := add_le_add hle (le_refl (c : EReal))
  rwa [add_comm ((-c : ℝ) : EReal), add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero,
    add_zero] at hadd

private lemma tendsto_gibbsFreeEnergy_zero :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (gibbsPartitionFn n (fun _ ↦ 0))) atTop
      (𝓝 (sSup (limitEntropyUnit '' Icc (-1 : ℝ) 1))) := by
  have h := tendsto_halfConstrainedFreeEnergy 0
  rwa [show (fun m : ℝ ↦ -(0 : ℝ) * m) = fun _ ↦ (0 : ℝ) from funext fun _ ↦ by simp,
    show (fun m : ℝ ↦ limitEntropyUnit m - 0 * m) '' Icc (-1 : ℝ) 1 =
      limitEntropyUnit '' Icc (-1 : ℝ) 1 from by ext v; simp] at h

/-- Full Gibbs mixture limiting free energy for any continuous `g` on `[-1, 1]`
(`thm:full free energy`, `main.tex:432`). -/
theorem tendsto_gibbsFreeEnergy {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (gibbsPartitionFn n g)) atTop
      (𝓝 (sSup ((fun m : ℝ ↦ g m + limitEntropyUnit m) '' Icc (-1 : ℝ) 1))) := by
  let gExt : ℝ →ᵇ ℝ := extendContinuousOnUnit hg
  have hμ_univ : limsup (fun n : ℕ ↦ ((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) *
      ENNReal.log (gibbsMixtureProb n (fun m ↦ -(0 : ℝ) * m) Set.univ)) atTop ≤ 0 := by
    have hzero : (fun n : ℕ ↦ (((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (gibbsMixtureProb n (fun m ↦ -(0 : ℝ) * m) Set.univ)) =ᶠ[atTop] fun _ ↦ 0 :=
      eventually_atTop.mpr ⟨1, fun n hn ↦ by
        have hprob := isProbabilityMeasure_gibbsMixtureProb hn
          (continuous_const.mul continuous_id).continuousOn (g := fun m : ℝ ↦ -(0 : ℝ) * m)
        dsimp only; rw [hprob.measure_univ, ENNReal.log_one, mul_zero]⟩
    rw [limsup_congr hzero, limsup_const]
  have hvar := (hasLDP_gibbsMixtureProb_linear 0).tendsto_varadhan_boundedContinuous
    tendsto_inv_nat_nnreal eventually_inv_nat_nnreal_pos hμ_univ gExt
  have hdual : TauCeti.Probability.varadhanDual (halfConstrainedRateFn 0) gExt =
      ((sSup ((fun m : ℝ ↦ g m + limitEntropyUnit m) '' Icc (-1 : ℝ) 1) -
        sSup (limitEntropyUnit '' Icc (-1 : ℝ) 1) : ℝ) : EReal) := by
    rw [TauCeti.Probability.varadhanDual_def, varadhanDualOn_zero_eq hg Set.univ]
    obtain ⟨m₀, hm₀, hm₀_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num))
      (hg.add continuousOn_limitEntropyUnit)
    rw [show (⨅ m ∈ (Set.univ : Set ℝ), gibbsRateFn g m) = 0 from
      le_antisymm ((biInf_le _ (mem_univ m₀)).trans_eq
        ((gibbsRateFn_eq_zero_iff hg m₀).mpr ⟨hm₀, fun x hx ↦ hm₀_max hx⟩)) zero_le]; simp
  rw [hdual] at hvar
  have hvar_real : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (gibbsPartitionFn n g) -
      (n : ℝ)⁻¹ * Real.log (gibbsPartitionFn n (fun _ ↦ 0))) atTop
      (𝓝 (sSup ((fun m : ℝ ↦ g m + limitEntropyUnit m) '' Icc (-1 : ℝ) 1) -
        sSup (limitEntropyUnit '' Icc (-1 : ℝ) 1))) := by
    refine EReal.tendsto_coe.mp (hvar.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_))
    have hpos_g := gibbsPartitionFn_pos hn hg
    have hpos_0 := gibbsPartitionFn_pos hn (g := fun _ ↦ (0 : ℝ)) continuousOn_const
    have hprob_g := isProbabilityMeasure_gibbsMixtureProb hn hg; dsimp only [gExt]
    rw [← setLIntegral_univ, setLIntegral_exp_gibbsMixtureProb_zero hn hg MeasurableSet.univ,
      hprob_g.measure_univ, one_mul, ENNReal.log_ofReal_of_pos (div_pos hpos_g hpos_0),
      Real.log_div hpos_g.ne' hpos_0.ne', show ((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) = (n : ℝ)⁻¹ by simp,
      ← EReal.coe_mul, mul_sub]
  simpa using hvar_real.add tendsto_gibbsFreeEnergy_zero

/-- Full large deviation principle for `gibbsMixtureProb n g` for any continuous `g` on `[-1, 1]`
(`thm:full free energy`, `main.tex:434-438`). -/
theorem hasLDP_gibbsMixtureProb {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    TauCeti.Probability.HasLDP atTop (fun n : ℕ ↦ ((n : ℝ≥0))⁻¹)
      (fun n ↦ gibbsMixtureProb n g) (gibbsRateFn g) := by
  let gExt : ℝ →ᵇ ℝ := extendContinuousOnUnit hg; let ε : ℕ → ℝ≥0 := fun n ↦ ((n : ℝ≥0))⁻¹
  let cr : ℕ → ℝ := fun n ↦ (ε n : ℝ) *
    Real.log (gibbsPartitionFn n g / gibbsPartitionFn n (fun _ ↦ 0))
  have hLDP0 := hasLDP_gibbsMixtureProb_linear 0
  let S₀ : ℝ := sSup (limitEntropyUnit '' Icc (-1 : ℝ) 1)
  let Sg : ℝ := sSup ((fun m : ℝ ↦ g m + limitEntropyUnit m) '' Icc (-1 : ℝ) 1)
  have hden_lim : Tendsto (fun n ↦ ((-cr n : ℝ) : EReal)) atTop (𝓝 ((-(Sg - S₀) : ℝ) : EReal)) := by
    refine EReal.tendsto_coe.mpr (((tendsto_gibbsFreeEnergy hg).sub
      tendsto_gibbsFreeEnergy_zero).congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)).neg
    have hpos_g := gibbsPartitionFn_pos hn hg
    have hpos_0 := gibbsPartitionFn_pos hn (g := fun _ ↦ (0 : ℝ)) continuousOn_const
    dsimp only [cr]; rw [Real.log_div hpos_g.ne' hpos_0.ne', show (ε n : ℝ) = (n : ℝ)⁻¹ by simp [ε],
      mul_sub]
  have hmeas_eq : ∀ {n : ℕ}, 1 ≤ n → ∀ {A : Set ℝ}, MeasurableSet A →
      ((ε n : ℝ) : EReal) * ENNReal.log (gibbsMixtureProb n g A) =
        ((ε n : ℝ) : EReal) * ENNReal.log
          (∫⁻ m in A, ENNReal.ofReal (Real.exp (gExt m / (ε n : ℝ)))
            ∂(gibbsMixtureProb n (fun m ↦ -(0 : ℝ) * m))) + ((-cr n : ℝ) : EReal) :=
    fun {n} hn {A} hA ↦ by
      have hε_n : 0 < (ε n : ℝ) := by simp [ε, Nat.cast_pos.mpr (by omega : 0 < n)]
      have hdiv_pos := div_pos (gibbsPartitionFn_pos hn hg)
        (gibbsPartitionFn_pos hn (g := fun _ ↦ (0 : ℝ)) continuousOn_const)
      have hlog := congrArg (fun x ↦ ((ε n : ℝ) : EReal) * ENNReal.log x + ((-cr n : ℝ) : EReal))
        (setLIntegral_exp_gibbsMixtureProb_zero hn hg hA).symm
      rw [ENNReal.log_mul_add, EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hε_n.le)
        (EReal.coe_ne_top _), ENNReal.log_ofReal_of_pos hdiv_pos, ← EReal.coe_mul,
        ereal_add_coe_add_neg] at hlog
      exact hlog
  refine ⟨(isGoodRateFunction_gibbsRateFn hg).lowerSemicontinuous, fun G hG ↦ ?_, fun F hF ↦ ?_⟩
  · have hlow := hLDP0.varadhan_lower_bound_open eventually_inv_nat_nnreal_pos hG
      gExt.continuous.lowerSemicontinuous
    rw [liminf_congr (eventually_atTop.mpr ⟨1, fun n hn ↦ hmeas_eq hn hG.measurableSet⟩)]
    refine le_trans ?_ (liminf_add_tendsto_coe hden_lim)
    rw [varadhanDualOn_zero_eq hg G] at hlow
    rw [← ereal_add_coe_add_neg (-((⨅ m ∈ G, gibbsRateFn g m : ℝ≥0∞) : EReal)) (Sg - S₀)]
    exact add_le_add hlow le_rfl
  · let K : Set ℝ := F ∩ Icc (-1 : ℝ) 1
    have hup := TauCeti.Probability.varadhan_upper_bound_compact tendsto_inv_nat_nnreal
      eventually_inv_nat_nnreal_pos hLDP0.lowerSemicontinuous
      (fun C hC ↦ by simpa only [sInf_image] using hLDP0.upper_bound C hC.isClosed)
      ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).inter_left hF) gExt.continuous.upperSemicontinuous
    have hmeas_FK : ∀ n : ℕ, gibbsMixtureProb n g F = gibbsMixtureProb n g K := fun n ↦ by
      rw [show F = K ∪ (F \ Icc (-1 : ℝ) 1) from by ext x; simp [K],
        measure_union (show Disjoint K (F \ Icc (-1 : ℝ) 1) from
          Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2) (hF.measurableSet.diff measurableSet_Icc),
        measure_mono_null (show F \ Icc (-1 : ℝ) 1 ⊆ (Icc (-1 : ℝ) 1)ᶜ from fun _ hx ↦ hx.2)
          (gibbsMixtureProb_compl_Icc_eq_zero n g), add_zero]
    have hlim_eq : (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (gibbsMixtureProb n g F)) =ᶠ[atTop]
        fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log
          (∫⁻ m in K, ENNReal.ofReal (Real.exp (gExt m / (ε n : ℝ)))
            ∂(gibbsMixtureProb n (fun m ↦ -(0 : ℝ) * m))) + ((-cr n : ℝ) : EReal) :=
      eventually_atTop.mpr ⟨1, fun n hn ↦ by
        dsimp only; rw [hmeas_FK n]; exact hmeas_eq hn (hF.measurableSet.inter measurableSet_Icc)⟩
    rw [limsup_congr hlim_eq]; refine (limsup_add_tendsto_coe hden_lim).trans ?_
    rw [varadhanDualOn_zero_eq hg K, show (⨅ m ∈ K, gibbsRateFn g m) = ⨅ m ∈ F, gibbsRateFn g m
      from le_antisymm (le_iInf₂ fun m hmF ↦ by
        by_cases hmI : m ∈ Icc (-1 : ℝ) 1
        · exact biInf_le (fun x ↦ gibbsRateFn g x) ⟨hmF, hmI⟩
        · simp [gibbsRateFn_of_notMem g hmI]) (biInf_mono fun _ h ↦ h.1)] at hup
    rw [← ereal_add_coe_add_neg (-((⨅ m ∈ F, gibbsRateFn g m : ℝ≥0∞) : EReal)) (Sg - S₀)]
    exact add_le_add hup le_rfl

end FullGibbsLDP

end Papers.arxiv_2310_02899
