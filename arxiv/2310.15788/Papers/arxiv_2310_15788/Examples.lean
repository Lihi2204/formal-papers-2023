module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Ashwin
Renganathan and Kade Carlson, "qPOTS: Efficient Batch Multiobjective Bayesian Optimization via
Pareto Optimal Thompson Sampling", arXiv:2310.15788, https://arxiv.org/abs/2310.15788. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2310_15788/README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
public import Papers.arxiv_2310_15788.Convergence

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Concrete Intended-Domain Non-Vacuity Witnesses

Concrete intended-domain witnesses verifying all hypotheses of `PosteriorAnalysis.lean` and
`Convergence.lean` simultaneously (`arXiv:2310.15788`):
- `unitIntervalSet`, `denseGridSeq`: `[0, 1] ⊂ EuclideanSpace ℝ (Fin 1)` and injective dense
  sequence clustering at `{1 / 4, 3 / 4}`.
- `exists_unitInterval_sqExp_variance_convergence_witness`: witness for
  `tendsto_sSup_gpPosteriorVar_zero` with `RadialBasis.gaussianKernel (1 / 2)`.
- `biObjLaw`, `biObjKernel`, `biObjGP`, `exists_biObjective_gp_convergence_and_pareto_witness`:
  bi-objective smooth stationary GPs (`τSq = 1 / 1000`) verifying
  `prob_forall_gpPosteriorMean_nearest_grid_le_ge`,
  `prob_eventually_gpPosteriorMean_nearest_grid_linf_le_ge`,
  `dominatedRegion_paretoFrontier_subset_shift`, infinite curved Pareto frontier, and positive
  hypervolume at `![1, 0, 0, 1]`.

## Main declarations

- `Papers.arxiv_2310_15788.toVec1`, `Papers.arxiv_2310_15788.unitIntervalSet`,
  `Papers.arxiv_2310_15788.denseGridVal`, `Papers.arxiv_2310_15788.denseGridSeq`,
  `Papers.arxiv_2310_15788.exists_unitInterval_sqExp_variance_convergence_witness`,
  `Papers.arxiv_2310_15788.biObjLaw`, `Papers.arxiv_2310_15788.biObjKernel`,
  `Papers.arxiv_2310_15788.biObjGP`,
  `Papers.arxiv_2310_15788.exists_biObjective_gp_convergence_and_pareto_witness`.

## Source correspondence & errata

`preprint.tex`, Section 3 (`\label{lm:gpvariance}`, lines 451–475, 525). Errata: none.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2310_15788

/-! ### 1D Compact Domain and Injective Dense Sequence -/

section UnitIntervalAndDenseSeq

/-- Canonical embedding `t ↦ (t)` of `ℝ` into `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def toVec1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
/-- Definitional unfolding of `toVec1`. -/
theorem toVec1_def (t : ℝ) : toVec1 t = WithLp.toLp 2 (fun _ : Fin 1 ↦ t) := rfl
/-- Coordinate evaluation of `toVec1`. -/
@[simp, grind =] theorem toVec1_apply (t : ℝ) (i : Fin 1) : toVec1 t i = t := rfl
/-- `toVec1` is injective. -/
theorem toVec1_injective : Function.Injective toVec1 := fun _ _ h ↦ congrArg (fun v ↦ v 0) h
/-- `toVec1` is continuous. -/
theorem continuous_toVec1 : Continuous toVec1 :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)
private lemma dist_fin_one (x y : EuclideanSpace ℝ (Fin 1)) : dist x y = |x 0 - y 0| := by
  rw [dist_eq_norm, PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]
/-- Distance under `toVec1` equals absolute difference. -/
@[simp] theorem dist_toVec1 (s t : ℝ) : dist (toVec1 s) (toVec1 t) = |s - t| := dist_fin_one _ _
/-- Compact unit interval `[0, 1]` embedded in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def unitIntervalSet : Set (EuclideanSpace ℝ (Fin 1)) := toVec1 '' Set.Icc (0 : ℝ) 1
/-- Definitional unfolding of `unitIntervalSet`. -/
theorem unitIntervalSet_def : unitIntervalSet = toVec1 '' Set.Icc (0 : ℝ) 1 := rfl
/-- Membership characterization for `unitIntervalSet`. -/
@[simp, grind =] theorem mem_unitIntervalSet_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ unitIntervalSet ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 := by
  refine ⟨fun ⟨_, ht, heq⟩ ↦ heq ▸ ht, fun hx ↦ ⟨x 0, hx, ?_⟩⟩; ext i; fin_cases i; rfl
/-- `unitIntervalSet` is nonempty. -/
theorem unitIntervalSet_nonempty : unitIntervalSet.Nonempty :=
  ⟨toVec1 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
/-- `unitIntervalSet` is compact. -/
theorem isCompact_unitIntervalSet : IsCompact unitIntervalSet :=
  isCompact_Icc.image continuous_toVec1
/-- `unitIntervalSet` is infinite. -/
theorem unitIntervalSet_infinite : unitIntervalSet.Infinite :=
  (Set.Icc_infinite zero_lt_one).image toVec1_injective.injOn

/-- Scalar sequence in `(0, 1)` interleaving exponential clusters around `1 / 4` and `3 / 4`
with an enumeration of all odd-numerator dyadic rationals in `(0, 1)`. -/
noncomputable def denseGridVal (n : ℕ) : ℝ := match n % 3 with
  | 0 => 1 / 4 + 1 / (3 : ℝ) ^ (n / 3 + 2)
  | 1 => 3 / 4 - 1 / (3 : ℝ) ^ (n / 3 + 2)
  | _ => let r := n / 3; let k := Nat.log 2 (r + 1)
    ((2 * (r + 1 - 2 ^ k) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)
/-- Injective dense sequence of observation sites in `unitIntervalSet`. -/
noncomputable def denseGridSeq (n : ℕ) : EuclideanSpace ℝ (Fin 1) := toVec1 (denseGridVal n)
/-- Definitional unfolding of `denseGridSeq`. -/
theorem denseGridSeq_def (n : ℕ) : denseGridSeq n = toVec1 (denseGridVal n) := rfl
private lemma inv_pow3_le_ninth (r : ℕ) : 1 / (3 : ℝ) ^ (r + 2) ≤ 1 / 9 :=
  one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 3) (by omega : 2 ≤ r + 2))
/-- Every point of `denseGridSeq` lies in `unitIntervalSet`. -/
theorem denseGridSeq_mem (n : ℕ) : denseGridSeq n ∈ unitIntervalSet := by
  rw [denseGridSeq_def, mem_unitIntervalSet_iff, toVec1_apply]
  have hpos : 0 < 1 / (3 : ℝ) ^ (n / 3 + 2) := by positivity
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with hm | hm | hm
  · simp only [denseGridVal, hm]; constructor <;> linarith [inv_pow3_le_ninth (n / 3)]
  · simp only [denseGridVal, hm]; constructor <;> linarith [inv_pow3_le_ninth (n / 3)]
  · simp only [denseGridVal, hm]; set r := n / 3
    have hlt : r + 1 < 2 * 2 ^ Nat.log 2 (r + 1) := by
      simpa [pow_succ'] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (r + 1)
    have hle := Nat.pow_log_le_self 2 (by omega : r + 1 ≠ 0)
    have hnum : 2 * (r + 1 - 2 ^ Nat.log 2 (r + 1)) + 1 ≤ 2 ^ (Nat.log 2 (r + 1) + 1) := by
      rw [pow_succ']; omega
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hnum)⟩
private lemma dyadic_odd_inj {j₁ j₂ a b : ℕ}
    (h : (2 * j₁ + 1) * 2 ^ a = (2 * j₂ + 1) * 2 ^ b) : a = b ∧ j₁ = j₂ := by
  wlog hab : a ≤ b generalizing a b j₁ j₂
  · obtain ⟨hba, hj⟩ := this h.symm (le_of_not_ge hab); exact ⟨hba.symm, hj.symm⟩
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab; rw [pow_add, mul_comm (2 ^ a), ← mul_assoc] at h
  have hc := mul_right_cancel₀ (pow_ne_zero a (by norm_num : (2 : ℕ) ≠ 0)) h
  cases c with
  | zero => simp at hc; exact ⟨rfl, by omega⟩
  | succ d => rw [pow_succ, ← mul_assoc] at hc; omega
private lemma not_three_dvd_mul_pow2 {a k : ℕ} (ha : ¬ 3 ∣ a) : ¬ 3 ∣ a * 2 ^ k := fun h ↦ by
  rcases Nat.prime_three.dvd_mul.mp h with h1 | h2
  · exact ha h1
  · have := Nat.prime_three.dvd_of_dvd_pow h2; omega
private lemma branch0_ne_dyadic (r j k : ℕ) :
    1 / 4 + 1 / (3 : ℝ) ^ (r + 2) ≠ ((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) := fun heq ↦ by
  have h1 := congrArg (· * (4 * (3 : ℝ) ^ (r + 2) * (2 : ℝ) ^ (k + 1))) heq
  have hnat : (3 ^ (r + 2) + 4) * 2 ^ (k + 1) = (2 * j + 1) * 4 * 3 ^ (r + 2) := by
    exact_mod_cast (by field_simp at h1; linarith :
      (3 ^ (r + 2) + 4 : ℝ) * (2 : ℝ) ^ (k + 1) = ((2 * j + 1 : ℕ) : ℝ) * 4 * (3 : ℝ) ^ (r + 2))
  have hdvd3 : 3 ∣ 3 ^ (r + 2) := dvd_pow_self 3 (by omega)
  exact not_three_dvd_mul_pow2 (fun h ↦ by have := (Nat.dvd_add_right hdvd3).mp h; omega)
    (hnat ▸ dvd_mul_of_dvd_right hdvd3 _)
private lemma branch1_ne_dyadic (r j k : ℕ) :
    3 / 4 - 1 / (3 : ℝ) ^ (r + 2) ≠ ((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) := fun heq ↦ by
  have h1 := congrArg (· * (4 * (3 : ℝ) ^ (r + 2) * (2 : ℝ) ^ (k + 1))) heq
  have hnat : 3 * 3 ^ (r + 2) * 2 ^ (k + 1) =
      (2 * j + 1) * 4 * 3 ^ (r + 2) + 4 * 2 ^ (k + 1) := by
    exact_mod_cast (by field_simp at h1; linarith : 3 * (3 : ℝ) ^ (r + 2) * (2 : ℝ) ^ (k + 1) =
      ((2 * j + 1 : ℕ) : ℝ) * 4 * (3 : ℝ) ^ (r + 2) + 4 * (2 : ℝ) ^ (k + 1))
  have hdvd3 : 3 ∣ 3 ^ (r + 2) := dvd_pow_self 3 (by omega)
  exact not_three_dvd_mul_pow2 (by omega) ((Nat.dvd_add_right (dvd_mul_of_dvd_right hdvd3 _)).mp
    (hnat ▸ dvd_mul_of_dvd_left (dvd_mul_right 3 _) _))
/-- `denseGridSeq` is injective. -/
theorem denseGridSeq_injective : Function.Injective denseGridSeq := by
  intro m n hmn; have hval := toVec1_injective hmn
  have hm_lt : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  have hn_lt : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  have hpow3 : ∀ r₁ r₂ : ℕ, (1 : ℝ) / 3 ^ (r₁ + 2) = 1 / 3 ^ (r₂ + 2) → r₁ = r₂ := fun r₁ r₂ h ↦
    (by omega : r₁ + 2 = r₂ + 2 → r₁ = r₂) (Nat.pow_right_injective (by norm_num : 2 ≤ 3) (by
      exact_mod_cast (by simpa [one_div, _root_.inv_inj] using h :
        (3 : ℝ) ^ (r₁ + 2) = 3 ^ (r₂ + 2))))
  rcases hm_lt with hm | hm | hm <;> rcases hn_lt with hn | hn | hn <;>
    simp only [denseGridVal, hm, hn] at hval
  · have := hpow3 (m / 3) (n / 3) (by linarith); omega
  · linarith [inv_pow3_le_ninth (m / 3), inv_pow3_le_ninth (n / 3)]
  · exact (branch0_ne_dyadic (m / 3) _ _ (by simpa using hval)).elim
  · linarith [inv_pow3_le_ninth (m / 3), inv_pow3_le_ninth (n / 3)]
  · have := hpow3 (m / 3) (n / 3) (by linarith); omega
  · exact (branch1_ne_dyadic (m / 3) _ _ (by simpa using hval)).elim
  · exact (branch0_ne_dyadic (n / 3) _ _ (by simpa using hval.symm)).elim
  · exact (branch1_ne_dyadic (n / 3) _ _ (by simpa using hval.symm)).elim
  · set r₁ := m / 3; set r₂ := n / 3; set k₁ := Nat.log 2 (r₁ + 1); set k₂ := Nat.log 2 (r₂ + 1)
    set j₁ := r₁ + 1 - 2 ^ k₁; set j₂ := r₂ + 1 - 2 ^ k₂
    have hnat : (2 * j₁ + 1) * 2 ^ (k₂ + 1) = (2 * j₂ + 1) * 2 ^ (k₁ + 1) := by
      exact_mod_cast (by field_simp at hval; linarith :
        ((2 * j₁ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k₂ + 1) = ((2 * j₂ + 1 : ℕ) : ℝ) * 2 ^ (k₁ + 1))
    obtain ⟨hk_eq, hj_eq⟩ := dyadic_odd_inj hnat; have hk : k₁ = k₂ := by omega
    have hle₁ : 2 ^ k₁ ≤ r₁ + 1 := Nat.pow_log_le_self 2 (by omega)
    have hle₂ : 2 ^ k₁ ≤ r₂ + 1 := hk ▸ Nat.pow_log_le_self 2 (by omega)
    have hr_succ : r₁ + 1 = r₂ + 1 := by
      rw [← Nat.add_sub_cancel' hle₁, ← Nat.add_sub_cancel' hle₂]
      exact congrArg (2 ^ k₁ + ·) (by simpa [j₁, j₂, hk] using hj_eq)
    omega
/-- `denseGridSeq` is dense in `unitIntervalSet`. -/
theorem unitIntervalSet_subset_closure_range_denseGridSeq :
    unitIntervalSet ⊆ closure (Set.range denseGridSeq) := by
  intro x hx; rw [mem_unitIntervalSet_iff] at hx; rw [Metric.mem_closure_iff]
  intro ε hε; obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have hpow_lt : (1 : ℝ) / 2 ^ k < ε := (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.lt_two_pow_self (n := k))).trans_lt hk
  have h2k_pos : 0 < 2 ^ k := Nat.pow_pos (by norm_num)
  let j : ℕ := min (2 ^ k - 1) ⌊x 0 * (2 : ℝ) ^ k⌋₊; let r : ℕ := 2 ^ k + j - 1
  have hr1 : r + 1 = 2 ^ k + j := Nat.sub_add_cancel (Nat.le_trans h2k_pos (Nat.le_add_right _ _))
  have hj_lt : j < 2 ^ k := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt h2k_pos zero_lt_one)
  have hlog : Nat.log 2 (r + 1) = k :=
    Nat.log_eq_of_pow_le_of_lt_pow (hr1 ▸ Nat.le_add_right _ _) (by rw [hr1, pow_succ']; omega)
  refine ⟨denseGridSeq (3 * r + 2), ⟨3 * r + 2, rfl⟩, ?_⟩
  rw [dist_comm, denseGridSeq_def, dist_fin_one, toVec1_apply]
  simp only [denseGridVal, show (3 * r + 2) % 3 = 2 by omega, show (3 * r + 2) / 3 = r by omega,
    hlog, show r + 1 - 2 ^ k = j by rw [hr1]; omega]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have hj_le : (j : ℝ) ≤ x 0 * (2 : ℝ) ^ k :=
    le_trans (Nat.cast_le.mpr (min_le_right _ _)) (Nat.floor_le (mul_nonneg hx.1 (by positivity)))
  have hle_j1 : x 0 * (2 : ℝ) ^ k ≤ (j : ℝ) + 1 := by
    by_cases hfl : ⌊x 0 * (2 : ℝ) ^ k⌋₊ ≤ 2 ^ k - 1
    · rw [show j = ⌊x 0 * (2 : ℝ) ^ k⌋₊ from min_eq_right hfl]; exact (Nat.lt_floor_add_one _).le
    · rw [show j = 2 ^ k - 1 from min_eq_left (by omega), show ((2 ^ k - 1 : ℕ) : ℝ) + 1 =
        (2 : ℝ) ^ k by rw [Nat.cast_sub h2k_pos, Nat.cast_pow]; norm_num]
      exact mul_le_of_le_one_left (by positivity) hx.2
  have hdiv : ((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) - x 0 =
      ((2 * (j : ℝ) + 1) - x 0 * (2 : ℝ) ^ (k + 1)) / (2 : ℝ) ^ (k + 1) := by push_cast; field_simp
  have hdiff : |((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) - x 0| ≤ 1 / (2 : ℝ) ^ (k + 1) := by
    rw [hdiv, abs_div, abs_of_pos hpow_pos]
    exact div_le_div_of_nonneg_right
      (abs_le.mpr ⟨by rw [pow_succ']; linarith, by rw [pow_succ']; linarith⟩) hpow_pos.le
  exact (hdiff.trans_lt (one_div_lt_one_div_of_lt (by positivity)
    (by rw [pow_succ']; linarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]))).trans hpow_lt

end UnitIntervalAndDenseSeq

/-! ### Squared-Exponential GP Variance Convergence Witness -/

section SqExpWitness

private lemma gaussianKernel_quad_pos {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {t : ℝ} (ht : 0 < t) {n : ℕ} {pts : Fin n → V}
    (hpts : Function.Injective pts) {c : Fin n → ℝ} (hc : c ≠ 0) :
    0 < star c ⬝ᵥ (kernelGramMatrix (RadialBasis.gaussianKernel t) pts *ᵥ c) := by
  cases n with
  | zero => exact (hc (Subsingleton.elim c 0)).elim
  | succ m =>
    have hcpd := ((Matrix.isStrictlyCPD_iff).mp
      (RadialBasis.isStrictlyCPD_bot_gaussianKernel (V := V) ht)).2 m pts hpts c hc
      (fun p hp ↦ by simp only [Submodule.mem_bot] at hp; subst hp; simp)
    rwa [show star c ⬝ᵥ (kernelGramMatrix (RadialBasis.gaussianKernel t) pts *ᵥ c) =
      ∑ a, ∑ b, c a * c b * RadialBasis.gaussianKernel t (pts a) (pts b) by
      simp only [star_trivial, dotProduct, Matrix.mulVec, kernelGramMatrix_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring]

private lemma isCovarianceKernel_gaussianKernel {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {t : ℝ} (ht : 0 < t) :
    IsCovarianceKernel (RadialBasis.gaussianKernel t (E := V)) := fun I ↦ by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun a b ↦ by simp [RadialBasis.gaussianKernel_symm]) fun v ↦ ?_
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let c : Fin (Fintype.card I) → ℝ := fun i ↦ v (e i)
  by_cases hc : c = 0
  · simp [show v = 0 from funext fun a ↦ by simpa [c] using congrFun hc (e.symm a)]
  · rw [show star v ⬝ᵥ ((Matrix.of fun a b : I ↦ RadialBasis.gaussianKernel t a.1 b.1) *ᵥ v) =
      star c ⬝ᵥ (kernelGramMatrix (RadialBasis.gaussianKernel t) (fun i ↦ (e i).1) *ᵥ c) by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, kernelGramMatrix_apply]
      rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; rw [← Equiv.sum_comp e]]
    exact (gaussianKernel_quad_pos ht (Subtype.coe_injective.comp e.injective) hc).le

/-- **Joint non-vacuity witness for uniform GP posterior variance convergence**: on
`unitIntervalSet` with `RadialBasis.gaussianKernel (1 / 2)` and `denseGridSeq`, all hypotheses of
`tendsto_sSup_gpPosteriorVar_zero` hold and the supremum posterior variance tends to `0`. -/
theorem exists_unitInterval_sqExp_variance_convergence_witness :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 1)))
      (k : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (seq : ℕ → EuclideanSpace ℝ (Fin 1)),
      X.Nonempty ∧ IsCompact X ∧ X.Infinite ∧ IsCovarianceKernel k ∧
      Function.Injective seq ∧ (∀ n, seq n ∈ X) ∧ X ⊆ closure (Set.range seq) ∧
      (∀ n : ℕ, 0 < n → (kernelGramMatrix k (fun i : Fin n ↦ seq i)).PosDef) ∧
      Tendsto (fun n ↦ sSup (gpPosteriorVar k (fun i : Fin n ↦ seq i) 0 '' X)) atTop (𝓝 0) := by
  let k : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    RadialBasis.gaussianKernel (1 / 2 : ℝ)
  have hk := isCovarianceKernel_gaussianKernel (V := EuclideanSpace ℝ (Fin 1)) (t := (1 / 2 : ℝ))
    (by norm_num)
  have hk_cont : Continuous (Function.uncurry k) := by
    rw [show Function.uncurry k = fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      Real.exp (-(1 / 2 : ℝ) * ‖p.1 - p.2‖ ^ 2) from
      funext fun p ↦ RadialBasis.gaussianKernel_def _ _ _]; fun_prop
  have hk_pos : ∀ x ∈ unitIntervalSet, 0 < k x x := fun x _ ↦ by
    rw [show k x x = 1 from RadialBasis.gaussianKernel_self _ _]; norm_num
  have hpd : ∀ n : ℕ, 0 < n → (kernelGramMatrix k (fun i : Fin n ↦ denseGridSeq i)).PosDef :=
    fun n _ ↦ Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext fun i j ↦ by
      simp [k, kernelGramMatrix_apply, RadialBasis.gaussianKernel_symm]) fun _ hc ↦
      gaussianKernel_quad_pos (t := (1 / 2 : ℝ)) (by norm_num)
        (denseGridSeq_injective.comp Fin.val_injective) hc
  exact ⟨unitIntervalSet, k, denseGridSeq, unitIntervalSet_nonempty, isCompact_unitIntervalSet,
    unitIntervalSet_infinite, hk, denseGridSeq_injective, denseGridSeq_mem,
    unitIntervalSet_subset_closure_range_denseGridSeq, hpd,
    tendsto_sSup_gpPosteriorVar_zero unitIntervalSet_nonempty isCompact_unitIntervalSet hk hk_cont
      hk_pos unitIntervalSet_subset_closure_range_denseGridSeq hpd⟩

end SqExpWitness

/-! ### Bi-Objective Smooth Stationary GP Convergence and Pareto Stability Witness -/

section BiObjectiveGPWitness

/-- The Kronecker identity kernel `(i, j) ↦ if i = j then 1 else 0` is a covariance kernel. -/
theorem isCovarianceKernel_kronecker {ι : Type*} [DecidableEq ι] :
    IsCovarianceKernel (fun i j : ι ↦ if i = j then (1 : ℝ) else 0) := fun I ↦ by
  have heq : (Matrix.of fun a b : I ↦ if a.1 = b.1 then (1 : ℝ) else 0) = (1 : Matrix I I ℝ) := by
    ext a b; simp only [Matrix.of_apply, Matrix.one_apply, Subtype.ext_iff]
  exact heq ▸ Matrix.PosSemidef.one
/-- Canonical probability measure on `Fin 4 → ℝ` with i.i.d. standard Gaussian coordinates. -/
noncomputable def biObjLaw : Measure (Fin 4 → ℝ) :=
  gaussianProcessLaw (fun _ : Fin 4 ↦ (0 : ℝ))
    (fun i j : Fin 4 ↦ if i = j then (1 : ℝ) else 0) isCovarianceKernel_kronecker
/-- Definitional unfolding of `biObjLaw`. -/
theorem biObjLaw_def : biObjLaw = gaussianProcessLaw (fun _ : Fin 4 ↦ (0 : ℝ))
    (fun i j : Fin 4 ↦ if i = j then (1 : ℝ) else 0) isCovarianceKernel_kronecker := rfl
/-- `biObjLaw` is a probability measure. -/
instance instIsProbabilityMeasureBiObjLaw : IsProbabilityMeasure biObjLaw := by
  rw [biObjLaw_def]; infer_instance
private lemma biObjLaw_coord_gp : IsGaussianProcess (fun i (ω : Fin 4 → ℝ) ↦ ω i) biObjLaw :=
  isGaussianProcess_eval_gaussianProcessLaw _ _ _
/-- Shared smooth stationary cosine covariance kernel `k(x, y) = cos ((x 0 - y 0) / 8)`. -/
noncomputable def biObjKernel (_ : Fin 2) (x y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.cos ((x 0 - y 0) / 8)
/-- Definitional unfolding of `biObjKernel`. -/
theorem biObjKernel_def (k : Fin 2) (x y : EuclideanSpace ℝ (Fin 1)) :
    biObjKernel k x y = Real.cos ((x 0 - y 0) / 8) := rfl
/-- Two independent smooth stationary Gaussian processes on `(Fin 4 → ℝ, biObjLaw)`. -/
noncomputable def biObjGP (k : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) (ω : Fin 4 → ℝ) : ℝ :=
  if k = 0 then ω 0 * Real.cos (x 0 / 8) + ω 1 * Real.sin (x 0 / 8)
  else ω 2 * Real.cos (x 0 / 8) + ω 3 * Real.sin (x 0 / 8)
/-- Definitional unfolding of `biObjGP`. -/
theorem biObjGP_def (k : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) (ω : Fin 4 → ℝ) :
    biObjGP k x ω = if k = 0 then ω 0 * Real.cos (x 0 / 8) + ω 1 * Real.sin (x 0 / 8)
      else ω 2 * Real.cos (x 0 / 8) + ω 3 * Real.sin (x 0 / 8) := rfl
/-- Evaluation of `biObjGP` at objective `0`. -/
@[simp, grind =] theorem biObjGP_zero (x : EuclideanSpace ℝ (Fin 1)) (ω : Fin 4 → ℝ) :
    biObjGP 0 x ω = ω 0 * Real.cos (x 0 / 8) + ω 1 * Real.sin (x 0 / 8) := rfl
/-- Evaluation of `biObjGP` at objective `1`. -/
@[simp, grind =] theorem biObjGP_one (x : EuclideanSpace ℝ (Fin 1)) (ω : Fin 4 → ℝ) :
    biObjGP 1 x ω = ω 2 * Real.cos (x 0 / 8) + ω 3 * Real.sin (x 0 / 8) := rfl
/-- `biObjKernel k` is a covariance kernel for each objective `k : Fin 2`. -/
theorem biObjKernel_isCovarianceKernel (k : Fin 2) : IsCovarianceKernel (biObjKernel k) := by
  let φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![Real.cos (x 0 / 8), Real.sin (x 0 / 8)]
  rw [show biObjKernel k = fun x y ↦ ⟪φ x, φ y⟫ by
    ext x y; rw [biObjKernel_def, PiLp.inner_apply]
    simp only [Fin.sum_univ_two, φ, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial]
    rw [show (x 0 - y 0) / 8 = x 0 / 8 - y 0 / 8 by ring, Real.cos_sub]; ring]
  exact isCovarianceKernel_inner φ
/-- Each objective `biObjGP k` is a Gaussian process under `biObjLaw`. -/
theorem isGaussianProcess_biObjGP (k : Fin 2) : IsGaussianProcess (biObjGP k) biObjLaw := by
  refine biObjLaw_coord_gp.of_isGaussianProcess fun x ↦ ?_; fin_cases k
  · exact ⟨{0, 1}, Real.cos (x 0 / 8) • ContinuousLinearMap.proj (R := ℝ) ⟨0, by simp⟩ +
      Real.sin (x 0 / 8) • ContinuousLinearMap.proj (R := ℝ) ⟨1, by simp⟩,
      fun ω ↦ by simp [mul_comm]⟩
  · exact ⟨{2, 3}, Real.cos (x 0 / 8) • ContinuousLinearMap.proj (R := ℝ) ⟨2, by simp⟩ +
      Real.sin (x 0 / 8) • ContinuousLinearMap.proj (R := ℝ) ⟨3, by simp⟩,
      fun ω ↦ by simp [mul_comm]⟩
/-- Each objective `biObjGP k x` has zero expectation under `biObjLaw`. -/
theorem integral_biObjGP (k : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    biObjLaw[biObjGP k x] = 0 := by
  have hint := fun i : Fin 4 ↦ (biObjLaw_coord_gp.hasGaussianLaw_eval i).integrable
  have hm : ∀ i : Fin 4, biObjLaw[fun ω : Fin 4 → ℝ ↦ ω i] = 0 := fun i ↦
    integral_eval_gaussianProcessLaw _ _ _ i
  have hlin : ∀ (i j : Fin 4) (c s : ℝ),
      biObjLaw[fun ω : Fin 4 → ℝ ↦ ω i * c + ω j * s] = 0 := fun i j c s ↦ by
    rw [integral_add ((hint i).mul_const c) ((hint j).mul_const s),
      integral_mul_const, integral_mul_const, hm i, hm j]; ring
  fin_cases k
  · change biObjLaw[fun ω : Fin 4 → ℝ ↦ ω 0 * Real.cos (x 0 / 8) + ω 1 * Real.sin (x 0 / 8)] = 0
    exact hlin 0 1 _ _
  · change biObjLaw[fun ω : Fin 4 → ℝ ↦ ω 2 * Real.cos (x 0 / 8) + ω 3 * Real.sin (x 0 / 8)] = 0
    exact hlin 2 3 _ _
/-- The covariance of `biObjGP k` under `biObjLaw` equals `biObjKernel k`. -/
theorem covariance_biObjGP (k : Fin 2) (x y : EuclideanSpace ℝ (Fin 1)) :
    cov[biObjGP k x, biObjGP k y; biObjLaw] = biObjKernel k x y := by
  have hmem := fun i : Fin 4 ↦ (biObjLaw_coord_gp.hasGaussianLaw_eval i).memLp_two
  have hcov : ∀ i j : Fin 4, cov[fun ω : Fin 4 → ℝ ↦ ω i, fun ω : Fin 4 → ℝ ↦ ω j; biObjLaw] =
      if i = j then 1 else 0 := fun i j ↦ covariance_eval_gaussianProcessLaw _ _ _ i j
  have hpair : ∀ (i j : Fin 4) (c₁ s₁ c₂ s₂ : ℝ), i ≠ j →
      cov[fun ω : Fin 4 → ℝ ↦ ω i * c₁ + ω j * s₁,
          fun ω : Fin 4 → ℝ ↦ ω i * c₂ + ω j * s₂; biObjLaw] = c₁ * c₂ + s₁ * s₂ := by
    intro i j c₁ s₁ c₂ s₂ hij
    change cov[(fun ω ↦ ω i * c₁) + (fun ω ↦ ω j * s₁),
      (fun ω ↦ ω i * c₂) + (fun ω ↦ ω j * s₂); biObjLaw] = _
    rw [covariance_add_left ((hmem i).mul_const c₁) ((hmem j).mul_const s₁)
        (((hmem i).mul_const c₂).add ((hmem j).mul_const s₂)),
      covariance_add_right ((hmem i).mul_const c₁) ((hmem i).mul_const c₂) ((hmem j).mul_const s₂),
      covariance_add_right ((hmem j).mul_const s₁) ((hmem i).mul_const c₂) ((hmem j).mul_const s₂)]
    simp [covariance_mul_const_left, covariance_mul_const_right, hcov, hij, hij.symm]
  rw [biObjKernel_def, show (x 0 - y 0) / 8 = x 0 / 8 - y 0 / 8 by ring, Real.cos_sub]
  fin_cases k <;> [exact hpair 0 1 _ _ _ _ (by decide); exact hpair 2 3 _ _ _ _ (by decide)]
private lemma continuous_biObjGP (k : Fin 2) (ω : Fin 4 → ℝ) :
    Continuous (fun x ↦ biObjGP k x ω) := by
  fin_cases k <;> exact (continuous_const.mul (Real.continuous_cos.comp
    ((PiLp.continuous_apply 2 _ 0).div_const 8))).add (continuous_const.mul
      (Real.continuous_sin.comp ((PiLp.continuous_apply 2 _ 0).div_const 8)))
private lemma posDef_biObj_nugget (k : Fin 2) (n : ℕ) :
    (nuggetMatrix (kernelGramMatrix (biObjKernel k) (fun i : Fin (n + 1) ↦ denseGridSeq i))
      (1 / 1000 : ℝ)).PosDef := posDef_nuggetMatrix_of_posSemidef
  (posSemidef_kernelGramMatrix (biObjKernel_isCovarianceKernel k) _) (by norm_num)

private lemma biObjGP_lip_bound (proj : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) :
    biObjLaw {ω : Fin 4 → ℝ | ∀ k : Fin 2, ∀ x ∈ unitIntervalSet,
      |biObjGP k x ω - biObjGP k (proj x) ω| ≤ 1 * dist x (proj x)}ᶜ ≤ ENNReal.ofReal (1 / 4) := by
  let bad : Fin 4 → Set (Fin 4 → ℝ) := fun j ↦ {ω | (4 : ℝ) < |ω j|}
  have hsub : {ω : Fin 4 → ℝ | ∀ k : Fin 2, ∀ x ∈ unitIntervalSet,
      |biObjGP k x ω - biObjGP k (proj x) ω| ≤ 1 * dist x (proj x)}ᶜ ⊆ ⋃ j : Fin 4, bad j := by
    intro ω hω; by_contra hnot; apply hω
    have hbd : ∀ j : Fin 4, |ω j| ≤ 4 := fun j ↦ by
      by_contra hlt; exact hnot (Set.mem_iUnion.mpr ⟨j, not_le.mp hlt⟩)
    intro k x _
    have hstep : ∀ (i j : Fin 4), |ω i * (Real.cos (x 0 / 8) - Real.cos (proj x 0 / 8)) +
        ω j * (Real.sin (x 0 / 8) - Real.sin (proj x 0 / 8))| ≤
        1 * dist x (proj x) := fun i j ↦ by
      have hc : |Real.cos (x 0 / 8) - Real.cos (proj x 0 / 8)| ≤ |x 0 - proj x 0| / 8 := by
        simpa [← sub_div, abs_div] using Real.abs_cos_sub_cos_le (x 0 / 8) (proj x 0 / 8)
      have hs : |Real.sin (x 0 / 8) - Real.sin (proj x 0 / 8)| ≤ |x 0 - proj x 0| / 8 := by
        simpa [← sub_div, abs_div] using Real.abs_sin_sub_sin_le (x 0 / 8) (proj x 0 / 8)
      calc _ ≤ |ω i * (Real.cos (x 0 / 8) - Real.cos (proj x 0 / 8))| +
              |ω j * (Real.sin (x 0 / 8) - Real.sin (proj x 0 / 8))| := abs_add_le _ _
        _ = |ω i| * |Real.cos (x 0 / 8) - Real.cos (proj x 0 / 8)| +
              |ω j| * |Real.sin (x 0 / 8) - Real.sin (proj x 0 / 8)| := by rw [abs_mul, abs_mul]
        _ ≤ 4 * (|x 0 - proj x 0| / 8) + 4 * (|x 0 - proj x 0| / 8) := add_le_add
            (mul_le_mul (hbd i) hc (abs_nonneg _) (by norm_num))
            (mul_le_mul (hbd j) hs (abs_nonneg _) (by norm_num))
        _ = 1 * dist x (proj x) := by rw [dist_fin_one]; ring
    fin_cases k
    · simpa [biObjGP_zero, mul_sub, add_sub_add_comm] using hstep 0 1
    · simpa [biObjGP_one, mul_sub, add_sub_add_comm] using hstep 2 3
  have hexp8 : Real.exp (-4 ^ 2 / 2) ≤ (1 / 16 : ℝ) := by
    have h256 : (256 : ℝ) ≤ Real.exp 8 := by
      have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
        (by linarith [Real.add_one_lt_exp one_ne_zero] : (2 : ℝ) ≤ Real.exp 1) 8
      rw [← Real.exp_nat_mul] at hpow; norm_num at hpow ⊢; exact hpow
    rw [show (-4 ^ 2 / 2 : ℝ) = -8 by norm_num, Real.exp_neg]
    exact (inv_anti₀ (by norm_num) h256).trans (by norm_num)
  have hbad : ∀ j : Fin 4, biObjLaw (bad j) ≤ ENNReal.ofReal (1 / 16) := fun j ↦ by
    have hm : biObjLaw[fun ω : Fin 4 → ℝ ↦ ω j] = 0 := integral_eval_gaussianProcessLaw _ _ _ j
    have hv : Var[fun ω : Fin 4 → ℝ ↦ ω j; biObjLaw] ≤ (1 : ℝ) ^ 2 := by
      rw [biObjLaw_def, variance_eval_gaussianProcessLaw]; norm_num
    have hreal : biObjLaw.real (bad j) ≤ 1 / 16 := by
      simpa [bad] using (prob_abs_gt_le_exp_of_hasGaussianLaw
        (biObjLaw_coord_gp.hasGaussianLaw_eval j) hm (by norm_num) (by norm_num) hv).trans hexp8
    rw [← ENNReal.ofReal_toReal (measure_ne_top biObjLaw (bad j))]
    exact ENNReal.ofReal_le_ofReal hreal
  calc biObjLaw _ ≤ biObjLaw (⋃ j : Fin 4, bad j) := measure_mono hsub
    _ ≤ ∑ j : Fin 4, biObjLaw (bad j) := (measure_iUnion_le _).trans_eq (tsum_fintype _)
    _ ≤ ∑ _j : Fin 4, ENNReal.ofReal (1 / 16) := Finset.sum_le_sum fun j _ ↦ hbad j
    _ = ENNReal.ofReal (1 / 4) := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast 4, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
private lemma biObj_var_le_25_div {k : Fin 2} {n : ℕ} (hn : 6 ≤ n) {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x = toVec1 (1 / 4) ∨ x = toVec1 (3 / 4)) :
    gpPosteriorVar (biObjKernel k) (fun i : Fin (n + 1) ↦ denseGridSeq i) (1 / 1000 : ℝ) x ≤
      25 / (n + 1 : ℝ) := by
  classical
  set q := n / 3; set m := q / 2; set η : ℝ := 1 / (3 : ℝ) ^ (m + 2); have hqm : m < q := by omega
  have hη_le : η ≤ 12 / (n + 1 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (Nat.cast_add_one_pos n)]
    exact_mod_cast (calc 1 * (n + 1) ≤ 12 * (m + 2) := by omega
      _ ≤ 12 * 3 ^ (m + 2) := Nat.mul_le_mul_left 12 (Nat.lt_pow_self (by norm_num : 1 < 3)).le)
  let R : Finset ℕ := Finset.Ico m q; let off : ℕ := if x = toVec1 (1 / 4) then 0 else 1
  have hoff : off ≤ 1 := by dsimp [off]; split_ifs <;> omega
  let fidx : {r // r ∈ R} → Fin (n + 1) :=
    fun r ↦ ⟨3 * r.1 + off, by have := (Finset.mem_Ico.mp r.2).2; omega⟩
  let S : Finset (Fin (n + 1)) := R.attach.image fidx
  have hSne : S.Nonempty := ⟨fidx ⟨m, Finset.mem_Ico.mpr ⟨le_rfl, hqm⟩⟩,
    Finset.mem_image_of_mem _ (Finset.mem_attach _ _)⟩
  have hScard : S.card = q - m := by rw [Finset.card_image_of_injective _ (fun r₁ r₂ h ↦ by
    ext; have := congrArg Fin.val h; dsimp [fidx] at this; omega), Finset.card_attach, Nat.card_Ico]
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSne.card_pos
  have hS_inv : 1 / (S.card : ℝ) ≤ 12 / (n + 1 : ℝ) := by
    rw [hScard, div_le_div_iff₀ (by rw [← hScard]; exact hS_pos) (Nat.cast_add_one_pos n)]
    exact_mod_cast (by omega : 1 * (n + 1) ≤ 12 * (q - m))
  have hclose : ∀ i ∈ S, |(denseGridSeq i) 0 - x 0| ≤ η := fun i hi ↦ by
    rcases Finset.mem_image.mp hi with ⟨⟨r, hr⟩, _, rfl⟩
    have hpow_le : (3 : ℝ) ^ (m + 2) ≤ (3 : ℝ) ^ (r + 2) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by have := (Finset.mem_Ico.mp hr).1; omega)
    have hne : toVec1 (3 / 4 : ℝ) ≠ toVec1 (1 / 4) := fun h ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h; norm_num at this
    rcases hx with rfl | rfl
    · simp only [fidx, off, ite_true, add_zero, denseGridSeq_def, toVec1_apply, denseGridVal,
        Nat.mul_mod_right, Nat.mul_div_right _ (by norm_num : 0 < 3), add_sub_cancel_left]
      rw [abs_of_pos (by positivity)]; exact one_div_le_one_div_of_le (by positivity) hpow_le
    · simp only [fidx, off, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), denseGridSeq_def,
        toVec1_apply, denseGridVal, show (3 * r + 1) % 3 = 1 by omega,
        show (3 * r + 1) / 3 = r by omega, sub_sub_cancel_left, abs_neg]
      rw [abs_of_pos (by positivity)]; exact one_div_le_one_div_of_le (by positivity) hpow_le
  let w : Fin (n + 1) → ℝ := fun i ↦ if i ∈ S then (1 : ℝ) / S.card else 0
  have hle := gpPosteriorVar_le_quadForm (posDef_biObj_nugget k n) x w
  have hkxx : biObjKernel k x x = 1 := by simp [biObjKernel_def]
  have hcross : 1 - η ≤ w ⬝ᵥ kernelCrossVec (biObjKernel k) (fun i ↦ denseGridSeq i) x := by
    have hterm : ∀ i ∈ S, 1 - η ≤ biObjKernel k x (denseGridSeq i) := fun i hi ↦ by
      have hc := Real.abs_cos_sub_cos_le ((x 0 - (denseGridSeq i) 0) / 8) 0
      rw [Real.cos_zero, sub_zero, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8),
        abs_sub_comm (x 0)] at hc
      have h3 : |(denseGridSeq i) 0 - x 0| / 8 ≤ η := by
        linarith [hclose i hi, abs_nonneg ((denseGridSeq i) 0 - x 0)]
      rw [biObjKernel_def]
      linarith [(le_abs_self _).trans (by simpa [abs_sub_comm] using hc.trans h3)]
    simp only [dotProduct, w, kernelCrossVec_apply, ite_mul, zero_mul, Finset.sum_ite_mem,
      Finset.univ_inter]
    calc 1 - η = ∑ _i ∈ S, ((1 : ℝ) / S.card) * (1 - η) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; field_simp [hS_pos.ne']
      _ ≤ ∑ i ∈ S, ((1 : ℝ) / S.card) * biObjKernel k x (denseGridSeq i) :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hterm i hi) (by positivity)
  have hsplit : w ⬝ᵥ (nuggetMatrix (kernelGramMatrix (biObjKernel k)
      (fun i ↦ denseGridSeq i)) (1 / 1000) *ᵥ w) = w ⬝ᵥ (kernelGramMatrix (biObjKernel k)
      (fun i ↦ denseGridSeq i) *ᵥ w) + (1 / 1000 : ℝ) * (w ⬝ᵥ w) := by
    rw [nuggetMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hgram : w ⬝ᵥ (kernelGramMatrix (biObjKernel k) (fun i ↦ denseGridSeq i) *ᵥ w) ≤ 1 := by
    rw [show w ⬝ᵥ (kernelGramMatrix (biObjKernel k) (fun i ↦ denseGridSeq i) *ᵥ w) =
      ∑ i ∈ S, ∑ j ∈ S, ((1 : ℝ) / S.card) * (((1 : ℝ) / S.card) *
        biObjKernel k (denseGridSeq i) (denseGridSeq j)) by
      simp only [dotProduct, Matrix.mulVec, kernelGramMatrix_apply, w, ite_mul, zero_mul,
        Finset.sum_ite_mem, Finset.univ_inter, mul_ite, mul_zero]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring]
    calc _ ≤ ∑ _i ∈ S, ∑ _j ∈ S, ((1 : ℝ) / S.card) * (((1 : ℝ) / S.card) * 1) :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.cos_le_one _) (by positivity)) (by positivity)
      _ = 1 := by simp only [mul_one, Finset.sum_const, nsmul_eq_mul]; field_simp [hS_pos.ne']
  have hnorm : w ⬝ᵥ w = 1 / (S.card : ℝ) := by
    simp only [dotProduct, w, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]; field_simp [hS_pos.ne']
  rw [hsplit, hnorm, hkxx] at hle
  have h25 : 2 * (12 / (n + 1 : ℝ)) + (1 / 1000 : ℝ) * (12 / (n + 1 : ℝ)) ≤ 25 / (n + 1 : ℝ) := by
    rw [← add_mul, mul_div_assoc']; exact div_le_div_of_nonneg_right (by norm_num)
      (Nat.cast_add_one_pos n).le
  linarith [hle, hcross, hgram, mul_le_mul_of_nonneg_left hη_le (by norm_num : (0 : ℝ) ≤ 2),
    mul_le_mul_of_nonneg_left hS_inv (by norm_num : (0 : ℝ) ≤ 1 / 1000), h25]
private lemma biObj_variance_rate (k : Fin 2)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x = toVec1 (1 / 4) ∨ x = toVec1 (3 / 4)) :
    Tendsto (fun n : ℕ ↦ gridScaleFactor (1 / 2) 2 2 ((n + 1 : ℝ) * (n + 2 : ℝ)) *
      √(gpPosteriorVar (biObjKernel k) (fun i : Fin (n + 1) ↦ denseGridSeq i)
        (1 / 1000 : ℝ) x)) atTop (𝓝 0) := by
  let b : ℕ → ℝ := fun n ↦ (n + 1 : ℝ) * (n + 2 : ℝ)
  let g : ℕ → ℝ := fun n ↦ (gridScaleFactor (1 / 2) 2 2 (b n)) ^ 2 *
    gpPosteriorVar (biObjKernel k) (fun i : Fin (n + 1) ↦ denseGridSeq i) (1 / 1000 : ℝ) x
  have hv_nn : ∀ n : ℕ, 0 ≤ gpPosteriorVar (biObjKernel k) (fun i : Fin (n + 1) ↦ denseGridSeq i)
      (1 / 1000 : ℝ) x := fun n ↦
    gpPosteriorVar_nonneg (biObjKernel_isCovarianceKernel k) (by norm_num)
      (posDef_biObj_nugget k n) x
  have hg_tendsto : Tendsto g atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun n : ℕ ↦ 200 * (Real.log (n + 2 : ℝ) / (n + 1 : ℝ)))
        atTop (𝓝 0) := by
      have hbase := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
      rw [show (fun x : ℝ ↦ Real.log x ^ 1 / (1 * x + -1)) ∘ (fun n : ℕ ↦ (n : ℝ) + 2) =
        fun n : ℕ ↦ Real.log (n + 2 : ℝ) / (n + 1 : ℝ) by
        ext n; simp only [Function.comp_apply, pow_one, one_mul]; ring_nf] at hbase
      simpa [mul_zero] using hbase.const_mul 200
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog_div
      (Eventually.of_forall fun n ↦ mul_nonneg (sq_nonneg _) (hv_nn n)) ?_
    filter_upwards [eventually_ge_atTop 6] with n hn
    have harg_pos : 0 < 2 * ((2 : ℕ) : ℝ) * b n * ((2 : ℕ) : ℝ) / (1 / 2 : ℝ) := by
      simp only [b, Nat.cast_ofNat]
      exact div_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
    have ha_sq : (gridScaleFactor (1 / 2) 2 2 (b n)) ^ 2 ≤ 8 * Real.log (n + 2 : ℝ) := by
      have harg : 1 ≤ 2 * ((2 : ℕ) : ℝ) * b n * ((2 : ℕ) : ℝ) / (1 / 2 : ℝ) := by
        simp only [b, Nat.cast_ofNat]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      simp only [gridScaleFactor_def]
      rw [Real.sq_sqrt (mul_nonneg zero_le_two (Real.log_nonneg harg))]
      have hpow : 2 * ((2 : ℕ) : ℝ) * b n * ((2 : ℕ) : ℝ) / (1 / 2 : ℝ) ≤ (n + 2 : ℝ) ^ 4 := by
        simp only [b, Nat.cast_ofNat]
        have h8 : (8 : ℝ) ≤ n + 2 := by exact_mod_cast (by omega : 8 ≤ n + 2)
        have h16 : (16 : ℝ) ≤ (n + 2 : ℝ) ^ 2 := by nlinarith
        nlinarith [show (n + 1 : ℝ) ≤ (n + 2 : ℝ) by linarith, sq_nonneg (n + 2 : ℝ)]
      have hlog_le := Real.log_le_log harg_pos hpow; rw [Real.log_pow] at hlog_le; linarith
    have hn2 : (8 : ℝ) ≤ n + 2 := by exact_mod_cast (by omega : 8 ≤ n + 2)
    exact (mul_le_mul ha_sq (biObj_var_le_25_div hn hx) (hv_nn n)
      (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))).trans_eq (by ring)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hg_tendsto; rw [Real.sqrt_zero] at hsqrt
  exact Filter.Tendsto.congr (fun n ↦ by
    change √(g n) = _; simp only [g, b]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (gridScaleFactor_nonneg _ _ _ _)]) hsqrt
private lemma biObj_pareto_omega0 :
    let ω₀ : Fin 4 → ℝ := ![1, 0, 0, 1]
    (paretoFrontier unitIntervalSet (fun x k ↦ biObjGP k x ω₀)).Infinite ∧
      0 < hypervolume (paretoFrontier unitIntervalSet (fun x k ↦ biObjGP k x ω₀)) (fun _ ↦ 0) := by
  dsimp only; let ω₀ : Fin 4 → ℝ := ![1, 0, 0, 1]
  have hpi2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
  have hpset : paretoSet unitIntervalSet (fun x k ↦ biObjGP k x ω₀) = unitIntervalSet := by
    refine Set.Subset.antisymm (paretoSet_subset _ _) fun x hx ↦ ⟨hx, fun x' hx' hdom ↦ ?_⟩
    rcases mem_unitIntervalSet_iff.mp hx with ⟨hx0, hx1⟩; rcases mem_unitIntervalSet_iff.mp hx'
      with ⟨hx'0, hx'1⟩; rcases paretoDominates_iff.mp hdom with ⟨hle, _, hlt⟩
    have h0 : Real.cos (x 0 / 8) ≤ Real.cos (x' 0 / 8) := by simpa [ω₀] using hle 0
    have h1 : Real.sin (x 0 / 8) ≤ Real.sin (x' 0 / 8) := by simpa [ω₀] using hle 1
    have hx_le : x' 0 ≤ x 0 := by have := (Real.strictAntiOn_cos.le_iff_ge
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).mp h0; linarith
    have hx_ge : x 0 ≤ x' 0 := by have := (Real.strictMonoOn_sin.le_iff_le
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).mp h1; linarith
    have hxeq : x = x' := by ext i; fin_cases i; dsimp; linarith
    subst hxeq; exact lt_irrefl _ hlt
  have hpf_inf : (paretoFrontier unitIntervalSet (fun x k ↦ biObjGP k x ω₀)).Infinite := by
    rw [paretoFrontier_def, hpset]; refine unitIntervalSet_infinite.image fun x hx x' hx' hfx ↦ ?_
    rcases mem_unitIntervalSet_iff.mp hx with ⟨hx0, hx1⟩
    rcases mem_unitIntervalSet_iff.mp hx' with ⟨hx'0, hx'1⟩
    have h1 : Real.sin (x 0 / 8) = Real.sin (x' 0 / 8) := by simpa [ω₀] using congrFun hfx 1
    have hdiv := Real.strictMonoOn_sin.injOn ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ h1; ext i; fin_cases i; dsimp; linarith
  have hhv_pos : 0 < hypervolume (paretoFrontier unitIntervalSet (fun x k ↦ biObjGP k x ω₀))
      (fun _ ↦ 0) := by
    let xMid : EuclideanSpace ℝ (Fin 1) := toVec1 (1 / 2)
    have hxMid : xMid ∈ paretoSet unitIntervalSet (fun x k ↦ biObjGP k x ω₀) := by
      rw [hpset, mem_unitIntervalSet_iff]; norm_num [xMid]
    refine lt_of_lt_of_le ?_ (hypervolume_mono (Set.singleton_subset_iff.mpr
      (by rw [paretoFrontier_def]; exact ⟨xMid, hxMid, rfl⟩)) (fun _ : Fin 2 ↦ (0 : ℝ)))
    rw [hypervolume_singleton, Fin.prod_univ_two]
    simp only [sub_zero, xMid, ω₀, biObjGP_zero, biObjGP_one, toVec1_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, zero_mul, add_zero,
      zero_add, show (1 / 2 : ℝ) / 8 = 1 / 16 by norm_num]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.cos_pos_of_mem_Ioo
      ⟨by linarith, by linarith⟩)).ne' (ENNReal.ofReal_pos.mpr
        (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith))).ne'
  exact ⟨hpf_inf, hhv_pos⟩
/-- **Joint intended-domain non-vacuity witness for bi-objective GP convergence and Pareto
stability**: exhibits `biObjGP` on `biObjLaw` with kernel `biObjKernel`, noise `τSq = 1 / 1000`,
and dense sites `denseGridSeq` in `unitIntervalSet` satisfying
`prob_forall_gpPosteriorMean_nearest_grid_le_ge`,
`prob_eventually_gpPosteriorMean_nearest_grid_linf_le_ge`,
`dominatedRegion_paretoFrontier_subset_shift`, infinite Pareto frontier, and positive hypervolume
at `ω₀ = ![1, 0, 0, 1]`. -/
theorem exists_biObjective_gp_convergence_and_pareto_witness :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := unitIntervalSet
    let XGrid : Finset (EuclideanSpace ℝ (Fin 1)) := {toVec1 (1 / 4), toVec1 (3 / 4)}
    let proj : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ if x 0 ≤ 1 / 2 then toVec1 (1 / 4) else toVec1 (3 / 4)
    let τSq : ℝ := 1 / 1000; let b : ℕ → ℝ := fun n ↦ (n + 1 : ℝ) * (n + 2 : ℝ)
    let ω₀ : Fin 4 → ℝ := ![1, 0, 0, 1]
    X.Nonempty ∧ IsCompact X ∧ X.Infinite ∧
    (∀ x ∈ X, proj x ∈ XGrid) ∧ (∀ x ∈ X, dist x (proj x) ≤ (1 / 4 : ℝ)) ∧
    (∀ n, 0 < b n) ∧ Summable (fun n ↦ 1 / b n) ∧ (∑' n, 1 / b n) ≤ 1 ∧
    (∀ k, IsCovarianceKernel (biObjKernel k)) ∧ (∀ k, IsGaussianProcess (biObjGP k) biObjLaw) ∧
    (∀ k x, biObjLaw[biObjGP k x] = 0) ∧
    (∀ k x y, cov[biObjGP k x, biObjGP k y; biObjLaw] = biObjKernel k x y) ∧
    (∀ n : ℕ, ∀ k : Fin 2,
      (nuggetMatrix (kernelGramMatrix (biObjKernel k) (fun i : Fin (n + 1) ↦ denseGridSeq i))
        τSq).PosDef) ∧
    ((1 / 2 : ℝ) ≤ biObjLaw.real {ω | ∀ n : ℕ, ∀ k : Fin 2, ∀ x ∈ X,
      |biObjGP k x ω - gpPosteriorMean (biObjKernel k) (fun i : Fin (n + 1) ↦ denseGridSeq i)
        (fun i ↦ biObjGP k (denseGridSeq i) ω) τSq (proj x)| ≤
        gridScaleFactor (1 / 2) 2 XGrid.card (b n) *
          √(gpPosteriorVar (biObjKernel k) (fun i : Fin (n + 1) ↦ denseGridSeq i) τSq (proj x)) +
          1 * dist x (proj x)}) ∧
    (∀ {ε : ℝ}, (1 / 4 : ℝ) < ε →
      (1 / 2 : ℝ) ≤ biObjLaw.real {ω | ∀ᶠ n in atTop, ∀ x ∈ X,
        linfObjDist (fun k ↦ biObjGP k x ω)
          (fun k ↦ gpPosteriorMean (biObjKernel k) (fun i : Fin (n + 1) ↦ denseGridSeq i)
            (fun i ↦ biObjGP k (denseGridSeq i) ω) τSq (proj x)) ≤ ε}) ∧
    (∀ {ε : ℝ} {ω : Fin 4 → ℝ} {n : ℕ}, 0 ≤ ε →
      (∀ x ∈ X, linfObjDist (fun k ↦ biObjGP k x ω)
        (fun k ↦ gpPosteriorMean (biObjKernel k) (fun i : Fin (n + 1) ↦ denseGridSeq i)
          (fun i ↦ biObjGP k (denseGridSeq i) ω) τSq (proj x)) ≤ ε) →
      ∀ (r z : Fin 2 → ℝ),
        z ∈ dominatedRegion (paretoFrontier X
          (fun x k ↦ gpPosteriorMean (biObjKernel k) (fun i : Fin (n + 1) ↦ denseGridSeq i)
            (fun i ↦ biObjGP k (denseGridSeq i) ω) τSq (proj x))) r →
        (fun k ↦ z k - ε) ∈ dominatedRegion (paretoFrontier X (fun x k ↦ biObjGP k x ω))
          (fun k ↦ r k - ε)) ∧
    (paretoFrontier X (fun x k ↦ biObjGP k x ω₀)).Infinite ∧
    0 < hypervolume (paretoFrontier X (fun x k ↦ biObjGP k x ω₀)) (fun _ ↦ 0) := by
  dsimp only; let XGrid : Finset (EuclideanSpace ℝ (Fin 1)) := {toVec1 (1 / 4), toVec1 (3 / 4)}
  let proj : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ if x 0 ≤ 1 / 2 then toVec1 (1 / 4) else toVec1 (3 / 4)
  let τSq : ℝ := 1 / 1000; let b : ℕ → ℝ := fun n ↦ (n + 1 : ℝ) * (n + 2 : ℝ)
  have hproj_mem : ∀ x ∈ unitIntervalSet, proj x ∈ XGrid :=
    fun x _ ↦ by dsimp [proj, XGrid]; split_ifs <;> simp
  have hproj_dist : ∀ x ∈ unitIntervalSet, dist x (proj x) ≤ (1 / 4 : ℝ) := fun x hx ↦ by
    rcases mem_unitIntervalSet_iff.mp hx with ⟨hx0, hx1⟩; rw [dist_fin_one]; dsimp [proj]
    split_ifs <;> simp only [toVec1_apply] <;> rw [abs_le] <;> constructor <;> linarith
  have hb_pos : ∀ n : ℕ, 0 < b n := fun n ↦ by positivity
  have htel : ∀ N : ℕ, ∑ i ∈ Finset.range N, 1 / b i ≤ 1 := fun N ↦ by
    simp_rw [show ∀ i : ℕ, 1 / b i = 1 / (i + 1 : ℝ) - 1 / ((i + 1 : ℕ) + 1 : ℝ) from fun i ↦ by
      simp only [b]; push_cast; field_simp; ring]
    have hsum := Finset.sum_range_sub' (fun i : ℕ ↦ 1 / (i + 1 : ℝ)) N
    simp only [Nat.cast_zero, zero_add, div_one] at hsum
    linarith [hsum, show (0 : ℝ) ≤ 1 / (N + 1 : ℝ) by positivity]
  have hb_sum := summable_of_sum_range_le (fun n ↦ by positivity) htel
  have hb_le_one := Real.tsum_le_of_sum_range_le (fun n ↦ by positivity) htel
  have hpd := fun n k ↦ posDef_biObj_nugget k n; have hlip := biObjGP_lip_bound proj
  have hforall := prob_forall_gpPosteriorMean_nearest_grid_le_ge (K := 2) (by norm_num)
    (XGrid := XGrid) ⟨toVec1 (1 / 4), by simp [XGrid]⟩ hproj_mem (δ₁ := 1 / 4) (δ₂ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb_pos hb_sum hb_le_one
    biObjKernel_isCovarianceKernel isGaussianProcess_biObjGP integral_biObjGP covariance_biObjGP
    hlip (by norm_num [τSq]) hpd
  have hrate : ∀ k : Fin 2, ∀ x ∈ XGrid, Tendsto (fun n ↦ gridScaleFactor (1 / 2) 2 XGrid.card
      (b n) * √(gpPosteriorVar (biObjKernel k) (fun i : Fin (n + 1) ↦ denseGridSeq i) τSq x))
      atTop (𝓝 0) := fun k x hx ↦ by
    rw [Finset.card_pair (fun h ↦ by have := congrArg (fun v ↦ v 0) h; norm_num at this)]
    exact biObj_variance_rate k (by simpa [XGrid] using hx)
  exact ⟨unitIntervalSet_nonempty, isCompact_unitIntervalSet, unitIntervalSet_infinite,
    hproj_mem, hproj_dist, hb_pos, hb_sum, hb_le_one, biObjKernel_isCovarianceKernel,
    isGaussianProcess_biObjGP, integral_biObjGP, covariance_biObjGP, hpd, by linarith [hforall],
    fun {ε} hε ↦ by
      have h := prob_eventually_gpPosteriorMean_nearest_grid_linf_le_ge (K := 2) (by norm_num)
        (XGrid := XGrid) ⟨toVec1 (1 / 4), by simp [XGrid]⟩ hproj_mem hproj_dist (L := 1)
        (h := 1 / 4) (δ₁ := 1 / 4) (δ₂ := 1 / 2) (ε := ε) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb_pos hb_sum hb_le_one
        biObjKernel_isCovarianceKernel isGaussianProcess_biObjGP integral_biObjGP
        covariance_biObjGP hlip (by norm_num [τSq]) hpd hrate (by linarith)
      linarith,
    fun hε hunif r z hz ↦ dominatedRegion_paretoFrontier_subset_shift isCompact_unitIntervalSet
      (fun k ↦ (continuous_biObjGP k _).continuousOn) hε hunif r hz,
    biObj_pareto_omega0.1, biObj_pareto_omega0.2⟩
end BiObjectiveGPWitness
end Papers.arxiv_2310_15788
