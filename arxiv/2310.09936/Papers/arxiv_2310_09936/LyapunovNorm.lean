module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Fernanda Torres, "A
   nonautonomous $C^r-$topological equivalence involving contractions and unbounded
   nonlinearities", arXiv:2310.09936v1, https://arxiv.org/abs/2310.09936. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09936.Defs
public import Papers.arxiv_2310_09936.FlowExtension
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth $L^{2m}$ Lyapunov Norm `lyapJ` and Linear Estimates

This module defines the smooth $L^{2m}$ time-dependent Lyapunov norm `lyapJ` associated with
`phiExt` and establishes its coercivity, upper bound, local Lipschitz continuity, and decay
along linear trajectories, for Álvaro Castañeda and Fernanda Torres, *A nonautonomous
$C^r-$topological equivalence involving contractions and unbounded nonlinearities*
(`arXiv:2310.09936v1`).

## Main declarations

* `Papers.arxiv_2310_09936.lyapJ`, `Papers.arxiv_2310_09936.lyapJ_def`,
  `Papers.arxiv_2310_09936.exp_neg_mul_pow_2m`,
  `Papers.arxiv_2310_09936.lyapJ_integrableOn`, `Papers.arxiv_2310_09936.lyapJ_nonneg`,
  `Papers.arxiv_2310_09936.lyapJ_smul`, `Papers.arxiv_2310_09936.lyapJ_lower_bound`,
  `Papers.arxiv_2310_09936.lyapJ_upper_bound`, and `Papers.arxiv_2310_09936.lyapJ_sub_le`:
  smooth $L^{2m}$ Lyapunov norm and uniform estimates.
* `Papers.arxiv_2310_09936.lyapJ_eq_tail_Ioi`, `Papers.arxiv_2310_09936.lyapJ_linear_eq`,
  `Papers.arxiv_2310_09936.lyapJ_linear_hasDerivAt`, and
  `Papers.arxiv_2310_09936.lyapJ_linear_decay_le`: tail representation, differentiation, and
  exponential decay along linear solutions.
-/

public section

open MeasureTheory Set

noncomputable section

namespace Papers.arxiv_2310_09936

/-! ### 1. Smooth $L^{2m}$ Lyapunov Function `lyapJ` -/

/-- Smooth $L^{2m}$ Lyapunov functional
`J(t, z) = ∫_{0}^{∞} exp (2 m δ u) * ‖Φ_ext(t + u, t) z‖^(2m) du`. -/
def lyapJ {n : ℕ} (A : ℝ → LinOp n) (α ε δ : ℝ) (m : ℕ) (t : ℝ) (z : Vec n) : ℝ :=
  ∫ u in Ioi (0 : ℝ), Real.exp ((2 * (m : ℝ)) * δ * u) * ‖phiExt A α ε (t + u) t z‖ ^ (2 * m)

theorem lyapJ_def {n : ℕ} (A : ℝ → LinOp n) (α ε δ : ℝ) (m : ℕ) (t : ℝ) (z : Vec n) :
    lyapJ A α ε δ m t z =
      ∫ u in Ioi (0 : ℝ),
        Real.exp ((2 * (m : ℝ)) * δ * u) * ‖phiExt A α ε (t + u) t z‖ ^ (2 * m) := by
  rfl

theorem integrableOn_exp_neg_const_Ioi {a : ℝ} (ha : a < 0) (c : ℝ) :
    IntegrableOn (fun u : ℝ ↦ c * Real.exp (a * u)) (Ioi (0 : ℝ)) :=
  (integrableOn_exp_mul_Ioi ha 0).const_mul c

theorem exp_neg_mul_pow_2m (c a u : ℝ) (m : ℕ) :
    (c * Real.exp (-a * u)) ^ (2 * m) = c ^ (2 * m) * Real.exp (-(2 * (m : ℝ) * a * u)) := by
  rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

theorem pow_sub_one_mul_self {x : ℝ} {k : ℕ} (hk : 1 ≤ k) : x ^ (k - 1) * x = x ^ k := by
  nth_rw 2 [← pow_one x]; rw [← pow_add]; congr 1; omega

theorem phiExt_shift_norm_le {n : ℕ} {A : ℝ → LinOp n} {α ε K_ext : ℝ}
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (t : ℝ) (z : Vec n) {u : ℝ} (hu : 0 ≤ u) :
    ‖phiExt A α ε (t + u) t z‖ ≤ K_ext * Real.exp (-α * u) * ‖z‖ := by
  have h1 := ContinuousLinearMap.le_opNorm (phiExt A α ε (t + u) t) z
  have h2 := hphi (t + u) t (by linarith)
  simp only [add_sub_cancel_left] at h2
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg z))

private lemma lyapJ_integrand_le {n : ℕ} {A : ℝ → LinOp n} {α ε δ K_ext : ℝ} {m : ℕ}
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (t : ℝ) (z : Vec n) {u : ℝ} (hu : 0 ≤ u) :
    Real.exp ((2 * (m : ℝ)) * δ * u) * ‖phiExt A α ε (t + u) t z‖ ^ (2 * m) ≤
      (K_ext * ‖z‖) ^ (2 * m) * Real.exp (-(2 * (m : ℝ) * (α - δ)) * u) := by
  have hnorm_le : ‖phiExt A α ε (t + u) t z‖ ≤ (K_ext * ‖z‖) * Real.exp (-α * u) :=
    (phiExt_shift_norm_le hphi t z hu).trans_eq (by ring)
  have hpow := (pow_le_pow_left₀ (norm_nonneg _) hnorm_le (2 * m)).trans_eq
    (exp_neg_mul_pow_2m (K_ext * ‖z‖) α u m)
  calc Real.exp ((2 * (m : ℝ)) * δ * u) * ‖phiExt A α ε (t + u) t z‖ ^ (2 * m)
      ≤ Real.exp ((2 * (m : ℝ)) * δ * u) *
          ((K_ext * ‖z‖) ^ (2 * m) * Real.exp (-(2 * (m : ℝ) * α * u))) :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = (K_ext * ‖z‖) ^ (2 * m) * Real.exp (-(2 * (m : ℝ) * (α - δ)) * u) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- Integrability of the `lyapJ` integrand on `(0, ∞)`. -/
theorem lyapJ_integrableOn {n : ℕ} {A : ℝ → LinOp n} {α ε δ K_ext : ℝ} {m : ℕ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m) (t : ℝ) (z : Vec n) :
    IntegrableOn
      (fun u ↦ Real.exp ((2 * (m : ℝ)) * δ * u) * ‖phiExt A α ε (t + u) t z‖ ^ (2 * m))
      (Ioi (0 : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hneg : -(2 * (m : ℝ) * (α - δ)) < 0 := by have := sub_pos.mpr hδα; nlinarith
  have hphi_cont : Continuous (fun u : ℝ ↦ phiExt A α ε (t + u) t z) :=
    ((continuous_phiExt (α := α) hA hε).comp
      ((continuous_const.add continuous_id).prodMk continuous_const)).clm_apply continuous_const
  have hcont : Continuous
      (fun u : ℝ ↦ Real.exp ((2 * (m : ℝ)) * δ * u) * ‖phiExt A α ε (t + u) t z‖ ^ (2 * m)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hphi_cont.norm.pow (2 * m))
  refine (integrableOn_exp_neg_const_Ioi hneg ((K_ext * ‖z‖) ^ (2 * m))).mono'
    hcont.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine ae_of_all _ fun u (hu : 0 < u) ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (norm_nonneg _) _))]
  exact lyapJ_integrand_le hphi t z hu.le

/-- Nonnegativity of `lyapJ`. -/
theorem lyapJ_nonneg {n : ℕ} (A : ℝ → LinOp n) (α ε δ : ℝ) (m : ℕ) (t : ℝ) (z : Vec n) :
    0 ≤ lyapJ A α ε δ m t z :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
    mul_nonneg (Real.exp_pos _).le (pow_nonneg (norm_nonneg _) _)

/-- Positive homogeneity of degree `2 * m` for `lyapJ`. -/
theorem lyapJ_smul {n : ℕ} (A : ℝ → LinOp n) (α ε δ : ℝ) (m : ℕ) (t c : ℝ) (z : Vec n) :
    lyapJ A α ε δ m t (c • z) = |c| ^ (2 * m) * lyapJ A α ε δ m t z := by
  simp only [lyapJ, map_smul, norm_smul, Real.norm_eq_abs, mul_pow]
  rw [show (fun u : ℝ ↦ Real.exp ((2 * (m : ℝ)) * δ * u) *
      (|c| ^ (2 * m) * ‖phiExt A α ε (t + u) t z‖ ^ (2 * m))) =
    fun u : ℝ ↦ |c| ^ (2 * m) *
      (Real.exp ((2 * (m : ℝ)) * δ * u) * ‖phiExt A α ε (t + u) t z‖ ^ (2 * m)) by ext u; ring,
    integral_const_mul]

/-- Uniform lower coercivity bound for `lyapJ`. -/
theorem lyapJ_lower_bound {n : ℕ} {A : ℝ → LinOp n} {M α ε δ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m) (t : ℝ) (z : Vec n) :
    (1 / ((2 * (m : ℝ)) * (max M α - δ))) * ‖z‖ ^ (2 * m) ≤ lyapJ A α ε δ m t z := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hMδ_pos : 0 < max M α - δ := by linarith [le_max_right M α]
  have ha_neg : -(2 * (m : ℝ) * (max M α - δ)) < 0 := by nlinarith
  have hint_low := integrableOn_exp_neg_const_Ioi ha_neg (‖z‖ ^ (2 * m))
  have hint_J := lyapJ_integrableOn hA.continuous_A.continuousOn hε hphi hδα hm t z
  have hmono :
      (∫ u in Ioi (0 : ℝ), ‖z‖ ^ (2 * m) * Real.exp (-(2 * (m : ℝ) * (max M α - δ)) * u)) ≤
        lyapJ A α ε δ m t z := by
    refine setIntegral_mono_on hint_low hint_J measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hlow := norm_phiExt_ge_exp hA hα hε (t + u) t z
    simp only [add_sub_cancel_left, abs_of_pos hu] at hlow
    have hpow := (exp_neg_mul_pow_2m ‖z‖ (max M α) u m).symm.trans_le
      (pow_le_pow_left₀ (by positivity) hlow (2 * m))
    calc ‖z‖ ^ (2 * m) * Real.exp (-(2 * (m : ℝ) * (max M α - δ)) * u)
        = Real.exp ((2 * (m : ℝ)) * δ * u) *
            (‖z‖ ^ (2 * m) * Real.exp (-(2 * (m : ℝ) * max M α * u))) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp ((2 * (m : ℝ)) * δ * u) * ‖phiExt A α ε (t + u) t z‖ ^ (2 * m) :=
          mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
  have heval :
      (∫ u in Ioi (0 : ℝ), ‖z‖ ^ (2 * m) * Real.exp (-(2 * (m : ℝ) * (max M α - δ)) * u)) =
        (1 / ((2 * (m : ℝ)) * (max M α - δ))) * ‖z‖ ^ (2 * m) := by
    rw [integral_const_mul, integral_exp_mul_Ioi ha_neg 0, mul_zero, Real.exp_zero]; field_simp
  exact heval ▸ hmono

/-- Uniform upper bound for `lyapJ`. -/
theorem lyapJ_upper_bound {n : ℕ} {A : ℝ → LinOp n} {α ε δ K_ext : ℝ} {m : ℕ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m) (t : ℝ) (z : Vec n) :
    lyapJ A α ε δ m t z ≤ (K_ext ^ (2 * m) / ((2 * (m : ℝ)) * (α - δ))) * ‖z‖ ^ (2 * m) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hαδ_pos : 0 < α - δ := sub_pos.mpr hδα
  have ha_neg : -(2 * (m : ℝ) * (α - δ)) < 0 := by nlinarith
  have hint_up := integrableOn_exp_neg_const_Ioi ha_neg ((K_ext * ‖z‖) ^ (2 * m))
  have hmono := setIntegral_mono_on (lyapJ_integrableOn hA hε hphi hδα hm t z) hint_up
    measurableSet_Ioi fun _ (hu : 0 < _) ↦ lyapJ_integrand_le hphi t z hu.le
  have heval :
      (∫ u in Ioi (0 : ℝ), (K_ext * ‖z‖) ^ (2 * m) * Real.exp (-(2 * (m : ℝ) * (α - δ)) * u)) =
        (K_ext ^ (2 * m) / ((2 * (m : ℝ)) * (α - δ))) * ‖z‖ ^ (2 * m) := by
    rw [integral_const_mul, integral_exp_mul_Ioi ha_neg 0, mul_zero, Real.exp_zero, mul_pow]
    field_simp
  exact heval ▸ hmono

private lemma abs_pow_sub_pow_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {k : ℕ} (hk : 1 ≤ k) :
    |a ^ k - b ^ k| ≤ (k : ℝ) * (max a b) ^ (k - 1) * |a - b| := by
  rw [show a ^ k - b ^ k = (a - b) * ∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i) from
    ((Commute.all a b).mul_geom_sum₂ k).symm, abs_mul, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (pow_nonneg ha _) (pow_nonneg hb _))]
  have hsum_le : ∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i) ≤
      (k : ℝ) * (max a b) ^ (k - 1) := by
    calc ∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i)
        ≤ ∑ i ∈ Finset.range k, (max a b) ^ i * (max a b) ^ (k - 1 - i) :=
          Finset.sum_le_sum fun _ _ ↦ mul_le_mul (pow_le_pow_left₀ ha (le_max_left a b) _)
            (pow_le_pow_left₀ hb (le_max_right a b) _) (pow_nonneg hb _)
            (pow_nonneg (le_trans ha (le_max_left a b)) _)
      _ = ∑ _i ∈ Finset.range k, (max a b) ^ (k - 1) :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [← pow_add]; congr 1; have := Finset.mem_range.mp hi; omega
      _ = (k : ℝ) * (max a b) ^ (k - 1) := by simp
  exact (mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)).trans_eq (by ring)

/-- Local Lipschitz estimate for `lyapJ` in the spatial variable. -/
theorem lyapJ_sub_le {n : ℕ} {A : ℝ → LinOp n} {α ε δ K_ext : ℝ} {m : ℕ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m) (t : ℝ) (z₁ z₂ : Vec n) :
    |lyapJ A α ε δ m t z₁ - lyapJ A α ε δ m t z₂| ≤
      (K_ext ^ (2 * m) / (α - δ)) * (max ‖z₁‖ ‖z₂‖) ^ (2 * m - 1) * ‖z₁ - z₂‖ := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hαδ_pos : 0 < α - δ := sub_pos.mpr hδα
  have ha_neg : -(2 * (m : ℝ) * (α - δ)) < 0 := by nlinarith
  have hi1 := lyapJ_integrableOn hA hε hphi hδα hm t z₁
  have hi2 := lyapJ_integrableOn hA hε hphi hδα hm t z₂
  have hsub : lyapJ A α ε δ m t z₁ - lyapJ A α ε δ m t z₂ =
      ∫ u in Ioi (0 : ℝ), Real.exp ((2 * (m : ℝ)) * δ * u) *
        (‖phiExt A α ε (t + u) t z₁‖ ^ (2 * m) - ‖phiExt A α ε (t + u) t z₂‖ ^ (2 * m)) := by
    rw [lyapJ, lyapJ, ← integral_sub hi1 hi2]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  set C : ℝ := 2 * (m : ℝ) * K_ext ^ (2 * m) * (max ‖z₁‖ ‖z₂‖) ^ (2 * m - 1) * ‖z₁ - z₂‖
  have hK_ext : 0 ≤ K_ext := by
    have h0 := (norm_nonneg (phiExt A α ε 0 0)).trans (hphi 0 0 le_rfl)
    simpa using h0
  have hdiff_int : IntegrableOn (fun u ↦ Real.exp ((2 * (m : ℝ)) * δ * u) *
      (‖phiExt A α ε (t + u) t z₁‖ ^ (2 * m) - ‖phiExt A α ε (t + u) t z₂‖ ^ (2 * m)))
      (Ioi (0 : ℝ)) := (hi1.sub hi2).congr_fun (fun _ _ ↦ (mul_sub _ _ _).symm) measurableSet_Ioi
  have hnorm_bound : ∀ u ∈ Ioi (0 : ℝ), ‖Real.exp ((2 * (m : ℝ)) * δ * u) *
        (‖phiExt A α ε (t + u) t z₁‖ ^ (2 * m) - ‖phiExt A α ε (t + u) t z₂‖ ^ (2 * m))‖ ≤
      C * Real.exp (-(2 * (m : ℝ) * (α - δ)) * u) := fun u (hu : 0 < u) ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hL : ‖phiExt A α ε (t + u) t‖ ≤ K_ext * Real.exp (-α * u) := by
      simpa [add_sub_cancel_left] using hphi (t + u) t (by linarith)
    have hpow_diff := abs_pow_sub_pow_le (norm_nonneg (phiExt A α ε (t + u) t z₁))
      (norm_nonneg (phiExt A α ε (t + u) t z₂)) (by omega : 1 ≤ 2 * m)
    have hmax_le : max ‖phiExt A α ε (t + u) t z₁‖ ‖phiExt A α ε (t + u) t z₂‖ ≤
        (K_ext * Real.exp (-α * u)) * max ‖z₁‖ ‖z₂‖ :=
      max_le ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hL (le_max_left _ _) (norm_nonneg _) (by positivity)))
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hL (le_max_right _ _) (norm_nonneg _) (by positivity)))
    have hsub_le : |‖phiExt A α ε (t + u) t z₁‖ - ‖phiExt A α ε (t + u) t z₂‖| ≤
        (K_ext * Real.exp (-α * u)) * ‖z₁ - z₂‖ :=
      (abs_norm_sub_norm_le _ _).trans (by
        rw [← map_sub]; exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hL (norm_nonneg _)))
    have hmax_pow := pow_le_pow_left₀ (le_trans (norm_nonneg _) (le_max_left _ _)) hmax_le
      (2 * m - 1)
    have hpow_comb : (K_ext * Real.exp (-α * u)) ^ (2 * m - 1) * (K_ext * Real.exp (-α * u)) =
        K_ext ^ (2 * m) * Real.exp (-(2 * (m : ℝ) * α * u)) := by
      rw [pow_sub_one_mul_self (by omega : 1 ≤ 2 * m), exp_neg_mul_pow_2m]
    have hprod : ((2 * m : ℕ) : ℝ) *
          (max ‖phiExt A α ε (t + u) t z₁‖ ‖phiExt A α ε (t + u) t z₂‖) ^ (2 * m - 1) *
          |‖phiExt A α ε (t + u) t z₁‖ - ‖phiExt A α ε (t + u) t z₂‖| ≤
        C * Real.exp (-(2 * (m : ℝ) * α * u)) := by
      calc ((2 * m : ℕ) : ℝ) *
              (max ‖phiExt A α ε (t + u) t z₁‖ ‖phiExt A α ε (t + u) t z₂‖) ^ (2 * m - 1) *
              |‖phiExt A α ε (t + u) t z₁‖ - ‖phiExt A α ε (t + u) t z₂‖|
          ≤ (2 * (m : ℝ)) * ((K_ext * Real.exp (-α * u)) * max ‖z₁‖ ‖z₂‖) ^ (2 * m - 1) *
              ((K_ext * Real.exp (-α * u)) * ‖z₁ - z₂‖) := by push_cast; gcongr
        _ = (2 * (m : ℝ)) * ((K_ext * Real.exp (-α * u)) ^ (2 * m - 1) *
              (K_ext * Real.exp (-α * u))) * (max ‖z₁‖ ‖z₂‖) ^ (2 * m - 1) * ‖z₁ - z₂‖ := by
            rw [mul_pow]; ring
        _ = C * Real.exp (-(2 * (m : ℝ) * α * u)) := by rw [hpow_comb]; dsimp [C]; ring
    calc Real.exp ((2 * (m : ℝ)) * δ * u) *
          |‖phiExt A α ε (t + u) t z₁‖ ^ (2 * m) - ‖phiExt A α ε (t + u) t z₂‖ ^ (2 * m)|
        ≤ Real.exp ((2 * (m : ℝ)) * δ * u) * (C * Real.exp (-(2 * (m : ℝ) * α * u))) :=
          mul_le_mul_of_nonneg_left (hpow_diff.trans hprod) (Real.exp_pos _).le
      _ = C * Real.exp (-(2 * (m : ℝ) * (α - δ)) * u) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  calc |lyapJ A α ε δ m t z₁ - lyapJ A α ε δ m t z₂|
      = ‖∫ u in Ioi (0 : ℝ), Real.exp ((2 * (m : ℝ)) * δ * u) *
          (‖phiExt A α ε (t + u) t z₁‖ ^ (2 * m) - ‖phiExt A α ε (t + u) t z₂‖ ^ (2 * m))‖ := by
        rw [hsub, Real.norm_eq_abs]
    _ ≤ ∫ u in Ioi (0 : ℝ), ‖Real.exp ((2 * (m : ℝ)) * δ * u) *
          (‖phiExt A α ε (t + u) t z₁‖ ^ (2 * m) - ‖phiExt A α ε (t + u) t z₂‖ ^ (2 * m))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioi (0 : ℝ), C * Real.exp (-(2 * (m : ℝ) * (α - δ)) * u) :=
        setIntegral_mono_on hdiff_int.norm (integrableOn_exp_neg_const_Ioi ha_neg C)
          measurableSet_Ioi hnorm_bound
    _ = (K_ext ^ (2 * m) / (α - δ)) * (max ‖z₁‖ ‖z₂‖) ^ (2 * m - 1) * ‖z₁ - z₂‖ := by
        rw [integral_const_mul, integral_exp_mul_Ioi ha_neg 0, mul_zero, Real.exp_zero]
        dsimp [C]; field_simp

/-! ### 2. Tail Integral Representation and Linear Decay -/

theorem setIntegral_Ioi_shift_left (g : ℝ → ℝ) (t : ℝ) :
    ∫ v in Ioi t, g v = ∫ u in Ioi (0 : ℝ), g (t + u) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_add_left_eq_self (fun u ↦ (Ioi t).indicator g u) t]
  congr 1; funext u; by_cases hu : 0 < u <;> simp [hu]

theorem integrableOn_Ioi_shift_left {g : ℝ → ℝ} {t : ℝ}
    (hg : IntegrableOn (fun u ↦ g (t + u)) (Ioi (0 : ℝ))) :
    IntegrableOn g (Ioi t) := by
  rw [← integrable_indicator_iff measurableSet_Ioi]
  refine (((integrable_indicator_iff measurableSet_Ioi).mpr hg).comp_add_left (-t)).congr
    (ae_of_all _ fun v ↦ ?_)
  by_cases hv : t < v
  · simp [hv, show 0 < -t + v by linarith, add_neg_cancel_left]
  · simp [hv, show ¬ (0 < -t + v) by linarith]

/-- Tail integral representation of `lyapJ`. -/
theorem lyapJ_eq_tail_Ioi {n : ℕ} {A : ℝ → LinOp n} {α ε : ℝ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hε : 0 < ε)
    (δ : ℝ) (m : ℕ) (t : ℝ) (z : Vec n) :
    lyapJ A α ε δ m t z =
      Real.exp (-(2 * (m : ℝ)) * δ * t) *
        ∫ v in Ioi t, Real.exp ((2 * (m : ℝ)) * δ * v) *
          ‖phiExt A α ε v 0 (phiExt A α ε 0 t z)‖ ^ (2 * m) := by
  rw [setIntegral_Ioi_shift_left, ← integral_const_mul, lyapJ]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  have hcomp : phiExt A α ε (t + u) 0 (phiExt A α ε 0 t z) = phiExt A α ε (t + u) t z := by
    simpa [ContinuousLinearMap.comp_apply] using
      congr_arg (fun L : LinOp n ↦ L z) (phiExt_comp (α := α) hA hε (t + u) 0 t)
  have hexp : Real.exp (-(2 * (m : ℝ)) * δ * t) * Real.exp ((2 * (m : ℝ)) * δ * (t + u)) =
      Real.exp ((2 * (m : ℝ)) * δ * u) := by rw [← Real.exp_add]; congr 1; ring
  rw [hcomp, ← mul_assoc, hexp]

/-- Tail integral representation of `lyapJ` along a linear solution `phiExt A α ε s t ξ`. -/
theorem lyapJ_linear_eq {n : ℕ} {A : ℝ → LinOp n} {α ε : ℝ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hε : 0 < ε)
    (δ : ℝ) (m : ℕ) (s t : ℝ) (ξ : Vec n) :
    lyapJ A α ε δ m s (phiExt A α ε s t ξ) =
      Real.exp (-(2 * (m : ℝ)) * δ * s) *
        ∫ v in Ioi s, Real.exp ((2 * (m : ℝ)) * δ * v) * ‖phiExt A α ε v t ξ‖ ^ (2 * m) := by
  rw [lyapJ_eq_tail_Ioi hA hε δ m s (phiExt A α ε s t ξ)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
  have h1 : phiExt A α ε 0 s (phiExt A α ε s t ξ) = phiExt A α ε 0 t ξ := by
    simpa [ContinuousLinearMap.comp_apply] using
      congr_arg (fun L : LinOp n ↦ L ξ) (phiExt_comp (α := α) hA hε 0 s t)
  have h2 : phiExt A α ε v 0 (phiExt A α ε 0 t ξ) = phiExt A α ε v t ξ := by
    simpa [ContinuousLinearMap.comp_apply] using
      congr_arg (fun L : LinOp n ↦ L ξ) (phiExt_comp (α := α) hA hε v 0 t)
  rw [h1, h2]

/-- Differentiation of `lyapJ` along a linear solution `u ↦ phiExt A α ε u t ξ`. -/
theorem lyapJ_linear_hasDerivAt {n : ℕ} {A : ℝ → LinOp n} {α ε δ K_ext : ℝ} {m : ℕ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m) (s t : ℝ) (ξ : Vec n) :
    HasDerivAt (fun u ↦ lyapJ A α ε δ m u (phiExt A α ε u t ξ))
      (-(2 * (m : ℝ)) * δ * lyapJ A α ε δ m s (phiExt A α ε s t ξ) -
        ‖phiExt A α ε s t ξ‖ ^ (2 * m)) s := by
  let g : ℝ → ℝ := fun v ↦ Real.exp ((2 * (m : ℝ)) * δ * v) * ‖phiExt A α ε v t ξ‖ ^ (2 * m)
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((((continuous_phiExt (α := α) hA hε).comp (continuous_id.prodMk continuous_const)).clm_apply
        continuous_const).norm.pow (2 * m))
  have hg_int : ∀ a : ℝ, IntegrableOn g (Ioi a) := fun a ↦ by
    refine integrableOn_Ioi_shift_left (t := a) ?_
    have hshift : (fun u : ℝ ↦ g (a + u)) = fun u : ℝ ↦ Real.exp ((2 * (m : ℝ)) * δ * a) *
        (Real.exp ((2 * (m : ℝ)) * δ * u) *
          ‖phiExt A α ε (a + u) a (phiExt A α ε a t ξ)‖ ^ (2 * m)) := by
      ext u
      have hcomp : phiExt A α ε (a + u) a (phiExt A α ε a t ξ) = phiExt A α ε (a + u) t ξ := by
        simpa [ContinuousLinearMap.comp_apply] using
          congr_arg (fun L : LinOp n ↦ L ξ) (phiExt_comp (α := α) hA hε (a + u) a t)
      have hexp : Real.exp ((2 * (m : ℝ)) * δ * (a + u)) =
          Real.exp ((2 * (m : ℝ)) * δ * a) * Real.exp ((2 * (m : ℝ)) * δ * u) := by
        rw [← Real.exp_add]; congr 1; ring
      dsimp [g]; rw [hcomp, hexp]; ring
    rw [hshift]
    exact (lyapJ_integrableOn hA hε hphi hδα hm a (phiExt A α ε a t ξ)).const_mul _
  have htail_deriv : HasDerivAt (fun u ↦ ∫ v in Ioi u, g v) (-g s) s := by
    have heq : (fun u : ℝ ↦ ∫ v in Ioi u, g v) =
        fun u : ℝ ↦ (∫ v in Ioi s, g v) - ∫ v in s..u, g v := by
      ext u; rw [← intervalIntegral.integral_Ioi_sub_Ioi' (hg_int s) (hg_int u)]; ring
    rw [heq]
    have h1 : HasDerivAt (fun _ : ℝ ↦ ∫ v in Ioi s, g v) 0 s :=
      hasDerivAt_const s (∫ v in Ioi s, g v)
    have h2 : HasDerivAt (fun u ↦ ∫ v in s..u, g v) (g s) s :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable s s)
        (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
    exact (h1.sub h2).congr_deriv (zero_sub (g s))
  have hexp_deriv : HasDerivAt (fun u ↦ Real.exp (-(2 * (m : ℝ)) * δ * u))
      (-(2 * (m : ℝ)) * δ * Real.exp (-(2 * (m : ℝ)) * δ * s)) s := by
    simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-(2 * (m : ℝ)) * δ)).exp
  rw [show (fun u ↦ lyapJ A α ε δ m u (phiExt A α ε u t ξ)) =
      fun u ↦ Real.exp (-(2 * (m : ℝ)) * δ * u) * ∫ v in Ioi u, g v from
    funext fun u ↦ lyapJ_linear_eq hA hε δ m u t ξ]
  refine (hexp_deriv.mul htail_deriv).congr_deriv ?_
  have h1 : Real.exp (-(2 * (m : ℝ)) * δ * s) * Real.exp ((2 * (m : ℝ)) * δ * s) = 1 := by
    rw [← Real.exp_add]; simp
  have hg_cancel : Real.exp (-(2 * (m : ℝ)) * δ * s) * (-g s) =
      -‖phiExt A α ε s t ξ‖ ^ (2 * m) := by
    dsimp [g]; rw [mul_neg, ← mul_assoc, h1, one_mul]
  have hJ_s : Real.exp (-(2 * (m : ℝ)) * δ * s) * ∫ v in Ioi s, g v =
      lyapJ A α ε δ m s (phiExt A α ε s t ξ) := (lyapJ_linear_eq hA hε δ m s t ξ).symm
  calc (-(2 * (m : ℝ)) * δ * Real.exp (-(2 * (m : ℝ)) * δ * s)) * (∫ v in Ioi s, g v) +
        Real.exp (-(2 * (m : ℝ)) * δ * s) * (-g s)
      = -(2 * (m : ℝ)) * δ * (Real.exp (-(2 * (m : ℝ)) * δ * s) * ∫ v in Ioi s, g v) +
          Real.exp (-(2 * (m : ℝ)) * δ * s) * (-g s) := by ring
    _ = _ := by rw [hJ_s, hg_cancel, sub_eq_add_neg]

theorem decay_of_lyap_hasDerivAt {J : ℝ → ℝ} {c : ℝ}
    (hJ : ∀ u : ℝ, ∃ d : ℝ, HasDerivAt J d u ∧ d ≤ -(2 * c) * J u)
    {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    J s₂ ≤ J s₁ * Real.exp (-(2 * c) * (s₂ - s₁)) := by
  let h : ℝ → ℝ := fun u ↦ Real.exp (2 * c * u) * J u
  have h_anti : Antitone h := by
    choose d hd_deriv hd_le using hJ
    refine antitone_of_hasDerivAt_nonpos
      (f' := fun u ↦ Real.exp (2 * c * u) * (2 * c * J u + d u)) (fun u ↦ ?_) (fun u ↦ ?_)
    · have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (2 * c * x))
          (2 * c * Real.exp (2 * c * u)) u := by
        simpa [mul_comm] using ((hasDerivAt_id u).const_mul (2 * c)).exp
      exact (hexp.mul (hd_deriv u)).congr_deriv (by ring)
    · exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hd_le u])
  have hcancel : Real.exp (-(2 * c) * s₂) * Real.exp (2 * c * s₁) =
      Real.exp (-(2 * c) * (s₂ - s₁)) := by rw [← Real.exp_add]; congr 1; ring
  have hmul := mul_le_mul_of_nonneg_left (h_anti hs) (Real.exp_pos (-(2 * c) * s₂)).le
  calc J s₂ = Real.exp (-(2 * c) * s₂) * h s₂ := by
        dsimp [h]; rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (-(2 * c) * s₂) * h s₁ := hmul
    _ = J s₁ * (Real.exp (-(2 * c) * s₂) * Real.exp (2 * c * s₁)) := by dsimp [h]; ring
    _ = J s₁ * Real.exp (-(2 * c) * (s₂ - s₁)) := by rw [hcancel]

/-- Exponential decay of `lyapJ` along a linear solution `u ↦ phiExt A α ε u t ξ`. -/
theorem lyapJ_linear_decay_le {n : ℕ} {A : ℝ → LinOp n} {α ε δ K_ext : ℝ} {m : ℕ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (t : ℝ) (ξ : Vec n) :
    lyapJ A α ε δ m s₂ (phiExt A α ε s₂ t ξ) ≤
      lyapJ A α ε δ m s₁ (phiExt A α ε s₁ t ξ) * Real.exp (-(2 * (m : ℝ)) * δ * (s₂ - s₁)) := by
  have hdecay := decay_of_lyap_hasDerivAt (J := fun u ↦ lyapJ A α ε δ m u (phiExt A α ε u t ξ))
    (c := (m : ℝ) * δ) (fun u ↦ ⟨_, lyapJ_linear_hasDerivAt hA hε hphi hδα hm u t ξ, by
      have hnn : 0 ≤ ‖phiExt A α ε u t ξ‖ ^ (2 * m) := pow_nonneg (norm_nonneg _) _
      rw [show -(2 * (m : ℝ)) * δ * lyapJ A α ε δ m u (phiExt A α ε u t ξ) -
          ‖phiExt A α ε u t ξ‖ ^ (2 * m) =
          -(2 * ((m : ℝ) * δ)) * lyapJ A α ε δ m u (phiExt A α ε u t ξ) -
            ‖phiExt A α ε u t ξ‖ ^ (2 * m) by ring]
      exact sub_le_self _ hnn⟩) hs
  simpa [mul_assoc] using hdecay

end Papers.arxiv_2310_09936

end
