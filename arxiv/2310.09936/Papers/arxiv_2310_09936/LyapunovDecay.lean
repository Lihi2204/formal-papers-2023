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
public import Papers.arxiv_2310_09936.YFlowBounds
public import Papers.arxiv_2310_09936.LyapunovNorm
public import Papers.arxiv_2310_09936.LyapunovDeriv
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Nonlinear Exponential Decay of the Smooth $L^{2m}$ Lyapunov Norm `lyapJ`

This module proves the weighted AM-GM derivative bound and whole-line exponential decay of `lyapJ`
along the extended nonlinear flow `yFlow`, for Álvaro Castañeda and Fernanda Torres, *A
nonautonomous $C^r-$topological equivalence involving contractions and unbounded nonlinearities*
(`arXiv:2310.09936v1`).

## Main declarations

* `Papers.arxiv_2310_09936.lyapJ_nonlinear_deriv_le` and
  `Papers.arxiv_2310_09936.lyapJ_nonlinear_decay_le`: weighted AM-GM derivative bound and
  whole-line exponential decay of `lyapJ` along `yFlow`.
-/

public section

open MeasureTheory Set

noncomputable section

namespace Papers.arxiv_2310_09936

private lemma lyapJ_inner_integrableOn {n : ℕ} {A : ℝ → LinOp n} {f : ℝ → Vec n → Vec n}
    {α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hP2 : SatisfiesP2 f γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f u 0 = 0) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m) (s : ℝ) (y_s : Vec n) :
    IntegrableOn (fun u : ℝ ↦ Real.exp ((2 * (m : ℝ)) * δ * u) *
        ‖phiExt A α ε (s + u) s y_s‖ ^ (2 * m - 2) *
        inner ℝ (phiExt A α ε (s + u) s y_s) (phiExt A α ε (s + u) s (extF f ε s y_s)))
      (Ioi (0 : ℝ)) := by
  obtain ⟨_, hγ₀, hf_lip⟩ := (satisfiesP2_iff f γ₀).mp hP2
  have hK_ext : 0 ≤ K_ext := k_ext_nonneg_of_bound hphi
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have ha_neg : -(2 * (m : ℝ) * (α - δ)) < 0 := by have := sub_pos.mpr hδα; nlinarith
  have hc1 : Continuous (fun u : ℝ ↦ phiExt A α ε (s + u) s y_s) :=
    ((continuous_phiExt (α := α) hA hε).comp
      ((continuous_const.add continuous_id).prodMk continuous_const)).clm_apply continuous_const
  have hc2 : Continuous (fun u : ℝ ↦ phiExt A α ε (s + u) s (extF f ε s y_s)) :=
    ((continuous_phiExt (α := α) hA hε).comp
      ((continuous_const.add continuous_id).prodMk continuous_const)).clm_apply continuous_const
  have hcont : Continuous (fun u : ℝ ↦ Real.exp ((2 * (m : ℝ)) * δ * u) *
      ‖phiExt A α ε (s + u) s y_s‖ ^ (2 * m - 2) *
      inner ℝ (phiExt A α ε (s + u) s y_s) (phiExt A α ε (s + u) s (extF f ε s y_s))) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hc1.norm.pow (2 * m - 2))).mul (hc1.inner hc2)
  refine (integrableOn_exp_neg_const_Ioi ha_neg (K_ext ^ (2 * m) * γ₀ * ‖y_s‖ ^ (2 * m))).mono'
    hcont.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine ae_of_all _ fun u (hu : 0 < u) ↦ ?_
  have hf_s : ‖extF f ε s y_s‖ ≤ γ₀ * ‖y_s‖ := by
    simpa [extF_zero hf0] using norm_extF_sub_le hγ₀ hf_lip ε s y_s 0
  have ha_le := phiExt_shift_norm_le hphi s y_s hu.le
  have hb_le : ‖phiExt A α ε (s + u) s (extF f ε s y_s)‖ ≤
      K_ext * Real.exp (-α * u) * (γ₀ * ‖y_s‖) :=
    (phiExt_shift_norm_le hphi s (extF f ε s y_s) hu.le).trans
      (mul_le_mul_of_nonneg_left hf_s (by positivity))
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (pow_nonneg (norm_nonneg (phiExt A α ε (s + u) s y_s)) _)]
  have hpow_comb : (K_ext * Real.exp (-α * u) * ‖y_s‖) ^ (2 * m - 1) *
      (K_ext * Real.exp (-α * u) * (γ₀ * ‖y_s‖)) =
      (K_ext ^ (2 * m) * γ₀ * ‖y_s‖ ^ (2 * m)) * Real.exp (-(2 * (m : ℝ) * α * u)) := by
    calc _ = γ₀ * ((K_ext * Real.exp (-α * u) * ‖y_s‖) ^ (2 * m - 1) *
          (K_ext * Real.exp (-α * u) * ‖y_s‖)) := by ring
      _ = γ₀ * ((K_ext * ‖y_s‖) ^ (2 * m) * Real.exp (-(2 * (m : ℝ) * α * u))) := by
          rw [pow_sub_one_mul_self (by omega : 1 ≤ 2 * m),
            mul_right_comm K_ext (Real.exp (-α * u)) ‖y_s‖, exp_neg_mul_pow_2m]
      _ = _ := by rw [mul_pow]; ring
  have hpow : ‖phiExt A α ε (s + u) s y_s‖ ^ (2 * m - 2) * ‖phiExt A α ε (s + u) s y_s‖ =
      ‖phiExt A α ε (s + u) s y_s‖ ^ (2 * m - 1) := by
    rw [← pow_succ]; congr 1; omega
  calc Real.exp ((2 * (m : ℝ)) * δ * u) * ‖phiExt A α ε (s + u) s y_s‖ ^ (2 * m - 2) *
        |inner ℝ (phiExt A α ε (s + u) s y_s) (phiExt A α ε (s + u) s (extF f ε s y_s))|
      ≤ Real.exp ((2 * (m : ℝ)) * δ * u) * ‖phiExt A α ε (s + u) s y_s‖ ^ (2 * m - 2) *
          (‖phiExt A α ε (s + u) s y_s‖ * ‖phiExt A α ε (s + u) s (extF f ε s y_s)‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
    _ = Real.exp ((2 * (m : ℝ)) * δ * u) * (‖phiExt A α ε (s + u) s y_s‖ ^ (2 * m - 1) *
          ‖phiExt A α ε (s + u) s (extF f ε s y_s)‖) := by
        rw [mul_assoc, ← mul_assoc (‖phiExt A α ε (s + u) s y_s‖ ^ (2 * m - 2)), hpow]
    _ ≤ Real.exp ((2 * (m : ℝ)) * δ * u) * ((K_ext * Real.exp (-α * u) * ‖y_s‖) ^ (2 * m - 1) *
          (K_ext * Real.exp (-α * u) * (γ₀ * ‖y_s‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha_le _)
          hb_le (norm_nonneg _) (by positivity)) (Real.exp_pos _).le
    _ = (K_ext ^ (2 * m) * γ₀ * ‖y_s‖ ^ (2 * m)) * Real.exp (-(2 * (m : ℝ) * (α - δ)) * u) := by
        rw [hpow_comb, mul_left_comm, ← Real.exp_add]; congr 2; ring

private lemma lyapJ_amgm_integral_le {n : ℕ} {A : ℝ → LinOp n} {M α ε δ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m) (s : ℝ) (y_s : Vec n) :
    ∫ u in Ioi (0 : ℝ),
        Real.exp ((2 * (m : ℝ)) * δ * u) * ‖phiExt A α ε (s + u) s y_s‖ ^ (2 * m - 1) *
          (Real.exp (-α * u) * ‖y_s‖) ≤
      ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ))) * lyapJ A α ε δ m s y_s := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hαδ_pos : 0 < α - δ := sub_pos.mpr hδα
  have ha_neg : -(2 * (m : ℝ) * (α - δ)) < 0 := by nlinarith
  let R : ℝ := (max M α - δ) / (α - δ)
  have hR_pos : 0 < R := div_pos (by linarith [le_max_right M α]) hαδ_pos
  let w₁ : ℝ := (2 * (m : ℝ) - 1) / (2 * (m : ℝ)); let w₂ : ℝ := 1 / (2 * (m : ℝ))
  have hw₁_nonneg : 0 ≤ w₁ := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact div_nonneg (by linarith) (by positivity)
  have hw₂_nonneg : 0 ≤ w₂ := by dsimp [w₂]; positivity
  have hw_sum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp; ring
  let X : ℝ → ℝ := fun u ↦
    Real.exp ((2 * (m : ℝ)) * δ * u) * ‖phiExt A α ε (s + u) s y_s‖ ^ (2 * m)
  let Y : ℝ → ℝ := fun u ↦ ‖y_s‖ ^ (2 * m) * Real.exp (-(2 * (m : ℝ) * (α - δ)) * u)
  let Z : ℝ → ℝ := fun u ↦ (X u) ^ w₁ * (Y u) ^ w₂
  have hX_int := lyapJ_integrableOn hA.continuous_A.continuousOn hε hphi hδα hm s y_s
  have hY_int := integrableOn_exp_neg_const_Ioi ha_neg (‖y_s‖ ^ (2 * m))
  have hZ_eq : ∀ u : ℝ, Z u = Real.exp ((2 * (m : ℝ)) * δ * u) *
      ‖phiExt A α ε (s + u) s y_s‖ ^ (2 * m - 1) * (Real.exp (-α * u) * ‖y_s‖) := fun u ↦ by
    have hXrpow : (X u) ^ w₁ = Real.exp ((2 * (m : ℝ) - 1) * δ * u) *
        ‖phiExt A α ε (s + u) s y_s‖ ^ (2 * m - 1) := by
      dsimp [X, w₁]
      rw [Real.mul_rpow (Real.exp_pos _).le (pow_nonneg (norm_nonneg _) _), ← Real.exp_mul,
        ← Real.rpow_natCast ‖phiExt A α ε (s + u) s y_s‖ (2 * m), ← Real.rpow_mul (norm_nonneg _),
        ← Real.rpow_natCast ‖phiExt A α ε (s + u) s y_s‖ (2 * m - 1)]
      rw [show (2 * (m : ℝ)) * δ * u * ((2 * (m : ℝ) - 1) / (2 * (m : ℝ))) =
          (2 * (m : ℝ) - 1) * δ * u by field_simp,
        show ((2 * m : ℕ) : ℝ) * ((2 * (m : ℝ) - 1) / (2 * (m : ℝ))) = ((2 * m - 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; field_simp]
    have hYrpow : (Y u) ^ w₂ = Real.exp ((δ - α) * u) * ‖y_s‖ := by
      dsimp [Y, w₂]
      rw [Real.mul_rpow (pow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le,
        ← Real.rpow_natCast ‖y_s‖ (2 * m), ← Real.rpow_mul (norm_nonneg _), ← Real.exp_mul,
        show ((2 * m : ℕ) : ℝ) * (1 / (2 * (m : ℝ))) = 1 by push_cast; field_simp,
        Real.rpow_one, show -(2 * (m : ℝ) * (α - δ)) * u * (1 / (2 * (m : ℝ))) = (δ - α) * u by
          field_simp; ring, mul_comm]
    have hexp : Real.exp ((2 * (m : ℝ) - 1) * δ * u) * Real.exp ((δ - α) * u) =
        Real.exp ((2 * (m : ℝ)) * δ * u) * Real.exp (-α * u) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    dsimp [Z]; rw [hXrpow, hYrpow]
    calc _ = (Real.exp ((2 * (m : ℝ) - 1) * δ * u) * Real.exp ((δ - α) * u)) *
          ‖phiExt A α ε (s + u) s y_s‖ ^ (2 * m - 1) * ‖y_s‖ := by ring
      _ = _ := by rw [hexp]; ring
  have hR2 : R ^ (-w₁) * R = R ^ w₂ := by
    calc R ^ (-w₁) * R = R ^ (-w₁) * R ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = R ^ (-w₁ + 1) := (Real.rpow_add hR_pos _ _).symm
      _ = R ^ w₂ := by congr 1; linarith [hw_sum]
  have hAM_pt : ∀ u : ℝ, Z u ≤ w₁ * R ^ w₂ * X u + w₂ * R ^ (-w₁) * Y u := fun u ↦ by
    have hX0 : 0 ≤ X u := mul_nonneg (Real.exp_pos _).le (pow_nonneg (norm_nonneg _) _)
    have hY0 : 0 ≤ Y u := mul_nonneg (pow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
    have ham := Real.geom_mean_le_arith_mean2_weighted hw₁_nonneg hw₂_nonneg
      (mul_nonneg hR_pos.le hX0) hY0 hw_sum
    have hR1 : R ^ (-w₁) * (R * X u) ^ w₁ = (X u) ^ w₁ := by
      rw [Real.mul_rpow hR_pos.le hX0, ← mul_assoc, ← Real.rpow_add hR_pos, neg_add_cancel,
        Real.rpow_zero, one_mul]
    calc Z u = R ^ (-w₁) * ((R * X u) ^ w₁ * (Y u) ^ w₂) := by dsimp [Z]; rw [← mul_assoc, hR1]
      _ ≤ R ^ (-w₁) * (w₁ * (R * X u) + w₂ * Y u) :=
          mul_le_mul_of_nonneg_left ham (Real.rpow_pos_of_pos hR_pos (-w₁)).le
      _ = w₁ * (R ^ (-w₁) * R) * X u + w₂ * R ^ (-w₁) * Y u := by ring
      _ = w₁ * R ^ w₂ * X u + w₂ * R ^ (-w₁) * Y u := by rw [hR2]
  have hZ_int : IntegrableOn Z (Ioi (0 : ℝ)) := by
    have hphi_cont : Continuous (fun u : ℝ ↦ phiExt A α ε (s + u) s y_s) :=
      ((continuous_phiExt (α := α) hA.continuous_A.continuousOn hε).comp
        ((continuous_const.add continuous_id).prodMk continuous_const)).clm_apply continuous_const
    have hZ_cont : Continuous Z :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (hphi_cont.norm.pow (2 * m)) |>.rpow_const fun _ ↦ Or.inr hw₁_nonneg).mul
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).rpow_const fun _ ↦ Or.inr hw₂_nonneg)
    refine ((hX_int.const_mul (w₁ * R ^ w₂)).add
      (hY_int.const_mul (w₂ * R ^ (-w₁)))).mono' hZ_cont.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ fun u _ ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (mul_nonneg (Real.exp_pos _).le
      (pow_nonneg (norm_nonneg _) _)) _) (Real.rpow_nonneg (mul_nonneg (pow_nonneg
        (norm_nonneg _) _) (Real.exp_pos _).le) _))]
    exact hAM_pt u
  have hY_le_RJ : ∫ u in Ioi (0 : ℝ), Y u ≤ R * lyapJ A α ε δ m s y_s := by
    have hMδ_pos : 0 < max M α - δ := by linarith [le_max_right M α]
    have hy_le : ‖y_s‖ ^ (2 * m) ≤ (2 * (m : ℝ)) * (max M α - δ) * lyapJ A α ε δ m s y_s := by
      have := mul_le_mul_of_nonneg_left (lyapJ_lower_bound hA hα hε hphi hδα hm s y_s)
        (by positivity : 0 ≤ (2 * (m : ℝ)) * (max M α - δ))
      rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
    have hY_eval : ∫ u in Ioi (0 : ℝ), Y u = (1 / ((2 * (m : ℝ)) * (α - δ))) * ‖y_s‖ ^ (2 * m) := by
      dsimp [Y]; rw [integral_const_mul, integral_exp_mul_Ioi ha_neg 0, mul_zero, Real.exp_zero]
      field_simp
    calc ∫ u in Ioi (0 : ℝ), Y u = (1 / ((2 * (m : ℝ)) * (α - δ))) * ‖y_s‖ ^ (2 * m) := hY_eval
      _ ≤ (1 / ((2 * (m : ℝ)) * (α - δ))) *
            ((2 * (m : ℝ)) * (max M α - δ) * lyapJ A α ε δ m s y_s) :=
          mul_le_mul_of_nonneg_left hy_le (by positivity)
      _ = R * lyapJ A α ε δ m s y_s := by dsimp [R]; field_simp
  have hint_lin := setIntegral_mono_on hZ_int ((hX_int.const_mul _).add (hY_int.const_mul _))
    measurableSet_Ioi fun u _ ↦ hAM_pt u
  change ∫ u in Ioi (0 : ℝ), Z u ≤
      ∫ u in Ioi (0 : ℝ), w₁ * R ^ w₂ * X u + w₂ * R ^ (-w₁) * Y u at hint_lin
  rw [integral_add (hX_int.const_mul _) (hY_int.const_mul _),
    integral_const_mul, integral_const_mul] at hint_lin
  rw [show (fun u : ℝ ↦ Real.exp ((2 * (m : ℝ)) * δ * u) *
      ‖phiExt A α ε (s + u) s y_s‖ ^ (2 * m - 1) * (Real.exp (-α * u) * ‖y_s‖)) = Z from
    funext fun u ↦ (hZ_eq u).symm]
  have hX_eq : ∫ u in Ioi (0 : ℝ), X u = lyapJ A α ε δ m s y_s :=
    (lyapJ_def A α ε δ m s y_s).symm
  calc ∫ u in Ioi (0 : ℝ), Z u
      ≤ w₁ * R ^ w₂ * (∫ u in Ioi (0 : ℝ), X u) + w₂ * R ^ (-w₁) * (∫ u in Ioi (0 : ℝ), Y u) :=
        hint_lin
    _ ≤ w₁ * R ^ w₂ * lyapJ A α ε δ m s y_s + w₂ * R ^ (-w₁) * (R * lyapJ A α ε δ m s y_s) := by
        rw [hX_eq]; gcongr
    _ = w₁ * R ^ w₂ * lyapJ A α ε δ m s y_s + w₂ * (R ^ (-w₁) * R) * lyapJ A α ε δ m s y_s := by
        ring
    _ = R ^ w₂ * lyapJ A α ε δ m s y_s := by rw [hR2, ← add_mul, ← add_mul, hw_sum, one_mul]

/-- Pointwise upper bound on the derivative of `lyapJ` along `yFlow` via weighted AM-GM. -/
theorem lyapJ_nonlinear_deriv_le {n : ℕ} {A : ℝ → LinOp n} {f : ℝ → Vec n → Vec n}
    {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m) (s t : ℝ) (η : Vec n) :
    -(2 * (m : ℝ)) * δ * lyapJ A α ε δ m s (yFlow A f α ε s t η) -
        ‖yFlow A f α ε s t η‖ ^ (2 * m) +
        (2 * (m : ℝ)) * ∫ u in Ioi (0 : ℝ),
          Real.exp ((2 * (m : ℝ)) * δ * u) *
            ‖phiExt A α ε (s + u) s (yFlow A f α ε s t η)‖ ^ (2 * m - 2) *
            inner ℝ (phiExt A α ε (s + u) s (yFlow A f α ε s t η))
              (phiExt A α ε (s + u) s (extF f ε s (yFlow A f α ε s t η))) ≤
      -‖yFlow A f α ε s t η‖ ^ (2 * m) -
        2 * (m : ℝ) *
          (δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ)))) *
          lyapJ A α ε δ m s (yFlow A f α ε s t η) := by
  obtain ⟨_, hγ₀, hf_lip⟩ := (satisfiesP2_iff f γ₀).mp hP2
  have hK_ext : 0 ≤ K_ext := k_ext_nonneg_of_bound hphi
  let y_s : Vec n := yFlow A f α ε s t η
  have hF_int := lyapJ_inner_integrableOn hA.continuous_A.continuousOn hP2 hf0 hε hphi hδα hm s y_s
  have hZ_int : IntegrableOn (fun u : ℝ ↦ (K_ext * γ₀) * (Real.exp ((2 * (m : ℝ)) * δ * u) *
      ‖phiExt A α ε (s + u) s y_s‖ ^ (2 * m - 1) * (Real.exp (-α * u) * ‖y_s‖))) (Ioi (0 : ℝ)) := by
    have ha_neg : -(2 * (m : ℝ) * (α - δ)) < 0 := by
      have : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
      have := sub_pos.mpr hδα; nlinarith
    have hc : Continuous (fun u : ℝ ↦ phiExt A α ε (s + u) s y_s) :=
      ((continuous_phiExt (α := α) hA.continuous_A.continuousOn hε).comp
        ((continuous_const.add continuous_id).prodMk continuous_const)).clm_apply continuous_const
    have hcont : Continuous (fun u : ℝ ↦ (K_ext * γ₀) * (Real.exp ((2 * (m : ℝ)) * δ * u) *
        ‖phiExt A α ε (s + u) s y_s‖ ^ (2 * m - 1) * (Real.exp (-α * u) * ‖y_s‖))) :=
      continuous_const.mul
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (hc.norm.pow (2 * m - 1))).mul
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const))
    refine (integrableOn_exp_neg_const_Ioi ha_neg (K_ext ^ (2 * m) * γ₀ * ‖y_s‖ ^ (2 * m))).mono'
      hcont.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ fun u (hu : 0 < u) ↦ ?_
    have ha_le := phiExt_shift_norm_le hphi s y_s hu.le
    rw [Real.norm_of_nonneg (by positivity)]
    calc (K_ext * γ₀) * (Real.exp ((2 * (m : ℝ)) * δ * u) *
          ‖phiExt A α ε (s + u) s y_s‖ ^ (2 * m - 1) * (Real.exp (-α * u) * ‖y_s‖))
        ≤ (K_ext * γ₀) * (Real.exp ((2 * (m : ℝ)) * δ * u) *
            (K_ext * Real.exp (-α * u) * ‖y_s‖) ^ (2 * m - 1) * (Real.exp (-α * u) * ‖y_s‖)) := by
          gcongr
      _ = γ₀ * ((K_ext * Real.exp (-α * u) * ‖y_s‖) ^ (2 * m - 1) *
            (K_ext * Real.exp (-α * u) * ‖y_s‖)) * Real.exp ((2 * (m : ℝ)) * δ * u) := by ring
      _ = γ₀ * ((K_ext * ‖y_s‖) ^ (2 * m) * Real.exp (-(2 * (m : ℝ) * α * u))) *
            Real.exp ((2 * (m : ℝ)) * δ * u) := by
          rw [pow_sub_one_mul_self (by omega : 1 ≤ 2 * m),
            mul_right_comm K_ext (Real.exp (-α * u)) ‖y_s‖, exp_neg_mul_pow_2m]
      _ = (K_ext ^ (2 * m) * γ₀ * ‖y_s‖ ^ (2 * m)) *
            (Real.exp (-(2 * (m : ℝ) * α * u)) * Real.exp ((2 * (m : ℝ)) * δ * u)) := by
          rw [mul_pow]; ring
      _ = (K_ext ^ (2 * m) * γ₀ * ‖y_s‖ ^ (2 * m)) * Real.exp (-(2 * (m : ℝ) * (α - δ)) * u) := by
          rw [← Real.exp_add]; congr 2; ring
  have hpt : ∀ u ∈ Ioi (0 : ℝ),
      Real.exp ((2 * (m : ℝ)) * δ * u) * ‖phiExt A α ε (s + u) s y_s‖ ^ (2 * m - 2) *
          inner ℝ (phiExt A α ε (s + u) s y_s) (phiExt A α ε (s + u) s (extF f ε s y_s)) ≤
        (K_ext * γ₀) * (Real.exp ((2 * (m : ℝ)) * δ * u) *
          ‖phiExt A α ε (s + u) s y_s‖ ^ (2 * m - 1) * (Real.exp (-α * u) * ‖y_s‖)) := by
    intro u (hu : 0 < u)
    have hf_s : ‖extF f ε s y_s‖ ≤ γ₀ * ‖y_s‖ := by
      simpa [extF_zero hf0] using norm_extF_sub_le hγ₀ hf_lip ε s y_s 0
    have hb : ‖phiExt A α ε (s + u) s (extF f ε s y_s)‖ ≤
        (K_ext * γ₀) * (Real.exp (-α * u) * ‖y_s‖) :=
      (phiExt_shift_norm_le hphi s (extF f ε s y_s) hu.le).trans
        ((mul_le_mul_of_nonneg_left hf_s (by positivity)).trans_eq (by ring))
    have hin := (real_inner_le_norm (phiExt A α ε (s + u) s y_s)
      (phiExt A α ε (s + u) s (extF f ε s y_s))).trans
      (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
    have hpow : ‖phiExt A α ε (s + u) s y_s‖ ^ (2 * m - 2) *
          ‖phiExt A α ε (s + u) s y_s‖ = ‖phiExt A α ε (s + u) s y_s‖ ^ (2 * m - 1) := by
      rw [← pow_succ]; congr 1; omega
    calc Real.exp ((2 * (m : ℝ)) * δ * u) * ‖phiExt A α ε (s + u) s y_s‖ ^ (2 * m - 2) *
          inner ℝ (phiExt A α ε (s + u) s y_s) (phiExt A α ε (s + u) s (extF f ε s y_s))
        ≤ Real.exp ((2 * (m : ℝ)) * δ * u) * ‖phiExt A α ε (s + u) s y_s‖ ^ (2 * m - 2) *
            (‖phiExt A α ε (s + u) s y_s‖ * ((K_ext * γ₀) * (Real.exp (-α * u) * ‖y_s‖))) :=
          mul_le_mul_of_nonneg_left hin (by positivity)
      _ = (K_ext * γ₀) * (Real.exp ((2 * (m : ℝ)) * δ * u) *
            ((‖phiExt A α ε (s + u) s y_s‖ ^ (2 * m - 2) * ‖phiExt A α ε (s + u) s y_s‖) *
              (Real.exp (-α * u) * ‖y_s‖))) := by ring
      _ = (K_ext * γ₀) * (Real.exp ((2 * (m : ℝ)) * δ * u) *
            ‖phiExt A α ε (s + u) s y_s‖ ^ (2 * m - 1) * (Real.exp (-α * u) * ‖y_s‖)) := by
          rw [hpow]; ring
  have hint_le : ∫ u in Ioi (0 : ℝ), Real.exp ((2 * (m : ℝ)) * δ * u) *
        ‖phiExt A α ε (s + u) s y_s‖ ^ (2 * m - 2) *
        inner ℝ (phiExt A α ε (s + u) s y_s) (phiExt A α ε (s + u) s (extF f ε s y_s)) ≤
      (K_ext * γ₀) * (((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ))) *
        lyapJ A α ε δ m s y_s) := by
    have h1 := setIntegral_mono_on hF_int hZ_int measurableSet_Ioi hpt
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (lyapJ_amgm_integral_le hA hα hε hphi hδα hm s y_s)
      (mul_nonneg hK_ext hγ₀))
  have h2m_le : 2 * (m : ℝ) * ∫ u in Ioi (0 : ℝ), Real.exp ((2 * (m : ℝ)) * δ * u) *
        ‖phiExt A α ε (s + u) s y_s‖ ^ (2 * m - 2) *
        inner ℝ (phiExt A α ε (s + u) s y_s) (phiExt A α ε (s + u) s (extF f ε s y_s)) ≤
      2 * (m : ℝ) * (K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ)))) *
        lyapJ A α ε δ m s y_s :=
    (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by ring)
  calc -(2 * (m : ℝ)) * δ * lyapJ A α ε δ m s y_s - ‖y_s‖ ^ (2 * m) +
        (2 * (m : ℝ)) * ∫ u in Ioi (0 : ℝ), Real.exp ((2 * (m : ℝ)) * δ * u) *
          ‖phiExt A α ε (s + u) s y_s‖ ^ (2 * m - 2) *
          inner ℝ (phiExt A α ε (s + u) s y_s) (phiExt A α ε (s + u) s (extF f ε s y_s))
      ≤ -(2 * (m : ℝ)) * δ * lyapJ A α ε δ m s y_s - ‖y_s‖ ^ (2 * m) +
          2 * (m : ℝ) * (K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ)))) *
            lyapJ A α ε δ m s y_s := add_le_add_right h2m_le _
    _ = -‖y_s‖ ^ (2 * m) - 2 * (m : ℝ) *
          (δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ)))) *
          lyapJ A α ε δ m s y_s := by ring

/-- Exponential decay of `lyapJ` along `u ↦ yFlow A f α ε u t η`. -/
theorem lyapJ_nonlinear_decay_le {n : ℕ} {A : ℝ → LinOp n} {f : ℝ → Vec n → Vec n}
    {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (t : ℝ) (η : Vec n) :
    lyapJ A α ε δ m s₂ (yFlow A f α ε s₂ t η) ≤
      lyapJ A α ε δ m s₁ (yFlow A f α ε s₁ t η) *
        Real.exp (-(2 * (m : ℝ)) *
          (δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ)))) * (s₂ - s₁)) := by
  let δ_m : ℝ := δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ)))
  have hdecay := decay_of_lyap_hasDerivAt
    (J := fun u ↦ lyapJ A α ε δ m u (yFlow A f α ε u t η)) (c := (m : ℝ) * δ_m)
    (fun u ↦ ⟨_, lyapJ_nonlinear_hasDerivAt hA.continuous_A.continuousOn hP2 hε hphi hδα hm u t η,
      by
        have hle := lyapJ_nonlinear_deriv_le hA hP2 hf0 hα hε hphi hδα hm u t η
        have hnn : 0 ≤ ‖yFlow A f α ε u t η‖ ^ (2 * m) := pow_nonneg (norm_nonneg _) _
        exact hle.trans (by
          rw [show -‖yFlow A f α ε u t η‖ ^ (2 * m) -
              2 * (m : ℝ) * δ_m * lyapJ A α ε δ m u (yFlow A f α ε u t η) =
              -(2 * ((m : ℝ) * δ_m)) * lyapJ A α ε δ m u (yFlow A f α ε u t η) -
                ‖yFlow A f α ε u t η‖ ^ (2 * m) by ring]
          exact sub_le_self _ hnn)⟩) hs
  simpa [δ_m, mul_assoc] using hdecay

end Papers.arxiv_2310_09936

end
