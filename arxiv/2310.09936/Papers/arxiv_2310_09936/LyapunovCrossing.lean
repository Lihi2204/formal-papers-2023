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
public import Papers.arxiv_2310_09936.LyapunovDecay
import Mathlib.Topology.Order.IntermediateValue

/-!
# Smooth $L^{2m}$ Lyapunov Crossing Times and Homeomorphisms

This module constructs the crossing-time functions `tauX` and `tauY` and the crossing
homeomorphisms `crossG` and `crossH` associated with the smooth $L^{2m}$ Lyapunov norm `lyapJ`,
establishing inverses, flow conjugacies, near-zero identities, uniform decay to zero, and uniform
coercivity for Álvaro Castañeda and Fernanda Torres, *A nonautonomous $C^r-$topological equivalence
involving contractions and unbounded nonlinearities* (`arXiv:2310.09936v1`). (Uniform-in-time
continuity and Theorems 3.6 and 4.2 live in `LyapunovEquivalence.lean`.)

## Main declarations

* `Papers.arxiv_2310_09936.tauX`, `Papers.arxiv_2310_09936.tauY`: linear and nonlinear
  unit-sphere crossing times for `lyapJ`, with uniqueness, flow invariance, continuity away from
  zero, and uniform asymptotic bounds.
* `Papers.arxiv_2310_09936.crossG`, `Papers.arxiv_2310_09936.crossH`: crossing-time
  homeomorphisms on `ℝ × Vec n`, exact inverses, flow conjugacies, near-zero linearizations,
  uniform convergence to zero, and uniform-in-time coercivity.
-/

public section

open Filter MeasureTheory Set Topology

noncomputable section

namespace Papers.arxiv_2310_09936

/-! ### 1. Basic Flow & Lyapunov Helpers -/

theorem lyapJ_zero {n : ℕ} (A : ℝ → LinOp n) (α ε δ : ℝ) {m : ℕ} (hm : 1 ≤ m) (u : ℝ) :
    lyapJ A α ε δ m u 0 = 0 := by
  have hne : 2 * m ≠ 0 := by omega
  have h := lyapJ_smul A α ε δ m u 0 0
  rwa [smul_zero, abs_zero, zero_pow hne, zero_mul] at h

theorem phiExt_apply_comp {n : ℕ} {A : ℝ → LinOp n} {α ε : ℝ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hε : 0 < ε) (t s r : ℝ) (ξ : Vec n) :
    phiExt A α ε t s (phiExt A α ε s r ξ) = phiExt A α ε t r ξ := by
  simpa [ContinuousLinearMap.comp_apply] using
    congr_arg (fun L : LinOp n ↦ L ξ) (phiExt_comp (α := α) hA hε t s r)

theorem phiExt_apply_inv {n : ℕ} {A : ℝ → LinOp n} {α ε : ℝ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hε : 0 < ε) (t s : ℝ) (ξ : Vec n) :
    phiExt A α ε t s (phiExt A α ε s t ξ) = ξ := by
  rw [phiExt_apply_comp hA hε t s t ξ, phiExt_self hA hε t, ContinuousLinearMap.id_apply]

theorem phiExt_ne_zero {n : ℕ} {A : ℝ → LinOp n} {α ε : ℝ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hε : 0 < ε) (s t : ℝ) {ξ : Vec n} (hξ : ξ ≠ 0) :
    phiExt A α ε s t ξ ≠ 0 := by
  intro h0; apply hξ; rw [← phiExt_apply_inv hA hε t s ξ, h0, map_zero]

theorem yFlow_ne_zero {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n} {α ε γ₀ : ℝ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hP2 : SatisfiesP2 f₀ γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hε : 0 < ε) (s t : ℝ) {η : Vec n} (hη : η ≠ 0) :
    yFlow A f₀ α ε s t η ≠ 0 := by
  intro h0; apply hη
  rw [← yFlow_self A f₀ α ε t η, ← yFlow_comp hA hP2 hε t s t η, h0,
    yFlow_zero hA hP2 hf0 hε t s]

theorem phiExt_norm_le_exp_all {n : ℕ} {A : ℝ → LinOp n} {M α ε : ℝ}
    (hA : IsUniformlyBoundedMatrix A M) (hα : 0 < α) (hε : 0 < ε) (s t : ℝ) (ξ : Vec n) :
    ‖phiExt A α ε s t ξ‖ ≤ ‖ξ‖ * Real.exp (max M α * |s - t|) := by
  have hlow := norm_phiExt_ge_exp hA hα hε t s (phiExt A α ε s t ξ)
  rw [phiExt_apply_inv hA.continuous_A.continuousOn hε t s ξ, abs_sub_comm] at hlow
  calc ‖phiExt A α ε s t ξ‖
      = (‖phiExt A α ε s t ξ‖ * Real.exp (-(max M α) * |s - t|)) *
          Real.exp (max M α * |s - t|) := by rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ ‖ξ‖ * Real.exp (max M α * |s - t|) :=
        mul_le_mul_of_nonneg_right hlow (Real.exp_pos _).le

theorem yFlow_norm_le_exp_all {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε γ₀ : ℝ} (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε) (s t : ℝ) (η : Vec n) :
    ‖yFlow A f₀ α ε s t η‖ ≤ ‖η‖ * Real.exp ((max M α + γ₀) * |s - t|) := by
  have h := dist_yFlow_le_exp hA hP2 hα hε s t η 0
  rwa [yFlow_zero hA.continuous_A.continuousOn hP2 hf0 hε s t, sub_zero, sub_zero] at h

theorem phiExt_norm_ge_backward {n : ℕ} {A : ℝ → LinOp n} {α ε K_ext : ℝ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hε : 0 < ε) (hK_ext : 0 < K_ext)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    {s t : ℝ} (hst : s ≤ t) (ξ : Vec n) :
    (1 / K_ext) * ‖ξ‖ * Real.exp (α * (t - s)) ≤ ‖phiExt A α ε s t ξ‖ := by
  have hup : ‖ξ‖ ≤ K_ext * Real.exp (-α * (t - s)) * ‖phiExt A α ε s t ξ‖ :=
    calc ‖ξ‖ = ‖phiExt A α ε t s (phiExt A α ε s t ξ)‖ := by rw [phiExt_apply_inv hA hε t s ξ]
      _ ≤ ‖phiExt A α ε t s‖ * ‖phiExt A α ε s t ξ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K_ext * Real.exp (-α * (t - s))) * ‖phiExt A α ε s t ξ‖ :=
          mul_le_mul_of_nonneg_right (hphi t s hst) (norm_nonneg _)
  have hpos : 0 < K_ext * Real.exp (-α * (t - s)) := mul_pos hK_ext (Real.exp_pos _)
  have hrew : (1 / K_ext) * ‖ξ‖ * Real.exp (α * (t - s)) =
      ‖ξ‖ / (K_ext * Real.exp (-α * (t - s))) := by
    rw [show α * (t - s) = -(-α * (t - s)) by ring, Real.exp_neg]; field_simp
  rw [hrew, div_le_iff₀ hpos]; linarith

theorem one_le_K_ext_of_bound {n : ℕ} {A : ℝ → LinOp n} {M α ε K_ext : ℝ}
    (hA : IsUniformlyBoundedMatrix A M) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r))) :
    1 ≤ K_ext := by
  have hn : 0 < n := pos_dim_of_isUniformlyBoundedMatrix hA
  let v : Vec n := EuclideanSpace.basisFun (Fin n) ℝ ⟨0, hn⟩
  have hv : ‖v‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 ⟨0, hn⟩
  have hle := hphi 0 0 le_rfl
  rw [phiExt_self hA.continuous_A.continuousOn hε 0, sub_self, mul_zero, Real.exp_zero,
    mul_one] at hle
  have h1 : (1 : ℝ) ≤ ‖ContinuousLinearMap.id ℝ (Vec n)‖ :=
    calc (1 : ℝ) = ‖ContinuousLinearMap.id ℝ (Vec n) v‖ := by simp [hv]
      _ ≤ ‖ContinuousLinearMap.id ℝ (Vec n)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖ContinuousLinearMap.id ℝ (Vec n)‖ := by rw [hv, mul_one]
  exact h1.trans hle

theorem K_ext_mul_gamma_lt_alpha {M α δ γ₀ K_ext : ℝ} {m : ℕ}
    (hδ0 : 0 < δ) (hδα : δ < α) (_hm : 1 ≤ m)
    (hδm : 0 < δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ)))) :
    K_ext * γ₀ < δ ∧ K_ext * γ₀ < α := by
  have hR1 : 1 ≤ (max M α - δ) / (α - δ) :=
    (one_le_div (sub_pos.mpr hδα)).mpr (by linarith [le_max_right M α])
  have hrpow1 : 1 ≤ ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ))) :=
    Real.one_le_rpow hR1 (by positivity)
  by_cases h : 0 ≤ K_ext * γ₀
  · have := le_mul_of_one_le_right h hrpow1; exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

private lemma rpow_2m_inv {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 1 ≤ m) :
    (x ^ (2 * m)) ^ (1 / (2 * (m : ℝ))) = x := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  rw [← Real.rpow_natCast x (2 * m), ← Real.rpow_mul hx,
    show ((2 * m : ℕ) : ℝ) * (1 / (2 * (m : ℝ))) = 1 by push_cast; field_simp, Real.rpow_one]

theorem rpow_inv_2m_pow {a : ℝ} (ha : 0 ≤ a) {m : ℕ} (hm : 1 ≤ m) :
    (a ^ (1 / (2 * (m : ℝ)))) ^ (2 * m) = a := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  rw [← Real.rpow_natCast _ (2 * m), ← Real.rpow_mul ha,
    show (1 / (2 * (m : ℝ))) * ((2 * m : ℕ) : ℝ) = 1 by push_cast; field_simp, Real.rpow_one]

private lemma lyapJ_pos_of_norm_pos {n : ℕ} {A : ℝ → LinOp n} {M α ε δ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m) (u : ℝ) {z : Vec n} (hz : 0 < ‖z‖) :
    0 < lyapJ A α ε δ m u z := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hMδ : 0 < max M α - δ := by linarith [le_max_right M α]
  have hden : 0 < 2 * (m : ℝ) * (max M α - δ) := by positivity
  exact lt_of_lt_of_le (mul_pos (one_div_pos.mpr hden) (pow_pos hz _))
    (lyapJ_lower_bound hA hα hε hphi hδα hm u z)

private lemma continuous_lyapJ_pt {n : ℕ} {A : ℝ → LinOp n} {α ε δ K_ext : ℝ} {m : ℕ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m) (u : ℝ) : Continuous (lyapJ A α ε δ m u) := by
  refine continuous_iff_continuousAt.mpr fun z₀ ↦ Metric.continuousAt_iff.mpr fun ρ hρ ↦ ?_
  let B : ℝ := max (‖z₀‖ + 1) 1
  let L : ℝ := (K_ext ^ (2 * m) / (α - δ)) * B ^ (2 * m - 1)
  have hK : 0 ≤ K_ext := k_ext_nonneg_of_bound hphi
  have hαδ : 0 < α - δ := sub_pos.mpr hδα
  have hL : 0 ≤ L := by positivity
  refine ⟨min 1 (ρ / (L + 1)), lt_min zero_lt_one (div_pos hρ (by positivity)), fun {z} hz ↦ ?_⟩
  rw [dist_eq_norm] at hz
  have hzn : ‖z‖ ≤ B :=
    (by linarith [norm_sub_norm_le z z₀, hz.trans_le (min_le_left _ _)] : ‖z‖ ≤ ‖z₀‖ + 1).trans
      (le_max_left _ _)
  have hz0n : ‖z₀‖ ≤ B := (by linarith : ‖z₀‖ ≤ ‖z₀‖ + 1).trans (le_max_left _ _)
  have hmax : (max ‖z‖ ‖z₀‖) ^ (2 * m - 1) ≤ B ^ (2 * m - 1) :=
    pow_le_pow_left₀ (le_trans (norm_nonneg _) (le_max_left _ _)) (max_le hzn hz0n) _
  have hle : |lyapJ A α ε δ m u z - lyapJ A α ε δ m u z₀| ≤ L * ‖z - z₀‖ :=
    (lyapJ_sub_le hA hε hphi hδα hm u z z₀).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax (by positivity)) (norm_nonneg _))
  rw [Real.dist_eq]
  calc |lyapJ A α ε δ m u z - lyapJ A α ε δ m u z₀| ≤ (L + 1) * ‖z - z₀‖ :=
        hle.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    _ < (L + 1) * (ρ / (L + 1)) :=
        mul_lt_mul_of_pos_left (hz.trans_le (min_le_right _ _)) (by positivity)
    _ = ρ := mul_div_cancel₀ ρ (by positivity)

theorem norm_le_of_lyapJ_eq_one {n : ℕ} {A : ℝ → LinOp n} {M α ε δ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m) {t : ℝ} {z : Vec n} (hz : lyapJ A α ε δ m t z = 1) :
    ‖z‖ ≤ ((2 * (m : ℝ)) * (max M α - δ)) ^ (1 / (2 * (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hMδ : 0 < max M α - δ := by linarith [le_max_right M α]
  have hlow := lyapJ_lower_bound hA hα hε hphi hδα hm t z; rw [hz] at hlow
  have hpow : ‖z‖ ^ (2 * m) ≤ (2 * (m : ℝ)) * (max M α - δ) := by
    have h1 := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 2 * (m : ℝ) * (max M α - δ))
    rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul, mul_one] at h1
  calc ‖z‖ = (‖z‖ ^ (2 * m)) ^ (1 / (2 * (m : ℝ))) := (rpow_2m_inv (norm_nonneg z) hm).symm
    _ ≤ ((2 * (m : ℝ)) * (max M α - δ)) ^ (1 / (2 * (m : ℝ))) :=
        Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) hpow (by positivity)

theorem le_norm_of_lyapJ_eq_one {n : ℕ} {A : ℝ → LinOp n} {M α ε δ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m) {t : ℝ} {z : Vec n} (hz : lyapJ A α ε δ m t z = 1) :
    ((2 * (m : ℝ)) * (α - δ) / K_ext ^ (2 * m)) ^ (1 / (2 * (m : ℝ))) ≤ ‖z‖ := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hK1 : 1 ≤ K_ext := one_le_K_ext_of_bound hA hε hphi
  have hαδ : 0 < α - δ := sub_pos.mpr hδα
  have hup := lyapJ_upper_bound hA.continuous_A.continuousOn hε hphi hδα hm t z; rw [hz] at hup
  have hpow : (2 * (m : ℝ)) * (α - δ) / K_ext ^ (2 * m) ≤ ‖z‖ ^ (2 * m) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hup (by positivity : 0 ≤ 2 * (m : ℝ) * (α - δ))
    rw [mul_one, ← mul_assoc,
      show 2 * (m : ℝ) * (α - δ) * (K_ext ^ (2 * m) / (2 * (m : ℝ) * (α - δ))) =
        K_ext ^ (2 * m) by field_simp] at h1
    linarith
  calc ((2 * (m : ℝ)) * (α - δ) / K_ext ^ (2 * m)) ^ (1 / (2 * (m : ℝ)))
      ≤ (‖z‖ ^ (2 * m)) ^ (1 / (2 * (m : ℝ))) :=
        Real.rpow_le_rpow (by positivity) hpow (by positivity)
    _ = ‖z‖ := rpow_2m_inv (norm_nonneg z) hm

theorem exists_exp_neg_mul_lt {A_c β ρ : ℝ} (hAc : 0 < A_c) (hβ : 0 < β) (hρ : 0 < ρ) :
    ∃ R : ℝ, 0 ≤ R ∧ A_c * Real.exp (-β * R) < ρ := by
  let R : ℝ := max (Real.log (A_c / ρ + 1) / β) 0
  refine ⟨R, le_max_right _ _, ?_⟩
  have hexp : A_c / ρ < Real.exp (β * R) := by
    have hlog_le : Real.log (A_c / ρ + 1) ≤ β * R := (div_le_iff₀' hβ).mp (le_max_left _ _)
    have := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (by positivity : 0 < A_c / ρ + 1)] at this; linarith
  rw [show -β * R = -(β * R) by ring, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
  exact (div_lt_iff₀ hρ).mp hexp |>.trans_eq (mul_comm _ _)

theorem exists_le_mul_exp {c β R : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ R ≤ c * Real.exp (β * R₀) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max ((max R 0 / c) / β) 0)
  refine ⟨(N : ℝ), Nat.cast_nonneg N, (le_max_left R 0).trans ?_⟩
  have h1 : max R 0 / c ≤ β * (N : ℝ) :=
    ((div_lt_iff₀' hβ).mp (lt_of_le_of_lt (le_max_left _ _) hN)).le
  have h2 : max R 0 / c ≤ Real.exp (β * (N : ℝ)) := by
    linarith [Real.add_one_le_exp (β * (N : ℝ))]
  have := mul_le_mul_of_nonneg_left h2 hc.le
  rwa [mul_div_cancel₀ _ hc.ne'] at this

/-! ### 2. Crossing Times `tauX` and `tauY` -/

/-- Linear unit-sphere crossing time `τ_x(t, ξ)` satisfying `J(τ_x, Φ_ext(τ_x, t) ξ) = 1` for
`ξ ≠ 0` (and `t` for `ξ = 0`). -/
def tauX {n : ℕ} (A : ℝ → LinOp n) (α ε δ : ℝ) (m : ℕ) (t : ℝ) (ξ : Vec n) : ℝ :=
  @ite _ (ξ = 0) (Classical.propDecidable _) t
    (@dite _ (∃ u : ℝ, lyapJ A α ε δ m u (phiExt A α ε u t ξ) = 1)
      (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ t))

/-- Nonlinear unit-sphere crossing time `τ_y(t, η)` satisfying `J(τ_y, y_ext(τ_y, t, η)) = 1` for
`η ≠ 0` (and `t` for `η = 0`). -/
def tauY {n : ℕ} (A : ℝ → LinOp n) (f₀ : ℝ → Vec n → Vec n) (α ε δ : ℝ) (m : ℕ)
    (t : ℝ) (η : Vec n) : ℝ :=
  @ite _ (η = 0) (Classical.propDecidable _) t
    (@dite _ (∃ u : ℝ, lyapJ A α ε δ m u (yFlow A f₀ α ε u t η) = 1)
      (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ t))

@[simp]
theorem tauX_zero {n : ℕ} (A : ℝ → LinOp n) (α ε δ : ℝ) (m : ℕ) (t : ℝ) :
    tauX A α ε δ m t 0 = t := by simp [tauX]

@[simp]
theorem tauY_zero {n : ℕ} (A : ℝ → LinOp n) (f₀ : ℝ → Vec n → Vec n) (α ε δ : ℝ) (m : ℕ)
    (t : ℝ) : tauY A f₀ α ε δ m t 0 = t := by simp [tauY]

private lemma strictAnti_of_lyapJ_decay {J : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hpos : ∀ u : ℝ, 0 < J u)
    (hdec : ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ → J s₂ ≤ J s₁ * Real.exp (-c * (s₂ - s₁))) :
    StrictAnti J := fun s₁ s₂ hs ↦ by
  have hneg : -c * (s₂ - s₁) < 0 := by nlinarith [sub_pos.mpr hs]
  exact (hdec s₁ s₂ hs.le).trans_lt
    ((mul_lt_iff_lt_one_right (hpos s₁)).mpr (Real.exp_lt_one_iff.mpr hneg))

private lemma exists_crossing_of_decay {J : ℝ → ℝ} {c : ℝ} (hJ_cont : Continuous J) (hc : 0 < c)
    (hJ_pos : ∀ u : ℝ, 0 < J u)
    (hdec : ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ → J s₂ ≤ J s₁ * Real.exp (-c * (s₂ - s₁))) :
    ∃ u : ℝ, J u = 1 := by
  have hJ0 : 0 < J 0 := hJ_pos 0
  have hle : ∃ a : ℝ, J a ≤ 1 := by
    obtain ⟨R, hR⟩ := exists_nat_gt (max (Real.log (J 0) / c) 0)
    have hRc : Real.log (J 0) < c * (R : ℝ) :=
      (div_lt_iff₀' hc).mp (lt_of_le_of_lt (le_max_left _ _) hR)
    refine ⟨R, (hdec 0 R (lt_of_le_of_lt (le_max_right _ _) hR).le).trans ?_⟩
    rw [sub_zero, ← Real.exp_log hJ0, ← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hge : ∃ b : ℝ, 1 ≤ J b := by
    obtain ⟨R, hR⟩ := exists_nat_gt (max (-Real.log (J 0) / c) 0)
    have hRc : -Real.log (J 0) < c * (R : ℝ) :=
      (div_lt_iff₀' hc).mp (lt_of_le_of_lt (le_max_left _ _) hR)
    have h0 := hdec (-R) 0 (by linarith [lt_of_le_of_lt (le_max_right _ _) hR])
    rw [sub_neg_eq_add, zero_add] at h0
    have hexp : J 0 * Real.exp (c * (R : ℝ)) ≤ J (-R) := by
      have := mul_le_mul_of_nonneg_right h0 (Real.exp_pos (c * (R : ℝ))).le
      rwa [mul_assoc, ← Real.exp_add, show -c * (R : ℝ) + c * (R : ℝ) = 0 by ring,
        Real.exp_zero, mul_one] at this
    refine ⟨-R, le_trans ?_ hexp⟩
    rw [← Real.exp_log hJ0, ← Real.exp_add]; exact Real.one_le_exp (by linarith)
  exact mem_range_of_exists_le_of_exists_ge hJ_cont hle hge

theorem lyapJ_linear_strictAnti {n : ℕ} {A : ℝ → LinOp n} {M α ε δ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδ0 : 0 < δ) (hδα : δ < α) (hm : 1 ≤ m) (t : ℝ) {ξ : Vec n} (hξ : ξ ≠ 0) :
    StrictAnti (fun u ↦ lyapJ A α ε δ m u (phiExt A α ε u t ξ)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  exact strictAnti_of_lyapJ_decay (by positivity : 0 < 2 * (m : ℝ) * δ)
    (fun u ↦ lyapJ_pos_of_norm_pos hA hα hε hphi hδα hm u
      (lt_of_lt_of_le (mul_pos (norm_pos_iff.mpr hξ) (Real.exp_pos _))
        (norm_phiExt_ge_exp hA hα hε u t ξ)))
    (fun s₁ s₂ hs ↦ by
      simpa [mul_assoc] using
        lyapJ_linear_decay_le hA.continuous_A.continuousOn hε hphi hδα hm hs t ξ)

theorem lyapJ_nonlinear_strictAnti {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m)
    (hδm : 0 < δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ))))
    (t : ℝ) {η : Vec n} (hη : η ≠ 0) :
    StrictAnti (fun u ↦ lyapJ A α ε δ m u (yFlow A f₀ α ε u t η)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  exact strictAnti_of_lyapJ_decay (mul_pos (by positivity : 0 < 2 * (m : ℝ)) hδm)
    (fun u ↦ lyapJ_pos_of_norm_pos hA hα hε hphi hδα hm u
      (lt_of_lt_of_le (mul_pos (norm_pos_iff.mpr hη) (Real.exp_pos _))
        (norm_yFlow_ge_exp hA hP2 hf0 hα hε u t η)))
    (fun s₁ s₂ hs ↦ by
      simpa [mul_assoc] using lyapJ_nonlinear_decay_le hA hP2 hf0 hα hε hphi hδα hm hs t η)

/-- Defining property of `tauX`: `lyapJ ... (tauX ... t ξ) (phiExt ... (tauX ... t ξ) t ξ) = 1`
whenever `ξ ≠ 0`. -/
theorem tauX_spec {n : ℕ} {A : ℝ → LinOp n} {M α ε δ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδ0 : 0 < δ) (hδα : δ < α) (hm : 1 ≤ m) (t : ℝ) {ξ : Vec n} (hξ : ξ ≠ 0) :
    lyapJ A α ε δ m (tauX A α ε δ m t ξ) (phiExt A α ε (tauX A α ε δ m t ξ) t ξ) = 1 := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hcont : Continuous (fun u ↦ lyapJ A α ε δ m u (phiExt A α ε u t ξ)) :=
    continuous_iff_continuousAt.mpr fun u ↦
      (lyapJ_linear_hasDerivAt hA.continuous_A.continuousOn hε hphi hδα hm u t ξ).continuousAt
  have hex : ∃ u : ℝ, lyapJ A α ε δ m u (phiExt A α ε u t ξ) = 1 :=
    exists_crossing_of_decay hcont (by positivity : 0 < 2 * (m : ℝ) * δ)
      (fun u ↦ lyapJ_pos_of_norm_pos hA hα hε hphi hδα hm u
        (lt_of_lt_of_le (mul_pos (norm_pos_iff.mpr hξ) (Real.exp_pos _))
          (norm_phiExt_ge_exp hA hα hε u t ξ)))
      (fun s₁ s₂ hs ↦ by
        simpa [mul_assoc] using
          lyapJ_linear_decay_le hA.continuous_A.continuousOn hε hphi hδα hm hs t ξ)
  have heq : tauX A α ε δ m t ξ = Classical.choose hex := by
    dsimp [tauX]
    split_ifs with h1
    · exact absurd h1 hξ
    · rfl
  rw [heq]; exact Classical.choose_spec hex

/-- Uniqueness of the crossing time `tauX`: if `lyapJ ... u (phiExt ... u t ξ) = 1`, then
`u = tauX ... t ξ`. -/
theorem tauX_unique {n : ℕ} {A : ℝ → LinOp n} {M α ε δ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδ0 : 0 < δ) (hδα : δ < α) (hm : 1 ≤ m) {t u : ℝ} {ξ : Vec n}
    (hu : lyapJ A α ε δ m u (phiExt A α ε u t ξ) = 1) :
    u = tauX A α ε δ m t ξ := by
  have hξ : ξ ≠ 0 := by
    rintro rfl; have := lyapJ_zero A α ε δ hm u; rw [map_zero] at hu; linarith
  exact (lyapJ_linear_strictAnti hA hα hε hphi hδ0 hδα hm t hξ).injective
    (hu.trans (tauX_spec hA hα hε hphi hδ0 hδα hm t hξ).symm)

/-- Defining property of `tauY`: `lyapJ ... (tauY ... t η) (yFlow ... (tauY ... t η) t η) = 1`
whenever `η ≠ 0`. -/
theorem tauY_spec {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m)
    (hδm : 0 < δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ))))
    (t : ℝ) {η : Vec n} (hη : η ≠ 0) :
    lyapJ A α ε δ m (tauY A f₀ α ε δ m t η)
      (yFlow A f₀ α ε (tauY A f₀ α ε δ m t η) t η) = 1 := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hcont : Continuous (fun u ↦ lyapJ A α ε δ m u (yFlow A f₀ α ε u t η)) :=
    continuous_iff_continuousAt.mpr fun u ↦
      (lyapJ_nonlinear_hasDerivAt hA.continuous_A.continuousOn hP2 hε hphi hδα hm u t
        η).continuousAt
  have hex : ∃ u : ℝ, lyapJ A α ε δ m u (yFlow A f₀ α ε u t η) = 1 :=
    exists_crossing_of_decay hcont (mul_pos (by positivity : 0 < 2 * (m : ℝ)) hδm)
      (fun u ↦ lyapJ_pos_of_norm_pos hA hα hε hphi hδα hm u
        (lt_of_lt_of_le (mul_pos (norm_pos_iff.mpr hη) (Real.exp_pos _))
          (norm_yFlow_ge_exp hA hP2 hf0 hα hε u t η)))
      (fun s₁ s₂ hs ↦ by
        simpa [mul_assoc] using lyapJ_nonlinear_decay_le hA hP2 hf0 hα hε hphi hδα hm hs t η)
  have heq : tauY A f₀ α ε δ m t η = Classical.choose hex := by
    dsimp [tauY]
    split_ifs with h1
    · exact absurd h1 hη
    · rfl
  rw [heq]; exact Classical.choose_spec hex

/-- Uniqueness of the crossing time `tauY`: if `lyapJ ... u (yFlow ... u t η) = 1`, then
`u = tauY ... t η`. -/
theorem tauY_unique {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m)
    (hδm : 0 < δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ))))
    {t u : ℝ} {η : Vec n} (hu : lyapJ A α ε δ m u (yFlow A f₀ α ε u t η) = 1) :
    u = tauY A f₀ α ε δ m t η := by
  have hη : η ≠ 0 := by
    rintro rfl
    rw [yFlow_zero hA.continuous_A.continuousOn hP2 hf0 hε u t, lyapJ_zero A α ε δ hm u] at hu
    linarith
  exact (lyapJ_nonlinear_strictAnti hA hP2 hf0 hα hε hphi hδα hm hδm t hη).injective
    (hu.trans (tauY_spec hA hP2 hf0 hα hε hphi hδα hm hδm t hη).symm)

/-- Flow invariance of `tauX` along `phiExt`: `tauX ... s (phiExt ... s t ξ) = tauX ... t ξ`. -/
theorem tauX_phiExt {n : ℕ} {A : ℝ → LinOp n} {M α ε δ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδ0 : 0 < δ) (hδα : δ < α) (hm : 1 ≤ m) (s t : ℝ) {ξ : Vec n} (hξ : ξ ≠ 0) :
    tauX A α ε δ m s (phiExt A α ε s t ξ) = tauX A α ε δ m t ξ := by
  have hspec := tauX_spec hA hα hε hphi hδ0 hδα hm t hξ
  rw [← phiExt_apply_comp hA.continuous_A.continuousOn hε _ s t ξ] at hspec
  exact (tauX_unique hA hα hε hphi hδ0 hδα hm hspec).symm

/-- Flow invariance of `tauY` along `yFlow`: `tauY ... s (yFlow ... s t η) = tauY ... t η`. -/
theorem tauY_yFlow {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m)
    (hδm : 0 < δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ))))
    (s t : ℝ) {η : Vec n} (hη : η ≠ 0) :
    tauY A f₀ α ε δ m s (yFlow A f₀ α ε s t η) = tauY A f₀ α ε δ m t η := by
  have hspec := tauY_spec hA hP2 hf0 hα hε hphi hδα hm hδm t hη
  rw [← yFlow_comp hA.continuous_A.continuousOn hP2 hε _ s t η] at hspec
  exact (tauY_unique hA hP2 hf0 hα hε hphi hδα hm hδm hspec).symm

private lemma continuousOn_tau_of_flow {n : ℕ} {A : ℝ → LinOp n} {α ε δ K_ext : ℝ} {m : ℕ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m)
    (flow : ℝ → ℝ → Vec n → Vec n) (τ : ℝ → Vec n → ℝ)
    (hflow_cont : ∀ u : ℝ, Continuous (fun p : ℝ × Vec n ↦ flow u p.1 p.2))
    (hanti : ∀ t : ℝ, ∀ x : Vec n, x ≠ 0 → StrictAnti (fun u ↦ lyapJ A α ε δ m u (flow u t x)))
    (hspec : ∀ t : ℝ, ∀ x : Vec n, x ≠ 0 → lyapJ A α ε δ m (τ t x) (flow (τ t x) t x) = 1) :
    ContinuousOn (fun p : ℝ × Vec n ↦ τ p.1 p.2) (univ ×ˢ {x : Vec n | x ≠ 0}) := by
  intro p₀ hp₀
  refine (Metric.continuousAt_iff.mpr fun r hr ↦ ?_).continuousWithinAt
  let τ₀ := τ p₀.1 p₀.2
  have hc_u : ∀ u : ℝ, Continuous (fun p : ℝ × Vec n ↦ lyapJ A α ε δ m u (flow u p.1 p.2)) :=
    fun u ↦ (continuous_lyapJ_pt hA hε hphi hδα hm u).comp (hflow_cont u)
  have h_ne : ∀ᶠ p : ℝ × Vec n in 𝓝 p₀, p.2 ≠ 0 :=
    (isOpen_ne.preimage continuous_snd).mem_nhds hp₀.2
  have h_lo : ∀ᶠ p : ℝ × Vec n in 𝓝 p₀,
      1 < lyapJ A α ε δ m (τ₀ - r) (flow (τ₀ - r) p.1 p.2) :=
    (hc_u (τ₀ - r)).continuousAt.eventually
      (lt_mem_nhds ((hspec p₀.1 p₀.2 hp₀.2) ▸ hanti p₀.1 p₀.2 hp₀.2 (by linarith)))
  have h_hi : ∀ᶠ p : ℝ × Vec n in 𝓝 p₀,
      lyapJ A α ε δ m (τ₀ + r) (flow (τ₀ + r) p.1 p.2) < 1 :=
    (hc_u (τ₀ + r)).continuousAt.eventually
      (gt_mem_nhds ((hspec p₀.1 p₀.2 hp₀.2) ▸ hanti p₀.1 p₀.2 hp₀.2 (by linarith)))
  obtain ⟨s, hs_pos, hs⟩ := Metric.eventually_nhds_iff.mp (h_ne.and (h_lo.and h_hi))
  refine ⟨s, hs_pos, fun {p} hp ↦ ?_⟩
  rcases hs hp with ⟨hp_ne, hp_lo, hp_hi⟩
  have hlt1 : τ₀ - r < τ p.1 p.2 := by
    by_contra hle; exact not_lt.mpr ((hanti p.1 p.2 hp_ne).antitone (not_lt.mp hle))
      ((hspec p.1 p.2 hp_ne) ▸ hp_lo)
  have hlt2 : τ p.1 p.2 < τ₀ + r := by
    by_contra hle; exact not_lt.mpr ((hanti p.1 p.2 hp_ne).antitone (not_lt.mp hle))
      ((hspec p.1 p.2 hp_ne) ▸ hp_hi)
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Joint continuity of `tauX` on `ℝ × {x : Vec n | x ≠ 0}`. -/
theorem continuousOn_tauX {n : ℕ} {A : ℝ → LinOp n} {M α ε δ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδ0 : 0 < δ) (hδα : δ < α) (hm : 1 ≤ m) :
    ContinuousOn (fun p : ℝ × Vec n ↦ tauX A α ε δ m p.1 p.2) (univ ×ˢ {x : Vec n | x ≠ 0}) :=
  continuousOn_tau_of_flow hA.continuous_A.continuousOn hε hphi hδα hm
    (fun u t x ↦ phiExt A α ε u t x) (tauX A α ε δ m)
    (fun u ↦ ((continuous_phiExt (α := α) hA.continuous_A.continuousOn hε).comp
      ((continuous_const (y := u)).prodMk continuous_fst)).clm_apply continuous_snd)
    (fun t _ hx ↦ lyapJ_linear_strictAnti hA hα hε hphi hδ0 hδα hm t hx)
    (fun t _ hx ↦ tauX_spec hA hα hε hphi hδ0 hδα hm t hx)

/-- Joint continuity of `tauY` on `ℝ × {x : Vec n | x ≠ 0}`. -/
theorem continuousOn_tauY {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m)
    (hδm : 0 < δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ)))) :
    ContinuousOn (fun p : ℝ × Vec n ↦ tauY A f₀ α ε δ m p.1 p.2)
      (univ ×ˢ {x : Vec n | x ≠ 0}) :=
  continuousOn_tau_of_flow hA.continuous_A.continuousOn hε hphi hδα hm
    (yFlow A f₀ α ε) (tauY A f₀ α ε δ m)
    (fun u ↦ (continuous_yFlow hA.continuous_A.continuousOn hP2 hε).comp
      ((continuous_const (y := u)).prodMk (continuous_fst.prodMk continuous_snd)))
    (fun t _ hx ↦ lyapJ_nonlinear_strictAnti hA hP2 hf0 hα hε hphi hδα hm hδm t hx)
    (fun t _ hx ↦ tauY_spec hA hP2 hf0 hα hε hphi hδα hm hδm t hx)

end Papers.arxiv_2310_09936

end
