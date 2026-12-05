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
public import Papers.arxiv_2310_09936.LyapunovDecay
public import Papers.arxiv_2310_09936.LyapunovCrossing

/-!
# Uniform Crossing-Time Bounds for `tauX` and `tauY`

This module proves uniform-in-time asymptotic bounds on `tauX - t` and `tauY - t` near zero, at
infinity, and on closed norm annuli for Álvaro Castañeda and Fernanda Torres, *A nonautonomous
$C^r-$topological equivalence involving contractions and unbounded nonlinearities*
(`arXiv:2310.09936v1`), using only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_09936.tauX_sub_lt_of_small`,
  `Papers.arxiv_2310_09936.tauY_sub_lt_of_small`,
  `Papers.arxiv_2310_09936.tauX_lt_neg_eps_near_zero`,
  `Papers.arxiv_2310_09936.tauY_lt_neg_eps_near_zero`: uniform upper bounds near `0`.
* `Papers.arxiv_2310_09936.tauX_sub_gt_of_large`,
  `Papers.arxiv_2310_09936.tauY_sub_gt_of_large`: uniform lower bounds at `∞`.
* `Papers.arxiv_2310_09936.tauX_sub_abs_le`,
  `Papers.arxiv_2310_09936.tauY_sub_abs_le`: uniform bounds on `r₁ ≤ ‖x‖ ≤ r₂`.
-/

public section

open Filter MeasureTheory Set Topology

noncomputable section

namespace Papers.arxiv_2310_09936

private lemma tau_sub_lt_of_small_flow {n : ℕ} {A : ℝ → LinOp n} {M α ε δ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m)
    (flow : ℝ → ℝ → Vec n → Vec n) (τ : ℝ → Vec n → ℝ) {B : ℝ}
    (hflow : ∀ s t : ℝ, ∀ x : Vec n, ‖flow s t x‖ ≤ ‖x‖ * Real.exp (B * |s - t|))
    (hanti : ∀ t : ℝ, ∀ x : Vec n, x ≠ 0 → StrictAnti (fun u ↦ lyapJ A α ε δ m u (flow u t x)))
    (hspec : ∀ t : ℝ, ∀ x : Vec n, x ≠ 0 → lyapJ A α ε δ m (τ t x) (flow (τ t x) t x) = 1)
    (R : ℝ) :
    ∃ r > 0, ∀ t : ℝ, ∀ x : Vec n, x ≠ 0 → ‖x‖ < r → τ t x - t < -R := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hK1 : 1 ≤ K_ext := one_le_K_ext_of_bound hA hε hphi
  let R₀ : ℝ := max R 0
  let c_up : ℝ := K_ext ^ (2 * m) / ((2 * (m : ℝ)) * (α - δ))
  have hαδ : 0 < α - δ := sub_pos.mpr hδα
  have hcup : 0 < c_up := by positivity
  let r : ℝ := (1 / (2 * c_up)) ^ (1 / (2 * (m : ℝ))) * Real.exp (-B * R₀)
  refine ⟨r, mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _), fun t x hx hxr ↦ ?_⟩
  have hnorm : ‖flow (t - R₀) t x‖ < (1 / (2 * c_up)) ^ (1 / (2 * (m : ℝ))) := by
    have h1 := hflow (t - R₀) t x
    rw [show |t - R₀ - t| =
      R₀ by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (le_max_right R 0)]]
      at h1
    have hmul : r * Real.exp (B * R₀) = (1 / (2 * c_up)) ^ (1 / (2 * (m : ℝ))) := by
      dsimp [r]; rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    exact h1.trans_lt ((mul_lt_mul_of_pos_right hxr (Real.exp_pos _)).trans_eq hmul)
  have hpow : ‖flow (t - R₀) t x‖ ^ (2 * m) < 1 / (2 * c_up) := by
    have := pow_lt_pow_left₀ hnorm (norm_nonneg _) (by omega : 2 * m ≠ 0)
    rwa [rpow_inv_2m_pow (by positivity) hm] at this
  have hJ : lyapJ A α ε δ m (t - R₀) (flow (t - R₀) t x) < 1 := by
    have hlt : c_up * ‖flow (t - R₀) t x‖ ^ (2 * m) < 1 / 2 := by
      have := mul_lt_mul_of_pos_left hpow hcup
      rwa [show c_up * (1 / (2 * c_up)) = 1 / 2 by field_simp] at this
    exact lt_of_le_of_lt (lyapJ_upper_bound hA.continuous_A.continuousOn hε hphi hδα hm (t - R₀) _)
      (by linarith)
  have hτ_lt : τ t x < t - R₀ := by
    by_contra hle; exact not_lt.mpr ((hanti t x hx).antitone (not_lt.mp hle)) ((hspec t x hx) ▸ hJ)
  linarith [le_max_left R 0]

/-- Uniform-in-time upper bound on `tauX - t` near `ξ = 0`. -/
theorem tauX_sub_lt_of_small {n : ℕ} {A : ℝ → LinOp n} {M α ε δ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδ0 : 0 < δ) (hδα : δ < α) (hm : 1 ≤ m) (R : ℝ) :
    ∃ r > 0, ∀ t : ℝ, ∀ ξ : Vec n, ξ ≠ 0 → ‖ξ‖ < r → tauX A α ε δ m t ξ - t < -R :=
  tau_sub_lt_of_small_flow hA hε hphi hδα hm (fun u t x ↦ phiExt A α ε u t x) (tauX A α ε δ m)
    (phiExt_norm_le_exp_all hA hα hε)
    (fun t _ hx ↦ lyapJ_linear_strictAnti hA hα hε hphi hδ0 hδα hm t hx)
    (fun t _ hx ↦ tauX_spec hA hα hε hphi hδ0 hδα hm t hx) R

/-- Uniform-in-time upper bound on `tauY - t` near `η = 0`. -/
theorem tauY_sub_lt_of_small {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m)
    (hδm : 0 < δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ)))) (R : ℝ) :
    ∃ r > 0, ∀ t : ℝ, ∀ η : Vec n, η ≠ 0 → ‖η‖ < r → tauY A f₀ α ε δ m t η - t < -R :=
  tau_sub_lt_of_small_flow hA hε hphi hδα hm (yFlow A f₀ α ε) (tauY A f₀ α ε δ m)
    (yFlow_norm_le_exp_all hA hP2 hf0 hα hε)
    (fun t _ hx ↦ lyapJ_nonlinear_strictAnti hA hP2 hf0 hα hε hphi hδα hm hδm t hx)
    (fun t _ hx ↦ tauY_spec hA hP2 hf0 hα hε hphi hδα hm hδm t hx) R

/-- Near `0`, `tauX ... 0 ξ < -ε`. -/
theorem tauX_lt_neg_eps_near_zero {n : ℕ} {A : ℝ → LinOp n} {M α ε δ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδ0 : 0 < δ) (hδα : δ < α) (hm : 1 ≤ m) :
    ∃ r > 0, ∀ ξ : Vec n, ξ ≠ 0 → ‖ξ‖ < r → tauX A α ε δ m 0 ξ < -ε := by
  obtain ⟨r, hr, h⟩ := tauX_sub_lt_of_small hA hα hε hphi hδ0 hδα hm ε
  exact ⟨r, hr, fun ξ hξ hξr ↦ by simpa using h 0 ξ hξ hξr⟩

/-- Near `0`, `tauY ... 0 η < -ε`. -/
theorem tauY_lt_neg_eps_near_zero {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m)
    (hδm : 0 < δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ)))) :
    ∃ r > 0, ∀ η : Vec n, η ≠ 0 → ‖η‖ < r → tauY A f₀ α ε δ m 0 η < -ε := by
  obtain ⟨r, hr, h⟩ := tauY_sub_lt_of_small hA hP2 hf0 hα hε hphi hδα hm hδm ε
  exact ⟨r, hr, fun η hη hηr ↦ by simpa using h 0 η hη hηr⟩

private lemma tau_sub_gt_of_large_flow {n : ℕ} {A : ℝ → LinOp n} {M α ε δ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m)
    (flow : ℝ → ℝ → Vec n → Vec n) (τ : ℝ → Vec n → ℝ) {B : ℝ}
    (hflow : ∀ s t : ℝ, ∀ x : Vec n, ‖x‖ * Real.exp (-B * |s - t|) ≤ ‖flow s t x‖)
    (hanti : ∀ t : ℝ, ∀ x : Vec n, x ≠ 0 → StrictAnti (fun u ↦ lyapJ A α ε δ m u (flow u t x)))
    (hspec : ∀ t : ℝ, ∀ x : Vec n, x ≠ 0 → lyapJ A α ε δ m (τ t x) (flow (τ t x) t x) = 1)
    (R : ℝ) :
    ∃ M_R : ℝ, 0 < M_R ∧ ∀ t : ℝ, ∀ x : Vec n, M_R ≤ ‖x‖ → R < τ t x - t := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  let R₀ : ℝ := max R 0
  let c_low : ℝ := 1 / ((2 * (m : ℝ)) * (max M α - δ))
  have hMδ : 0 < max M α - δ := by linarith [le_max_right M α]
  have hclow : 0 < c_low := by positivity
  let M_R : ℝ := (2 / c_low) ^ (1 / (2 * (m : ℝ))) * Real.exp (B * R₀)
  have hMR : 0 < M_R := mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
  refine ⟨M_R, hMR, fun t x hxM ↦ ?_⟩
  have hx : x ≠ 0 := norm_pos_iff.mp (hMR.trans_le hxM)
  have hnorm : (2 / c_low) ^ (1 / (2 * (m : ℝ))) ≤ ‖flow (t + R₀) t x‖ := by
    have h1 := hflow (t + R₀) t x
    rw [show |t + R₀ - t| = R₀ by rw [add_sub_cancel_left, abs_of_nonneg (le_max_right R 0)]] at h1
    have hmul : M_R * Real.exp (-B * R₀) = (2 / c_low) ^ (1 / (2 * (m : ℝ))) := by
      dsimp [M_R]; rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
    exact hmul.symm.trans_le ((mul_le_mul_of_nonneg_right hxM (Real.exp_pos _).le).trans h1)
  have hpow : 2 / c_low ≤ ‖flow (t + R₀) t x‖ ^ (2 * m) := by
    have := pow_le_pow_left₀ (by positivity) hnorm (2 * m)
    rwa [rpow_inv_2m_pow (by positivity) hm] at this
  have hJ : 1 < lyapJ A α ε δ m (t + R₀) (flow (t + R₀) t x) := by
    have hle2 : 2 ≤ c_low * ‖flow (t + R₀) t x‖ ^ (2 * m) := by
      have := mul_le_mul_of_nonneg_left hpow hclow.le
      rwa [show c_low * (2 / c_low) = 2 by field_simp] at this
    exact lt_of_lt_of_le (by norm_num) (hle2.trans (lyapJ_lower_bound hA hα hε hphi hδα hm _ _))
  have ht_lt : t + R₀ < τ t x := by
    by_contra hle; exact not_lt.mpr ((hanti t x hx).antitone (not_lt.mp hle)) ((hspec t x hx) ▸ hJ)
  linarith [le_max_left R 0]

/-- Uniform-in-time lower bound on `tauX - t` for large `‖ξ‖`. -/
theorem tauX_sub_gt_of_large {n : ℕ} {A : ℝ → LinOp n} {M α ε δ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδ0 : 0 < δ) (hδα : δ < α) (hm : 1 ≤ m) (R : ℝ) :
    ∃ M_R : ℝ, 0 < M_R ∧ ∀ t : ℝ, ∀ ξ : Vec n, M_R ≤ ‖ξ‖ → R < tauX A α ε δ m t ξ - t :=
  tau_sub_gt_of_large_flow hA hα hε hphi hδα hm (fun u t x ↦ phiExt A α ε u t x) (tauX A α ε δ m)
    (norm_phiExt_ge_exp hA hα hε)
    (fun t _ hx ↦ lyapJ_linear_strictAnti hA hα hε hphi hδ0 hδα hm t hx)
    (fun t _ hx ↦ tauX_spec hA hα hε hphi hδ0 hδα hm t hx) R

/-- Uniform-in-time lower bound on `tauY - t` for large `‖η‖`. -/
theorem tauY_sub_gt_of_large {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m)
    (hδm : 0 < δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ)))) (R : ℝ) :
    ∃ M_R : ℝ, 0 < M_R ∧ ∀ t : ℝ, ∀ η : Vec n, M_R ≤ ‖η‖ → R < tauY A f₀ α ε δ m t η - t :=
  tau_sub_gt_of_large_flow hA hα hε hphi hδα hm (yFlow A f₀ α ε) (tauY A f₀ α ε δ m)
    (norm_yFlow_ge_exp hA hP2 hf0 hα hε)
    (fun t _ hx ↦ lyapJ_nonlinear_strictAnti hA hP2 hf0 hα hε hphi hδα hm hδm t hx)
    (fun t _ hx ↦ tauY_spec hA hP2 hf0 hα hε hphi hδα hm hδm t hx) R

private lemma tau_abs_sub_le_of_bounds {J : ℝ → ℝ} {t τ c r₁ r₂ c_low c_up : ℝ} {m : ℕ}
    (hc : 0 < c) (hr₁ : 0 < r₁) (hc_low : 0 < c_low)
    (hJτ : J τ = 1) (hlo : c_low * r₁ ^ (2 * m) ≤ J t) (hup : J t ≤ c_up * r₂ ^ (2 * m))
    (hdec : ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ → J s₂ ≤ J s₁ * Real.exp (-c * (s₂ - s₁))) :
    |τ - t| ≤ max (Real.log (max (c_up * r₂ ^ (2 * m)) 1) / c)
      (Real.log (max (1 / (c_low * r₁ ^ (2 * m))) 1) / c) := by
  rcases le_total t τ with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    have hle' : 1 ≤ (c_up * r₂ ^ (2 * m)) * Real.exp (-c * (τ - t)) :=
      (hJτ ▸ hdec t τ hle).trans (mul_le_mul_of_nonneg_right hup (Real.exp_pos _).le)
    have hexp : Real.exp (c * (τ - t)) ≤ max (c_up * r₂ ^ (2 * m)) 1 := by
      have := mul_le_mul_of_nonneg_right hle' (Real.exp_pos (c * (τ - t))).le
      rw [mul_assoc, ← Real.exp_add, show -c * (τ - t) + c * (τ - t) = 0 by ring, Real.exp_zero,
        mul_one, one_mul] at this
      exact this.trans (le_max_left _ _)
    have hlog := Real.log_le_log (Real.exp_pos _) hexp; rw [Real.log_exp] at hlog
    exact ((le_div_iff₀ hc).mpr (by linarith)).trans (le_max_left _ _)
  · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    have hd := hdec τ t hle; rw [hJτ, one_mul] at hd
    have hpos_low : 0 < c_low * r₁ ^ (2 * m) := mul_pos hc_low (pow_pos hr₁ _)
    have hexp : Real.exp (c * (t - τ)) ≤ max (1 / (c_low * r₁ ^ (2 * m))) 1 := by
      have hmul := mul_le_mul_of_nonneg_right (hlo.trans hd) (Real.exp_pos (c * (t - τ))).le
      rw [← Real.exp_add, show -c * (t - τ) + c * (t - τ) = 0 by ring, Real.exp_zero] at hmul
      exact ((le_div_iff₀' hpos_low).mpr hmul).trans_eq (by rw [one_div]) |>.trans (le_max_left _ _)
    have hlog := Real.log_le_log (Real.exp_pos _) hexp; rw [Real.log_exp] at hlog
    exact ((le_div_iff₀ hc).mpr (by linarith)).trans (le_max_right _ _)

private lemma tau_sub_abs_le_flow {n : ℕ} {A : ℝ → LinOp n} {M α ε δ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m)
    (flow : ℝ → ℝ → Vec n → Vec n) (τ : ℝ → Vec n → ℝ) {c : ℝ} (hc : 0 < c)
    (hflow_self : ∀ t : ℝ, ∀ x : Vec n, flow t t x = x)
    (hspec : ∀ t : ℝ, ∀ x : Vec n, x ≠ 0 → lyapJ A α ε δ m (τ t x) (flow (τ t x) t x) = 1)
    (hdec : ∀ t : ℝ, ∀ x : Vec n, ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ →
      lyapJ A α ε δ m s₂ (flow s₂ t x) ≤
        lyapJ A α ε δ m s₁ (flow s₁ t x) * Real.exp (-c * (s₂ - s₁)))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, ∀ x : Vec n, r₁ ≤ ‖x‖ → ‖x‖ ≤ r₂ → |τ t x - t| ≤ T := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hK1 : 1 ≤ K_ext := one_le_K_ext_of_bound hA hε hphi
  let c_low : ℝ := 1 / ((2 * (m : ℝ)) * (max M α - δ))
  let c_up : ℝ := K_ext ^ (2 * m) / ((2 * (m : ℝ)) * (α - δ))
  have hMδ : 0 < max M α - δ := by linarith [le_max_right M α]
  have hαδ : 0 < α - δ := sub_pos.mpr hδα
  have hclow : 0 < c_low := by positivity
  refine ⟨max (Real.log (max (c_up * r₂ ^ (2 * m)) 1) / c)
      (Real.log (max (1 / (c_low * r₁ ^ (2 * m))) 1) / c),
    le_max_of_le_left (div_nonneg (Real.log_nonneg (le_max_right _ _)) hc.le),
    fun t x hx1 hx2 ↦ ?_⟩
  have hx : x ≠ 0 := norm_pos_iff.mp (hr₁.trans_le hx1)
  have hlo : c_low * r₁ ^ (2 * m) ≤ lyapJ A α ε δ m t (flow t t x) := by
    rw [hflow_self]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁.le hx1 _) hclow.le).trans
      (lyapJ_lower_bound hA hα hε hphi hδα hm t x)
  have hup : lyapJ A α ε δ m t (flow t t x) ≤ c_up * r₂ ^ (2 * m) := by
    rw [hflow_self]
    exact (lyapJ_upper_bound hA.continuous_A.continuousOn hε hphi hδα hm t x).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx2 _) (by positivity))
  exact tau_abs_sub_le_of_bounds hc hr₁ hclow (hspec t x hx) hlo hup (hdec t x)

/-- Uniform-in-time bound on `|tauX ... t ξ - t|` when `0 < r₁ ≤ ‖ξ‖ ≤ r₂`. -/
theorem tauX_sub_abs_le {n : ℕ} {A : ℝ → LinOp n} {M α ε δ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδ0 : 0 < δ) (hδα : δ < α) (hm : 1 ≤ m) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (_hr₁₂ : r₁ ≤ r₂) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, ∀ ξ : Vec n, r₁ ≤ ‖ξ‖ → ‖ξ‖ ≤ r₂ →
      |tauX A α ε δ m t ξ - t| ≤ T := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  exact tau_sub_abs_le_flow hA hα hε hphi hδα hm (fun u t x ↦ phiExt A α ε u t x)
    (tauX A α ε δ m) (by positivity : 0 < 2 * (m : ℝ) * δ)
    (fun t x ↦ by rw [phiExt_self hA.continuous_A.continuousOn hε t, ContinuousLinearMap.id_apply])
    (fun t _ hx ↦ tauX_spec hA hα hε hphi hδ0 hδα hm t hx)
    (fun t x s₁ s₂ hs ↦ by
      simpa [mul_assoc] using
        lyapJ_linear_decay_le hA.continuous_A.continuousOn hε hphi hδα hm hs t x)
    hr₁

/-- Uniform-in-time bound on `|tauY ... t η - t|` when `0 < r₁ ≤ ‖η‖ ≤ r₂`. -/
theorem tauY_sub_abs_le {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m)
    (hδm : 0 < δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ))))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (_hr₁₂ : r₁ ≤ r₂) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, ∀ η : Vec n, r₁ ≤ ‖η‖ → ‖η‖ ≤ r₂ →
      |tauY A f₀ α ε δ m t η - t| ≤ T := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  exact tau_sub_abs_le_flow hA hα hε hphi hδα hm (yFlow A f₀ α ε) (tauY A f₀ α ε δ m)
    (mul_pos (by positivity : 0 < 2 * (m : ℝ)) hδm) (fun t x ↦ yFlow_self A f₀ α ε t x)
    (fun t _ hx ↦ tauY_spec hA hP2 hf0 hα hε hphi hδα hm hδm t hx)
    (fun t x s₁ s₂ hs ↦ by
      simpa [mul_assoc] using lyapJ_nonlinear_decay_le hA hP2 hf0 hα hε hphi hδα hm hs t x)
    hr₁

end Papers.arxiv_2310_09936

end
