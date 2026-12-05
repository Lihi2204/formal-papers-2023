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
public import Papers.arxiv_2310_09936.LyapunovCrossing
public import Papers.arxiv_2310_09936.CrossingBounds

/-!
# Local Uniform-in-Time Lipschitz Estimates for Crossing Maps

This module establishes time-increment bounds for `phiExt` and `yFlow`, crossing-time sensitivity,
and the abstract local uniform-in-time Lipschitz lemma `cross_flow_lipschitz_near` for Álvaro
Castañeda and Fernanda Torres, *A nonautonomous $C^r-$topological equivalence involving contractions
and unbounded nonlinearities* (`arXiv:2310.09936v1`), using only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_09936.phiExt_sub_time_le`,
  `Papers.arxiv_2310_09936.yFlow_sub_time_le`: local time-increment bounds for `phiExt` and
  `yFlow`.
* `Papers.arxiv_2310_09936.cross_flow_lipschitz_near`: abstract local uniform-in-time Lipschitz
  estimate away from zero for crossing-time compositions.
-/

public section

open Filter MeasureTheory Set Topology

noncomputable section

namespace Papers.arxiv_2310_09936

/-- Local uniform time-increment bound for `phiExt`. -/
theorem phiExt_sub_time_le {n : ℕ} {A : ℝ → LinOp n} {M α ε : ℝ}
    (hA : IsUniformlyBoundedMatrix A M) (hα : 0 < α) (hε : 0 < ε)
    {T : ℝ} (_hT : 0 ≤ T) {t u₁ u₂ : ℝ} (hu₁ : |u₁ - t| ≤ T) (hu₂ : |u₂ - t| ≤ T) (x : Vec n) :
    ‖phiExt A α ε u₁ t x - phiExt A α ε u₂ t x‖ ≤
      max M α * Real.exp (max M α * T) * ‖x‖ * |u₁ - u₂| := by
  have hMα : 0 ≤ max M α := le_trans hα.le (le_max_right M α)
  have hbound : ∀ u ∈ Icc (t - T) (t + T), ‖extA A α ε u (phiExt A α ε u t x)‖ ≤
      max M α * Real.exp (max M α * T) * ‖x‖ := fun u hu ↦ by
    have hexp : Real.exp (max M α * |u - t|) ≤ Real.exp (max M α * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩) hMα)
    calc ‖extA A α ε u (phiExt A α ε u t x)‖
        ≤ ‖extA A α ε u‖ * ‖phiExt A α ε u t x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ max M α * (‖x‖ * Real.exp (max M α * |u - t|)) :=
          mul_le_mul (norm_extA_le (fun s hs ↦ hA.norm_le hs) hα.le u)
            (phiExt_norm_le_exp_all hA hα hε u t x) (norm_nonneg _) hMα
      _ ≤ max M α * Real.exp (max M α * T) * ‖x‖ := by
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (norm_nonneg x)) hMα
          linarith
  rw [abs_le] at hu₁ hu₂
  simpa [Real.norm_eq_abs] using
    (convex_Icc (t - T) (t + T)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ ↦ (hasDerivAt_phiExt_left hA.continuous_A.continuousOn hε u t x).hasDerivWithinAt)
      hbound ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩

/-- Local uniform time-increment bound for `yFlow`. -/
theorem yFlow_sub_time_le {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε γ₀ : ℝ} (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    {T : ℝ} (_hT : 0 ≤ T) {t u₁ u₂ : ℝ} (hu₁ : |u₁ - t| ≤ T) (hu₂ : |u₂ - t| ≤ T) (η : Vec n) :
    ‖yFlow A f₀ α ε u₁ t η - yFlow A f₀ α ε u₂ t η‖ ≤
      (max M α + γ₀) * Real.exp ((max M α + γ₀) * T) * ‖η‖ * |u₁ - u₂| := by
  have hγ₀ := ((satisfiesP2_iff f₀ γ₀).mp hP2).2.1
  have hMαγ : 0 ≤ max M α + γ₀ := add_nonneg (le_trans hα.le (le_max_right M α)) hγ₀
  have hbound : ∀ u ∈ Icc (t - T) (t + T),
      ‖extA A α ε u (yFlow A f₀ α ε u t η) + extF f₀ ε u (yFlow A f₀ α ε u t η)‖ ≤
        (max M α + γ₀) * Real.exp ((max M α + γ₀) * T) * ‖η‖ := fun u hu ↦ by
    have hexp : Real.exp ((max M α + γ₀) * |u - t|) ≤ Real.exp ((max M α + γ₀) * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩) hMαγ)
    calc ‖extA A α ε u (yFlow A f₀ α ε u t η) + extF f₀ ε u (yFlow A f₀ α ε u t η)‖
        ≤ (max M α + γ₀) * ‖yFlow A f₀ α ε u t η‖ := yFlow_deriv_norm_le hA hP2 hf0 hα.le u t η
      _ ≤ (max M α + γ₀) * (‖η‖ * Real.exp ((max M α + γ₀) * |u - t|)) :=
          mul_le_mul_of_nonneg_left (yFlow_norm_le_exp_all hA hP2 hf0 hα hε u t η) hMαγ
      _ ≤ (max M α + γ₀) * Real.exp ((max M α + γ₀) * T) * ‖η‖ := by
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (norm_nonneg η)) hMαγ
          linarith
  rw [abs_le] at hu₁ hu₂
  simpa [Real.norm_eq_abs] using
    (convex_Icc (t - T) (t + T)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ ↦ (hasDerivAt_yFlow hA.continuous_A.continuousOn hP2 hε u t η).hasDerivWithinAt)
      hbound ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩

private lemma abs_tau_sub_tau_le {J₁ J₂ : ℝ → ℝ} {τ₁ τ₂ c D : ℝ}
    (hc : 0 < c) (hJ1 : J₁ τ₁ = 1) (hJ2 : J₂ τ₂ = 1)
    (hdec₁ : ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ → J₁ s₂ ≤ J₁ s₁ * Real.exp (-c * (s₂ - s₁)))
    (hdec₂ : ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ → J₂ s₂ ≤ J₂ s₁ * Real.exp (-c * (s₂ - s₁)))
    (hd1 : |J₁ τ₂ - J₂ τ₂| ≤ D) (hd2 : |J₂ τ₁ - J₁ τ₁| ≤ D) :
    |τ₁ - τ₂| ≤ D / c := by
  rcases le_total τ₁ τ₂ with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    have hexp : Real.exp (c * (τ₂ - τ₁)) ≤ J₂ τ₁ := by
      have h := mul_le_mul_of_nonneg_right (hJ2 ▸ hdec₂ τ₁ τ₂ hle) (Real.exp_pos (c * (τ₂ - τ₁))).le
      rwa [mul_assoc, ← Real.exp_add, show -c * (τ₂ - τ₁) + c * (τ₂ - τ₁) = 0 by ring,
        Real.exp_zero, mul_one, one_mul] at h
    exact (le_div_iff₀ hc).mpr (by linarith [(Real.add_one_le_exp (c * (τ₂ - τ₁))).trans hexp,
      (abs_le.mp hd2).2, hJ1])
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    have hexp : Real.exp (c * (τ₁ - τ₂)) ≤ J₁ τ₂ := by
      have h := mul_le_mul_of_nonneg_right (hJ1 ▸ hdec₁ τ₂ τ₁ hle) (Real.exp_pos (c * (τ₁ - τ₂))).le
      rwa [mul_assoc, ← Real.exp_add, show -c * (τ₁ - τ₂) + c * (τ₁ - τ₂) = 0 by ring,
        Real.exp_zero, mul_one, one_mul] at h
    exact (le_div_iff₀ hc).mpr (by linarith [(Real.add_one_le_exp (c * (τ₁ - τ₂))).trans hexp,
      (abs_le.mp hd1).2, hJ2])

/-- Abstract local uniform-in-time Lipschitz bound away from zero for crossing-time maps. -/
theorem cross_flow_lipschitz_near {n : ℕ} {A : ℝ → LinOp n} {α ε δ K_ext : ℝ} {m : ℕ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m) (F : ℝ → Vec n → Vec n)
    (F₁ F₂ : ℝ → ℝ → Vec n → Vec n) (τ : ℝ → Vec n → ℝ) {B₁ B₂ c : ℝ}
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hc : 0 < c)
    (hF_eq : ∀ t : ℝ, ∀ x : Vec n, x ≠ 0 → F t x = F₂ t (τ t x) (F₁ (τ t x) t x))
    (hF2_self : ∀ s : ℝ, ∀ y : Vec n, F₂ s s y = y)
    (hF2_comp : ∀ s r q : ℝ, ∀ y : Vec n, F₂ s r (F₂ r q y) = F₂ s q y)
    (hF1_bd : ∀ u t : ℝ, ∀ x : Vec n, ‖F₁ u t x‖ ≤ ‖x‖ * Real.exp (B₁ * |u - t|))
    (hF1_lip : ∀ u t : ℝ, ∀ x₁ x₂ : Vec n, ‖F₁ u t x₁ - F₁ u t x₂‖ ≤
      ‖x₁ - x₂‖ * Real.exp (B₁ * |u - t|))
    (hF2_lip : ∀ s r : ℝ, ∀ y₁ y₂ : Vec n, ‖F₂ s r y₁ - F₂ s r y₂‖ ≤
      ‖y₁ - y₂‖ * Real.exp (B₂ * |s - r|))
    (hF1_time : ∀ {T : ℝ}, 0 ≤ T → ∀ {t u₁ u₂ : ℝ}, |u₁ - t| ≤ T → |u₂ - t| ≤ T → ∀ x : Vec n,
      ‖F₁ u₁ t x - F₁ u₂ t x‖ ≤ B₁ * Real.exp (B₁ * T) * ‖x‖ * |u₁ - u₂|)
    (hF2_time : ∀ {T : ℝ}, 0 ≤ T → ∀ {t u₁ u₂ : ℝ}, |u₁ - t| ≤ T → |u₂ - t| ≤ T → ∀ y : Vec n,
      ‖F₂ u₁ t y - F₂ u₂ t y‖ ≤ B₂ * Real.exp (B₂ * T) * ‖y‖ * |u₁ - u₂|)
    (hτ_bd : ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ →
      ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, ∀ x : Vec n, r₁ ≤ ‖x‖ → ‖x‖ ≤ r₂ → |τ t x - t| ≤ T)
    (hτ_spec : ∀ t : ℝ, ∀ x : Vec n, x ≠ 0 → lyapJ A α ε δ m (τ t x) (F₁ (τ t x) t x) = 1)
    (hτ_dec : ∀ t : ℝ, ∀ x : Vec n, ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ →
      lyapJ A α ε δ m s₂ (F₁ s₂ t x) ≤ lyapJ A α ε δ m s₁ (F₁ s₁ t x) * Real.exp (-c * (s₂ - s₁)))
    {x₀ : Vec n} (hx₀ : x₀ ≠ 0) :
    ∃ r > 0, ∃ L : ℝ, 0 ≤ L ∧ ∀ t : ℝ, ∀ x : Vec n, ‖x - x₀‖ < r →
      ‖F t x - F t x₀‖ ≤ L * ‖x - x₀‖ := by
  have hK0 : 0 ≤ K_ext := k_ext_nonneg_of_bound hphi
  have hαδ : 0 < α - δ := sub_pos.mpr hδα
  let r₁ : ℝ := ‖x₀‖ / 2
  let r₂ : ℝ := 3 * ‖x₀‖ / 2
  have hr₁ : 0 < r₁ := half_pos (norm_pos_iff.mpr hx₀)
  obtain ⟨T, hT, hT_bound⟩ := hτ_bd (r₁ := r₁) (r₂ := r₂) hr₁
    (by dsimp [r₁, r₂]; linarith [norm_nonneg x₀])
  let E₁ : ℝ := Real.exp (B₁ * T)
  let E₂ : ℝ := Real.exp (B₂ * T)
  let L_J : ℝ := (K_ext ^ (2 * m) / (α - δ)) * (r₂ * E₁) ^ (2 * m - 1) * E₁
  let L_τ : ℝ := L_J / c
  let C₁ : ℝ := B₁ * E₁ * ‖x₀‖
  let C₂ : ℝ := B₂ * Real.exp (B₂ * (2 * T)) * (E₁ * ‖x₀‖)
  refine ⟨r₁, hr₁, E₂ * (E₁ + (C₁ + C₂) * L_τ), by positivity, fun t x hxr ↦ ?_⟩
  have hx1 : r₁ ≤ ‖x‖ := by
    have := norm_sub_norm_le x₀ x; rw [norm_sub_rev] at this
    dsimp [r₁] at hxr ⊢; linarith
  have hx2 : ‖x‖ ≤ r₂ := by
    have := norm_sub_norm_le x x₀
    dsimp [r₁, r₂] at hxr ⊢; linarith
  have hx0_1 : r₁ ≤ ‖x₀‖ := by dsimp [r₁]; linarith [norm_nonneg x₀]
  have hx0_2 : ‖x₀‖ ≤ r₂ := by dsimp [r₂]; linarith [norm_nonneg x₀]
  have hx : x ≠ 0 := norm_pos_iff.mp (hr₁.trans_le hx1)
  let τ₁ := τ t x; let τ₀ := τ t x₀
  have hτT : |τ₁ - t| ≤ T := hT_bound t x hx1 hx2
  have hτ₀T : |τ₀ - t| ≤ T := hT_bound t x₀ hx0_1 hx0_2
  have hJ_lip : ∀ u : ℝ, |u - t| ≤ T →
      |lyapJ A α ε δ m u (F₁ u t x) - lyapJ A α ε δ m u (F₁ u t x₀)| ≤ L_J * ‖x - x₀‖ :=
    fun u hu ↦ by
      have hexp : Real.exp (B₁ * |u - t|) ≤ E₁ :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hB₁)
      have hnx : ‖F₁ u t x‖ ≤ r₂ * E₁ :=
        (hF1_bd u t x).trans (mul_le_mul hx2 hexp (Real.exp_pos _).le (by positivity))
      have hnx0 : ‖F₁ u t x₀‖ ≤ r₂ * E₁ :=
        (hF1_bd u t x₀).trans (mul_le_mul hx0_2 hexp (Real.exp_pos _).le (by positivity))
      have hdiff : ‖F₁ u t x - F₁ u t x₀‖ ≤ E₁ * ‖x - x₀‖ :=
        (hF1_lip u t x x₀).trans
          ((mul_le_mul_of_nonneg_left hexp (norm_nonneg _)).trans_eq (mul_comm _ _))
      have hmax : (max ‖F₁ u t x‖ ‖F₁ u t x₀‖) ^ (2 * m - 1) ≤ (r₂ * E₁) ^ (2 * m - 1) :=
        pow_le_pow_left₀ (le_trans (norm_nonneg _) (le_max_left _ _)) (max_le hnx hnx0) _
      calc |lyapJ A α ε δ m u (F₁ u t x) - lyapJ A α ε δ m u (F₁ u t x₀)|
          ≤ (K_ext ^ (2 * m) / (α - δ)) * (max ‖F₁ u t x‖ ‖F₁ u t x₀‖) ^ (2 * m - 1) *
              ‖F₁ u t x - F₁ u t x₀‖ := lyapJ_sub_le hA hε hphi hδα hm u _ _
        _ ≤ (K_ext ^ (2 * m) / (α - δ)) * (r₂ * E₁) ^ (2 * m - 1) * (E₁ * ‖x - x₀‖) := by gcongr
        _ = L_J * ‖x - x₀‖ := by dsimp [L_J]; ring
  have hτ_diff : |τ₁ - τ₀| ≤ L_τ * ‖x - x₀‖ :=
    (abs_tau_sub_tau_le hc (hτ_spec t x hx) (hτ_spec t x₀ hx₀) (hτ_dec t x) (hτ_dec t x₀)
      (hJ_lip τ₀ hτ₀T) (by rw [abs_sub_comm]; exact hJ_lip τ₁ hτT)).trans_eq
      (by dsimp [L_τ]; ring)
  have hterm1 : ‖F₁ τ₁ t x - F₁ τ₁ t x₀‖ ≤ E₁ * ‖x - x₀‖ :=
    (hF1_lip τ₁ t x x₀).trans
      ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτT hB₁))
        (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hterm2 : ‖F₁ τ₁ t x₀ - F₁ τ₀ t x₀‖ ≤ C₁ * |τ₁ - τ₀| :=
    (hF1_time hT hτT hτ₀T x₀).trans_eq (by dsimp [C₁])
  have hterm3 : ‖F₁ τ₀ t x₀ - F₂ τ₁ τ₀ (F₁ τ₀ t x₀)‖ ≤ C₂ * |τ₁ - τ₀| := by
    have hττ₀ : |τ₁ - τ₀| ≤ 2 * T := by
      have := abs_sub (τ₁ - t) (τ₀ - t); rw [sub_sub_sub_cancel_right] at this; linarith
    have h0 : ‖F₁ τ₀ t x₀‖ ≤ E₁ * ‖x₀‖ :=
      (hF1_bd τ₀ t x₀).trans
        ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ₀T hB₁))
          (norm_nonneg _)).trans_eq (mul_comm _ _))
    have htime := hF2_time (by linarith : 0 ≤ 2 * T) (t := τ₀) (u₁ := τ₀) (u₂ := τ₁)
      (by simp [hT]) hττ₀ (F₁ τ₀ t x₀)
    rw [hF2_self, abs_sub_comm] at htime
    exact htime.trans (by dsimp [C₂]; gcongr)
  rw [hF_eq t x hx, hF_eq t x₀ hx₀, ← hF2_comp t τ₁ τ₀ (F₁ τ₀ t x₀)]
  have hdist : ‖F₂ t τ₁ (F₁ τ₁ t x) - F₂ t τ₁ (F₂ τ₁ τ₀ (F₁ τ₀ t x₀))‖ ≤
      E₂ * ‖F₁ τ₁ t x - F₂ τ₁ τ₀ (F₁ τ₀ t x₀)‖ :=
    (hF2_lip t τ₁ _ _).trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact hτT) hB₂)) (norm_nonneg _)).trans_eq
      (mul_comm _ _))
  have htri : ‖F₁ τ₁ t x - F₂ τ₁ τ₀ (F₁ τ₀ t x₀)‖ ≤ (E₁ + (C₁ + C₂) * L_τ) * ‖x - x₀‖ := by
    have hsp : F₁ τ₁ t x - F₂ τ₁ τ₀ (F₁ τ₀ t x₀) = (F₁ τ₁ t x - F₁ τ₁ t x₀) +
        (F₁ τ₁ t x₀ - F₁ τ₀ t x₀) + (F₁ τ₀ t x₀ - F₂ τ₁ τ₀ (F₁ τ₀ t x₀)) := by abel
    rw [hsp]
    calc ‖_ + _ + _‖ ≤ ‖F₁ τ₁ t x - F₁ τ₁ t x₀‖ + ‖F₁ τ₁ t x₀ - F₁ τ₀ t x₀‖ +
            ‖F₁ τ₀ t x₀ - F₂ τ₁ τ₀ (F₁ τ₀ t x₀)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ E₁ * ‖x - x₀‖ + C₁ * |τ₁ - τ₀| + C₂ * |τ₁ - τ₀| :=
          add_le_add (add_le_add hterm1 hterm2) hterm3
      _ ≤ E₁ * ‖x - x₀‖ + (C₁ + C₂) * (L_τ * ‖x - x₀‖) := by
          rw [add_assoc, ← add_mul]; gcongr
      _ = (E₁ + (C₁ + C₂) * L_τ) * ‖x - x₀‖ := by ring
  exact hdist.trans ((mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le).trans_eq (by ring))

end Papers.arxiv_2310_09936

end
