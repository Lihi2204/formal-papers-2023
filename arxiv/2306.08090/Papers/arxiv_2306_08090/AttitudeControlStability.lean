module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningshan Wang, Reza Hamrah, Amit K. Sanyal,
   Mark N. Glauser, "Geometric Active Disturbance Rejection Control of Rotorcraft on $SE(3)$
   with Fast Finite-Time Stability", arXiv:2306.08090, https://arxiv.org/abs/2306.08090v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08090.AttitudeControl

/-!
# Rotational ADRC Dissipation and Singular Set Analysis (Section VI-B)

Under standard Lean axioms, this module formalizes the singular crossing set and global
Morse–Lyapunov dissipation analysis for Theorem 5
of Wang, Hamrah, Sanyal, and Glauser (`arXiv:2306.08090v1`):

* `Papers.arxiv_2306_08090.attAdrcSingularSet`,
  `Papers.arxiv_2306_08090.countable_attAdrcSingularSet`:
  right-isolated singular crossing set for `attAdrcLyapunov`.
* `Papers.arxiv_2306_08090.attAdrcDissRate`,
  `Papers.arxiv_2306_08090.exists_hasDerivWithinAt_attAdrcLyapunov_off_singular`,
  `Papers.arxiv_2306_08090.attitude_adrc_dissipation_to_equilibrium_set`:
  unified off-countable right-derivative dissipation to `attAdrcEquilibriumSet`.
-/

public section

open Set Filter Topology Real Matrix

namespace Papers.arxiv_2306_08090

/-! ### 1. Tracking Morse–Lyapunov Helpers and Off-Countable Right Derivatives -/

section AttitudeAdrcHelpers

private theorem dotProduct_posDef_nonneg {L : Matrix (Fin 3) (Fin 3) ℝ} (hL : L.PosDef)
    (v : Fin 3 → ℝ) : 0 ≤ dotProduct v (L *ᵥ v) := by
  by_cases hv : v = 0; · simp [hv]
  exact (dotProduct_pos_of_posDef hL hv).le

private theorem hasDerivWithinAt_quadForm_vec3 {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm)
    {g : ℝ → Fin 3 → ℝ} {g' : Fin 3 → ℝ} {s : Set ℝ} {t : ℝ} (hg : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun τ => dotProduct (g τ) (M *ᵥ g τ))
      (2 * dotProduct (g t) (M *ᵥ g')) s t := by
  have hpi := hasDerivWithinAt_pi.1 hg
  have hmul : ∀ i, HasDerivWithinAt (fun τ => (M *ᵥ g τ) i) ((M *ᵥ g') i) s t := fun i => by
    convert HasDerivWithinAt.sum (u := Finset.univ) (fun j _ => (hpi j).const_mul (M i j)) using 1
    · ext τ; simp [Matrix.mulVec, dotProduct]
    · simp [Matrix.mulVec, dotProduct]
  have hsym : dotProduct g' (M *ᵥ g t) = dotProduct (g t) (M *ᵥ g') := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
  convert HasDerivWithinAt.sum (u := Finset.univ) (fun i _ => (hpi i).mul (hmul i)) using 1
  · ext τ; simp [dotProduct]
  · rw [show (∑ i : Fin 3, (g' i * (M *ᵥ g t) i + g t i * (M *ᵥ g') i)) =
      dotProduct g' (M *ᵥ g t) + dotProduct (g t) (M *ᵥ g') by
      simp [dotProduct, Finset.sum_add_distrib], hsym]; ring

private theorem two_rpow_half_mul_rpow {p c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    2 ^ (1 / p) * ((1 / 2) * c * s) ^ (1 / p) = c ^ (1 / p) * s ^ (1 / p) := by
  rw [Real.mul_rpow (mul_nonneg (by positivity) hc.le) hs, Real.mul_rpow (by positivity) hc.le,
    show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.inv_rpow zero_le_two, ← mul_assoc, ← mul_assoc,
    ← Real.rpow_neg zero_le_two, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]

private noncomputable def attAdrcTrackW1 (p κ_A : ℝ) (K : Fin 3 → ℝ)
    (J : Matrix (Fin 3) (Fin 3) ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (ω : Fin 3 → ℝ) : ℝ :=
  (1 / 2) * dotProduct (attTrackPsi p κ_A K Q ω) (J *ᵥ attTrackPsi p κ_A K Q ω)

private noncomputable def attAdrcTrackW (p k_AP k_AI κ_A : ℝ) (K : Fin 3 → ℝ)
    (J : Matrix (Fin 3) (Fin 3) ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (ω ψ_AI : Fin 3 → ℝ) : ℝ :=
  attAdrcTrackW1 p κ_A K J Q ω + k_AP * morseFunction K Q +
    (1 / 2) * k_AI * dotProduct ψ_AI ψ_AI

private noncomputable def attAdrcTrackDeriv (p k_AD k_AP k_AI κ_A : ℝ)
    (L_A : Matrix (Fin 3) (Fin 3) ℝ) (K : Fin 3 → ℝ)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (ω ψ_AI e_τ : Fin 3 → ℝ) : ℝ :=
  let ψ_A := attTrackPsi p κ_A K Q ω;
  dotProduct ψ_A (e_τ - k_AD • (L_A *ᵥ (ψ_A + (dotProduct ψ_A ψ_A) ^ ((1 - p) / p) • ψ_A)) -
      k_AP • morseGradVec K Q - k_AI • ψ_AI) +
    k_AP * dotProduct ω (morseGradVec K Q) +
    k_AI * dotProduct ψ_AI (attIntegralRhs L_A p ψ_AI ψ_A)

private noncomputable def attAdrcTrackBound (p k_AD k_AP k_AI κ_A : ℝ)
    {J L_A : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsHermitian) (hL_A : L_A.IsHermitian)
    (K : Fin 3 → ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (ω ψ_AI e_τ : Fin 3 → ℝ) : ℝ :=
  let ψ_A := attTrackPsi p κ_A K Q ω;
  let w1 := (1 / 2) * dotProduct ψ_A (J *ᵥ ψ_A);
  let w3 := (1 / 2) * k_AI * dotProduct ψ_AI ψ_AI;
  let s_Q := morseGradVec K Q;
  (1 / 2) * dotProduct e_τ e_τ -
    (2 * (k_AD * hL_A.minEigenvalue - 1 / 2) * hJ.maxEigenvalue⁻¹) * w1 -
    (2 ^ (1 / p) * k_AD * hL_A.minEigenvalue * hJ.maxEigenvalue ^ (-(1 / p))) * w1 ^ (1 / p) -
    κ_A * k_AP * dotProduct s_Q s_Q - κ_A * k_AP * (dotProduct s_Q s_Q) ^ (1 / p) -
    (2 * hL_A.minEigenvalue) * w3 -
    (2 ^ (1 / p) * k_AI ^ ((p - 1) / p) * hL_A.minEigenvalue) * w3 ^ (1 / p)

private theorem attAdrcTrackDeriv_le_bound {p k_AD k_AP k_AI κ_A : ℝ}
    (hp₁ : 1 < p) (hk_AD : 0 < k_AD) (hk_AI : 0 < k_AI)
    {J L_A : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef) (hL_A : L_A.PosDef)
    (hdamp : 1 / 2 ≤ k_AD * hL_A.isHermitian.minEigenvalue) (K : Fin 3 → ℝ)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (ω ψ_AI e_τ : Fin 3 → ℝ) :
    attAdrcTrackDeriv p k_AD k_AP k_AI κ_A L_A K Q ω ψ_AI e_τ ≤
      attAdrcTrackBound p k_AD k_AP k_AI κ_A hJ.isHermitian hL_A.isHermitian K Q ω ψ_AI e_τ := by
  have hp_pos : 0 < p := by linarith
  let ψ_A := attTrackPsi p κ_A K Q ω
  let s_Q := morseGradVec K Q
  have hcancel1 : dotProduct (morseGradVec K Q) ω =
      dotProduct ψ_A s_Q - κ_A * dotProduct s_Q s_Q - κ_A * (dotProduct s_Q s_Q) ^ (1 / p) := by
    rw [dotProduct_morseGradVec_eq_of_attEsoPsi hp_pos κ_A K Q ω]
    have hψ : attEsoPsi p κ_A K Q ω = ψ_A := by rw [attEsoPsi_def, ← attTrackPsi_def]
    rw [hψ, dotProduct_comm s_Q ψ_A]
  have hexpand : attAdrcTrackDeriv p k_AD k_AP k_AI κ_A L_A K Q ω ψ_AI e_τ =
      dotProduct ψ_A e_τ - k_AD * dotProduct ψ_A (L_A *ᵥ ψ_A) -
        k_AD * (dotProduct ψ_A ψ_A) ^ ((1 - p) / p) * dotProduct ψ_A (L_A *ᵥ ψ_A) -
        κ_A * k_AP * dotProduct s_Q s_Q - κ_A * k_AP * (dotProduct s_Q s_Q) ^ (1 / p) -
        k_AI * dotProduct ψ_AI (L_A *ᵥ ψ_AI) -
        k_AI * (dotProduct ψ_AI ψ_AI) ^ ((1 - p) / p) * dotProduct ψ_AI (L_A *ᵥ ψ_AI) := by
    dsimp only [attAdrcTrackDeriv]
    rw [attIntegralRhs_def, dotProduct_comm ω s_Q, hcancel1]
    dsimp only [ψ_A, s_Q]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_sub, dotProduct_add,
      dotProduct_smul, dotProduct_neg, smul_eq_mul, dotProduct_comm ψ_AI (attTrackPsi p κ_A K Q ω)]
    ring
  have hyoung := dotProduct_le_half_sum_sq e_τ ψ_A
  rw [dotProduct_comm e_τ ψ_A] at hyoung
  have hL_ψ1 := hL_A.isHermitian.minEigenvalue_mul_dotProduct_le ψ_A
  have hL_ai1 := hL_A.isHermitian.minEigenvalue_mul_dotProduct_le ψ_AI
  have hJ_max : 0 < hJ.isHermitian.maxEigenvalue :=
    lt_of_lt_of_le hJ.minEigenvalue_pos hJ.isHermitian.minEigenvalue_le_maxEigenvalue
  let w1 := (1 / 2) * dotProduct ψ_A (J *ᵥ ψ_A)
  let w3 := (1 / 2) * k_AI * dotProduct ψ_AI ψ_AI
  have hw1_le : w1 ≤ ((1 / 2) * hJ.isHermitian.maxEigenvalue) * dotProduct ψ_A ψ_A := by
    have hle := hJ.isHermitian.dotProduct_le_maxEigenvalue_mul ψ_A
    dsimp [w1]; linarith
  have hlin1 : (2 * (k_AD * hL_A.isHermitian.minEigenvalue - 1 / 2) *
        hJ.isHermitian.maxEigenvalue⁻¹) * w1 ≤
      (k_AD * hL_A.isHermitian.minEigenvalue - 1 / 2) * dotProduct ψ_A ψ_A := by
    have hc : 0 ≤ k_AD * hL_A.isHermitian.minEigenvalue - 1 / 2 := sub_nonneg.2 hdamp
    have h1 := mul_le_mul_of_nonneg_left hw1_le
      (mul_nonneg (mul_nonneg zero_le_two hc) (inv_nonneg.2 hJ_max.le))
    have hid : (2 * (k_AD * hL_A.isHermitian.minEigenvalue - 1 / 2) *
          hJ.isHermitian.maxEigenvalue⁻¹) * ((1 / 2) * hJ.isHermitian.maxEigenvalue *
            dotProduct ψ_A ψ_A) =
        (k_AD * hL_A.isHermitian.minEigenvalue - 1 / 2) * dotProduct ψ_A ψ_A := by
      field_simp [hJ_max.ne']
    exact h1.trans_eq hid
  have hpow_w1 : 2 ^ (1 / p) * k_AD * hL_A.isHermitian.minEigenvalue *
        hJ.isHermitian.maxEigenvalue ^ (-(1 / p)) * w1 ^ (1 / p) ≤
      k_AD * (dotProduct ψ_A ψ_A) ^ ((1 - p) / p) * dotProduct ψ_A (L_A *ᵥ ψ_A) := by
    by_cases hψ0 : ψ_A = 0
    · have hw1_z : w1 = 0 := by simp [w1, hψ0]
      rw [hw1_z, Real.zero_rpow (one_div_ne_zero hp_pos.ne')]
      simp [hψ0]
    have hs_pos : 0 < dotProduct ψ_A ψ_A := dotProduct_self_pos_iff.2 hψ0
    have hw1_nn : 0 ≤ w1 := mul_nonneg (by positivity) (dotProduct_pos_of_posDef hJ hψ0).le
    have h2w1 : (2 * hJ.isHermitian.maxEigenvalue⁻¹ * w1) ^ (1 / p) ≤
        (dotProduct ψ_A ψ_A) ^ (1 / p) :=
      Real.rpow_le_rpow (mul_nonneg (by positivity) hw1_nn)
        (by
          have h2 : 2 * hJ.isHermitian.maxEigenvalue⁻¹ * ((1 / 2) * hJ.isHermitian.maxEigenvalue *
              dotProduct ψ_A ψ_A) = dotProduct ψ_A ψ_A := by field_simp [hJ_max.ne']
          linarith [mul_le_mul_of_nonneg_left hw1_le
            (mul_nonneg zero_le_two (inv_nonneg.2 hJ_max.le))])
        (by positivity)
    have hpow_eq : (2 * hJ.isHermitian.maxEigenvalue⁻¹ * w1) ^ (1 / p) =
        2 ^ (1 / p) * hJ.isHermitian.maxEigenvalue ^ (-(1 / p)) * w1 ^ (1 / p) := by
      rw [Real.mul_rpow (mul_nonneg zero_le_two (inv_nonneg.2 hJ_max.le)) hw1_nn,
        Real.mul_rpow zero_le_two (inv_nonneg.2 hJ_max.le),
        Real.inv_rpow hJ_max.le, Real.rpow_neg hJ_max.le]
    have hs_pow : (dotProduct ψ_A ψ_A) ^ (1 / p) =
        (dotProduct ψ_A ψ_A) ^ ((1 - p) / p) * dotProduct ψ_A ψ_A := by
      rw [← Real.rpow_add_one hs_pos.ne',
        show (1 - p) / p + 1 = 1 / p by rw [div_add_one hp_pos.ne']; congr 1; ring]
    have hmul := mul_le_mul_of_nonneg_left (h2w1.trans_eq hs_pow)
      (mul_pos hk_AD hL_A.minEigenvalue_pos).le
    have hrhs : k_AD * hL_A.isHermitian.minEigenvalue *
          ((dotProduct ψ_A ψ_A) ^ ((1 - p) / p) * dotProduct ψ_A ψ_A) ≤
        k_AD * (dotProduct ψ_A ψ_A) ^ ((1 - p) / p) * dotProduct ψ_A (L_A *ᵥ ψ_A) := by
      rw [show k_AD * hL_A.isHermitian.minEigenvalue *
            ((dotProduct ψ_A ψ_A) ^ ((1 - p) / p) * dotProduct ψ_A ψ_A) =
          (k_AD * (dotProduct ψ_A ψ_A) ^ ((1 - p) / p)) *
            (hL_A.isHermitian.minEigenvalue * dotProduct ψ_A ψ_A) by ring]
      exact mul_le_mul_of_nonneg_left hL_ψ1
        (mul_nonneg hk_AD.le (Real.rpow_nonneg hs_pos.le _))
    refine (le_of_eq ?_).trans (hmul.trans hrhs)
    rw [hpow_eq]; ring
  have hpow_w3 : 2 ^ (1 / p) * k_AI ^ ((p - 1) / p) * hL_A.isHermitian.minEigenvalue *
        w3 ^ (1 / p) ≤
      k_AI * (dotProduct ψ_AI ψ_AI) ^ ((1 - p) / p) * dotProduct ψ_AI (L_A *ᵥ ψ_AI) := by
    by_cases hai0 : ψ_AI = 0
    · have hw3_z : w3 = 0 := by simp [w3, hai0]
      rw [hw3_z, Real.zero_rpow (one_div_ne_zero hp_pos.ne')]
      simp [hai0]
    have hs_pos : 0 < dotProduct ψ_AI ψ_AI := dotProduct_self_pos_iff.2 hai0
    have hlhs : 2 ^ (1 / p) * k_AI ^ ((p - 1) / p) * hL_A.isHermitian.minEigenvalue *
          w3 ^ (1 / p) =
        k_AI * hL_A.isHermitian.minEigenvalue * (dotProduct ψ_AI ψ_AI) ^ (1 / p) := by
      dsimp [w3]
      rw [show 2 ^ (1 / p) * k_AI ^ ((p - 1) / p) * hL_A.isHermitian.minEigenvalue *
            ((1 / 2) * k_AI * dotProduct ψ_AI ψ_AI) ^ (1 / p) =
          k_AI ^ ((p - 1) / p) * hL_A.isHermitian.minEigenvalue *
            (2 ^ (1 / p) * ((1 / 2) * k_AI * dotProduct ψ_AI ψ_AI) ^ (1 / p)) by ring,
        two_rpow_half_mul_rpow hk_AI hs_pos.le,
        show k_AI ^ ((p - 1) / p) * hL_A.isHermitian.minEigenvalue *
            (k_AI ^ (1 / p) * (dotProduct ψ_AI ψ_AI) ^ (1 / p)) =
          (k_AI ^ ((p - 1) / p) * k_AI ^ (1 / p)) * hL_A.isHermitian.minEigenvalue *
            (dotProduct ψ_AI ψ_AI) ^ (1 / p) by ring,
        ← Real.rpow_add hk_AI, show (p - 1) / p + 1 / p = 1 by
          rw [← add_div, sub_add_cancel, div_self hp_pos.ne'], Real.rpow_one]
    have hs_pow : (dotProduct ψ_AI ψ_AI) ^ (1 / p) =
        (dotProduct ψ_AI ψ_AI) ^ ((1 - p) / p) * dotProduct ψ_AI ψ_AI := by
      rw [← Real.rpow_add_one hs_pos.ne',
        show (1 - p) / p + 1 = 1 / p by rw [div_add_one hp_pos.ne']; congr 1; ring]
    rw [hlhs, hs_pow,
      show k_AI * hL_A.isHermitian.minEigenvalue *
            ((dotProduct ψ_AI ψ_AI) ^ ((1 - p) / p) * dotProduct ψ_AI ψ_AI) =
          (k_AI * (dotProduct ψ_AI ψ_AI) ^ ((1 - p) / p)) *
            (hL_A.isHermitian.minEigenvalue * dotProduct ψ_AI ψ_AI) by ring]
    exact mul_le_mul_of_nonneg_left hL_ai1 (mul_nonneg hk_AI.le (Real.rpow_nonneg hs_pos.le _))
  have hlin_ai : (2 * hL_A.isHermitian.minEigenvalue) * w3 =
      k_AI * hL_A.isHermitian.minEigenvalue * dotProduct ψ_AI ψ_AI := by dsimp [w3]; ring
  have hL_ψ := mul_le_mul_of_nonneg_left hL_ψ1 hk_AD.le
  have hL_ai := mul_le_mul_of_nonneg_left hL_ai1 hk_AI.le
  rw [hexpand]; dsimp only [attAdrcTrackBound, ψ_A, s_Q, w1, w3] at *
  linarith

private theorem hasDerivWithinAt_attAdrcTrackW_of_ne_zero {J L_A : Matrix (Fin 3) (Fin 3) ℝ}
    (hJ : J.PosDef) {p k_AD k_AP k_AI κ_A : ℝ} {K : Fin 3 → ℝ}
    {Q : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ω ψ_AI e_τ : ℝ → Fin 3 → ℝ} {ω' : Fin 3 → ℝ}
    {s : Set ℝ} {t : ℝ}
    (hode : HasAttitudeAdrcErrorOdeAt J p k_AD k_AP k_AI κ_A L_A K Q ω ψ_AI e_τ ω' s t)
    (hs_ne : morseGradVec K (Q t) ≠ 0) :
    HasDerivWithinAt (fun τ => attAdrcTrackW p k_AP k_AI κ_A K J (Q τ) (ω τ) (ψ_AI τ))
      (attAdrcTrackDeriv p k_AD k_AP k_AI κ_A L_A K (Q t) (ω t) (ψ_AI t) (e_τ t)) s t := by
  have hd_psi := hasDerivWithinAt_attTrackPsi_of_ne_zero hJ hode hs_ne
  rcases (HasAttitudeAdrcErrorOdeAt_def ..).1 hode with ⟨_, hQ, _, _, hψAI⟩
  have hd_w1 := (hasDerivWithinAt_quadForm_vec3 (Matrix.isHermitian_iff_isSymm.1 hJ.isHermitian)
    hd_psi).const_mul (1 / 2)
  have hd_w2 := (hasDerivWithinAt_morseFunction K hQ).const_mul k_AP
  have hd_w3 := (hasDerivWithinAt_quadForm_vec3 Matrix.isSymm_one hψAI).const_mul ((1 / 2) * k_AI)
  refine ((hd_w1.add hd_w2).add hd_w3).congr
    (fun τ _ => by dsimp [attAdrcTrackW, attAdrcTrackW1]; simp [Matrix.one_mulVec])
    (by dsimp [attAdrcTrackW, attAdrcTrackW1]; simp [Matrix.one_mulVec]) |>.congr_deriv ?_
  have hmul : ∀ v : Fin 3 → ℝ, dotProduct (attTrackPsi p κ_A K (Q t) (ω t))
      (J *ᵥ (J⁻¹ *ᵥ v)) = dotProduct (attTrackPsi p κ_A K (Q t) (ω t)) v := fun v => by
    rw [mulVec_mulVec_inv_of_posDef hJ]
  rw [hmul]; dsimp only [attAdrcTrackDeriv]
  simp only [Matrix.one_mulVec]; ring

end AttitudeAdrcHelpers

/-! ### 2. Singular Crossing Set and Global Dissipation to `attAdrcEquilibriumSet` -/

section AttitudeAdrcDissipation

/-- Right-isolated singular crossing set for the closed-loop rotational ADRC Morse–Lyapunov
function: `attEsoSingularSet` together with zero-gradient crossings $s_K(Q) = 0$. -/
def attAdrcSingularSet (p κ_a k_AI t₀ : ℝ) (K : Fin 3 → ℝ)
    (Q : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (ω ψ_AI : ℝ → Fin 3 → ℝ)
    (E_R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (e_Ω e_τ : ℝ → Fin 3 → ℝ) : Set ℝ :=
  attEsoSingularSet p κ_a t₀ K E_R e_Ω e_τ ∪
    {s | t₀ ≤ s ∧ morseGradVec K (Q s) = 0 ∧ ω s ≠ 0} ∪
    {s | t₀ ≤ s ∧ morseGradVec K (Q s) = 0 ∧ ω s = 0 ∧ e_τ s - k_AI • ψ_AI s ≠ 0}

theorem attAdrcSingularSet_def (p κ_a k_AI t₀ : ℝ) (K : Fin 3 → ℝ)
    (Q : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (ω ψ_AI : ℝ → Fin 3 → ℝ)
    (E_R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (e_Ω e_τ : ℝ → Fin 3 → ℝ) :
    attAdrcSingularSet p κ_a k_AI t₀ K Q ω ψ_AI E_R e_Ω e_τ =
      attEsoSingularSet p κ_a t₀ K E_R e_Ω e_τ ∪
        {s | t₀ ≤ s ∧ morseGradVec K (Q s) = 0 ∧ ω s ≠ 0} ∪
        {s | t₀ ≤ s ∧ morseGradVec K (Q s) = 0 ∧ ω s = 0 ∧ e_τ s - k_AI • ψ_AI s ≠ 0} := by
  rfl

/-- Countability of `attAdrcSingularSet` along any closed-loop rotational ADRC trajectory on
`[t₀, ∞)`. -/
theorem countable_attAdrcSingularSet {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {p k_a1 k_a2 k_a3 κ_a k_AD k_AP k_AI κ_A t₀ : ℝ}
    {L_A : Matrix (Fin 3) (Fin 3) ℝ} {K : Fin 3 → ℝ} (hK : IsMorseWeightVec K)
    {Q E_R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ω ψ_AI e_Ω e_τ ω' e_Ω' τ_D' : ℝ → Fin 3 → ℝ}
    (heso : ∀ t ≥ t₀, HasAttitudeEsoErrorOdeAt J p k_a1 k_a2 k_a3 κ_a K
      E_R e_Ω e_τ (e_Ω' t) (τ_D' t) (Ici t) t)
    (hode : ∀ t ≥ t₀, HasAttitudeAdrcErrorOdeAt J p k_AD k_AP k_AI κ_A L_A K
      Q ω ψ_AI e_τ (ω' t) (Ici t) t) :
    (attAdrcSingularSet p κ_a k_AI t₀ K Q ω ψ_AI E_R e_Ω e_τ).Countable := by
  rw [attAdrcSingularSet_def]
  refine ((countable_attEsoSingularSet hJ hK heso).union ?_).union ?_
  · refine countable_of_forall_right_isolated fun t ⟨ht₀, hs0, hω_ne⟩ => ?_
    obtain ⟨hQSO, hQ, _, _, _⟩ := (HasAttitudeAdrcErrorOdeAt_def ..).1 (hode t ht₀)
    have hC := (morseGradVec_eq_zero_iff_mem_morseCriticalSet
      (hK.pos 2) hK.2.1 hK.2.2 hQSO).1 hs0
    have hw_ne := (morseGradDerivVec_eq_zero_iff_of_mem_morseCriticalSet
      (hK.pos 2) hK.2.1 hK.2.2 hC (ω t)).not.2 hω_ne
    obtain ⟨δ, hδ, hIoo⟩ := exists_Ioo_ne_zero_of_hasDerivWithinAt_ne_zero hs0
      (hasDerivWithinAt_morseGradVec K hQ) hw_ne
    exact ⟨δ, hδ, Set.disjoint_left.2 fun u hu ⟨_, hu0, _⟩ => hIoo u hu hu0⟩
  · refine countable_of_forall_right_isolated fun t ⟨ht₀, hs0, hω0, hres_ne⟩ => ?_
    obtain ⟨_, _, hω, hdyn, _⟩ := (HasAttitudeAdrcErrorOdeAt_def ..).1 (hode t ht₀)
    have hpsi0 : attTrackPsi p κ_A K (Q t) (ω t) = 0 := by
      rw [attTrackPsi_of_morseGradVec_eq_zero p κ_A hs0, hω0]
    have hdyn0 : J *ᵥ ω' t = e_τ t - k_AI • ψ_AI t := by
      rw [hpsi0, hs0, hω0, morseGradDerivVec_zero_right] at hdyn; simpa using hdyn
    have hω'_ne : ω' t ≠ 0 := by
      rw [← mulVec_inv_mulVec_of_posDef hJ (ω' t), hdyn0]
      exact (inv_mulVec_eq_zero_iff_of_posDef hJ).not.2 hres_ne
    obtain ⟨δ, hδ, hIoo⟩ := exists_Ioo_ne_zero_of_hasDerivWithinAt_ne_zero hω0 hω hω'_ne
    exact ⟨δ, hδ, Set.disjoint_left.2 fun u hu ⟨_, _, hu0, _⟩ => hIoo u hu hu0⟩

/-- Closed-loop Morse–Lyapunov dissipation rate for `attAdrcLyapunov` away from
`attAdrcSingularSet`. -/
noncomputable def attAdrcDissRate (p k_a3 κ_a k_AD k_AP k_AI κ_A : ℝ)
    (K : Fin 3 → ℝ) {P_a Q_a : Matrix (Fin 2) (Fin 2) ℝ} {J L_A : Matrix (Fin 3) (Fin 3) ℝ}
    (hP_a : P_a.IsHermitian) (hQ_a : Q_a.IsHermitian)
    (hJ : J.IsHermitian) (hL_A : L_A.IsHermitian)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (ω ψ_AI : Fin 3 → ℝ)
    (E_R : Matrix (Fin 3) (Fin 3) ℝ) (e_Ω e_τ : Fin 3 → ℝ) : ℝ :=
  let V₀ := diffLyapunov p k_a3 P_a (attEsoPsi p κ_a K E_R e_Ω) (J⁻¹ *ᵥ e_τ);
  let ψ_A := attTrackPsi p κ_A K Q ω;
  let w1 := (1 / 2) * dotProduct ψ_A (J *ᵥ ψ_A);
  let w3 := (1 / 2) * k_AI * dotProduct ψ_AI ψ_AI;
  let s_ER := morseGradVec K E_R;
  let s_Q := morseGradVec K Q;
  -(diffGamma1 k_a3 hP_a hQ_a - 1 / (2 * k_a3 ^ 2 * hP_a.minEigenvalue) -
      (1 / 2) * (isHermitian_inv_mul_inv hJ).minEigenvalue⁻¹ * hP_a.minEigenvalue⁻¹) * V₀ -
    diffGamma2 p hP_a hQ_a * V₀ ^ (1 / p) -
    (κ_a - 1 / 2) * dotProduct s_ER s_ER - κ_a * (dotProduct s_ER s_ER) ^ (1 / p) -
    (2 * (k_AD * hL_A.minEigenvalue - 1 / 2) * hJ.maxEigenvalue⁻¹) * w1 -
    (2 ^ (1 / p) * k_AD * hL_A.minEigenvalue * hJ.maxEigenvalue ^ (-(1 / p))) * w1 ^ (1 / p) -
    κ_A * k_AP * dotProduct s_Q s_Q - κ_A * k_AP * (dotProduct s_Q s_Q) ^ (1 / p) -
    (2 * hL_A.minEigenvalue) * w3 -
    (2 ^ (1 / p) * k_AI ^ ((p - 1) / p) * hL_A.minEigenvalue) * w3 ^ (1 / p)

theorem attAdrcDissRate_def (p k_a3 κ_a k_AD k_AP k_AI κ_A : ℝ)
    (K : Fin 3 → ℝ) {P_a Q_a : Matrix (Fin 2) (Fin 2) ℝ} {J L_A : Matrix (Fin 3) (Fin 3) ℝ}
    (hP_a : P_a.IsHermitian) (hQ_a : Q_a.IsHermitian)
    (hJ : J.IsHermitian) (hL_A : L_A.IsHermitian)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (ω ψ_AI : Fin 3 → ℝ)
    (E_R : Matrix (Fin 3) (Fin 3) ℝ) (e_Ω e_τ : Fin 3 → ℝ) :
    attAdrcDissRate p k_a3 κ_a k_AD k_AP k_AI κ_A K hP_a hQ_a hJ hL_A Q ω ψ_AI E_R e_Ω e_τ =
      let V₀ := diffLyapunov p k_a3 P_a (attEsoPsi p κ_a K E_R e_Ω) (J⁻¹ *ᵥ e_τ);
      let ψ_A := attTrackPsi p κ_A K Q ω;
      let w1 := (1 / 2) * dotProduct ψ_A (J *ᵥ ψ_A);
      let w3 := (1 / 2) * k_AI * dotProduct ψ_AI ψ_AI;
      let s_ER := morseGradVec K E_R;
      let s_Q := morseGradVec K Q;
      -(diffGamma1 k_a3 hP_a hQ_a - 1 / (2 * k_a3 ^ 2 * hP_a.minEigenvalue) -
          (1 / 2) * (isHermitian_inv_mul_inv hJ).minEigenvalue⁻¹ * hP_a.minEigenvalue⁻¹) * V₀ -
        diffGamma2 p hP_a hQ_a * V₀ ^ (1 / p) -
        (κ_a - 1 / 2) * dotProduct s_ER s_ER - κ_a * (dotProduct s_ER s_ER) ^ (1 / p) -
        (2 * (k_AD * hL_A.minEigenvalue - 1 / 2) * hJ.maxEigenvalue⁻¹) * w1 -
        (2 ^ (1 / p) * k_AD * hL_A.minEigenvalue * hJ.maxEigenvalue ^ (-(1 / p))) * w1 ^ (1 / p) -
        κ_A * k_AP * dotProduct s_Q s_Q - κ_A * k_AP * (dotProduct s_Q s_Q) ^ (1 / p) -
        (2 * hL_A.minEigenvalue) * w3 -
        (2 ^ (1 / p) * k_AI ^ ((p - 1) / p) * hL_A.minEigenvalue) * w3 ^ (1 / p) := by rfl

/-- Unified off-countable right derivative of `attAdrcLyapunov` away from
`attAdrcSingularSet`, handling zero-gradient equilibrium crossings `s_K(Q) = 0, ω = 0,
e_τ = k_AI ψ_AI` cleanly via `hasDerivWithinAt_zero_of_pos_deriv_le_off_countable` on $W_1$. -/
theorem exists_hasDerivWithinAt_attAdrcLyapunov_off_singular {P : RotorcraftParams}
    {p k_a1 k_a2 k_a3 κ_a k_AD k_AP k_AI κ_A t₀ : ℝ} {K : Fin 3 → ℝ}
    {Q_a : Matrix (Fin 2) (Fin 2) ℝ} {L_A : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : IsAttitudeAdrcGains P p k_a1 k_a2 k_a3 κ_a k_AD k_AP k_AI κ_A K Q_a L_A)
    {Q E_R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ω ψ_AI e_Ω e_τ ω' e_Ω' : ℝ → Fin 3 → ℝ}
    (hQ_cont : ContinuousOn Q (Ici t₀)) (hω_cont : ContinuousOn ω (Ici t₀))
    (hψ_cont : ContinuousOn ψ_AI (Ici t₀)) (hER_cont : ContinuousOn E_R (Ici t₀))
    (heΩ_cont : ContinuousOn e_Ω (Ici t₀)) (heτ_cont : ContinuousOn e_τ (Ici t₀))
    (heso : ∀ t ≥ t₀, HasAttitudeEsoErrorOdeAt P.inertia p k_a1 k_a2 k_a3 κ_a K
      E_R e_Ω e_τ (e_Ω' t) 0 (Ici t) t)
    (hode : ∀ t ≥ t₀, HasAttitudeAdrcErrorOdeAt P.inertia p k_AD k_AP k_AI κ_A L_A K
      Q ω ψ_AI e_τ (ω' t) (Ici t) t) :
    ∃ v' : ℝ → ℝ, ∀ t ≥ t₀, t ∉ attAdrcSingularSet p κ_a k_AI t₀ K Q ω ψ_AI E_R e_Ω e_τ →
      HasDerivWithinAt
          (fun τ => attAdrcLyapunov p k_a3 κ_a k_AP k_AI κ_A K P.inertia
            (lyapunovSol2 k_a1 k_a2 Q_a) (Q τ) (ω τ) (ψ_AI τ) (E_R τ) (e_Ω τ) (e_τ τ))
          (v' t) (Ici t) t ∧
        v' t ≤ attAdrcDissRate p k_a3 κ_a k_AD k_AP k_AI κ_A K
          hg.esoGains.posDef_P.isHermitian hg.esoGains.posDef_Q.isHermitian
          hg.inertia_posDef.isHermitian hg.posDef_LA.isHermitian
          (Q t) (ω t) (ψ_AI t) (E_R t) (e_Ω t) (e_τ t) ∧
        (morseGradVec K (Q t) = 0 ∧ ω t = 0 ∧ ψ_AI t = 0 ∧
          morseGradVec K (E_R t) = 0 ∧ e_Ω t = 0 → v' t = 0) := by
  have heso_raw := ((IsAttitudeEsoGains_def p k_a1 k_a2 k_a3 κ_a K Q_a).1 hg.esoGains)
  have hp₁ := heso_raw.1; have hp₂ := heso_raw.2.1; have hK := heso_raw.2.2.1
  have hk_a3 := heso_raw.2.2.2.2.1; have hJ := hg.inertia_posDef; have hL_A := hg.posDef_LA
  have hP_a := hg.esoGains.posDef_P; have hQ_a := hg.esoGains.posDef_Q
  let P_a := lyapunovSol2 k_a1 k_a2 Q_a
  obtain ⟨va', hva'⟩ := exists_hasDerivWithinAt_attEsoLyapunov_off_singular (τDotBar := 0)
    (τ_D' := fun _ => 0) hJ hg.esoGains le_rfl hER_cont heΩ_cont heτ_cont heso
    (fun _ _ => by simp [euclidNorm_zero])
  let S₁ : Set ℝ := {s | t₀ ≤ s ∧ morseGradVec K (Q s) = 0 ∧ ω s ≠ 0}
  have hS₁_cnt : S₁.Countable := countable_of_forall_right_isolated fun t ⟨ht₀, hs0, hω_ne⟩ => by
    obtain ⟨hQSO, hQ, _, _, _⟩ := (HasAttitudeAdrcErrorOdeAt_def ..).1 (hode t ht₀)
    have hC := (morseGradVec_eq_zero_iff_mem_morseCriticalSet
      (hK.pos 2) hK.2.1 hK.2.2 hQSO).1 hs0
    have hw_ne := (morseGradDerivVec_eq_zero_iff_of_mem_morseCriticalSet
      (hK.pos 2) hK.2.1 hK.2.2 hC (ω t)).not.2 hω_ne
    obtain ⟨δ, hδ, hIoo⟩ := exists_Ioo_ne_zero_of_hasDerivWithinAt_ne_zero hs0
      (hasDerivWithinAt_morseGradVec K hQ) hw_ne
    exact ⟨δ, hδ, Set.disjoint_left.2 fun u hu ⟨_, hu0, _⟩ => hIoo u hu hu0⟩
  let W₁ : ℝ → ℝ := fun τ => attAdrcTrackW1 p κ_A K P.inertia (Q τ) (ω τ)
  let W : ℝ → ℝ := fun τ => attAdrcTrackW p k_AP k_AI κ_A K P.inertia (Q τ) (ω τ) (ψ_AI τ)
  let w' : ℝ → ℝ := fun τ =>
    attAdrcTrackDeriv p k_AD k_AP k_AI κ_A L_A K (Q τ) (ω τ) (ψ_AI τ) (e_τ τ)
  have hW₁_cont : ContinuousOn W₁ (Ici t₀) := by
    have hc_psi : ContinuousOn (fun τ => attTrackPsi p κ_A K (Q τ) (ω τ)) (Ici t₀) :=
      (continuous_attTrackPsi (by linarith) hp₂ κ_A K).comp_continuousOn
        (hQ_cont.prodMk hω_cont)
    have hc_quad : Continuous (fun w : Fin 3 → ℝ => (1 / 2 : ℝ) * dotProduct w (P.inertia *ᵥ w)) :=
      by simp only [dotProduct, Matrix.mulVec]; fun_prop
    exact hc_quad.comp_continuousOn hc_psi
  have hW₁_nn : ∀ s, 0 ≤ W₁ s := fun s => by
    by_cases h0 : attTrackPsi p κ_A K (Q s) (ω s) = 0
    · simp [W₁, attAdrcTrackW1, h0]
    · exact mul_nonneg (by positivity) (dotProduct_pos_of_posDef hJ h0).le
  have hW_off : ∀ t ≥ t₀, t ∉ attAdrcSingularSet p κ_a k_AI t₀ K Q ω ψ_AI E_R e_Ω e_τ →
      HasDerivWithinAt W (w' t) (Ici t) t := fun t ht htS => by
    by_cases hs_ne : morseGradVec K (Q t) ≠ 0
    · exact hasDerivWithinAt_attAdrcTrackW_of_ne_zero hJ (hode t ht) hs_ne
    · rw [not_ne_iff] at hs_ne
      have hω0 : ω t = 0 := by by_contra hne; exact htS (Or.inl (Or.inr ⟨ht, hs_ne, hne⟩))
      have hres0 : e_τ t - k_AI • ψ_AI t = 0 := by
        by_contra hne; exact htS (Or.inr ⟨ht, hs_ne, hω0, hne⟩)
      have hψA0 : attTrackPsi p κ_A K (Q t) (ω t) = 0 := by
        rw [attTrackPsi_of_morseGradVec_eq_zero p κ_A hs_ne, hω0]
      have hW₁t0 : W₁ t = 0 := by simp [W₁, attAdrcTrackW1, hψA0]
      let res : ℝ → Fin 3 → ℝ := fun τ => e_τ τ - k_AI • ψ_AI τ - k_AP • morseGradVec K (Q τ)
      let g : ℝ → ℝ := fun τ => (1 / 2) * dotProduct (res τ) (res τ)
      have hres_cont : ContinuousOn res (Ici t₀) :=
        (heτ_cont.sub (hψ_cont.const_smul k_AI)).sub
          (((continuous_morseGradVec K).comp_continuousOn hQ_cont).const_smul k_AP)
      have hg_cont : ContinuousWithinAt g (Ici t) t := by
        have hc : Continuous (fun w : Fin 3 → ℝ => (1 / 2 : ℝ) * dotProduct w w) := by
          simp only [dotProduct]; fun_prop
        exact ((hc.comp_continuousOn hres_cont) t ht).mono (Ici_subset_Ici.2 ht)
      have hgt0 : g t = 0 := by
        dsimp [g, res]; rw [hres0, hs_ne, smul_zero, sub_zero, zero_dotProduct, mul_zero]
      have hne_s : ∀ s > t, 0 < W₁ s → s ∉ S₁ → morseGradVec K (Q s) ≠ 0 :=
        fun s hs hWs hsS1 hs_s0 => hsS1 ⟨ht.trans hs.le, hs_s0, fun hωs0 =>
          hWs.ne' (by simp [W₁, attAdrcTrackW1, attTrackPsi_of_morseGradVec_eq_zero p κ_A hs_s0,
            hωs0])⟩
      have hd_w1_zero : HasDerivWithinAt W₁ 0 (Ici t) t :=
        hasDerivWithinAt_zero_of_pos_deriv_le_off_countable ht hS₁_cnt hW₁_cont
          (fun s _ => hW₁_nn s) hW₁t0 hg_cont hgt0
          (fun s hs hWs hsS => by
            have hs_ne_s := hne_s s hs hWs hsS
            have hd_psi := hasDerivWithinAt_attTrackPsi_of_ne_zero hJ (hode s (ht.trans hs.le))
              hs_ne_s
            exact ((hasDerivWithinAt_quadForm_vec3 (Matrix.isHermitian_iff_isSymm.1 hJ.isHermitian)
              hd_psi).const_mul (1 / 2)).congr (fun _ _ => rfl) rfl)
          (fun s hs hWs hsS => by
            have hd_psi := hasDerivWithinAt_attTrackPsi_of_ne_zero hJ (hode s (ht.trans hs.le))
              (hne_s s hs hWs hsS)
            let ψ_s := attTrackPsi p κ_A K (Q s) (ω s)
            have hid : (1 / 2) * (2 * dotProduct ψ_s (P.inertia *ᵥ (P.inertia⁻¹ *ᵥ
                (e_τ s - k_AD • (L_A *ᵥ (ψ_s + (dotProduct ψ_s ψ_s) ^ ((1 - p) / p) • ψ_s)) -
                  k_AP • morseGradVec K (Q s) - k_AI • ψ_AI s)))) =
                dotProduct ψ_s (res s) - k_AD * dotProduct ψ_s (L_A *ᵥ ψ_s) -
                  k_AD * (dotProduct ψ_s ψ_s) ^ ((1 - p) / p) * dotProduct ψ_s (L_A *ᵥ ψ_s) := by
              rw [mulVec_mulVec_inv_of_posDef hJ]
              simp only [res, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_sub, dotProduct_add,
                dotProduct_smul, smul_eq_mul]; ring
            have hyoung := dotProduct_le_half_sum_sq (res s) ψ_s
            rw [dotProduct_comm (res s) ψ_s] at hyoung
            have hL1 := hL_A.isHermitian.minEigenvalue_mul_dotProduct_le ψ_s
            have hL_nn : 0 ≤ dotProduct ψ_s (L_A *ᵥ ψ_s) := dotProduct_posDef_nonneg hL_A ψ_s
            have hpow_nn : 0 ≤ (dotProduct ψ_s ψ_s) ^ ((1 - p) / p) :=
              Real.rpow_nonneg (Fintype.sum_nonneg fun _ => mul_self_nonneg _) _
            have hdamp := hg.damping_constraint
            have hdot_nn : 0 ≤ dotProduct ψ_s ψ_s := Fintype.sum_nonneg fun _ => mul_self_nonneg _
            dsimp [g]; rw [hid]
            nlinarith [mul_le_mul_of_nonneg_left hL1 hg.k_AD_pos.le,
              mul_nonneg (mul_nonneg hg.k_AD_pos.le hpow_nn) hL_nn])
      rcases (HasAttitudeAdrcErrorOdeAt_def ..).1 (hode t ht) with ⟨_, hQ, _, _, hψAI⟩
      have hd_w2 := (hasDerivWithinAt_morseFunction K hQ).const_mul k_AP
      have hd_w3 := (hasDerivWithinAt_quadForm_vec3 Matrix.isSymm_one hψAI).const_mul
        ((1 / 2) * k_AI)
      refine ((hd_w1_zero.add hd_w2).add hd_w3).congr
        (fun τ _ => by dsimp [W, W₁, attAdrcTrackW, attAdrcTrackW1]; simp [Matrix.one_mulVec])
        (by dsimp [W, W₁, attAdrcTrackW, attAdrcTrackW1]; simp [Matrix.one_mulVec])
        |>.congr_deriv ?_
      dsimp only [w', attAdrcTrackDeriv]; rw [hψA0, hs_ne, hω0]
      simp only [Matrix.one_mulVec, zero_dotProduct, dotProduct_zero]
      ring
  refine ⟨fun t => va' t + w' t, fun t ht htS => ?_⟩
  have h1 := hva' t ht (fun h => htS (Or.inl (Or.inl h)))
  have h2 := hW_off t ht htS
  have hVA_eq : ∀ τ, attEsoLyapunov p k_a3 κ_a K P.inertia (lyapunovSol2 k_a1 k_a2 Q_a)
        (E_R τ) (e_Ω τ) (e_τ τ) + W τ =
      attAdrcLyapunov p k_a3 κ_a k_AP k_AI κ_A K P.inertia (lyapunovSol2 k_a1 k_a2 Q_a)
        (Q τ) (ω τ) (ψ_AI τ) (E_R τ) (e_Ω τ) (e_τ τ) := fun τ => by
    dsimp only [W, attAdrcTrackW, attAdrcTrackW1]; rw [attAdrcLyapunov_def]; ring
  refine ⟨(h1.1.add h2).congr (fun τ _ => (hVA_eq τ).symm) (hVA_eq t).symm, ?_, ?_⟩
  · have hVa_le := h1.2.1
    rw [mul_zero, mul_zero, zero_mul, add_zero, attEsoDissRate_def] at hVa_le
    have hW_le := attAdrcTrackDeriv_le_bound (k_AP := k_AP) (κ_A := κ_A) hp₁ hg.k_AD_pos
      hg.k_AI_pos hJ hL_A (by linarith [hg.damping_constraint]) K (Q t) (ω t) (ψ_AI t) (e_τ t)
    have hcoup := half_dotProduct_eTau_le_diffLyapunov (p := p) (k_a3 := k_a3) (κ_a := κ_a) K hJ
      hP_a (E_R t) (e_Ω t) (e_τ t)
    dsimp only [w', P_a] at hW_le hVa_le hcoup ⊢
    rw [attAdrcDissRate_def]; dsimp only [attAdrcTrackBound] at hW_le
    linarith
  · rintro ⟨hsQ, hω0, hψAI0, hsER, heΩ0⟩
    have ha0 := h1.2.2 ⟨hsER, heΩ0⟩
    have hw0 : w' t = 0 := by
      have hψA0 : attTrackPsi p κ_A K (Q t) (ω t) = 0 := by
        rw [attTrackPsi_of_morseGradVec_eq_zero p κ_A hsQ, hω0]
      dsimp only [w', attAdrcTrackDeriv]
      rw [hψA0, hsQ, hω0, hψAI0, attIntegralRhs_zero]
      simp
    linarith

/-- Global Morse–Lyapunov dissipation of `attAdrcLyapunov` on $\mathrm{SO}(3)$: $V_A$ is
nonincreasing on $[t_0, \infty)$ and its right derivative vanishes off `attAdrcSingularSet` if and
only if $(Q, \omega, \psi_{AI}, E_R, e_\Omega, e_\tau) \in \mathrm{attAdrcEquilibriumSet}$. -/
theorem attitude_adrc_dissipation_to_equilibrium_set {P : RotorcraftParams}
    {p k_a1 k_a2 k_a3 κ_a k_AD k_AP k_AI κ_A t₀ : ℝ} {K : Fin 3 → ℝ}
    {Q_a : Matrix (Fin 2) (Fin 2) ℝ} {L_A : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : IsAttitudeAdrcGains P p k_a1 k_a2 k_a3 κ_a k_AD k_AP k_AI κ_A K Q_a L_A)
    {Q E_R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ω ψ_AI e_Ω e_τ ω' e_Ω' : ℝ → Fin 3 → ℝ}
    (hQ_cont : ContinuousOn Q (Ici t₀)) (hω_cont : ContinuousOn ω (Ici t₀))
    (hψ_cont : ContinuousOn ψ_AI (Ici t₀)) (hER_cont : ContinuousOn E_R (Ici t₀))
    (heΩ_cont : ContinuousOn e_Ω (Ici t₀)) (heτ_cont : ContinuousOn e_τ (Ici t₀))
    (heso : ∀ t ≥ t₀, HasAttitudeEsoErrorOdeAt P.inertia p k_a1 k_a2 k_a3 κ_a K
      E_R e_Ω e_τ (e_Ω' t) 0 (Ici t) t)
    (hode : ∀ t ≥ t₀, HasAttitudeAdrcErrorOdeAt P.inertia p k_AD k_AP k_AI κ_A L_A K
      Q ω ψ_AI e_τ (ω' t) (Ici t) t) :
    let V_A := fun τ => attAdrcLyapunov p k_a3 κ_a k_AP k_AI κ_A K P.inertia
      (lyapunovSol2 k_a1 k_a2 Q_a) (Q τ) (ω τ) (ψ_AI τ) (E_R τ) (e_Ω τ) (e_τ τ);
    AntitoneOn V_A (Ici t₀) ∧
      ∃ v' : ℝ → ℝ, ∀ t ≥ t₀, t ∉ attAdrcSingularSet p κ_a k_AI t₀ K Q ω ψ_AI E_R e_Ω e_τ →
        HasDerivWithinAt V_A (v' t) (Ici t) t ∧
        v' t ≤ attAdrcDissRate p k_a3 κ_a k_AD k_AP k_AI κ_A K
          hg.esoGains.posDef_P.isHermitian hg.esoGains.posDef_Q.isHermitian
          hg.inertia_posDef.isHermitian hg.posDef_LA.isHermitian
          (Q t) (ω t) (ψ_AI t) (E_R t) (e_Ω t) (e_τ t) ∧
        v' t ≤ 0 ∧
        (v' t = 0 ↔ (Q t, ω t, ψ_AI t, E_R t, e_Ω t, e_τ t) ∈ attAdrcEquilibriumSet) := by
  have heso_raw := ((IsAttitudeEsoGains_def p k_a1 k_a2 k_a3 κ_a K Q_a).1 hg.esoGains)
  have hp₁ := heso_raw.1; have hp₂ := heso_raw.2.1; have hK := heso_raw.2.2.1
  have hk_a3 := heso_raw.2.2.2.2.1; have hJ := hg.inertia_posDef; have hL_A := hg.posDef_LA
  have hP_a := hg.esoGains.posDef_P; have hQ_a := hg.esoGains.posDef_Q
  let P_a := lyapunovSol2 k_a1 k_a2 Q_a
  obtain ⟨v', hv'⟩ := exists_hasDerivWithinAt_attAdrcLyapunov_off_singular hg
    hQ_cont hω_cont hψ_cont hER_cont heΩ_cont heτ_cont heso hode
  have hc1 := hg.eso_coupling_constraint; rw [attEsoGamma1_def] at hc1
  have hc1' : 0 < diffGamma1 k_a3 hP_a.isHermitian hQ_a.isHermitian -
      1 / (2 * k_a3 ^ 2 * hP_a.isHermitian.minEigenvalue) -
      (1 / 2) * (isHermitian_inv_mul_inv hJ.isHermitian).minEigenvalue⁻¹ *
        hP_a.isHermitian.minEigenvalue⁻¹ := by
    have := min_le_left (diffGamma1 k_a3 hP_a.isHermitian hQ_a.isHermitian -
      1 / (2 * k_a3 ^ 2 * hP_a.isHermitian.minEigenvalue)) (κ_a - 1 / 2)
    linarith
  have hc2 := diffGamma2_pos hp₁ hP_a hQ_a
  have hc3 : 0 < κ_a - 1 / 2 := by linarith [heso_raw.2.2.2.2.2.1]
  have hc4 : 0 < κ_a := by linarith
  have hJmax : 0 < hJ.isHermitian.maxEigenvalue :=
    lt_of_lt_of_le hJ.minEigenvalue_pos hJ.isHermitian.minEigenvalue_le_maxEigenvalue
  have hc5 : 0 < 2 * (k_AD * hL_A.isHermitian.minEigenvalue - 1 / 2) *
      hJ.isHermitian.maxEigenvalue⁻¹ :=
    mul_pos (by linarith [hg.damping_constraint]) (inv_pos.2 hJmax)
  have hc_other : 0 < 2 ^ (1 / p) * k_AD * hL_A.isHermitian.minEigenvalue *
      hJ.isHermitian.maxEigenvalue ^ (-(1 / p)) :=
    mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) hg.k_AD_pos)
      hL_A.minEigenvalue_pos) (Real.rpow_pos_of_pos hJmax _)
  have hc_kap : 0 < κ_A * k_AP := mul_pos hg.κ_A_pos hg.k_AP_pos
  have hc_lai : 0 < 2 * hL_A.isHermitian.minEigenvalue := mul_pos two_pos hL_A.minEigenvalue_pos
  have hc_kai : 0 < 2 ^ (1 / p) * k_AI ^ ((p - 1) / p) * hL_A.isHermitian.minEigenvalue :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos hg.k_AI_pos _))
      hL_A.minEigenvalue_pos
  have hnonpos : ∀ t ≥ t₀, t ∉ attAdrcSingularSet p κ_a k_AI t₀ K Q ω ψ_AI E_R e_Ω e_τ →
      v' t ≤ 0 := by
    intro t ht htS
    have hle := (hv' t ht htS).2.1
    rw [attAdrcDissRate_def] at hle; dsimp only at hle
    have hV0_nn := (isPosDefOn_diffLyapunov hp₁ hk_a3 hP_a).nonneg
      (z := (attEsoPsi p κ_a K (E_R t) (e_Ω t), P.inertia⁻¹ *ᵥ e_τ t)) (mem_univ _)
    dsimp at hV0_nn
    have hw1_nn : 0 ≤ (1 / 2) * dotProduct (attTrackPsi p κ_A K (Q t) (ω t))
        (P.inertia *ᵥ attTrackPsi p κ_A K (Q t) (ω t)) := by
      by_cases h0 : attTrackPsi p κ_A K (Q t) (ω t) = 0
      · simp [h0]
      · exact mul_nonneg (by positivity) (dotProduct_pos_of_posDef hJ h0).le
    have hw3_nn : 0 ≤ (1 / 2) * k_AI * dotProduct (ψ_AI t) (ψ_AI t) :=
      mul_nonneg (mul_nonneg (by positivity) hg.k_AI_pos.le)
        (Fintype.sum_nonneg fun _ => mul_self_nonneg _)
    have hsER_nn : 0 ≤ dotProduct (morseGradVec K (E_R t)) (morseGradVec K (E_R t)) :=
      Fintype.sum_nonneg fun _ => mul_self_nonneg _
    have hsQ_nn : 0 ≤ dotProduct (morseGradVec K (Q t)) (morseGradVec K (Q t)) :=
      Fintype.sum_nonneg fun _ => mul_self_nonneg _
    have h1 := mul_nonneg hc1'.le hV0_nn
    have h2 := mul_nonneg hc2.le (Real.rpow_nonneg hV0_nn (1 / p))
    have h3 := mul_nonneg hc3.le hsER_nn
    have h4 := mul_nonneg hc4.le (Real.rpow_nonneg hsER_nn (1 / p))
    have h5 := mul_nonneg hc5.le hw1_nn
    have h6 := mul_nonneg hc_other.le (Real.rpow_nonneg hw1_nn (1 / p))
    have h7 := mul_nonneg hc_kap.le hsQ_nn
    have h8 := mul_nonneg hc_kap.le (Real.rpow_nonneg hsQ_nn (1 / p))
    have h9 := mul_nonneg hc_lai.le hw3_nn
    have h10 := mul_nonneg hc_kai.le (Real.rpow_nonneg hw3_nn (1 / p))
    linarith
  have hVA_cont : ContinuousOn (fun τ => attAdrcLyapunov p k_a3 κ_a k_AP k_AI κ_A K P.inertia P_a
      (Q τ) (ω τ) (ψ_AI τ) (E_R τ) (e_Ω τ) (e_τ τ)) (Ici t₀) :=
    (continuous_attAdrcLyapunov hp₁ hp₂ k_a3 κ_a k_AP k_AI κ_A K P.inertia P_a).comp_continuousOn
      (hQ_cont.prodMk (hω_cont.prodMk (hψ_cont.prodMk (hER_cont.prodMk
        (heΩ_cont.prodMk heτ_cont)))))
  refine ⟨antitoneOn_Ici_of_hasDerivWithinAt_Ici_nonpos_off_countable
    (countable_attAdrcSingularSet hJ hK heso hode) hVA_cont (fun t ht htS => (hv' t ht htS).1)
    hnonpos, v', fun t ht htS => ?_⟩
  obtain ⟨hd, hle, hzero_if⟩ := hv' t ht htS
  refine ⟨hd, hle, hnonpos t ht htS, ⟨fun hv0 => ?_, fun hmem => ?_⟩⟩
  · rw [attAdrcDissRate_def] at hle; dsimp only at hle
    have hV0_nn := (isPosDefOn_diffLyapunov hp₁ hk_a3 hP_a).nonneg
      (z := (attEsoPsi p κ_a K (E_R t) (e_Ω t), P.inertia⁻¹ *ᵥ e_τ t)) (mem_univ _)
    dsimp at hV0_nn
    have hw1_nn : 0 ≤ (1 / 2) * dotProduct (attTrackPsi p κ_A K (Q t) (ω t))
        (P.inertia *ᵥ attTrackPsi p κ_A K (Q t) (ω t)) := by
      by_cases h0 : attTrackPsi p κ_A K (Q t) (ω t) = 0
      · simp [h0]
      · exact mul_nonneg (by positivity) (dotProduct_pos_of_posDef hJ h0).le
    have hw3_nn : 0 ≤ (1 / 2) * k_AI * dotProduct (ψ_AI t) (ψ_AI t) :=
      mul_nonneg (mul_nonneg (by positivity) hg.k_AI_pos.le)
        (Fintype.sum_nonneg fun _ => mul_self_nonneg _)
    have hsER_nn : 0 ≤ dotProduct (morseGradVec K (E_R t)) (morseGradVec K (E_R t)) :=
      Fintype.sum_nonneg fun _ => mul_self_nonneg _
    have hsQ_nn : 0 ≤ dotProduct (morseGradVec K (Q t)) (morseGradVec K (Q t)) :=
      Fintype.sum_nonneg fun _ => mul_self_nonneg _
    have h1 := mul_nonneg hc1'.le hV0_nn
    have h2 := mul_nonneg hc2.le (Real.rpow_nonneg hV0_nn (1 / p))
    have h3 := mul_nonneg hc3.le hsER_nn
    have h4 := mul_nonneg hc4.le (Real.rpow_nonneg hsER_nn (1 / p))
    have h5 := mul_nonneg hc5.le hw1_nn
    have h6 := mul_nonneg hc_other.le (Real.rpow_nonneg hw1_nn (1 / p))
    have h7 := mul_nonneg hc_kap.le hsQ_nn
    have h8 := mul_nonneg hc_kap.le (Real.rpow_nonneg hsQ_nn (1 / p))
    have h9 := mul_nonneg hc_lai.le hw3_nn
    have h10 := mul_nonneg hc_kai.le (Real.rpow_nonneg hw3_nn (1 / p))
    have hV0_z : diffLyapunov p k_a3 P_a
        (attEsoPsi p κ_a K (E_R t) (e_Ω t)) (P.inertia⁻¹ *ᵥ e_τ t) = 0 :=
      (mul_eq_zero.1 (by linarith)).resolve_left hc1'.ne'
    have hw1_z : (1 / 2) * dotProduct (attTrackPsi p κ_A K (Q t) (ω t))
        (P.inertia *ᵥ attTrackPsi p κ_A K (Q t) (ω t)) = 0 :=
      (mul_eq_zero.1 (by linarith)).resolve_left hc5.ne'
    have hw3_z : (1 / 2) * k_AI * dotProduct (ψ_AI t) (ψ_AI t) = 0 :=
      (mul_eq_zero.1 (by linarith)).resolve_left hc_lai.ne'
    have hsER_z : dotProduct (morseGradVec K (E_R t)) (morseGradVec K (E_R t)) = 0 :=
      (mul_eq_zero.1 (by linarith)).resolve_left hc3.ne'
    have hsQ_z : dotProduct (morseGradVec K (Q t)) (morseGradVec K (Q t)) = 0 :=
      (mul_eq_zero.1 (by linarith)).resolve_left hc_kap.ne'
    have hsER_vec : morseGradVec K (E_R t) = 0 := by
      by_contra hne; exact (dotProduct_self_pos_iff.2 hne).ne' hsER_z
    have hsQ_vec : morseGradVec K (Q t) = 0 := by
      by_contra hne; exact (dotProduct_self_pos_iff.2 hne).ne' hsQ_z
    have hψAI_z : ψ_AI t = 0 := by
      by_contra hne
      have := mul_pos (mul_pos (by positivity : (0 : ℝ) < 1 / 2) hg.k_AI_pos)
        (dotProduct_self_pos_iff.2 hne)
      linarith
    have hψA_z : attTrackPsi p κ_A K (Q t) (ω t) = 0 := by
      by_contra hne
      have := mul_pos (by positivity : (0 : ℝ) < 1 / 2) (dotProduct_pos_of_posDef hJ hne)
      linarith
    have hω_z : ω t = 0 := by rwa [attTrackPsi_of_morseGradVec_eq_zero p κ_A hsQ_vec] at hψA_z
    have hQC := (morseGradVec_eq_zero_iff_mem_morseCriticalSet
      (hK.pos 2) hK.2.1 hK.2.2 ((HasAttitudeAdrcErrorOdeAt_def ..).1 (hode t ht)).1).1 hsQ_vec
    obtain ⟨hpsi0, hJtau0⟩ := Prod.mk.inj
      (((isPosDefOn_diffLyapunov hp₁ hk_a3 hP_a).eq_zero_iff
        (z := (attEsoPsi p κ_a K (E_R t) (e_Ω t), P.inertia⁻¹ *ᵥ e_τ t)) (mem_univ _)).1 hV0_z)
    have heso_mem := (attEsoEquilibriumSet_characterization hk_a3 hK hJ
      ((HasAttitudeEsoErrorOdeAt_def ..).1 (heso t ht)).1).1
      ⟨hsER_vec, (diffZeta_eq_zero_iff hk_a3).2 ⟨hpsi0, hJtau0⟩⟩
    exact mem_attAdrcEquilibriumSet_iff.2 ⟨hQC, hω_z, hψAI_z,
      (mem_attEsoEquilibriumSet_iff.1 heso_mem)⟩
  · obtain ⟨hQC, hω0, hψAI0, hERC, heΩ0, _⟩ := mem_attAdrcEquilibriumSet_iff.1 hmem
    have hsQ := (morseGradVec_eq_zero_iff_mem_morseCriticalSet
      (hK.pos 2) hK.2.1 hK.2.2 ((HasAttitudeAdrcErrorOdeAt_def ..).1 (hode t ht)).1).2 hQC
    have hsER := (morseGradVec_eq_zero_iff_mem_morseCriticalSet
      (hK.pos 2) hK.2.1 hK.2.2 ((HasAttitudeEsoErrorOdeAt_def ..).1 (heso t ht)).1).2 hERC
    exact hzero_if ⟨hsQ, hω0, hψAI0, hsER, heΩ0⟩

end AttitudeAdrcDissipation

end Papers.arxiv_2306_08090
