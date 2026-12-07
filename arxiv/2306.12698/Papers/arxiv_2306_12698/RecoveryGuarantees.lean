module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Leblanc, Mathias Hofer, Siddharth
   Sivankutty, Hervé Rigneault, Laurent Jacques, "Interferometric lensless imaging: rank-one
   projections of image frequencies with speckle illuminations", arXiv:2306.12698 (v3),
   https://arxiv.org/abs/2306.12698v3, DOI: https://doi.org/10.1109/TCI.2024.3359178. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12698.ILENetAndRIPL2L1

/-!
# Combined Instance-Optimal Recovery Guarantees and Joint Non-Vacuity

This module establishes the combined Section IV-D instance-optimal $\mathrm{BPDN}_{\ell_1}$
recovery guarantees (combining Proposition 1 and Proposition 2) and joint intended-domain
non-vacuity theorems for interferometric lensless imaging under standard Lean axioms:

1. **Combined instance-optimal $\mathrm{BPDN}_{\ell_1}$ recovery**:
   `ile_combined_bpdn_recovery` (deterministic bound combining Propositions 1 and 2) and
   `measureReal_ile_bpdn_recovery_gt` (end-to-end high-probability sparse recovery from
   empirically centered continuous SROP observations via `debiasedILESensingObs`).
2. **Joint intended-domain non-vacuity**:
   `exists_planarThreeCore_joint_ile_rip_and_recovery` (concrete 3-core planar MCF arrangement,
   2-D trigonometric interpolation `trigInterp2D 1 3`, and 4-phase SLM sketch `slmSketch 3 M`
   simultaneously realizing `HasRIPL2L1` and exact noiseless 1-sparse recovery with probability
   $> 1 / 2$) and `exists_combined_bpdn_joint_nonvacuity` (simultaneous realization of all
   Proposition 2 and Section IV-D recovery hypotheses for every sparsity $K \ge 1$).

## Main declarations

- `Papers.arxiv_2306_12698.ile_combined_bpdn_recovery`
- `Papers.arxiv_2306_12698.measureReal_ile_bpdn_recovery_gt`
- `Papers.arxiv_2306_12698.exists_planarThreeCore_joint_ile_rip_and_recovery`
- `Papers.arxiv_2306_12698.exists_combined_bpdn_joint_nonvacuity`

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2306.12698v3`):
- Section IV-D (`paper.tex:731-771`): combined Proposition 1 and
  Proposition 2 recovery analysis and constant bounds for $C_0$, $D_0$, and $1 / \sqrt{K'}$.
-/

public section

namespace Papers.arxiv_2306_12698

open PaperLib MeasureTheory ProbabilityTheory Complex Matrix Filter Set
open scoped BigOperators ENNReal NNReal

section CombinedRecoveryAndNonVacuity

private lemma ile_combined_bpdn_consts {M N₁ K K' : ℕ}
    (hM : 0 < M) (hN₁ : 0 < N₁) {L : ℝ} (hL : 0 < L)
    {V₀ : Finset (Fin N₁ × Fin N₁)} (hV₀ : 0 < V₀.card) {κ : ℝ} (hκ : 1 ≤ κ) (hK'_pos : 0 < K')
    (hKK' : 1024 * (K : ℝ) / cAlpha κ ^ 2 < (K' : ℝ)) {M_K' m_KK' : ℝ} (hM_K'_pos : 0 < M_K')
    (hm_lo : (shannonScale L (N₁ * N₁) * cAlpha κ / (3 * Real.sqrt 2)) *
      (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ)) < m_KK')
    (hM_hi : M_K' < (8 * shannonScale L (N₁ * N₁) / 3) *
      (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ))) :
    8 * (M_K' / m_KK') ^ 2 < 1024 / cAlpha κ ^ 2 ∧
    (0 < K → (Real.sqrt K')⁻¹ < cAlpha κ / (32 * Real.sqrt K)) ∧
    ∃ C₀ D₀ : ℝ, 0 < C₀ ∧ C₀ < 16 * (Real.sqrt 2 + 2) / cAlpha κ ∧ 0 < D₀ ∧
      D₀ ≤ (64 / ((4 - Real.sqrt 2) * cAlpha κ)) *
        (Real.sqrt (N₁ * N₁ : ℝ) / (shannonScale L (N₁ * N₁) * Real.sqrt (V₀.card : ℝ))) ∧
      D₀ ≤ (64 / ((4 - Real.sqrt 2) * cAlpha κ)) *
        ((N₁ * N₁ : ℝ) / (L ^ 2 * Real.sqrt (V₀.card : ℝ))) ∧
      ∀ (B : (Fin N₁ × Fin N₁ → ℝ) →ₗ[ℝ] (Fin M → ℝ)) (m_K' M_KK' : ℝ),
        HasRIPL2L1 B K' m_K' M_K' → HasRIPL2L1 B (K + K') m_KK' M_KK' →
        (∀ (f f_tilde : Fin N₁ × Fin N₁ → ℝ) (y_c n_c : Fin M → ℝ) (ε : ℝ),
          y_c = B f + n_c → Matrix.vecL1Norm n_c ≤ ε → IsBPDNL1Solution B y_c ε f_tilde →
          Matrix.vecL2Norm (f - f_tilde) ≤
            C₀ * (Matrix.vecL1Norm (f - Matrix.bestSparseApprox K f) / Real.sqrt K') +
              D₀ * (ε / (M : ℝ))) ∧
        (∀ f f_tilde : Fin N₁ × Fin N₁ → ℝ, Matrix.IsSparseVec K f →
          (IsBPDNL1Solution B (B f) 0 f_tilde ∨
            IsConstrainedLassoSolution B (B f) (Matrix.vecL1Norm f) f_tilde) → f_tilde = f) := by
  let ϖ : ℝ := shannonScale L (N₁ * N₁)
  let S : ℝ := ϖ * (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ))
  have hc_pos := cAlpha_pos (zero_lt_one.trans_le hκ); have hc_lt1 := cAlpha_lt_one hκ
  have hsq2_pos := Real.sqrt_pos.mpr zero_lt_two
  have hsq2_lt : Real.sqrt 2 < 3 / 2 :=
    (sq_lt_sq₀ (Real.sqrt_nonneg 2) (by norm_num)).mp (by rw [Real.sq_sqrt zero_le_two]; norm_num)
  have hN_rpos : (0 : ℝ) < N₁ * N₁ := mul_pos (Nat.cast_pos.mpr hN₁) (Nat.cast_pos.mpr hN₁)
  have hV₀_rpos : (0 : ℝ) < V₀.card := Nat.cast_pos.mpr hV₀
  have hϖ_pos : 0 < ϖ := shannonScale_pos hL.ne' (Nat.mul_pos hN₁ hN₁)
  have hS_pos : 0 < S := scaleFactor_pos hN₁ hL hV₀
  have hm_S : (cAlpha κ / (3 * Real.sqrt 2)) * S < m_KK' := hm_lo.trans_eq' (by dsimp [S]; ring)
  have hM_S : M_K' < (8 / 3) * S := hM_hi.trans_eq (by dsimp [S]; ring)
  have hm_pos : 0 < m_KK' := lt_trans (by positivity) hm_S
  have hratio : M_K' / m_KK' < 8 * Real.sqrt 2 / cAlpha κ := by
    rw [div_lt_div_iff₀ hm_pos hc_pos]
    have := mul_lt_mul_of_pos_right hM_S hc_pos
    have := mul_lt_mul_of_pos_left hm_S (by positivity : 0 < 8 * Real.sqrt 2)
    have : ((8 / 3) * S) * cAlpha κ = (8 * Real.sqrt 2) * ((cAlpha κ / (3 * Real.sqrt 2)) * S) := by
      field_simp [hsq2_pos.ne']
    linarith
  have hclaim1 : 8 * (M_K' / m_KK') ^ 2 < 1024 / cAlpha κ ^ 2 := by
    have hsq := (sq_lt_sq₀ (by positivity) (by positivity)).mpr hratio
    have hrhs : 8 * (8 * Real.sqrt 2 / cAlpha κ) ^ 2 = 1024 / cAlpha κ ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring
    linarith
  have hK'_rpos : 0 < Real.sqrt K' := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK'_pos)
  have hclaim2 (hK : 0 < K) : (Real.sqrt K')⁻¹ < cAlpha κ / (32 * Real.sqrt K) := by
    have hK_rpos := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK)
    rw [inv_eq_one_div, div_lt_div_iff₀ hK'_rpos (by positivity), one_mul, ← div_lt_iff₀' hc_pos]
    refine (sq_lt_sq₀ (by positivity) hK'_rpos.le).mp ?_
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K), Real.sq_sqrt (Nat.cast_nonneg K')]
    linarith [show (32 : ℝ) ^ 2 * (K : ℝ) / cAlpha κ ^ 2 = 1024 * (K : ℝ) / cAlpha κ ^ 2 by ring]
  have hr_le : Real.sqrt K / Real.sqrt K' ≤ cAlpha κ / 32 := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp only [Nat.cast_zero, Real.sqrt_zero, zero_div]; positivity
    · have hK_rpos := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK)
      have := mul_lt_mul_of_pos_left (hclaim2 hK) hK_rpos
      have : Real.sqrt K * (cAlpha κ / (32 * Real.sqrt K)) = cAlpha κ / 32 := by
        field_simp [hK_rpos.ne']
      linarith [div_eq_mul_inv (Real.sqrt K) (Real.sqrt K')]
  have h2K_lt_K' : 2 * K < K' := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · omega
    · have hKp : (0 : ℝ) < K := Nat.cast_pos.mpr hK
      have hc2_lt1 : cAlpha κ ^ 2 < 1 := by nlinarith
      have : 1024 * (K : ℝ) < 1024 * (K : ℝ) / cAlpha κ ^ 2 :=
        (lt_div_iff₀ (by positivity)).mpr (by nlinarith)
      exact_mod_cast (by linarith : (2 * K : ℝ) < (K' : ℝ))
  have h4msq2_pos : 0 < 4 - Real.sqrt 2 := by linarith
  let γ' : ℝ := ((4 - Real.sqrt 2) / 4) * m_KK'; have hγ'_pos : 0 < γ' := by dsimp [γ']; positivity
  have hMr_le : M_K' * (Real.sqrt K / Real.sqrt K') ≤ (Real.sqrt 2 / 4) * m_KK' := by
    have := mul_le_mul_of_nonneg_left hr_le hM_K'_pos.le
    have := mul_le_mul_of_nonneg_right ((div_le_iff₀ hm_pos).mp hratio.le)
      (by positivity : 0 ≤ cAlpha κ / 32)
    have : ((8 * Real.sqrt 2 / cAlpha κ) * m_KK') * (cAlpha κ / 32) =
        (Real.sqrt 2 / 4) * m_KK' := by field_simp [hc_pos.ne']; norm_num
    linarith
  have hγ'_le : γ' ≤ m_KK' - M_K' * (Real.sqrt K / Real.sqrt K') := by dsimp [γ']; linarith
  let D₀ : ℝ := 2 * (1 + Real.sqrt K / Real.sqrt K') / γ'; let C₀ : ℝ := D₀ * M_K' + 2
  have hD₀_pos : 0 < D₀ := by dsimp [D₀]; positivity
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  have hD₀_m : D₀ ≤ (33 / 4) / ((4 - Real.sqrt 2) * m_KK') :=
    (div_le_div_of_nonneg_right (by linarith : 2 * (1 + Real.sqrt K / Real.sqrt K') ≤ 33 / 16)
      hγ'_pos.le).trans_eq (by dsimp [D₀, γ']; field_simp [h4msq2_pos.ne', hm_pos.ne']; ring)
  have hD₀_S : D₀ ≤ (64 / ((4 - Real.sqrt 2) * cAlpha κ)) * S⁻¹ := by
    have h1 : (33 / 4) / ((4 - Real.sqrt 2) * m_KK') ≤
        (33 / 4) / ((4 - Real.sqrt 2) * ((cAlpha κ / (3 * Real.sqrt 2)) * S)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_lt_mul_of_pos_left hm_S h4msq2_pos).le
    have h2 : (33 / 4) / ((4 - Real.sqrt 2) * ((cAlpha κ / (3 * Real.sqrt 2)) * S)) =
        ((99 * Real.sqrt 2 / 4) / ((4 - Real.sqrt 2) * cAlpha κ)) * S⁻¹ := by
      field_simp [h4msq2_pos.ne', hc_pos.ne', hsq2_pos.ne', hS_pos.ne']; ring
    have h3 : ((99 * Real.sqrt 2 / 4) / ((4 - Real.sqrt 2) * cAlpha κ)) * S⁻¹ ≤
        (64 / ((4 - Real.sqrt 2) * cAlpha κ)) * S⁻¹ :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith) (by positivity)) (inv_nonneg.mpr hS_pos.le)
    exact (hD₀_m.trans h1).trans (h2.trans_le h3)
  have hS_inv1 : S⁻¹ = Real.sqrt (N₁ * N₁ : ℝ) / (ϖ * Real.sqrt (V₀.card : ℝ)) := by
    dsimp [S]
    field_simp [hϖ_pos.ne', (Real.sqrt_pos.mpr hV₀_rpos).ne', (Real.sqrt_pos.mpr hN_rpos).ne']
  have hS_inv2 : S⁻¹ = (N₁ * N₁ : ℝ) / (L ^ 2 * Real.sqrt (V₀.card : ℝ)) := by
    have hϖ_eq : ϖ = L ^ 2 / Real.sqrt (N₁ * N₁ : ℝ) := by
      dsimp [ϖ]; rw [shannonScale_def, Nat.cast_mul]
    rw [hS_inv1, hϖ_eq]
    field_simp [hL.ne', (Real.sqrt_pos.mpr hV₀_rpos).ne', (Real.sqrt_pos.mpr hN_rpos).ne']
    rw [Real.sq_sqrt (by positivity)]
  have hC₀_lt : C₀ < 16 * (Real.sqrt 2 + 2) / cAlpha κ := by
    have hcoeff : (33 / 4) / (4 - Real.sqrt 2) < 33 / 10 :=
      (div_lt_iff₀ h4msq2_pos).mpr (by linarith)
    have hDM : D₀ * M_K' < (132 / 5) * Real.sqrt 2 / cAlpha κ := calc
      D₀ * M_K' ≤ ((33 / 4) / ((4 - Real.sqrt 2) * m_KK')) * M_K' :=
          mul_le_mul_of_nonneg_right hD₀_m hM_K'_pos.le
      _ = ((33 / 4) / (4 - Real.sqrt 2)) * (M_K' / m_KK') := by
          field_simp [h4msq2_pos.ne', hm_pos.ne']
      _ < (33 / 10) * (8 * Real.sqrt 2 / cAlpha κ) :=
          mul_lt_mul'' hcoeff hratio (by positivity) (by positivity)
      _ = (132 / 5) * Real.sqrt 2 / cAlpha κ := by ring
    have : (2 : ℝ) < 2 / cAlpha κ := (lt_div_iff₀ hc_pos).mpr (by linarith)
    have : ((132 / 5) * Real.sqrt 2 + 2) / cAlpha κ < 16 * (Real.sqrt 2 + 2) / cAlpha κ :=
      div_lt_div_of_pos_right (by linarith) hc_pos
    dsimp [C₀]; linarith [show (132 / 5) * Real.sqrt 2 / cAlpha κ + 2 / cAlpha κ =
      ((132 / 5) * Real.sqrt 2 + 2) / cAlpha κ by ring]
  refine ⟨hclaim1, hclaim2, C₀, D₀, hC₀_pos, hC₀_lt, hD₀_pos, hS_inv1 ▸ hD₀_S, hS_inv2 ▸ hD₀_S,
    fun B m_K' M_KK' hRIP_K' hRIP_KK' ↦ ?_⟩
  have hbpdn (f f_tilde : Fin N₁ × Fin N₁ → ℝ) (y_c n_c : Fin M → ℝ) (ε : ℝ)
      (hy_c : y_c = B f + n_c) (hn_c : Matrix.vecL1Norm n_c ≤ ε)
      (hsol : IsBPDNL1Solution B y_c ε f_tilde) : Matrix.vecL2Norm (f - f_tilde) ≤
        C₀ * (Matrix.vecL1Norm (f - Matrix.bestSparseApprox K f) / Real.sqrt K') +
          D₀ * (ε / (M : ℝ)) :=
    vecL2Norm_sub_le_of_isBPDNL1Solution_master hM hK'_pos hRIP_K' hRIP_KK' hγ'_pos hγ'_le
      hy_c hn_c hsol
  refine ⟨hbpdn, fun f f_tilde hf_sp hopt ↦ ?_⟩
  rcases hopt with hsol0 | hlasso
  · have hb0 := hbpdn f f_tilde (B f) 0 0 (by simp) (by simp) hsol0
    have happrox0 : Matrix.vecL1Norm (f - Matrix.bestSparseApprox K f) = 0 :=
      le_antisymm (by simpa using Matrix.vecL1Norm_sub_bestSparseApprox_le_of_isSparseVec f hf_sp)
        (Matrix.vecL1Norm_nonneg _)
    rw [happrox0, zero_div, mul_zero, zero_div, mul_zero, add_zero] at hb0
    exact (sub_eq_zero.mp (Matrix.vecL2Norm_eq_zero_iff.mp
      (le_antisymm hb0 (Matrix.vecL2Norm_nonneg _)))).symm
  · have hsq2_inv : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
      field_simp [hsq2_pos.ne']; exact (Real.sq_sqrt zero_le_two).symm
    exact hlasso.eq_of_isSparseVec (γ := (Real.sqrt 2 / 4) * m_KK') hM h2K_lt_K'
      hRIP_K' hRIP_KK' (by positivity) (by rw [hsq2_inv]; linarith [hMr_le]) hf_sp

/-- **Deterministic Combined Proposition 1 + Proposition 2 Instance-Optimal Bound**:
when $\mathcal{B}$ satisfies `HasRIPL2L1` at $K'$ and $K + K'$ with Proposition 2's bounds and
$K' > 1024 K / c_\alpha(\kappa)^2$, we have $8(\mathsf{M}_{K'} / \mathsf{m}_{K+K'})^2 <
1024 / c_\alpha(\kappa)^2$, $1 / \sqrt{K'} < c_\alpha(\kappa) / (32 \sqrt{K})$ ($K > 0$), and
instance-optimal $\mathrm{BPDN}_{\ell_1}$ recovery with $C_0 < 16(\sqrt{2} + 2) / c_\alpha(\kappa)$
and $D_0 = \mathcal{O}(\sqrt{N} / (\varpi \sqrt{|V_0|})) = \mathcal{O}(N / (L^2 \sqrt{|V_0|}))$,
plus exact noiseless $K$-sparse recovery under both $\mathrm{BPDN}_{\ell_1}$ and constrained Lasso.
-/
theorem ile_combined_bpdn_recovery {M N₁ K K' : ℕ}
    (hM : 0 < M) (hN₁ : 0 < N₁) {L : ℝ} (hL : 0 < L)
    {V₀ : Finset (Fin N₁ × Fin N₁)} (hV₀ : 0 < V₀.card)
    {κ : ℝ} (hκ : 1 ≤ κ) (hK'_pos : 0 < K')
    (hKK' : 1024 * (K : ℝ) / cAlpha κ ^ 2 < (K' : ℝ))
    {B : (Fin N₁ × Fin N₁ → ℝ) →ₗ[ℝ] (Fin M → ℝ)} {m_K' M_K' m_KK' M_KK' : ℝ}
    (hRIP_K' : HasRIPL2L1 B K' m_K' M_K') (hRIP_KK' : HasRIPL2L1 B (K + K') m_KK' M_KK')
    (hm_lo : (shannonScale L (N₁ * N₁) * cAlpha κ / (3 * Real.sqrt 2)) *
      (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ)) < m_KK')
    (hM_hi : M_K' < (8 * shannonScale L (N₁ * N₁) / 3) *
      (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ))) :
    8 * (M_K' / m_KK') ^ 2 < 1024 / cAlpha κ ^ 2 ∧
    (0 < K → (Real.sqrt K')⁻¹ < cAlpha κ / (32 * Real.sqrt K)) ∧
    ∃ C₀ D₀ : ℝ,
      0 < C₀ ∧ C₀ < 16 * (Real.sqrt 2 + 2) / cAlpha κ ∧
      0 < D₀ ∧
      D₀ ≤ (64 / ((4 - Real.sqrt 2) * cAlpha κ)) *
        (Real.sqrt (N₁ * N₁ : ℝ) /
          (shannonScale L (N₁ * N₁) * Real.sqrt (V₀.card : ℝ))) ∧
      D₀ ≤ (64 / ((4 - Real.sqrt 2) * cAlpha κ)) *
        ((N₁ * N₁ : ℝ) / (L ^ 2 * Real.sqrt (V₀.card : ℝ))) ∧
      (∀ (f f_tilde : Fin N₁ × Fin N₁ → ℝ) (y_c n_c : Fin M → ℝ) (ε : ℝ),
        y_c = B f + n_c → Matrix.vecL1Norm n_c ≤ ε → IsBPDNL1Solution B y_c ε f_tilde →
        Matrix.vecL2Norm (f - f_tilde) ≤
          C₀ * (Matrix.vecL1Norm (f - Matrix.bestSparseApprox K f) / Real.sqrt K') +
            D₀ * (ε / (M : ℝ))) ∧
      (∀ f f_tilde : Fin N₁ × Fin N₁ → ℝ, Matrix.IsSparseVec K f →
        (IsBPDNL1Solution B (B f) 0 f_tilde ∨
          IsConstrainedLassoSolution B (B f) (Matrix.vecL1Norm f) f_tilde) →
        f_tilde = f) := by
  obtain ⟨hc1, hc2, C₀, D₀, hC₀_pos, hC₀_lt, hD₀_pos, hD1, hD2, hall⟩ :=
    ile_combined_bpdn_consts hM hN₁ hL hV₀ hκ hK'_pos hKK' hRIP_K'.M_pos hm_lo hM_hi
  exact ⟨hc1, hc2, C₀, D₀, hC₀_pos, hC₀_lt, hD₀_pos, hD1, hD2, hall B m_K' M_KK' hRIP_K' hRIP_KK'⟩

/-- **End-to-End High-Probability Instance-Optimal $\mathrm{BPDN}_{\ell_1}$ Recovery**:
under visibility $\mathrm{RIP}_{\ell_2/\ell_2}(\Sigma_{K+K'}, 1/2)$,
$K' > 1024 K / c_\alpha(\kappa)^2$, and
$M \ge C(\kappa) (K + K') \ln(12 e N_1^2 / (K + K'))$, with probability strictly exceeding
$1 - C(\kappa) \exp(-c(\kappa) M)$, `ileOp` satisfies `HasRIPL2L1` at both $K'$ and $K + K'$
and achieves instance-optimal noisy $\mathrm{BPDN}_{\ell_1}$ recovery plus exact noiseless
$K$-sparse recovery via $\mathrm{BPDN}_{\ell_1}$ and constrained Lasso. -/
theorem measureReal_ile_bpdn_recovery_gt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q M N₁ K K' : ℕ}
    (hM_pos : 0 < M) (hN₁ : 0 < N₁) {L : ℝ} (hL : 0 < L)
    {lBar : Fin Q → Fin Q → Fin N₁ × Fin N₁}
    (hvis : HasDistinctOnGridVisibilities (⟨0, hN₁⟩, ⟨0, hN₁⟩) lBar)
    (hcs : IsConjSymmVisMap (dftConjIdx2D N₁) lBar) (hK'_pos : 0 < K')
    {κ : ℝ} (hκ : 1 ≤ κ)
    (hKK' : 1024 * (K : ℝ) / cAlpha κ ^ 2 < (K' : ℝ))
    (hrip : HasVisibilityRIP (dftMatrix2D N₁) (offDiagVisIndexSet lBar) (K + K') (1 / 2))
    {α : Fin M → Fin Q → Ω → ℂ} (hα : IsUnitModulusSketchDist P α)
    (hpsi2 : ∀ m q, psi2ENorm (α m q) P ≤ ENNReal.ofReal κ)
    (hM : ileRipSampleConst κ * ((K + K' : ℕ) : ℝ) *
      Real.log (12 * Real.exp 1 * (N₁ * N₁ : ℝ) / ((K + K' : ℕ) : ℝ)) ≤ (M : ℝ)) :
    let ϖ := shannonScale L (N₁ * N₁)
    let V₀ := offDiagVisIndexSet lBar
    ∃ m_rip M_rip C₀ D₀ : ℝ,
      (ϖ * cAlpha κ / (3 * Real.sqrt 2)) *
          (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ)) < m_rip ∧
      M_rip < (8 * ϖ / 3) * (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ)) ∧
      0 < C₀ ∧ C₀ < 16 * (Real.sqrt 2 + 2) / cAlpha κ ∧
      0 < D₀ ∧
      D₀ ≤ (64 / ((4 - Real.sqrt 2) * cAlpha κ)) *
        ((N₁ * N₁ : ℝ) / (L ^ 2 * Real.sqrt (V₀.card : ℝ))) ∧
      1 - ileRipSampleConst κ * Real.exp (-ileRipProbConst κ * (M : ℝ)) <
        P.real {ω |
          let B := ileOp ϖ (⟨0, hN₁⟩, ⟨0, hN₁⟩) lBar (dftMatrix2D N₁) (fun m q ↦ α m q ω)
          HasRIPL2L1 B K' m_rip M_rip ∧ HasRIPL2L1 B (K + K') m_rip M_rip ∧
          (∀ (f f_tilde : Fin N₁ × Fin N₁ → ℝ) (n : Fin M → ℝ) (ε : ℝ),
            Matrix.vecL1Norm (centerVec n) ≤ ε →
            IsBPDNL1Solution B
              (debiasedILESensingObs ϖ (⟨0, hN₁⟩, ⟨0, hN₁⟩) lBar (dftMatrix2D N₁)
                (fun m q ↦ α m q ω) f n) ε f_tilde →
            Matrix.vecL2Norm (f - f_tilde) ≤
              C₀ * (Matrix.vecL1Norm (f - Matrix.bestSparseApprox K f) / Real.sqrt K') +
                D₀ * (ε / (M : ℝ))) ∧
          (∀ f f_tilde : Fin N₁ × Fin N₁ → ℝ, Matrix.IsSparseVec K f →
            (IsBPDNL1Solution B (B f) 0 f_tilde ∨
              IsConstrainedLassoSolution B (B f) (Matrix.vecL1Norm f) f_tilde) →
            f_tilde = f)} := by
  let ϖ : ℝ := shannonScale L (N₁ * N₁)
  let V₀ : Finset (Fin N₁ × Fin N₁) := offDiagVisIndexSet lBar
  let S : ℝ := ϖ * (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ))
  have hKK'_pos : 0 < K + K' := by omega
  have : Nonempty (Fin N₁ × Fin N₁) := ⟨(⟨0, hN₁⟩, ⟨0, hN₁⟩)⟩
  have hV₀_pos : 0 < V₀.card := hrip.card_pos hKK'_pos (by norm_num)
  have hS_pos : 0 < S := scaleFactor_pos hN₁ hL hV₀_pos
  let m_rip : ℝ := ileRipLowerFactor κ * S; let M_rip : ℝ := ileRipUpperFactor κ * S
  have hm_lo := lowerFactor_mul_scale_gt hκ hS_pos; have hM_hi := upperFactor_mul_scale_lt hκ hS_pos
  have hM_rip_pos : 0 < M_rip :=
    mul_pos ((ileRipLowerFactor_pos hκ).trans (ileRipLowerFactor_lt_ileRipUpperFactor hκ)) hS_pos
  obtain ⟨-, -, C₀, D₀, hC₀_pos, hC₀_lt, hD₀_pos, -, hD2, hall⟩ :=
    ile_combined_bpdn_consts hM_pos hN₁ hL hV₀_pos hκ hK'_pos hKK' hM_rip_pos hm_lo hM_hi
  have hbad := measureReal_not_hasRIPL2L1_ileOp_explicit_lt hM_pos hN₁ hL hvis hcs hKK'_pos
    hrip hα hκ hpsi2 hM
  refine ⟨m_rip, M_rip, C₀, D₀, hm_lo, hM_hi, hC₀_pos, hC₀_lt, hD₀_pos, hD2, ?_⟩
  let E_rip : Set Ω := {ω | HasRIPL2L1
    (ileOp ϖ (⟨0, hN₁⟩, ⟨0, hN₁⟩) lBar (dftMatrix2D N₁) (fun m q ↦ α m q ω)) (K + K') m_rip M_rip}
  have hsub : E_rip ⊆ {ω |
      let B := ileOp ϖ (⟨0, hN₁⟩, ⟨0, hN₁⟩) lBar (dftMatrix2D N₁) (fun m q ↦ α m q ω)
      HasRIPL2L1 B K' m_rip M_rip ∧ HasRIPL2L1 B (K + K') m_rip M_rip ∧
      (∀ (f f_tilde : Fin N₁ × Fin N₁ → ℝ) (n : Fin M → ℝ) (ε : ℝ),
        Matrix.vecL1Norm (centerVec n) ≤ ε →
        IsBPDNL1Solution B
          (debiasedILESensingObs ϖ (⟨0, hN₁⟩, ⟨0, hN₁⟩) lBar (dftMatrix2D N₁)
            (fun m q ↦ α m q ω) f n) ε f_tilde →
        Matrix.vecL2Norm (f - f_tilde) ≤
          C₀ * (Matrix.vecL1Norm (f - Matrix.bestSparseApprox K f) / Real.sqrt K') +
            D₀ * (ε / (M : ℝ))) ∧
      (∀ f f_tilde : Fin N₁ × Fin N₁ → ℝ, Matrix.IsSparseVec K f →
        (IsBPDNL1Solution B (B f) 0 f_tilde ∨
          IsConstrainedLassoSolution B (B f) (Matrix.vecL1Norm f) f_tilde) →
        f_tilde = f)} := fun ω hω ↦ by
    have hK' : HasRIPL2L1 _ K' m_rip M_rip := hω.mono (Nat.le_add_left K' K)
    obtain ⟨hbpdn, hexact⟩ := hall _ m_rip M_rip hK' hω
    exact ⟨hK', hω, fun f f_tilde n ε hn hsol ↦
      hbpdn f f_tilde _ (centerVec n) ε (debiasedILESensingObs_def ..) hn hsol, hexact⟩
  change P.real E_ripᶜ < ileRipSampleConst κ * Real.exp (-ileRipProbConst κ * (M : ℝ)) at hbad
  have hle := measureReal_mono hsub (measure_ne_top P _)
  linarith [one_sub_measureReal_compl_le P E_rip]

private lemma exists_nat_ge_and_mul_exp_neg_lt (B : ℝ) {C c δ : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ B ≤ (M : ℝ) ∧ C * Real.exp (-c * (M : ℝ)) < δ := by
  let R : ℝ := max 1 (max B ((Real.log (C / δ) + 1) / c))
  refine ⟨Nat.ceil R, Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _)),
    ((le_max_left B _).trans (le_max_right 1 _)).trans (Nat.le_ceil R), ?_⟩
  have hR_le : (Real.log (C / δ) + 1) / c ≤ (Nat.ceil R : ℝ) :=
    ((le_max_right B _).trans (le_max_right 1 _)).trans (Nat.le_ceil R)
  have hlog : Real.log (C / δ) = -Real.log (δ / C) := by rw [← Real.log_inv, inv_div]
  have hexp_lt : Real.exp (-c * (Nat.ceil R : ℝ)) < δ / C :=
    (Real.exp_lt_exp.mpr (by linarith [(div_le_iff₀ hc).mp hR_le])).trans_eq
      (Real.exp_log (div_pos hδ hC))
  exact (mul_lt_mul_of_pos_left hexp_lt hC).trans_eq (mul_div_cancel₀ δ hC.ne')

private noncomputable def hollowHerm3 (x : Fin 6 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![![0, (x 0 : ℂ) + Complex.I * (x 1 : ℂ), (x 2 : ℂ) + Complex.I * (x 3 : ℂ)],
    ![(x 0 : ℂ) - Complex.I * (x 1 : ℂ), 0, (x 4 : ℂ) + Complex.I * (x 5 : ℂ)],
    ![(x 2 : ℂ) - Complex.I * (x 3 : ℂ), (x 4 : ℂ) - Complex.I * (x 5 : ℂ), 0]]

private lemma complex_add_I_mul_ofReal (z : ℂ) :
    (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
  apply Complex.ext <;> simp

private lemma complex_sub_I_mul_ofReal (z : ℂ) :
    (z.re : ℂ) - Complex.I * (z.im : ℂ) = star z := by
  apply Complex.ext <;> simp

private lemma hollowHerm3_zero : hollowHerm3 0 = 0 := by
  ext j k; fin_cases j <;> fin_cases k <;> simp [hollowHerm3]

private lemma isHermitian_hollowHerm3 (x : Fin 6 → ℝ) : (hollowHerm3 x).IsHermitian := by
  ext j k; rw [Matrix.conjTranspose_apply]
  fin_cases j <;> fin_cases k <;> simp [hollowHerm3, Complex.ext_iff]

private lemma isHollow_hollowHerm3 (x : Fin 6 → ℝ) : IsHollow (hollowHerm3 x) :=
  isHollow_iff.mpr fun q ↦ by fin_cases q <;> rfl

private lemma hollowHerm3_add (x y : Fin 6 → ℝ) :
    hollowHerm3 (x + y) = hollowHerm3 x + hollowHerm3 y := by
  ext j k; rw [Matrix.add_apply]
  fin_cases j <;> fin_cases k <;>
    simp [hollowHerm3, Complex.ext_iff, add_assoc, add_left_comm, add_comm]

private lemma hollowHerm3_smul (c : ℝ) (x : Fin 6 → ℝ) :
    hollowHerm3 (c • x) = (c : ℂ) • hollowHerm3 x := by
  ext j k; rw [Matrix.smul_apply, smul_eq_mul]
  fin_cases j <;> fin_cases k <;> simp [hollowHerm3, mul_add, mul_sub, mul_left_comm]

private lemma frobNorm_hollowHerm3 (x : Fin 6 → ℝ) :
    frobNorm (hollowHerm3 x) = Real.sqrt 2 * Matrix.vecL2Norm x := by
  refine (sq_eq_sq₀ (frobNorm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
    (Matrix.vecL2Norm_nonneg _))).mp ?_
  rw [sq_frobNorm, mul_pow, Real.sq_sqrt zero_le_two, Matrix.sq_vecL2Norm, Matrix.vecL2NormSq_def]
  simp_rw [← Complex.normSq_eq_norm_sq]
  simp [Fin.sum_univ_succ, hollowHerm3, Complex.normSq_apply]; ring

private lemma hollowPart_eq_hollowHerm3 {J : Matrix (Fin 3) (Fin 3) ℂ} (hJ : J.IsHermitian) :
    ∃ x : Fin 6 → ℝ, hollowPart J = hollowHerm3 x := by
  refine ⟨![(J 0 1).re, (J 0 1).im, (J 0 2).re, (J 0 2).im, (J 1 2).re, (J 1 2).im], ?_⟩
  ext j k
  fin_cases j <;> fin_cases k
  · exact hollowPart_apply_self J 0
  · exact (hollowPart_apply_of_ne J (by decide)).trans (complex_add_I_mul_ofReal (J 0 1)).symm
  · exact (hollowPart_apply_of_ne J (by decide)).trans (complex_add_I_mul_ofReal (J 0 2)).symm
  · exact ((hollowPart_apply_of_ne J (by decide)).trans
      (hJ.apply 1 0).symm).trans (complex_sub_I_mul_ofReal (J 0 1)).symm
  · exact hollowPart_apply_self J 1
  · exact (hollowPart_apply_of_ne J (by decide)).trans (complex_add_I_mul_ofReal (J 1 2)).symm
  · exact ((hollowPart_apply_of_ne J (by decide)).trans
      (hJ.apply 2 0).symm).trans (complex_sub_I_mul_ofReal (J 0 2)).symm
  · exact ((hollowPart_apply_of_ne J (by decide)).trans
      (hJ.apply 2 1).symm).trans (complex_sub_I_mul_ofReal (J 1 2)).symm
  · exact hollowPart_apply_self J 2

private lemma eq_of_planarThreeCore_offDiag_zero {f f_tilde : Fin 3 × Fin 3 → ℝ}
    (hf : Matrix.IsSparseVec 1 f) (hl1 : Matrix.vecL1Norm f_tilde ≤ Matrix.vecL1Norm f)
    (hu₀ : ∀ l ∈
      offDiagVisIndexSet (visGridIndex hasOnGridDistinctVisibilities_planarThreeCorePos),
      (dftMatrix2D 3 *ᵥ fun i ↦ ((f_tilde - f) i : ℂ)) l = 0) : f_tilde = f := by
  let h3 := hasOnGridDistinctVisibilities_planarThreeCorePos
  set V₀ := offDiagVisIndexSet (visGridIndex h3); let h : Fin 3 × Fin 3 → ℝ := f_tilde - f
  let u : Fin 3 × Fin 3 → ℂ := dftMatrix2D 3 *ᵥ fun i ↦ (h i : ℂ)
  have hentry (l i : Fin 3 × Fin 3) : ‖dftMatrix2D 3 l i‖ = (3 : ℝ)⁻¹ := by
    have h1 (a b : Fin 3) : ‖dftMatrix1D 3 a b‖ = (Real.sqrt 3)⁻¹ := by
      rw [dftMatrix1D_apply, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), show
        -Complex.I * (2 * Real.pi * (a.1 : ℝ) * (b.1 : ℝ) / ((3 : ℕ) : ℝ)) =
          ((-2 * Real.pi * (a.1 : ℝ) * (b.1 : ℝ) / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]; norm_num
    rw [dftMatrix2D_apply, norm_mul, h1, h1, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hu_le (l : Fin 3 × Fin 3) : ‖u l‖ ≤ (3 : ℝ)⁻¹ * Matrix.vecL1Norm h := by
    calc ‖∑ i : Fin 3 × Fin 3, dftMatrix2D 3 l i * (h i : ℂ)‖
        ≤ ∑ i : Fin 3 × Fin 3, ‖dftMatrix2D 3 l i * (h i : ℂ)‖ := norm_sum_le _ _
      _ = ∑ i : Fin 3 × Fin 3, (3 : ℝ)⁻¹ * |h i| := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_mul, hentry l i, Complex.norm_real, Real.norm_eq_abs]
      _ = (3 : ℝ)⁻¹ * Matrix.vecL1Norm h := by rw [← Finset.mul_sum, Matrix.vecL1Norm_def]
  have hinv_u : (dftMatrix2D 3)ᴴ *ᵥ u = fun i ↦ (h i : ℂ) := by
    dsimp [u]; rw [Matrix.mulVec_mulVec, conjTranspose_mul_dftMatrix2D, Matrix.one_mulVec]
  have hcompl : V₀ᶜ.card = 3 := by
    rw [Finset.card_compl, Fintype.card_prod, Fintype.card_fin,
      show V₀.card = 6 by simpa [V₀] using h3.hasDistinctOnGridVisibilities.card_offDiagVisIndexSet]
  have hh_inf (s : Fin 3 × Fin 3) : |h s| ≤ (1 / 3 : ℝ) * Matrix.vecL1Norm h := by
    have hhs : (h s : ℂ) = ∑ l ∈ V₀ᶜ, star (dftMatrix2D 3 l s) * u l := by
      have hvec := (congrFun hinv_u s).symm
      rw [Matrix.mulVec, dotProduct, ← Finset.sum_add_sum_compl V₀] at hvec
      have hzero : ∑ l ∈ V₀, (dftMatrix2D 3)ᴴ s l * u l = 0 := Finset.sum_eq_zero fun l hl ↦ by
        have hul : u l = 0 := hu₀ l hl; rw [hul, mul_zero]
      rw [hzero, zero_add] at hvec; exact hvec
    calc |h s| = ‖(h s : ℂ)‖ := (Complex.norm_real (h s)).symm
      _ ≤ ∑ l ∈ V₀ᶜ, ‖star (dftMatrix2D 3 l s) * u l‖ := hhs ▸ norm_sum_le _ _
      _ ≤ ∑ _l ∈ V₀ᶜ, (3 : ℝ)⁻¹ * ((3 : ℝ)⁻¹ * Matrix.vecL1Norm h) :=
          Finset.sum_le_sum fun l _ ↦ by
            rw [norm_mul, norm_star, hentry l s]
            exact mul_le_mul_of_nonneg_left (hu_le l) (by norm_num)
      _ = (1 / 3 : ℝ) * Matrix.vecL1Norm h := by simp [hcompl]
  rcases hf with ⟨S₀, hS₀_card, hf_out₀⟩
  obtain ⟨S, hS₀S, hS_card⟩ :=
    Finset.exists_superset_card_eq hS₀_card (by simp : 1 ≤ Fintype.card (Fin 3 × Fin 3))
  obtain ⟨s₀, rfl⟩ := Finset.card_eq_one.mp hS_card
  have hf_out (i : Fin 3 × Fin 3) (hi : i ≠ s₀) : f i = 0 :=
    hf_out₀ i fun hi0 ↦ hi (Finset.mem_singleton.mp (hS₀S hi0))
  have hf_l1 : Matrix.vecL1Norm f = |f s₀| := by
    rw [Matrix.vecL1Norm_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ s₀),
      Finset.sum_eq_zero fun i hi ↦ by rw [hf_out i (Finset.ne_of_mem_erase hi), abs_zero],
      add_zero]
  have hft_l1 : Matrix.vecL1Norm f_tilde = |f_tilde s₀| + ∑ i ∈ Finset.univ.erase s₀, |h i| := by
    rw [Matrix.vecL1Norm_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
    refine congrArg (|f_tilde s₀| + ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
    have hfi : f i = 0 := hf_out i (Finset.ne_of_mem_erase hi)
    change |f_tilde i| = |f_tilde i - f i|; rw [hfi, sub_zero]
  have hh_l1 : Matrix.vecL1Norm h = |h s₀| + ∑ i ∈ Finset.univ.erase s₀, |h i| := by
    rw [Matrix.vecL1Norm_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
  have htri_s0 : |f s₀| ≤ |f_tilde s₀| + |h s₀| := by
    rw [show f s₀ = f_tilde s₀ - h s₀ by change f s₀ = f_tilde s₀ - (f_tilde s₀ - f s₀); ring]
    exact abs_sub _ _
  have := hh_inf s₀
  exact sub_eq_zero.mp (Matrix.vecL1Norm_eq_zero_iff.mp
    (le_antisymm (by linarith) (Matrix.vecL1Norm_nonneg h)))

private lemma planarThreeCore_bad6_union_lt {M : ℕ} (hM_pos : 0 < M)
    {G6 : Finset (Fin 6 → ℝ)} (hG6_ne : G6.Nonempty)
    (hG6_unit : ∀ u ∈ G6, Matrix.IsSparseVec 6 u ∧ Matrix.vecL2Norm u = 1)
    {C_all c_all : ℝ} (hC_all_pos : 0 < C_all)
    (hG6_card : (2 * (G6.card : ℝ)) ≤ C_all)
    (hc_all_le : c_all ≤ centeredSropConcConst * min ((cAlpha 1 / 6) ^ 2) (cAlpha 1 / 6))
    (hM_exp : C_all * Real.exp (-c_all * (M : ℝ)) < 1 / 4) :
    let L6 : ℝ := (cAlpha 1 / 2) * Real.sqrt 2
    let U6 : ℝ := (3 / 2) * Real.sqrt 2
    (slmMeasure 3 M).real (⋃ u ∈ G6,
      {ω | ¬ (L6 ≤ (M : ℝ)⁻¹ * Matrix.vecL1Norm
            (centeredSropOp (fun m q ↦ slmSketch 3 M m q ω) (hollowHerm3 u)) ∧
          (M : ℝ)⁻¹ * Matrix.vecL1Norm
            (centeredSropOp (fun m q ↦ slmSketch 3 M m q ω) (hollowHerm3 u)) ≤ U6)}) < 1 / 4 := by
  let t6 : ℝ := cAlpha 1 / 6
  let c_inj : ℝ := centeredSropConcConst * min (t6 ^ 2) t6
  let L6 : ℝ := (cAlpha 1 / 2) * Real.sqrt 2
  let U6 : ℝ := (3 / 2) * Real.sqrt 2
  let Bad6 (u : Fin 6 → ℝ) : Set (slmSampleSpace 3 M) :=
    {ω | ¬ (L6 ≤ (M : ℝ)⁻¹ * Matrix.vecL1Norm
          (centeredSropOp (fun m q ↦ slmSketch 3 M m q ω) (hollowHerm3 u)) ∧
        (M : ℝ)⁻¹ * Matrix.vecL1Norm
          (centeredSropOp (fun m q ↦ slmSketch 3 M m q ω) (hollowHerm3 u)) ≤ U6)}
  have ht6_pos : 0 < t6 := by dsimp [t6]; exact div_pos (cAlpha_pos zero_lt_one) (by norm_num)
  have hslm := isUnitModulusSketchDist_slmSketch 3 M
  have hpt (u : Fin 6 → ℝ) (hu : u ∈ G6) :
      (slmMeasure 3 M).real (Bad6 u) < 2 * Real.exp (-c_inj * (M : ℝ)) := by
    obtain ⟨-, hu_norm⟩ := hG6_unit u hu
    have hfrob : frobNorm (hollowPart (hollowHerm3 u)) = Real.sqrt 2 := by
      rw [(hollowPart_eq_self_iff_isHollow _).mpr (isHollow_hollowHerm3 u),
        frobNorm_hollowHerm3, hu_norm, mul_one]
    have hconc := measureReal_centeredSropOp_l1_notMem_lt_one hM_pos hslm
      (isHermitian_hollowHerm3 u) ht6_pos.le
    have hsub6 : Bad6 u ⊆ {ω | ¬ ((cAlpha 1 - 3 * t6) * frobNorm (hollowPart (hollowHerm3 u)) ≤
          (M : ℝ)⁻¹ * Matrix.vecL1Norm
            (centeredSropOp (fun m q ↦ slmSketch 3 M m q ω) (hollowHerm3 u)) ∧
        (M : ℝ)⁻¹ * Matrix.vecL1Norm
            (centeredSropOp (fun m q ↦ slmSketch 3 M m q ω) (hollowHerm3 u)) ≤
          (1 + 3 * t6) * frobNorm (hollowPart (hollowHerm3 u)))} := by
      intro ω hω ⟨hlo, hhi⟩; apply hω; rw [hfrob] at hlo hhi
      rw [show cAlpha 1 - 3 * t6 = cAlpha 1 / 2 by dsimp [t6]; ring] at hlo
      have h13t : 1 + 3 * t6 ≤ 3 / 2 := by
        dsimp [t6]; linarith [cAlpha_lt_one le_rfl]
      exact ⟨hlo, hhi.trans (mul_le_mul_of_nonneg_right h13t (Real.sqrt_nonneg 2))⟩
    exact (measureReal_mono hsub6).trans_lt
      ((by dsimp [c_inj]; ring :
        -centeredSropConcConst * (M : ℝ) * min (t6 ^ 2) t6 = -c_inj * (M : ℝ)) ▸ hconc)
  calc (slmMeasure 3 M).real (⋃ u ∈ G6, Bad6 u)
      ≤ ∑ u ∈ G6, (slmMeasure 3 M).real (Bad6 u) :=
        measureReal_biUnion_finset_le (slmMeasure 3 M) G6 Bad6
    _ < ∑ _u ∈ G6, 2 * Real.exp (-c_inj * (M : ℝ)) := Finset.sum_lt_sum_of_nonempty hG6_ne hpt
    _ = (2 * (G6.card : ℝ)) * Real.exp (-c_inj * (M : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ C_all * Real.exp (-c_all * (M : ℝ)) := by
        refine mul_le_mul hG6_card (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) hC_all_pos.le
        nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    _ < 1 / 4 := hM_exp

private lemma planarThreeCore_inj_of_net {M : ℕ} {αω : Fin M → Fin 3 → ℂ}
    {G6 : Finset (Fin 6 → ℝ)}
    (hG6_cov : ∀ v : Fin 6 → ℝ, Matrix.IsSparseVec 6 v → Matrix.vecL2Norm v = 1 →
      ∃ u ∈ G6, Matrix.IsSparseVec 6 (v - u) ∧ Matrix.vecL2Norm (v - u) ≤ cAlpha 1 / 8)
    (hnet : ∀ u ∈ G6, (cAlpha 1 / 2) * Real.sqrt 2 ≤ (M : ℝ)⁻¹ * Matrix.vecL1Norm
          (centeredSropOp αω (hollowHerm3 u)) ∧
        (M : ℝ)⁻¹ * Matrix.vecL1Norm (centeredSropOp αω (hollowHerm3 u)) ≤
          (3 / 2) * Real.sqrt 2)
    {x : Fin 6 → ℝ} (hx0 : centeredSropOp αω (hollowHerm3 x) = 0) : x = 0 := by
  have hc_pos := cAlpha_pos zero_lt_one; have hc_lt1 := cAlpha_lt_one le_rfl
  have hlam6_pos : 0 < cAlpha 1 / 8 := by positivity
  have hlam6_lt1 : cAlpha 1 / 8 < 1 := by linarith
  let Lmap : (Fin 6 → ℝ) →ₗ[ℝ] (Fin M → ℝ) :=
    { toFun := fun y ↦ centeredSropOp αω (hollowHerm3 y)
      map_add' := fun y z ↦ by rw [hollowHerm3_add, centeredSropOp_add]
      map_smul' := fun c y ↦ by rw [hollowHerm3_smul, centeredSropOp_real_smul, RingHom.id_apply] }
  have hx_sp : Matrix.IsSparseVec 6 x :=
    ⟨Finset.univ, by simp, fun _ hm ↦ (hm (Finset.mem_univ _)).elim⟩
  have hlo6 := (sparse_cone_l1_bounds_of_net Lmap hlam6_pos hlam6_lt1 hG6_cov hnet hx_sp).1
  change _ ≤ (M : ℝ)⁻¹ * Matrix.vecL1Norm (centeredSropOp αω (hollowHerm3 x)) at hlo6
  rw [hx0, Matrix.vecL1Norm_zero, mul_zero] at hlo6
  have hcoef_pos : 0 <
      (cAlpha 1 / 2) * Real.sqrt 2 -
        (cAlpha 1 / 8) / (1 - cAlpha 1 / 8) * ((3 / 2) * Real.sqrt 2) := by
    have := Real.sqrt_pos.mpr zero_lt_two
    have : (cAlpha 1 / 8) / (1 - cAlpha 1 / 8) * (3 / 2) < cAlpha 1 / 2 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
    nlinarith
  exact Matrix.vecL2Norm_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hlo6 hcoef_pos) (Matrix.vecL2Norm_nonneg x))

private lemma planarThreeCore_unique_of_inj {M : ℕ} (hM_pos : 0 < M)
    {αω : Fin M → Fin 3 → ℂ} (hunit : ∀ m q, ‖αω m q‖ = 1)
    (hinj : ∀ x : Fin 6 → ℝ, centeredSropOp αω (hollowHerm3 x) = 0 → x = 0)
    {f f_tilde : Fin 3 × Fin 3 → ℝ} (hf_sp : Matrix.IsSparseVec 1 f) :
    let h3 := hasOnGridDistinctVisibilities_planarThreeCorePos
    let ϖ := shannonScale 1 9
    let B := ileOp ϖ (0, 0) (visGridIndex h3) (dftMatrix2D 3) αω
    let y_c := centerVec
      (sropNoisyObs αω (interferometricMatrix planarThreeCorePos 1 1 (trigInterp2D 1 3 f)) 0)
    (IsBPDNL1Solution B y_c 0 f_tilde ∨
      IsConstrainedLassoSolution B y_c (Matrix.vecL1Norm f) f_tilde) → f_tilde = f := by
  intro h3 ϖ B y_c hopt
  have hy_eq : y_c = B f := by
    have hc0 : centerVec (0 : Fin M → ℝ) = 0 := by ext m; simp [centerVec_apply]
    have h00 : (⟨0, h3.gridSize_pos⟩, ⟨0, h3.gridSize_pos⟩) = ((0, 0) : Fin 3 × Fin 3) := rfl
    have h9 : (3 * 3 : ℕ) = 9 := rfl
    simpa only [y_c, debiasedILESensingObs_def, hc0, add_zero, B, ϖ, h00, h9] using
      centerVec_sropNoisyObs_trigInterp2D_eq h3 (by decide) αω f 0
  have hB_eq_and_l1 : B f_tilde = B f ∧ Matrix.vecL1Norm f_tilde ≤ Matrix.vecL1Norm f := by
    rw [hy_eq] at hopt; rcases hopt with hsol0 | hlasso
    · rw [isBPDNL1Solution_iff] at hsol0
      have h0 := le_antisymm hsol0.1 (Matrix.vecL1Norm_nonneg _)
      exact ⟨(sub_eq_zero.mp (Matrix.vecL1Norm_eq_zero_iff.mp h0)).symm,
        hsol0.2 f (by rw [sub_self, Matrix.vecL1Norm_zero])⟩
    · exact ⟨hlasso.apply_eq le_rfl, (isConstrainedLassoSolution_iff.mp hlasso).1⟩
  let J : Matrix (Fin 3) (Fin 3) ℂ :=
    shapingOp (0, 0) (visGridIndex h3) (dftMatrix2D 3 *ᵥ fun i ↦ ((f_tilde - f) i : ℂ))
  have hcs0 : centeredSropOp αω J = 0 := by
    have hB_diff0 : B (f_tilde - f) = 0 := by rw [map_sub, hB_eq_and_l1.1, sub_self]
    have hϖ_ne : ϖ ≠ 0 := (shannonScale_pos (L := 1) one_ne_zero (by decide)).ne'
    ext m; have hm := congrFun hB_diff0 m
    rw [ileOp_apply, Pi.zero_apply, mul_eq_zero] at hm; exact hm.resolve_left hϖ_ne
  have hcs_hol0 : centeredSropOp αω (hollowPart J) = 0 := by
    rwa [← centeredSropOp_eq_hollowPart hM_pos hunit J]
  obtain ⟨xJ, hxJ⟩ := hollowPart_eq_hollowHerm3
    (isHermitian_shapingOp_dftMatrix2D (by decide : 0 < 3) h3.isConjSymmVisMap (f_tilde - f))
  have hhol0 : hollowPart J = 0 := by
    change hollowPart J = hollowHerm3 xJ at hxJ
    rw [hxJ] at hcs_hol0 ⊢; rw [hinj xJ hcs_hol0]; exact hollowHerm3_zero
  refine eq_of_planarThreeCore_offDiag_zero hf_sp hB_eq_and_l1.2 fun l hl ↦ ?_
  rcases mem_offDiagVisIndexSet_iff.mp hl with ⟨j, k, hjk, rfl⟩
  have hjk0 : hollowPart J j k = 0 := congrFun (congrFun hhol0 j) k
  rw [hollowPart_apply_of_ne J hjk] at hjk0; dsimp only [J] at hjk0
  rwa [shapingOp_offDiag _ _ _ hjk] at hjk0

private lemma planarThreeCore_bad1_lt {M : ℕ} (hM_pos : 0 < M)
    (hM_req : ileRipSampleConst 1 * (2 : ℝ) *
      Real.log (12 * Real.exp 1 * (3 * 3 : ℝ) / 2) ≤ (M : ℝ))
    {C_all c_all : ℝ} (hC_all_pos : 0 < C_all) (hC_all : ileRipSampleConst 1 ≤ C_all)
    (hc_all : c_all ≤ ileRipProbConst 1)
    (hM_exp : C_all * Real.exp (-c_all * (M : ℝ)) < 1 / 4) :
    let h3 := hasOnGridDistinctVisibilities_planarThreeCorePos
    let ϖ := shannonScale 1 9
    let V₀ := offDiagVisIndexSet (visGridIndex h3)
    let S := ϖ * (Real.sqrt (V₀.card : ℝ) / Real.sqrt 9)
    (slmMeasure 3 M).real {ω | ¬ HasRIPL2L1
      (ileOp ϖ (0, 0) (visGridIndex h3) (dftMatrix2D 3) (fun m q ↦ slmSketch 3 M m q ω))
      2 (ileRipLowerFactor 1 * S) (ileRipUpperFactor 1 * S)} < 1 / 4 := by
  intro h3 ϖ V₀ S
  have hslm := isUnitModulusSketchDist_slmSketch 3 M
  have hpsi2 (m : Fin M) (q : Fin 3) :
      psi2ENorm (slmSketch 3 M m q) (slmMeasure 3 M) ≤ ENNReal.ofReal 1 := by
    rw [hslm.psi2ENorm_eq_one m q, ENNReal.ofReal_one]
  have h1 := measureReal_not_hasRIPL2L1_ileOp_explicit_lt hM_pos (by decide) zero_lt_one
    h3.hasDistinctOnGridVisibilities h3.isConjSymmVisMap (by decide)
    hasVisibilityRIP_planarThreeCorePos hslm le_rfl hpsi2 hM_req
  have h00 : (⟨0, by decide⟩, ⟨0, by decide⟩) = ((0, 0) : Fin 3 × Fin 3) := rfl
  have h9n : (3 * 3 : ℕ) = 9 := rfl
  have h9r : (3 * 3 : ℝ) = 9 := by norm_num
  change (slmMeasure 3 M).real {ω | ¬ HasRIPL2L1
      (ileOp (shannonScale 1 (3 * 3)) (⟨0, by decide⟩, ⟨0, by decide⟩)
        (visGridIndex h3) (dftMatrix2D 3) (fun m q ↦ slmSketch 3 M m q ω))
      2 (ileRipLowerFactor 1 * (shannonScale 1 (3 * 3) *
        (Real.sqrt (V₀.card : ℝ) / Real.sqrt (3 * 3 : ℝ))))
      (ileRipUpperFactor 1 * (shannonScale 1 (3 * 3) *
        (Real.sqrt (V₀.card : ℝ) / Real.sqrt (3 * 3 : ℝ))))} < _ at h1
  rw [h00, h9n, h9r] at h1
  have hexp_le : ileRipSampleConst 1 * Real.exp (-ileRipProbConst 1 * (M : ℝ)) ≤
      C_all * Real.exp (-c_all * (M : ℝ)) := by
    refine mul_le_mul hC_all (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) hC_all_pos.le
    nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  exact h1.trans_le (hexp_le.trans hM_exp.le)

private lemma planarThreeCore_good_prob_gt {M : ℕ} (hM_pos : 0 < M)
    (G6 : Finset (Fin 6 → ℝ))
    (hG6_cov : ∀ v : Fin 6 → ℝ, Matrix.IsSparseVec 6 v → Matrix.vecL2Norm v = 1 →
      ∃ u ∈ G6, Matrix.IsSparseVec 6 (v - u) ∧ Matrix.vecL2Norm (v - u) ≤ cAlpha 1 / 8)
    (hbad1_lt :
      let h3 := hasOnGridDistinctVisibilities_planarThreeCorePos
      let ϖ := shannonScale 1 9
      let V₀ := offDiagVisIndexSet (visGridIndex h3)
      let S := ϖ * (Real.sqrt (V₀.card : ℝ) / Real.sqrt 9)
      (slmMeasure 3 M).real {ω | ¬ HasRIPL2L1
        (ileOp ϖ (0, 0) (visGridIndex h3) (dftMatrix2D 3) (fun m q ↦ slmSketch 3 M m q ω))
        2 (ileRipLowerFactor 1 * S) (ileRipUpperFactor 1 * S)} < 1 / 4)
    (hbad6_lt :
      (slmMeasure 3 M).real (⋃ u ∈ G6,
        {ω | ¬ ((cAlpha 1 / 2) * Real.sqrt 2 ≤ (M : ℝ)⁻¹ * Matrix.vecL1Norm
              (centeredSropOp (fun m q ↦ slmSketch 3 M m q ω) (hollowHerm3 u)) ∧
            (M : ℝ)⁻¹ * Matrix.vecL1Norm
              (centeredSropOp (fun m q ↦ slmSketch 3 M m q ω) (hollowHerm3 u)) ≤
            (3 / 2) * Real.sqrt 2)}) < 1 / 4) :
    let h3 := hasOnGridDistinctVisibilities_planarThreeCorePos
    let ϖ := shannonScale 1 9
    let V₀ := offDiagVisIndexSet (visGridIndex h3)
    let S := ϖ * (Real.sqrt (V₀.card : ℝ) / Real.sqrt 9)
    (1 / 2 : ℝ) < (slmMeasure 3 M).real {ω |
      let αω := fun m q ↦ slmSketch 3 M m q ω
      let B := ileOp ϖ (0, 0) (visGridIndex h3) (dftMatrix2D 3) αω
      HasRIPL2L1 B 2 (ileRipLowerFactor 1 * S) (ileRipUpperFactor 1 * S) ∧
      ∀ f f_tilde : Fin 3 × Fin 3 → ℝ, Matrix.IsSparseVec 1 f →
        let y_c := centerVec
          (sropNoisyObs αω (interferometricMatrix planarThreeCorePos 1 1 (trigInterp2D 1 3 f)) 0)
        (IsBPDNL1Solution B y_c 0 f_tilde ∨
          IsConstrainedLassoSolution B y_c (Matrix.vecL1Norm f) f_tilde) →
        f_tilde = f} := by
  intro h3 ϖ V₀ S
  let E_good : Set (slmSampleSpace 3 M) := {ω |
    let αω := fun m q ↦ slmSketch 3 M m q ω
    let B := ileOp ϖ (0, 0) (visGridIndex h3) (dftMatrix2D 3) αω
    HasRIPL2L1 B 2 (ileRipLowerFactor 1 * S) (ileRipUpperFactor 1 * S) ∧
    ∀ f f_tilde : Fin 3 × Fin 3 → ℝ, Matrix.IsSparseVec 1 f →
      let y_c := centerVec
        (sropNoisyObs αω (interferometricMatrix planarThreeCorePos 1 1 (trigInterp2D 1 3 f)) 0)
      (IsBPDNL1Solution B y_c 0 f_tilde ∨
        IsConstrainedLassoSolution B y_c (Matrix.vecL1Norm f) f_tilde) →
      f_tilde = f}
  have hcompl_sub : E_goodᶜ ⊆
      {ω | ¬ HasRIPL2L1
          (ileOp ϖ (0, 0) (visGridIndex h3) (dftMatrix2D 3) (fun m q ↦ slmSketch 3 M m q ω))
          2 (ileRipLowerFactor 1 * S) (ileRipUpperFactor 1 * S)} ∪
        ⋃ u ∈ G6, {ω | ¬ ((cAlpha 1 / 2) * Real.sqrt 2 ≤ (M : ℝ)⁻¹ * Matrix.vecL1Norm
            (centeredSropOp (fun m q ↦ slmSketch 3 M m q ω) (hollowHerm3 u)) ∧
          (M : ℝ)⁻¹ * Matrix.vecL1Norm
            (centeredSropOp (fun m q ↦ slmSketch 3 M m q ω) (hollowHerm3 u)) ≤
            (3 / 2) * Real.sqrt 2)} := fun ω hω_bad ↦ by
    by_contra hnot_union; rw [Set.mem_union, not_or] at hnot_union
    obtain ⟨hn_rip, hn_net⟩ := hnot_union
    apply hω_bad
    refine ⟨not_not.mp hn_rip, fun f f_tilde hf_sp hopt ↦
      planarThreeCore_unique_of_inj hM_pos (fun m q ↦ norm_slmSketch 3 M m q ω)
        (fun x ↦ planarThreeCore_inj_of_net hG6_cov
          (fun u hu ↦ by_contra fun hbad ↦ hn_net (Set.mem_biUnion hu hbad)) (x := x)) hf_sp hopt⟩
  have hsum_lt : (slmMeasure 3 M).real {ω | ¬ HasRIPL2L1
        (ileOp ϖ (0, 0) (visGridIndex h3) (dftMatrix2D 3) (fun m q ↦ slmSketch 3 M m q ω))
        2 (ileRipLowerFactor 1 * S) (ileRipUpperFactor 1 * S)} +
      (slmMeasure 3 M).real (⋃ u ∈ G6,
        {ω | ¬ ((cAlpha 1 / 2) * Real.sqrt 2 ≤ (M : ℝ)⁻¹ * Matrix.vecL1Norm
              (centeredSropOp (fun m q ↦ slmSketch 3 M m q ω) (hollowHerm3 u)) ∧
            (M : ℝ)⁻¹ * Matrix.vecL1Norm
              (centeredSropOp (fun m q ↦ slmSketch 3 M m q ω) (hollowHerm3 u)) ≤
            (3 / 2) * Real.sqrt 2)}) < 1 / 2 :=
    (add_lt_add hbad1_lt hbad6_lt).trans_eq (by norm_num)
  have hcompl_lt : (slmMeasure 3 M).real E_goodᶜ < 1 / 2 :=
    ((measureReal_mono hcompl_sub (measure_ne_top _ _)).trans
      (measureReal_union_le _ _)).trans_lt hsum_lt
  change (1 / 2 : ℝ) < (slmMeasure 3 M).real E_good
  linarith [one_sub_measureReal_compl_le (slmMeasure 3 M) E_good]

/-- **Joint Intended-Domain Non-Vacuity on the Planar 3-Core MCF Arrangement**:
for `planarThreeCorePos : Fin 3 → Plane2D` (`Q = 3`, `N₁ = 3`, `L = lam = z = 1`),
`trigInterp2D 1 3`, and the 4-phase SLM sketch `slmSketch 3 M` (`slmMeasure 3 M`), there exist
$M > 0$ and $\mathsf{m}_2, \mathsf{M}_2$ obeying Proposition 2 such that with probability
$> 1 / 2$, `ileOp` satisfies 2-sparse `HasRIPL2L1` AND every 1-sparse discrete image is uniquely
recovered by noiseless $\mathrm{BPDN}_{\ell_1}$ and constrained Lasso from the debiased continuous
speckle observations of `trigInterp2D 1 3 f`. -/
theorem exists_planarThreeCore_joint_ile_rip_and_recovery :
    let h3 := hasOnGridDistinctVisibilities_planarThreeCorePos
    let ϖ := shannonScale 1 9
    let V₀ := offDiagVisIndexSet (visGridIndex h3)
    ∃ (M : ℕ) (m₂ M₂ : ℝ),
      0 < M ∧
      (ϖ * cAlpha 1 / (3 * Real.sqrt 2)) * (Real.sqrt (V₀.card : ℝ) / Real.sqrt 9) < m₂ ∧
      M₂ < (8 * ϖ / 3) * (Real.sqrt (V₀.card : ℝ) / Real.sqrt 9) ∧
      (1 / 2 : ℝ) < (slmMeasure 3 M).real {ω |
        let αω := fun m q ↦ slmSketch 3 M m q ω
        let B := ileOp ϖ (0, 0) (visGridIndex h3) (dftMatrix2D 3) αω
        HasRIPL2L1 B 2 m₂ M₂ ∧
        ∀ f f_tilde : Fin 3 × Fin 3 → ℝ, Matrix.IsSparseVec 1 f →
          let y_c := centerVec
            (sropNoisyObs αω (interferometricMatrix planarThreeCorePos 1 1 (trigInterp2D 1 3 f)) 0)
          (IsBPDNL1Solution B y_c 0 f_tilde ∨
            IsConstrainedLassoSolution B y_c (Matrix.vecL1Norm f) f_tilde) →
          f_tilde = f} := by
  let h3 := hasOnGridDistinctVisibilities_planarThreeCorePos; let ϖ : ℝ := shannonScale 1 9
  let V₀ : Finset (Fin 3 × Fin 3) := offDiagVisIndexSet (visGridIndex h3)
  let S : ℝ := ϖ * (Real.sqrt (V₀.card : ℝ) / Real.sqrt 9)
  have hc_pos := cAlpha_pos zero_lt_one; have hc_lt1 := cAlpha_lt_one le_rfl
  obtain ⟨G6, hG6_ne, hG6_unit, _, hG6_cov⟩ :=
    exists_sparse_unitSphere_net_card_le (ι := Fin 6) (K₀ := 6) (lam := cAlpha 1 / 8)
      (by decide) (by simp) (by positivity) (by linarith)
  let t6 : ℝ := cAlpha 1 / 6; have ht6_pos : 0 < t6 := by dsimp [t6]; positivity
  let c_inj : ℝ := centeredSropConcConst * min (t6 ^ 2) t6
  have hc_inj_pos : 0 < c_inj :=
    mul_pos centeredSropConcConst_pos (lt_min (sq_pos_of_pos ht6_pos) ht6_pos)
  let C_all : ℝ := max (ileRipSampleConst 1) (2 * (G6.card : ℝ))
  let c_all : ℝ := min (ileRipProbConst 1) c_inj
  have hC_all_pos : 0 < C_all := lt_of_lt_of_le (ileRipSampleConst_pos le_rfl) (le_max_left _ _)
  have hc_all_pos : 0 < c_all := lt_min (ileRipProbConst_pos le_rfl) hc_inj_pos
  let B_req : ℝ := ileRipSampleConst 1 * (2 : ℝ) * Real.log (12 * Real.exp 1 * (3 * 3 : ℝ) / 2)
  obtain ⟨M, hM_pos, hM_req, hM_exp⟩ :=
    exists_nat_ge_and_mul_exp_neg_lt B_req hC_all_pos hc_all_pos (by norm_num : (0 : ℝ) < 1 / 4)
  have hbad1_lt := planarThreeCore_bad1_lt hM_pos hM_req hC_all_pos (le_max_left _ _)
    (min_le_left _ _) hM_exp
  have hBad6_union_lt := planarThreeCore_bad6_union_lt hM_pos hG6_ne hG6_unit hC_all_pos
    (le_max_right _ _) (min_le_right _ _) hM_exp
  have hprob := planarThreeCore_good_prob_gt hM_pos G6 hG6_cov hbad1_lt hBad6_union_lt
  have h9n : (3 * 3 : ℕ) = 9 := rfl
  have hS_pos : 0 < S := by
    have h := scaleFactor_pos (V₀ := V₀) (by decide) zero_lt_one
      (hasVisibilityRIP_planarThreeCorePos.card_pos (by decide) (by norm_num))
    rw [h9n, show ((3 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) = 9 by norm_num] at h
    exact h
  have hm_lo : (ϖ * cAlpha 1 / (3 * Real.sqrt 2)) * (Real.sqrt (V₀.card : ℝ) / Real.sqrt 9) <
      ileRipLowerFactor 1 * S :=
    (mul_lt_mul_of_pos_right
      (cAlpha_div_three_sqrt_two_lt_ileRipLowerFactor le_rfl) hS_pos).trans_eq'
      (by dsimp [S]; ring)
  have hM_hi : ileRipUpperFactor 1 * S <
      (8 * ϖ / 3) * (Real.sqrt (V₀.card : ℝ) / Real.sqrt 9) :=
    (mul_lt_mul_of_pos_right (ileRipUpperFactor_lt_eight_thirds le_rfl) hS_pos).trans_eq
      (by dsimp [S]; ring)
  exact ⟨M, ileRipLowerFactor 1 * S, ileRipUpperFactor 1 * S, hM_pos, hm_lo, hM_hi, hprob⟩

/-- **Joint Non-Vacuity for Proposition 2 and Combined Section IV-D $\mathrm{BPDN}_{\ell_1}$
Recovery**: for every sparsity level $K \ge 1$, there exist an odd core count $Q \ge 3$, auxiliary
sparsity $K' > 2 K$ obeying $1024 K / c_\alpha(1)^2 < K'$, sample count $M > 0$, and conjugate-
symmetric distinct visibility map $\bar{l}$ such that all hypotheses of Proposition 2 (at both $K'$
and $K + K'$) and the combined noisy/noiseless $\mathrm{BPDN}_{\ell_1}$ recovery guarantee hold
simultaneously with `slmMeasure Q M`-probability $> 1 / 2$. -/
theorem exists_combined_bpdn_joint_nonvacuity {K : ℕ} (hK : 0 < K) :
    ∃ (Q : ℕ) (hQ : 3 ≤ Q) (K' M : ℕ) (lBar : Fin Q → Fin Q → Fin Q × Fin Q),
      Odd Q ∧ 2 * K < K' ∧ 1024 * (K : ℝ) / cAlpha 1 ^ 2 < (K' : ℝ) ∧ 0 < M ∧
      HasDistinctOnGridVisibilities (⟨0, by omega⟩, ⟨0, by omega⟩) lBar ∧
      IsConjSymmVisMap (dftConjIdx2D Q) lBar ∧
      HasVisibilityRIP (dftMatrix2D Q) (offDiagVisIndexSet lBar) K' (1 / 2) ∧
      HasVisibilityRIP (dftMatrix2D Q) (offDiagVisIndexSet lBar) (K + K') (1 / 2) ∧
      ileRipSampleConst 1 * (K' : ℝ) *
        Real.log (12 * Real.exp 1 * (Q * Q : ℝ) / (K' : ℝ)) ≤ (M : ℝ) ∧
      ileRipSampleConst 1 * ((K + K' : ℕ) : ℝ) *
        Real.log (12 * Real.exp 1 * (Q * Q : ℝ) / ((K + K' : ℕ) : ℝ)) ≤ (M : ℝ) ∧
      ∃ m_rip M_rip C₀ D₀ : ℝ,
        (shannonScale 1 (Q * Q) * cAlpha 1 / (3 * Real.sqrt 2)) *
            (Real.sqrt ((offDiagVisIndexSet lBar).card : ℝ) / Real.sqrt (Q * Q : ℝ)) < m_rip ∧
        M_rip < (8 * shannonScale 1 (Q * Q) / 3) *
          (Real.sqrt ((offDiagVisIndexSet lBar).card : ℝ) / Real.sqrt (Q * Q : ℝ)) ∧
        0 < C₀ ∧ C₀ < 16 * (Real.sqrt 2 + 2) / cAlpha 1 ∧
        0 < D₀ ∧
        D₀ ≤ (64 / ((4 - Real.sqrt 2) * cAlpha 1)) *
          ((Q * Q : ℝ) / Real.sqrt ((offDiagVisIndexSet lBar).card : ℝ)) ∧
        (1 / 2 : ℝ) < (slmMeasure Q M).real {ω |
          let B := ileOp (shannonScale 1 (Q * Q)) (⟨0, by omega⟩, ⟨0, by omega⟩) lBar
            (dftMatrix2D Q) (fun m q ↦ slmSketch Q M m q ω)
          HasRIPL2L1 B K' m_rip M_rip ∧ HasRIPL2L1 B (K + K') m_rip M_rip ∧
          (∀ (f f_tilde : Fin Q × Fin Q → ℝ) (n : Fin M → ℝ) (ε : ℝ),
            Matrix.vecL1Norm (centerVec n) ≤ ε →
            IsBPDNL1Solution B
              (debiasedILESensingObs (shannonScale 1 (Q * Q)) (⟨0, by omega⟩, ⟨0, by omega⟩) lBar
                (dftMatrix2D Q) (fun m q ↦ slmSketch Q M m q ω) f n) ε f_tilde →
            Matrix.vecL2Norm (f - f_tilde) ≤
              C₀ * (Matrix.vecL1Norm (f - Matrix.bestSparseApprox K f) / Real.sqrt K') +
                D₀ * (ε / (M : ℝ))) ∧
          (∀ f f_tilde : Fin Q × Fin Q → ℝ, Matrix.IsSparseVec K f →
            (IsBPDNL1Solution B (B f) 0 f_tilde ∨
              IsConstrainedLassoSolution B (B f) (Matrix.vecL1Norm f) f_tilde) →
            f_tilde = f)} := by
  let K' : ℕ := Nat.floor (1024 * (K : ℝ) / cAlpha 1 ^ 2) + 1
  have hK'_pos : 0 < K' := Nat.succ_pos _
  have hc_pos := cAlpha_pos zero_lt_one; have hc_lt1 := cAlpha_lt_one le_rfl
  have hKK' : 1024 * (K : ℝ) / cAlpha 1 ^ 2 < (K' : ℝ) := by
    simpa [K'] using Nat.lt_floor_add_one (1024 * (K : ℝ) / cAlpha 1 ^ 2)
  have h2K_lt_K' : 2 * K < K' := by
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hc2_lt1 : cAlpha 1 ^ 2 < 1 := by nlinarith
    have : 1024 * (K : ℝ) < 1024 * (K : ℝ) / cAlpha 1 ^ 2 :=
      (lt_div_iff₀ (by positivity)).mpr (by nlinarith)
    exact_mod_cast (by linarith : (2 * K : ℝ) < (K' : ℝ))
  obtain ⟨Q, hQ, lBar, hOdd, hvis, hcs, hrip_KK'⟩ :=
    exists_conjSymm_hasVisibilityRIP_dftMatrix2D (K + K')
  have hQ_pos : 0 < Q := by omega
  let B₁ := ileRipSampleConst 1 * (K' : ℝ) * Real.log (12 * Real.exp 1 * (Q * Q : ℝ) / (K' : ℝ))
  let B₂ := ileRipSampleConst 1 * ((K + K' : ℕ) : ℝ) *
    Real.log (12 * Real.exp 1 * (Q * Q : ℝ) / ((K + K' : ℕ) : ℝ))
  obtain ⟨M, hM_pos, hM_max, hM_exp⟩ := exists_nat_ge_and_mul_exp_neg_lt (max B₁ B₂)
    (ileRipSampleConst_pos le_rfl) (ileRipProbConst_pos le_rfl) (by norm_num : (0 : ℝ) < 1 / 2)
  have hslm := isUnitModulusSketchDist_slmSketch Q M
  obtain ⟨m_rip, M_rip, C₀, D₀, hm_lo, hM_hi, hC₀_pos, hC₀_lt, hD₀_pos, hD2, hprob⟩ :=
    measureReal_ile_bpdn_recovery_gt hM_pos hQ_pos zero_lt_one hvis hcs hK'_pos le_rfl hKK'
      hrip_KK' hslm (fun m q ↦ by rw [hslm.psi2ENorm_eq_one m q, ENNReal.ofReal_one])
      ((le_max_right B₁ B₂).trans hM_max)
  simp only [one_pow, one_mul] at hD2
  exact ⟨Q, hQ, K', M, lBar, hOdd, h2K_lt_K', hKK', hM_pos, hvis, hcs,
    hrip_KK'.mono (Nat.le_add_left K' K), hrip_KK',
    (le_max_left B₁ B₂).trans hM_max, (le_max_right B₁ B₂).trans hM_max,
    m_rip, M_rip, C₀, D₀, hm_lo, hM_hi, hC₀_pos, hC₀_lt, hD₀_pos, hD2, by linarith⟩

end CombinedRecoveryAndNonVacuity

end Papers.arxiv_2306_12698
