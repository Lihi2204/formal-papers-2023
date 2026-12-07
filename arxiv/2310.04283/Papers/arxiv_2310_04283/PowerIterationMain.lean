module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangshuo Liao, Junhyung Lyle Kim, Cruz
   Barnum, Anastasios Kyrillidis, "On the Error-Propagation of Inexact Hotelling's Deflation for
   Principal Component Analysis", arXiv:2310.04283 (v2), https://arxiv.org/abs/2310.04283.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04283.PowerIterationGrowth

/-!
# Main Power-Iteration Deflation Error-Propagation Theorem (Theorem 4.1)

This module proves Theorem 4.1 (`example_paper.tex:411-434`, Appendix B.3
`example_paper.tex:1116-1178`) of `arXiv:2310.04283v2` under standard Lean axioms, establishing
constant-base (`8^{k - k'}`) error propagation across Hotelling's deflation when the top
eigenvector sub-routine is power iteration.

## Main declarations

* `powerIter_deflation_error_bound`: Theorem 4.1, simultaneously establishing `‖Σ_k - Σ_k*‖_F ≤
  (1 / 8) 𝒯_{K,min}`,
  sign-aligned power-iteration convergence `‖v'_k - u_k‖ ≤ 2 c₀ r_k^t`, the sign-aligned
  reconstruction bound on `‖alignedUnitVec (v k) u_k* - u_k*‖`, and the literal Theorem 4.1 bound
  on `‖v k - u_k*‖`.

## Formalization Notes

* `powerIter_deflation_error_bound` preserves the paper's exact per-step growth constant
  `𝒢_k = 1 + c₀ λ_k* λ_{k+1}* / 𝒯_k` (`powerIterGrowthConst`) and Eq. (17) constants:
  Eq. (16) (`ht_sum`) implies `2 (1 + c₀ λ_k* / 𝒯_k) ≤ 1120 c₀ / 𝒯_{K,min} ≤ r_{k'}^{-t}` for all
  `k' < k < K`, supplying the `correctedGrowthConst` (`𝒢'_k`) logarithmic condition needed by
  Lemma 4.8 (`pw_top_eig_diff_corrected`). The proof also repairs the free index typos `k'` / `k`
  in Eqs. (15)–(16), restores `c₀` in `‖δ_k‖₂ ≤ 2 c₀ (λ_2(Σ_k) / λ_k)^t`, and sign-aligns
  intermediate deflation iterates when deriving `‖Σ_{k+1} - Σ_{k+1}*‖_F`.
-/

public section

namespace Papers.arxiv_2310_04283

open Matrix
open scoped RealInnerProductSpace BigOperators

private theorem sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)) |>.mpr ?_
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- **Main Power-Iteration Deflation Error-Propagation Theorem (Theorem 4.1)**: under the standing
spectral setup `S : SpectrumSetup d` with `K ≤ d`, unit initializations `‖x₀ k‖ = 1` having initial
alignment `c₀⁻¹ ≤ |⟪x₀ k, u_k⟫|` (`0 < c₀`) for all `k < K`, and power-iteration step count `t`
satisfying:
1. the per-step logarithmic ratio bound in terms of `powerIterGrowthConst S c₀ k` for `k' < k < K`,
2. the spectral tail spacing bound `(log λ_j* - log λ_{j+1}*)⁻¹ ≤ t` for all `j + 1 < d`, and
3. the cumulative geometric-base tail budget
   `∑_{k' < K - 1} 8^{K - 1 - k'} (λ_{k'}* / 𝒯_{k'}) r_{k'}^t ≤ 𝒯_{K,min} / (140 c₀)`,
the recursive power-iteration deflation iterates `v = powerIterDeflation S x₀ t` satisfy for every
`k < K`:
* `‖Σ_k - Σ_k*‖_F ≤ (1 / 8) 𝒯_{K,min}`,
* sign-aligned power-iteration convergence `‖v'_k - u_k‖ ≤ 2 c₀ r_k^t`,
* the sign-aligned constant-base bound on `‖alignedUnitVec (v k) u_k* - u_k*‖`, and
* the literal Theorem 4.1 bound on `‖v k - u_k*‖`. -/
theorem powerIter_deflation_error_bound {d K : ℕ} (S : SpectrumSetup d) (hK : K ≤ d)
    (x₀ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (hx₀ : ∀ k < K, ‖x₀ k‖ = 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (halign : ∀ k < K, c₀⁻¹ ≤ |⟪x₀ k, empiricalTopEigenvector S (powerIterDeflation S x₀ t) k⟫|)
    (ht_log : ∀ k (hk : k < K), ∀ k' (hk' : k' < k),
      Real.log (2 * powerIterGrowthConst S c₀ k) ≤
        (t : ℝ) * Real.log
          ((7 * S.lamStar ⟨k', lt_trans hk' (lt_of_lt_of_le hk hK)⟩ +
              S.lamStar ⟨k' + 1, Nat.lt_of_le_of_lt hk' (lt_of_lt_of_le hk hK)⟩) /
            (S.lamStar ⟨k', lt_trans hk' (lt_of_lt_of_le hk hK)⟩ +
              7 * S.lamStar ⟨k' + 1, Nat.lt_of_le_of_lt hk' (lt_of_lt_of_le hk hK)⟩)))
    (ht_tail : ∀ j : ℕ, ∀ hj : j + 1 < d,
      (Real.log (S.lamStar ⟨j, Nat.lt_of_succ_lt hj⟩) - Real.log (S.lamStar ⟨j + 1, hj⟩))⁻¹ ≤
        (t : ℝ))
    (ht_sum :
      ∑ k' ∈ Finset.range (K - 1),
        (8 : ℝ) ^ (K - 1 - k') *
          (S.lamStarExt k' / (S.lamStarExt k' - S.lamStarExt (k' + 1))) *
          ((7 * S.lamStarExt (k' + 1) + S.lamStarExt k') /
            (7 * S.lamStarExt k' + S.lamStarExt (k' + 1))) ^ t ≤
        S.minEigengap K / (140 * c₀)) :
    let v := powerIterDeflation S x₀ t
    ∀ k (hkK : k < K),
      let hk : k < d := lt_of_lt_of_le hkK hK
      let u_k := empiricalTopEigenvector S v k
      let v'_k := alignedUnitVec (v k) u_k
      let r_k := (7 * S.lamStarExt (k + 1) + S.lamStar ⟨k, hk⟩) /
        (7 * S.lamStar ⟨k, hk⟩ + S.lamStarExt (k + 1))
      frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) ≤
          (1 / 8 : ℝ) * S.minEigengap K ∧
        ‖v'_k - u_k‖ ≤ 2 * c₀ * r_k ^ t ∧
        ‖alignedUnitVec (v k) (S.uStar ⟨k, hk⟩) - S.uStar ⟨k, hk⟩‖ ≤
          3 * ∑ k' ∈ Finset.range (k + 1),
            (8 : ℝ) ^ (k - k') * (S.lamStarExt k' / S.lamStar ⟨k, hk⟩) *
              (5 * ‖alignedUnitVec (v k') (empiricalTopEigenvector S v k') -
                  empiricalTopEigenvector S v k'‖ +
                (7 * c₀ / (S.lamStarExt k' - S.lamStarExt (k' + 1))) *
                  (S.lamStarExt (k' + 1) / S.lamStarExt k') ^ t) ∧
        ‖v k - S.uStar ⟨k, hk⟩‖ ≤
          3 * ∑ k' ∈ Finset.range (k + 1),
            (8 : ℝ) ^ (k - k') * (S.lamStarExt k' / S.lamStar ⟨k, hk⟩) *
              (5 * ‖empiricalPcaError S v k'‖ +
                (7 * c₀ / (S.lamStarExt k' - S.lamStarExt (k' + 1))) *
                  (S.lamStarExt (k' + 1) / S.lamStarExt k') ^ t) := by
  intro v
  have _ := ht_log
  let v' : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦
    alignedUnitVec (v k) (empiricalTopEigenvector S v k)
  have hv'_def : ∀ k, v' k = alignedUnitVec (v k) (empiricalTopEigenvector S v k) := fun _ ↦ rfl
  have hdef_eq : ∀ m, empiricalDeflation S.sigma v' m = empiricalDeflation S.sigma v m := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [empiricalDeflation_succ, empiricalDeflation_succ, ih, hv'_def, alignedUnitVec_def]
      split_ifs
      · rfl
      · exact deflateStep_neg _ _
  have hu_eq : ∀ {m : ℕ}, m < d →
      empiricalTopEigenvector S v' m = empiricalTopEigenvector S v m := by
    intro m hm
    have hbasis : ∀ {M₁ M₂ : Matrix (Fin d) (Fin d) ℝ} (h₁ : M₁.IsHermitian)
        (h₂ : M₂.IsHermitian), M₁ = M₂ →
        ∀ j, sortedEigenvectorBasis h₁ j = sortedEigenvectorBasis h₂ j := by
      rintro M _ h₁ h₂ rfl j; rfl
    rw [empiricalTopEigenvector_of_lt S v' hm, empiricalTopEigenvector_of_lt S v hm,
      hbasis _ _ (hdef_eq m)]
  let r : ℕ → ℝ := fun k ↦
    (7 * S.lamStarExt (k + 1) +
      (if hk : k < d then S.lamStar ⟨k, hk⟩ else 0)) /
    (7 * (if hk : k < d then S.lamStar ⟨k, hk⟩ else 0) + S.lamStarExt (k + 1))
  let b : ℕ → ℝ := fun k ↦
    (if hk : k < d then S.lamStar ⟨k, hk⟩ else 0) *
      (5 * ‖v' k - empiricalTopEigenvector S v k‖ +
        (7 * c₀ / (if hk : k < d then S.eigengap ⟨k, hk⟩ else 1)) *
          (S.lamStarExt (k + 1) / (if hk : k < d then S.lamStar ⟨k, hk⟩ else 1)) ^ t)
  have hsqrt_24_5 : Real.sqrt (24 / 5 : ℝ) ≤ 5 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsqrt_11 : Real.sqrt 11 ≤ 7 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hterm_nonneg : ∀ i ∈ Finset.range (K - 1),
      0 ≤ (8 : ℝ) ^ (K - 1 - i) *
        (S.lamStarExt i / (S.lamStarExt i - S.lamStarExt (i + 1))) *
        ((7 * S.lamStarExt (i + 1) + S.lamStarExt i) /
          (7 * S.lamStarExt i + S.lamStarExt (i + 1))) ^ t := fun i hi ↦ by
    have hi_lt : i < K - 1 := Finset.mem_range.mp hi
    have hid : i < d := by omega
    have hi1d : i + 1 < d := by omega
    rw [S.lamStarExt_coe ⟨i, hid⟩, S.lamStarExt_coe ⟨i + 1, hi1d⟩]
    have hgap : 0 < S.lamStar ⟨i, hid⟩ - S.lamStar ⟨i + 1, hi1d⟩ :=
      sub_pos.mpr (S.strictAnti_lamStar (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)))
    exact mul_nonneg (mul_nonneg (by positivity)
      (div_nonneg (S.lamStar_nonneg _) hgap.le)) (pow_nonneg (div_nonneg
        (by linarith [S.lamStar_pos ⟨i, hid⟩, S.lamStar_pos ⟨i + 1, hi1d⟩])
        (by linarith [S.lamStar_pos ⟨i, hid⟩, S.lamStar_pos ⟨i + 1, hi1d⟩])) t)
  have hpw_step : ∀ m (hm : m < K),
      (∀ m' ≤ m, frobNorm (empiricalDeflation S.sigma v m' - idealDeflation S m') ≤
        (1 / 8 : ℝ) * S.minEigengap K) →
      ‖v' m - empiricalTopEigenvector S v m‖ ≤ 2 * c₀ * r m ^ t ∧
      ‖empiricalTopEigenvector S v m - S.uStar ⟨m, lt_of_lt_of_le hm hK⟩‖ ^ 2 ≤
        (24 / 5 : ℝ) * (frobNorm (empiricalDeflation S.sigma v m - idealDeflation S m) /
            S.lamStar ⟨m, lt_of_lt_of_le hm hK⟩) ^ 2 +
          (11 * c₀ ^ 2 / S.eigengap ⟨m, lt_of_lt_of_le hm hK⟩ ^ 2) *
            (S.lamStarExt (m + 1) / S.lamStar ⟨m, lt_of_lt_of_le hm hK⟩) ^ (2 * t) := by
    intro m hm hfm
    have hmd : m < d := lt_of_lt_of_le hm hK
    have hd : 0 < d := Nat.zero_lt_of_lt hmd
    have hgap_m : frobNorm (empiricalDeflation S.sigma v m - idealDeflation S m) ≤
        (1 / 8 : ℝ) * S.eigengap ⟨m, hmd⟩ :=
      (hfm m le_rfl).trans (mul_le_mul_of_nonneg_left
        (S.minEigengap_le_eigengap (j := ⟨m, hmd⟩) hm) (by norm_num))
    obtain ⟨_, _, hstar_le, hsub_ratio⟩ := deflatedRatio_le_weighted S v hmd hgap_m
    let hSigmaM := isHermitian_empiricalDeflation S.isHermitian_sigma v m
    let a := sortedEigenvectorBasis hSigmaM
    let σ := sortedEigenvalue hSigmaM
    have heig_a : ∀ j : Fin d,
        (empiricalDeflation S.sigma v m).toEuclideanLin (a j) = σ j • a j :=
      toEuclideanLin_sortedEigenvectorBasis hSigmaM
    have htop_pos : 0 < σ ⟨0, hd⟩ := deflatedTopEigenvalue_pos S v hmd hgap_m
    let B : ℝ := σ ⟨0, hd⟩ * r m
    have hrm_nonneg : 0 ≤ r m := by
      dsimp only [r]; simp only [hmd, dite_true]
      exact div_nonneg (by linarith [S.lamStarExt_nonneg (m + 1), S.lamStar_pos ⟨m, hmd⟩])
        (by linarith [S.lamStarExt_nonneg (m + 1), S.lamStar_pos ⟨m, hmd⟩])
    have hB_nonneg : 0 ≤ B := mul_nonneg htop_pos.le hrm_nonneg
    have hbound_σ : ∀ j : Fin d, j ≠ ⟨0, hd⟩ → |σ j| ≤ B := fun j hj ↦ by
      have hrat := hsub_ratio j hj
      dsimp only [r, B]; simp only [hmd, dite_true]
      rw [empiricalTopEigenvalue_def] at hrat
      exact ((div_le_iff₀ htop_pos).mp hrat).trans_eq (mul_comm _ _)
    have halign_a : c₀⁻¹ ≤ |⟪x₀ m, a ⟨0, hd⟩⟫| := by
      have hu := halign m hm
      rw [empiricalTopEigenvector_of_lt S v hmd, alignedUnitVec_def] at hu
      dsimp only [a] at hu ⊢
      split_ifs at hu
      · exact hu
      · simpa [inner_neg_right, abs_neg] using hu
    have hv_eq_m : v m = powerIter (empiricalDeflation S.sigma v m) (x₀ m) t := by
      dsimp only [v]; exact powerIterDeflation_apply S x₀ t m
    have hconv_a := norm_powerIter_sub_alignedUnitVec_le_of_abs_le
      (empiricalDeflation S.sigma v m) a σ heig_a ⟨0, hd⟩ htop_pos hB_nonneg hbound_σ
      (hx₀ m hm) hc₀ halign_a t
    have hconv_v' : ‖v' m - empiricalTopEigenvector S v m‖ ≤ 2 * c₀ * r m ^ t := by
      have hr_eq : B / σ ⟨0, hd⟩ = r m := by
        dsimp only [B]; field_simp [htop_pos.ne']
      rw [hr_eq] at hconv_a
      rw [hv'_def, empiricalTopEigenvector_of_lt S v hmd,
        norm_alignedUnitVec_self_sub_eq (v m) (a ⟨0, hd⟩) (S.uStar ⟨m, hmd⟩), hv_eq_m]
      exact hconv_a
    have hfrob_min : ∀ m' ≤ m,
        frobNorm (empiricalDeflation S.sigma v m' - idealDeflation S m') ≤
          (1 / 8 : ℝ) * S.minEigengap (m + 1) := fun m' hm' ↦
      (hfm m' hm').trans (mul_le_mul_of_nonneg_left
        (S.minEigengap_anti (by omega) hd (by omega)) (by norm_num))
    have ht_log_corr : ∀ k' (hk' : k' < m),
        Real.log (2 * correctedGrowthConst S c₀ m) ≤
          (t : ℝ) * Real.log
            ((7 * S.lamStar ⟨k', lt_trans hk' hmd⟩ +
                S.lamStar ⟨k' + 1, Nat.lt_of_le_of_lt hk' hmd⟩) /
              (S.lamStar ⟨k', lt_trans hk' hmd⟩ +
                7 * S.lamStar ⟨k' + 1, Nat.lt_of_le_of_lt hk' hmd⟩)) := by
      intro k' hk'
      have hk'K1 : k' < K - 1 := by omega
      have hk'd : k' < d := lt_trans hk' hmd
      have hk'1d : k' + 1 < d := Nat.lt_of_le_of_lt hk' hmd
      have h0K : 0 < K := by omega
      have hmin_pos : 0 < S.minEigengap K := S.minEigengap_pos h0K hd
      have hmin_le1 : S.minEigengap K ≤ 1 := S.minEigengap_le_one h0K hd
      have hc₀1 : 1 ≤ c₀ := by
        have hcs := abs_real_inner_le_norm (x₀ 0) (empiricalTopEigenvector S v 0)
        rw [hx₀ 0 h0K, norm_empiricalTopEigenvector S v hd, mul_one] at hcs
        calc (1 : ℝ) = c₀ * c₀⁻¹ := (mul_inv_cancel₀ hc₀.ne').symm
          _ ≤ c₀ * 1 := mul_le_mul_of_nonneg_left ((halign 0 h0K).trans hcs) hc₀.le
          _ = c₀ := mul_one c₀
      have hsingle := (Finset.single_le_sum hterm_nonneg
        (Finset.mem_range.mpr hk'K1)).trans ht_sum
      have h8_ge : (8 : ℝ) ≤ (8 : ℝ) ^ (K - 1 - k') := by
        calc (8 : ℝ) = (8 : ℝ) ^ 1 := (pow_one 8).symm
          _ ≤ (8 : ℝ) ^ (K - 1 - k') := pow_le_pow_right₀ (by norm_num) (by omega)
      have hratio_ge : 1 ≤ S.lamStar ⟨k', hk'd⟩ / S.eigengap ⟨k', hk'd⟩ :=
        (one_le_div (S.eigengap_pos ⟨k', hk'd⟩)).mpr (S.eigengap_le_lamStar ⟨k', hk'd⟩)
      have hgap_k'_eq : S.lamStarExt k' - S.lamStarExt (k' + 1) = S.eigengap ⟨k', hk'd⟩ := by
        rw [S.eigengap_eq_sub_lamStarExt ⟨k', hk'd⟩, S.lamStarExt_coe ⟨k', hk'd⟩]
      have hlam_k'1_eq : S.lamStarExt (k' + 1) = S.lamStar ⟨k' + 1, hk'1d⟩ :=
        S.lamStarExt_coe ⟨k' + 1, hk'1d⟩
      have hnum_pos : 0 < S.lamStar ⟨k', hk'd⟩ + 7 * S.lamStar ⟨k' + 1, hk'1d⟩ := by
        linarith [S.lamStar_pos ⟨k', hk'd⟩, S.lamStar_pos ⟨k' + 1, hk'1d⟩]
      have hden_pos : 0 < 7 * S.lamStar ⟨k', hk'd⟩ + S.lamStar ⟨k' + 1, hk'1d⟩ := by
        linarith [S.lamStar_pos ⟨k', hk'd⟩, S.lamStar_pos ⟨k' + 1, hk'1d⟩]
      set rk' : ℝ :=
        (S.lamStar ⟨k', hk'd⟩ + 7 * S.lamStar ⟨k' + 1, hk'1d⟩) /
          (7 * S.lamStar ⟨k', hk'd⟩ + S.lamStar ⟨k' + 1, hk'1d⟩)
      have hrk'_pos : 0 < rk' := div_pos hnum_pos hden_pos
      have hr_single : 8 * rk' ^ t ≤ S.minEigengap K / (140 * c₀) := by
        rw [hgap_k'_eq, S.lamStarExt_coe ⟨k', hk'd⟩, hlam_k'1_eq] at hsingle
        have hmul1 : 8 ≤ (8 : ℝ) ^ (K - 1 - k') *
            (S.lamStar ⟨k', hk'd⟩ / S.eigengap ⟨k', hk'd⟩) := by nlinarith
        have hmul2 := mul_le_mul_of_nonneg_right hmul1 (pow_nonneg hrk'_pos.le t)
        have hr_eq : (7 * S.lamStar ⟨k' + 1, hk'1d⟩ + S.lamStar ⟨k', hk'd⟩) /
            (7 * S.lamStar ⟨k', hk'd⟩ + S.lamStar ⟨k' + 1, hk'1d⟩) = rk' := by
          dsimp only [rk']; ring
        rw [hr_eq] at hsingle
        exact hmul2.trans hsingle
      have hprod_one : (1120 * c₀ / S.minEigengap K) * rk' ^ t ≤ 1 := by
        have hpos_coef : 0 < 140 * c₀ / S.minEigengap K := by positivity
        have h1 := mul_le_mul_of_nonneg_left hr_single hpos_coef.le
        have hlhs : (140 * c₀ / S.minEigengap K) * (8 * rk' ^ t) =
            (1120 * c₀ / S.minEigengap K) * rk' ^ t := by ring
        have hrhs : (140 * c₀ / S.minEigengap K) * (S.minEigengap K / (140 * c₀)) = 1 := by
          field_simp [hc₀.ne', hmin_pos.ne']
        linarith
      have hG_le : 2 * correctedGrowthConst S c₀ m ≤ 1120 * c₀ / S.minEigengap K := by
        rw [correctedGrowthConst_of_lt S c₀ hmd]
        have hfrac_le : S.lamStar ⟨m, hmd⟩ / S.eigengap ⟨m, hmd⟩ ≤ 1 / S.minEigengap K :=
          div_le_div₀ zero_le_one (S.lamStar_le_one ⟨m, hmd⟩) hmin_pos
            (S.minEigengap_le_eigengap hm)
        have hone_le_cdiv : 1 ≤ c₀ / S.minEigengap K :=
          (one_le_div hmin_pos).mpr (hmin_le1.trans hc₀1)
        have hmc : c₀ * (S.lamStar ⟨m, hmd⟩ / S.eigengap ⟨m, hmd⟩) ≤ c₀ / S.minEigengap K :=
          (mul_le_mul_of_nonneg_left hfrac_le hc₀.le).trans_eq (mul_one_div c₀ _)
        calc 2 * (1 + c₀ * (S.lamStar ⟨m, hmd⟩ / S.eigengap ⟨m, hmd⟩))
            ≤ 4 * (c₀ / S.minEigengap K) := by linarith
          _ ≤ 1120 * (c₀ / S.minEigengap K) :=
              mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hc₀.le hmin_pos.le)
          _ = 1120 * c₀ / S.minEigengap K := by ring
      have h2G_pos : 0 < 2 * correctedGrowthConst S c₀ m :=
        mul_pos zero_lt_two (correctedGrowthConst_pos S hc₀.le m)
      have h2G_pow : 2 * correctedGrowthConst S c₀ m ≤ (rk'⁻¹) ^ t := by
        have hmul := (mul_le_mul_of_nonneg_right hG_le (pow_nonneg hrk'_pos.le t)).trans hprod_one
        calc 2 * correctedGrowthConst S c₀ m
            = (2 * correctedGrowthConst S c₀ m * rk' ^ t) * (rk'⁻¹) ^ t := by
              rw [inv_pow]; field_simp [hrk'_pos.ne']
          _ ≤ 1 * (rk'⁻¹) ^ t := mul_le_mul_of_nonneg_right hmul (by positivity)
          _ = (rk'⁻¹) ^ t := one_mul _
      have hrk'_inv : rk'⁻¹ =
          (7 * S.lamStar ⟨k', hk'd⟩ + S.lamStar ⟨k' + 1, hk'1d⟩) /
            (S.lamStar ⟨k', hk'd⟩ + 7 * S.lamStar ⟨k' + 1, hk'1d⟩) := by
        dsimp only [rk']; rw [inv_div]
      rw [← hrk'_inv]
      exact (Real.log_le_log h2G_pos h2G_pow).trans_eq (Real.log_pow rk'⁻¹ t)
    have hpw_m := pw_top_eig_diff_corrected S v x₀ t hmd
      (fun k' _ ↦ powerIterDeflation_apply S x₀ t k')
      (fun k' hk' ↦ (hx₀ k' (lt_of_le_of_lt hk' hm)).le)
      hc₀ (fun k' hk' ↦ halign k' (lt_of_le_of_lt hk' hm))
      hfrob_min ht_log_corr
    have htail_m := sum_filter_gt_lamStar_pow_le S hmd ht_tail
    have hcoef_nn : 0 ≤ 11 * c₀ ^ 2 / (2 * S.eigengap ⟨m, hmd⟩ ^ 2) := by positivity
    have htail_mul := mul_le_mul_of_nonneg_left htail_m hcoef_nn
    have hgap_ne : S.eigengap ⟨m, hmd⟩ ≠ 0 := (S.eigengap_pos ⟨m, hmd⟩).ne'
    have htail_simp :
        (11 * c₀ ^ 2 / (2 * S.eigengap ⟨m, hmd⟩ ^ 2)) *
            (2 * (S.lamStarExt (m + 1) / S.lamStar ⟨m, hmd⟩) ^ (2 * t)) =
          (11 * c₀ ^ 2 / S.eigengap ⟨m, hmd⟩ ^ 2) *
            (S.lamStarExt (m + 1) / S.lamStar ⟨m, hmd⟩) ^ (2 * t) := by
      field_simp [hgap_ne]
    have hspec_le :
        spectralNorm (empiricalDeflation S.sigma v m - idealDeflation S m) ^ 2 /
            S.lamStar ⟨m, hmd⟩ ^ 2 ≤
          (frobNorm (empiricalDeflation S.sigma v m - idealDeflation S m) /
              S.lamStar ⟨m, hmd⟩) ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (spectralNorm_nonneg _) (spectralNorm_le_frobNorm _) 2) (sq_nonneg _)
    refine ⟨hconv_v', ?_⟩
    linarith [mul_le_mul_of_nonneg_left hspec_le (by norm_num : (0 : ℝ) ≤ 24 / 5), htail_mul,
      htail_simp]
  have hind : ∀ k < K,
      (∀ m ≤ k, frobNorm (empiricalDeflation S.sigma v m - idealDeflation S m) ≤
        (1 / 8 : ℝ) * S.minEigengap K) ∧
      frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) ≤
        ∑ k' ∈ Finset.range k, (8 : ℝ) ^ (k - 1 - k') * b k' := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨fun m hm ↦ ?_, ?_⟩
      · obtain rfl : m = 0 := Nat.le_zero.mp hm
        simp only [empiricalDeflation_zero, idealDeflation_zero, sub_self, frobNorm_zero]
        exact mul_nonneg (by norm_num) (S.minEigengap_nonneg K)
      · simp [empiricalDeflation_zero, idealDeflation_zero]
    | succ k ih =>
      intro hk1
      have hkK : k < K := Nat.lt_of_succ_lt hk1
      have hkd : k < d := lt_of_lt_of_le hkK hK
      have hkp1_d : k + 1 < d := lt_of_lt_of_le hk1 hK
      obtain ⟨hfm_k, hsum_k⟩ := ih hkK
      obtain ⟨hconv_k, hu_k_sq⟩ := hpw_step k hkK hfm_k
      have hb_single : k ∈ Finset.range (K - 1) := Finset.mem_range.mpr (by omega)
      have hsingle := Finset.single_le_sum hterm_nonneg hb_single
      have hk_single_le : (8 : ℝ) ^ (K - 1 - k) *
          (S.lamStarExt k / (S.lamStarExt k - S.lamStarExt (k + 1))) *
          ((7 * S.lamStarExt (k + 1) + S.lamStarExt k) /
            (7 * S.lamStarExt k + S.lamStarExt (k + 1))) ^ t ≤
          S.minEigengap K / (140 * c₀) := hsingle.trans ht_sum
      have h8_ge : (8 : ℝ) ≤ (8 : ℝ) ^ (K - 1 - k) := by
        calc (8 : ℝ) = (8 : ℝ) ^ 1 := (pow_one 8).symm
          _ ≤ (8 : ℝ) ^ (K - 1 - k) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
      have hratio_ge : 1 ≤ S.lamStar ⟨k, hkd⟩ / S.eigengap ⟨k, hkd⟩ :=
        (one_le_div (S.eigengap_pos ⟨k, hkd⟩)).mpr (S.eigengap_le_lamStar ⟨k, hkd⟩)
      have hrm_eq : r k = (7 * S.lamStarExt (k + 1) + S.lamStarExt k) /
          (7 * S.lamStarExt k + S.lamStarExt (k + 1)) := by
        dsimp only [r]; simp [hkd, S.lamStarExt_coe ⟨k, hkd⟩]
      have hgap_k_eq : S.lamStarExt k - S.lamStarExt (k + 1) = S.eigengap ⟨k, hkd⟩ := by
        rw [S.eigengap_eq_sub_lamStarExt ⟨k, hkd⟩, S.lamStarExt_coe ⟨k, hkd⟩]
      have hrk_nonneg : 0 ≤ r k := by
        dsimp only [r]; simp only [hkd, dite_true]
        exact div_nonneg
          (by linarith [S.lamStar_pos ⟨k, hkd⟩, S.lamStarExt_nonneg (k + 1)])
          (by linarith [S.lamStar_pos ⟨k, hkd⟩, S.lamStarExt_nonneg (k + 1)])
      have hrk_pow_le : 8 * r k ^ t ≤ S.minEigengap K / (140 * c₀) := by
        rw [hgap_k_eq] at hk_single_le
        simp only [S.lamStarExt_coe ⟨k, hkd⟩] at hk_single_le
        have hmul1 : 8 ≤ (8 : ℝ) ^ (K - 1 - k) * (S.lamStar ⟨k, hkd⟩ / S.eigengap ⟨k, hkd⟩) :=
          by nlinarith
        have hmul2 := mul_le_mul_of_nonneg_right hmul1 (pow_nonneg hrk_nonneg t)
        rw [hrm_eq] at hmul2
        simp only [S.lamStarExt_coe ⟨k, hkd⟩] at hmul2
        rw [hrm_eq]
        simp only [S.lamStarExt_coe ⟨k, hkd⟩]
        exact hmul2.trans hk_single_le
      have hmin_le_one : S.minEigengap K ≤ 1 := S.minEigengap_le_one (by omega) (by omega)
      have hc0_rk_le : 2 * c₀ * r k ^ t ≤ 1 / 6 := by
        have h1 : 8 * r k ^ t ≤ 1 / (140 * c₀) :=
          hrk_pow_le.trans (div_le_div_of_nonneg_right hmin_le_one (by positivity))
        have h2 : 8 * (140 * c₀) * r k ^ t ≤ 1 := by
          have := (le_div_iff₀ (by positivity : 0 < 140 * c₀)).mp h1
          linarith
        linarith
      have hδ'_le : ‖v' k - empiricalTopEigenvector S v k‖ ≤ 1 / 6 := hconv_k.trans hc0_rk_le
      have hv'_unit : ‖v' k‖ = 1 := by
        have hv_eq_k : v k = powerIter (empiricalDeflation S.sigma v k) (x₀ k) t := by
          dsimp only [v]; exact powerIterDeflation_apply S x₀ t k
        rw [hv'_def, norm_alignedUnitVec, hv_eq_k]
        have htop_pos := deflatedTopEigenvalue_pos S v hkd
          ((hfm_k k le_rfl).trans (mul_le_mul_of_nonneg_left
            (S.minEigengap_le_eigengap (j := ⟨k, hkd⟩) hkK) (by norm_num)))
        have hne : powerIterUnnorm (empiricalDeflation S.sigma v k) (x₀ k) t ≠ 0 := by
          intro hz
          have hge := norm_powerIterUnnorm_ge_of_eigenvector
            (isHermitian_empiricalDeflation S.isHermitian_sigma v k) (x₀ k)
            (toEuclideanLin_empiricalTopEigenvector S v hkd)
            (norm_empiricalTopEigenvector S v hkd) htop_pos.le t
          rw [hz, norm_zero] at hge
          have hmul := mul_le_mul_of_nonneg_left (halign k hkK) (pow_nonneg htop_pos.le t)
          have hpos : 0 < empiricalTopEigenvalue S v (Nat.zero_lt_of_lt hkd) k ^ t * c₀⁻¹ :=
            mul_pos (pow_pos htop_pos t) (inv_pos.mpr hc₀)
          linarith
        exact norm_powerIter _ hne (Or.inr (hx₀ k hkK))
      have hstep_frob := frobNorm_empiricalDeflation_sub_idealDeflation_succ_le_of_unit
        S v' hkd hv'_unit (by simpa [empiricalPcaError_def, hu_eq hkd] using hδ'_le)
      simp only [hdef_eq, hu_eq hkd, empiricalPcaError_def] at hstep_frob
      set Δk := frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k)
      have hΔk_nn : 0 ≤ Δk := frobNorm_nonneg _
      have hu_lin :
          ‖empiricalTopEigenvector S v k - S.uStar ⟨k, hkd⟩‖ ≤
            Real.sqrt (24 / 5 : ℝ) * (Δk / S.lamStar ⟨k, hkd⟩) +
              Real.sqrt 11 * (c₀ / S.eigengap ⟨k, hkd⟩) *
                (S.lamStarExt (k + 1) / S.lamStar ⟨k, hkd⟩) ^ t := by
        have h1 : Real.sqrt (‖empiricalTopEigenvector S v k - S.uStar ⟨k, hkd⟩‖ ^ 2) ≤
            Real.sqrt ((24 / 5 : ℝ) * (Δk / S.lamStar ⟨k, hkd⟩) ^ 2) +
              Real.sqrt ((11 * c₀ ^ 2 / S.eigengap ⟨k, hkd⟩ ^ 2) *
                (S.lamStarExt (k + 1) / S.lamStar ⟨k, hkd⟩) ^ (2 * t)) :=
          (Real.sqrt_le_sqrt hu_k_sq).trans (sqrt_add_le_add_sqrt (by positivity)
            (mul_nonneg (by positivity) (pow_nonneg
              (div_nonneg (S.lamStarExt_nonneg _) (S.lamStar_pos _).le) (2 * t))))
        rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (div_nonneg hΔk_nn (S.lamStar_pos ⟨k, hkd⟩).le),
          Real.sqrt_mul (by positivity)] at h1
        have hsq1 : Real.sqrt (11 * c₀ ^ 2 / S.eigengap ⟨k, hkd⟩ ^ 2) =
            Real.sqrt 11 * (c₀ / S.eigengap ⟨k, hkd⟩) := by
          rw [show 11 * c₀ ^ 2 / S.eigengap ⟨k, hkd⟩ ^ 2 =
              11 * (c₀ / S.eigengap ⟨k, hkd⟩) ^ 2 by ring,
            Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (div_nonneg hc₀.le (S.eigengap_pos ⟨k, hkd⟩).le)]
        have hsq2 : Real.sqrt ((S.lamStarExt (k + 1) / S.lamStar ⟨k, hkd⟩) ^ (2 * t)) =
            (S.lamStarExt (k + 1) / S.lamStar ⟨k, hkd⟩) ^ t := by
          rw [mul_comm 2 t, pow_mul,
            Real.sqrt_sq (pow_nonneg (div_nonneg (S.lamStarExt_nonneg _)
              (S.lamStar_pos _).le) t)]
        rw [hsq1, hsq2] at h1
        exact h1
      have hlamk_nn : 0 ≤ S.lamStar ⟨k, hkd⟩ := (S.lamStar_pos ⟨k, hkd⟩).le
      have hlamk_ne : S.lamStar ⟨k, hkd⟩ ≠ 0 := (S.lamStar_pos ⟨k, hkd⟩).ne'
      have h2u :
          2 * S.lamStar ⟨k, hkd⟩ * ‖empiricalTopEigenvector S v k - S.uStar ⟨k, hkd⟩‖ ≤
            5 * Δk +
              S.lamStar ⟨k, hkd⟩ *
                ((7 * c₀ / S.eigengap ⟨k, hkd⟩) *
                  (S.lamStarExt (k + 1) / S.lamStar ⟨k, hkd⟩) ^ t) := by
        have hmul := mul_le_mul_of_nonneg_left hu_lin (by positivity : 0 ≤ 2 * S.lamStar ⟨k, hkd⟩)
        have hterm1 :
            2 * S.lamStar ⟨k, hkd⟩ * (Real.sqrt (24 / 5 : ℝ) * (Δk / S.lamStar ⟨k, hkd⟩)) ≤
              5 * Δk := by
          have heq :
              2 * S.lamStar ⟨k, hkd⟩ * (Real.sqrt (24 / 5 : ℝ) * (Δk / S.lamStar ⟨k, hkd⟩)) =
                (2 * Real.sqrt (24 / 5 : ℝ)) * Δk := by field_simp [hlamk_ne]
          rw [heq]; exact mul_le_mul_of_nonneg_right (by linarith) hΔk_nn
        have hterm2 : 2 * S.lamStar ⟨k, hkd⟩ * (Real.sqrt 11 * (c₀ / S.eigengap ⟨k, hkd⟩) *
            (S.lamStarExt (k + 1) / S.lamStar ⟨k, hkd⟩) ^ t) ≤
            S.lamStar ⟨k, hkd⟩ * ((7 * c₀ / S.eigengap ⟨k, hkd⟩) *
              (S.lamStarExt (k + 1) / S.lamStar ⟨k, hkd⟩) ^ t) := by
          have hrnn : 0 ≤ (c₀ / S.eigengap ⟨k, hkd⟩) *
              (S.lamStarExt (k + 1) / S.lamStar ⟨k, hkd⟩) ^ t :=
            mul_nonneg (div_nonneg hc₀.le (S.eigengap_pos ⟨k, hkd⟩).le)
              (pow_nonneg (div_nonneg (S.lamStarExt_nonneg _) hlamk_nn) t)
          calc 2 * S.lamStar ⟨k, hkd⟩ * (Real.sqrt 11 * (c₀ / S.eigengap ⟨k, hkd⟩) *
                (S.lamStarExt (k + 1) / S.lamStar ⟨k, hkd⟩) ^ t)
              = S.lamStar ⟨k, hkd⟩ * ((2 * Real.sqrt 11) * ((c₀ / S.eigengap ⟨k, hkd⟩) *
                  (S.lamStarExt (k + 1) / S.lamStar ⟨k, hkd⟩) ^ t)) := by ring
            _ ≤ S.lamStar ⟨k, hkd⟩ * (7 * ((c₀ / S.eigengap ⟨k, hkd⟩) *
                  (S.lamStarExt (k + 1) / S.lamStar ⟨k, hkd⟩) ^ t)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hrnn) hlamk_nn
            _ = S.lamStar ⟨k, hkd⟩ * ((7 * c₀ / S.eigengap ⟨k, hkd⟩) *
                  (S.lamStarExt (k + 1) / S.lamStar ⟨k, hkd⟩) ^ t) := by ring
        linarith [hmul]
      have hsucc_sum :
          frobNorm (empiricalDeflation S.sigma v (k + 1) - idealDeflation S (k + 1)) ≤
            ∑ k' ∈ Finset.range (k + 1), (8 : ℝ) ^ (k - k') * b k' := by
        have hstep8 :
            frobNorm (empiricalDeflation S.sigma v (k + 1) - idealDeflation S (k + 1)) ≤
              8 * Δk + b k := by
          have hbk : b k = 5 * S.lamStar ⟨k, hkd⟩ * ‖v' k - empiricalTopEigenvector S v k‖ +
              S.lamStar ⟨k, hkd⟩ * ((7 * c₀ / S.eigengap ⟨k, hkd⟩) *
                (S.lamStarExt (k + 1) / S.lamStar ⟨k, hkd⟩) ^ t) := by
            dsimp only [b]; simp [hkd]; ring
          linarith [hstep_frob, h2u]
        have h8sum : 8 * Δk ≤ ∑ k' ∈ Finset.range k, (8 : ℝ) ^ (k - k') * b k' := by
          have hmul := mul_le_mul_of_nonneg_left hsum_k (by norm_num : (0 : ℝ) ≤ 8)
          rw [Finset.mul_sum] at hmul
          refine hmul.trans_eq (Finset.sum_congr rfl fun k' hk' ↦ ?_)
          have hk'lt : k' < k := Finset.mem_range.mp hk'
          rw [← mul_assoc, ← pow_succ', show k - 1 - k' + 1 = k - k' by omega]
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
        linarith
      have hsum_bound :
          ∑ k' ∈ Finset.range (k + 1), (8 : ℝ) ^ (k - k') * b k' ≤
            (1 / 8 : ℝ) * S.minEigengap K := by
        have hterm_le : ∀ k' ∈ Finset.range (k + 1),
            (8 : ℝ) ^ (k - k') * b k' ≤
              17 * c₀ * ((8 : ℝ) ^ (K - 1 - k') *
                (S.lamStarExt k' / (S.lamStarExt k' - S.lamStarExt (k' + 1))) *
                ((7 * S.lamStarExt (k' + 1) + S.lamStarExt k') /
                  (7 * S.lamStarExt k' + S.lamStarExt (k' + 1))) ^ t) := by
          intro k' hk'
          have hk'k : k' < k + 1 := Finset.mem_range.mp hk'
          have hk'K : k' < K := lt_of_lt_of_le hk'k hk1.le
          have hk'd : k' < d := lt_of_lt_of_le hk'K hK
          have hk'1_d : k' + 1 < d := by omega
          have hconv_k' := (hpw_step k' hk'K fun m' hm' ↦ hfm_k m' (by omega)).1
          have hgap_k' : frobNorm (empiricalDeflation S.sigma v k' - idealDeflation S k') ≤
              (1 / 8 : ℝ) * S.eigengap ⟨k', hk'd⟩ :=
            (hfm_k k' (by omega)).trans (mul_le_mul_of_nonneg_left
              (S.minEigengap_le_eigengap (j := ⟨k', hk'd⟩) hk'K) (by norm_num))
          have hstar_k' := (deflatedRatio_le_weighted S v hk'd hgap_k').2.2.1
          have hr_k'_eq : r k' = (7 * S.lamStarExt (k' + 1) + S.lamStarExt k') /
              (7 * S.lamStarExt k' + S.lamStarExt (k' + 1)) := by
            dsimp only [r]; simp [hk'd, S.lamStarExt_coe ⟨k', hk'd⟩]
          have hstar_pow : (S.lamStarExt (k' + 1) / S.lamStar ⟨k', hk'd⟩) ^ t ≤ r k' ^ t := by
            refine pow_le_pow_left₀
              (div_nonneg (S.lamStarExt_nonneg _) (S.lamStar_pos _).le) ?_ t
            dsimp only [r]; simp only [hk'd, dite_true]; exact hstar_k'
          have hinv_gap : (1 : ℝ) ≤ (S.eigengap ⟨k', hk'd⟩)⁻¹ :=
            (one_le_inv₀ (S.eigengap_pos ⟨k', hk'd⟩)).mpr (S.eigengap_le_one _)
          have hrk'_nn : 0 ≤ r k' := by
            dsimp only [r]; simp only [hk'd, dite_true]
            exact div_nonneg
              (by linarith [S.lamStar_pos ⟨k', hk'd⟩, S.lamStarExt_nonneg (k' + 1)])
              (by linarith [S.lamStar_pos ⟨k', hk'd⟩, S.lamStarExt_nonneg (k' + 1)])
          have hconv_gap : ‖v' k' - empiricalTopEigenvector S v k'‖ ≤
              (2 * c₀ / S.eigengap ⟨k', hk'd⟩) * r k' ^ t := by
            calc ‖v' k' - empiricalTopEigenvector S v k'‖
                ≤ 2 * c₀ * r k' ^ t := hconv_k'
              _ = (2 * c₀ * 1) * r k' ^ t := by ring
              _ ≤ (2 * c₀ * (S.eigengap ⟨k', hk'd⟩)⁻¹) * r k' ^ t :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_gap (by positivity))
                    (pow_nonneg hrk'_nn t)
              _ = (2 * c₀ / S.eigengap ⟨k', hk'd⟩) * r k' ^ t := by ring
          have hbk'_le : b k' ≤ S.lamStar ⟨k', hk'd⟩ * (17 * c₀ / S.eigengap ⟨k', hk'd⟩) *
              r k' ^ t := by
            dsimp only [b]; simp only [hk'd, dite_true]
            have h1 : 5 * ‖v' k' - empiricalTopEigenvector S v k'‖ +
                (7 * c₀ / S.eigengap ⟨k', hk'd⟩) *
                  (S.lamStarExt (k' + 1) / S.lamStar ⟨k', hk'd⟩) ^ t ≤
                (17 * c₀ / S.eigengap ⟨k', hk'd⟩) * r k' ^ t := by
              have h2 := mul_le_mul_of_nonneg_left hstar_pow
                (div_nonneg (by positivity : 0 ≤ 7 * c₀) (S.eigengap_pos ⟨k', hk'd⟩).le)
              calc 5 * ‖v' k' - empiricalTopEigenvector S v k'‖ +
                    (7 * c₀ / S.eigengap ⟨k', hk'd⟩) *
                      (S.lamStarExt (k' + 1) / S.lamStar ⟨k', hk'd⟩) ^ t
                  ≤ 5 * ((2 * c₀ / S.eigengap ⟨k', hk'd⟩) * r k' ^ t) +
                      (7 * c₀ / S.eigengap ⟨k', hk'd⟩) * r k' ^ t := by linarith
                _ = (17 * c₀ / S.eigengap ⟨k', hk'd⟩) * r k' ^ t := by ring
            calc S.lamStar ⟨k', hk'd⟩ * (5 * ‖v' k' - empiricalTopEigenvector S v k'‖ +
                  (7 * c₀ / S.eigengap ⟨k', hk'd⟩) *
                    (S.lamStarExt (k' + 1) / S.lamStar ⟨k', hk'd⟩) ^ t)
                ≤ S.lamStar ⟨k', hk'd⟩ * ((17 * c₀ / S.eigengap ⟨k', hk'd⟩) * r k' ^ t) :=
                  mul_le_mul_of_nonneg_left h1 (S.lamStar_pos ⟨k', hk'd⟩).le
              _ = S.lamStar ⟨k', hk'd⟩ * (17 * c₀ / S.eigengap ⟨k', hk'd⟩) * r k' ^ t := by ring
          have hb_nn : 0 ≤ b k' := by
            dsimp only [b]; simp only [hk'd, dite_true]
            exact mul_nonneg (S.lamStar_pos _).le (add_nonneg (mul_nonneg (by norm_num)
              (norm_nonneg _)) (mul_nonneg (div_nonneg (by positivity) (S.eigengap_pos _).le)
                (pow_nonneg (div_nonneg (S.lamStarExt_nonneg _) (S.lamStar_pos _).le) t)))
          have h8_le : (8 : ℝ) ^ (k - k') ≤ (8 : ℝ) ^ (K - 1 - k') :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hgap_k'_eq : S.lamStarExt k' - S.lamStarExt (k' + 1) = S.eigengap ⟨k', hk'd⟩ := by
            rw [S.eigengap_eq_sub_lamStarExt ⟨k', hk'd⟩, S.lamStarExt_coe ⟨k', hk'd⟩]
          calc (8 : ℝ) ^ (k - k') * b k'
              ≤ (8 : ℝ) ^ (K - 1 - k') *
                  (S.lamStar ⟨k', hk'd⟩ * (17 * c₀ / S.eigengap ⟨k', hk'd⟩) * r k' ^ t) :=
                mul_le_mul h8_le hbk'_le hb_nn (by positivity)
            _ = 17 * c₀ * ((8 : ℝ) ^ (K - 1 - k') *
                  (S.lamStarExt k' / (S.lamStarExt k' - S.lamStarExt (k' + 1))) *
                  ((7 * S.lamStarExt (k' + 1) + S.lamStarExt k') /
                    (7 * S.lamStarExt k' + S.lamStarExt (k' + 1))) ^ t) := by
                rw [hr_k'_eq, hgap_k'_eq, S.lamStarExt_coe ⟨k', hk'd⟩]; ring
        have hsum1 := Finset.sum_le_sum hterm_le
        have hsub_sum : Finset.range (k + 1) ⊆ Finset.range (K - 1) := fun x hx ↦
          Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega)
        have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg hsub_sum fun i hi _ ↦ hterm_nonneg i hi
        have hcomb : ∑ k' ∈ Finset.range (k + 1), (8 : ℝ) ^ (k - k') * b k' ≤
            17 * c₀ * (S.minEigengap K / (140 * c₀)) := by
          calc ∑ k' ∈ Finset.range (k + 1), (8 : ℝ) ^ (k - k') * b k'
              ≤ 17 * c₀ * ∑ k' ∈ Finset.range (k + 1), _ := by
                rw [Finset.mul_sum]; exact hsum1
            _ ≤ 17 * c₀ * ∑ k' ∈ Finset.range (K - 1), _ :=
                mul_le_mul_of_nonneg_left hsum2 (by positivity)
            _ ≤ 17 * c₀ * (S.minEigengap K / (140 * c₀)) :=
                mul_le_mul_of_nonneg_left ht_sum (by positivity)
        have hsimp : 17 * c₀ * (S.minEigengap K / (140 * c₀)) =
            (17 / 140 : ℝ) * S.minEigengap K := by
          field_simp [hc₀.ne']
        rw [hsimp] at hcomb
        exact hcomb.trans (mul_le_mul_of_nonneg_right (by norm_num) (S.minEigengap_nonneg K))
      refine ⟨fun m hm ↦ ?_, ?_⟩
      · by_cases hmk : m ≤ k
        · exact hfm_k m hmk
        · have hm_eq : m = k + 1 := by omega
          subst hm_eq
          exact hsucc_sum.trans hsum_bound
      · simpa only [Nat.add_sub_cancel] using hsucc_sum
  intro k hkK
  have hk : k < d := lt_of_lt_of_le hkK hK
  obtain ⟨hfm_k, hsum_k⟩ := hind k hkK
  obtain ⟨hconv_k, hu_k_sq⟩ := hpw_step k hkK hfm_k
  have hu_lin :
      ‖empiricalTopEigenvector S v k - S.uStar ⟨k, hk⟩‖ ≤
        3 * (frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) /
            S.lamStar ⟨k, hk⟩) +
          (4 * c₀ / S.eigengap ⟨k, hk⟩) *
            (S.lamStarExt (k + 1) / S.lamStar ⟨k, hk⟩) ^ t := by
    have h1 : ‖empiricalTopEigenvector S v k - S.uStar ⟨k, hk⟩‖ ≤
        Real.sqrt (24 / 5 : ℝ) *
            (frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) / S.lamStar ⟨k, hk⟩) +
          Real.sqrt 11 * (c₀ / S.eigengap ⟨k, hk⟩) *
            (S.lamStarExt (k + 1) / S.lamStar ⟨k, hk⟩) ^ t := by
      have h0 := (Real.sqrt_le_sqrt hu_k_sq).trans
        (sqrt_add_le_add_sqrt (by positivity)
          (mul_nonneg (by positivity) (pow_nonneg
            (div_nonneg (S.lamStarExt_nonneg _) (S.lamStar_pos _).le) (2 * t))))
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (div_nonneg (frobNorm_nonneg _) (S.lamStar_pos ⟨k, hk⟩).le),
        Real.sqrt_mul (by positivity)] at h0
      have hsq1 : Real.sqrt (11 * c₀ ^ 2 / S.eigengap ⟨k, hk⟩ ^ 2) =
          Real.sqrt 11 * (c₀ / S.eigengap ⟨k, hk⟩) := by
        rw [show 11 * c₀ ^ 2 / S.eigengap ⟨k, hk⟩ ^ 2 =
            11 * (c₀ / S.eigengap ⟨k, hk⟩) ^ 2 by ring,
          Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (div_nonneg hc₀.le (S.eigengap_pos ⟨k, hk⟩).le)]
      have hsq2 : Real.sqrt ((S.lamStarExt (k + 1) / S.lamStar ⟨k, hk⟩) ^ (2 * t)) =
          (S.lamStarExt (k + 1) / S.lamStar ⟨k, hk⟩) ^ t := by
        rw [mul_comm 2 t, pow_mul,
          Real.sqrt_sq (pow_nonneg (div_nonneg (S.lamStarExt_nonneg _) (S.lamStar_pos _).le) t)]
      rwa [hsq1, hsq2] at h0
    have h3 : Real.sqrt (24 / 5 : ℝ) ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h4 : Real.sqrt 11 ≤ 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hnn1 : 0 ≤ frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) /
        S.lamStar ⟨k, hk⟩ := div_nonneg (frobNorm_nonneg _) (S.lamStar_pos _).le
    have hnn2 : 0 ≤ (c₀ / S.eigengap ⟨k, hk⟩) *
        (S.lamStarExt (k + 1) / S.lamStar ⟨k, hk⟩) ^ t :=
      mul_nonneg (div_nonneg hc₀.le (S.eigengap_pos _).le)
        (pow_nonneg (div_nonneg (S.lamStarExt_nonneg _) (S.lamStar_pos _).le) t)
    calc ‖empiricalTopEigenvector S v k - S.uStar ⟨k, hk⟩‖
        ≤ Real.sqrt (24 / 5 : ℝ) *
            (frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) / S.lamStar ⟨k, hk⟩) +
          Real.sqrt 11 * ((c₀ / S.eigengap ⟨k, hk⟩) *
            (S.lamStarExt (k + 1) / S.lamStar ⟨k, hk⟩) ^ t) := by
          simpa only [mul_assoc] using h1
      _ ≤ 3 * (frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) /
              S.lamStar ⟨k, hk⟩) +
            4 * ((c₀ / S.eigengap ⟨k, hk⟩) *
              (S.lamStarExt (k + 1) / S.lamStar ⟨k, hk⟩) ^ t) :=
          add_le_add (mul_le_mul_of_nonneg_right h3 hnn1) (mul_le_mul_of_nonneg_right h4 hnn2)
      _ = 3 * (frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) /
              S.lamStar ⟨k, hk⟩) +
            (4 * c₀ / S.eigengap ⟨k, hk⟩) *
              (S.lamStarExt (k + 1) / S.lamStar ⟨k, hk⟩) ^ t := by ring
  have hlamk_pos : 0 < S.lamStar ⟨k, hk⟩ := S.lamStar_pos ⟨k, hk⟩
  have hsum_lam :
      3 * (frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) / S.lamStar ⟨k, hk⟩) ≤
        3 * ∑ k' ∈ Finset.range k,
          (8 : ℝ) ^ (k - k') * (S.lamStarExt k' / S.lamStar ⟨k, hk⟩) *
            (5 * ‖v' k' - empiricalTopEigenvector S v k'‖ +
              (7 * c₀ / (S.lamStarExt k' - S.lamStarExt (k' + 1))) *
                (S.lamStarExt (k' + 1) / S.lamStarExt k') ^ t) := by
    have hdiv := div_le_div_of_nonneg_right hsum_k hlamk_pos.le
    rw [Finset.sum_div] at hdiv
    refine mul_le_mul_of_nonneg_left (hdiv.trans (Finset.sum_le_sum fun k' hk' ↦ ?_)) (by norm_num)
    have hk'lt : k' < k := Finset.mem_range.mp hk'
    have hk'd : k' < d := lt_trans hk'lt hk
    have hbk'_nn : 0 ≤ b k' := by
      dsimp only [b]; simp only [hk'd, dite_true]
      exact mul_nonneg (S.lamStar_pos _).le (add_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))
        (mul_nonneg (div_nonneg (by positivity) (S.eigengap_pos _).le)
          (pow_nonneg (div_nonneg (S.lamStarExt_nonneg _) (S.lamStar_pos _).le) t)))
    have hpow_le : (8 : ℝ) ^ (k - 1 - k') ≤ (8 : ℝ) ^ (k - k') :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hgap_k'_eq : S.lamStarExt k' - S.lamStarExt (k' + 1) = S.eigengap ⟨k', hk'd⟩ := by
      rw [S.eigengap_eq_sub_lamStarExt ⟨k', hk'd⟩, S.lamStarExt_coe ⟨k', hk'd⟩]
    calc (8 : ℝ) ^ (k - 1 - k') * b k' / S.lamStar ⟨k, hk⟩
        ≤ (8 : ℝ) ^ (k - k') * b k' / S.lamStar ⟨k, hk⟩ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_le hbk'_nn) hlamk_pos.le
      _ = (8 : ℝ) ^ (k - k') * (S.lamStarExt k' / S.lamStar ⟨k, hk⟩) *
            (5 * ‖v' k' - empiricalTopEigenvector S v k'‖ +
              (7 * c₀ / (S.lamStarExt k' - S.lamStarExt (k' + 1))) *
                (S.lamStarExt (k' + 1) / S.lamStarExt k') ^ t) := by
          dsimp only [b]; simp only [hk'd, dite_true]
          rw [hgap_k'_eq, S.lamStarExt_coe ⟨k', hk'd⟩]; ring
  have hlast_v' :
      ‖v' k - empiricalTopEigenvector S v k‖ +
          (4 * c₀ / S.eigengap ⟨k, hk⟩) * (S.lamStarExt (k + 1) / S.lamStar ⟨k, hk⟩) ^ t ≤
        3 * ((8 : ℝ) ^ (k - k) * (S.lamStarExt k / S.lamStar ⟨k, hk⟩) *
          (5 * ‖v' k - empiricalTopEigenvector S v k‖ +
            (7 * c₀ / (S.lamStarExt k - S.lamStarExt (k + 1))) *
              (S.lamStarExt (k + 1) / S.lamStarExt k) ^ t)) := by
    have hgap_k_eq : S.lamStarExt k - S.lamStarExt (k + 1) = S.eigengap ⟨k, hk⟩ := by
      rw [S.eigengap_eq_sub_lamStarExt ⟨k, hk⟩, S.lamStarExt_coe ⟨k, hk⟩]
    rw [hgap_k_eq, S.lamStarExt_coe ⟨k, hk⟩, Nat.sub_self, pow_zero, one_mul,
      div_self hlamk_pos.ne', one_mul]
    have h1 : 0 ≤ ‖v' k - empiricalTopEigenvector S v k‖ := norm_nonneg _
    have h2 : 0 ≤ (c₀ / S.eigengap ⟨k, hk⟩) * (S.lamStarExt (k + 1) / S.lamStar ⟨k, hk⟩) ^ t :=
      mul_nonneg (div_nonneg hc₀.le (S.eigengap_pos _).le)
        (pow_nonneg (div_nonneg (S.lamStarExt_nonneg _) hlamk_pos.le) t)
    simp only [mul_div_assoc] at h2 ⊢
    linarith
  have hbound_v' :
      ‖v' k - S.uStar ⟨k, hk⟩‖ ≤
        3 * ∑ k' ∈ Finset.range (k + 1),
          (8 : ℝ) ^ (k - k') * (S.lamStarExt k' / S.lamStar ⟨k, hk⟩) *
            (5 * ‖v' k' - empiricalTopEigenvector S v k'‖ +
              (7 * c₀ / (S.lamStarExt k' - S.lamStarExt (k' + 1))) *
                (S.lamStarExt (k' + 1) / S.lamStarExt k') ^ t) := by
    have htri := norm_sub_le_norm_sub_add_norm_sub (v' k) (empiricalTopEigenvector S v k)
      (S.uStar ⟨k, hk⟩)
    rw [add_comm ‖v' k - empiricalTopEigenvector S v k‖] at htri
    rw [Finset.sum_range_succ, mul_add]
    linarith [htri, hu_lin, hsum_lam, hlast_v']
  have halign_uStar_le :
      ‖alignedUnitVec (v k) (S.uStar ⟨k, hk⟩) - S.uStar ⟨k, hk⟩‖ ≤ ‖v' k - S.uStar ⟨k, hk⟩‖ := by
    rw [hv'_def]
    by_cases hsign : 0 ≤ ⟪v k, empiricalTopEigenvector S v k⟫
    · rw [alignedUnitVec_eq_self_of_inner_nonneg hsign]
      simpa only [one_smul] using norm_alignedUnitVec_sub_le (v k) (S.uStar ⟨k, hk⟩) (Or.inl rfl)
    · have hneg : alignedUnitVec (v k) (empiricalTopEigenvector S v k) = (-1 : ℝ) • v k := by
        rw [alignedUnitVec_def, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hsign), neg_one_smul]
      rw [hneg]
      exact norm_alignedUnitVec_sub_le (v k) (S.uStar ⟨k, hk⟩) (Or.inr rfl)
  have hbound_lit :
      ‖v k - S.uStar ⟨k, hk⟩‖ ≤
        3 * ∑ k' ∈ Finset.range (k + 1),
          (8 : ℝ) ^ (k - k') * (S.lamStarExt k' / S.lamStar ⟨k, hk⟩) *
            (5 * ‖empiricalPcaError S v k'‖ +
              (7 * c₀ / (S.lamStarExt k' - S.lamStarExt (k' + 1))) *
                (S.lamStarExt (k' + 1) / S.lamStarExt k') ^ t) := by
    have hsum_δ :
        ∑ k' ∈ Finset.range k,
            (8 : ℝ) ^ (k - k') * (S.lamStarExt k' / S.lamStar ⟨k, hk⟩) *
              (5 * ‖v' k' - empiricalTopEigenvector S v k'‖ +
                (7 * c₀ / (S.lamStarExt k' - S.lamStarExt (k' + 1))) *
                  (S.lamStarExt (k' + 1) / S.lamStarExt k') ^ t) ≤
          ∑ k' ∈ Finset.range k,
            (8 : ℝ) ^ (k - k') * (S.lamStarExt k' / S.lamStar ⟨k, hk⟩) *
              (5 * ‖empiricalPcaError S v k'‖ +
                (7 * c₀ / (S.lamStarExt k' - S.lamStarExt (k' + 1))) *
                  (S.lamStarExt (k' + 1) / S.lamStarExt k') ^ t) := by
      refine Finset.sum_le_sum fun k' hk' ↦ ?_
      have hk'd : k' < d := lt_trans (Finset.mem_range.mp hk') hk
      have hv'_le : ‖v' k' - empiricalTopEigenvector S v k'‖ ≤ ‖empiricalPcaError S v k'‖ := by
        rw [hv'_def, empiricalPcaError_def]
        simpa only [one_smul] using
          norm_alignedUnitVec_sub_le (v k') (empiricalTopEigenvector S v k') (Or.inl rfl)
      exact mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg (by positivity) (div_nonneg (S.lamStarExt_nonneg k') hlamk_pos.le))
    have h3sum_lam :
        3 * (frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) / S.lamStar ⟨k, hk⟩) ≤
          3 * ∑ k' ∈ Finset.range k,
            (8 : ℝ) ^ (k - k') * (S.lamStarExt k' / S.lamStar ⟨k, hk⟩) *
              (5 * ‖empiricalPcaError S v k'‖ +
                (7 * c₀ / (S.lamStarExt k' - S.lamStarExt (k' + 1))) *
                  (S.lamStarExt (k' + 1) / S.lamStarExt k') ^ t) :=
      hsum_lam.trans (mul_le_mul_of_nonneg_left hsum_δ (by norm_num))
    have hlast_δ :
        ‖empiricalPcaError S v k‖ +
            (4 * c₀ / S.eigengap ⟨k, hk⟩) * (S.lamStarExt (k + 1) / S.lamStar ⟨k, hk⟩) ^ t ≤
          3 * ((8 : ℝ) ^ (k - k) * (S.lamStarExt k / S.lamStar ⟨k, hk⟩) *
            (5 * ‖empiricalPcaError S v k‖ +
              (7 * c₀ / (S.lamStarExt k - S.lamStarExt (k + 1))) *
                (S.lamStarExt (k + 1) / S.lamStarExt k) ^ t)) := by
      have hgap_k_eq : S.lamStarExt k - S.lamStarExt (k + 1) = S.eigengap ⟨k, hk⟩ := by
        rw [S.eigengap_eq_sub_lamStarExt ⟨k, hk⟩, S.lamStarExt_coe ⟨k, hk⟩]
      rw [hgap_k_eq, S.lamStarExt_coe ⟨k, hk⟩, Nat.sub_self, pow_zero, one_mul,
        div_self hlamk_pos.ne', one_mul]
      have h1 : 0 ≤ ‖empiricalPcaError S v k‖ := norm_nonneg _
      have h2 : 0 ≤ (c₀ / S.eigengap ⟨k, hk⟩) * (S.lamStarExt (k + 1) / S.lamStar ⟨k, hk⟩) ^ t :=
        mul_nonneg (div_nonneg hc₀.le (S.eigengap_pos _).le)
          (pow_nonneg (div_nonneg (S.lamStarExt_nonneg _) hlamk_pos.le) t)
      simp only [mul_div_assoc] at h2 ⊢
      linarith
    have htri := norm_sub_uStar_le_add_norm_empiricalPcaError S v hk
    calc ‖v k - S.uStar ⟨k, hk⟩‖
        ≤ ‖empiricalTopEigenvector S v k - S.uStar ⟨k, hk⟩‖ + ‖empiricalPcaError S v k‖ := htri
      _ ≤ 3 * (frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) /
              S.lamStar ⟨k, hk⟩) +
            (‖empiricalPcaError S v k‖ +
              (4 * c₀ / S.eigengap ⟨k, hk⟩) *
                (S.lamStarExt (k + 1) / S.lamStar ⟨k, hk⟩) ^ t) := by linarith [hu_lin]
      _ ≤ 3 * ∑ k' ∈ Finset.range k,
              (8 : ℝ) ^ (k - k') * (S.lamStarExt k' / S.lamStar ⟨k, hk⟩) *
                (5 * ‖empiricalPcaError S v k'‖ +
                  (7 * c₀ / (S.lamStarExt k' - S.lamStarExt (k' + 1))) *
                    (S.lamStarExt (k' + 1) / S.lamStarExt k') ^ t) +
            3 * ((8 : ℝ) ^ (k - k) * (S.lamStarExt k / S.lamStar ⟨k, hk⟩) *
              (5 * ‖empiricalPcaError S v k‖ +
                (7 * c₀ / (S.lamStarExt k - S.lamStarExt (k + 1))) *
                  (S.lamStarExt (k + 1) / S.lamStarExt k) ^ t)) := add_le_add h3sum_lam hlast_δ
      _ = 3 * ∑ k' ∈ Finset.range (k + 1),
              (8 : ℝ) ^ (k - k') * (S.lamStarExt k' / S.lamStar ⟨k, hk⟩) *
                (5 * ‖empiricalPcaError S v k'‖ +
                  (7 * c₀ / (S.lamStarExt k' - S.lamStarExt (k' + 1))) *
                    (S.lamStarExt (k' + 1) / S.lamStarExt k') ^ t) := by
          rw [Finset.sum_range_succ]; ring
  refine ⟨hfm_k k le_rfl, ?_, halign_uStar_le.trans hbound_v', hbound_lit⟩
  refine hconv_k.trans_eq ?_
  dsimp only [r]; simp [hk]

end Papers.arxiv_2310_04283
