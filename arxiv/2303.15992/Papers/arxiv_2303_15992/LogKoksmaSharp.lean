module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenz Frühwirth, Manuel Hauke, "On the
   metric upper density of Birkhoff sums for irrational rotations", arXiv:2303.15992,
   https://arxiv.org/abs/2303.15992, DOI: https://doi.org/10.1088/1361-6544/ad086f. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
 -/

public import Papers.arxiv_2303_15992.LogMain

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sharpness of the Denjoy–Koksma Inequality with Singularity (Theorem 6)

This module formalizes Theorem 6 (`\label{koks_sharp_log}`) of Frühwirth and Hauke
(`arXiv:2303.15992`, Subsection 1.3 lines 325–336 and Subsection 4.4 lines 1340–1386):

- **Orbit minimum-distance sandwich along divisible convergent denominators**
  (`orbitMinDistToPoint_ge_inv_convDen`, `orbitMinDistToPoint_lt_one_div_convDen_of_dvd`):
  for irrational `α`, rational `q, x₁ : ℚ`, and `q_{K-1} ≤ N < q_K`, the minimum distance
  `g(N) = min_{1 ≤ n ≤ N} ‖nα + q - x₁‖` (`orbitMinDistToPoint α q x₁ N`) is bounded below by
  `1 / (4 · (x₁ - q).den · q_{K + 2(x₁ - q).den + 1})`, and whenever `(x₁ - q).den ∣ q_{K-1}`
  coprimality of `(p_{K-1}, q_{K-1})` yields an orbit index `1 ≤ n₀ ≤ q_{K-1} ≤ N` achieving
  `g(N) ≤ cfApproxDist α (K - 1) < 1 / q_K`.
- **Cutoff Koksma majorant comparison** (`koksmaSingularity_rhs_scale_le`): combines monotonicity
  of `r ↦ r · (-log r + 1)` on `(0, 1]` with `exists_sSup_and_abs_integral_modOneBall_le` to bound
  both `sup_{[0, 1) \ A_N} |f| · ∑_{i=1}^{K(N)} a_i` and `N · |∫_{A_N} f|` at scale `K`.
- **Theorem 6** (`exists_const_fn_ae_restrict_Ico_forall_Ioo_asymLog_koksma_sharp`,
  `forall_Ioo_exists_const_ae_restrict_Ico_asymLog_koksma_sharp`,
  `ae_restrict_Ico_forall_Ioo_exists_const_asymLog_koksma_sharp`): for every `1`-periodic smooth
  observable `f` with an asymmetric rational logarithmic singularity at `x₁ : ℚ` and every
  `q : ℚ`, there exists a positive constant function `C : ℝ → ℝ` (depending only on `f, q` and
  `r`, independent of `α`) such that for Lebesgue-almost every `α ∈ [0, 1)` and every
  `r ∈ (0, 1)`, both Denjoy–Koksma exceedance sets with cutoff `A_N = modOneBall x₁ (g(N))` have
  upper natural density at least `r`.

## Main declarations

- `orbitMinDistToPoint_ge_inv_convDen`, `orbitMinDistToPoint_lt_one_div_convDen_of_dvd`
- `exists_const_fn_ae_restrict_Ico_forall_Ioo_asymLog_koksma_sharp`
- `forall_Ioo_exists_const_ae_restrict_Ico_asymLog_koksma_sharp`
- `ae_restrict_Ico_forall_Ioo_exists_const_asymLog_koksma_sharp`

## Source correspondence

- `main.tex` (`arXiv:2303.15992`):
  - `\label{koks_sharp_log}` (Theorem 6, lines 325–336 & Subsection 4.4, lines 1340–1386):
    `orbitMinDistToPoint_ge_inv_convDen`, `orbitMinDistToPoint_lt_one_div_convDen_of_dvd`,
    `exists_const_fn_ae_restrict_Ico_forall_Ioo_asymLog_koksma_sharp`,
    `forall_Ioo_exists_const_ae_restrict_Ico_asymLog_koksma_sharp`,
    `ae_restrict_Ico_forall_Ioo_exists_const_asymLog_koksma_sharp`.

## Formalization notes

None.
-/

@[expose] public section

open Dynamics Finset Filter Function MeasureTheory Set
open PaperLib.Dynamics
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2303_15992

/-! ### 1. Orbit Minimum-Distance Bounds and Cutoff Koksma Majorant Estimates -/

section OrbitDistanceAndMajorant

private lemma mul_neg_log_add_one_mono {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂)
    (hr₂ : r₂ ≤ 1) :
    r₁ * (-Real.log r₁ + 1) ≤ r₂ * (-Real.log r₂ + 1) := by
  have hr₂_pos : 0 < r₂ := hr₁.trans_le hr₁₂
  have hdiv : Real.log (r₂ / r₁) ≤ r₂ / r₁ - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hr₂_pos hr₁)
  rw [Real.log_div hr₂_pos.ne' hr₁.ne'] at hdiv
  have hmul : r₁ * (Real.log r₂ - Real.log r₁) ≤ r₂ - r₁ :=
    (mul_le_mul_of_nonneg_left hdiv hr₁.le).trans_eq (by field_simp [hr₁.ne'])
  have hlog₂_np : Real.log r₂ ≤ 0 := Real.log_nonpos hr₂_pos.le hr₂
  have hrev : r₂ * Real.log r₂ ≤ r₁ * Real.log r₂ :=
    mul_le_mul_of_nonpos_right hr₁₂ hlog₂_np
  linarith

private lemma le_orbitMinDistToPoint {α q x₁ r : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ n ∈ Finset.Icc 1 N, r ≤ Real.distInt ((n : ℝ) * α + q - x₁)) :
    r ≤ orbitMinDistToPoint α q x₁ N := by
  have hne : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
  change r ≤ (if h' : (Finset.Icc 1 N).Nonempty then
    (Finset.Icc 1 N).inf' h' (fun n ↦ Real.distInt ((n : ℝ) * α + q - x₁)) else 0)
  rw [dite_eq_left_of_eq_true (eq_true hne), Finset.le_inf'_iff]
  exact h

/-- Inhomogeneous Diophantine lower bound on `g(N) = orbitMinDistToPoint α q x₁ N` for
`1 ≤ N < q_K(α)`. -/
theorem orbitMinDistToPoint_ge_inv_convDen {α : ℝ} (hα : Irrational α) (q x₁ : ℚ) {K N : ℕ}
    (hN1 : 1 ≤ N) (hN_lt : N < convDen α K) :
    1 / (4 * ((x₁ - q).den : ℝ) * (convDen α (K + 2 * (x₁ - q).den + 1) : ℝ)) ≤
      orbitMinDistToPoint α (q : ℝ) (x₁ : ℝ) N := by
  refine le_orbitMinDistToPoint hN1 fun n hn ↦ ?_
  have harg : (n : ℝ) * α + (q : ℝ) - (x₁ : ℝ) = (n : ℝ) * α - ((x₁ - q : ℚ) : ℝ) := by
    push_cast; ring
  rw [harg]
  exact orbit_clearance_ge_inv_convDen hα (x₁ - q) hN_lt hn

/-- Upper bound `g(N) < 1 / q_K(α)` when `(x₁ - q).den ∣ q_{K-1}(α)` and `q_{K-1}(α) ≤ N`:
Bézout invertibility of `p_{K-1}(α)` modulo `q_{K-1}(α)` yields an index `1 ≤ n₀ ≤ q_{K-1}(α) ≤ N`
with `‖n₀ α + q - x₁‖ ≤ cfApproxDist α (K - 1) < 1 / q_K(α)`. -/
theorem orbitMinDistToPoint_lt_one_div_convDen_of_dvd {α : ℝ} (hα : Irrational α) (q x₁ : ℚ)
    {K N : ℕ} (hK1 : 1 ≤ K) (hqKm1_le : convDen α (K - 1) ≤ N)
    (hdvd : (x₁ - q).den ∣ convDen α (K - 1)) :
    orbitMinDistToPoint α (q : ℝ) (x₁ : ℝ) N < 1 / (convDen α K : ℝ) := by
  let y₁ : ℚ := x₁ - q
  let s : ℕ := y₁.den
  let q' : ℕ := convDen α (K - 1)
  let p' : ℤ := convNum α (K - 1)
  have hbez := convNumPred_mul_convDen_sub hα (K - 1)
  let u : ℤ := -((-1 : ℤ) ^ (K - 1) * (convDenPred α (K - 1) : ℤ))
  let v : ℤ := (-1 : ℤ) ^ (K - 1) * convNumPred α (K - 1)
  have huv : u * p' + v * (q' : ℤ) = 1 := by
    have hsq : (-1 : ℤ) ^ (K - 1) * (-1 : ℤ) ^ (K - 1) = 1 := by rw [← mul_pow]; norm_num
    calc u * p' + v * (q' : ℤ)
        = (-1 : ℤ) ^ (K - 1) *
            (convNumPred α (K - 1) * (q' : ℤ) - (convDenPred α (K - 1) : ℤ) * p') := by
          dsimp only [u, v, p', q']; ring
      _ = (-1 : ℤ) ^ (K - 1) * (-1 : ℤ) ^ (K - 1) := by dsimp only [p', q'] at *; rw [hbez]
      _ = 1 := hsq
  obtain ⟨d, hd⟩ := hdvd
  have hq'1 : 1 ≤ q' := one_le_convDen hα (K - 1)
  have hq'Z_pos : (0 : ℤ) < (q' : ℤ) := by exact_mod_cast hq'1
  let t : ℤ := y₁.num * (d : ℤ)
  let r_mod : ℤ := (u * t) % (q' : ℤ)
  have hr_nn : 0 ≤ r_mod := Int.emod_nonneg _ hq'Z_pos.ne'
  have hr_lt : r_mod < (q' : ℤ) := Int.emod_lt_of_pos _ hq'Z_pos
  have hex_n₀ : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ n₀ ≤ q' ∧ ∃ z : ℤ, (n₀ : ℤ) = u * t + z * (q' : ℤ) := by
    have hmod_def : r_mod = u * t - (q' : ℤ) * ((u * t) / (q' : ℤ)) :=
      Int.emod_def (u * t) (q' : ℤ)
    by_cases hr0 : r_mod = 0
    · refine ⟨q', hq'1, le_rfl, 1 - (u * t) / (q' : ℤ), ?_⟩
      rw [hr0] at hmod_def
      linarith [show (1 - (u * t) / (q' : ℤ)) * (q' : ℤ) =
        (q' : ℤ) - (q' : ℤ) * ((u * t) / (q' : ℤ)) by ring]
    · refine ⟨r_mod.toNat, ?_, ?_, -((u * t) / (q' : ℤ)), ?_⟩
      · omega
      · omega
      · rw [Int.toNat_of_nonneg hr_nn, hmod_def]; ring
  obtain ⟨n₀, hn₀1, hn₀_q', z, hz⟩ := hex_n₀
  let m : ℤ := z * p' - v * t
  have hm_eq : (n₀ : ℤ) * p' - t = m * (q' : ℤ) := by
    calc (n₀ : ℤ) * p' - t
        = (u * p' + v * (q' : ℤ) - 1) * t + (z * p' - v * t) * (q' : ℤ) := by rw [hz]; ring
      _ = m * (q' : ℤ) := by rw [huv]; dsimp only [m]; ring
  have hmR : (n₀ : ℝ) * (p' : ℝ) - (y₁.num : ℝ) * (d : ℝ) = (m : ℝ) * (q' : ℝ) := by
    exact_mod_cast hm_eq
  have hq'R : (q' : ℝ) = (s : ℝ) * (d : ℝ) := by exact_mod_cast hd
  have hsR_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr y₁.pos.ne'
  have hq'R_pos : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr hq'1
  have hy₁_mul : (y₁ : ℝ) * (q' : ℝ) = (y₁.num : ℝ) * (d : ℝ) := by
    rw [Rat.cast_def, hq'R]; dsimp only [s]; field_simp [hsR_ne]
  have hdiff : (n₀ : ℝ) * α + (q : ℝ) - (x₁ : ℝ) - (m : ℝ) =
      ((n₀ : ℝ) / (q' : ℝ)) * ((q' : ℝ) * α - (p' : ℝ)) := by
    have hx₁ : ((q : ℝ) - (x₁ : ℝ)) * (q' : ℝ) = -((y₁ : ℝ) * (q' : ℝ)) := by
      dsimp only [y₁]; push_cast; ring
    field_simp [hq'R_pos.ne']
    have hr : ((n₀ : ℝ) * α + (q : ℝ) - (x₁ : ℝ) - (m : ℝ)) * (q' : ℝ) =
        (n₀ : ℝ) * α * (q' : ℝ) + ((q : ℝ) - (x₁ : ℝ)) * (q' : ℝ) - (m : ℝ) * (q' : ℝ) := by ring
    have hr2 : (n₀ : ℝ) * ((q' : ℝ) * α - (p' : ℝ)) =
        (n₀ : ℝ) * α * (q' : ℝ) - (n₀ : ℝ) * (p' : ℝ) := by ring
    linarith only [hmR, hy₁_mul, hx₁, hr, hr2]
  have hdist_le : Real.distInt ((n₀ : ℝ) * α + (q : ℝ) - (x₁ : ℝ)) ≤ cfApproxDist α (K - 1) := by
    calc Real.distInt ((n₀ : ℝ) * α + (q : ℝ) - (x₁ : ℝ))
        ≤ |(n₀ : ℝ) * α + (q : ℝ) - (x₁ : ℝ) - (m : ℝ)| := Real.distInt_le_abs_sub_int _ m
      _ = |((n₀ : ℝ) / (q' : ℝ)) * ((q' : ℝ) * α - (p' : ℝ))| := by rw [hdiff]
      _ = ((n₀ : ℝ) / (q' : ℝ)) * cfApproxDist α (K - 1) := by
          rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hq'R_pos.le),
            cfApproxDist_def]
      _ ≤ 1 * cfApproxDist α (K - 1) :=
          mul_le_mul_of_nonneg_right
            ((div_le_one hq'R_pos).mpr (Nat.cast_le.mpr hn₀_q')) (cfApproxDist_nonneg _ _)
      _ = cfApproxDist α (K - 1) := one_mul _
  have hlt : cfApproxDist α (K - 1) < 1 / (convDen α K : ℝ) := by
    simpa only [Nat.sub_add_cancel hK1] using cfApproxDist_lt_one_div_convDen hα (K - 1)
  exact ((orbitMinDistToPoint_le_distInt hn₀1 (hn₀_q'.trans hqKm1_le)).trans hdist_le).trans_lt hlt

private lemma cfPartQuotPrefixSum_cast_split_local (α : ℝ) {K : ℕ} (hK : 1 ≤ K) :
    (cfPartQuotPrefixSum α K : ℝ) =
      (∑ i ∈ Finset.Icc 1 (K - 1), (cfPartQuotNat α i : ℝ)) + (cfPartQuotNat α K : ℝ) := by
  have hins : Finset.Icc 1 K = insert K (Finset.Icc 1 (K - 1)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : K ∉ Finset.Icc 1 (K - 1) := by simp only [Finset.mem_Icc]; omega
  change ((∑ i ∈ Finset.Icc 1 K, cfPartQuotNat α i : ℕ) : ℝ) = _
  rw [hins, Finset.sum_insert hnotmem, Nat.cast_add, Nat.cast_sum, add_comm]

private lemma koksmaSingularity_rhs_scale_le {α : ℝ} (hα : Irrational α) {f : ℝ → ℝ}
    {q x₁ : ℚ} {C_b : ℝ} (hCb_pos : 0 < C_b)
    (hball : ∀ {r : ℝ}, 0 < r → r ≤ 1 / 4 →
      sSup ((fun x ↦ |f x|) '' (Set.Ico (0 : ℝ) 1 \ modOneBall (x₁ : ℝ) r)) ≤
          C_b * (-Real.log r + 1) ∧
        |∫ x in modOneBall (x₁ : ℝ) r, f x| ≤ C_b * r * (-Real.log r + 1))
    {K N : ℕ} (hK16 : 2 * (x₁ - q).den + 16 ≤ K)
    (hqKm1_le : convDen α (K - 1) ≤ N) (hN_lt_qK : N < convDen α K)
    (hdvd : (x₁ - q).den ∣ convDen α (K - 1))
    (hpref_le_aK : (∑ i ∈ Finset.Icc 1 (K - 1), (cfPartQuotNat α i : ℝ)) ≤ (cfPartQuotNat α K : ℝ))
    (hkl_prev_lo : GenContFract.khintchineLevyConst / 2 <
      Real.log (convDen α (K - 1) : ℝ) / ((K - 1 : ℕ) : ℝ))
    (hkl_succ_hi : Real.log (convDen α (K + 1) : ℝ) / ((K + 1 : ℕ) : ℝ) <
      2 * GenContFract.khintchineLevyConst)
    (hkl_big_hi : Real.log (convDen α (K + 2 * (x₁ - q).den + 1) : ℝ) /
      ((K + 2 * (x₁ - q).den + 1 : ℕ) : ℝ) < 2 * GenContFract.khintchineLevyConst) :
    let s : ℕ := (x₁ - q).den
    let γ : ℝ := GenContFract.khintchineLevyConst
    let gN : ℝ := orbitMinDistToPoint α (q : ℝ) (x₁ : ℝ) N
    let B_sup : ℝ := C_b * (2 * γ * (2 * (s : ℝ) + 4) + 2) * (4 / γ)
    sSup ((fun x ↦ |f x|) '' (Set.Ico (0 : ℝ) 1 \ modOneBall (x₁ : ℝ) gN)) *
        (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ) ≤
      (2 * B_sup) * (cfPartQuotNat α K : ℝ) * Real.log (convDen α (K - 1) : ℝ) ∧
    (N : ℝ) * |∫ x in modOneBall (x₁ : ℝ) gN, f x| ≤
      17 * C_b * Real.log (convDen α (K - 1) : ℝ) := by
  intro s γ gN B_sup
  have hγ_gt1 : 1 < γ := GenContFract.one_lt_khintchineLevyConst
  have hK1 : 1 ≤ K := by omega
  have hN1 : 1 ≤ N := (one_le_convDen hα (K - 1)).trans hqKm1_le
  have hgN_pos : 0 < gN := orbitMinDistToPoint_pos hα q x₁ hN1
  have hgN_lt_qK : gN < 1 / (convDen α K : ℝ) :=
    orbitMinDistToPoint_lt_one_div_convDen_of_dvd hα q x₁ hK1 hqKm1_le hdvd
  have hqK_ge16 : 16 ≤ convDen α K := by
    have hL : (K : ℕ∞) ≤ cfLength α := by rw [cfLength_eq_top_iff.mpr hα]; exact le_top
    exact (by omega : 16 ≤ K).trans (le_convDen_of_le_cfLength hL)
  have hqKR_ge16 : (16 : ℝ) ≤ (convDen α K : ℝ) := by exact_mod_cast hqK_ge16
  have hinv_qK_14 : 1 / (convDen α K : ℝ) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hgN_14 : gN ≤ 1 / 4 := hgN_lt_qK.le.trans hinv_qK_14
  obtain ⟨hsup_raw, hint_raw⟩ := hball hgN_pos hgN_14
  have hgN_lo : 1 / (4 * (s : ℝ) * (convDen α (K + 2 * s + 1) : ℝ)) ≤ gN :=
    orbitMinDistToPoint_ge_inv_convDen hα q x₁ hN1 hN_lt_qK
  have hKR : (16 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 16 ≤ K by omega)
  have hKm1_pos : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKm1_ge : (K : ℝ) / 2 ≤ ((K - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hK1, Nat.cast_one]; linarith
  have hlog_prev_ge : γ / 4 * (K : ℝ) ≤ Real.log (convDen α (K - 1) : ℝ) := by
    have hlo := ((lt_div_iff₀ hKm1_pos).mp hkl_prev_lo).le
    have hm := mul_le_mul_of_nonneg_left hKm1_ge (by positivity : 0 ≤ γ / 2)
    linarith
  have hlog_prev_ge4 : 4 ≤ Real.log (convDen α (K - 1) : ℝ) := by nlinarith
  have hK_le_prev : (K : ℝ) ≤ (4 / γ) * Real.log (convDen α (K - 1) : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hlog_prev_ge (by positivity : 0 ≤ 4 / γ)
    have hr : (4 / γ) * (γ / 4 * (K : ℝ)) = (K : ℝ) := by field_simp [(by linarith : γ ≠ 0)]
    linarith only [hm, hr]
  have hneg_log_gN : -Real.log gN + 1 ≤ (2 * γ * (2 * (s : ℝ) + 4) + 2) * (K : ℝ) := by
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (x₁ - q).pos
    have hqbig_pos : (0 : ℝ) < (convDen α (K + 2 * s + 1) : ℝ) :=
      Nat.cast_pos.mpr (one_le_convDen hα _)
    have hlog_lo := Real.log_le_log (by positivity) hgN_lo
    rw [one_div, Real.log_inv, Real.log_mul (by positivity) hqbig_pos.ne'] at hlog_lo
    have h4s_le : Real.log (4 * (s : ℝ)) ≤ 4 * (s : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hs_le : (s : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show s ≤ K by omega)
    have hidx_le : ((K + 2 * s + 1 : ℕ) : ℝ) ≤ (2 * (s : ℝ) + 2) * (K : ℝ) := by
      push_cast; nlinarith
    have hhi := ((div_lt_iff₀ (by positivity : (0 : ℝ) < ((K + 2 * s + 1 : ℕ) : ℝ))).mp
      hkl_big_hi).le
    have hlogq_le : Real.log (convDen α (K + 2 * s + 1) : ℝ) ≤
        2 * γ * (2 * (s : ℝ) + 2) * (K : ℝ) :=
      hhi.trans (by nlinarith [mul_le_mul_of_nonneg_left hidx_le (by positivity : 0 ≤ 2 * γ)])
    nlinarith
  have hsup_le_prev : sSup ((fun x ↦ |f x|) '' (Set.Ico (0 : ℝ) 1 \ modOneBall (x₁ : ℝ) gN)) ≤
      B_sup * Real.log (convDen α (K - 1) : ℝ) := by
    calc sSup ((fun x ↦ |f x|) '' (Set.Ico (0 : ℝ) 1 \ modOneBall (x₁ : ℝ) gN))
        ≤ C_b * (-Real.log gN + 1) := hsup_raw
      _ ≤ C_b * ((2 * γ * (2 * (s : ℝ) + 4) + 2) * (K : ℝ)) :=
          mul_le_mul_of_nonneg_left hneg_log_gN hCb_pos.le
      _ ≤ C_b * ((2 * γ * (2 * (s : ℝ) + 4) + 2) *
            ((4 / γ) * Real.log (convDen α (K - 1) : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hK_le_prev (by positivity)) hCb_pos.le
      _ = B_sup * Real.log (convDen α (K - 1) : ℝ) := by dsimp only [B_sup]; ring
  have hsup_nn : 0 ≤ sSup ((fun x ↦ |f x|) '' (Set.Ico (0 : ℝ) 1 \ modOneBall (x₁ : ℝ) gN)) :=
    Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
  have hscale_eq : cfScaleIndex α N = K := cfScaleIndex_eq_of_mem hα hK1 hqKm1_le hN_lt_qK
  have hpref_le : (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ) ≤
      2 * (cfPartQuotNat α K : ℝ) := by
    rw [hscale_eq, cfPartQuotPrefixSum_cast_split_local α hK1]
    linarith only [hpref_le_aK]
  refine ⟨?_, ?_⟩
  · calc sSup ((fun x ↦ |f x|) '' (Set.Ico (0 : ℝ) 1 \ modOneBall (x₁ : ℝ) gN)) *
            (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ)
        ≤ (B_sup * Real.log (convDen α (K - 1) : ℝ)) * (2 * (cfPartQuotNat α K : ℝ)) :=
          mul_le_mul hsup_le_prev hpref_le (Nat.cast_nonneg _)
            (mul_nonneg (by dsimp only [B_sup]; positivity) (by linarith))
      _ = (2 * B_sup) * (cfPartQuotNat α K : ℝ) * Real.log (convDen α (K - 1) : ℝ) := by ring
  · have hmono := mul_neg_log_add_one_mono hgN_pos hgN_lt_qK.le (hinv_qK_14.trans (by norm_num))
    rw [one_div, Real.log_inv, neg_neg] at hmono
    have hlogqK_nn : 0 ≤ Real.log (convDen α K : ℝ) + 1 := by
      linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ (convDen α K : ℝ))]
    have hN_mul_inv : (N : ℝ) * (convDen α K : ℝ)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by linarith)]
      exact_mod_cast hN_lt_qK.le
    have hint_qK : (N : ℝ) * |∫ x in modOneBall (x₁ : ℝ) gN, f x| ≤
        C_b * (Real.log (convDen α K : ℝ) + 1) := by
      calc (N : ℝ) * |∫ x in modOneBall (x₁ : ℝ) gN, f x|
          ≤ (N : ℝ) * (C_b * (gN * (-Real.log gN + 1))) :=
            (mul_le_mul_of_nonneg_left hint_raw (Nat.cast_nonneg N)).trans_eq (by ring)
        _ ≤ (N : ℝ) * (C_b * ((convDen α K : ℝ)⁻¹ * (Real.log (convDen α K : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hmono hCb_pos.le) (Nat.cast_nonneg N)
        _ = C_b * ((N : ℝ) * (convDen α K : ℝ)⁻¹) * (Real.log (convDen α K : ℝ) + 1) := by ring
        _ ≤ C_b * 1 * (Real.log (convDen α K : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hN_mul_inv hCb_pos.le) hlogqK_nn
        _ = C_b * (Real.log (convDen α K : ℝ) + 1) := by ring
    have hqK_le_succ : (convDen α K : ℝ) ≤ (convDen α (K + 1) : ℝ) := by
      exact_mod_cast convDen_le_succ hα K
    have hKp1_le : ((K + 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by push_cast; linarith
    have hhi_succ := ((div_lt_iff₀ (by positivity : (0 : ℝ) < ((K + 1 : ℕ) : ℝ))).mp
      hkl_succ_hi).le
    have hlog_qK_le : Real.log (convDen α K : ℝ) ≤ 16 * Real.log (convDen α (K - 1) : ℝ) := by
      have h1 := Real.log_le_log (by linarith) hqK_le_succ
      have h2 := mul_le_mul_of_nonneg_left hKp1_le (by positivity : 0 ≤ 2 * γ)
      linarith
    calc (N : ℝ) * |∫ x in modOneBall (x₁ : ℝ) gN, f x|
        ≤ C_b * (Real.log (convDen α K : ℝ) + 1) := hint_qK
      _ ≤ C_b * (16 * Real.log (convDen α (K - 1) : ℝ) + Real.log (convDen α (K - 1) : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hCb_pos.le
      _ = 17 * C_b * Real.log (convDen α (K - 1) : ℝ) := by ring

end OrbitDistanceAndMajorant

/-! ### 2. Proof of Theorem 6 (`\label{koks_sharp_log}`) -/

section Theorem6

private noncomputable def koksmaLogTarget (f : ℝ → ℝ) (α : ℝ) (q x₁ : ℚ) (C : ℝ) (N : ℕ) : ℝ :=
  C * sSup ((fun x ↦ |f x|) ''
      (Set.Ico (0 : ℝ) 1 \ modOneBall (x₁ : ℝ) (orbitMinDistToPoint α (q : ℝ) (x₁ : ℝ) N))) *
    (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ) +
  (N : ℝ) * |∫ x in modOneBall (x₁ : ℝ) (orbitMinDistToPoint α (q : ℝ) (x₁ : ℝ) N), f x|

private lemma koksmaLogTarget_neg (f : ℝ → ℝ) (α : ℝ) (q x₁ : ℚ) (C : ℝ) (N : ℕ) :
    koksmaLogTarget (fun x ↦ -f x) α q x₁ C N = koksmaLogTarget f α q x₁ C N := by
  dsimp only [koksmaLogTarget]
  have hfn : (fun x ↦ |-f x|) = fun x ↦ |f x| := by ext x; exact abs_neg (f x)
  rw [hfn, MeasureTheory.integral_neg, abs_neg]

private lemma koksmaLogTarget_mono_const {f : ℝ → ℝ} {α : ℝ} {q x₁ : ℚ} {C₁ C₂ : ℝ}
    (hC : C₁ ≤ C₂) (N : ℕ) :
    koksmaLogTarget f α q x₁ C₁ N ≤ koksmaLogTarget f α q x₁ C₂ N := by
  dsimp only [koksmaLogTarget]
  have hsup_nn : 0 ≤ sSup ((fun x ↦ |f x|) ''
      (Set.Ico (0 : ℝ) 1 \ modOneBall (x₁ : ℝ) (orbitMinDistToPoint α (q : ℝ) (x₁ : ℝ) N))) :=
    Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
  exact add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hsup_nn) (Nat.cast_nonneg _)) le_rfl

private lemma exists_const_fn_asymLog_koksma_posGe {f : ℝ → ℝ} {c₁ c₂ : ℝ} {x₁ : ℚ}
    (hf : IsAsymmetricLogSingularity f c₁ c₂ x₁) (q : ℚ) :
    ∃ C_fn : ℝ → ℝ, (∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 < C_fn r) ∧
      ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        r ≤ upperNaturalDensity
          (birkhoffPosGeSet f α (q : ℝ) (koksmaLogTarget f α q x₁ (C_fn r))) := by
  let fq : ℝ → ℝ := fun x ↦ f (x + (q : ℝ))
  let y₁ : ℚ := x₁ - q
  have hfq : IsAsymmetricLogSingularity fq c₁ c₂ y₁ := hf.translate_rat q
  obtain ⟨tq, htq_per, htq_bv, htq_int, hfq_decomp⟩ := hfq.1.exists_eq_asymLog_add_symLog_add_bv
  obtain ⟨C_b, hCb_pos, hball⟩ := hf.1.exists_sSup_and_abs_integral_modOneBall_le
  have hc₂_ne : c₂ ≠ 0 := hf.2
  have hc₂_abs_pos : 0 < |c₂| := abs_pos.mpr hc₂_ne
  let s : ℕ := y₁.den
  have hs1 : 1 ≤ s := y₁.pos
  let c : ℝ := 1 / (4 * (s : ℝ))
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  let γ : ℝ := GenContFract.khintchineLevyConst
  have hγ_gt1 : 1 < γ := GenContFract.one_lt_khintchineLevyConst
  let B_sup : ℝ := C_b * (2 * γ * (2 * (s : ℝ) + 4) + 2) * (4 / γ)
  have hBsup_pos : 0 < B_sup := by dsimp only [B_sup]; positivity
  let δ_fn : ℝ → ℝ := fun r ↦ c * (1 - r) / 2
  let C_fn : ℝ → ℝ := fun r ↦ (|c₂| * δ_fn r / 64) / (2 * B_sup + 1)
  have hC_pos : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 < C_fn r := fun r ⟨_, hr1⟩ ↦ by
    have hδ : 0 < δ_fn r := by dsimp only [δ_fn]; have : 0 < 1 - r := sub_pos.mpr hr1; positivity
    dsimp only [C_fn]; positivity
  let a_par : ℕ := if 0 < c₂ then 0 else 1
  have ha_par_lt : a_par < 2 := by dsimp only [a_par]; split_ifs <;> omega
  let ψ_bench : ℕ → ℝ := fun K ↦
    if K = 0 then 0
    else (K : ℝ) * Real.log ((K : ℝ) + 1) * Real.log (Real.log ((K : ℝ) + 10))
  have hbench_nn : ∀ k : ℕ, 0 ≤ ψ_bench k := fun k ↦ by
    rcases k with _ | k
    · simp [ψ_bench]
    · dsimp only [ψ_bench]; simp only [Nat.succ_ne_zero, ↓reduceIte]
      have h1 : 0 < Real.log (((k + 1 : ℕ) : ℝ) + 1) :=
        Real.log_pos (by exact_mod_cast (show 1 < k + 1 + 1 by omega))
      have h10 : Real.exp 1 < ((k + 1 : ℕ) : ℝ) + 10 := by
        linarith [Real.exp_one_lt_d9, (Nat.cast_nonneg (k + 1) : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))]
      have h2 : 0 < Real.log (Real.log (((k + 1 : ℕ) : ℝ) + 10)) :=
        Real.log_pos ((Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) h10))
      positivity
  have hbench_mono : Monotone ψ_bench := fun i j hij ↦ by
    rcases i with _ | i
    · exact (by simp [ψ_bench] : ψ_bench 0 = 0).trans_le (hbench_nn j)
    · rcases j with _ | j
      · omega
      · dsimp only [ψ_bench]; simp only [Nat.succ_ne_zero, ↓reduceIte]
        have hiR : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos i)
        have hijR : ((i + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hij
        have hl1 : Real.log (((i + 1 : ℕ) : ℝ) + 1) ≤ Real.log (((j + 1 : ℕ) : ℝ) + 1) :=
          Real.log_le_log (by linarith) (by linarith)
        have he1 : Real.exp 1 < ((i + 1 : ℕ) : ℝ) + 10 := by linarith [Real.exp_one_lt_d9]
        have hli10 : 1 < Real.log (((i + 1 : ℕ) : ℝ) + 10) :=
          (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) he1)
        have hl2 : Real.log (Real.log (((i + 1 : ℕ) : ℝ) + 10)) ≤
            Real.log (Real.log (((j + 1 : ℕ) : ℝ) + 10)) :=
          Real.log_le_log (by linarith) (Real.log_le_log (by linarith) (by linarith))
        have hl1_nn : 0 ≤ Real.log (((i + 1 : ℕ) : ℝ) + 1) :=
          Real.log_nonneg (by linarith)
        have hl2_nn : 0 ≤ Real.log (Real.log (((i + 1 : ℕ) : ℝ) + 10)) :=
          (Real.log_nonneg hli10.le)
        exact mul_le_mul (mul_le_mul hijR hl1 hl1_nn (Nat.cast_nonneg _)) hl2 hl2_nn
          (mul_nonneg (Nat.cast_nonneg _) (hl1_nn.trans hl1))
  have hbench_div : ¬ Summable (fun k : ℕ ↦ 1 / ψ_bench (k + 1)) := by
    refine fun hs ↦ not_summable_inv_mul_log_add_one_mul_loglog (hs.congr fun k ↦ ?_)
    dsimp only [ψ_bench]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  have hae_rbb := ae_restrict_Ico_infinite_mod_cfPartQuotNat_of_one_le hbench_mono hbench_nn
    hbench_div (by omega : 1 ≤ 2) hs1 ha_par_lt (by omega : 0 < s)
  refine ⟨C_fn, hC_pos, ?_⟩
  filter_upwards [ae_restrict_Ico_typical_cf_logMain, ae_restrict_Ico_symLog_bigO y₁,
    ae_restrict_Ico_bv_periodic_bigO htq_per htq_bv, hae_rbb]
    with α ⟨_, hα_irr, hkl, _, _⟩ ⟨C_sym, _, hsym_bound⟩ ⟨C_t, _, ht_bound⟩ hinf r ⟨hr0, hr1⟩
  let δ : ℝ := δ_fn r
  have hδ_pos : 0 < δ := by dsimp only [δ, δ_fn]; have : 0 < 1 - r := sub_pos.mpr hr1; positivity
  have hδ_lt_c : δ < c := by
    dsimp only [δ, δ_fn]; nlinarith
  have hr_le_lim : r ≤ 1 - δ / c := by
    have heq : 1 - δ / c = (1 + r) / 2 := by dsimp only [δ, δ_fn]; field_simp [hc_pos.ne']; ring
    linarith [heq]
  let f_log : ℝ → ℝ := fun x ↦ Real.log (Int.fract (x - (y₁ : ℝ)))
  let h_rem : ℝ → ℝ := fun x ↦ c₁ * symLogKernel (x - (y₁ : ℝ)) + tq x
  have hh_rem_int : IntegrableOn h_rem (Set.Ico (0 : ℝ) 1) :=
    ((integrableOn_symLogKernel_sub (y₁ : ℝ)).const_mul c₁).add htq_int
  have hS_split : ∀ N : ℕ, periodicBirkhoffSum fq α 0 N =
      c₂ * periodicBirkhoffSum f_log α 0 N + periodicBirkhoffSum h_rem α 0 N := fun N ↦ by
    have hfun : fq = fun x ↦ c₂ * f_log x + h_rem x := by
      ext x; dsimp only [f_log, h_rem]; rw [hfq_decomp x]
    rw [hfun, periodicBirkhoffSum_add_fun (f := fun x ↦ c₂ * f_log x) (g := h_rem)
      ((integrableOn_log_fract_sub (y₁ : ℝ)).const_mul c₂) hh_rem_int, periodicBirkhoffSum_smul_fun]
  let C_rem : ℝ := |c₁| * C_sym + C_t
  have hCrem_pos : 0 < C_rem := by dsimp only [C_rem]; positivity
  have hrem_bound : ∀ N : ℕ, 3 ≤ N →
      |periodicBirkhoffSum h_rem α 0 N| ≤
        C_rem * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) := fun N hN3 ↦ by
    have hlin : periodicBirkhoffSum h_rem α 0 N =
        c₁ * periodicBirkhoffSum (fun x ↦ symLogKernel (x - (y₁ : ℝ))) α 0 N +
          periodicBirkhoffSum tq α 0 N := by
      dsimp only [h_rem]
      rw [periodicBirkhoffSum_add_fun (f := fun x ↦ c₁ * symLogKernel (x - (y₁ : ℝ))) (g := tq)
        ((integrableOn_symLogKernel_sub (y₁ : ℝ)).const_mul c₁) htq_int,
        periodicBirkhoffSum_smul_fun]
    rw [hlin]
    have htri := abs_add_le
      (c₁ * periodicBirkhoffSum (fun x ↦ symLogKernel (x - (y₁ : ℝ))) α 0 N)
      (periodicBirkhoffSum tq α 0 N)
    rw [abs_mul] at htri
    have hm1 := mul_le_mul_of_nonneg_left (hsym_bound N hN3) (abs_nonneg c₁)
    have hm2 := ht_bound 0 N hN3
    have hring : |c₁| * (C_sym * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) +
        C_t * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) =
      C_rem * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) := by dsimp only [C_rem]; ring
    linarith only [htri, hm1, hm2, hring]
  obtain ⟨K_kl, hK_kl⟩ := eventually_atTop.mp
    (hkl.eventually (Ioo_mem_nhds (by linarith : γ / 2 < γ) (by linarith : γ < 2 * γ)))
  let k : ℕ → ℕ := natEnumInfinite _ hinf
  obtain ⟨hk_mem, hk_mono⟩ := natEnumInfinite_mem_and_strictMono hinf
  have hk_top : Tendsto k atTop atTop := hk_mono.tendsto_atTop
  have hll_top : Tendsto (fun K : ℕ ↦ Real.log (Real.log ((K : ℝ) + 10))) atTop atTop :=
    Real.tendsto_log_atTop.comp <| Real.tendsto_log_atTop.comp <|
      tendsto_atTop_add_const_right atTop (10 : ℝ) tendsto_natCast_atTop_atTop
  have ha_k_ratio_top :
      Tendsto (fun j : ℕ ↦ (cfPartQuotNat α (k j) : ℝ) / ((k j : ℝ) * Real.log (k j : ℝ)))
        atTop atTop := by
    rw [tendsto_atTop_atTop]; intro R
    obtain ⟨K_R, hK_R⟩ := eventually_atTop.mp (hll_top.eventually_ge_atTop (max R 1))
    obtain ⟨J_R, hJ_R⟩ := eventually_atTop.mp (hk_top.eventually_ge_atTop (max K_R 16))
    refine ⟨J_R, fun j hj ↦ ?_⟩
    have hkj_ge := hJ_R j hj
    have hkjR : (16 : ℝ) ≤ (k j : ℝ) := by exact_mod_cast (le_max_right K_R 16).trans hkj_ge
    have hl_pos : 0 < Real.log (k j : ℝ) := Real.log_pos (by linarith)
    have hl_le : Real.log (k j : ℝ) ≤ Real.log ((k j : ℝ) + 1) :=
      Real.log_le_log (by linarith) (by linarith)
    have hll_ge : max R 1 ≤ Real.log (Real.log ((k j : ℝ) + 10)) :=
      hK_R (k j) ((le_max_left K_R 16).trans hkj_ge)
    have hbench_lt : ψ_bench (k j) < (cfPartQuotNat α (k j) : ℝ) := (hk_mem j).2.2.2.1
    dsimp only [ψ_bench] at hbench_lt
    rw [ite_eq_right_iff.mpr (by omega)] at hbench_lt
    rw [le_div_iff₀ (by positivity)]
    have hm1 : R * ((k j : ℝ) * Real.log (k j : ℝ)) ≤
        max R 1 * ((k j : ℝ) * Real.log ((k j : ℝ) + 1)) :=
      mul_le_mul (le_max_left R 1)
        (mul_le_mul_of_nonneg_left hl_le (by linarith)) (by positivity) (by positivity)
    have hm2 : max R 1 * ((k j : ℝ) * Real.log ((k j : ℝ) + 1)) ≤
        (k j : ℝ) * Real.log ((k j : ℝ) + 1) * Real.log (Real.log ((k j : ℝ) + 10)) :=
      (mul_le_mul_of_nonneg_right hll_ge
        (mul_nonneg (Nat.cast_nonneg _) (hl_pos.le.trans hl_le))).trans_eq (by ring)
    linarith only [hm1, hm2, hbench_lt]
  have ha_k_top : Tendsto (fun j : ℕ ↦ (cfPartQuotNat α (k j) : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro R
    obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp (ha_k_ratio_top.eventually_ge_atTop (max R 1))
    obtain ⟨J₂, hJ₂⟩ := eventually_atTop.mp (hk_top.eventually_ge_atTop 16)
    refine ⟨max J₁ J₂, fun j hj ↦ ?_⟩
    have hkjR : (16 : ℝ) ≤ (k j : ℝ) :=
      by exact_mod_cast hJ₂ j ((le_max_right J₁ J₂).trans hj)
    have hl1 : 1 ≤ Real.log (k j : ℝ) := (Real.log_exp 1).symm.trans_le
      (Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith)))
    have hrat := (le_div_iff₀ (by positivity)).mp (hJ₁ j ((le_max_left J₁ J₂).trans hj))
    exact (le_max_left R 1).trans ((le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (by linarith) hl1)).trans hrat)
  let M : ℕ → ℕ := fun j ↦
    Nat.floor (c * (cfPartQuotNat α (k j) : ℝ) * (convDen α (k j - 1) : ℝ))
  let B : ℕ → Finset ℕ := fun j ↦ (Finset.Icc 1 (M j)).filter fun N : ℕ ↦
    δ * (cfPartQuotNat α (k j) : ℝ) ≤ ((N / convDen α (k j - 1) : ℕ) : ℝ) ∧
      ((N / convDen α (k j - 1) : ℕ) : ℝ) ≤ c * (cfPartQuotNat α (k j) : ℝ) ∧
      convDen α (k j - 1) ≤ N
  have hM_top : Tendsto M atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b_lim
    obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp (ha_k_top.eventually_ge_atTop (1 / c))
    obtain ⟨J₂, hJ₂⟩ := eventually_atTop.mp (hk_top.eventually_ge_atTop (b_lim + 1))
    refine ⟨max J₁ J₂, fun j hj ↦ ?_⟩
    have hcA : 1 ≤ c * (cfPartQuotNat α (k j) : ℝ) := by
      have := hJ₁ j ((le_max_left J₁ J₂).trans hj); rwa [div_le_iff₀ hc_pos, mul_comm] at this
    have hq_ge : b_lim ≤ convDen α (k j - 1) := by
      have hkj := hJ₂ j ((le_max_right J₁ J₂).trans hj)
      have hL : ((k j - 1 : ℕ) : ℕ∞) ≤ cfLength α := by
        rw [cfLength_eq_top_iff.mpr hα_irr]; exact le_top
      exact (by omega : b_lim ≤ k j - 1).trans (le_convDen_of_le_cfLength hL)
    exact (Nat.le_floor_iff (by positivity)).mpr
      ((by exact_mod_cast hq_ge : (b_lim : ℝ) ≤ (convDen α (k j - 1) : ℝ)).trans
        (le_mul_of_one_le_left (Nat.cast_nonneg _) hcA))
  let L : ℕ → ℝ := fun j ↦ 1 - δ / c - 3 / (c * (cfPartQuotNat α (k j) : ℝ))
  have hL_lim : Tendsto L atTop (𝓝 (1 - δ / c)) := by
    rw [show (1 - δ / c : ℝ) = (1 - δ / c) - 0 by ring]
    refine tendsto_const_nhds.sub ?_
    have h0 : Tendsto (fun j : ℕ ↦ (3 : ℝ) * (c * (cfPartQuotNat α (k j) : ℝ))⁻¹)
        atTop (𝓝 ((3 : ℝ) * 0)) :=
      tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop hc_pos ha_k_top))
    rw [mul_zero] at h0
    exact h0.congr fun j ↦ by simp [div_eq_mul_inv]
  have hB_card : ∀ᶠ j in atTop, L j ≤ ((B j).card : ℝ) / (M j : ℝ) := by
    filter_upwards [ha_k_top.eventually_ge_atTop (1 / c)] with j hjA
    exact (ostrowskiTopDigitTail_card_div_ge hδ_pos hδ_lt_c hjA (one_le_convDen hα_irr _)).2
  let R_err : ℝ := max 2 ((224 * |c₂| + C_rem * (128 * γ)) / (|c₂| * δ / 32) + 1)
  let A_int : ℝ := (17 * C_b) / (|c₂| * δ / 64) + 1
  let K_min : ℕ := max (K_kl + 2) (max (2 * s + 16) (⌈4 * γ⌉₊ + 2))
  have hle_coef : C_fn r * (2 * B_sup) ≤ |c₂| * δ / 64 := by
    dsimp only [C_fn, δ]
    have hden_pos : 0 < 2 * B_sup + 1 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    exact mul_le_mul_of_nonneg_left (by linarith only [] : 2 * B_sup ≤ 2 * B_sup + 1)
      (by positivity : 0 ≤ |c₂| * δ_fn r / 64)
  have hB_sub : ∀ᶠ j in atTop, ∀ N ∈ B j, N ∈ Set.Icc 1 (M j) ∧
      N ∈ birkhoffPosGeSet f α (q : ℝ) (koksmaLogTarget f α q x₁ (C_fn r)) := by
    filter_upwards [hk_top.eventually_ge_atTop K_min,
      ha_k_ratio_top.eventually_ge_atTop R_err,
      ha_k_top.eventually_ge_atTop A_int] with j hj_min hj_rat hj_int N hN_mem
    obtain ⟨hN_Icc, hb_lo_div, hb_hi_div, hqKm1_le_N⟩ := Finset.mem_filter.mp hN_mem
    obtain ⟨h1_le_N, hN_le_M⟩ := Finset.mem_Icc.mp hN_Icc
    refine ⟨⟨h1_le_N, hN_le_M⟩, h1_le_N, ?_⟩
    let K : ℕ := k j
    have hN_le_prod : (N : ℝ) ≤ c * (cfPartQuotNat α K : ℝ) * (convDen α (K - 1) : ℝ) :=
      (show (N : ℝ) ≤ (M j : ℝ) by exact_mod_cast hN_le_M).trans (Nat.floor_le (by positivity))
    obtain ⟨_, hK_par, hq_mod, _, haK_lt_sq, hsum_pref⟩ :
      K ∈ {K : ℕ | 1 ≤ K ∧ K % 2 = a_par ∧ convDen α (K - 1) % s = 0 ∧
        ψ_bench K < (cfPartQuotNat α K : ℝ) ∧ cfPartQuotNat α K < K ^ 2 ∧
        ∑ i ∈ Finset.Icc 1 (K - 1), cfPartQuotNat α i ≤
          2 * (K : ℝ) * Real.log (K : ℝ)} := hk_mem j
    have hK_min : K_min ≤ K := hj_min
    have hK2s16 : 2 * s + 16 ≤ K :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hK_min
    have hK16 : 16 ≤ K := by omega
    have hKR : (16 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK16
    have h4γ_le_K : 4 * γ ≤ (K : ℝ) := (Nat.le_ceil (4 * γ)).trans <| by
      have : ⌈4 * γ⌉₊ + 2 ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK_min
      exact_mod_cast (by omega : ⌈4 * γ⌉₊ ≤ K)
    have hK_gt_kl : K_kl + 2 ≤ K := (le_max_left _ _).trans hK_min
    have hkl_prev := hK_kl (K - 1) (by omega)
    have hkl_succ := hK_kl (K + 1) (by omega)
    have hkl_big := hK_kl (K + 2 * s + 1) (by omega)
    obtain ⟨hN_lt_qK, hN_ge3, hlog_prev_pos, hlogN_le_4γK, hlogN_le_16prev, hwin_main⟩ :=
      asymLog_window_main_sub_err_ge hα_irr y₁ hc₂_ne hδ_pos hK16 hK_par hq_mod haK_lt_sq
        hsum_pref hqKm1_le_N hN_le_prod hb_lo_div hb_hi_div
        hkl_prev.1 hkl_prev.2 hkl_succ.2
    let q_prev : ℕ := convDen α (K - 1)
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hllN_le_2logK : Real.log (Real.log (N : ℝ)) ≤ 2 * Real.log (K : ℝ) := by
      have h4γ_sq : 4 * γ * (K : ℝ) ≤ (K : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right h4γ_le_K (by positivity)
      have h := Real.log_le_log hlogN_pos (hlogN_le_4γK.trans h4γ_sq)
      rwa [Real.log_pow, Nat.cast_two] at h
    have hrem_N : |periodicBirkhoffSum h_rem α 0 N| ≤
        (C_rem * (128 * γ)) * ((K : ℝ) * Real.log (K : ℝ)) * Real.log (q_prev : ℝ) := by
      have hllN_pos : 0 < Real.log (Real.log (N : ℝ)) := log_log_pos_of_three_le hN_ge3
      have hsq_prod : (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) ≤
          (16 * Real.log (q_prev : ℝ)) * (4 * γ * (K : ℝ)) * (2 * Real.log (K : ℝ)) := by
        have hsq : (Real.log (N : ℝ)) ^ 2 ≤ (16 * Real.log (q_prev : ℝ)) * (4 * γ * (K : ℝ)) :=
          (by ring : (Real.log (N : ℝ)) ^ 2 = Real.log (N : ℝ) * Real.log (N : ℝ)).trans_le
            (mul_le_mul hlogN_le_16prev hlogN_le_4γK hlogN_pos.le (by positivity))
        exact mul_le_mul hsq hllN_le_2logK hllN_pos.le (by positivity)
      calc |periodicBirkhoffSum h_rem α 0 N|
          ≤ C_rem * ((Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) :=
            (hrem_bound N hN_ge3).trans_eq (by ring)
        _ ≤ C_rem * ((16 * Real.log (q_prev : ℝ)) * (4 * γ * (K : ℝ)) * (2 * Real.log (K : ℝ))) :=
            mul_le_mul_of_nonneg_left hsq_prod hCrem_pos.le
        _ = (C_rem * (128 * γ)) * ((K : ℝ) * Real.log (K : ℝ)) * Real.log (q_prev : ℝ) := by ring
    have hlK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by linarith only [hKR])
    have hrat_K := (le_div_iff₀ (by positivity : 0 < (K : ℝ) * Real.log (K : ℝ))).mp hj_rat
    have hpref_le_aK : (∑ i ∈ Finset.Icc 1 (K - 1), (cfPartQuotNat α i : ℝ)) ≤
        (cfPartQuotNat α K : ℝ) := by
      have hsum_cast : (∑ i ∈ Finset.Icc 1 (K - 1), (cfPartQuotNat α i : ℝ)) ≤
          2 * ((K : ℝ) * Real.log (K : ℝ)) := by
        rw [← Nat.cast_sum]
        exact hsum_pref.trans_eq (by ring)
      exact hsum_cast.trans
        ((mul_le_mul_of_nonneg_right (le_max_left 2 _) (by positivity)).trans hrat_K)
    have herr_abs : (224 * |c₂| + C_rem * (128 * γ)) * ((K : ℝ) * Real.log (K : ℝ)) ≤
        (|c₂| * δ / 32) * (cfPartQuotNat α K : ℝ) := by
      have h1 : ((224 * |c₂| + C_rem * (128 * γ)) / (|c₂| * δ / 32)) *
            ((K : ℝ) * Real.log (K : ℝ)) ≤ (cfPartQuotNat α K : ℝ) :=
        (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
          (le_max_right 2 _)) (by positivity)).trans hrat_K
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ |c₂| * δ / 32)
      have hcancel : (|c₂| * δ / 32) * (((224 * |c₂| + C_rem * (128 * γ)) / (|c₂| * δ / 32)) *
          ((K : ℝ) * Real.log (K : ℝ))) =
        (224 * |c₂| + C_rem * (128 * γ)) * ((K : ℝ) * Real.log (K : ℝ)) := by
        field_simp [(by positivity : |c₂| * δ / 32 ≠ 0)]
      linarith only [hm, hcancel]
    have hS_fq_lo : (|c₂| * δ / 32) * (cfPartQuotNat α K : ℝ) * Real.log (q_prev : ℝ) ≤
        periodicBirkhoffSum fq α 0 N := by
      have hm := mul_le_mul_of_nonneg_right herr_abs hlog_prev_pos.le
      have hneg := neg_abs_le (periodicBirkhoffSum h_rem α 0 N)
      have hsplitN := hS_split N
      have hring : (|c₂| * δ / 16) * (cfPartQuotNat α K : ℝ) * Real.log (q_prev : ℝ) -
          (224 * |c₂|) * ((K : ℝ) * Real.log (K : ℝ)) * Real.log (q_prev : ℝ) -
          (C_rem * (128 * γ)) * ((K : ℝ) * Real.log (K : ℝ)) * Real.log (q_prev : ℝ) =
        (|c₂| * δ / 16) * (cfPartQuotNat α K : ℝ) * Real.log (q_prev : ℝ) -
          ((224 * |c₂| + C_rem * (128 * γ)) * ((K : ℝ) * Real.log (K : ℝ))) *
            Real.log (q_prev : ℝ) := by ring
      have hhalf : (|c₂| * δ / 16) * (cfPartQuotNat α K : ℝ) * Real.log (q_prev : ℝ) -
          ((|c₂| * δ / 32) * (cfPartQuotNat α K : ℝ)) * Real.log (q_prev : ℝ) =
        (|c₂| * δ / 32) * (cfPartQuotNat α K : ℝ) * Real.log (q_prev : ℝ) := by ring
      linarith only [hsplitN, hwin_main, hrem_N, hneg, hm, hring, hhalf]
    obtain ⟨hsup_rhs, hint_rhs⟩ := koksmaSingularity_rhs_scale_le hα_irr hCb_pos hball hK2s16
      hqKm1_le_N hN_lt_qK (Nat.dvd_of_mod_eq_zero hq_mod) hpref_le_aK
      hkl_prev.1 hkl_succ.2 hkl_big.2
    have hint_dom : 17 * C_b ≤ (|c₂| * δ / 64) * (cfPartQuotNat α K : ℝ) := by
      have h1 : (17 * C_b) / (|c₂| * δ / 64) ≤ (cfPartQuotNat α K : ℝ) :=
        (le_add_of_nonneg_right zero_le_one).trans hj_int
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ |c₂| * δ / 64)
      have hcancel : (|c₂| * δ / 64) * ((17 * C_b) / (|c₂| * δ / 64)) = 17 * C_b := by
        field_simp [(by positivity : |c₂| * δ / 64 ≠ 0)]
      linarith only [hm, hcancel]
    have hint_part : (N : ℝ) *
        |∫ x in modOneBall (x₁ : ℝ) (orbitMinDistToPoint α (q : ℝ) (x₁ : ℝ) N), f x| ≤
        (|c₂| * δ / 64) * (cfPartQuotNat α K : ℝ) * Real.log (q_prev : ℝ) :=
      hint_rhs.trans ((mul_le_mul_of_nonneg_right hint_dom hlog_prev_pos.le).trans_eq (by ring))
    have hsup_part : C_fn r * sSup ((fun x ↦ |f x|) ''
          (Set.Ico (0 : ℝ) 1 \ modOneBall (x₁ : ℝ)
            (orbitMinDistToPoint α (q : ℝ) (x₁ : ℝ) N))) *
          (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ) ≤
        (|c₂| * δ / 64) * (cfPartQuotNat α K : ℝ) * Real.log (q_prev : ℝ) := by
      have hCr_pos : 0 < C_fn r := hC_pos r ⟨hr0, hr1⟩
      have hm := mul_le_mul_of_nonneg_left hsup_rhs hCr_pos.le
      have hm2 := mul_le_mul_of_nonneg_right hle_coef
        (mul_nonneg (Nat.cast_nonneg (cfPartQuotNat α K)) hlog_prev_pos.le)
      calc C_fn r * sSup ((fun x ↦ |f x|) ''
              (Set.Ico (0 : ℝ) 1 \ modOneBall (x₁ : ℝ)
                (orbitMinDistToPoint α (q : ℝ) (x₁ : ℝ) N))) *
              (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ)
          = C_fn r * (sSup ((fun x ↦ |f x|) ''
              (Set.Ico (0 : ℝ) 1 \ modOneBall (x₁ : ℝ)
                (orbitMinDistToPoint α (q : ℝ) (x₁ : ℝ) N))) *
              (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ)) := by ring
        _ ≤ C_fn r * ((2 * B_sup) * (cfPartQuotNat α K : ℝ) * Real.log (q_prev : ℝ)) := hm
        _ = (C_fn r * (2 * B_sup)) * ((cfPartQuotNat α K : ℝ) * Real.log (q_prev : ℝ)) := by ring
        _ ≤ (|c₂| * δ / 64) * ((cfPartQuotNat α K : ℝ) * Real.log (q_prev : ℝ)) := hm2
        _ = (|c₂| * δ / 64) * (cfPartQuotNat α K : ℝ) * Real.log (q_prev : ℝ) := by ring
    rw [periodicBirkhoffSum_eq_translate_zero hf.1.1 α (q : ℝ) N]
    dsimp only [koksmaLogTarget]
    have hsum_half : (|c₂| * δ / 64) * (cfPartQuotNat α K : ℝ) * Real.log (q_prev : ℝ) +
        (|c₂| * δ / 64) * (cfPartQuotNat α K : ℝ) * Real.log (q_prev : ℝ) =
      (|c₂| * δ / 32) * (cfPartQuotNat α K : ℝ) * Real.log (q_prev : ℝ) := by ring
    linarith only [hS_fq_lo, hsup_part, hint_part, hsum_half]
  exact hr_le_lim.trans
    (le_upperNaturalDensity_of_card_filter_subseq hM_top hB_sub hL_lim hB_card)

/-- **Uniform-constant-function Denjoy–Koksma sharpness for asymmetric logarithmic singularities**:
for every `1`-periodic smooth observable `f` with an asymmetric rational logarithmic singularity at
`x₁ : ℚ` and every `q : ℚ`, there exists `C : ℝ → ℝ` (independent of `α`) with `C(r) > 0` on
`(0, 1)` such that for Lebesgue-almost every `α ∈ [0, 1)` and every `r ∈ (0, 1)`, both
Denjoy–Koksma exceedance sets with cutoff `A_N = modOneBall x₁ (orbitMinDistToPoint α q x₁ N)` have
upper natural density at least `r`. -/
theorem exists_const_fn_ae_restrict_Ico_forall_Ioo_asymLog_koksma_sharp
    {f : ℝ → ℝ} {c₁ c₂ : ℝ} {x₁ : ℚ} (hf : IsAsymmetricLogSingularity f c₁ c₂ x₁) (q : ℚ) :
    ∃ C : ℝ → ℝ, (∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 < C r) ∧
      ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        r ≤ upperNaturalDensity (birkhoffPosGeSet f α (q : ℝ) (fun N ↦
          C r * sSup ((fun x ↦ |f x|) ''
              (Set.Ico (0 : ℝ) 1 \ modOneBall (x₁ : ℝ)
                (orbitMinDistToPoint α (q : ℝ) (x₁ : ℝ) N))) *
            (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ) +
          (N : ℝ) * |∫ x in modOneBall (x₁ : ℝ)
            (orbitMinDistToPoint α (q : ℝ) (x₁ : ℝ) N), f x|)) ∧
        r ≤ upperNaturalDensity (birkhoffNegLeSet f α (q : ℝ) (fun N ↦
          C r * sSup ((fun x ↦ |f x|) ''
              (Set.Ico (0 : ℝ) 1 \ modOneBall (x₁ : ℝ)
                (orbitMinDistToPoint α (q : ℝ) (x₁ : ℝ) N))) *
            (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ) +
          (N : ℝ) * |∫ x in modOneBall (x₁ : ℝ)
            (orbitMinDistToPoint α (q : ℝ) (x₁ : ℝ) N), f x|)) := by
  obtain ⟨C₁, hC₁_pos, hae₁⟩ := exists_const_fn_asymLog_koksma_posGe hf q
  obtain ⟨C₂, hC₂_pos, hae₂⟩ := exists_const_fn_asymLog_koksma_posGe hf.neg q
  let C : ℝ → ℝ := fun r ↦ min (C₁ r) (C₂ r)
  refine ⟨C, fun r hr ↦ lt_min (hC₁_pos r hr) (hC₂_pos r hr), ?_⟩
  filter_upwards [hae₁, hae₂] with α hα₁ hα₂ r hr
  have hsub₁ : birkhoffPosGeSet f α (q : ℝ) (koksmaLogTarget f α q x₁ (C₁ r)) ⊆
      birkhoffPosGeSet f α (q : ℝ) (koksmaLogTarget f α q x₁ (C r)) := fun N ⟨h1N, hge⟩ ↦
    ⟨h1N, (koksmaLogTarget_mono_const (min_le_left _ _) N).trans hge⟩
  have hsub₂ : birkhoffPosGeSet (fun x ↦ -f x) α (q : ℝ)
        (koksmaLogTarget (fun x ↦ -f x) α q x₁ (C₂ r)) ⊆
      birkhoffNegLeSet f α (q : ℝ) (koksmaLogTarget f α q x₁ (C r)) := fun N ⟨h1N, hge⟩ ↦ by
    refine ⟨h1N, ?_⟩
    rw [koksmaLogTarget_neg] at hge
    have hneg_S : periodicBirkhoffSum (fun x ↦ -f x) α (q : ℝ) N =
        -periodicBirkhoffSum f α (q : ℝ) N := periodicBirkhoffSum_neg_fun f α (q : ℝ) N
    have hm := koksmaLogTarget_mono_const (f := f) (α := α) (q := q) (x₁ := x₁)
      (min_le_right (C₁ r) (C₂ r)) N
    linarith only [hge, hneg_S, hm]
  exact ⟨(hα₁ r hr).trans (upperNaturalDensity_mono hsub₁),
    (hα₂ r hr).trans (upperNaturalDensity_mono hsub₂)⟩

/-- **Fixed-`r` uniform-constant Denjoy–Koksma sharpness for asymmetric logarithmic
singularities**: for every `r ∈ (0, 1)`, there exists `C > 0` (depending only on `r, f, q`,
independent of `α`) such that both Denjoy–Koksma exceedance sets have upper natural density at
least `r` for almost every `α ∈ [0, 1)`. -/
theorem forall_Ioo_exists_const_ae_restrict_Ico_asymLog_koksma_sharp
    {f : ℝ → ℝ} {c₁ c₂ : ℝ} {x₁ : ℚ} (hf : IsAsymmetricLogSingularity f c₁ c₂ x₁) (q : ℚ) :
    ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ),
      ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
        r ≤ upperNaturalDensity (birkhoffPosGeSet f α (q : ℝ) (fun N ↦
          C * sSup ((fun x ↦ |f x|) ''
              (Set.Ico (0 : ℝ) 1 \ modOneBall (x₁ : ℝ)
                (orbitMinDistToPoint α (q : ℝ) (x₁ : ℝ) N))) *
            (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ) +
          (N : ℝ) * |∫ x in modOneBall (x₁ : ℝ)
            (orbitMinDistToPoint α (q : ℝ) (x₁ : ℝ) N), f x|)) ∧
        r ≤ upperNaturalDensity (birkhoffNegLeSet f α (q : ℝ) (fun N ↦
          C * sSup ((fun x ↦ |f x|) ''
              (Set.Ico (0 : ℝ) 1 \ modOneBall (x₁ : ℝ)
                (orbitMinDistToPoint α (q : ℝ) (x₁ : ℝ) N))) *
            (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ) +
          (N : ℝ) * |∫ x in modOneBall (x₁ : ℝ)
            (orbitMinDistToPoint α (q : ℝ) (x₁ : ℝ) N), f x|)) := by
  obtain ⟨C_fn, hC_pos, hae⟩ := exists_const_fn_ae_restrict_Ico_forall_Ioo_asymLog_koksma_sharp hf q
  intro r hr
  refine ⟨C_fn r, hC_pos r hr, ?_⟩
  filter_upwards [hae] with α hα
  exact hα r hr

/-- **Simultaneous-`α` Denjoy–Koksma sharpness for asymmetric logarithmic singularities**:
for Lebesgue-almost every `α ∈ [0, 1)`, simultaneously for every `r ∈ (0, 1)` there exists `C > 0`
such that both Denjoy–Koksma exceedance sets have upper natural density at least `r`. -/
theorem ae_restrict_Ico_forall_Ioo_exists_const_asymLog_koksma_sharp
    {f : ℝ → ℝ} {c₁ c₂ : ℝ} {x₁ : ℚ} (hf : IsAsymmetricLogSingularity f c₁ c₂ x₁) (q : ℚ) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ),
        r ≤ upperNaturalDensity (birkhoffPosGeSet f α (q : ℝ) (fun N ↦
          C * sSup ((fun x ↦ |f x|) ''
              (Set.Ico (0 : ℝ) 1 \ modOneBall (x₁ : ℝ)
                (orbitMinDistToPoint α (q : ℝ) (x₁ : ℝ) N))) *
            (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ) +
          (N : ℝ) * |∫ x in modOneBall (x₁ : ℝ)
            (orbitMinDistToPoint α (q : ℝ) (x₁ : ℝ) N), f x|)) ∧
        r ≤ upperNaturalDensity (birkhoffNegLeSet f α (q : ℝ) (fun N ↦
          C * sSup ((fun x ↦ |f x|) ''
              (Set.Ico (0 : ℝ) 1 \ modOneBall (x₁ : ℝ)
                (orbitMinDistToPoint α (q : ℝ) (x₁ : ℝ) N))) *
            (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ) +
          (N : ℝ) * |∫ x in modOneBall (x₁ : ℝ)
            (orbitMinDistToPoint α (q : ℝ) (x₁ : ℝ) N), f x|)) := by
  obtain ⟨C_fn, hC_pos, hae⟩ := exists_const_fn_ae_restrict_Ico_forall_Ioo_asymLog_koksma_sharp hf q
  filter_upwards [hae] with α hα r hr
  exact ⟨C_fn r, hC_pos r hr, hα r hr⟩

end Theorem6

end Papers.arxiv_2303_15992
