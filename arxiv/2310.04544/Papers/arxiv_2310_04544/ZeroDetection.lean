module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janos Pintz, "A remark on density theorems
   for Riemann's zeta-function", arXiv:2310.04544, https://arxiv.org/abs/2310.04544. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04544.Defs
public import Papers.arxiv_2310_04544.GaussianPerron

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroMoment
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Dyadic Zero Extraction and Mollified Dirichlet-Series Expansion
(`\eqref{eq:3.7}`–`\eqref{eq:3.9}`)

Formalizes the first half of the zero-detection machinery of Section 3 of János Pintz,
*"A remark on density theorems for Riemann's zeta-function"* (`arXiv:2310.04544v1`,
`\eqref{eq:3.1}` and `\eqref{eq:3.7}`–`\eqref{eq:3.9}`):

- `exists_dyadic_separated_zeros`: reduces the critical-strip zero count `N(σ, T)` to a maximal
  `1`-separated subset `S` of zeros in a single dyadic ordinate band `T₀ / 2 ≤ |Im ρ| ≤ T₀`.
- `mollifierGaussIntegral` (`mollifierGaussIntegral_def`) & `mollifierGaussIntegral_eq_tsum`
  (`\eqref{eq:3.7}`): term-by-term Dirichlet-series expansion of
  `(2πi)⁻¹ ∫_{(3)} M_X(s + ρ) ζ(s + ρ) exp(s² / L + λ s) s⁻¹ ds`.
- `norm_mollifierGaussIntegral_sub_sum_le` (`\eqref{eq:3.8}`–`\eqref{eq:3.9}`):
  isolates `n = 1` (`1 + O(√L e^{-4λ})`), Möbius cancellation `a_n = 0` for `2 ≤ n ≤ X`, the
  finite sum `∑_{X < n ≤ ⌊e^{λ + 3}⌋} a_n n^{-ρ} f(n)`, and the tail bound for `n > ⌊e^{λ + 3}⌋`.
-/

open scoped Real Topology
open Complex Filter MeasureTheory Set

namespace Papers.arxiv_2310_04544

/-! ### Section 1: Dyadic `1`-Separated Zero Extraction -/

/-- Dyadic `1`-separated reduction for `zetaZeroCountBox σ T`: for `0 ≤ σ ≤ 1` and `4 ≤ T`, there
exist a dyadic height `T₀ ∈ [4, T]` and a `1`-separated set `S` of zeros of `riemannZeta` in
`[σ, 1) × {z | T₀ / 2 ≤ |z.im| ≤ T₀}` such that
`(zetaZeroCountBox σ T : ℝ) ≤ C_sep * (Real.log T + 1) ^ 2 * ((S.card : ℝ) + 1)`. -/
public theorem exists_dyadic_separated_zeros :
    ∃ C_sep : ℝ, 0 < C_sep ∧ ∀ {σ T : ℝ}, 0 ≤ σ → σ ≤ 1 → 4 ≤ T →
      ∃ (T₀ : ℝ) (S : Finset ℂ), 4 ≤ T₀ ∧ T₀ ≤ T ∧
        (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re < 1 ∧
          T₀ / 2 ≤ |ρ.im| ∧ |ρ.im| ≤ T₀) ∧
        (∀ ρ₁ ∈ S, ∀ ρ₂ ∈ S, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) ∧
        (zetaZeroCountBox σ T : ℝ) ≤
          C_sep * (Real.log T + 1) ^ 2 * ((S.card : ℝ) + 1) := by
  classical
  obtain ⟨C₀, hC₀, hsep_red⟩ := RiemannZeta.exists_separated_zero_reduction
  set N_low : ℕ := zetaZeroCountBox 0 4
  refine ⟨4 * C₀ + (N_low : ℝ) + 1, by positivity, fun {σ T} hσ0 hσ1 hT4 ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have h2 : Real.exp (1 / 2 : ℝ) < 2 := by
      have h1 := Real.exp_one_lt_d9
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h1 := Real.log_lt_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at h1
  set Z_box : Finset ℂ := RiemannZeta.zetaZerosInBox σ T
  set Z_lo : Finset ℂ := Z_box.filter (fun ρ : ℂ ↦ |ρ.im| ≤ 4)
  set Z_hi : Finset ℂ := Z_box.filter (fun ρ : ℂ ↦ 4 < |ρ.im|)
  have hsplit_box : zetaZeroCountBox σ T =
      (∑ ρ ∈ Z_lo, RiemannZeta.zetaZeroOrder ρ) +
        (∑ ρ ∈ Z_hi, RiemannZeta.zetaZeroOrder ρ) := by
    rw [zetaZeroCountBox_def,
      ← Finset.sum_filter_add_sum_filter_not Z_box (fun ρ : ℂ ↦ |ρ.im| ≤ 4)]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr ?_ fun _ _ ↦ rfl)
    ext ρ; simp [Z_hi]
  have hlo_le : ∑ ρ ∈ Z_lo, RiemannZeta.zetaZeroOrder ρ ≤ N_low := by
    dsimp only [N_low]
    rw [zetaZeroCountBox_def]
    have hsub : Z_lo ⊆ RiemannZeta.zetaZerosInBox 0 4 := by
      intro ρ hρ
      rw [Finset.mem_filter, RiemannZeta.mem_zetaZerosInBox] at hρ
      rw [RiemannZeta.mem_zetaZerosInBox]
      exact ⟨hρ.1.1, hσ0.trans hρ.1.2.1, hρ.1.2.2.1, hρ.2⟩
    exact Finset.sum_le_sum_of_subset hsub
  set K_dyad : ℕ := Nat.floor (Real.log (T / 4) / Real.log 2)
  have hratio_ge1 : 1 ≤ T / 4 := by linarith
  have hK_le : (K_dyad : ℝ) ≤ Real.log (T / 4) / Real.log 2 :=
    Nat.floor_le (div_nonneg (Real.log_nonneg hratio_ge1) hlog2_pos.le)
  have hK_gt : Real.log (T / 4) / Real.log 2 < (K_dyad : ℝ) + 1 := Nat.lt_floor_add_one _
  have hK_card_le : ((K_dyad + 1 : ℕ) : ℝ) ≤ 2 * (Real.log T + 1) := by
    have hlog_div : Real.log (T / 4) ≤ Real.log T := Real.log_le_log (by positivity) (by linarith)
    have hdiv_le : Real.log (T / 4) / Real.log 2 ≤ 2 * Real.log T := by
      rw [div_le_iff₀ hlog2_pos]
      have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
      nlinarith
    push_cast
    linarith
  let Tk : ℕ → ℝ := fun k ↦ T / (2 : ℝ) ^ k
  have hTk_bounds : ∀ k ∈ Finset.range (K_dyad + 1), 4 ≤ Tk k ∧ Tk k ≤ T := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk_le : (k : ℝ) ≤ (K_dyad : ℝ) := by exact_mod_cast (by omega : k ≤ K_dyad)
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos zero_lt_two k
    have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
    have h2k_le : (2 : ℝ) ^ k ≤ T / 4 := by
      have hlog_le : (k : ℝ) * Real.log 2 ≤ Real.log (T / 4) := by
        have h1 : (k : ℝ) ≤ Real.log (T / 4) / Real.log 2 := hk_le.trans hK_le
        rwa [le_div_iff₀ hlog2_pos] at h1
      calc (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two]; ring_nf
        _ ≤ Real.exp (Real.log (T / 4)) := Real.exp_le_exp.mpr hlog_le
        _ = T / 4 := Real.exp_log (by positivity)
    refine ⟨?_, ?_⟩
    · dsimp only [Tk]; rw [le_div_iff₀ h2k_pos]; linarith
    · dsimp only [Tk]; exact div_le_self hT_pos.le h2k_ge1
  let Zk : ℕ → Finset ℂ := fun k ↦ Z_hi.filter (fun ρ : ℂ ↦ Tk k / 2 ≤ |ρ.im| ∧ |ρ.im| ≤ Tk k)
  have hcover : Z_hi ⊆ (Finset.range (K_dyad + 1)).biUnion Zk := by
    intro ρ hρ
    rw [Finset.mem_filter, RiemannZeta.mem_zetaZerosInBox] at hρ
    obtain ⟨⟨hρ0, hρσ, hρ1, hρ_T⟩, hρ_4⟩ := hρ
    have hρ_im_pos : 0 < |ρ.im| := by linarith
    have hq_ge1 : 1 ≤ T / |ρ.im| := (one_le_div hρ_im_pos).mpr hρ_T
    set k : ℕ := Nat.floor (Real.log (T / |ρ.im|) / Real.log 2)
    have hk_nn : 0 ≤ Real.log (T / |ρ.im|) / Real.log 2 :=
      div_nonneg (Real.log_nonneg hq_ge1) hlog2_pos.le
    have hk_le : (k : ℝ) ≤ Real.log (T / |ρ.im|) / Real.log 2 := Nat.floor_le hk_nn
    have hk_gt : Real.log (T / |ρ.im|) / Real.log 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk_lt_K : k < K_dyad + 1 := by
      have hlog_lt : Real.log (T / |ρ.im|) < Real.log (T / 4) :=
        Real.log_lt_log (by positivity) (div_lt_div_of_pos_left hT_pos (by norm_num) hρ_4)
      have hdiv_lt : Real.log (T / |ρ.im|) / Real.log 2 < Real.log (T / 4) / Real.log 2 :=
        div_lt_div_of_pos_right hlog_lt hlog2_pos
      have hlt_real : (k : ℝ) < (K_dyad : ℝ) + 1 := hk_le.trans_lt (hdiv_lt.trans hK_gt)
      exact_mod_cast hlt_real
    have h2k_le : (2 : ℝ) ^ k ≤ T / |ρ.im| := by
      rw [le_div_iff₀ hlog2_pos] at hk_le
      calc (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two]; ring_nf
        _ ≤ Real.exp (Real.log (T / |ρ.im|)) := Real.exp_le_exp.mpr hk_le
        _ = T / |ρ.im| := Real.exp_log (by positivity)
    have h2k1_gt : T / |ρ.im| < (2 : ℝ) ^ (k + 1) := by
      rw [div_lt_iff₀ hlog2_pos] at hk_gt
      calc T / |ρ.im| = Real.exp (Real.log (T / |ρ.im|)) := (Real.exp_log (by positivity)).symm
        _ < Real.exp (((k : ℝ) + 1) * Real.log 2) := Real.exp_lt_exp.mpr hk_gt
        _ = (2 : ℝ) ^ (k + 1) := by
            rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one,
              Real.rpow_def_of_pos zero_lt_two]; ring_nf
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos zero_lt_two k
    rw [Finset.mem_biUnion]
    refine ⟨k, Finset.mem_range.mpr hk_lt_K, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩⟩
    · rw [Finset.mem_filter, RiemannZeta.mem_zetaZerosInBox]
      exact ⟨⟨hρ0, hρσ, hρ1, hρ_T⟩, hρ_4⟩
    · dsimp only [Tk]
      rw [div_div, div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hρ_im_pos, pow_succ] at h2k1_gt
      linarith
    · dsimp only [Tk]
      rw [le_div_iff₀ h2k_pos]
      rw [le_div_iff₀ hρ_im_pos] at h2k_le
      linarith [mul_comm ((2 : ℝ) ^ k) |ρ.im|]
  have hex_band : ∀ k ∈ Finset.range (K_dyad + 1),
      ∃ Sk : Finset ℂ, Sk ⊆ Zk k ∧
        (∀ ρ₁ ∈ Sk, ∀ ρ₂ ∈ Sk, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) ∧
        ∑ ρ ∈ Zk k, (RiemannZeta.zetaZeroOrder ρ : ℝ) ≤
          2 * C₀ * Real.log T * (Sk.card : ℝ) := by
    intro k hk
    obtain ⟨hTk4, hTkT⟩ := hTk_bounds k hk
    obtain ⟨S₁, S₂, hS₁_sub, hS₂_sub, hS₁_sep, hS₂_sep, hsum_k⟩ :=
      hsep_red (Tk k) (Zk k) (by linarith) fun ρ hρ ↦ by
        rw [Finset.mem_filter, Finset.mem_filter, RiemannZeta.mem_zetaZerosInBox] at hρ
        obtain ⟨⟨⟨hρ0, hρσ, hρ1, _⟩, _⟩, _, hρ_hi⟩ := hρ
        exact ⟨hρ0, hσ0.trans hρσ, hρ1, hρ_hi⟩
    have hlogTk_le : Real.log (Tk k) ≤ Real.log T := Real.log_le_log (by linarith) hTkT
    have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    by_cases hcard : S₁.card ≤ S₂.card
    · refine ⟨S₂, hS₂_sub, hS₂_sep, hsum_k.trans ?_⟩
      have hcard_r : (S₁.card : ℝ) ≤ (S₂.card : ℝ) := Nat.cast_le.mpr hcard
      have h1 : (S₁.card : ℝ) + (S₂.card : ℝ) ≤ 2 * (S₂.card : ℝ) := by linarith
      calc C₀ * Real.log (Tk k) * ((S₁.card : ℝ) + (S₂.card : ℝ))
          ≤ C₀ * Real.log T * (2 * (S₂.card : ℝ)) := by gcongr
        _ = 2 * C₀ * Real.log T * (S₂.card : ℝ) := by ring
    · push Not at hcard
      refine ⟨S₁, hS₁_sub, hS₁_sep, hsum_k.trans ?_⟩
      have hcard_r : (S₂.card : ℝ) ≤ (S₁.card : ℝ) := Nat.cast_le.mpr hcard.le
      have h1 : (S₁.card : ℝ) + (S₂.card : ℝ) ≤ 2 * (S₁.card : ℝ) := by linarith
      calc C₀ * Real.log (Tk k) * ((S₁.card : ℝ) + (S₂.card : ℝ))
          ≤ C₀ * Real.log T * (2 * (S₁.card : ℝ)) := by gcongr
        _ = 2 * C₀ * Real.log T * (S₁.card : ℝ) := by ring
  choose S_fam hS_sub hS_sep hS_bd using hex_band
  have hne_range : (Finset.range (K_dyad + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨k_max, hk_max_mem, hk_max_ge⟩ := Finset.exists_max_image
    (Finset.range (K_dyad + 1))
    (fun k ↦ if hk : k ∈ Finset.range (K_dyad + 1) then (S_fam k hk).card else 0) hne_range
  set S : Finset ℂ := S_fam k_max hk_max_mem
  obtain ⟨hT0_4, hT0_T⟩ := hTk_bounds k_max hk_max_mem
  refine ⟨Tk k_max, S, hT0_4, hT0_T, fun ρ hρ ↦ ?_, hS_sep k_max hk_max_mem, ?_⟩
  · have hmem := hS_sub k_max hk_max_mem hρ
    rw [Finset.mem_filter, Finset.mem_filter, RiemannZeta.mem_zetaZerosInBox] at hmem
    obtain ⟨⟨⟨hρ0, hρσ, hρ1, _⟩, _⟩, hρ_lo, hρ_hi⟩ := hmem
    have hlt1 : ρ.re < 1 := by
      rcases lt_or_eq_of_le hρ1 with hlt | heq
      · exact hlt
      · exact absurd hρ0 (riemannZeta_ne_zero_of_one_le_re (by linarith))
    exact ⟨hρ0, hρσ, hlt1, hρ_lo, hρ_hi⟩
  · have hbiUnion_le : ∀ s : Finset ℕ,
        ∑ ρ ∈ s.biUnion Zk, (RiemannZeta.zetaZeroOrder ρ : ℝ) ≤
          ∑ k ∈ s, ∑ ρ ∈ Zk k, (RiemannZeta.zetaZeroOrder ρ : ℝ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hunion := Finset.sum_union_inter (s₁ := Zk a) (s₂ := s.biUnion Zk)
          (f := fun ρ : ℂ ↦ (RiemannZeta.zetaZeroOrder ρ : ℝ))
        have hnn : 0 ≤ ∑ x ∈ Zk a ∩ s.biUnion Zk, (RiemannZeta.zetaZeroOrder x : ℝ) :=
          Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
        linarith
    have hhi_sum : ∑ ρ ∈ Z_hi, (RiemannZeta.zetaZeroOrder ρ : ℝ) ≤
        4 * C₀ * (Real.log T + 1) ^ 2 * (S.card : ℝ) := by
      calc ∑ ρ ∈ Z_hi, (RiemannZeta.zetaZeroOrder ρ : ℝ)
          ≤ ∑ ρ ∈ (Finset.range (K_dyad + 1)).biUnion Zk,
              (RiemannZeta.zetaZeroOrder ρ : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ ↦ Nat.cast_nonneg _
        _ ≤ ∑ k ∈ Finset.range (K_dyad + 1),
              ∑ ρ ∈ Zk k, (RiemannZeta.zetaZeroOrder ρ : ℝ) :=
            hbiUnion_le (Finset.range (K_dyad + 1))
        _ ≤ ∑ k ∈ Finset.range (K_dyad + 1), (2 * C₀ * Real.log T * (S.card : ℝ)) := by
            refine Finset.sum_le_sum fun k hk ↦ (hS_bd k hk).trans ?_
            have hcard_le : ((S_fam k hk).card : ℝ) ≤ (S.card : ℝ) := by
              have h1 := hk_max_ge k hk
              simp only [hk, hk_max_mem, ↓reduceDIte] at h1
              exact Nat.cast_le.mpr h1
            have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
            gcongr
        _ = ((K_dyad + 1 : ℕ) : ℝ) * (2 * C₀ * Real.log T * (S.card : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (2 * (Real.log T + 1)) * (2 * C₀ * (Real.log T + 1) * (S.card : ℝ)) := by
            have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
            gcongr
            linarith
        _ = 4 * C₀ * (Real.log T + 1) ^ 2 * (S.card : ℝ) := by ring
    have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    have hlog_sq_ge1 : 1 ≤ (Real.log T + 1) ^ 2 := one_le_pow₀ (by linarith)
    have hlo_r : (∑ ρ ∈ Z_lo, RiemannZeta.zetaZeroOrder ρ : ℝ) ≤
        (N_low : ℝ) * (Real.log T + 1) ^ 2 * ((S.card : ℝ) + 1) := by
      have h1 : (∑ ρ ∈ Z_lo, RiemannZeta.zetaZeroOrder ρ : ℝ) ≤ (N_low : ℝ) := by
        exact_mod_cast hlo_le
      calc (∑ ρ ∈ Z_lo, RiemannZeta.zetaZeroOrder ρ : ℝ) ≤ (N_low : ℝ) := h1
        _ = (N_low : ℝ) * 1 * 1 := by ring
        _ ≤ (N_low : ℝ) * (Real.log T + 1) ^ 2 * ((S.card : ℝ) + 1) := by gcongr; linarith
    rw [hsplit_box, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
    calc (∑ ρ ∈ Z_lo, (RiemannZeta.zetaZeroOrder ρ : ℝ)) +
          (∑ ρ ∈ Z_hi, (RiemannZeta.zetaZeroOrder ρ : ℝ))
        ≤ (N_low : ℝ) * (Real.log T + 1) ^ 2 * ((S.card : ℝ) + 1) +
            4 * C₀ * (Real.log T + 1) ^ 2 * ((S.card : ℝ) + 1) := by
          refine add_le_add hlo_r (hhi_sum.trans ?_)
          gcongr
          linarith
      _ ≤ (4 * C₀ + (N_low : ℝ) + 1) * (Real.log T + 1) ^ 2 * ((S.card : ℝ) + 1) := by
          have : 0 ≤ (Real.log T + 1) ^ 2 * ((S.card : ℝ) + 1) := by positivity
          nlinarith

/-! ### Section 2: Mollified Zeta Gaussian-Perron Integral (`\eqref{eq:3.7}`–`\eqref{eq:3.9}`) -/

/-- Mollified zeta Gaussian-smoothed Perron integral (`\eqref{eq:3.7}`):
`I(ρ) := (2πi)⁻¹ ∫_{(3)} M_X(s + ρ) ζ(s + ρ) exp(s² / L + λ s) s⁻¹ ds`. -/
public noncomputable def mollifierGaussIntegral (X : ℕ) (L lam : ℝ) (ρ : ℂ) : ℂ :=
  ((2 * Real.pi : ℂ))⁻¹ *
    ∫ t : ℝ,
      mollifierPoly X ((3 : ℂ) + (t : ℂ) * I + ρ) *
        riemannZeta ((3 : ℂ) + (t : ℂ) * I + ρ) *
        Complex.exp (((3 : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
          (lam : ℂ) * ((3 : ℂ) + (t : ℂ) * I)) /
      ((3 : ℂ) + (t : ℂ) * I)

/-- Definitional expansion of `mollifierGaussIntegral`. -/
public theorem mollifierGaussIntegral_def (X : ℕ) (L lam : ℝ) (ρ : ℂ) :
    mollifierGaussIntegral X L lam ρ =
      ((2 * Real.pi : ℂ))⁻¹ *
        ∫ t : ℝ,
          mollifierPoly X ((3 : ℂ) + (t : ℂ) * I + ρ) *
            riemannZeta ((3 : ℂ) + (t : ℂ) * I + ρ) *
            Complex.exp (((3 : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
              (lam : ℂ) * ((3 : ℂ) + (t : ℂ) * I)) /
          ((3 : ℂ) + (t : ℂ) * I) := by
  rfl

/-- Dirichlet-series expansion of `mollifierGaussIntegral` on `Re s = 3` (`\eqref{eq:3.7}`, first
equality): when `0 < L` and `0 ≤ ρ.re`, interchanging the Gaussian vertical integral and the
absolutely convergent Dirichlet series `∑ a_n n^{-(s + ρ)}` yields
`I(ρ) = ∑'_{n} a_n n^{-ρ} f(n)`. -/
public theorem mollifierGaussIntegral_eq_tsum (X : ℕ) {L lam : ℝ} (hL : 0 < L)
    {ρ : ℂ} (hρ0 : 0 ≤ ρ.re) :
    mollifierGaussIntegral X L lam ρ =
      ∑' n : ℕ, mollifierCoeff X n * (n : ℂ) ^ (-ρ) *
        gaussianPerronWeight L lam n := by
  have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  set K₀ : ℝ := (1 / 3 : ℝ) * Real.exp (9 / L + 3 * lam)
  let F : ℕ → ℝ → ℂ := fun n t ↦
    mollifierCoeff X n * (n : ℂ) ^ (-((3 : ℂ) + (t : ℂ) * I + ρ)) *
      Complex.exp (((3 : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
        (lam : ℂ) * ((3 : ℂ) + (t : ℂ) * I)) /
    ((3 : ℂ) + (t : ℂ) * I)
  let B : ℕ → ℝ := fun n ↦ if n = 0 then 0 else K₀ * (n : ℝ) ^ (-2 : ℝ)
  have hB_sum : Summable B := by
    have hp : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ)) := by simp
    refine (hp.mul_left K₀).of_nonneg_of_le (fun n ↦ by dsimp only [B]; split_ifs <;> positivity)
      (fun n ↦ ?_)
    dsimp only [B]
    split_ifs with hn
    · subst hn; simp
    · exact le_rfl
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have : F 0 = fun _ ↦ 0 := by ext t; simp [F]
      rw [this]; exact aestronglyMeasurable_const
    · have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hcont : Continuous (F n) := by
        refine Continuous.div ?_ (by fun_prop) fun t ↦ ?_
        · refine Continuous.mul (Continuous.mul continuous_const ?_) (by fun_prop)
          exact (by fun_prop : Continuous fun t : ℝ ↦
            -((3 : ℂ) + (t : ℂ) * I + ρ)).const_cpow (Or.inl hn_ne)
        · intro h0
          have := congrArg Complex.re h0
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero, zero_re, re_ofNat] at this
          norm_num at this
      exact hcont.aestronglyMeasurable
  have hF_dom : ∀ (n : ℕ) (t : ℝ), ‖F n t‖ ≤ B n * Real.exp (-(t ^ 2 / L)) := by
    intro n t
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F, B]
    · dsimp only [F, B]
      simp only [hn, ↓reduceIte]
      have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have ha_le : ‖mollifierCoeff X n‖ ≤ (n : ℝ) := by
        refine (norm_mollifierCoeff_le_iterDivCount X n).trans ?_
        have h1 : (RiemannZeta.iterDivCount 2 n : ℝ) = (n.divisors.card : ℝ) := by
          exact_mod_cast RiemannZeta.iterDivCount_two_eq_card_divisors n
        rw [h1]
        have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd ↦ by
          rw [Nat.mem_divisors] at hd
          rw [Finset.mem_Icc]
          exact ⟨Nat.pos_of_dvd_of_pos hd.1 (Nat.pos_of_ne_zero hn), Nat.le_of_dvd (by omega) hd.1⟩
        have hcard : n.divisors.card ≤ n := by
          calc n.divisors.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card hsub
            _ = n := by rw [Nat.card_Icc]; omega
        exact_mod_cast hcard
      have hpow_le : ‖(n : ℂ) ^ (-((3 : ℂ) + (t : ℂ) * I + ρ))‖ ≤ (n : ℝ) ^ (-3 : ℝ) := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        refine Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1) ?_
        simp only [neg_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, re_ofNat]
        linarith
      have hre_exp : (((3 : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
          (lam : ℂ) * ((3 : ℂ) + (t : ℂ) * I)).re = 9 / L + 3 * lam - t ^ 2 / L := by
        have hsq : ((3 : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) =
            (((9 - t ^ 2) / L : ℝ) : ℂ) + (((6 * t / L : ℝ) : ℂ)) * I := by
          apply Complex.ext
          · simp [sq, div_ofReal_re]; ring
          · simp [sq, div_ofReal_im]; ring
        rw [hsq]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, re_ofNat]
        ring
      have hden : (3 : ℝ) ≤ ‖(3 : ℂ) + (t : ℂ) * I‖ := by
        calc (3 : ℝ) = |((3 : ℂ) + (t : ℂ) * I).re| := by simp
          _ ≤ ‖(3 : ℂ) + (t : ℂ) * I‖ := Complex.abs_re_le_norm _
      have hnat_rpow : (n : ℝ) * (n : ℝ) ^ (-3 : ℝ) = (n : ℝ) ^ (-2 : ℝ) := by
        calc (n : ℝ) * (n : ℝ) ^ (-3 : ℝ) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-3 : ℝ) := by
              rw [Real.rpow_one]
          _ = (n : ℝ) ^ ((1 : ℝ) + (-3 : ℝ)) := (Real.rpow_add hn_pos _ _).symm
          _ = (n : ℝ) ^ (-2 : ℝ) := by norm_num
      rw [norm_div, norm_mul, norm_mul, Complex.norm_exp, hre_exp]
      calc ‖mollifierCoeff X n‖ * ‖(n : ℂ) ^ (-((3 : ℂ) + (t : ℂ) * I + ρ))‖ *
            Real.exp (9 / L + 3 * lam - t ^ 2 / L) / ‖(3 : ℂ) + (t : ℂ) * I‖
          ≤ (n : ℝ) * (n : ℝ) ^ (-3 : ℝ) *
              (Real.exp (9 / L + 3 * lam) * Real.exp (-(t ^ 2 / L))) / 3 := by
            refine div_le_div₀ (by positivity) ?_ (by norm_num) hden
            rw [sub_eq_add_neg, Real.exp_add]
            gcongr
        _ = K₀ * ((n : ℝ) * (n : ℝ) ^ (-3 : ℝ)) * Real.exp (-(t ^ 2 / L)) := by
            dsimp only [K₀]; ring
        _ = K₀ * (n : ℝ) ^ (-2 : ℝ) * Real.exp (-(t ^ 2 / L)) := by rw [hnat_rpow]
  have hF_int : ∀ n : ℕ, Integrable (F n) volume := by
    intro n
    have hdom : Integrable (fun t : ℝ ↦ B n * Real.exp (-(t ^ 2 / L))) volume := by
      convert (integrable_exp_neg_mul_sq (one_div_pos.mpr hL)).const_mul (B n) using 1
      ext t; ring_nf
    exact hdom.mono' (hF_meas n) (Eventually.of_forall (hF_dom n))
  have hF_sum : Summable (fun n : ℕ ↦ ∫ t : ℝ, ‖F n t‖) := by
    refine (hB_sum.mul_right (2 * Real.sqrt L)).of_nonneg_of_le
      (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    have hdom : Integrable (fun t : ℝ ↦ B n * Real.exp (-(t ^ 2 / L))) volume := by
      convert (integrable_exp_neg_mul_sq (one_div_pos.mpr hL)).const_mul (B n) using 1
      ext t; ring_nf
    refine (integral_mono (hF_int n).norm hdom (hF_dom n)).trans ?_
    rw [integral_const_mul]
    have hB_nn : 0 ≤ B n := by dsimp only [B]; split_ifs <;> positivity
    exact mul_le_mul_of_nonneg_left (integral_exp_neg_sq_div_le hL) hB_nn
  have hptwise : ∀ t : ℝ,
      mollifierPoly X ((3 : ℂ) + (t : ℂ) * I + ρ) *
        riemannZeta ((3 : ℂ) + (t : ℂ) * I + ρ) *
        Complex.exp (((3 : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
          (lam : ℂ) * ((3 : ℂ) + (t : ℂ) * I)) /
      ((3 : ℂ) + (t : ℂ) * I) = ∑' n : ℕ, F n t := by
    intro t
    set z : ℂ := (3 : ℂ) + (t : ℂ) * I + ρ
    have hz_re : 1 < z.re := by
      simp only [z, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, re_ofNat]
      linarith
    obtain ⟨hL_sum, hL_eq⟩ := LSeries_mollifierCoeff_eq X hz_re
    rw [mul_comm (mollifierPoly X z), ← hL_eq]
    unfold LSeries
    set C_t : ℂ := Complex.exp (((3 : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
      (lam : ℂ) * ((3 : ℂ) + (t : ℂ) * I)) / ((3 : ℂ) + (t : ℂ) * I)
    have hmul_eq : (∑' n : ℕ, LSeries.term (mollifierCoeff X) z n) *
        Complex.exp (((3 : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
          (lam : ℂ) * ((3 : ℂ) + (t : ℂ) * I)) / ((3 : ℂ) + (t : ℂ) * I) =
        ∑' n : ℕ, LSeries.term (mollifierCoeff X) z n * C_t := by
      rw [mul_div_assoc, ← hL_sum.tsum_mul_right C_t]
    rw [hmul_eq]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term, F]
    · simp only [LSeries.term, hn, ↓reduceIte, Complex.cpow_neg, div_eq_mul_inv, F, z, C_t]
      ring
  have hterm_eq : ∀ n : ℕ,
      ((2 * Real.pi : ℂ))⁻¹ * ∫ t : ℝ, F n t =
        mollifierCoeff X n * (n : ℂ) ^ (-ρ) * gaussianPerronWeight L lam n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have : F 0 = fun _ ↦ 0 := by ext t; simp [F]
      simp [this]
    · have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hfactor : ∀ t : ℝ, F n t =
          (mollifierCoeff X n * (n : ℂ) ^ (-ρ)) *
            (Complex.exp (((3 : ℂ) + (t : ℂ) * I) ^ 2 / (L : ℂ) +
              ((lam - Real.log (n : ℝ) : ℝ) : ℂ) * ((3 : ℂ) + (t : ℂ) * I)) /
              ((3 : ℂ) + (t : ℂ) * I)) := by
        intro t
        set w : ℂ := (3 : ℂ) + (t : ℂ) * I
        have hcpow_split : (n : ℂ) ^ (-(w + ρ)) =
            (n : ℂ) ^ (-ρ) * Complex.exp (-((Real.log (n : ℝ) : ℝ) : ℂ) * w) := by
          rw [Complex.cpow_def_of_ne_zero hn_ne, Complex.cpow_def_of_ne_zero hn_ne,
            ← Complex.exp_add, ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
          congr 1; ring
        have hexp_comb : Complex.exp (-((Real.log (n : ℝ) : ℝ) : ℂ) * w) *
            Complex.exp (w ^ 2 / (L : ℂ) + (lam : ℂ) * w) =
            Complex.exp (w ^ 2 / (L : ℂ) +
              ((lam - Real.log (n : ℝ) : ℝ) : ℂ) * w) := by
          rw [← Complex.exp_add, Complex.ofReal_sub]
          congr 1; ring
        dsimp only [F]
        calc mollifierCoeff X n * (n : ℂ) ^ (-(w + ρ)) *
              Complex.exp (w ^ 2 / (L : ℂ) + (lam : ℂ) * w) / w
            = mollifierCoeff X n * (n : ℂ) ^ (-ρ) *
                (Complex.exp (-((Real.log (n : ℝ) : ℝ) : ℂ) * w) *
                  Complex.exp (w ^ 2 / (L : ℂ) + (lam : ℂ) * w)) / w := by
                rw [hcpow_split]; ring
          _ = (mollifierCoeff X n * (n : ℂ) ^ (-ρ)) *
                (Complex.exp (w ^ 2 / (L : ℂ) +
                  ((lam - Real.log (n : ℝ) : ℝ) : ℂ) * w) / w) := by
                rw [hexp_comb]; ring
      simp_rw [hfactor, integral_const_mul, gaussianPerronWeight_eq]
      ring
  have hsum_int : Summable (fun n : ℕ ↦ ∫ t : ℝ, F n t) :=
    hF_sum.of_norm_bounded fun n ↦ norm_integral_le_integral_norm _
  dsimp only [mollifierGaussIntegral]
  simp_rw [hptwise]
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum,
    ← hsum_int.tsum_mul_left ((2 * Real.pi : ℂ))⁻¹]
  exact tsum_congr hterm_eq

/-- Expansion of `mollifierGaussIntegral` into the main term `1`, the finite Dirichlet polynomial
over `X < n ≤ ⌊e^{λ + 3}⌋`, and the error terms from `n = 1` and `n > ⌊e^{λ + 3}⌋`
(`\eqref{eq:3.8}`–`\eqref{eq:3.9}`): for `1 ≤ X`, `2 ≤ L`, `0 ≤ lam ≤ L`, and `0 ≤ ρ.re`,
`‖I(ρ) - 1 - ∑_{n ∈ (X, ⌊e^{λ + 3}⌋]} a_n n^{-ρ} f(n)‖ ≤
  e^8 √L e^{-4λ} + 16 e^{9/2} √L e^{-L/2}`. -/
public theorem norm_mollifierGaussIntegral_sub_sum_le {X : ℕ} (hX : 1 ≤ X)
    {L lam : ℝ} (hL : 2 ≤ L) (hlam0 : 0 ≤ lam) (hlamL : lam ≤ L)
    {ρ : ℂ} (hρ0 : 0 ≤ ρ.re) :
    let Y₁_nat : ℕ := Nat.floor (Real.exp (lam + 3))
    ‖mollifierGaussIntegral X L lam ρ - 1 -
        ∑ n ∈ Finset.Ioc X Y₁_nat,
          mollifierCoeff X n * (n : ℂ) ^ (-ρ) * gaussianPerronWeight L lam n‖ ≤
      Real.exp 8 * Real.sqrt L * Real.exp (-4 * lam) +
        16 * Real.exp (9 / 2 : ℝ) * Real.sqrt L * Real.exp (-L / 2) := by
  intro Y₁_nat
  have hL_pos : 0 < L := by linarith
  let term : ℕ → ℂ := fun n ↦
    mollifierCoeff X n * (n : ℂ) ^ (-ρ) * gaussianPerronWeight L lam n
  have htail := sum_tail_mollifierConv_gaussianPerronWeight_le hL hlam0 hlamL X hρ0
  dsimp only at htail
  have hsummable_shift : Summable (fun k : ℕ ↦ term (k + (Y₁_nat + 1))) :=
    (htail.1.comp_injective (add_left_injective (Y₁_nat + 1))).congr fun k ↦ by
      dsimp only [Function.comp_apply, Y₁_nat]
      split_ifs with hgt
      · rfl
      · omega
  have hsummable_all : Summable term :=
    (summable_nat_add_iff (Y₁_nat + 1)).mp hsummable_shift
  have htsum_tail_eq : ∑' k : ℕ, term (k + (Y₁_nat + 1)) =
      ∑' n : ℕ, if Y₁_nat < n then term n else 0 := by
    rw [← htail.1.sum_add_tsum_nat_add (Y₁_nat + 1)]
    have hzero : ∑ i ∈ Finset.range (Y₁_nat + 1), (if Y₁_nat < i then term i else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Finset.mem_range] at hi
        simp [show ¬ Y₁_nat < i by omega]
    rw [hzero, zero_add]
    exact tsum_congr fun k ↦ by
      dsimp only [Y₁_nat]
      split_ifs with hgt
      · rfl
      · omega
  have hY1_ge1 : 1 ≤ Y₁_nat := by
    have h1 : ((1 : ℕ) : ℝ) ≤ Real.exp (lam + 3) := by
      rw [Nat.cast_one]; exact Real.one_le_exp (by linarith)
    exact Nat.le_floor h1
  have hprefix_eq : ∑ n ∈ Finset.range (Y₁_nat + 1), term n =
      gaussianPerronWeight L lam 1 +
        ∑ n ∈ Finset.Ioc X Y₁_nat, term n := by
    have hsplit_range : Finset.range (Y₁_nat + 1) =
        insert 0 (insert 1 (Finset.Icc 2 Y₁_nat)) := by
      ext n
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit_range, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hterm0 : term 0 = 0 := by simp [term]
    have hterm1 : term 1 = gaussianPerronWeight L lam 1 := by
      simp [term, mollifierCoeff_one hX]
    rw [hterm0, zero_add, hterm1]
    congr 1
    have hfilter_eq : (Finset.Icc 2 Y₁_nat).filter (fun n : ℕ ↦ X < n) =
        Finset.Ioc X Y₁_nat := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    rw [← hfilter_eq]
    symm
    refine Finset.sum_filter_of_ne fun n hn hne ↦ ?_
    rw [Finset.mem_Icc] at hn
    by_contra hnot
    push Not at hnot
    exact hne (by simp [term, mollifierCoeff_eq_zero_of_le hn.1 hnot])
  have hdiff : mollifierGaussIntegral X L lam ρ - 1 -
      ∑ n ∈ Finset.Ioc X Y₁_nat,
        mollifierCoeff X n * (n : ℂ) ^ (-ρ) * gaussianPerronWeight L lam n =
      (gaussianPerronWeight L lam 1 - 1) +
        (∑' n : ℕ, if Y₁_nat < n then term n else 0) := by
    rw [mollifierGaussIntegral_eq_tsum X hL_pos hρ0,
      ← hsummable_all.sum_add_tsum_nat_add (Y₁_nat + 1),
      hprefix_eq, htsum_tail_eq]
    change (gaussianPerronWeight L lam 1 + ∑ n ∈ Finset.Ioc X Y₁_nat, term n) +
        (∑' n : ℕ, if Y₁_nat < n then term n else 0) - 1 -
        ∑ n ∈ Finset.Ioc X Y₁_nat, term n = _
    ring
  rw [hdiff]
  refine (norm_add_le _ _).trans ?_
  exact add_le_add (norm_gaussianPerronWeight_one_sub_one_le hL lam) htail.2

end Papers.arxiv_2310_04544
