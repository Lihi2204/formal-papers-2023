module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. V. Semenova, S. G. Solodky, "About
   optimization of methods for mixed derivatives of bivariate functions", arXiv:2309.09710,
   https://arxiv.org/abs/2309.09710v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_09710/README.md.
-/

public import Papers.arxiv_2309_09710.Section3CThresholds

/-!
# Section 3 (Part 2): Hyperbolic-Cross Perturbation Error in $C(Q)$ (Lemma 3.2)

Formalizes Lemma 3.2 of Y. V. Semenova and S. G. Solodky,
*About optimization of methods for mixed derivatives of bivariate functions*
(`main.tex`, `arXiv:2309.09710v1`, lines 1013–1102), establishing
upper bounds in $C(Q)$ for the coefficient-perturbation difference
$\|\mathcal{D}^{(r_1, r_2)}_{n, \gamma} f - \mathcal{D}^{(r_1, r_2)}_{n, \gamma} f_\delta\|_{C}$
under $\ell_p$ noise ($1 \le p \le \infty$) across all smoothness-order and anisotropy regimes.

## Main declarations

* `lemma_boundPertHCC_eq_one`, `lemma_boundPertHCC_eq_reg`, `lemma_boundPertHCC_eq_crit`
  (Case I: $r_1 = r_2$).
* `lemma_boundPertHCC_succ_one`, `lemma_boundPertHCC_succ_gt` (Case II: $r_1 = r_2 + 1$).
* `lemma_boundPertHCC_gt_succ` (Case III: $r_1 > r_2 + 1$).

## Source correspondence

* `main.tex`, Lemma 3.2 `\label{lemma_BoundPertHCC}`
  (lines 1013–1102).

## Formalization notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2309_09710

/-! ### 1. Master Shifted Hyperbolic-Cross Reduction and Inner Lattice Sums -/

private lemma norm_hcTruncC_sub_le_shift_sum {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    {n γ : ℝ} (hγ : 1 ≤ γ) (f : L2Square) (fδ : ℕ × ℕ → ℝ) :
    ‖hcTruncC r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
        hcTruncC r₁ r₂ n γ fδ‖ ≤
      (2 : ℝ) ^ (r₁ + r₂ + 1) *
        ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
          ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
            ∑ ij ∈ Real.hyperbolicCross (lm.1 + r₁) (lm.2 + r₂) n γ,
              |fourierLegendreCoeff f ij.1 ij.2 - fδ ij| *
                (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) *
                (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2) := by
  let ξ : ℕ × ℕ → ℝ := fun ij ↦ fourierLegendreCoeff f ij.1 ij.2 - fδ ij
  let Ω := Real.hyperbolicCross r₁ r₂ n γ
  let F : ℕ × ℕ → ℝ := fun lm ↦
    (2 : ℝ) ^ (r₁ + r₂ + 1) * ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
      ∑ ij ∈ Real.hyperbolicCross (lm.1 + r₁) (lm.2 + r₂) n γ,
        |ξ ij| * (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)
  rw [hcTruncC_def, hcTruncC_def, truncOpC_sub]
  have hnorm := norm_truncOpC_le hr₁ hr₂ Ω ξ
  have hterm : ∀ lm : ℕ × ℕ,
      Real.sqrt ((lm.1 : ℝ) + 1 / 2) * Real.sqrt ((lm.2 : ℝ) + 1 / 2) *
        |∑ ij ∈ Ω, ξ ij * fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2| ≤
      F lm := by
    intro lm
    have habs :
        |∑ ij ∈ Ω, ξ ij * fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2| ≤
          ∑ ij ∈ Ω, |ξ ij| * fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ij _ ↦ ?_)
      have hcoeff_nn : 0 ≤ fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2 := by
        rw [fourierLegendreCoeff_basisDerivL2 hr₁ hr₂]
        exact mul_nonneg (mul_nonneg (by positivity) (Polynomial.legendreDerivCoeff_nonneg _ _ _))
          (Polynomial.legendreDerivCoeff_nonneg _ _ _)
      rw [abs_mul, abs_of_nonneg hcoeff_nn]
    have hfilt_eq :
        Ω.filter (fun ij ↦ lm.1 + r₁ ≤ ij.1 ∧ lm.2 + r₂ ≤ ij.2) =
          Real.hyperbolicCross (lm.1 + r₁) (lm.2 + r₂) n γ := by
      ext ij
      simp only [Ω, Finset.mem_filter, Real.mem_hyperbolicCross_iff hr₁ hr₂ hγ,
        Real.mem_hyperbolicCross_iff (by omega : 1 ≤ lm.1 + r₁) (by omega : 1 ≤ lm.2 + r₂) hγ]
      constructor
      · rintro ⟨⟨_, _, h3⟩, h4, h5⟩
        exact ⟨h4, h5, h3⟩
      · rintro ⟨h4, h5, h3⟩
        exact ⟨⟨by omega, by omega, h3⟩, h4, h5⟩
    calc Real.sqrt ((lm.1 : ℝ) + 1 / 2) * Real.sqrt ((lm.2 : ℝ) + 1 / 2) *
          |∑ ij ∈ Ω, ξ ij * fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2|
        ≤ Real.sqrt ((lm.1 : ℝ) + 1 / 2) * Real.sqrt ((lm.2 : ℝ) + 1 / 2) *
            ∑ ij ∈ Ω, |ξ ij| * fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2 :=
          mul_le_mul_of_nonneg_left habs (by positivity)
      _ = ∑ ij ∈ Ω, |ξ ij| *
            (Real.sqrt ((lm.1 : ℝ) + 1 / 2) * Real.sqrt ((lm.2 : ℝ) + 1 / 2) *
              fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ij _ ↦ by ring
      _ ≤ ∑ ij ∈ Ω, |ξ ij| *
            (if lm.1 + r₁ ≤ ij.1 ∧ lm.2 + r₂ ≤ ij.2 then
              (2 : ℝ) ^ (r₁ + r₂ + 1) * ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
                (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)
            else 0) :=
          Finset.sum_le_sum fun ij _ ↦ mul_le_mul_of_nonneg_left
            (sqrt_mul_basisDerivL2_coeff_le hr₁ hr₂ ij.1 ij.2 lm.1 lm.2) (abs_nonneg _)
      _ = ∑ ij ∈ Ω,
            (if lm.1 + r₁ ≤ ij.1 ∧ lm.2 + r₂ ≤ ij.2 then
              ((2 : ℝ) ^ (r₁ + r₂ + 1) * ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2)) *
                (|ξ ij| * (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) *
                  (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2))
            else 0) := by
          refine Finset.sum_congr rfl fun ij _ ↦ ?_
          split_ifs <;> ring
      _ = F lm := by
          rw [← Finset.sum_filter, ← Finset.mul_sum, hfilt_eq]
  have hsupp : ∀ lm ∉ Real.hyperbolicCrossShift r₁ r₂ n γ, F lm = 0 := by
    intro lm hnot
    have hemp : Real.hyperbolicCross (lm.1 + r₁) (lm.2 + r₂) n γ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ij hij
      rw [Real.mem_hyperbolicCross_iff (by omega : 1 ≤ lm.1 + r₁)
        (by omega : 1 ≤ lm.2 + r₂) hγ] at hij
      have hL1 : (1 : ℝ) ≤ ((lm.1 + r₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ lm.1 + r₁)
      have hM1 : (1 : ℝ) ≤ ((lm.2 + r₂ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ lm.2 + r₂)
      have hL_le : ((lm.1 + r₁ : ℕ) : ℝ) ≤ (ij.1 : ℝ) := by exact_mod_cast hij.1
      have hM_le : ((lm.2 + r₂ : ℕ) : ℝ) ≤ (ij.2 : ℝ) := by exact_mod_cast hij.2.1
      have hpow_le : ((lm.2 + r₂ : ℕ) : ℝ) ^ γ ≤ (ij.2 : ℝ) ^ γ :=
        Real.rpow_le_rpow (by positivity) hM_le (by linarith)
      have hprod : ((lm.1 + r₁ : ℕ) : ℝ) * ((lm.2 + r₂ : ℕ) : ℝ) ^ γ ≤ n :=
        (mul_le_mul hL_le hpow_le (by positivity) (by positivity)).trans hij.2.2
      exact hnot ((Real.mem_hyperbolicCrossShift_iff hr₁ hr₂ hγ).mpr hprod)
    simp [F, hemp]
  have hF_sum : Summable F := summable_of_ne_finset_zero hsupp
  have hlhs_sum : Summable (fun lm : ℕ × ℕ ↦
      Real.sqrt ((lm.1 : ℝ) + 1 / 2) * Real.sqrt ((lm.2 : ℝ) + 1 / 2) *
        |∑ ij ∈ Ω, ξ ij * fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2|) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm hF_sum
  calc ‖truncOpC r₁ r₂ Ω ξ‖
      ≤ ∑' lm : ℕ × ℕ,
          Real.sqrt ((lm.1 : ℝ) + 1 / 2) * Real.sqrt ((lm.2 : ℝ) + 1 / 2) *
            |∑ ij ∈ Ω, ξ ij * fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2| :=
        hnorm
    _ ≤ ∑' lm : ℕ × ℕ, F lm := hlhs_sum.tsum_le_tsum hterm hF_sum
    _ = ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ, F lm := tsum_eq_sum hsupp
    _ = _ := by
        dsimp only [F]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun lm _ ↦ by ring

private lemma sum_hyperbolicCross_rpow_le {γ α₁ α₂ : ℝ} (hγ : 1 ≤ γ) (hα₂ : -1 < α₂) :
    (α₁ - (α₂ + 1) / γ = -1 →
      ∃ C > 0, ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b → ∀ n : ℝ, 2 ≤ n → (a : ℝ) * (b : ℝ) ^ γ ≤ n →
        ∑ ij ∈ Real.hyperbolicCross a b n γ, (ij.1 : ℝ) ^ α₁ * (ij.2 : ℝ) ^ α₂ ≤
          C * n ^ ((α₂ + 1) / γ) * Real.log n) ∧
    (-1 < α₁ - (α₂ + 1) / γ →
      ∃ C > 0, ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b → ∀ n : ℝ, 2 ≤ n → (a : ℝ) * (b : ℝ) ^ γ ≤ n →
        ∑ ij ∈ Real.hyperbolicCross a b n γ, (ij.1 : ℝ) ^ α₁ * (ij.2 : ℝ) ^ α₂ ≤
          C * n ^ (α₁ + 1) * (b : ℝ) ^ (-γ * (α₁ + 1) + (α₂ + 1))) := by
  have hγ_pos : 0 < γ := by linarith
  have hα₂1 : 0 < α₂ + 1 := by linarith
  obtain ⟨Cj, hCj, hIj⟩ := Real.sum_rpow_Icc_le_of_neg_one_lt hα₂
  have hred : ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b → ∀ (n : ℝ), 2 ≤ n → (a : ℝ) * (b : ℝ) ^ γ ≤ n →
      a ≤ ⌊n / (b : ℝ) ^ γ⌋₊ ∧
        ∑ ij ∈ Real.hyperbolicCross a b n γ, (ij.1 : ℝ) ^ α₁ * (ij.2 : ℝ) ^ α₂ ≤
          Cj * n ^ ((α₂ + 1) / γ) *
            ∑ k ∈ Finset.Icc a ⌊n / (b : ℝ) ^ γ⌋₊, (k : ℝ) ^ (α₁ - (α₂ + 1) / γ) := by
    intro a b ha hb n hn hab
    have hn_pos : 0 < n := by linarith
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hbg1 : (1 : ℝ) ≤ (b : ℝ) ^ γ := Real.one_le_rpow hb1 (by linarith)
    have hbg_pos : 0 < (b : ℝ) ^ γ := by positivity
    have ha_fl : a ≤ ⌊n / (b : ℝ) ^ γ⌋₊ :=
      Nat.le_floor ((le_div_iff₀ hbg_pos).mpr hab)
    refine ⟨ha_fl, ?_⟩
    let S₁ := Finset.Icc a ⌊n / (b : ℝ) ^ γ⌋₊
    let S₂ := Finset.Icc b ⌊n⌋₊
    have hsub : Real.hyperbolicCross a b n γ ⊆
        (S₁ ×ˢ S₂).filter (fun ij ↦ (ij.1 : ℝ) * (ij.2 : ℝ) ^ γ ≤ n) := by
      intro ij hij
      rw [Real.mem_hyperbolicCross_iff ha hb hγ] at hij
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      have hj1 : (1 : ℝ) ≤ ij.2 := by exact_mod_cast hb.trans hij.2.1
      have hj_le_pow : (ij.2 : ℝ) ≤ (ij.2 : ℝ) ^ γ := Real.self_le_rpow_of_one_le hj1 hγ
      have hk1 : (1 : ℝ) ≤ ij.1 := by exact_mod_cast ha.trans hij.1
      have hj_le_n : (ij.2 : ℝ) ≤ n :=
        (hj_le_pow.trans (le_mul_of_one_le_left (by positivity) hk1)).trans hij.2.2
      have hbg_le_jg : (b : ℝ) ^ γ ≤ (ij.2 : ℝ) ^ γ :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hij.2.1) (by linarith)
      have hk_le : (ij.1 : ℝ) ≤ n / (b : ℝ) ^ γ :=
        (le_div_iff₀ hbg_pos).mpr
          ((mul_le_mul_of_nonneg_left hbg_le_jg (by positivity)).trans hij.2.2)
      exact ⟨⟨⟨hij.1, Nat.le_floor hk_le⟩, ⟨hij.2.1, Nat.le_floor hj_le_n⟩⟩, hij.2.2⟩
    have hsum1 :
        ∑ ij ∈ Real.hyperbolicCross a b n γ, (ij.1 : ℝ) ^ α₁ * (ij.2 : ℝ) ^ α₂ ≤
          ∑ k ∈ S₁, (k : ℝ) ^ α₁ *
            ∑ j ∈ S₂.filter (fun j : ℕ ↦ (k : ℝ) * (j : ℝ) ^ γ ≤ n), (j : ℝ) ^ α₂ := by
      calc ∑ ij ∈ Real.hyperbolicCross a b n γ, (ij.1 : ℝ) ^ α₁ * (ij.2 : ℝ) ^ α₂
          ≤ ∑ ij ∈ (S₁ ×ˢ S₂).filter (fun ij ↦ (ij.1 : ℝ) * (ij.2 : ℝ) ^ γ ≤ n),
              (ij.1 : ℝ) ^ α₁ * (ij.2 : ℝ) ^ α₂ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ = ∑ ij ∈ S₁ ×ˢ S₂,
              if (ij.1 : ℝ) * (ij.2 : ℝ) ^ γ ≤ n then (ij.1 : ℝ) ^ α₁ * (ij.2 : ℝ) ^ α₂ else 0 := by
            rw [Finset.sum_filter]
        _ = ∑ k ∈ S₁, (k : ℝ) ^ α₁ *
              ∑ j ∈ S₂.filter (fun j : ℕ ↦ (k : ℝ) * (j : ℝ) ^ γ ≤ n), (j : ℝ) ^ α₂ := by
            rw [Finset.sum_product]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    have hinner : ∀ k ∈ S₁,
        (k : ℝ) ^ α₁ * ∑ j ∈ S₂.filter (fun j : ℕ ↦ (k : ℝ) * (j : ℝ) ^ γ ≤ n), (j : ℝ) ^ α₂ ≤
          Cj * n ^ ((α₂ + 1) / γ) * (k : ℝ) ^ (α₁ - (α₂ + 1) / γ) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk1 : 1 ≤ k := ha.trans hk.1
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hk_le : (k : ℝ) ≤ n / (b : ℝ) ^ γ :=
        (Nat.cast_le.mpr hk.2).trans (Nat.floor_le (by positivity))
      set B : ℝ := (n / (k : ℝ)) ^ (1 / γ)
      have hB_ge_b : (b : ℝ) ≤ B := by
        have h1 : (b : ℝ) ^ γ ≤ n / (k : ℝ) :=
          (le_div_iff₀ hk_pos).mpr (by nlinarith [(le_div_iff₀ hbg_pos).mp hk_le])
        have h2 := Real.rpow_le_rpow (by positivity) h1 (one_div_nonneg.mpr hγ_pos.le)
        rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hγ_pos.ne', Real.rpow_one] at h2
      have hb_fl : b ≤ ⌊B⌋₊ := Nat.le_floor hB_ge_b
      have hsub_j : S₂.filter (fun j : ℕ ↦ (k : ℝ) * (j : ℝ) ^ γ ≤ n) ⊆ Finset.Icc b ⌊B⌋₊ := by
        intro j hj
        rw [Finset.mem_filter, Finset.mem_Icc] at hj
        refine Finset.mem_Icc.mpr ⟨hj.1.1, Nat.le_floor ?_⟩
        have h1 : (j : ℝ) ^ γ ≤ n / (k : ℝ) := (le_div_iff₀' hk_pos).mpr hj.2
        have h2 := Real.rpow_le_rpow (by positivity) h1 (one_div_nonneg.mpr hγ_pos.le)
        rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hγ_pos.ne', Real.rpow_one] at h2
      have hB_pow : B ^ (α₂ + 1) = n ^ ((α₂ + 1) / γ) * (k : ℝ) ^ (-((α₂ + 1) / γ)) := by
        dsimp [B]
        rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div,
          Real.div_rpow hn_pos.le hk_pos.le, div_eq_mul_inv, ← Real.rpow_neg hk_pos.le]
      calc (k : ℝ) ^ α₁ * ∑ j ∈ S₂.filter (fun j : ℕ ↦ (k : ℝ) * (j : ℝ) ^ γ ≤ n), (j : ℝ) ^ α₂
          ≤ (k : ℝ) ^ α₁ * ∑ j ∈ Finset.Icc b ⌊B⌋₊, (j : ℝ) ^ α₂ :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub_j fun _ _ _ ↦ by positivity)
              (by positivity)
        _ ≤ (k : ℝ) ^ α₁ * (Cj * (⌊B⌋₊ : ℝ) ^ (α₂ + 1)) :=
            mul_le_mul_of_nonneg_left (hIj b ⌊B⌋₊ hb hb_fl) (by positivity)
        _ ≤ (k : ℝ) ^ α₁ * (Cj * B ^ (α₂ + 1)) := by
            gcongr
            exact Nat.floor_le (by positivity)
        _ = Cj * n ^ ((α₂ + 1) / γ) * ((k : ℝ) ^ α₁ * (k : ℝ) ^ (-((α₂ + 1) / γ))) := by
            rw [hB_pow]; ring
        _ = Cj * n ^ ((α₂ + 1) / γ) * (k : ℝ) ^ (α₁ - (α₂ + 1) / γ) := by
            rw [← Real.rpow_add hk_pos, ← sub_eq_add_neg]
    calc ∑ ij ∈ Real.hyperbolicCross a b n γ, (ij.1 : ℝ) ^ α₁ * (ij.2 : ℝ) ^ α₂
        ≤ ∑ k ∈ S₁, (k : ℝ) ^ α₁ *
            ∑ j ∈ S₂.filter (fun j : ℕ ↦ (k : ℝ) * (j : ℝ) ^ γ ≤ n), (j : ℝ) ^ α₂ := hsum1
      _ ≤ ∑ k ∈ S₁, Cj * n ^ ((α₂ + 1) / γ) * (k : ℝ) ^ (α₁ - (α₂ + 1) / γ) :=
          Finset.sum_le_sum hinner
      _ = Cj * n ^ ((α₂ + 1) / γ) * ∑ k ∈ S₁, (k : ℝ) ^ (α₁ - (α₂ + 1) / γ) :=
          (Finset.mul_sum _ _ _).symm
  refine ⟨fun hcrit ↦ ?_, fun hgt ↦ ?_⟩
  · refine ⟨Cj * 3, by positivity, fun a b ha hb n hn hab ↦ ?_⟩
    obtain ⟨_, hmain⟩ := hred a b ha hb n hn hab
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hbg1 : (1 : ℝ) ≤ (b : ℝ) ^ γ := Real.one_le_rpow hb1 (by linarith)
    have hsub_k : Finset.Icc a ⌊n / (b : ℝ) ^ γ⌋₊ ⊆
        (Finset.Icc 1 ⌊n⌋₊).filter (fun k : ℕ ↦ (1 : ℝ) ≤ (k : ℝ)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hdiv_le : n / (b : ℝ) ^ γ ≤ n := div_le_self (by linarith) hbg1
      exact ⟨⟨ha.trans hk.1, hk.2.trans (Nat.floor_mono hdiv_le)⟩, by exact_mod_cast ha.trans hk.1⟩
    have hsum_k : ∑ k ∈ Finset.Icc a ⌊n / (b : ℝ) ^ γ⌋₊, (k : ℝ) ^ (α₁ - (α₂ + 1) / γ) ≤
        3 * Real.log n := by
      rw [hcrit]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_k fun _ _ _ ↦ by positivity).trans
        (Real.sum_rpow_neg_one_filter_le le_rfl hn)
    calc ∑ ij ∈ Real.hyperbolicCross a b n γ, (ij.1 : ℝ) ^ α₁ * (ij.2 : ℝ) ^ α₂
        ≤ Cj * n ^ ((α₂ + 1) / γ) *
            ∑ k ∈ Finset.Icc a ⌊n / (b : ℝ) ^ γ⌋₊, (k : ℝ) ^ (α₁ - (α₂ + 1) / γ) := hmain
      _ ≤ Cj * n ^ ((α₂ + 1) / γ) * (3 * Real.log n) :=
          mul_le_mul_of_nonneg_left hsum_k (by positivity)
      _ = (Cj * 3) * n ^ ((α₂ + 1) / γ) * Real.log n := by ring
  · obtain ⟨Ck, hCk, hIk⟩ := Real.sum_rpow_Icc_le_of_neg_one_lt hgt
    refine ⟨Cj * Ck, by positivity, fun a b ha hb n hn hab ↦ ?_⟩
    obtain ⟨ha_fl, hmain⟩ := hred a b ha hb n hn hab
    have hn_pos : 0 < n := by linarith
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
    have hexp_pos : 0 < α₁ - (α₂ + 1) / γ + 1 := by linarith
    have hsum_k : ∑ k ∈ Finset.Icc a ⌊n / (b : ℝ) ^ γ⌋₊, (k : ℝ) ^ (α₁ - (α₂ + 1) / γ) ≤
        Ck * (n / (b : ℝ) ^ γ) ^ (α₁ - (α₂ + 1) / γ + 1) := by
      calc ∑ k ∈ Finset.Icc a ⌊n / (b : ℝ) ^ γ⌋₊, (k : ℝ) ^ (α₁ - (α₂ + 1) / γ)
          ≤ Ck * (⌊n / (b : ℝ) ^ γ⌋₊ : ℝ) ^ (α₁ - (α₂ + 1) / γ + 1) :=
            hIk a ⌊n / (b : ℝ) ^ γ⌋₊ ha ha_fl
        _ ≤ Ck * (n / (b : ℝ) ^ γ) ^ (α₁ - (α₂ + 1) / γ + 1) := by
            gcongr
            exact Nat.floor_le (by positivity)
    calc ∑ ij ∈ Real.hyperbolicCross a b n γ, (ij.1 : ℝ) ^ α₁ * (ij.2 : ℝ) ^ α₂
        ≤ Cj * n ^ ((α₂ + 1) / γ) *
            ∑ k ∈ Finset.Icc a ⌊n / (b : ℝ) ^ γ⌋₊, (k : ℝ) ^ (α₁ - (α₂ + 1) / γ) := hmain
      _ ≤ Cj * n ^ ((α₂ + 1) / γ) * (Ck * (n / (b : ℝ) ^ γ) ^ (α₁ - (α₂ + 1) / γ + 1)) :=
          mul_le_mul_of_nonneg_left hsum_k (by positivity)
      _ = (Cj * Ck) * (n ^ ((α₂ + 1) / γ) * n ^ (α₁ - (α₂ + 1) / γ + 1)) *
            ((b : ℝ) ^ γ) ^ (-(α₁ - (α₂ + 1) / γ + 1)) := by
          rw [Real.div_rpow hn_pos.le (by positivity), div_eq_mul_inv (n ^ _),
            ← Real.rpow_neg (by positivity)]
          ring
      _ = (Cj * Ck) * n ^ (α₁ + 1) * (b : ℝ) ^ (-γ * (α₁ + 1) + (α₂ + 1)) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_mul hb_pos.le,
            show (α₂ + 1) / γ + (α₁ - (α₂ + 1) / γ + 1) = α₁ + 1 by ring,
            show γ * -(α₁ - (α₂ + 1) / γ + 1) = -γ * (α₁ + 1) + (α₂ + 1) by
              field_simp [hγ_pos.ne']; ring]

private lemma mem_hyperbolicCross_rpow_mul_rpow_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {n γ α₁ α₂ : ℝ} (hn : 0 < n) (hγ : 1 ≤ γ) (hα₂ : 0 < α₂) (hα : α₂ ≤ α₁)
    {ij : ℕ × ℕ} (hij : ij ∈ Real.hyperbolicCross a b n γ) :
    (ij.1 : ℝ) ^ α₁ * (ij.2 : ℝ) ^ α₂ ≤ n ^ α₁ * (b : ℝ) ^ (-γ * α₁ + α₂) := by
  have hγ_pos : 0 < γ := by linarith
  rw [Real.mem_hyperbolicCross_iff ha hb hγ] at hij
  have hk_pos : (0 : ℝ) < ij.1 := Nat.cast_pos.mpr (ha.trans hij.1)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hj_le_pow : (ij.2 : ℝ) ^ γ ≤ n / (ij.1 : ℝ) := (le_div_iff₀' hk_pos).mpr hij.2.2
  have hj_le : (ij.2 : ℝ) ≤ (n / (ij.1 : ℝ)) ^ (1 / γ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hj_le_pow (one_div_nonneg.mpr hγ_pos.le)
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hγ_pos.ne', Real.rpow_one] at h1
  have hbg_le_jg : (b : ℝ) ^ γ ≤ (ij.2 : ℝ) ^ γ :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hij.2.1) (by linarith)
  have hk_le : (ij.1 : ℝ) ≤ n / (b : ℝ) ^ γ :=
    (le_div_iff₀ (by positivity)).mpr
      ((mul_le_mul_of_nonneg_left hbg_le_jg (by positivity)).trans hij.2.2)
  have hexp_nn : 0 ≤ α₁ - α₂ / γ := by
    have hdiv : α₂ / γ ≤ α₂ := div_le_self hα₂.le hγ
    linarith
  calc (ij.1 : ℝ) ^ α₁ * (ij.2 : ℝ) ^ α₂
      ≤ (ij.1 : ℝ) ^ α₁ * ((n / (ij.1 : ℝ)) ^ (1 / γ)) ^ α₂ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hj_le hα₂.le) (by positivity)
    _ = n ^ (α₂ / γ) * ((ij.1 : ℝ) ^ α₁ * (ij.1 : ℝ) ^ (-(α₂ / γ))) := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div,
          Real.div_rpow hn.le hk_pos.le, div_eq_mul_inv (n ^ _), ← Real.rpow_neg hk_pos.le]
        ring
    _ = n ^ (α₂ / γ) * (ij.1 : ℝ) ^ (α₁ - α₂ / γ) := by
        rw [← Real.rpow_add hk_pos, ← sub_eq_add_neg]
    _ ≤ n ^ (α₂ / γ) * (n / (b : ℝ) ^ γ) ^ (α₁ - α₂ / γ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hk_pos.le hk_le hexp_nn) (by positivity)
    _ = (n ^ (α₂ / γ) * n ^ (α₁ - α₂ / γ)) * ((b : ℝ) ^ γ) ^ (-(α₁ - α₂ / γ)) := by
        rw [Real.div_rpow hn.le (by positivity), div_eq_mul_inv (n ^ _),
          ← Real.rpow_neg (by positivity)]
        ring
    _ = n ^ α₁ * (b : ℝ) ^ (-γ * α₁ + α₂) := by
        rw [← Real.rpow_add hn, ← Real.rpow_mul hb_pos.le,
          show α₂ / γ + (α₁ - α₂ / γ) = α₁ by ring,
          show γ * -(α₁ - α₂ / γ) = -γ * α₁ + α₂ by field_simp [hγ_pos.ne']; ring]

/-! ### 2. Unified $\ell_p$ Inner Hyperbolic-Cross Perturbation Bounds ($1 \le p \le \infty$) -/

private lemma inner_pert_sum_eq_one {r₁ : ℕ} (hr₁ : 1 ≤ r₁) {p : ENNReal} (hp : 1 ≤ p) :
    ∃ C > 0, ∀ (n : ℝ), 2 ≤ n → ∀ (l m : ℕ),
      (l, m) ∈ Real.hyperbolicCrossShift r₁ r₁ n 1 →
      ∀ (δ : ℝ), 0 ≤ δ → ∀ (f : L2Square) (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
      (∑ ij ∈ Real.hyperbolicCross (l + r₁) (m + r₁) n 1,
        |fourierLegendreCoeff f ij.1 ij.2 - fδ ij| *
          (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2)) ≤
      C * δ * n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2) *
        (Real.log n) ^ (1 - (p⁻¹).toReal) := by
  have hr₁_cast : (1 : ℝ) ≤ r₁ := by exact_mod_cast hr₁
  have ha_pos : 0 < 2 * (r₁ : ℝ) - 3 / 2 := by linarith
  by_cases htop : p = ⊤
  · subst htop
    obtain ⟨C₀, hC₀, hbd⟩ := (sum_hyperbolicCross_rpow_le (α₁ := 2 * (r₁ : ℝ) - 3 / 2)
      (α₂ := 2 * (r₁ : ℝ) - 3 / 2) le_rfl (by linarith)).1 (by ring)
    refine ⟨C₀, hC₀, fun n hn l m hlm δ hδ f fδ hpert ↦ ?_⟩
    have hxi := (seqLpNorm_le_of_top hδ).mp ((isPerturbedData_def _ δ f fδ).mp hpert)
    have hLM := (Real.mem_hyperbolicCrossShift_iff hr₁ hr₁ le_rfl).mp hlm
    have hbd_lm := hbd (l + r₁) (m + r₁) (by omega) (by omega) n hn hLM
    rw [show 2 * (r₁ : ℝ) - 3 / 2 + 1 = 2 * (r₁ : ℝ) - 1 / 2 by ring, div_one] at hbd_lm
    rw [ENNReal.inv_top, ENNReal.toReal_zero, sub_zero, sub_zero, Real.rpow_one]
    calc ∑ ij ∈ Real.hyperbolicCross (l + r₁) (m + r₁) n 1,
          |fourierLegendreCoeff f ij.1 ij.2 - fδ ij| *
            (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2)
        ≤ ∑ ij ∈ Real.hyperbolicCross (l + r₁) (m + r₁) n 1,
            δ * ((ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2)) :=
          Finset.sum_le_sum fun ij _ ↦ by
            rw [mul_assoc (|fourierLegendreCoeff f ij.1 ij.2 - fδ ij|)]
            exact mul_le_mul_of_nonneg_right (hxi ij)
              (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
                (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      _ = δ * ∑ ij ∈ Real.hyperbolicCross (l + r₁) (m + r₁) n 1,
            (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ δ * (C₀ * n ^ (2 * (r₁ : ℝ) - 1 / 2) * Real.log n) :=
          mul_le_mul_of_nonneg_left hbd_lm hδ
      _ = C₀ * δ * n ^ (2 * (r₁ : ℝ) - 1 / 2) * Real.log n := by ring
  · by_cases hp1 : p = 1
    · subst hp1
      refine ⟨1, zero_lt_one, fun n hn l m hlm δ hδ f fδ hpert ↦ ?_⟩
      have hlp := sum_rpow_le_of_seqLpNorm_le le_rfl ENNReal.one_ne_top hδ
        ((isPerturbedData_def _ δ f fδ).mp hpert) (Real.hyperbolicCross (l + r₁) (m + r₁) n 1)
      simp only [ENNReal.toReal_one, Real.rpow_one, div_one] at hlp
      rw [inv_one, ENNReal.toReal_one, sub_self, Real.rpow_zero, mul_one, one_mul,
        show 2 * (r₁ : ℝ) - 1 - 1 / 2 = 2 * (r₁ : ℝ) - 3 / 2 by ring]
      calc ∑ ij ∈ Real.hyperbolicCross (l + r₁) (m + r₁) n 1,
            |fourierLegendreCoeff f ij.1 ij.2 - fδ ij| *
              (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2)
          ≤ ∑ ij ∈ Real.hyperbolicCross (l + r₁) (m + r₁) n 1,
              |fourierLegendreCoeff f ij.1 ij.2 - fδ ij| * n ^ (2 * (r₁ : ℝ) - 3 / 2) := by
            refine Finset.sum_le_sum fun ij hij ↦ ?_
            have hpt := mem_hyperbolicCross_rpow_mul_rpow_le (by omega : 1 ≤ l + r₁)
              (by omega : 1 ≤ m + r₁) (by linarith) le_rfl ha_pos le_rfl hij
            have hexp0 : -1 * (2 * (r₁ : ℝ) - 3 / 2) + (2 * (r₁ : ℝ) - 3 / 2) = 0 := by ring
            rw [hexp0, Real.rpow_zero, mul_one] at hpt
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hpt (abs_nonneg _)
        _ = (∑ ij ∈ Real.hyperbolicCross (l + r₁) (m + r₁) n 1,
              |fourierLegendreCoeff f ij.1 ij.2 - fδ ij|) * n ^ (2 * (r₁ : ℝ) - 3 / 2) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ δ * n ^ (2 * (r₁ : ℝ) - 3 / 2) :=
            mul_le_mul_of_nonneg_right hlp (by positivity)
    · have hp_gt1 : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
      set s := p.toReal
      have hs : 1 < s := by
        simpa [s] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mpr hp_gt1
      have hs_pos : 0 < s := by linarith
      have hsm1 : 0 < s - 1 := by linarith
      set q := s / (s - 1)
      have hq_pos : 0 < q := div_pos hs_pos hsm1
      set a := 2 * (r₁ : ℝ) - 3 / 2
      obtain ⟨C₀, hC₀, hbd⟩ := (sum_hyperbolicCross_rpow_le (α₁ := a * q) (α₂ := a * q)
        le_rfl (by nlinarith)).1 (by ring)
      have hinv_eq : (p⁻¹).toReal = 1 / s := by rw [ENNReal.toReal_inv, one_div]
      have hq_inv : (s - 1) / s = 1 - (p⁻¹).toReal := by rw [hinv_eq]; field_simp [hs_pos.ne']
      refine ⟨C₀ ^ (1 - (p⁻¹).toReal), by positivity, fun n hn l m hlm δ hδ f fδ hpert ↦ ?_⟩
      have hn_pos : 0 < n := by linarith
      have hLM := (Real.mem_hyperbolicCrossShift_iff hr₁ hr₁ le_rfl).mp hlm
      have hhold := Real.sum_mul_le_rpow_mul_rpow (Real.hyperbolicCross (l + r₁) (m + r₁) n 1)
        (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2 - fδ ij)
        (fun ij ↦ (ij.1 : ℝ) ^ a * (ij.2 : ℝ) ^ a) hs
      have hlp := sum_rpow_le_of_seqLpNorm_le hp htop hδ ((isPerturbedData_def _ δ f fδ).mp hpert)
        (Real.hyperbolicCross (l + r₁) (m + r₁) n 1)
      have hw_eq :
          (∑ ij ∈ Real.hyperbolicCross (l + r₁) (m + r₁) n 1,
            |(ij.1 : ℝ) ^ a * (ij.2 : ℝ) ^ a| ^ q) =
          ∑ ij ∈ Real.hyperbolicCross (l + r₁) (m + r₁) n 1,
            (ij.1 : ℝ) ^ (a * q) * (ij.2 : ℝ) ^ (a * q) := by
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        rw [abs_of_nonneg (by positivity), Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _)]
      have hpow_bd :
          (∑ ij ∈ Real.hyperbolicCross (l + r₁) (m + r₁) n 1,
            |(ij.1 : ℝ) ^ a * (ij.2 : ℝ) ^ a| ^ q) ^ ((s - 1) / s) ≤
          C₀ ^ (1 - (p⁻¹).toReal) * n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2) *
            (Real.log n) ^ (1 - (p⁻¹).toReal) := by
        rw [hw_eq, hq_inv]
        have h1 := hbd (l + r₁) (m + r₁) (by omega) (by omega) n hn hLM
        rw [div_one] at h1
        have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
        calc (∑ ij ∈ Real.hyperbolicCross (l + r₁) (m + r₁) n 1,
                (ij.1 : ℝ) ^ (a * q) * (ij.2 : ℝ) ^ (a * q)) ^ (1 - (p⁻¹).toReal)
            ≤ (C₀ * n ^ (a * q + 1) * Real.log n) ^ (1 - (p⁻¹).toReal) :=
              Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) h1
                (by rw [← hq_inv]; positivity)
          _ = C₀ ^ (1 - (p⁻¹).toReal) * (n ^ (a * q + 1)) ^ (1 - (p⁻¹).toReal) *
                (Real.log n) ^ (1 - (p⁻¹).toReal) := by
              rw [Real.mul_rpow (by positivity) hlog_nn,
                Real.mul_rpow (by positivity) (by positivity)]
          _ = C₀ ^ (1 - (p⁻¹).toReal) * n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2) *
                (Real.log n) ^ (1 - (p⁻¹).toReal) := by
              rw [← Real.rpow_mul hn_pos.le]
              have he : (a * q + 1) * (1 - (p⁻¹).toReal) =
                  2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2 := by
                rw [hinv_eq]; dsimp [a, q]; field_simp [hs_pos.ne', hsm1.ne']; ring
              rw [he]
      have hprod_eq :
          (∑ ij ∈ Real.hyperbolicCross (l + r₁) (m + r₁) n 1,
            |fourierLegendreCoeff f ij.1 ij.2 - fδ ij| *
              (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2)) =
          ∑ ij ∈ Real.hyperbolicCross (l + r₁) (m + r₁) n 1,
            |(fourierLegendreCoeff f ij.1 ij.2 - fδ ij) *
              ((ij.1 : ℝ) ^ a * (ij.2 : ℝ) ^ a)| := by
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        dsimp only [a]
        rw [abs_mul, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)), mul_assoc]
      rw [hprod_eq]
      calc ∑ ij ∈ Real.hyperbolicCross (l + r₁) (m + r₁) n 1,
            |(fourierLegendreCoeff f ij.1 ij.2 - fδ ij) *
              ((ij.1 : ℝ) ^ a * (ij.2 : ℝ) ^ a)|
          ≤ (∑ ij ∈ Real.hyperbolicCross (l + r₁) (m + r₁) n 1,
              |fourierLegendreCoeff f ij.1 ij.2 - fδ ij| ^ s) ^ (1 / s) *
            (∑ ij ∈ Real.hyperbolicCross (l + r₁) (m + r₁) n 1,
              |(ij.1 : ℝ) ^ a * (ij.2 : ℝ) ^ a| ^ q) ^ ((s - 1) / s) := hhold
        _ ≤ δ * (C₀ ^ (1 - (p⁻¹).toReal) * n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2) *
              (Real.log n) ^ (1 - (p⁻¹).toReal)) :=
            mul_le_mul hlp hpow_bd
              (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _) hδ
        _ = C₀ ^ (1 - (p⁻¹).toReal) * δ * n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2) *
              (Real.log n) ^ (1 - (p⁻¹).toReal) := by ring

private lemma inner_pert_sum_reg {r₁ r₂ : ℕ} (hr₂ : 1 ≤ r₂) (hr : r₂ ≤ r₁)
    {γ : ℝ} (hγ : 1 ≤ γ) (hreg : ¬(r₁ = r₂ ∧ γ = 1)) {p : ENNReal} (hp : 1 ≤ p) :
    ∃ C > 0, ∀ (n : ℝ), 2 ≤ n → ∀ (l m : ℕ),
      (l, m) ∈ Real.hyperbolicCrossShift r₁ r₂ n γ →
      ∀ (δ : ℝ), 0 ≤ δ → ∀ (f : L2Square) (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
      (∑ ij ∈ Real.hyperbolicCross (l + r₁) (m + r₂) n γ,
        |fourierLegendreCoeff f ij.1 ij.2 - fδ ij| *
          (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)) ≤
      C * δ * n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2) *
        ((m + r₂ : ℕ) : ℝ) ^
          (-γ * (2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2) +
            (2 * (r₂ : ℝ) - (p⁻¹).toReal - 1 / 2)) := by
  have hr₁ : 1 ≤ r₁ := hr₂.trans hr
  have hr_cast : (r₂ : ℝ) ≤ r₁ := by exact_mod_cast hr
  have hr₂_cast : (1 : ℝ) ≤ r₂ := by exact_mod_cast hr₂
  set a₁ := 2 * (r₁ : ℝ) - 3 / 2
  set a₂ := 2 * (r₂ : ℝ) - 3 / 2
  have ha₂_pos : 0 < a₂ := by dsimp [a₂]; linarith
  have ha_le : a₂ ≤ a₁ := by dsimp [a₁, a₂]; linarith
  have hθ_gt : ∀ q : ℝ, 1 ≤ q → -1 < a₁ * q - (a₂ * q + 1) / γ := by
    intro q hq
    have hγ_pos : 0 < γ := by linarith
    rcases eq_or_lt_of_le hr with rfl | hlt
    · have hγ_gt : 1 < γ := lt_of_le_of_ne hγ fun heq ↦ hreg ⟨rfl, heq.symm⟩
      have hnum : 0 < a₁ * q + 1 := by nlinarith
      have hdiv : (a₁ * q + 1) / γ < a₁ * q + 1 := (div_lt_iff₀ hγ_pos).mpr (by nlinarith)
      linarith
    · have hr_diff : (1 : ℝ) ≤ (r₁ : ℝ) - (r₂ : ℝ) := by
        have : r₂ + 1 ≤ r₁ := hlt
        have hcast : (r₂ : ℝ) + 1 ≤ (r₁ : ℝ) := by exact_mod_cast this
        linarith
      have ha_diff : 2 ≤ a₁ - a₂ := by dsimp [a₁, a₂]; linarith
      have hdiv : (a₂ * q + 1) / γ ≤ a₂ * q + 1 := div_le_self (by nlinarith) hγ
      nlinarith
  by_cases htop : p = ⊤
  · subst htop
    obtain ⟨C₀, hC₀, hbd⟩ := (sum_hyperbolicCross_rpow_le (α₁ := a₁) (α₂ := a₂)
      hγ (by linarith)).2 (by simpa using hθ_gt 1 le_rfl)
    refine ⟨C₀, hC₀, fun n hn l m hlm δ hδ f fδ hpert ↦ ?_⟩
    have hxi := (seqLpNorm_le_of_top hδ).mp ((isPerturbedData_def _ δ f fδ).mp hpert)
    have hLM := (Real.mem_hyperbolicCrossShift_iff hr₁ hr₂ hγ).mp hlm
    have hbd_lm := hbd (l + r₁) (m + r₂) (by omega) (by omega) n hn hLM
    rw [ENNReal.inv_top, ENNReal.toReal_zero, sub_zero, sub_zero]
    have ha₁_eq : a₁ + 1 = 2 * (r₁ : ℝ) - 1 / 2 := by dsimp [a₁]; ring
    have ha₂_eq : a₂ + 1 = 2 * (r₂ : ℝ) - 1 / 2 := by dsimp [a₂]; ring
    calc ∑ ij ∈ Real.hyperbolicCross (l + r₁) (m + r₂) n γ,
          |fourierLegendreCoeff f ij.1 ij.2 - fδ ij| *
            (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)
        ≤ ∑ ij ∈ Real.hyperbolicCross (l + r₁) (m + r₂) n γ,
            δ * ((ij.1 : ℝ) ^ a₁ * (ij.2 : ℝ) ^ a₂) :=
          Finset.sum_le_sum fun ij _ ↦ by
            dsimp only [a₁, a₂]
            rw [mul_assoc (|fourierLegendreCoeff f ij.1 ij.2 - fδ ij|)]
            exact mul_le_mul_of_nonneg_right (hxi ij)
              (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
                (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      _ = δ * ∑ ij ∈ Real.hyperbolicCross (l + r₁) (m + r₂) n γ,
            (ij.1 : ℝ) ^ a₁ * (ij.2 : ℝ) ^ a₂ := (Finset.mul_sum _ _ _).symm
      _ ≤ δ * (C₀ * n ^ (a₁ + 1) * ((m + r₂ : ℕ) : ℝ) ^ (-γ * (a₁ + 1) + (a₂ + 1))) :=
          mul_le_mul_of_nonneg_left hbd_lm hδ
      _ = C₀ * δ * n ^ (2 * (r₁ : ℝ) - 1 / 2) *
            ((m + r₂ : ℕ) : ℝ) ^ (-γ * (2 * (r₁ : ℝ) - 1 / 2) + (2 * (r₂ : ℝ) - 1 / 2)) := by
          rw [ha₁_eq, ha₂_eq]; ring
  · by_cases hp1 : p = 1
    · subst hp1
      refine ⟨1, zero_lt_one, fun n hn l m hlm δ hδ f fδ hpert ↦ ?_⟩
      have hlp := sum_rpow_le_of_seqLpNorm_le le_rfl ENNReal.one_ne_top hδ
        ((isPerturbedData_def _ δ f fδ).mp hpert) (Real.hyperbolicCross (l + r₁) (m + r₂) n γ)
      simp only [ENNReal.toReal_one, Real.rpow_one, div_one] at hlp
      rw [inv_one, ENNReal.toReal_one, one_mul,
        show 2 * (r₁ : ℝ) - 1 - 1 / 2 = a₁ by dsimp [a₁]; ring,
        show 2 * (r₂ : ℝ) - 1 - 1 / 2 = a₂ by dsimp [a₂]; ring]
      calc ∑ ij ∈ Real.hyperbolicCross (l + r₁) (m + r₂) n γ,
            |fourierLegendreCoeff f ij.1 ij.2 - fδ ij| *
              (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)
          ≤ ∑ ij ∈ Real.hyperbolicCross (l + r₁) (m + r₂) n γ,
              |fourierLegendreCoeff f ij.1 ij.2 - fδ ij| *
                (n ^ a₁ * ((m + r₂ : ℕ) : ℝ) ^ (-γ * a₁ + a₂)) := by
            refine Finset.sum_le_sum fun ij hij ↦ ?_
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mem_hyperbolicCross_rpow_mul_rpow_le (by omega : 1 ≤ l + r₁)
                (by omega : 1 ≤ m + r₂) (by linarith) hγ ha₂_pos ha_le hij) (abs_nonneg _)
        _ = (∑ ij ∈ Real.hyperbolicCross (l + r₁) (m + r₂) n γ,
              |fourierLegendreCoeff f ij.1 ij.2 - fδ ij|) *
              (n ^ a₁ * ((m + r₂ : ℕ) : ℝ) ^ (-γ * a₁ + a₂)) := (Finset.sum_mul _ _ _).symm
        _ ≤ δ * (n ^ a₁ * ((m + r₂ : ℕ) : ℝ) ^ (-γ * a₁ + a₂)) :=
            mul_le_mul_of_nonneg_right hlp (by positivity)
        _ = δ * n ^ a₁ * ((m + r₂ : ℕ) : ℝ) ^ (-γ * a₁ + a₂) := by ring
    · have hp_gt1 : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
      set s := p.toReal
      have hs : 1 < s := by
        simpa [s] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mpr hp_gt1
      have hs_pos : 0 < s := by linarith
      have hsm1 : 0 < s - 1 := by linarith
      set q := s / (s - 1)
      have hq_ge1 : 1 ≤ q := (one_le_div hsm1).mpr (by linarith)
      obtain ⟨C₀, hC₀, hbd⟩ := (sum_hyperbolicCross_rpow_le (α₁ := a₁ * q) (α₂ := a₂ * q)
        hγ (by nlinarith)).2 (hθ_gt q hq_ge1)
      have hinv_eq : (p⁻¹).toReal = 1 / s := by rw [ENNReal.toReal_inv, one_div]
      have hq_inv : (s - 1) / s = 1 - (p⁻¹).toReal := by rw [hinv_eq]; field_simp [hs_pos.ne']
      refine ⟨C₀ ^ (1 - (p⁻¹).toReal), by positivity, fun n hn l m hlm δ hδ f fδ hpert ↦ ?_⟩
      have hn_pos : 0 < n := by linarith
      have hM_pos : 0 < ((m + r₂ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hLM := (Real.mem_hyperbolicCrossShift_iff hr₁ hr₂ hγ).mp hlm
      have hhold := Real.sum_mul_le_rpow_mul_rpow (Real.hyperbolicCross (l + r₁) (m + r₂) n γ)
        (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2 - fδ ij)
        (fun ij ↦ (ij.1 : ℝ) ^ a₁ * (ij.2 : ℝ) ^ a₂) hs
      have hlp := sum_rpow_le_of_seqLpNorm_le hp htop hδ ((isPerturbedData_def _ δ f fδ).mp hpert)
        (Real.hyperbolicCross (l + r₁) (m + r₂) n γ)
      have hw_eq :
          (∑ ij ∈ Real.hyperbolicCross (l + r₁) (m + r₂) n γ,
            |(ij.1 : ℝ) ^ a₁ * (ij.2 : ℝ) ^ a₂| ^ q) =
          ∑ ij ∈ Real.hyperbolicCross (l + r₁) (m + r₂) n γ,
            (ij.1 : ℝ) ^ (a₁ * q) * (ij.2 : ℝ) ^ (a₂ * q) := by
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        rw [abs_of_nonneg (by positivity), Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _)]
      have hpow_bd :
          (∑ ij ∈ Real.hyperbolicCross (l + r₁) (m + r₂) n γ,
            |(ij.1 : ℝ) ^ a₁ * (ij.2 : ℝ) ^ a₂| ^ q) ^ ((s - 1) / s) ≤
          C₀ ^ (1 - (p⁻¹).toReal) * n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2) *
            ((m + r₂ : ℕ) : ℝ) ^
              (-γ * (2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2) +
                (2 * (r₂ : ℝ) - (p⁻¹).toReal - 1 / 2)) := by
        rw [hw_eq, hq_inv]
        have h1 := hbd (l + r₁) (m + r₂) (by omega) (by omega) n hn hLM
        calc (∑ ij ∈ Real.hyperbolicCross (l + r₁) (m + r₂) n γ,
                (ij.1 : ℝ) ^ (a₁ * q) * (ij.2 : ℝ) ^ (a₂ * q)) ^ (1 - (p⁻¹).toReal)
            ≤ (C₀ * n ^ (a₁ * q + 1) *
                ((m + r₂ : ℕ) : ℝ) ^ (-γ * (a₁ * q + 1) + (a₂ * q + 1))) ^ (1 - (p⁻¹).toReal) :=
              Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) h1
                (by rw [← hq_inv]; positivity)
          _ = C₀ ^ (1 - (p⁻¹).toReal) * (n ^ (a₁ * q + 1)) ^ (1 - (p⁻¹).toReal) *
                (((m + r₂ : ℕ) : ℝ) ^ (-γ * (a₁ * q + 1) + (a₂ * q + 1))) ^ (1 - (p⁻¹).toReal) := by
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow (by positivity) (by positivity)]
          _ = C₀ ^ (1 - (p⁻¹).toReal) * n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2) *
                ((m + r₂ : ℕ) : ℝ) ^
                  (-γ * (2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2) +
                    (2 * (r₂ : ℝ) - (p⁻¹).toReal - 1 / 2)) := by
              rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hM_pos.le]
              have he1 : (a₁ * q + 1) * (1 - (p⁻¹).toReal) =
                  2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2 := by
                rw [hinv_eq]; dsimp [a₁, q]; field_simp [hs_pos.ne', hsm1.ne']; ring
              have he2 : (-γ * (a₁ * q + 1) + (a₂ * q + 1)) * (1 - (p⁻¹).toReal) =
                  -γ * (2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2) +
                    (2 * (r₂ : ℝ) - (p⁻¹).toReal - 1 / 2) := by
                rw [hinv_eq]; dsimp [a₁, a₂, q]; field_simp [hs_pos.ne', hsm1.ne']; ring
              rw [he1, he2]
      have hprod_eq :
          (∑ ij ∈ Real.hyperbolicCross (l + r₁) (m + r₂) n γ,
            |fourierLegendreCoeff f ij.1 ij.2 - fδ ij| *
              (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)) =
          ∑ ij ∈ Real.hyperbolicCross (l + r₁) (m + r₂) n γ,
            |(fourierLegendreCoeff f ij.1 ij.2 - fδ ij) *
              ((ij.1 : ℝ) ^ a₁ * (ij.2 : ℝ) ^ a₂)| := by
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        dsimp only [a₁, a₂]
        rw [abs_mul, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)), mul_assoc]
      rw [hprod_eq]
      calc ∑ ij ∈ Real.hyperbolicCross (l + r₁) (m + r₂) n γ,
            |(fourierLegendreCoeff f ij.1 ij.2 - fδ ij) *
              ((ij.1 : ℝ) ^ a₁ * (ij.2 : ℝ) ^ a₂)|
          ≤ (∑ ij ∈ Real.hyperbolicCross (l + r₁) (m + r₂) n γ,
              |fourierLegendreCoeff f ij.1 ij.2 - fδ ij| ^ s) ^ (1 / s) *
            (∑ ij ∈ Real.hyperbolicCross (l + r₁) (m + r₂) n γ,
              |(ij.1 : ℝ) ^ a₁ * (ij.2 : ℝ) ^ a₂| ^ q) ^ ((s - 1) / s) := hhold
        _ ≤ δ * (C₀ ^ (1 - (p⁻¹).toReal) * n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2) *
              ((m + r₂ : ℕ) : ℝ) ^
                (-γ * (2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2) +
                  (2 * (r₂ : ℝ) - (p⁻¹).toReal - 1 / 2))) :=
            mul_le_mul hlp hpow_bd
              (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _) hδ
        _ = C₀ ^ (1 - (p⁻¹).toReal) * δ * n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2) *
              ((m + r₂ : ℕ) : ℝ) ^
                (-γ * (2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2) +
                  (2 * (r₂ : ℝ) - (p⁻¹).toReal - 1 / 2)) := by ring

/-! ### 3. Perturbation Error Bounds in $C(Q)$ (Lemma 3.2) -/

private lemma pert_outer_step {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    {p : ENNReal} {n γ C₁ C₂ δ M : ℝ} (hn : 2 ≤ n) (hγ : 1 ≤ γ) (hδ : 0 ≤ δ)
    (hC₁ : 0 < C₁)
    {f : L2Square} {fδ : ℕ × ℕ → ℝ}
    (hin : ∀ l m : ℕ, (l, m) ∈ Real.hyperbolicCrossShift r₁ r₂ n γ →
      (∑ ij ∈ Real.hyperbolicCross (l + r₁) (m + r₂) n γ,
        |fourierLegendreCoeff f ij.1 ij.2 - fδ ij| *
          (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)) ≤
      C₁ * δ * n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2) *
        ((m + r₂ : ℕ) : ℝ) ^
          (-γ * (2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2) +
            (2 * (r₂ : ℝ) - (p⁻¹).toReal - 1 / 2)))
    (hout : ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
      ((lm.1 : ℝ) + 1 / 2) * (((lm.2 : ℝ) + 1 / 2) *
        ((lm.2 + r₂ : ℕ) : ℝ) ^
          (-γ * (2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2) +
            (2 * (r₂ : ℝ) - (p⁻¹).toReal - 1 / 2))) ≤ C₂ * n ^ 2 * M) :
    ‖hcTruncC r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
        hcTruncC r₁ r₂ n γ fδ‖ ≤
      ((2 : ℝ) ^ (r₁ + r₂ + 1) * C₁ * C₂) * δ *
        n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal + 3 / 2) * M := by
  have hn_pos : 0 < n := by linarith
  set A₁ := 2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2
  set E := -γ * A₁ + (2 * (r₂ : ℝ) - (p⁻¹).toReal - 1 / 2)
  calc ‖hcTruncC r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
          hcTruncC r₁ r₂ n γ fδ‖
      ≤ (2 : ℝ) ^ (r₁ + r₂ + 1) *
          ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
            ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
              (C₁ * δ * n ^ A₁ * ((lm.2 + r₂ : ℕ) : ℝ) ^ E) :=
        (norm_hcTruncC_sub_le_shift_sum hr₁ hr₂ hγ f fδ).trans
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun lm hlm ↦
            mul_le_mul_of_nonneg_left (hin lm.1 lm.2 hlm) (by positivity)) (by positivity))
    _ = (2 : ℝ) ^ (r₁ + r₂ + 1) * C₁ * δ * n ^ A₁ *
          ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
            ((lm.1 : ℝ) + 1 / 2) * (((lm.2 : ℝ) + 1 / 2) * ((lm.2 + r₂ : ℕ) : ℝ) ^ E) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun lm _ ↦ by ring
    _ ≤ (2 : ℝ) ^ (r₁ + r₂ + 1) * C₁ * δ * n ^ A₁ * (C₂ * n ^ 2 * M) :=
        mul_le_mul_of_nonneg_left hout (by positivity)
    _ = ((2 : ℝ) ^ (r₁ + r₂ + 1) * C₁ * C₂) * δ * (n ^ A₁ * n ^ (2 : ℝ)) * M := by
        rw [Real.rpow_two]; ring
    _ = ((2 : ℝ) ^ (r₁ + r₂ + 1) * C₁ * C₂) * δ *
          n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal + 3 / 2) * M := by
        rw [← Real.rpow_add hn_pos]
        congr 3; dsimp [A₁]; ring

/-- **Lemma 3.2, Case I(a)**: perturbation bound in $C(Q)$ when $r_1 = r_2$ and $\gamma = 1$. -/
theorem lemma_boundPertHCC_eq_one {r₁ : ℕ} (hr₁ : 1 ≤ r₁) {p : ENNReal} (hp : 1 ≤ p) :
    ∃ c > 0, ∀ (n : ℝ), 2 ≤ n → ∀ (δ : ℝ), 0 ≤ δ →
      ∀ (f : L2Square) (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
      ‖hcTruncC r₁ r₁ n 1 (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
          hcTruncC r₁ r₁ n 1 fδ‖ ≤
        c * δ * n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal + 3 / 2) *
          (Real.log n) ^ (2 - (p⁻¹).toReal) := by
  obtain ⟨C₁, hC₁, hin⟩ := inner_pert_sum_eq_one hr₁ hp
  obtain ⟨C₂, hC₂, hout⟩ := Real.sum_hyperbolicCrossShift_mul_add_half_le_log_of_neg_one_lt
    (b := 1) (c := 0) hr₁ hr₁ zero_lt_one (by norm_num) (by norm_num)
  refine ⟨(2 : ℝ) ^ (r₁ + r₁ + 1) * C₁ * C₂, by positivity, fun n hn δ hδ f fδ hpert ↦ ?_⟩
  have hn_pos : 0 < n := by linarith
  have hlog_pos : 0 < Real.log n := (Real.log_pos one_lt_two).trans_le (Real.log_le_log two_pos hn)
  have hout_n : ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₁ n 1,
      ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) ≤ C₂ * n ^ 2 * Real.log n := by
    simpa [Real.rpow_zero, sub_self, mul_one, add_zero] using hout n hn
  calc ‖hcTruncC r₁ r₁ n 1 (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
          hcTruncC r₁ r₁ n 1 fδ‖
      ≤ (2 : ℝ) ^ (r₁ + r₁ + 1) *
          ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₁ n 1,
            ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
              (C₁ * δ * n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2) *
                (Real.log n) ^ (1 - (p⁻¹).toReal)) :=
        (norm_hcTruncC_sub_le_shift_sum hr₁ hr₁ le_rfl f fδ).trans
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun lm hlm ↦
            mul_le_mul_of_nonneg_left (hin n hn lm.1 lm.2 hlm δ hδ f fδ hpert) (by positivity))
            (by positivity))
    _ = (2 : ℝ) ^ (r₁ + r₁ + 1) * C₁ * δ * n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2) *
          (Real.log n) ^ (1 - (p⁻¹).toReal) *
          ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₁ n 1,
            ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) := by
        rw [← Finset.sum_mul]; ring
    _ ≤ (2 : ℝ) ^ (r₁ + r₁ + 1) * C₁ * δ * n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2) *
          (Real.log n) ^ (1 - (p⁻¹).toReal) * (C₂ * n ^ 2 * Real.log n) :=
        mul_le_mul_of_nonneg_left hout_n (by positivity)
    _ = ((2 : ℝ) ^ (r₁ + r₁ + 1) * C₁ * C₂) * δ *
          (n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2) * n ^ (2 : ℝ)) *
          ((Real.log n) ^ (1 - (p⁻¹).toReal) * Real.log n) := by
        rw [Real.rpow_two]; ring
    _ = ((2 : ℝ) ^ (r₁ + r₁ + 1) * C₁ * C₂) * δ *
          n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal + 3 / 2) *
          (Real.log n) ^ (2 - (p⁻¹).toReal) := by
        rw [← Real.rpow_add hn_pos,
          show 2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2 + 2 =
            2 * (r₁ : ℝ) - (p⁻¹).toReal + 3 / 2 by ring]
        conv_lhs => rhs; rhs; rw [← Real.rpow_one (Real.log n)]
        rw [← Real.rpow_add hlog_pos,
          show 1 - (p⁻¹).toReal + 1 = 2 - (p⁻¹).toReal by ring]

/-- **Lemma 3.2, Case I(b)**: perturbation bound in $C(Q)$ when $r_1 = r_2$ and
$1 < \gamma < \gamma_{C, p}$. -/
theorem lemma_boundPertHCC_eq_reg {r₁ : ℕ} (hr₁ : 1 ≤ r₁) {p : ENNReal} (hp : 1 ≤ p)
    {γ : ℝ} (hγ_gt : 1 < γ) (hγ_lt : γ < γCp r₁ p) :
    ∃ c > 0, ∀ (n : ℝ), 2 ≤ n → ∀ (δ : ℝ), 0 ≤ δ →
      ∀ (f : L2Square) (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
      ‖hcTruncC r₁ r₁ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
          hcTruncC r₁ r₁ n γ fδ‖ ≤
        c * δ * n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal + 3 / 2) := by
  have hinv_le : (p⁻¹).toReal ≤ 1 := by
    by_cases htop : p = ⊤
    · subst htop; simp
    · simpa using ENNReal.toReal_mono ENNReal.one_ne_top
        ((ENNReal.inv_le_inv.mpr hp).trans_eq inv_one)
  have hr₁_cast : (1 : ℝ) ≤ r₁ := by exact_mod_cast hr₁
  set A := 2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2
  have hA_pos : 0 < A := by dsimp [A]; linarith
  set b := 1 - γ * A + A
  have hb_gt : -1 < b := by
    rw [γCp_def] at hγ_lt
    have hlt : γ * A < 2 * (r₁ : ℝ) + 1 / 2 + (1 - (p⁻¹).toReal) := by
      have hden : 0 < 2 * (r₁ : ℝ) - 3 / 2 + (1 - (p⁻¹).toReal) := by linarith
      have := (lt_div_iff₀ hden).mp hγ_lt
      dsimp [A]; linarith
    dsimp [b, A] at hlt ⊢; linarith
  have hθ_gt : -1 < 1 + (0 : ℝ) - (b + 1) / γ := by
    have hγ_pos : 0 < γ := by linarith
    have hnum : (b + 1) / γ < 2 := by
      rw [div_lt_iff₀ hγ_pos]
      dsimp [b]; nlinarith
    linarith [hnum]
  obtain ⟨C₁, hC₁, hin⟩ := inner_pert_sum_reg hr₁ le_rfl hγ_gt.le (fun h ↦ hγ_gt.ne' h.2) hp
  obtain ⟨C₂, hC₂, hout⟩ :=
    Real.sum_hyperbolicCrossShift_mul_add_half_le_of_neg_one_lt hr₁ hr₁ (by linarith) hb_gt hθ_gt
  refine ⟨(2 : ℝ) ^ (r₁ + r₁ + 1) * C₁ * C₂, by positivity, fun n hn δ hδ f fδ hpert ↦ ?_⟩
  have hout_n : ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₁ n γ,
      ((lm.1 : ℝ) + 1 / 2) * (((lm.2 : ℝ) + 1 / 2) *
        ((lm.2 + r₁ : ℕ) : ℝ) ^ (-γ * A + A)) ≤ C₂ * n ^ 2 * 1 := by
    have h1 := hout n hn
    simp only [Real.rpow_zero, mul_one, add_zero, Real.rpow_two] at h1
    rw [mul_one, ← show b - 1 = -γ * A + A by dsimp [b]; ring]
    exact h1
  simpa only [mul_one] using pert_outer_step hr₁ hr₁ hn hγ_gt.le hδ hC₁
    (fun l m hlm ↦ hin n hn l m hlm δ hδ f fδ hpert) hout_n

/-- **Lemma 3.2, Case I(c)**: perturbation bound in $C(Q)$ when $r_1 = r_2$ and
$\gamma = \gamma_{C, p}$. -/
theorem lemma_boundPertHCC_eq_crit {r₁ : ℕ} (hr₁ : 1 ≤ r₁) {p : ENNReal} (hp : 1 ≤ p)
    {γ : ℝ} (hγ : γ = γCp r₁ p) :
    ∃ c > 0, ∀ (n : ℝ), 2 ≤ n → ∀ (δ : ℝ), 0 ≤ δ →
      ∀ (f : L2Square) (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
      ‖hcTruncC r₁ r₁ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
          hcTruncC r₁ r₁ n γ fδ‖ ≤
        c * δ * n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal + 3 / 2) * Real.log n := by
  have hγ_gt : 1 < γ := hγ ▸ one_lt_γCp hp hr₁
  have hinv_le : (p⁻¹).toReal ≤ 1 := by
    by_cases htop : p = ⊤
    · subst htop; simp
    · simpa using ENNReal.toReal_mono ENNReal.one_ne_top
        ((ENNReal.inv_le_inv.mpr hp).trans_eq inv_one)
  have hr₁_cast : (1 : ℝ) ≤ r₁ := by exact_mod_cast hr₁
  set A := 2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2
  have hA_pos : 0 < A := by dsimp [A]; linarith
  have hexp_m : -γ * A + A = -2 := by
    rw [hγ, γCp_def]
    have heq1 : 2 * (r₁ : ℝ) + 1 / 2 + (1 - (p⁻¹).toReal) = A + 2 := by dsimp [A]; ring
    have heq2 : 2 * (r₁ : ℝ) - 3 / 2 + (1 - (p⁻¹).toReal) = A := by dsimp [A]; ring
    rw [heq1, heq2]
    field_simp [hA_pos.ne']
    ring
  obtain ⟨C₁, hC₁, hin⟩ := inner_pert_sum_reg hr₁ le_rfl hγ_gt.le (fun h ↦ hγ_gt.ne' h.2) hp
  obtain ⟨C₂, hC₂, hout⟩ := Real.sum_hyperbolicCrossShift_mul_add_half_le_of_eq_neg_one r₁ hr₁ γ
  refine ⟨(2 : ℝ) ^ (r₁ + r₁ + 1) * C₁ * C₂, by positivity, fun n hn δ hδ f fδ hpert ↦ ?_⟩
  have hout_n : ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₁ n γ,
      ((lm.1 : ℝ) + 1 / 2) * (((lm.2 : ℝ) + 1 / 2) *
        ((lm.2 + r₁ : ℕ) : ℝ) ^ (-γ * A + A)) ≤ C₂ * n ^ 2 * Real.log n := by
    rw [hexp_m]
    exact hout n hn
  exact pert_outer_step hr₁ hr₁ hn hγ_gt.le hδ hC₁
    (fun l m hlm ↦ hin n hn l m hlm δ hδ f fδ hpert) hout_n

/-- **Lemma 3.2, Case II(a)**: perturbation bound in $C(Q)$ when $r_1 = r_2 + 1$ and
$\gamma = 1$. -/
theorem lemma_boundPertHCC_succ_one {r₁ r₂ : ℕ} (hr₂ : 1 ≤ r₂) (hr : r₁ = r₂ + 1)
    {p : ENNReal} (hp : 1 ≤ p) :
    ∃ c > 0, ∀ (n : ℝ), 2 ≤ n → ∀ (δ : ℝ), 0 ≤ δ →
      ∀ (f : L2Square) (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
      ‖hcTruncC r₁ r₂ n 1 (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
          hcTruncC r₁ r₂ n 1 fδ‖ ≤
        c * δ * n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal + 3 / 2) * Real.log n := by
  have hr₁ : 1 ≤ r₁ := by omega
  have hr_le : r₂ ≤ r₁ := by omega
  have hr_cast : (r₁ : ℝ) = (r₂ : ℝ) + 1 := by exact_mod_cast hr
  set A₁ := 2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2
  have hexp_m : -1 * A₁ + (2 * (r₂ : ℝ) - (p⁻¹).toReal - 1 / 2) = -2 := by
    dsimp [A₁]; linarith
  obtain ⟨C₁, hC₁, hin⟩ := inner_pert_sum_reg hr₂ hr_le le_rfl (by omega) hp
  obtain ⟨C₂, hC₂, hout⟩ := Real.sum_hyperbolicCrossShift_mul_add_half_le_of_eq_neg_one r₁ hr₂ 1
  refine ⟨(2 : ℝ) ^ (r₁ + r₂ + 1) * C₁ * C₂, by positivity, fun n hn δ hδ f fδ hpert ↦ ?_⟩
  have hout_n : ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n 1,
      ((lm.1 : ℝ) + 1 / 2) * (((lm.2 : ℝ) + 1 / 2) *
        ((lm.2 + r₂ : ℕ) : ℝ) ^ (-1 * A₁ + (2 * (r₂ : ℝ) - (p⁻¹).toReal - 1 / 2))) ≤
      C₂ * n ^ 2 * Real.log n := by
    rw [hexp_m]
    exact hout n hn
  exact pert_outer_step hr₁ hr₂ hn le_rfl hδ hC₁
    (fun l m hlm ↦ hin n hn l m hlm δ hδ f fδ hpert) hout_n

/-- **Lemma 3.2, Case II(b)**: perturbation bound in $C(Q)$ when $r_1 = r_2 + 1$ and
$\gamma > 1$. -/
theorem lemma_boundPertHCC_succ_gt {r₁ r₂ : ℕ} (hr₂ : 1 ≤ r₂) (hr : r₁ = r₂ + 1)
    {p : ENNReal} (hp : 1 ≤ p) {γ : ℝ} (hγ : 1 < γ) :
    ∃ c > 0, ∀ (n : ℝ), 2 ≤ n → ∀ (δ : ℝ), 0 ≤ δ →
      ∀ (f : L2Square) (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
      ‖hcTruncC r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
          hcTruncC r₁ r₂ n γ fδ‖ ≤
        c * δ * n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal + 3 / 2) := by
  have hr₁ : 1 ≤ r₁ := by omega
  have hr_le : r₂ ≤ r₁ := by omega
  have hinv_le : (p⁻¹).toReal ≤ 1 := by
    by_cases htop : p = ⊤
    · subst htop; simp
    · simpa using ENNReal.toReal_mono ENNReal.one_ne_top
        ((ENNReal.inv_le_inv.mpr hp).trans_eq inv_one)
  have hr₁_cast : (1 : ℝ) ≤ r₁ := by exact_mod_cast hr₁
  have hr_cast : (r₁ : ℝ) = (r₂ : ℝ) + 1 := by exact_mod_cast hr
  set A₁ := 2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2
  set A₂ := 2 * (r₂ : ℝ) - (p⁻¹).toReal - 1 / 2
  have hA₁_pos : 0 < A₁ := by dsimp [A₁]; linarith
  have hb_lt : -γ * A₁ + A₂ + 1 < -1 := by
    have hA₂_eq : A₂ = A₁ - 2 := by dsimp [A₁, A₂]; linarith
    rw [hA₂_eq]; nlinarith
  obtain ⟨C₁, hC₁, hin⟩ := inner_pert_sum_reg hr₂ hr_le hγ.le (by omega) hp
  obtain ⟨C₂, hC₂, hout⟩ :=
    Real.sum_hyperbolicCrossShift_mul_add_half_le_of_lt_neg_one r₁ hr₂ γ hb_lt
  refine ⟨(2 : ℝ) ^ (r₁ + r₂ + 1) * C₁ * C₂, by positivity, fun n hn δ hδ f fδ hpert ↦ ?_⟩
  have hout_n : ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
      ((lm.1 : ℝ) + 1 / 2) * (((lm.2 : ℝ) + 1 / 2) *
        ((lm.2 + r₂ : ℕ) : ℝ) ^ (-γ * A₁ + A₂)) ≤ C₂ * n ^ 2 * 1 := by
    rw [mul_one, ← show (-γ * A₁ + A₂ + 1) - 1 = -γ * A₁ + A₂ by ring]
    exact hout n hn
  simpa only [mul_one] using pert_outer_step hr₁ hr₂ hn hγ.le hδ hC₁
    (fun l m hlm ↦ hin n hn l m hlm δ hδ f fδ hpert) hout_n

/-- **Lemma 3.2, Case III**: perturbation bound in $C(Q)$ when $r_1 > r_2 + 1$ and
$\gamma \ge 1$. -/
theorem lemma_boundPertHCC_gt_succ {r₁ r₂ : ℕ} (hr₂ : 1 ≤ r₂) (hr : r₂ + 1 < r₁)
    {p : ENNReal} (hp : 1 ≤ p) {γ : ℝ} (hγ : 1 ≤ γ) :
    ∃ c > 0, ∀ (n : ℝ), 2 ≤ n → ∀ (δ : ℝ), 0 ≤ δ →
      ∀ (f : L2Square) (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
      ‖hcTruncC r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
          hcTruncC r₁ r₂ n γ fδ‖ ≤
        c * δ * n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal + 3 / 2) := by
  have hr₁ : 1 ≤ r₁ := by omega
  have hr_le : r₂ ≤ r₁ := by omega
  have hinv_le : (p⁻¹).toReal ≤ 1 := by
    by_cases htop : p = ⊤
    · subst htop; simp
    · simpa using ENNReal.toReal_mono ENNReal.one_ne_top
        ((ENNReal.inv_le_inv.mpr hp).trans_eq inv_one)
  have hr₁_cast : (1 : ℝ) ≤ r₁ := by exact_mod_cast hr₁
  have hr_diff : (2 : ℝ) ≤ (r₁ : ℝ) - (r₂ : ℝ) := by
    have hnat : r₂ + 2 ≤ r₁ := by omega
    have hcast : (r₂ : ℝ) + 2 ≤ (r₁ : ℝ) := by exact_mod_cast hnat
    linarith
  set A₁ := 2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2
  set A₂ := 2 * (r₂ : ℝ) - (p⁻¹).toReal - 1 / 2
  have hA₁_pos : 0 < A₁ := by dsimp [A₁]; linarith
  have hb_lt : -γ * A₁ + A₂ + 1 < -1 := by
    have hA₂_le : A₂ ≤ A₁ - 4 := by dsimp [A₁, A₂]; linarith
    nlinarith
  obtain ⟨C₁, hC₁, hin⟩ := inner_pert_sum_reg hr₂ hr_le hγ (by omega) hp
  obtain ⟨C₂, hC₂, hout⟩ :=
    Real.sum_hyperbolicCrossShift_mul_add_half_le_of_lt_neg_one r₁ hr₂ γ hb_lt
  refine ⟨(2 : ℝ) ^ (r₁ + r₂ + 1) * C₁ * C₂, by positivity, fun n hn δ hδ f fδ hpert ↦ ?_⟩
  have hout_n : ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
      ((lm.1 : ℝ) + 1 / 2) * (((lm.2 : ℝ) + 1 / 2) *
        ((lm.2 + r₂ : ℕ) : ℝ) ^ (-γ * A₁ + A₂)) ≤ C₂ * n ^ 2 * 1 := by
    rw [mul_one, ← show (-γ * A₁ + A₂ + 1) - 1 = -γ * A₁ + A₂ by ring]
    exact hout n hn
  simpa only [mul_one] using pert_outer_step hr₁ hr₂ hn hγ hδ hC₁
    (fun l m hlm ↦ hin n hn l m hlm δ hδ f fδ hpert) hout_n

end Papers.arxiv_2309_09710
