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

public import Papers.arxiv_2309_09710.Section2L2

/-!
# Section 2 (Part 2): Perturbation Bounds, Balanced Rates, and Galerkin Bridge in $L_2(Q)$

Formalizes Lemma 2.2 and Theorem 2.3 of
Y. V. Semenova and S. G. Solodky,
*About optimization of methods for mixed derivatives of bivariate functions*
(`main.tex`, `arXiv:2309.09710v1`, lines 676–829), together with the
Galerkin upper-bound bridge in $L_2(Q)$ connecting `hcTruncL2` to `algorithmErrorL2` and
`minimalGalerkinRadiusL2`.

## Main declarations

* **Lemma 2.2**:
  - `lemma_boundPertHC_eq_one`, `lemma_boundPertHC_eq_reg`, `lemma_boundPertHC_eq_crit`
    (Case I: $r_1 = r_2$).
  - `lemma_boundPertHC_gt` (Case II: $r_1 > r_2$).
* **Theorem 2.3**:
  - `theorem_th1_eq` (Case I: $r_1 = r_2$, $\gamma = 1$).
  - `theorem_th1_gt_reg`, `theorem_th1_gt_crit13`, `theorem_th1_gt_crit2` (Case II: $r_1 > r_2$).
* **Galerkin upper-bound bridge**: `hcTruncL2_algorithmError_le`,
  `minimalGalerkinRadiusL2_le_of_hcTruncL2`.

## Source correspondence

* `main.tex`, Lemma 2.2 `\label{lemma_BoundPertHC}` (lines 676–792)
  and Theorem 2.3 `\label{Th1}` (lines 795–829).

## Formalization notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2309_09710

/-! ### 1. Master Shifted Hyperbolic-Cross Reduction and Inner Lattice Sums in $L_2(Q)$ -/

private lemma norm_hcTruncL2_sub_sq_le_shift_sum {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    {n γ : ℝ} (hγ : 1 ≤ γ) (f : L2Square) (fδ : ℕ × ℕ → ℝ) :
    ‖hcTruncL2 r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
        hcTruncL2 r₁ r₂ n γ fδ‖ ^ 2 ≤
      (4 : ℝ) ^ (r₁ + r₂ + 1) *
        ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
          ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
            (∑ ij ∈ Real.hyperbolicCross (lm.1 + r₁) (lm.2 + r₂) n γ,
              |fourierLegendreCoeff f ij.1 ij.2 - fδ ij| *
                (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) *
                (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)) ^ 2 := by
  let ξ : ℕ × ℕ → ℝ := fun ij ↦ fourierLegendreCoeff f ij.1 ij.2 - fδ ij
  let Ω := Real.hyperbolicCross r₁ r₂ n γ
  let F : ℕ × ℕ → ℝ := fun lm ↦
    (4 : ℝ) ^ (r₁ + r₂ + 1) * ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
      (∑ ij ∈ Real.hyperbolicCross (lm.1 + r₁) (lm.2 + r₂) n γ,
        |ξ ij| * (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)) ^ 2
  rw [hcTruncL2_def, hcTruncL2_def, truncOpL2_sub, norm_truncOpL2_sq]
  have hterm : ∀ lm : ℕ × ℕ,
      (∑ ij ∈ Ω, ξ ij * fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2) ^ 2 ≤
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
      exact ⟨fun ⟨⟨_, _, h3⟩, h4, h5⟩ ↦ ⟨h4, h5, h3⟩,
        fun ⟨h4, h5, h3⟩ ↦ ⟨⟨by omega, by omega, h3⟩, h4, h5⟩⟩
    have hlin :
        |∑ ij ∈ Ω, ξ ij * fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2| ≤
          ((2 : ℝ) ^ (r₁ + r₂ + 1) * Real.sqrt ((lm.1 : ℝ) + 1 / 2) *
              Real.sqrt ((lm.2 : ℝ) + 1 / 2)) *
            ∑ ij ∈ Real.hyperbolicCross (lm.1 + r₁) (lm.2 + r₂) n γ,
              |ξ ij| * (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) *
                (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2) := by
      calc |∑ ij ∈ Ω, ξ ij * fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2|
          ≤ ∑ ij ∈ Ω, |ξ ij| * fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2 :=
            habs
        _ ≤ ∑ ij ∈ Ω, |ξ ij| *
              (if lm.1 + r₁ ≤ ij.1 ∧ lm.2 + r₂ ≤ ij.2 then
                (2 : ℝ) ^ (r₁ + r₂ + 1) * Real.sqrt ((lm.1 : ℝ) + 1 / 2) *
                  Real.sqrt ((lm.2 : ℝ) + 1 / 2) *
                  (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)
              else 0) :=
            Finset.sum_le_sum fun ij _ ↦ mul_le_mul_of_nonneg_left
              (fourierLegendreCoeff_basisDerivL2_le_ite hr₁ hr₂ ij.1 ij.2 lm.1 lm.2) (abs_nonneg _)
        _ = ∑ ij ∈ Ω,
              (if lm.1 + r₁ ≤ ij.1 ∧ lm.2 + r₂ ≤ ij.2 then
                ((2 : ℝ) ^ (r₁ + r₂ + 1) * Real.sqrt ((lm.1 : ℝ) + 1 / 2) *
                    Real.sqrt ((lm.2 : ℝ) + 1 / 2)) *
                  (|ξ ij| * (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) *
                    (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2))
              else 0) := by
            refine Finset.sum_congr rfl fun ij _ ↦ ?_
            split_ifs <;> ring
        _ = ((2 : ℝ) ^ (r₁ + r₂ + 1) * Real.sqrt ((lm.1 : ℝ) + 1 / 2) *
              Real.sqrt ((lm.2 : ℝ) + 1 / 2)) *
              ∑ ij ∈ Real.hyperbolicCross (lm.1 + r₁) (lm.2 + r₂) n γ,
                |ξ ij| * (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) *
                  (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2) := by
            rw [← Finset.sum_filter, ← Finset.mul_sum, hfilt_eq]
    calc (∑ ij ∈ Ω, ξ ij * fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2) ^ 2
        = |∑ ij ∈ Ω, ξ ij * fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2| ^ 2 :=
          (sq_abs _).symm
      _ ≤ (((2 : ℝ) ^ (r₁ + r₂ + 1) * Real.sqrt ((lm.1 : ℝ) + 1 / 2) *
              Real.sqrt ((lm.2 : ℝ) + 1 / 2)) *
            ∑ ij ∈ Real.hyperbolicCross (lm.1 + r₁) (lm.2 + r₂) n γ,
              |ξ ij| * (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) *
                (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hlin 2
      _ = F lm := by
          dsimp only [F]
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
            Real.sq_sqrt (by positivity), ← pow_mul, mul_comm (r₁ + r₂ + 1) 2, pow_mul]
          norm_num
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
      (∑ ij ∈ Ω, ξ ij * fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm hF_sum
  calc ∑' lm : ℕ × ℕ,
        (∑ ij ∈ Ω, ξ ij * fourierLegendreCoeff (basisDerivL2 r₁ r₂ ij.1 ij.2) lm.1 lm.2) ^ 2
      ≤ ∑' lm : ℕ × ℕ, F lm := hlhs_sum.tsum_le_tsum hterm hF_sum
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
  have hred : ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b → ∀ n : ℝ, 2 ≤ n → (a : ℝ) * (b : ℝ) ^ γ ≤ n →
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

/-! ### 2. Perturbation Error Bounds in $L_2(Q)$ (Lemma 2.2) -/

private lemma toReal_inv_le_one_of_one_le {p : ENNReal} (hp : 1 ≤ p) :
    (p⁻¹).toReal ≤ 1 := by
  by_cases htop : p = ⊤
  · subst htop; simp
  · simpa using ENNReal.toReal_mono ENNReal.one_ne_top
      ((ENNReal.inv_le_inv.mpr hp).trans_eq inv_one)

private lemma pert_outer_sq_step {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    {p : ENNReal} {n γ C₁ C₂ δ M : ℝ} (hn : 2 ≤ n) (hγ : 1 ≤ γ)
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
          (2 * (-γ * (2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2) +
            (2 * (r₂ : ℝ) - (p⁻¹).toReal - 1 / 2)))) ≤ C₂ * n ^ 2 * M) :
    ‖hcTruncL2 r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
        hcTruncL2 r₁ r₂ n γ fδ‖ ^ 2 ≤
      ((4 : ℝ) ^ (r₁ + r₂ + 1) * C₁ ^ 2 * C₂) * δ ^ 2 *
        n ^ (4 * (r₁ : ℝ) - 2 * (p⁻¹).toReal + 1) * M := by
  have hn_pos : 0 < n := by linarith
  set A₁ := 2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2
  set E := -γ * A₁ + (2 * (r₂ : ℝ) - (p⁻¹).toReal - 1 / 2)
  have hsq_term : ∀ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
      ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
        (∑ ij ∈ Real.hyperbolicCross (lm.1 + r₁) (lm.2 + r₂) n γ,
          |fourierLegendreCoeff f ij.1 ij.2 - fδ ij| *
            (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) * (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)) ^ 2 ≤
      C₁ ^ 2 * δ ^ 2 * n ^ (2 * A₁) *
        (((lm.1 : ℝ) + 1 / 2) * (((lm.2 : ℝ) + 1 / 2) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (2 * E))) := by
    intro lm hlm
    have hM_pos : 0 < ((lm.2 + r₂ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (hin lm.1 lm.2 hlm) 2
    have hpow_n : (n ^ A₁) ^ 2 = n ^ (2 * A₁) := by
      rw [← Real.rpow_natCast (n ^ A₁) 2, ← Real.rpow_mul hn_pos.le]; congr 1; push_cast; ring
    have hpow_M : (((lm.2 + r₂ : ℕ) : ℝ) ^ E) ^ 2 = ((lm.2 + r₂ : ℕ) : ℝ) ^ (2 * E) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hM_pos.le]; congr 1; push_cast; ring
    rw [mul_pow, mul_pow, mul_pow, hpow_n, hpow_M] at h1
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
  calc ‖hcTruncL2 r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
          hcTruncL2 r₁ r₂ n γ fδ‖ ^ 2
      ≤ (4 : ℝ) ^ (r₁ + r₂ + 1) *
          ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
            ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
              (∑ ij ∈ Real.hyperbolicCross (lm.1 + r₁) (lm.2 + r₂) n γ,
                |fourierLegendreCoeff f ij.1 ij.2 - fδ ij| *
                  (ij.1 : ℝ) ^ (2 * (r₁ : ℝ) - 3 / 2) *
                  (ij.2 : ℝ) ^ (2 * (r₂ : ℝ) - 3 / 2)) ^ 2 :=
        norm_hcTruncL2_sub_sq_le_shift_sum hr₁ hr₂ hγ f fδ
    _ ≤ (4 : ℝ) ^ (r₁ + r₂ + 1) *
          ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
            C₁ ^ 2 * δ ^ 2 * n ^ (2 * A₁) *
              (((lm.1 : ℝ) + 1 / 2) *
                (((lm.2 : ℝ) + 1 / 2) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (2 * E))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsq_term) (by positivity)
    _ = (4 : ℝ) ^ (r₁ + r₂ + 1) * C₁ ^ 2 * δ ^ 2 * n ^ (2 * A₁) *
          ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
            ((lm.1 : ℝ) + 1 / 2) * (((lm.2 : ℝ) + 1 / 2) * ((lm.2 + r₂ : ℕ) : ℝ) ^ (2 * E)) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ (4 : ℝ) ^ (r₁ + r₂ + 1) * C₁ ^ 2 * δ ^ 2 * n ^ (2 * A₁) * (C₂ * n ^ 2 * M) :=
        mul_le_mul_of_nonneg_left hout (by positivity)
    _ = ((4 : ℝ) ^ (r₁ + r₂ + 1) * C₁ ^ 2 * C₂) * δ ^ 2 * (n ^ (2 * A₁) * n ^ (2 : ℝ)) * M := by
        rw [Real.rpow_two]; ring
    _ = ((4 : ℝ) ^ (r₁ + r₂ + 1) * C₁ ^ 2 * C₂) * δ ^ 2 *
          n ^ (4 * (r₁ : ℝ) - 2 * (p⁻¹).toReal + 1) * M := by
        rw [← Real.rpow_add hn_pos]; congr 3; dsimp [A₁]; ring

/-- **Lemma 2.2, Case I(a)**: Perturbation error bound in $L_2(Q)$
when $r_1 = r_2 \ge 1$ and $\gamma = 1$. -/
theorem lemma_boundPertHC_eq_one {r₁ : ℕ} (hr₁ : 1 ≤ r₁) {p : ENNReal} (hp : 1 ≤ p) :
    ∃ c > 0, ∀ (n : ℝ), 2 ≤ n → ∀ (δ : ℝ), 0 ≤ δ →
      ∀ (f : L2Square) (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
      ‖hcTruncL2 r₁ r₁ n 1 (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
          hcTruncL2 r₁ r₁ n 1 fδ‖ ≤
        c * δ * n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal + 1 / 2) *
          (Real.log n) ^ (3 / 2 - (p⁻¹).toReal) := by
  obtain ⟨C₁, hC₁, hin⟩ := inner_pert_sum_eq_one hr₁ hp
  obtain ⟨C₂, hC₂, hout⟩ := Real.sum_hyperbolicCrossShift_mul_add_half_le_log_of_neg_one_lt
    (b := 1) (c := 0) hr₁ hr₁ zero_lt_one (by norm_num) (by norm_num)
  set C₀ := (4 : ℝ) ^ (r₁ + r₁ + 1) * C₁ ^ 2 * C₂
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨Real.sqrt C₀, Real.sqrt_pos.mpr hC₀, fun n hn δ hδ f fδ hpert ↦ ?_⟩
  have hn_pos : 0 < n := by linarith
  have hlog_pos : 0 < Real.log n := (Real.log_pos one_lt_two).trans_le (Real.log_le_log two_pos hn)
  have hout_n : ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₁ n 1,
      ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) ≤ C₂ * n ^ 2 * Real.log n := by
    simpa [Real.rpow_zero, sub_self, mul_one, add_zero] using hout n hn
  have hsq :
      ‖hcTruncL2 r₁ r₁ n 1 (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
          hcTruncL2 r₁ r₁ n 1 fδ‖ ^ 2 ≤
        (C₀ * δ ^ 2) * n ^ (2 * (2 * (r₁ : ℝ) - (p⁻¹).toReal + 1 / 2)) *
          (Real.log n) ^ (2 * (3 / 2 - (p⁻¹).toReal)) := by
    calc ‖hcTruncL2 r₁ r₁ n 1 (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
            hcTruncL2 r₁ r₁ n 1 fδ‖ ^ 2
        ≤ (4 : ℝ) ^ (r₁ + r₁ + 1) *
            ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₁ n 1,
              ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) *
                (C₁ * δ * n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2) *
                  (Real.log n) ^ (1 - (p⁻¹).toReal)) ^ 2 :=
          (norm_hcTruncL2_sub_sq_le_shift_sum hr₁ hr₁ le_rfl f fδ).trans
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun lm hlm ↦
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀
                (Finset.sum_nonneg fun _ _ ↦ by positivity)
                (hin n hn lm.1 lm.2 hlm δ hδ f fδ hpert) 2) (by positivity)) (by positivity))
      _ = (4 : ℝ) ^ (r₁ + r₁ + 1) * C₁ ^ 2 * δ ^ 2 *
            (n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2)) ^ 2 *
            ((Real.log n) ^ (1 - (p⁻¹).toReal)) ^ 2 *
            ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₁ n 1,
              ((lm.1 : ℝ) + 1 / 2) * ((lm.2 : ℝ) + 1 / 2) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ (4 : ℝ) ^ (r₁ + r₁ + 1) * C₁ ^ 2 * δ ^ 2 *
            (n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2)) ^ 2 *
            ((Real.log n) ^ (1 - (p⁻¹).toReal)) ^ 2 * (C₂ * n ^ 2 * Real.log n) :=
          mul_le_mul_of_nonneg_left hout_n (by positivity)
      _ = (C₀ * δ ^ 2) * n ^ (2 * (2 * (r₁ : ℝ) - (p⁻¹).toReal + 1 / 2)) *
            (Real.log n) ^ (2 * (3 / 2 - (p⁻¹).toReal)) := by
          rw [← Real.rpow_natCast (n ^ _) 2, ← Real.rpow_mul hn_pos.le,
            ← Real.rpow_natCast ((Real.log n) ^ _) 2, ← Real.rpow_mul hlog_pos.le,
            ← Real.rpow_natCast n 2]
          calc (4 : ℝ) ^ (r₁ + r₁ + 1) * C₁ ^ 2 * δ ^ 2 *
                n ^ ((2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2) * ((2 : ℕ) : ℝ)) *
                Real.log n ^ ((1 - (p⁻¹).toReal) * ((2 : ℕ) : ℝ)) *
                (C₂ * n ^ ((2 : ℕ) : ℝ) * Real.log n)
              = (C₀ * δ ^ 2) *
                  (n ^ ((2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2) * ((2 : ℕ) : ℝ)) *
                    n ^ ((2 : ℕ) : ℝ)) *
                  (Real.log n ^ ((1 - (p⁻¹).toReal) * ((2 : ℕ) : ℝ)) * Real.log n ^ (1 : ℝ)) := by
                rw [Real.rpow_one]; dsimp [C₀]; ring
            _ = _ := by
                rw [← Real.rpow_add hn_pos, ← Real.rpow_add hlog_pos]
                congr 2
                · congr 1; push_cast; ring
                · push_cast; ring
  have hlin := sq_le_const_mul_log_rpow (by positivity) hn hsq
  rw [Real.sqrt_mul hC₀.le, Real.sqrt_sq hδ] at hlin
  exact hlin.trans_eq (by ring)

/-- **Lemma 2.2, Case I(b)**: Perturbation error bound in $L_2(Q)$
when $r_1 = r_2 \ge 1$ and $1 < \gamma < \gamma_{L_2, p}$. -/
theorem lemma_boundPertHC_eq_reg {r₁ : ℕ} (hr₁ : 1 ≤ r₁) {p : ENNReal} (hp : 1 ≤ p)
    {γ : ℝ} (hγ_gt : 1 < γ) (hγ_lt : γ < γL2p r₁ p) :
    ∃ c > 0, ∀ (n : ℝ), 2 ≤ n → ∀ (δ : ℝ), 0 ≤ δ →
      ∀ (f : L2Square) (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
      ‖hcTruncL2 r₁ r₁ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
          hcTruncL2 r₁ r₁ n γ fδ‖ ≤
        c * δ * n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal + 1 / 2) := by
  have hinv_le : (p⁻¹).toReal ≤ 1 := toReal_inv_le_one_of_one_le hp
  have hr₁_cast : (1 : ℝ) ≤ r₁ := by exact_mod_cast hr₁
  set A := 2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2
  have hA_pos : 0 < A := by dsimp [A]; linarith
  set b := 2 * (-γ * A + A) + 1
  have hb_gt : -1 < b := by
    rw [γL2p_def] at hγ_lt
    have hlt : γ * A < 2 * (r₁ : ℝ) - 1 / 2 + (1 - (p⁻¹).toReal) := by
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
  set C₀ := (4 : ℝ) ^ (r₁ + r₁ + 1) * C₁ ^ 2 * C₂
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨Real.sqrt C₀, Real.sqrt_pos.mpr hC₀, fun n hn δ hδ f fδ hpert ↦ ?_⟩
  have hout_n : ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₁ n γ,
      ((lm.1 : ℝ) + 1 / 2) * (((lm.2 : ℝ) + 1 / 2) *
        ((lm.2 + r₁ : ℕ) : ℝ) ^ (2 * (-γ * A + A))) ≤ C₂ * n ^ 2 * 1 := by
    have h1 := hout n hn
    simp only [Real.rpow_zero, mul_one, add_zero, Real.rpow_two] at h1
    rw [mul_one, ← show b - 1 = 2 * (-γ * A + A) by dsimp [b]; ring]
    exact h1
  have hsq := pert_outer_sq_step hr₁ hr₁ hn hγ_gt.le hC₁
    (fun l m hlm ↦ hin n hn l m hlm δ hδ f fδ hpert) hout_n
  rw [mul_one] at hsq
  have hsq' :
      ‖hcTruncL2 r₁ r₁ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
          hcTruncL2 r₁ r₁ n γ fδ‖ ^ 2 ≤
        (C₀ * δ ^ 2) * n ^ (2 * (2 * (r₁ : ℝ) - (p⁻¹).toReal + 1 / 2)) *
          (Real.log n) ^ (2 * (0 : ℝ)) := by
    rw [mul_zero, Real.rpow_zero, mul_one,
      show 2 * (2 * (r₁ : ℝ) - (p⁻¹).toReal + 1 / 2) = 4 * (r₁ : ℝ) - 2 * (p⁻¹).toReal + 1 by ring]
    exact hsq
  have hlin := sq_le_const_mul_log_rpow (by positivity) hn hsq'
  rw [Real.sqrt_mul hC₀.le, Real.sqrt_sq hδ, Real.rpow_zero, mul_one] at hlin
  exact hlin.trans_eq (by ring)

/-- **Lemma 2.2, Case I(c)**: Perturbation error bound in $L_2(Q)$
when $r_1 = r_2 \ge 1$ and $\gamma = \gamma_{L_2, p}$. -/
theorem lemma_boundPertHC_eq_crit {r₁ : ℕ} (hr₁ : 1 ≤ r₁) {p : ENNReal} (hp : 1 ≤ p)
    {γ : ℝ} (hγ : γ = γL2p r₁ p) :
    ∃ c > 0, ∀ (n : ℝ), 2 ≤ n → ∀ (δ : ℝ), 0 ≤ δ →
      ∀ (f : L2Square) (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
      ‖hcTruncL2 r₁ r₁ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
          hcTruncL2 r₁ r₁ n γ fδ‖ ≤
        c * δ * n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal + 1 / 2) *
          (Real.log n) ^ (1 / 2 : ℝ) := by
  have hγ_gt : 1 < γ := hγ ▸ one_lt_γL2p hp hr₁
  have hinv_le : (p⁻¹).toReal ≤ 1 := toReal_inv_le_one_of_one_le hp
  have hr₁_cast : (1 : ℝ) ≤ r₁ := by exact_mod_cast hr₁
  set A := 2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2
  have hA_pos : 0 < A := by dsimp [A]; linarith
  have hexp_m : 2 * (-γ * A + A) = -2 := by
    rw [hγ, γL2p_def]
    have heq1 : 2 * (r₁ : ℝ) - 1 / 2 + (1 - (p⁻¹).toReal) = A + 1 := by dsimp [A]; ring
    have heq2 : 2 * (r₁ : ℝ) - 3 / 2 + (1 - (p⁻¹).toReal) = A := by dsimp [A]; ring
    rw [heq1, heq2]
    field_simp [hA_pos.ne']
    ring
  obtain ⟨C₁, hC₁, hin⟩ := inner_pert_sum_reg hr₁ le_rfl hγ_gt.le (fun h ↦ hγ_gt.ne' h.2) hp
  obtain ⟨C₂, hC₂, hout⟩ := Real.sum_hyperbolicCrossShift_mul_add_half_le_of_eq_neg_one r₁ hr₁ γ
  set C₀ := (4 : ℝ) ^ (r₁ + r₁ + 1) * C₁ ^ 2 * C₂
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨Real.sqrt C₀, Real.sqrt_pos.mpr hC₀, fun n hn δ hδ f fδ hpert ↦ ?_⟩
  have hout_n : ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₁ n γ,
      ((lm.1 : ℝ) + 1 / 2) * (((lm.2 : ℝ) + 1 / 2) *
        ((lm.2 + r₁ : ℕ) : ℝ) ^ (2 * (-γ * A + A))) ≤ C₂ * n ^ 2 * Real.log n := by
    rw [hexp_m]
    exact hout n hn
  have hsq := pert_outer_sq_step hr₁ hr₁ hn hγ_gt.le hC₁
    (fun l m hlm ↦ hin n hn l m hlm δ hδ f fδ hpert) hout_n
  have hsq' :
      ‖hcTruncL2 r₁ r₁ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
          hcTruncL2 r₁ r₁ n γ fδ‖ ^ 2 ≤
        (C₀ * δ ^ 2) * n ^ (2 * (2 * (r₁ : ℝ) - (p⁻¹).toReal + 1 / 2)) *
          (Real.log n) ^ (2 * (1 / 2 : ℝ)) := by
    rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
      show 2 * (2 * (r₁ : ℝ) - (p⁻¹).toReal + 1 / 2) = 4 * (r₁ : ℝ) - 2 * (p⁻¹).toReal + 1 by ring]
    exact hsq
  have hlin := sq_le_const_mul_log_rpow (by positivity) hn hsq'
  rw [Real.sqrt_mul hC₀.le, Real.sqrt_sq hδ] at hlin
  exact hlin.trans_eq (by ring)

/-- **Lemma 2.2, Case II**: Perturbation error bound in $L_2(Q)$
when $r_1 > r_2 \ge 1$ and $\gamma \ge 1$. -/
theorem lemma_boundPertHC_gt {r₁ r₂ : ℕ} (hr₂ : 1 ≤ r₂) (hr : r₂ < r₁)
    {p : ENNReal} (hp : 1 ≤ p) {γ : ℝ} (hγ : 1 ≤ γ) :
    ∃ c > 0, ∀ (n : ℝ), 2 ≤ n → ∀ (δ : ℝ), 0 ≤ δ →
      ∀ (f : L2Square) (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
      ‖hcTruncL2 r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
          hcTruncL2 r₁ r₂ n γ fδ‖ ≤
        c * δ * n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal + 1 / 2) := by
  have hr₁ : 1 ≤ r₁ := by omega
  have hr_le : r₂ ≤ r₁ := hr.le
  have hinv_le : (p⁻¹).toReal ≤ 1 := toReal_inv_le_one_of_one_le hp
  have hr₁_cast : (1 : ℝ) ≤ r₁ := by exact_mod_cast hr₁
  have hr_diff : (1 : ℝ) ≤ (r₁ : ℝ) - (r₂ : ℝ) := by
    have hnat : r₂ + 1 ≤ r₁ := hr
    have hcast : (r₂ : ℝ) + 1 ≤ (r₁ : ℝ) := by exact_mod_cast hnat
    linarith
  set A₁ := 2 * (r₁ : ℝ) - (p⁻¹).toReal - 1 / 2
  set A₂ := 2 * (r₂ : ℝ) - (p⁻¹).toReal - 1 / 2
  have hA₁_pos : 0 < A₁ := by dsimp [A₁]; linarith
  have hb_lt : 2 * (-γ * A₁ + A₂) + 1 < -1 := by
    have hA₂_le : A₂ ≤ A₁ - 2 := by dsimp [A₁, A₂]; linarith
    nlinarith
  obtain ⟨C₁, hC₁, hin⟩ := inner_pert_sum_reg hr₂ hr_le hγ (by omega) hp
  obtain ⟨C₂, hC₂, hout⟩ :=
    Real.sum_hyperbolicCrossShift_mul_add_half_le_of_lt_neg_one r₁ hr₂ γ hb_lt
  set C₀ := (4 : ℝ) ^ (r₁ + r₂ + 1) * C₁ ^ 2 * C₂
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨Real.sqrt C₀, Real.sqrt_pos.mpr hC₀, fun n hn δ hδ f fδ hpert ↦ ?_⟩
  have hout_n : ∑ lm ∈ Real.hyperbolicCrossShift r₁ r₂ n γ,
      ((lm.1 : ℝ) + 1 / 2) * (((lm.2 : ℝ) + 1 / 2) *
        ((lm.2 + r₂ : ℕ) : ℝ) ^ (2 * (-γ * A₁ + A₂))) ≤ C₂ * n ^ 2 * 1 := by
    rw [mul_one, ← show (2 * (-γ * A₁ + A₂) + 1) - 1 = 2 * (-γ * A₁ + A₂) by ring]
    exact hout n hn
  have hsq := pert_outer_sq_step hr₁ hr₂ hn hγ hC₁
    (fun l m hlm ↦ hin n hn l m hlm δ hδ f fδ hpert) hout_n
  rw [mul_one] at hsq
  have hsq' :
      ‖hcTruncL2 r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
          hcTruncL2 r₁ r₂ n γ fδ‖ ^ 2 ≤
        (C₀ * δ ^ 2) * n ^ (2 * (2 * (r₁ : ℝ) - (p⁻¹).toReal + 1 / 2)) *
          (Real.log n) ^ (2 * (0 : ℝ)) := by
    rw [mul_zero, Real.rpow_zero, mul_one,
      show 2 * (2 * (r₁ : ℝ) - (p⁻¹).toReal + 1 / 2) = 4 * (r₁ : ℝ) - 2 * (p⁻¹).toReal + 1 by ring]
    exact hsq
  have hlin := sq_le_const_mul_log_rpow (by positivity) hn hsq'
  rw [Real.sqrt_mul hC₀.le, Real.sqrt_sq hδ, Real.rpow_zero, mul_one] at hlin
  exact hlin.trans_eq (by ring)

/-! ### 3. Master Balancing Algebra and Theorem 2.3 -/

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr two_pos)
  rw [Real.log_inv] at h
  linarith

private lemma exists_delta_threshold (α β c₁ c₂ : ℝ) (hα : 0 < α) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ δ₀ > 0, δ₀ < 1 ∧ ∃ C_log > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      2 ≤ 1 / δ ∧
      0 < Real.log (1 / δ) ∧
      0 < δ / (Real.log (1 / δ)) ^ β ∧
      (∀ n : ℝ,
        c₁ * (δ / (Real.log (1 / δ)) ^ β) ^ (-(1 / α)) ≤ n →
        n ≤ c₂ * (δ / (Real.log (1 / δ)) ^ β) ^ (-(1 / α)) →
        2 ≤ n ∧ Real.log n ≤ C_log * Real.log (1 / δ)) := by
  set M := max (2 : ℝ) ((2 / c₁) ^ α)
  have hM_ge2 : 2 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by linarith
  have hlog4_ge1 : (1 : ℝ) ≤ Real.log 4 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]; push_cast; linarith [half_le_log_two]
  set K := max (0 : ℝ) (-β)
  set m : ℕ := Nat.ceil K + 1
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hm_ge : K ≤ (m : ℝ) := by
    have h1 : K ≤ (Nat.ceil K : ℝ) := Nat.le_ceil K
    dsimp [m]; push_cast; linarith
  set B := (2 * (m : ℝ)) ^ m
  have hB_pos : 0 < B := by positivity
  set T := max (4 : ℝ) ((M * B) ^ 2)
  have hT_ge4 : 4 ≤ T := le_max_left _ _
  have hT_pos : 0 < T := by linarith
  set δ₀ := 1 / T
  have hδ₀_pos : 0 < δ₀ := one_div_pos.mpr hT_pos
  have hδ₀_lt1 : δ₀ < 1 := by
    rw [div_lt_one hT_pos]; linarith
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₂
  set C_log := |Real.log c₂| + (1 + |β|) / α + 1
  have hC_log_pos : 0 < C_log := by
    dsimp [C_log]
    have : 0 ≤ (1 + |β|) / α := div_nonneg (by positivity) hα.le
    linarith [abs_nonneg (Real.log c₂)]
  refine ⟨δ₀, hδ₀_pos, hδ₀_lt1, C_log, hC_log_pos, fun δ hδ_pos hδ_le ↦ ?_⟩
  set x := 1 / δ
  have hx_geT : T ≤ x := by
    dsimp [x, δ₀] at hδ_le ⊢
    exact (one_div_le_one_div_of_le hδ_pos hδ_le).trans_eq' (one_div_one_div T)
  have hx_ge4 : 4 ≤ x := hT_ge4.trans hx_geT
  have hx_ge2 : 2 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_ge1 : 1 ≤ Real.log x := hlog4_ge1.trans (Real.log_le_log (by norm_num) hx_ge4)
  have hlogx_pos : 0 < Real.log x := by linarith
  set q := δ / (Real.log x) ^ β
  have hq_pos : 0 < q := div_pos hδ_pos (Real.rpow_pos_of_pos hlogx_pos β)
  have h1q_eq : 1 / q = x * (Real.log x) ^ β := by
    dsimp [q, x]
    field_simp [hδ_pos.ne', (Real.rpow_pos_of_pos hlogx_pos β).ne']
  have hlogx_pow_le : (Real.log x) ^ (-β) ≤ B * Real.sqrt x := by
    have hle_m : (Real.log x) ^ (-β) ≤ (Real.log x) ^ (m : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hlogx_ge1 (le_trans (le_max_right 0 (-β)) hm_ge)
    have h_root_pos : 0 < x ^ (1 / (2 * (m : ℝ))) := Real.rpow_pos_of_pos hx_pos _
    have hlog_root : Real.log (x ^ (1 / (2 * (m : ℝ)))) ≤ x ^ (1 / (2 * (m : ℝ))) :=
      (Real.log_le_sub_one_of_pos h_root_pos).trans (by linarith)
    have hlog_bound : Real.log x ≤ 2 * (m : ℝ) * x ^ (1 / (2 * (m : ℝ))) := by
      rw [Real.log_rpow hx_pos] at hlog_root
      have h2m_pos : 0 < 2 * (m : ℝ) := by positivity
      have := (mul_le_mul_iff_of_pos_left h2m_pos).mpr hlog_root
      calc Real.log x = 2 * (m : ℝ) * (1 / (2 * (m : ℝ)) * Real.log x) := by
              field_simp [h2m_pos.ne']
        _ ≤ 2 * (m : ℝ) * x ^ (1 / (2 * (m : ℝ))) := this
    have hpow_m : (Real.log x) ^ m ≤ (2 * (m : ℝ)) ^ m * (x ^ (1 / (2 * (m : ℝ)))) ^ m :=
      (pow_le_pow_left₀ hlogx_pos.le hlog_bound m).trans_eq (mul_pow _ _ _)
    have hroot_m : (x ^ (1 / (2 * (m : ℝ)))) ^ m = Real.sqrt x := by
      rw [← Real.rpow_natCast _ m, ← Real.rpow_mul hx_pos.le]
      have hexp : 1 / (2 * (m : ℝ)) * (m : ℝ) = 1 / 2 := by field_simp [hm_pos.ne']
      rw [hexp, Real.sqrt_eq_rpow]
    rw [Real.rpow_natCast] at hle_m
    exact hle_m.trans (hpow_m.trans_eq (by rw [hroot_m]))
  have hM_le_1q : M ≤ 1 / q := by
    rw [h1q_eq]
    have hsqrt_ge : M * B ≤ Real.sqrt x := by
      have hMB_nn : 0 ≤ M * B := by positivity
      have hsq : (M * B) ^ 2 ≤ x := (le_max_right 4 ((M * B) ^ 2)).trans hx_geT
      exact (Real.le_sqrt hMB_nn hx_pos.le).mpr hsq
    have hx_ge : M * B * Real.sqrt x ≤ x := by
      calc M * B * Real.sqrt x ≤ Real.sqrt x * Real.sqrt x :=
            mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg x)
        _ = x := Real.mul_self_sqrt hx_pos.le
    have hlog_ge : M * (Real.log x) ^ (-β) ≤ x :=
      (mul_le_mul_of_nonneg_left hlogx_pow_le hM_pos.le).trans
        (by simpa [mul_assoc] using hx_ge)
    have hpos_neg : 0 < (Real.log x) ^ (-β) := Real.rpow_pos_of_pos hlogx_pos _
    calc M = M * (Real.log x) ^ (-β) * (Real.log x) ^ β := by
            rw [mul_assoc, ← Real.rpow_add hlogx_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      _ ≤ x * (Real.log x) ^ β := mul_le_mul_of_nonneg_right hlog_ge (by positivity)
  refine ⟨hx_ge2, hlogx_pos, hq_pos, fun n hn_lo hn_hi ↦ ?_⟩
  have hq_pow_ge : 2 / c₁ ≤ q ^ (-(1 / α)) := by
    have h1 : (2 / c₁) ^ α ≤ 1 / q := (le_max_right 2 ((2 / c₁) ^ α)).trans hM_le_1q
    have h2 := Real.rpow_le_rpow (by positivity) h1 (one_div_nonneg.mpr hα.le)
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hα.ne', Real.rpow_one] at h2
    have h3 : (1 / q) ^ (1 / α) = q ^ (-(1 / α)) := by
      rw [one_div, Real.inv_rpow hq_pos.le, Real.rpow_neg hq_pos.le]
    rwa [h3] at h2
  have hn_ge2 : 2 ≤ n := by
    have h1 : 2 ≤ c₁ * q ^ (-(1 / α)) := by
      calc (2 : ℝ) = c₁ * (2 / c₁) := by field_simp [hc₁.ne']
        _ ≤ c₁ * q ^ (-(1 / α)) := mul_le_mul_of_nonneg_left hq_pow_ge hc₁.le
    exact h1.trans hn_lo
  have hn_pos : 0 < n := by linarith
  have hlogn_le : Real.log n ≤ C_log * Real.log x := by
    have hle1 : Real.log n ≤ Real.log (c₂ * q ^ (-(1 / α))) :=
      Real.log_le_log hn_pos hn_hi
    rw [Real.log_mul hc₂_pos.ne' (Real.rpow_pos_of_pos hq_pos _).ne',
      Real.log_rpow hq_pos] at hle1
    have hlogq : Real.log q = -Real.log x - β * Real.log (Real.log x) := by
      dsimp [q]
      rw [Real.log_div hδ_pos.ne' (Real.rpow_pos_of_pos hlogx_pos β).ne',
        Real.log_rpow hlogx_pos]
      have hlogδ : Real.log δ = -Real.log x := by
        dsimp [x]; rw [one_div, Real.log_inv, neg_neg]
      linarith
    have hloglog_nn : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlogx_ge1
    have hloglog_le : Real.log (Real.log x) ≤ Real.log x :=
      (Real.log_le_sub_one_of_pos hlogx_pos).trans (by linarith)
    have hprod_le : -(1 / α) * Real.log q ≤ (1 + |β|) / α * Real.log x := by
      rw [hlogq]
      have h1 : -(1 / α) * (-Real.log x - β * Real.log (Real.log x)) =
          (Real.log x + β * Real.log (Real.log x)) / α := by ring
      rw [h1, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hα.le
      have habs : β * Real.log (Real.log x) ≤ |β| * Real.log x := by
        calc β * Real.log (Real.log x) ≤ |β| * Real.log (Real.log x) :=
              mul_le_mul_of_nonneg_right (le_abs_self β) hloglog_nn
          _ ≤ |β| * Real.log x := mul_le_mul_of_nonneg_left hloglog_le (abs_nonneg β)
      linarith
    have hc2_le : Real.log c₂ ≤ |Real.log c₂| * Real.log x := by
      calc Real.log c₂ ≤ |Real.log c₂| := le_abs_self _
        _ ≤ |Real.log c₂| * Real.log x := le_mul_of_one_le_right (abs_nonneg _) hlogx_ge1
    calc Real.log n ≤ Real.log c₂ + -(1 / α) * Real.log q := hle1
      _ ≤ |Real.log c₂| * Real.log x + (1 + |β|) / α * Real.log x := add_le_add hc2_le hprod_le
      _ ≤ C_log * Real.log x := by
          dsimp [C_log]; nlinarith
  exact ⟨hn_ge2, hlogn_le⟩

private lemma master_balance_bound_L2 {r₁ r₂ : ℕ} {s μ γ : ℝ} {p : ENNReal}
    {c₁ c₂ β η₁ η₂ θ : ℝ}
    (hr₁ : 1 ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 1 / 2 < μ)
    (hp : 1 ≤ p) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂)
    (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂) (hθ₁ : η₁ ≤ θ) (hθ₂ : β + η₂ ≤ θ)
    (happ : ∃ C₁ > 0, ∀ (n : ℝ), 2 ≤ n → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      ‖mixedDerivL2 r₁ r₂ f - hcTruncL2 r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ≤
        C₁ * mixedSmoothNorm s μ f * n ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2) *
          (Real.log n) ^ η₁)
    (hpert : ∃ C₂ > 0, ∀ (n : ℝ), 2 ≤ n → ∀ (δ : ℝ), 0 ≤ δ →
      ∀ (f : L2Square) (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
      ‖hcTruncL2 r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
          hcTruncL2 r₁ r₂ n γ fδ‖ ≤
        C₂ * δ * n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal + 1 / 2) * (Real.log n) ^ η₂) :
    ∃ δ₀ > 0, δ₀ < 1 ∧ ∃ c > 0, ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ →
      ∀ (n : ℝ),
        c₁ * (δ / (Real.log (1 / δ)) ^ β) ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) ≤ n →
        n ≤ c₂ * (δ / (Real.log (1 / δ)) ^ β) ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) →
        ∀ (f : L2Square), InMixedSmoothBall s μ f →
        ∀ (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
          ‖mixedDerivL2 r₁ r₂ f - hcTruncL2 r₁ r₂ n γ fδ‖ ≤
            c * (δ / (Real.log (1 / δ)) ^ β) ^
              ((μ - 2 * (r₁ : ℝ) + 1 / s - 1 / 2) / (μ - (p⁻¹).toReal + 1 / s)) *
              (Real.log (1 / δ)) ^ θ := by
  have hr₁_cast : (1 : ℝ) ≤ r₁ := by exact_mod_cast hr₁
  have hinv_le : (p⁻¹).toReal ≤ 1 := toReal_inv_le_one_of_one_le hp
  set α := μ - (p⁻¹).toReal + 1 / s
  set A := μ - 2 * (r₁ : ℝ) + 1 / s - 1 / 2
  set B := 2 * (r₁ : ℝ) - (p⁻¹).toReal + 1 / 2
  have hA_pos : 0 < A := by dsimp [A]; linarith
  have hB_pos : 0 < B := by dsimp [B]; linarith
  have hAB : A + B = α := by dsimp [A, B, α]; ring
  have hα_pos : 0 < α := by linarith
  obtain ⟨C₁, hC₁, hbd₁⟩ := happ
  obtain ⟨C₂, hC₂, hbd₂⟩ := hpert
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt1, C_log, hC_log, hthresh⟩ :=
    exists_delta_threshold α β c₁ c₂ hα_pos hc₁ hc₂
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₂
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K₁ := C₁ * c₁ ^ (-A) * C_log ^ η₁ * (max 1 ((Real.log 2) ^ (η₁ - θ)))
  set K₂ := C₂ * c₂ ^ B * C_log ^ η₂ * (max 1 ((Real.log 2) ^ (β + η₂ - θ)))
  refine ⟨δ₀, hδ₀_pos, hδ₀_lt1, K₁ + K₂, by positivity,
    fun δ hδ_pos hδ_le n hn_lo hn_hi f hf fδ hfδ ↦ ?_⟩
  obtain ⟨hx_ge2, hlogx_pos, hq_pos, hn_props⟩ := hthresh δ hδ_pos hδ_le
  obtain ⟨hn_ge2, hlogn_le⟩ := hn_props n hn_lo hn_hi
  obtain ⟨hf_mem, hf_norm⟩ := (inMixedSmoothBall_def s μ f).mp hf
  set L := Real.log (1 / δ)
  set q := δ / L ^ β
  have hL_ge : Real.log 2 ≤ L := Real.log_le_log two_pos hx_ge2
  have hlogn_nn : 0 ≤ Real.log n := (Real.log_pos one_lt_two).le.trans
    (Real.log_le_log two_pos hn_ge2)
  have hL_up : ∀ e : ℝ, e ≤ θ → L ^ e ≤ max 1 ((Real.log 2) ^ (e - θ)) * L ^ θ := by
    intro e he
    have hdiff_np : e - θ ≤ 0 := by linarith
    have h1 : L ^ (e - θ) ≤ (Real.log 2) ^ (e - θ) :=
      Real.rpow_le_rpow_of_nonpos hlog2_pos hL_ge hdiff_np
    have h2 : L ^ (e - θ) ≤ max 1 ((Real.log 2) ^ (e - θ)) := h1.trans (le_max_right _ _)
    calc L ^ e = L ^ (e - θ) * L ^ θ := by
            rw [← Real.rpow_add hlogx_pos, sub_add_cancel]
      _ ≤ max 1 ((Real.log 2) ^ (e - θ)) * L ^ θ :=
            mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hlogx_pos.le θ)
  have hterm₁ :
      ‖mixedDerivL2 r₁ r₂ f - hcTruncL2 r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ≤
        K₁ * q ^ (A / α) * L ^ θ := by
    have h1 := hbd₁ n hn_ge2 f hf_mem
    have hexpA : -μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2 = -A := by dsimp [A]; ring
    rw [hexpA] at h1
    have hn_rpow : n ^ (-A) ≤ c₁ ^ (-A) * q ^ (A / α) := by
      have hpos_lo : 0 < c₁ * q ^ (-(1 / α)) := by positivity
      have hle := Real.rpow_le_rpow_of_nonpos hpos_lo hn_lo (neg_nonpos.mpr hA_pos.le)
      rw [Real.mul_rpow hc₁.le (by positivity), ← Real.rpow_mul hq_pos.le] at hle
      have he : -(1 / α) * (-A) = A / α := by ring
      rwa [he] at hle
    have hlog_η₁ : (Real.log n) ^ η₁ ≤ C_log ^ η₁ * L ^ η₁ := by
      calc (Real.log n) ^ η₁ ≤ (C_log * L) ^ η₁ := Real.rpow_le_rpow hlogn_nn hlogn_le hη₁
        _ = C_log ^ η₁ * L ^ η₁ := Real.mul_rpow hC_log.le hlogx_pos.le
    calc ‖mixedDerivL2 r₁ r₂ f - hcTruncL2 r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖
        ≤ C₁ * mixedSmoothNorm s μ f * n ^ (-A) * (Real.log n) ^ η₁ := h1
      _ ≤ C₁ * 1 * (c₁ ^ (-A) * q ^ (A / α)) * (C_log ^ η₁ * L ^ η₁) := by gcongr
      _ = C₁ * c₁ ^ (-A) * C_log ^ η₁ * q ^ (A / α) * L ^ η₁ := by ring
      _ ≤ C₁ * c₁ ^ (-A) * C_log ^ η₁ * q ^ (A / α) *
            (max 1 ((Real.log 2) ^ (η₁ - θ)) * L ^ θ) :=
            mul_le_mul_of_nonneg_left (hL_up η₁ hθ₁) (by positivity)
      _ = K₁ * q ^ (A / α) * L ^ θ := by dsimp [K₁]; ring
  have hterm₂ :
      ‖hcTruncL2 r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
          hcTruncL2 r₁ r₂ n γ fδ‖ ≤
        K₂ * q ^ (A / α) * L ^ θ := by
    have h2 := hbd₂ n hn_ge2 δ hδ_pos.le f fδ hfδ
    have hn_rpow : n ^ B ≤ c₂ ^ B * q ^ (-(B / α)) := by
      have hn_pos : 0 < n := by linarith
      have hle := Real.rpow_le_rpow hn_pos.le hn_hi hB_pos.le
      rw [Real.mul_rpow hc₂_pos.le (by positivity), ← Real.rpow_mul hq_pos.le] at hle
      have he : -(1 / α) * B = -(B / α) := by ring
      rwa [he] at hle
    have hlog_η₂ : (Real.log n) ^ η₂ ≤ C_log ^ η₂ * L ^ η₂ := by
      calc (Real.log n) ^ η₂ ≤ (C_log * L) ^ η₂ := Real.rpow_le_rpow hlogn_nn hlogn_le hη₂
        _ = C_log ^ η₂ * L ^ η₂ := Real.mul_rpow hC_log.le hlogx_pos.le
    have hδ_eq : δ = q * L ^ β := by
      dsimp [q]; exact (div_mul_cancel₀ δ (Real.rpow_pos_of_pos hlogx_pos β).ne').symm
    have hq_comb : q * q ^ (-(B / α)) = q ^ (A / α) := by
      conv_lhs => lhs; rw [← Real.rpow_one q]
      rw [← Real.rpow_add hq_pos]
      congr 1
      have : 1 + -(B / α) = (α - B) / α := by field_simp [hα_pos.ne']; ring
      have hαB : α - B = A := by linarith [hAB]
      rw [this, hαB]
    have hL_comb : L ^ β * L ^ η₂ = L ^ (β + η₂) := (Real.rpow_add hlogx_pos β η₂).symm
    calc ‖hcTruncL2 r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
            hcTruncL2 r₁ r₂ n γ fδ‖
        ≤ C₂ * δ * n ^ B * (Real.log n) ^ η₂ := h2
      _ ≤ C₂ * δ * (c₂ ^ B * q ^ (-(B / α))) * (C_log ^ η₂ * L ^ η₂) := by gcongr
      _ = C₂ * c₂ ^ B * C_log ^ η₂ * (q * q ^ (-(B / α))) * (L ^ β * L ^ η₂) := by
            conv_lhs => lhs; lhs; rhs; rw [hδ_eq]
            ring
      _ = C₂ * c₂ ^ B * C_log ^ η₂ * q ^ (A / α) * L ^ (β + η₂) := by
            rw [hq_comb, hL_comb]
      _ ≤ C₂ * c₂ ^ B * C_log ^ η₂ * q ^ (A / α) *
            (max 1 ((Real.log 2) ^ (β + η₂ - θ)) * L ^ θ) :=
            mul_le_mul_of_nonneg_left (hL_up (β + η₂) hθ₂) (by positivity)
      _ = K₂ * q ^ (A / α) * L ^ θ := by dsimp [K₂]; ring
  have htri :
      ‖mixedDerivL2 r₁ r₂ f - hcTruncL2 r₁ r₂ n γ fδ‖ ≤
        ‖mixedDerivL2 r₁ r₂ f - hcTruncL2 r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ +
          ‖hcTruncL2 r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
            hcTruncL2 r₁ r₂ n γ fδ‖ := by
    simpa using norm_sub_le_norm_sub_add_norm_sub
      (mixedDerivL2 r₁ r₂ f)
      (hcTruncL2 r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2))
      (hcTruncL2 r₁ r₂ n γ fδ)
  calc ‖mixedDerivL2 r₁ r₂ f - hcTruncL2 r₁ r₂ n γ fδ‖
      ≤ K₁ * q ^ (A / α) * L ^ θ + K₂ * q ^ (A / α) * L ^ θ :=
        htri.trans (add_le_add hterm₁ hterm₂)
    _ = (K₁ + K₂) * q ^ (A / α) * L ^ θ := by ring

private lemma lift_approx_L2_rpow_zero {r₁ r₂ : ℕ} {s μ γ : ℝ}
    (h : ∃ C₁ > 0, ∀ (n : ℝ), 2 ≤ n → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      ‖mixedDerivL2 r₁ r₂ f - hcTruncL2 r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ≤
        C₁ * mixedSmoothNorm s μ f * n ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2)) :
    ∃ C₁ > 0, ∀ (n : ℝ), 2 ≤ n → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      ‖mixedDerivL2 r₁ r₂ f - hcTruncL2 r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ≤
        C₁ * mixedSmoothNorm s μ f * n ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2) *
          (Real.log n) ^ (0 : ℝ) := by
  obtain ⟨C₁, hC₁, hbd⟩ := h
  exact ⟨C₁, hC₁, fun n hn f hf ↦ by simpa [Real.rpow_zero] using hbd n hn f hf⟩

private lemma lift_pert_L2_rpow_zero {r₁ r₂ : ℕ} {γ : ℝ} {p : ENNReal}
    (h : ∃ C₂ > 0, ∀ (n : ℝ), 2 ≤ n → ∀ (δ : ℝ), 0 ≤ δ →
      ∀ (f : L2Square) (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
      ‖hcTruncL2 r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
          hcTruncL2 r₁ r₂ n γ fδ‖ ≤
        C₂ * δ * n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal + 1 / 2)) :
    ∃ C₂ > 0, ∀ (n : ℝ), 2 ≤ n → ∀ (δ : ℝ), 0 ≤ δ →
      ∀ (f : L2Square) (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
      ‖hcTruncL2 r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) -
          hcTruncL2 r₁ r₂ n γ fδ‖ ≤
        C₂ * δ * n ^ (2 * (r₁ : ℝ) - (p⁻¹).toReal + 1 / 2) * (Real.log n) ^ (0 : ℝ) := by
  obtain ⟨C₂, hC₂, hbd⟩ := h
  exact ⟨C₂, hC₂, fun n hn δ hδ f fδ hfδ ↦ by simpa [Real.rpow_zero] using hbd n hn δ hδ f fδ hfδ⟩

/-- **Theorem 2.3, Case I**: Balanced $L_2(Q)$ error bound when $r_1 = r_2 \ge 1$,
$\gamma = 1$, and $n \asymp (\delta / \ln^{1/p - 1/s}(1/\delta))^{-1/(\mu - 1/p + 1/s)}$. -/
theorem theorem_th1_eq {r₁ : ℕ} {s μ c₁ c₂ : ℝ} {p : ENNReal}
    (hs : 1 ≤ s) (hr₁ : 1 ≤ r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 1 / 2 < μ)
    (hp : 1 ≤ p) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ δ₀ > 0, δ₀ < 1 ∧ ∃ c > 0, ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ →
      ∀ (n : ℝ),
        c₁ * (δ / (Real.log (1 / δ)) ^ ((p⁻¹).toReal - 1 / s)) ^
          (-(1 / (μ - (p⁻¹).toReal + 1 / s))) ≤ n →
        n ≤ c₂ * (δ / (Real.log (1 / δ)) ^ ((p⁻¹).toReal - 1 / s)) ^
          (-(1 / (μ - (p⁻¹).toReal + 1 / s))) →
        ∀ (f : L2Square), InMixedSmoothBall s μ f →
        ∀ (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
          ‖mixedDerivL2 r₁ r₁ f - hcTruncL2 r₁ r₁ n 1 fδ‖ ≤
            c * (δ * (Real.log (1 / δ)) ^ (1 / s - (p⁻¹).toReal)) ^
              ((μ - 2 * (r₁ : ℝ) + 1 / s - 1 / 2) / (μ - (p⁻¹).toReal + 1 / s)) *
              (Real.log (1 / δ)) ^ (3 / 2 - 1 / s) := by
  have hs_pos : 0 < s := by linarith
  have h1s : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs_pos.le
  have hinv_le : (p⁻¹).toReal ≤ 1 := toReal_inv_le_one_of_one_le hp
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt1, c, hc_pos, hbd⟩ :=
    master_balance_bound_L2 (r₁ := r₁) (r₂ := r₁) (γ := 1)
      (β := (p⁻¹).toReal - 1 / s) (η₁ := 3 / 2 - 1 / s) (η₂ := 3 / 2 - (p⁻¹).toReal)
      (θ := 3 / 2 - 1 / s)
      hr₁ hμ hp hc₁ hc₂ (by linarith) (by linarith) le_rfl (by linarith)
      (lemma_boundErrHC_eq hs hr₁ hμ)
      (lemma_boundPertHC_eq_one hr₁ hp)
  refine ⟨δ₀, hδ₀_pos, hδ₀_lt1, c, hc_pos, fun δ hδ_pos hδ_le n hn_lo hn_hi f hf fδ hfδ ↦ ?_⟩
  have hlog_pos : 0 < Real.log (1 / δ) := by
    have hgt1 : 1 < 1 / δ := (one_lt_div hδ_pos).mpr (hδ_le.trans_lt hδ₀_lt1)
    exact Real.log_pos hgt1
  have hdiv_eq : δ / (Real.log (1 / δ)) ^ ((p⁻¹).toReal - 1 / s) =
      δ * (Real.log (1 / δ)) ^ (1 / s - (p⁻¹).toReal) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hlog_pos.le]
    congr 2; ring
  rw [← hdiv_eq]
  exact hbd δ hδ_pos hδ_le n hn_lo hn_hi f hf fδ hfδ

/-- **Theorem 2.3, Case II(a)**: Balanced $L_2(Q)$ error bound when
$r_1 > r_2 \ge 1$, $\gamma \in [1, \gamma_{L_2, 1}) \cup (\gamma_{L_2, 1}, \gamma_{L_2, 2}) \cup
(\gamma_{L_2, 2}, \gamma_{L_2, 3})$, and $n \asymp \delta^{-1/(\mu - 1/p + 1/s)}$. -/
theorem theorem_th1_gt_reg {r₁ r₂ : ℕ} {s μ γ c₁ c₂ : ℝ} {p : ENNReal}
    (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂) (hr : r₂ < r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 1 / 2 < μ)
    (hp : 1 ≤ p)
    (hγ : (1 ≤ γ ∧ γ < γL2₁ r₁ r₂ s μ) ∨
      (γL2₁ r₁ r₂ s μ < γ ∧ γ < γL2₂ r₁ r₂ s μ) ∨
      (γL2₂ r₁ r₂ s μ < γ ∧ γ < γL2₃ r₁ r₂ s μ))
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ δ₀ > 0, δ₀ < 1 ∧ ∃ c > 0, ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ →
      ∀ (n : ℝ),
        c₁ * δ ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) ≤ n →
        n ≤ c₂ * δ ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) →
        ∀ (f : L2Square), InMixedSmoothBall s μ f →
        ∀ (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
          ‖mixedDerivL2 r₁ r₂ f - hcTruncL2 r₁ r₂ n γ fδ‖ ≤
            c * δ ^ ((μ - 2 * (r₁ : ℝ) + 1 / s - 1 / 2) / (μ - (p⁻¹).toReal + 1 / s)) := by
  have hr₁ : 1 ≤ r₁ := by omega
  obtain ⟨hc1_gt, h12_lt, _⟩ := gammaCritL2_ordered hr hμ
  have hγ_ge1 : 1 ≤ γ := by
    rcases hγ with h | h | h
    · exact h.1
    · exact (hc1_gt.trans h.1).le
    · exact ((hc1_gt.trans h12_lt).trans h.1).le
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt1, c, hc_pos, hbd⟩ :=
    master_balance_bound_L2 (r₁ := r₁) (r₂ := r₂) (γ := γ)
      (β := 0) (η₁ := 0) (η₂ := 0) (θ := 0)
      hr₁ hμ hp hc₁ hc₂ le_rfl le_rfl le_rfl (by norm_num)
      (lift_approx_L2_rpow_zero (lemma_boundErrHC_gt_reg hs hr₂ hr hμ hγ))
      (lift_pert_L2_rpow_zero (lemma_boundPertHC_gt hr₂ hr hp hγ_ge1))
  refine ⟨δ₀, hδ₀_pos, hδ₀_lt1, c, hc_pos, fun δ hδ_pos hδ_le n hn_lo hn_hi f hf fδ hfδ ↦ ?_⟩
  simpa [Real.rpow_zero, div_one] using
    hbd δ hδ_pos hδ_le n (by simpa [Real.rpow_zero, div_one] using hn_lo)
      (by simpa [Real.rpow_zero, div_one] using hn_hi) f hf fδ hfδ

/-- **Theorem 2.3, Case II(b)**: Balanced $L_2(Q)$ error bound when
$r_1 > r_2 \ge 1$, $\gamma \in \{\gamma_{L_2, 1}, \gamma_{L_2, 3}\}$, and
$n \asymp \delta^{-1/(\mu - 1/p + 1/s)} (\ln(1/\delta))^{1/(2(\mu - 1/p + 1/s))}$. -/
theorem theorem_th1_gt_crit13 {r₁ r₂ : ℕ} {s μ γ c₁ c₂ : ℝ} {p : ENNReal}
    (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂) (hr : r₂ < r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 1 / 2 < μ)
    (hp : 1 ≤ p) (hγ : γ = γL2₁ r₁ r₂ s μ ∨ γ = γL2₃ r₁ r₂ s μ)
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ δ₀ > 0, δ₀ < 1 ∧ ∃ c > 0, ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ →
      ∀ (n : ℝ),
        c₁ * δ ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) *
          (Real.log (1 / δ)) ^ (1 / (2 * (μ - (p⁻¹).toReal + 1 / s))) ≤ n →
        n ≤ c₂ * δ ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) *
          (Real.log (1 / δ)) ^ (1 / (2 * (μ - (p⁻¹).toReal + 1 / s))) →
        ∀ (f : L2Square), InMixedSmoothBall s μ f →
        ∀ (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
          ‖mixedDerivL2 r₁ r₂ f - hcTruncL2 r₁ r₂ n γ fδ‖ ≤
            c * (δ / (Real.log (1 / δ)) ^ (1 / 2 : ℝ)) ^
              ((μ - 2 * (r₁ : ℝ) + 1 / s - 1 / 2) / (μ - (p⁻¹).toReal + 1 / s)) *
              (Real.log (1 / δ)) ^ (1 / 2 : ℝ) := by
  have hr₁ : 1 ≤ r₁ := by omega
  obtain ⟨hc1_gt, h12_lt, h23_lt⟩ := gammaCritL2_ordered hr hμ
  have hγ_ge1 : 1 ≤ γ := by
    rcases hγ with rfl | rfl
    · exact hc1_gt.le
    · exact ((hc1_gt.trans h12_lt).trans h23_lt).le
  have happ_raw : ∃ C₁ > 0, ∀ (n : ℝ), 2 ≤ n → ∀ f : L2Square, MemMixedSmoothSpace s μ f →
      ‖mixedDerivL2 r₁ r₂ f - hcTruncL2 r₁ r₂ n γ (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2)‖ ≤
        C₁ * mixedSmoothNorm s μ f * n ^ (-μ + 2 * (r₁ : ℝ) - 1 / s + 1 / 2) *
          (Real.log n) ^ (1 / 2 : ℝ) := by
    rcases hγ with rfl | rfl
    · exact lemma_boundErrHC_gt_crit1 hs hr₂ hr hμ
    · exact lemma_boundErrHC_gt_crit3 hs hr₂ hr hμ
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt1, c, hc_pos, hbd⟩ :=
    master_balance_bound_L2 (r₁ := r₁) (r₂ := r₂) (γ := γ)
      (β := 1 / 2) (η₁ := 1 / 2) (η₂ := 0) (θ := 1 / 2)
      hr₁ hμ hp hc₁ hc₂ (by norm_num) le_rfl le_rfl (by norm_num)
      happ_raw
      (lift_pert_L2_rpow_zero (lemma_boundPertHC_gt hr₂ hr hp hγ_ge1))
  refine ⟨δ₀, hδ₀_pos, hδ₀_lt1, c, hc_pos, fun δ hδ_pos hδ_le n hn_lo hn_hi f hf fδ hfδ ↦ ?_⟩
  have hlog_pos : 0 < Real.log (1 / δ) := by
    have hgt1 : 1 < 1 / δ := (one_lt_div hδ_pos).mpr (hδ_le.trans_lt hδ₀_lt1)
    exact Real.log_pos hgt1
  have hrew :
      (δ / (Real.log (1 / δ)) ^ (1 / 2 : ℝ)) ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) =
        δ ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) *
          (Real.log (1 / δ)) ^ (1 / (2 * (μ - (p⁻¹).toReal + 1 / s))) := by
    rw [Real.div_rpow hδ_pos.le (by positivity), div_eq_mul_inv,
      ← Real.rpow_neg (by positivity), ← Real.rpow_mul hlog_pos.le]
    congr 2; field_simp
  have hn_lo' :
      c₁ * (δ / (Real.log (1 / δ)) ^ (1 / 2 : ℝ)) ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) ≤ n := by
    rw [hrew, ← mul_assoc]; exact hn_lo
  have hn_hi' :
      n ≤ c₂ * (δ / (Real.log (1 / δ)) ^ (1 / 2 : ℝ)) ^ (-(1 / (μ - (p⁻¹).toReal + 1 / s))) := by
    rw [hrew, ← mul_assoc]; exact hn_hi
  exact hbd δ hδ_pos hδ_le n hn_lo' hn_hi' f hf fδ hfδ

/-- **Theorem 2.3, Case II(c)**: Balanced $L_2(Q)$ error bound when
$r_1 > r_2 \ge 1$, $\gamma = \gamma_{L_2, 2}$, and
$n \asymp (\delta / \ln^{1 - 1/s}(1/\delta))^{-1/(\mu - 1/p + 1/s)}$. -/
theorem theorem_th1_gt_crit2 {r₁ r₂ : ℕ} {s μ c₁ c₂ : ℝ} {p : ENNReal}
    (hs : 1 ≤ s) (hr₂ : 1 ≤ r₂) (hr : r₂ < r₁) (hμ : 2 * (r₁ : ℝ) - 1 / s + 1 / 2 < μ)
    (hp : 1 ≤ p) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ δ₀ > 0, δ₀ < 1 ∧ ∃ c > 0, ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ →
      ∀ (n : ℝ),
        c₁ * (δ / (Real.log (1 / δ)) ^ (1 - 1 / s)) ^
          (-(1 / (μ - (p⁻¹).toReal + 1 / s))) ≤ n →
        n ≤ c₂ * (δ / (Real.log (1 / δ)) ^ (1 - 1 / s)) ^
          (-(1 / (μ - (p⁻¹).toReal + 1 / s))) →
        ∀ (f : L2Square), InMixedSmoothBall s μ f →
        ∀ (fδ : ℕ × ℕ → ℝ), IsPerturbedData p δ f fδ →
          ‖mixedDerivL2 r₁ r₂ f - hcTruncL2 r₁ r₂ n (γL2₂ r₁ r₂ s μ) fδ‖ ≤
            c * (δ / (Real.log (1 / δ)) ^ (1 - 1 / s)) ^
              ((μ - 2 * (r₁ : ℝ) + 1 / s - 1 / 2) / (μ - (p⁻¹).toReal + 1 / s)) *
              (Real.log (1 / δ)) ^ (1 - 1 / s) := by
  have hr₁ : 1 ≤ r₁ := by omega
  have hs_pos : 0 < s := by linarith
  have h1s : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs_pos.le
  obtain ⟨hc1_gt, h12_lt, _⟩ := gammaCritL2_ordered hr hμ
  have hγ_ge1 : 1 ≤ γL2₂ r₁ r₂ s μ := (hc1_gt.trans h12_lt).le
  exact master_balance_bound_L2 (r₁ := r₁) (r₂ := r₂) (γ := γL2₂ r₁ r₂ s μ)
    (β := 1 - 1 / s) (η₁ := 1 - 1 / s) (η₂ := 0) (θ := 1 - 1 / s)
    hr₁ hμ hp hc₁ hc₂ (by linarith) le_rfl le_rfl (by linarith)
    (lemma_boundErrHC_gt_crit2 hs hr₂ hr hμ)
    (lift_pert_L2_rpow_zero (lemma_boundPertHC_gt hr₂ hr hp hγ_ge1))

/-! ### 4. Galerkin Information Upper-Bound Bridge in $L_2(Q)$ -/

/-- Upper bound for the worst-case $L_2(Q)$ algorithm error `algorithmErrorL2` of the
hyperbolic-cross truncation algorithm `truncAlgL2` deduced from a uniform error bound `E` for
`hcTruncL2`. -/
theorem hcTruncL2_algorithmError_le {r₁ r₂ : ℕ} {s μ : ℝ} {p : ENNReal} {δ n γ E : ℝ}
    (h : ∀ f : L2Square, InMixedSmoothBall s μ f →
      ∀ fδ : ℕ × ℕ → ℝ, IsPerturbedData p δ f fδ →
        ‖mixedDerivL2 r₁ r₂ f - hcTruncL2 r₁ r₂ n γ fδ‖ ≤ E) :
    algorithmErrorL2 r₁ r₂ s μ p δ (Real.hyperbolicCross r₁ r₂ n γ)
      (truncAlgL2 r₁ r₂ (Real.hyperbolicCross r₁ r₂ n γ)) ≤ ENNReal.ofReal E := by
  refine algorithmErrorL2_le_of_forall fun f hf fδ hfδ ↦ ?_
  rw [truncAlgL2_infoVec, ← hcTruncL2_def]
  exact h f hf fδ hfδ

/-- Upper-bound bridge from a uniform `hcTruncL2` error estimate `E` and cardinality bound
`card(Γ_{n, γ}) ≤ N` to the minimal Galerkin radius `minimalGalerkinRadiusL2`. -/
theorem minimalGalerkinRadiusL2_le_of_hcTruncL2 {r₁ r₂ N : ℕ} {s μ : ℝ} {p : ENNReal}
    {δ n γ E : ℝ}
    (hcard : (Real.hyperbolicCross r₁ r₂ n γ).card ≤ N)
    (h : ∀ f : L2Square, InMixedSmoothBall s μ f →
      ∀ fδ : ℕ × ℕ → ℝ, IsPerturbedData p δ f fδ →
        ‖mixedDerivL2 r₁ r₂ f - hcTruncL2 r₁ r₂ n γ fδ‖ ≤ E) :
    minimalGalerkinRadiusL2 r₁ r₂ N s μ p δ ≤ ENNReal.ofReal E :=
  (minimalGalerkinRadiusL2_le_algorithmErrorL2
    (isAdmissibleDomain_hyperbolicCross r₁ r₂ n γ) hcard
    (truncAlgL2 r₁ r₂ (Real.hyperbolicCross r₁ r₂ n γ))).trans
    (hcTruncL2_algorithmError_le h)

end Papers.arxiv_2309_09710
