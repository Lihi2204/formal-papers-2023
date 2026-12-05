/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murray Child, Martin Widmer, "On Mahler's
   inequality and small integral generators of totally complex number fields", arXiv:2308.05188,
   https://arxiv.org/abs/2308.05188, DOI: https://doi.org/10.4064/aa230601-18-9. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_05188.PointConfiguration

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Sharpness of the Exponent $2d - 3$ for Euclidean Point Configurations

This module formalizes the sharpness part of Theorem `thm:mainresultforvecs` in Section 2 of
Murray Child and Martin Widmer, *On Mahler's inequality and small integral generators of totally
complex number fields* (`arXiv:2308.05188`, `main.tex`).

We establish sharpness of the exponent $2d - 3$:
* `EuclideanConfig.exponent_two_mul_sub_three_sharp_on_sphere`: for $k \ge 2$, $d \ge 2$, and
  $r \ge 1$, following line 628 of `main.tex` directly by placing $d - 2$ distinct points on the
  $(k - 1)$-sphere `Metric.sphere 0 r` via rational stereographic parametrization and taking an
  antipodal pair $\pm T e_0$ of arbitrarily large norm.
* `EuclideanConfig.exponent_two_mul_sub_three_sharp`: for all $k \ge 1$, $d \ge 2$, and $r \ge 1$,
  placing $d - 2$ distinct points inside `Metric.closedBall 0 r`.
* `EuclideanConfig.not_exists_injective_fin_sub_two_sphere_dim_one`: verification that when
  $k = 1$ and $d \ge 5$, the $0$-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) r` has at
  most $2$ points, so $d - 2$ distinct points cannot lie on the sphere itself.

## Main declarations

* `Papers.arxiv_2308_05188.EuclideanConfig.exponent_two_mul_sub_three_sharp_on_sphere`
* `Papers.arxiv_2308_05188.EuclideanConfig.exponent_two_mul_sub_three_sharp`
* `Papers.arxiv_2308_05188.EuclideanConfig.not_exists_injective_fin_sub_two_sphere_dim_one`

## Source correspondence

* `main.tex`, Section 2, Theorem,
  sharpness claim and proof at line 628:
  `Papers.arxiv_2308_05188.EuclideanConfig.exponent_two_mul_sub_three_sharp_on_sphere`,
  `Papers.arxiv_2308_05188.EuclideanConfig.exponent_two_mul_sub_three_sharp`.

## Formalization Notes

None (in `main.tex` line 628, the proof places $d - 2$ distinct points on the $(k - 1)$-sphere of
radius $r$, which holds literally for $k \ge 2$ in `exponent_two_mul_sub_three_sharp_on_sphere`,
while for $k = 1$ placing the $d - 2$ points in `Metric.closedBall 0 r` yields sharpness for all
$k \ge 1$ in `exponent_two_mul_sub_three_sharp`).
-/

public section

namespace Papers.arxiv_2308_05188

namespace EuclideanConfig

/-- Sharpness of the exponent `2 * d - 3` in Theorem `thm:mainresultforvecs` for all `k ≥ 1`,
`d ≥ 2`, and `r ≥ 1`: no inequality of the form `C * M(α) ^ β ≥ |Δ_α|` can hold for all
even-paired configurations with `β < 2 * d - 3`. -/
theorem exponent_two_mul_sub_three_sharp {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d)
    {r : ℝ} (hr : 1 ≤ r) (C β : ℝ) (hβ : β < 2 * (d : ℝ) - 3) :
    ∃ (α : Fin d → EuclideanSpace ℝ (Fin k)) (p : ℕ)
      (ePair : Fin p × Fin 2 ≃ {i : Fin d // r < ‖α i‖}),
      (∀ i, ‖α (ePair (i, 0)).1‖ = ‖α (ePair (i, 1)).1‖) ∧
        C * mahlerMeasure α ^ β < discrAbs α := by
  let e₀ : EuclideanSpace ℝ (Fin k) :=
    WithLp.toLp 2 (fun i : Fin k ↦ if (i : ℕ) = 0 then (1 : ℝ) else 0)
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin k, ‖e₀.ofLp i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single ⟨0, hk⟩]
      · simp [e₀]
      · intro i _ hi
        have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
        simp [e₀, hi0]
      · simp
    rw [hsum, Real.sqrt_one]
  let w : Fin (d - 2) → EuclideanSpace ℝ (Fin k) :=
    fun j ↦ ((j : ℝ) / max 1 (d - 2 : ℝ)) • e₀
  have hden_pos : (0 : ℝ) < max 1 (d - 2 : ℝ) := by positivity
  have hw_norm_lt1 : ∀ j : Fin (d - 2), ‖w j‖ ≤ 1 := fun j ↦ by
    rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_le_one hden_pos]
    have hj : (j : ℝ) < (d - 2 : ℝ) := by
      have hcast : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
        rw [Nat.cast_sub hd]; norm_num
      have hj' : ((j : ℕ) : ℝ) < ((d - 2 : ℕ) : ℝ) := Nat.cast_lt.mpr j.isLt
      linarith
    exact hj.le.trans (le_max_right 1 _)
  have hw_norm : ∀ j : Fin (d - 2), ‖w j‖ ≤ r := fun j ↦ (hw_norm_lt1 j).trans hr
  have hw_inj : Function.Injective w := fun j₁ j₂ h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v.ofLp ⟨0, hk⟩) h
    simp only [w, PiLp.smul_apply, smul_eq_mul, e₀, ↓reduceIte, mul_one] at h1
    have h2 : (j₁ : ℝ) = (j₂ : ℝ) := (div_left_inj₀ hden_pos.ne').mp h1
    exact Fin.ext (Nat.cast_injective h2)
  have hdiscr_w_pos : 0 < discrAbs w := by
    rw [discrAbs_def]
    refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_
    have hne : w i ≠ w j := fun h ↦ (Finset.mem_Ioi.mp hj).ne (hw_inj h)
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  let c0 : ℝ := 4 * (1 / 2 : ℝ) ^ (4 * (d - 2)) * discrAbs w
  have hc0_pos : 0 < c0 := by positivity
  have hlim : Filter.Tendsto (fun T : ℝ ↦ (T ^ 2) ^ ((2 * (d : ℝ) - 3) - β))
      Filter.atTop Filter.atTop := by
    have hpos : 0 < 2 * ((2 * (d : ℝ) - 3) - β) := by linarith
    refine (tendsto_rpow_atTop hpos).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
    rw [Real.rpow_mul hT, Real.rpow_two]
  obtain ⟨T, hT_alg, hT_lb⟩ :=
    ((Filter.tendsto_atTop.mp hlim (C / c0 + 1)).and
      (Filter.eventually_ge_atTop (2 * r + 1))).exists
  have ht2 : C / c0 < (T ^ 2) ^ ((2 * (d : ℝ) - 3) - β) := by linarith
  have ec : Fin 2 ⊕ Fin (d - 2) ≃ Fin d :=
    finSumFinEquiv.trans (finCongr (by omega))
  let α₀ : Fin 2 ⊕ Fin (d - 2) → EuclideanSpace ℝ (Fin k) := fun x ↦ match x with
    | Sum.inl 0 => T • e₀
    | Sum.inl 1 => (-T) • e₀
    | Sum.inr j => w j
  let α : Fin d → EuclideanSpace ℝ (Fin k) := α₀ ∘ ec.symm
  have hT_pos : 0 < T := by linarith
  have hT_gt_r : r < T := by linarith
  have hnorm0 : ‖α (ec (Sum.inl 0))‖ = T := by
    simp [α, α₀, norm_smul, he₀_norm, abs_of_pos hT_pos]
  have hnorm1 : ‖α (ec (Sum.inl 1))‖ = T := by
    simp [α, α₀, norm_smul, he₀_norm, abs_of_pos hT_pos]
  have hnorm_inr : ∀ j, ‖α (ec (Sum.inr j))‖ ≤ r := fun j ↦ by
    simpa [α, α₀] using hw_norm j
  have h_iff : ∀ i : Fin d, r < ‖α i‖ ↔ i = ec (Sum.inl 0) ∨ i = ec (Sum.inl 1) := by
    intro i
    rcases h_eq : ec.symm i with t₀ | j
    · have hi : i = ec (Sum.inl t₀) := ec.symm_apply_eq.mp h_eq
      fin_cases t₀
      · simp [hi, hnorm0, hT_gt_r]
      · simp [hi, hnorm1, hT_gt_r]
    · have hi : i = ec (Sum.inr j) := ec.symm_apply_eq.mp h_eq
      simp [hi, not_lt_of_ge (hnorm_inr j)]
  let ePair : Fin 1 × Fin 2 ≃ {i : Fin d // r < ‖α i‖} :=
    { toFun := fun ⟨_, b⟩ ↦ ⟨ec (Sum.inl b), (h_iff _).mpr (by fin_cases b <;> simp)⟩
      invFun := fun ⟨i, _⟩ ↦ if i = ec (Sum.inl 0) then (0, 0) else (0, 1)
      left_inv := fun ⟨a, b⟩ ↦ by fin_cases a; fin_cases b <;> simp
      right_inv := fun ⟨i, hi⟩ ↦ by
        rcases (h_iff i).mp hi with rfl | rfl <;> simp }
  have hePair_norm : ∀ i, ‖α (ePair (i, 0)).1‖ = ‖α (ePair (i, 1)).1‖ := fun _ ↦ by
    simp [ePair, hnorm0, hnorm1]
  have hmahl : mahlerMeasure α = T ^ 2 := by
    have hcomp : mahlerMeasure α = ∏ x : Fin 2 ⊕ Fin (d - 2), max 1 ‖α₀ x‖ := by
      rw [mahlerMeasure_def]
      exact Equiv.prod_comp ec.symm fun x ↦ max 1 ‖α₀ x‖
    rw [hcomp, Fintype.prod_sum_type, Fin.prod_univ_two]
    have h1 : max 1 ‖α₀ (Sum.inl 0)‖ = T := by
      have : ‖α₀ (Sum.inl 0)‖ = T := by simpa [α, α₀] using hnorm0
      rw [this, max_eq_right (by linarith)]
    have h2 : max 1 ‖α₀ (Sum.inl 1)‖ = T := by
      have : ‖α₀ (Sum.inl 1)‖ = T := by simpa [α, α₀] using hnorm1
      rw [this, max_eq_right (by linarith)]
    have htail : ∏ j : Fin (d - 2), max 1 ‖α₀ (Sum.inr j)‖ = 1 :=
      Finset.prod_eq_one fun j _ ↦ max_eq_left (hw_norm_lt1 j)
    rw [h1, h2, htail, mul_one, sq]
  have hdiscr_cat : discrAbs α = discrAbs (Fin.cons (T • e₀) (Fin.cons ((-T) • e₀) w)) := by
    let eCat : Fin (2 + (d - 2)) ≃ Fin 2 ⊕ Fin (d - 2) := finSumFinEquiv.symm
    let eFin : Fin d ≃ Fin ((d - 2) + 1 + 1) :=
      (ec.symm.trans eCat.symm).trans (finCongr (by omega))
    have hα_cat : α = (Fin.cons (T • e₀) (Fin.cons ((-T) • e₀) w)) ∘ eFin := by
      funext i
      rcases h_eq : ec.symm i with t₀ | j
      · fin_cases t₀
        · have he0 : eFin i = 0 := Fin.ext (by simp [eFin, eCat, h_eq])
          simp [α, α₀, he0, h_eq]
        · have he1 : eFin i = Fin.succ 0 := Fin.ext (by simp [eFin, eCat, h_eq])
          simp [α, α₀, he1, h_eq]
      · have hej : eFin i = j.succ.succ := Fin.ext (by simp [eFin, eCat, h_eq])
        simp [α, α₀, hej, h_eq]
    rw [hα_cat]
    exact discrAbs_comp_finEquiv _ eFin
  have hdiscr_lb : c0 * (T ^ 2) ^ (2 * d - 3) ≤ discrAbs α := by
    rw [hdiscr_cat, discrAbs_cons, discrAbs_cons, Fin.prod_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    have hpair_dist : 4 * T ^ 2 ≤ ‖T • e₀ - (-T) • e₀‖ ^ 2 := by
      rw [← sub_smul, sub_neg_eq_add, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      nlinarith
    have hcross_dist : ∀ j : Fin (d - 2),
        ((1 / 2 : ℝ) * T) ^ 2 ≤ ‖T • e₀ - w j‖ ^ 2 ∧
          ((1 / 2 : ℝ) * T) ^ 2 ≤ ‖(-T) • e₀ - w j‖ ^ 2 := fun j ↦ by
      have h1 : (1 / 2 : ℝ) * T ≤ ‖T • e₀ - w j‖ := by
        have htri : ‖T • e₀‖ - ‖w j‖ ≤ ‖T • e₀ - w j‖ := norm_sub_norm_le _ _
        have hnT : ‖T • e₀‖ = T := by
          rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_pos hT_pos]
        linarith [hw_norm j]
      have h2 : (1 / 2 : ℝ) * T ≤ ‖(-T) • e₀ - w j‖ := by
        have htri : ‖(-T) • e₀‖ - ‖w j‖ ≤ ‖(-T) • e₀ - w j‖ := norm_sub_norm_le _ _
        have hnT : ‖(-T) • e₀‖ = T := by
          rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hT_pos]
        linarith [hw_norm j]
      exact ⟨by nlinarith [norm_nonneg (T • e₀ - w j)],
        by nlinarith [norm_nonneg ((-T) • e₀ - w j)]⟩
    have hprod1 : (((1 / 2 : ℝ) * T) ^ 2) ^ (d - 2) ≤ ∏ j : Fin (d - 2), ‖T • e₀ - w j‖ ^ 2 := by
      calc (((1 / 2 : ℝ) * T) ^ 2) ^ (d - 2)
          = ∏ _j : Fin (d - 2), ((1 / 2 : ℝ) * T) ^ 2 := by simp
        _ ≤ ∏ j : Fin (d - 2), ‖T • e₀ - w j‖ ^ 2 :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ (hcross_dist j).1
    have hprod2 : (((1 / 2 : ℝ) * T) ^ 2) ^ (d - 2) ≤
        ∏ j : Fin (d - 2), ‖(-T) • e₀ - w j‖ ^ 2 := by
      calc (((1 / 2 : ℝ) * T) ^ 2) ^ (d - 2)
          = ∏ _j : Fin (d - 2), ((1 / 2 : ℝ) * T) ^ 2 := by simp
        _ ≤ ∏ j : Fin (d - 2), ‖(-T) • e₀ - w j‖ ^ 2 :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ (hcross_dist j).2
    have hpow_T : (T ^ 2) * (((T ^ 2) ^ (d - 2)) * ((T ^ 2) ^ (d - 2))) =
        (T ^ 2) ^ (2 * d - 3) := by
      rw [← pow_add, ← pow_succ']
      congr 1; omega
    have hpow_half : (((1 / 2 : ℝ) ^ 2) ^ (d - 2)) * (((1 / 2 : ℝ) ^ 2) ^ (d - 2)) =
        (1 / 2 : ℝ) ^ (4 * (d - 2)) := by
      rw [← pow_mul, ← pow_add]
      congr 1; omega
    calc c0 * (T ^ 2) ^ (2 * d - 3)
        = 4 * (((1 / 2 : ℝ) ^ 2) ^ (d - 2) * ((1 / 2 : ℝ) ^ 2) ^ (d - 2)) *
            discrAbs w * (T ^ 2 * ((T ^ 2) ^ (d - 2) * (T ^ 2) ^ (d - 2))) := by
          rw [hpow_T, hpow_half]
      _ = (4 * T ^ 2) * (((1 / 2 : ℝ) * T) ^ 2) ^ (d - 2) *
            ((((1 / 2 : ℝ) * T) ^ 2) ^ (d - 2) * discrAbs w) := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ ‖T • e₀ - (-T) • e₀‖ ^ 2 * (∏ j : Fin (d - 2), ‖T • e₀ - w j‖ ^ 2) *
            ((∏ j : Fin (d - 2), ‖(-T) • e₀ - w j‖ ^ 2) * discrAbs w) := by
          gcongr
  refine ⟨α, 1, ePair, hePair_norm, ?_⟩
  rw [hmahl]
  have hT2_pos : 0 < T ^ 2 := by positivity
  have hlt : C * (T ^ 2) ^ β < c0 * (T ^ 2) ^ (2 * d - 3) := by
    have hmul : C / c0 < (T ^ 2) ^ ((2 * (d : ℝ) - 3) - β) := ht2
    rw [div_lt_iff₀ hc0_pos] at hmul
    have hrpow : (T ^ 2) ^ ((2 * (d : ℝ) - 3) - β) * (T ^ 2) ^ β = (T ^ 2) ^ (2 * d - 3 : ℕ) := by
      have hexp : ((2 * d - 3 : ℕ) : ℝ) = 2 * (d : ℝ) - 3 := by
        rw [Nat.cast_sub (by omega : 3 ≤ 2 * d)]
        push_cast
        ring
      rw [← Real.rpow_add hT2_pos, sub_add_cancel, ← hexp, Real.rpow_natCast]
    calc C * (T ^ 2) ^ β
        < ((T ^ 2) ^ ((2 * (d : ℝ) - 3) - β) * c0) * (T ^ 2) ^ β :=
          mul_lt_mul_of_pos_right hmul (Real.rpow_pos_of_pos hT2_pos β)
      _ = c0 * ((T ^ 2) ^ ((2 * (d : ℝ) - 3) - β) * (T ^ 2) ^ β) := by ring
      _ = c0 * (T ^ 2) ^ (2 * d - 3) := by rw [hrpow]
  exact hlt.trans_le hdiscr_lb

/-- Literal sphere construction for sharpness in dimension `k ≥ 2` (`main.tex` line 628): there
exist `d - 2` distinct points on `Metric.sphere 0 r` together with an antipodal pair `±T e₀`
witnessing `C * M(α) ^ β < |Δ_α|` whenever `β < 2 * d - 3`. -/
theorem exponent_two_mul_sub_three_sharp_on_sphere {k d : ℕ} (hk : 2 ≤ k) (hd : 2 ≤ d)
    {r : ℝ} (hr : 1 ≤ r) (C β : ℝ) (hβ : β < 2 * (d : ℝ) - 3) :
    ∃ (w : Fin (d - 2) → EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin k)),
      Function.Injective w ∧
      (∀ j, w j ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) r) ∧
      r < ‖x‖ ∧
      C * mahlerMeasure (Fin.cons x (Fin.cons (-x) w)) ^ β <
        discrAbs (Fin.cons x (Fin.cons (-x) w)) ∧
      mahlerMeasure (Fin.cons x (Fin.cons (-x) w)) = ‖x‖ ^ 2 * r ^ (d - 2) := by
  have hk1 : 1 ≤ k := by omega
  let e₀ : EuclideanSpace ℝ (Fin k) :=
    WithLp.toLp 2 (fun i : Fin k ↦ if (i : ℕ) = 0 then (1 : ℝ) else 0)
  let e₁ : EuclideanSpace ℝ (Fin k) :=
    WithLp.toLp 2 (fun i : Fin k ↦ if (i : ℕ) = 1 then (1 : ℝ) else 0)
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin k, ‖e₀.ofLp i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single ⟨0, hk1⟩]
      · simp [e₀]
      · intro i _ hi
        have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
        simp [e₀, hi0]
      · simp
    rw [hsum, Real.sqrt_one]
  let w : Fin (d - 2) → EuclideanSpace ℝ (Fin k) := fun j ↦
    let t : ℝ := (j : ℝ)
    (r * ((1 - t ^ 2) / (1 + t ^ 2))) • e₀ + (r * (2 * t / (1 + t ^ 2))) • e₁
  have hw_sphere : ∀ j : Fin (d - 2), ‖w j‖ = r := fun j ↦ by
    let t : ℝ := (j : ℝ)
    have hden : 0 < 1 + t ^ 2 := by positivity
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin k, ‖(w j).ofLp i‖ ^ 2 = r ^ 2 := by
      have hne01 : (⟨0, hk1⟩ : Fin k) ≠ ⟨1, hk⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hk1⟩ : Fin k)),
        ← Finset.add_sum_erase _ _
          (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ (⟨1, hk⟩ : Fin k)⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase ⟨0, hk1⟩).erase ⟨1, hk⟩, ‖(w j).ofLp i‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi1 : (i : ℕ) ≠ 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have hi0 : (i : ℕ) ≠ 0 := fun h ↦
          (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
        simp [w, e₀, e₁, hi0, hi1]
      rw [hrest, add_zero]
      simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₀, e₁, ↓reduceIte,
        Nat.zero_ne_one, Nat.one_ne_zero, mul_one, mul_zero, add_zero, zero_add,
        Real.norm_eq_abs, sq_abs]
      field_simp [hden.ne']
      ring
    rw [hsum, Real.sqrt_sq (by linarith)]
  have hw_inj : Function.Injective w := fun j₁ j₂ h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v.ofLp ⟨0, hk1⟩) h
    simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₀, e₁, ↓reduceIte,
      Nat.zero_ne_one, mul_one, mul_zero, add_zero] at h1
    have hr_ne : r ≠ 0 := by linarith
    have hfrac := mul_left_cancel₀ hr_ne h1
    have hd1 : (0 : ℝ) < 1 + (j₁ : ℝ) ^ 2 := by positivity
    have hd2 : (0 : ℝ) < 1 + (j₂ : ℝ) ^ 2 := by positivity
    rw [div_eq_div_iff hd1.ne' hd2.ne'] at hfrac
    have hsq : (j₁ : ℝ) ^ 2 = (j₂ : ℝ) ^ 2 := by linear_combination -hfrac / 2
    have hnn1 : (0 : ℝ) ≤ (j₁ : ℝ) := Nat.cast_nonneg _
    have hnn2 : (0 : ℝ) ≤ (j₂ : ℝ) := Nat.cast_nonneg _
    have hj_eq : (j₁ : ℝ) = (j₂ : ℝ) := (sq_eq_sq₀ hnn1 hnn2).mp hsq
    exact Fin.ext (Nat.cast_injective hj_eq)
  have hdiscr_w_pos : 0 < discrAbs w := by
    rw [discrAbs_def]
    refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_
    have hne : w i ≠ w j := fun h ↦ (Finset.mem_Ioi.mp hj).ne (hw_inj h)
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  let c0 : ℝ := 4 * (1 / 2 : ℝ) ^ (4 * (d - 2)) * discrAbs w
  have hc0_pos : 0 < c0 := by positivity
  let C' : ℝ := |C| * (r ^ (d - 2)) ^ β
  have hlim : Filter.Tendsto (fun T : ℝ ↦ (T ^ 2) ^ ((2 * (d : ℝ) - 3) - β))
      Filter.atTop Filter.atTop := by
    have hpos : 0 < 2 * ((2 * (d : ℝ) - 3) - β) := by linarith
    refine (tendsto_rpow_atTop hpos).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
    rw [Real.rpow_mul hT, Real.rpow_two]
  obtain ⟨T, hT_alg, hT_lb⟩ :=
    ((Filter.tendsto_atTop.mp hlim (C' / c0 + 1)).and
      (Filter.eventually_ge_atTop (2 * r + 1))).exists
  have hT_pos : 0 < T := by linarith
  let x : EuclideanSpace ℝ (Fin k) := T • e₀
  have hx_norm : ‖x‖ = T := by
    simp [x, norm_smul, he₀_norm, abs_of_pos hT_pos]
  have hmahl : mahlerMeasure (Fin.cons x (Fin.cons (-x) w)) = T ^ 2 * r ^ (d - 2) := by
    rw [mahlerMeasure_def, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, norm_neg, hx_norm]
    have hT1 : max 1 T = T := max_eq_right (by linarith)
    have htail : ∏ j : Fin (d - 2), max 1 ‖w j‖ = r ^ (d - 2) := by
      calc ∏ j : Fin (d - 2), max 1 ‖w j‖
          = ∏ _j : Fin (d - 2), r := Finset.prod_congr rfl fun j _ ↦ by
            rw [hw_sphere j, max_eq_right hr]
        _ = r ^ (d - 2) := by simp
    rw [hT1, htail, sq, mul_assoc]
  have hdiscr_lb : c0 * (T ^ 2) ^ (2 * d - 3) ≤ discrAbs (Fin.cons x (Fin.cons (-x) w)) := by
    rw [discrAbs_cons, discrAbs_cons, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hpair_dist : 4 * T ^ 2 ≤ ‖x - -x‖ ^ 2 := by
      have h2x : x - -x = (2 * T) • e₀ := by simp [x]; module
      rw [h2x, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
      ring_nf; rfl
    have hcross_dist : ∀ j : Fin (d - 2),
        ((1 / 2 : ℝ) * T) ^ 2 ≤ ‖x - w j‖ ^ 2 ∧
          ((1 / 2 : ℝ) * T) ^ 2 ≤ ‖-x - w j‖ ^ 2 := fun j ↦ by
      have h1 : (1 / 2 : ℝ) * T ≤ ‖x - w j‖ := by
        have htri : ‖x‖ - ‖w j‖ ≤ ‖x - w j‖ := norm_sub_norm_le _ _
        linarith [hx_norm, hw_sphere j]
      have h2 : (1 / 2 : ℝ) * T ≤ ‖-x - w j‖ := by
        have htri : ‖-x‖ - ‖w j‖ ≤ ‖-x - w j‖ := norm_sub_norm_le _ _
        have hnx : ‖-x‖ = T := by rw [norm_neg, hx_norm]
        linarith [hw_sphere j]
      exact ⟨by nlinarith [norm_nonneg (x - w j)], by nlinarith [norm_nonneg (-x - w j)]⟩
    have hprod1 : (((1 / 2 : ℝ) * T) ^ 2) ^ (d - 2) ≤ ∏ j : Fin (d - 2), ‖x - w j‖ ^ 2 := by
      calc (((1 / 2 : ℝ) * T) ^ 2) ^ (d - 2)
          = ∏ _j : Fin (d - 2), ((1 / 2 : ℝ) * T) ^ 2 := by simp
        _ ≤ ∏ j : Fin (d - 2), ‖x - w j‖ ^ 2 :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ (hcross_dist j).1
    have hprod2 : (((1 / 2 : ℝ) * T) ^ 2) ^ (d - 2) ≤ ∏ j : Fin (d - 2), ‖-x - w j‖ ^ 2 := by
      calc (((1 / 2 : ℝ) * T) ^ 2) ^ (d - 2)
          = ∏ _j : Fin (d - 2), ((1 / 2 : ℝ) * T) ^ 2 := by simp
        _ ≤ ∏ j : Fin (d - 2), ‖-x - w j‖ ^ 2 :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ (hcross_dist j).2
    have hpow_T : (T ^ 2) * (((T ^ 2) ^ (d - 2)) * ((T ^ 2) ^ (d - 2))) =
        (T ^ 2) ^ (2 * d - 3) := by
      rw [← pow_add, ← pow_succ']
      congr 1; omega
    have hpow_half : (((1 / 2 : ℝ) ^ 2) ^ (d - 2)) * (((1 / 2 : ℝ) ^ 2) ^ (d - 2)) =
        (1 / 2 : ℝ) ^ (4 * (d - 2)) := by
      rw [← pow_mul, ← pow_add]
      congr 1; omega
    calc c0 * (T ^ 2) ^ (2 * d - 3)
        = 4 * (((1 / 2 : ℝ) ^ 2) ^ (d - 2) * ((1 / 2 : ℝ) ^ 2) ^ (d - 2)) *
            discrAbs w * (T ^ 2 * ((T ^ 2) ^ (d - 2) * (T ^ 2) ^ (d - 2))) := by
          rw [hpow_T, hpow_half]
      _ = (4 * T ^ 2) * (((1 / 2 : ℝ) * T) ^ 2) ^ (d - 2) *
            ((((1 / 2 : ℝ) * T) ^ 2) ^ (d - 2) * discrAbs w) := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ ‖x - -x‖ ^ 2 * (∏ j : Fin (d - 2), ‖x - w j‖ ^ 2) *
            ((∏ j : Fin (d - 2), ‖-x - w j‖ ^ 2) * discrAbs w) := by
          gcongr
  have eFin : Fin ((d - 2) + 1 + 1) ≃ Fin d := finCongr (by omega)
  refine ⟨w, x, hw_inj, fun j ↦ by simp [hw_sphere j],
    by linarith [hx_norm], ?_, by rw [hmahl, hx_norm]⟩
  rw [hmahl]
  have hT2_pos : 0 < T ^ 2 := by positivity
  have hr_pow_pos : 0 < r ^ (d - 2) := pow_pos (by linarith) _
  rw [Real.mul_rpow hT2_pos.le hr_pow_pos.le]
  have hle_abs : C * ((T ^ 2) ^ β * (r ^ (d - 2)) ^ β) ≤ C' * (T ^ 2) ^ β := by
    have hpos_rpow : 0 ≤ (T ^ 2) ^ β * (r ^ (d - 2)) ^ β :=
      mul_nonneg (Real.rpow_nonneg hT2_pos.le _) (Real.rpow_nonneg hr_pow_pos.le _)
    calc C * ((T ^ 2) ^ β * (r ^ (d - 2)) ^ β)
        ≤ |C| * ((T ^ 2) ^ β * (r ^ (d - 2)) ^ β) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hpos_rpow
      _ = C' * (T ^ 2) ^ β := by dsimp [C']; ring
  have hlt : C' * (T ^ 2) ^ β < c0 * (T ^ 2) ^ (2 * d - 3) := by
    have ht2 : C' / c0 < (T ^ 2) ^ ((2 * (d : ℝ) - 3) - β) := by linarith
    rw [div_lt_iff₀ hc0_pos] at ht2
    have hrpow : (T ^ 2) ^ ((2 * (d : ℝ) - 3) - β) * (T ^ 2) ^ β = (T ^ 2) ^ (2 * d - 3 : ℕ) := by
      have hexp : ((2 * d - 3 : ℕ) : ℝ) = 2 * (d : ℝ) - 3 := by
        rw [Nat.cast_sub (by omega : 3 ≤ 2 * d)]
        push_cast; ring
      rw [← Real.rpow_add hT2_pos, sub_add_cancel, ← hexp, Real.rpow_natCast]
    calc C' * (T ^ 2) ^ β
        < ((T ^ 2) ^ ((2 * (d : ℝ) - 3) - β) * c0) * (T ^ 2) ^ β :=
          mul_lt_mul_of_pos_right ht2 (Real.rpow_pos_of_pos hT2_pos β)
      _ = c0 * ((T ^ 2) ^ ((2 * (d : ℝ) - 3) - β) * (T ^ 2) ^ β) := by ring
      _ = c0 * (T ^ 2) ^ (2 * d - 3) := by rw [hrpow]
  exact (hle_abs.trans_lt hlt).trans_le hdiscr_lb

/-- **Source proof discrepancy (`main.tex` line 628)**: in dimension `k = 1`, the `0`-sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) r` consists of at most the two points `±r`, so for
`d ≥ 5` (including under the standing assumption `r ≥ 1`) there do not exist `d - 2` distinct
points on that sphere. -/
theorem not_exists_injective_fin_sub_two_sphere_dim_one {d : ℕ} (hd : 5 ≤ d) {r : ℝ} :
    ¬ ∃ w : Fin (d - 2) → EuclideanSpace ℝ (Fin 1),
        Function.Injective w ∧ ∀ j, w j ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) r := by
  rintro ⟨w, hinj, hw⟩
  let pPos : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![r]
  let pNeg : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-r]
  have hsub : ∀ j : Fin (d - 2), w j = pPos ∨ w j = pNeg := fun j ↦ by
    have hmem : ‖w j‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hw j
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, Real.norm_eq_abs,
      abs_abs] at hmem
    rcases abs_eq (by linarith [abs_nonneg ((w j).ofLp 0)] : 0 ≤ r) |>.mp hmem with h | h
    · left; ext i; fin_cases i; exact h
    · right; ext i; fin_cases i; exact h
  let f : Fin (d - 2) → Fin 2 := fun j ↦ if w j = pPos then 0 else 1
  have hf : Function.Injective f := fun i j hij ↦ by
    apply hinj
    by_cases hi : w i = pPos <;> by_cases hj : w j = pPos <;> simp [f, hi, hj] at hij
    · exact hi.trans hj.symm
    · exact ((hsub i).resolve_left hi).trans ((hsub j).resolve_left hj).symm
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin, Fintype.card_fin] at hcard
  omega

end EuclideanConfig

end Papers.arxiv_2308_05188
