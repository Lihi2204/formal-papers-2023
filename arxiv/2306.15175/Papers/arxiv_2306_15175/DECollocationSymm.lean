module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoaki Okayama, Ryota Hara, Shun'ichi
   Goto, "Error analyses of Sinc-collocation methods for exponential decay initial value
   problems", arXiv:2306.15175, https://arxiv.org/abs/2306.15175, DOI:
   https://doi.org/10.1587/nolta.15.630. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15175.DECollocationConvergence
public import Papers.arxiv_2306_15175.DENystromConvergence
public import Papers.arxiv_2306_15175.CollocationError
public import Papers.arxiv_2306_15175.DEConvergence

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Symmetric-Truncation DE-Sinc-Collocation Convergence (Section 6.2)

Formalization of Section 6.2 of Okayama, Hara, and Goto (`arXiv:2306.15175`, DOI
`10.1587/nolta.15.630`) inside `namespace Papers.«arxiv-2306.15175»` under standard Lean axioms.

While equations `\eqref{renritsuMMD}` and `\eqref{eq:ynDE-SCM}` use `(M, N)` given by
`\eqref{eq:def-MN-DE}` (formalized in `DENystromConvergence` and `DECollocationConvergence`), the
proof in Section 6.2 uses symmetric `(n, n)` truncation (`∑ j ∈ Finset.Icc (-n) n`). This
module proves the symmetric `(n, n)` DE-Sinc indefinite integration, DE-Sinc-Nyström, and
DE-Sinc-collocation convergence theorems matching `deSincCollocation_error_decomp`.

## Main declarations

* `thm_deSinc_indef_symm`, `thm_deSinc_indef_symm_sSup`: symmetric `(n, n)` DE-Sinc indefinite
  integration convergence on `deDomainHol d`.
* `thm_deSinc_Nystrom_symm`, `thm_deSinc_Nystrom_symm_of_ode`,
  `thm_deSinc_Nystrom_symm_max_sSup`: symmetric `(n, n)` DE-Sinc-Nyström convergence theorems.
* `thm_deSinc_collocation_symm`, `thm_deSinc_collocation_symm_of_ode`,
  `thm_deSinc_collocation_symm_max_sSup`: symmetric `(n, n)` DE-Sinc-collocation convergence
  theorems (`\label{thm:DE-Sinc-collocation}`, Section 6.2).
* `deSincCollocationSymm_witness`: coupled `m = 1` non-vacuity witness.
-/

public section

open Complex Real Set Filter Topology MeasureTheory Finset Matrix
open scoped Matrix.Norms.Operator

namespace Papers.arxiv_2306_15175

private lemma deTruncM_eq (α β d : ℝ) (n : ℕ) :
    deTruncM α β d n = if min α β = α then n else Nat.ceil (Real.arsinh
      ((β / α) * Real.sinh ((n : ℝ) * deStep d (min α β) n)) / deStep d (min α β) n) := rfl
private lemma deTruncN_eq (α β d : ℝ) (n : ℕ) :
    deTruncN α β d n = if min α β = α then Nat.ceil (Real.arsinh
      ((α / β) * Real.sinh ((n : ℝ) * deStep d (min α β) n)) / deStep d (min α β) n) else n := rfl
private lemma deTransformDeriv_eq (x : ℝ) : deTransformDeriv x = Real.pi * Real.cosh x *
    Real.exp (Real.pi * Real.sinh x) / (1 + Real.exp (Real.pi * Real.sinh x)) := rfl
private lemma sincIndefInt_eq (j : ℤ) (h x : ℝ) : sincIndefInt j h x =
    h * (1 / 2 + Real.sineIntegral (Real.pi * (x - (j : ℝ) * h) / h) / Real.pi) := rfl
private lemma nystromIndefMatrix_eq (M N : ℕ) (i j : Fin (M + N + 1)) :
    nystromIndefMatrix M N i j = ((1 / 2 +
      Real.sineIntegral (Real.pi * ((i.val : ℝ) - (j.val : ℝ))) / Real.pi : ℝ) : ℂ) := rfl
private lemma deSincNystromApprox_eq {m : ℕ} (r : Fin m → ℂ) (K : ℂ → Matrix (Fin m) (Fin m) ℂ)
    (g : ℂ → Fin m → ℂ) (yNodes : ℤ → Fin m → ℂ) (M N : ℕ) (h t : ℝ) (i : Fin m) :
    deSincNystromApprox r K g yNodes M N h t i = r i + ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
      ((∑ k : Fin m, K (deTransform ((j : ℝ) * h)) i k * yNodes j k) +
        g (deTransform ((j : ℝ) * h)) i) *
      ((deTransformDeriv ((j : ℝ) * h) : ℂ) * (sincIndefInt j h (deInv t) : ℂ)) := rfl
private lemma deSincNystromSystemMatrix_eq {m : ℕ} (K : ℂ → Matrix (Fin m) (Fin m) ℂ)
    (M N : ℕ) (h : ℝ) : deSincNystromSystemMatrix K M N h = 1 - Matrix.of fun p q ↦ (h : ℂ) *
      nystromIndefMatrix M N p.2 q.2 *
      (deTransformDeriv (((q.2.val : ℤ) - (M : ℤ) : ℝ) * h) : ℂ) *
      K (deTransform (((q.2.val : ℤ) - (M : ℤ) : ℝ) * h)) p.1 q.1 := rfl

/-! ### 1. Symmetric `(n, n)` DE-Sinc Indefinite Integration (`thm_deSinc_indef_symm`) -/

private lemma deStep_le_arsinh_symm {d μ : ℝ} (hd : 0 < d) (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) :
    deStep d μ n ≤ Real.arsinh (d / μ) := by
  have hq := monotoneOn_tildeQ (div_pos hd hμ) (by positivity : 0 < d * (n : ℝ) / μ)
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right hd.le (by exact_mod_cast hn)) hμ.le)
  rw [tildeQ_def, tildeQ_def, div_le_div_iff₀ (Real.arsinh_pos_iff.mpr (div_pos hd hμ))
    (Real.arsinh_pos_iff.mpr (by positivity)), show (d * (n : ℝ) / μ) * Real.arsinh (d / μ) =
    (d / μ) * (Real.arsinh (d / μ) * (n : ℝ)) by ring] at hq
  rw [deStep_def, div_le_iff₀ (Nat.cast_pos.mpr hn)]; exact le_of_mul_le_mul_left hq (div_pos hd hμ)

private lemma deSincIndef_tail_diff_bound {f : ℂ → ℂ} {d cDagger α β : ℝ}
    (hd0 : 0 < d) (hc : 0 < cDagger) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hf_bd : ∀ z ∈ deDomainHol d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β) :
    ∃ C_diff > 0, ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ,
      ‖deSincIndefApprox f n n (deStep d (min α β) n) t -
          deSincIndefApprox f (deTruncM α β d n) (deTruncN α β d n)
            (deStep d (min α β) n) t‖ ≤
        C_diff * (n : ℝ) ^ 2 * Real.exp (-Real.pi * d * (n : ℝ)) := by
  set μ := min α β; have hμ0 : 0 < μ := lt_min hα0 hβ0
  have hars_pos : 0 < Real.arsinh (d / μ) := Real.arsinh_pos_iff.mpr (div_pos hd0 hμ0)
  let C_side : ℝ := cDagger * Real.pi * 2 * (1 + d / μ) * Real.arsinh (d / μ) *
    (1 + 2 / Real.pi)
  have hC_side_pos : 0 < C_side := by dsimp [C_side]; positivity
  refine ⟨2 * C_side, by positivity, fun n hn t ↦ ?_⟩
  set M := deTruncM α β d n; set N := deTruncN α β d n; set h := deStep d μ n
  have hh : 0 < h := deStep_pos hd0 hμ0 hn
  have hh_le : h ≤ Real.arsinh (d / μ) := deStep_le_arsinh_symm hd0 hμ0 hn
  have hMle : M ≤ n := deTruncM_le hα0 hβ0 hd0 hn
  have hNle : N ≤ n := deTruncN_le hα0 hβ0 hd0 hn
  let term : ℤ → ℂ := fun j ↦ f (deTransform ((j : ℝ) * h)) *
    (deTransformDeriv ((j : ℝ) * h) * sincIndefInt j h (deInv t) : ℂ)
  have hsplit : deSincIndefApprox f n n h t - deSincIndefApprox f M N h t =
      (∑ j ∈ Finset.Icc (-(n : ℤ)) (-(M : ℤ) - 1), term j) +
      ∑ j ∈ Finset.Icc ((N : ℤ) + 1) (n : ℤ), term j := by
    rw [deSincIndefApprox_def, deSincIndefApprox_def]
    have hsub : Finset.Icc (-(M : ℤ)) (N : ℤ) ⊆ Finset.Icc (-(n : ℤ)) (n : ℤ) :=
      Finset.Icc_subset_Icc (by omega) (by omega)
    have hsd : Finset.Icc (-(n : ℤ)) (n : ℤ) \ Finset.Icc (-(M : ℤ)) (N : ℤ) =
        Finset.Icc (-(n : ℤ)) (-(M : ℤ) - 1) ∪ Finset.Icc ((N : ℤ) + 1) (n : ℤ) := by
      ext j; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (-(n : ℤ)) (-(M : ℤ) - 1))
        (Finset.Icc ((N : ℤ) + 1) (n : ℤ)) :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
    rw [← Finset.sum_sdiff hsub, hsd, Finset.sum_union hdisj, add_sub_cancel_right]
  have hterm_pt : ∀ j : ℤ, ‖(j : ℝ)‖ ≤ (n : ℝ) → ‖term j‖ ≤ C_side * (n : ℝ) *
      ((1 - Real.exp (-deTransform ((j : ℝ) * h))) ^ α *
        Real.exp (-deTransform ((j : ℝ) * h)) ^ β) := fun j hjn ↦ by
    set x := (j : ℝ) * h; set u := deTransform x
    have hu : 0 < u := deTransform_pos x
    have hcosh_le : Real.cosh x ≤ (1 + d / μ) * (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hax : |x| ≤ (n : ℝ) * h := by
        rw [abs_mul, abs_of_pos hh]; exact mul_le_mul_of_nonneg_right hjn hh.le
      have hcosh1 : Real.cosh x ≤ Real.cosh ((n : ℝ) * h) :=
        Real.cosh_le_cosh.mpr
          (hax.trans_eq (abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hh.le)).symm)
      have hcosh2 : Real.cosh ((n : ℝ) * h) ≤ 1 + d * (n : ℝ) / μ := by
        rw [nat_mul_deStep d μ hn]; set v := d * (n : ℝ) / μ
        have hv : 0 ≤ v := by dsimp [v]; positivity
        have hid := Real.cosh_sq_sub_sinh_sq (Real.arsinh v); rw [Real.sinh_arsinh] at hid
        nlinarith [Real.cosh_pos (Real.arsinh v)]
      calc Real.cosh x ≤ 1 + d * (n : ℝ) / μ := hcosh1.trans hcosh2
        _ ≤ (n : ℝ) + (d / μ) * (n : ℝ) := by
            rw [show d * (n : ℝ) / μ = (d / μ) * (n : ℝ) by ring]; linarith
        _ = (1 + d / μ) * (n : ℝ) := by ring
    have heu_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
    have heu_lt1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
    have hB_pos : 0 < 1 - Real.exp (-u) := sub_pos.mpr heu_lt1
    have hAB_le : ((1 + u) / u) * (1 - Real.exp (-u)) ≤ 2 := by
      have h1 : (1 - Real.exp (-u)) / u ≤ 1 :=
        (div_le_one hu).mpr (by linarith [Real.add_one_le_exp (-u)])
      have h2 : 1 - Real.exp (-u) ≤ 1 := by linarith
      calc ((1 + u) / u) * (1 - Real.exp (-u))
          = (1 - Real.exp (-u)) / u + (1 - Real.exp (-u)) := by field_simp [hu.ne']
        _ ≤ 1 + 1 := add_le_add h1 h2
        _ = 2 := by norm_num
    have hrat_eq : ‖(u : ℂ) / (1 + (u : ℂ))‖ ^ (α - 1) = ((1 + u) / u) ^ (1 - α) := by
      have hdiv_pos : 0 < u / (1 + u) := by positivity
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_div, Complex.norm_real,
        Real.norm_of_nonneg hdiv_pos.le, show α - 1 = -(1 - α) by ring,
        Real.rpow_neg hdiv_pos.le, ← Real.inv_rpow hdiv_pos.le, inv_div]
    have hderiv_eq : deTransformDeriv x = Real.pi * Real.cosh x * (1 - Real.exp (-u)) := by
      have he_eq : Real.exp (-u) = (1 + Real.exp (Real.pi * Real.sinh x))⁻¹ := by
        dsimp [u]; rw [deTransform_def, Real.exp_neg, Real.exp_log (by positivity)]
      rw [deTransformDeriv_eq, he_eq]
      have hne : 1 + Real.exp (Real.pi * Real.sinh x) ≠ 0 := by positivity
      field_simp [hne]; ring
    have hpow_fac :
        ((1 + u) / u) ^ (1 - α) * (1 - Real.exp (-u)) ≤ 2 * (1 - Real.exp (-u)) ^ α := by
      have hsplitB :
          1 - Real.exp (-u) = (1 - Real.exp (-u)) ^ (1 - α) * (1 - Real.exp (-u)) ^ α := by
        rw [← Real.rpow_add hB_pos, sub_add_cancel, Real.rpow_one]
      have hpow2 : (((1 + u) / u) * (1 - Real.exp (-u))) ^ (1 - α) ≤ 2 := by
        calc (((1 + u) / u) * (1 - Real.exp (-u))) ^ (1 - α)
            ≤ 2 ^ (1 - α) := Real.rpow_le_rpow (by positivity) hAB_le (sub_nonneg.mpr hα1)
          _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
      conv_lhs => rw [hsplitB, ← mul_assoc, ← Real.mul_rpow (by positivity) hB_pos.le]
      exact mul_le_mul_of_nonneg_right hpow2 (Real.rpow_nonneg hB_pos.le α)
    have hfz := hf_bd (u : ℂ) (ofReal_mem_deDomainHol hd0 hu)
    rw [hrat_eq, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg heu_pos.le] at hfz
    have hsinc_bd : |sincIndefInt j h (deInv t)| ≤ Real.arsinh (d / μ) * (1 + 2 / Real.pi) := by
      rw [sincIndefInt_eq, abs_mul, abs_of_pos hh]
      exact mul_le_mul hh_le (Approximation.abs_one_half_add_sineIntegral_div_pi_le _)
        (abs_nonneg _) (by positivity)
    rw [show term j =
        f (u : ℂ) * ((deTransformDeriv x : ℂ) * (sincIndefInt j h (deInv t) : ℂ)) from by
        dsimp [term, x, u],
      norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (deTransformDeriv_pos x), hderiv_eq]
    calc ‖f (u : ℂ)‖ *
          (Real.pi * Real.cosh x * (1 - Real.exp (-u)) * |sincIndefInt j h (deInv t)|)
        ≤ (cDagger * ((1 + u) / u) ^ (1 - α) * Real.exp (-u) ^ β) *
            (Real.pi * ((1 + d / μ) * (n : ℝ)) * (1 - Real.exp (-u)) *
              (Real.arsinh (d / μ) * (1 + 2 / Real.pi))) :=
          mul_le_mul hfz (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            hcosh_le Real.pi_pos.le) hB_pos.le) hsinc_bd (abs_nonneg _) (by positivity))
            (by positivity) (by positivity)
      _ = (cDagger * Real.pi * (1 + d / μ) * Real.arsinh (d / μ) * (1 + 2 / Real.pi)) * (n : ℝ) *
            (((1 + u) / u) ^ (1 - α) * (1 - Real.exp (-u))) * Real.exp (-u) ^ β := by ring
      _ ≤ (cDagger * Real.pi * (1 + d / μ) * Real.arsinh (d / μ) * (1 + 2 / Real.pi)) * (n : ℝ) *
            (2 * (1 - Real.exp (-u)) ^ α) * Real.exp (-u) ^ β := by gcongr
      _ = C_side * (n : ℝ) * ((1 - Real.exp (-u)) ^ α * Real.exp (-u) ^ β) := by
          dsimp [C_side]; ring
  have hleft_bd : ‖∑ j ∈ Finset.Icc (-(n : ℤ)) (-(M : ℤ) - 1), term j‖ ≤
      C_side * (n : ℝ) ^ 2 * Real.exp (-Real.pi * d * (n : ℝ)) := by
    by_cases heq : min α β = α
    · have hMeq : M = n := by
        dsimp [M]; rw [deTruncM_eq, ite_eq_left_iff.mpr fun h' ↦ absurd heq h']
      have hEmp : Finset.Icc (-(n : ℤ)) (-(M : ℤ) - 1) = ∅ := by
        ext j; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hEmp, Finset.sum_empty, norm_zero]; positivity
    · have hμ_eq : μ = β := min_eq_right (lt_of_not_ge fun hle ↦ heq (min_eq_left hle)).le
      have hMeq : M = Nat.ceil (Real.arsinh ((β / α) * Real.sinh ((n : ℝ) * h)) / h) := by
        dsimp [M]; rw [deTruncM_eq, ite_eq_right_iff.mpr fun h' ↦ absurd h' heq]
      have hM_sinh : d * (n : ℝ) / α ≤ Real.sinh ((M : ℝ) * h) := by
        have hc1 : Real.arsinh ((β / α) * Real.sinh ((n : ℝ) * h)) ≤ (M : ℝ) * h := by
          rw [hMeq]; exact (div_le_iff₀ hh).mp (Nat.le_ceil _)
        have hsh := (Real.sinh_arsinh _).symm.trans_le (Real.sinh_strictMono.monotone hc1)
        have hnh : Real.sinh ((n : ℝ) * h) = d * (n : ℝ) / β := by
          dsimp [h]; rw [nat_mul_deStep d μ hn, Real.sinh_arsinh, hμ_eq]
        rw [hnh] at hsh; rwa [show (β / α) * (d * (n : ℝ) / β) = d * (n : ℝ) / α by
          field_simp [hα0.ne', hβ0.ne']] at hsh
      have hcard : ((Finset.Icc (-(n : ℤ)) (-(M : ℤ) - 1)).card : ℝ) ≤ (n : ℝ) := by
        rw [Int.card_Icc]; exact_mod_cast (by omega : (-(M : ℤ) - 1 + 1 - -(n : ℤ)).toNat ≤ n)
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ C_side * (n : ℝ) * Real.exp (-Real.pi * d * (n : ℝ)))
          fun j hj ↦ ?_).trans ?_)
      · rw [Finset.mem_Icc] at hj
        set x := (j : ℝ) * h; set u := deTransform x
        have hjn : ‖(j : ℝ)‖ ≤ (n : ℝ) := by rw [Real.norm_eq_abs, abs_le]; exact_mod_cast
          (by omega : -(n : ℤ) ≤ j ∧ j ≤ (n : ℤ))
        have hx_le : x ≤ -((M : ℝ) * h) := by
          have hk' : (j : ℝ) ≤ -(M : ℝ) := by exact_mod_cast (by omega : j ≤ -(M : ℤ))
          dsimp [x]; nlinarith
        have hsinh_ge : d * (n : ℝ) / α ≤ Real.sinh (-x) :=
          hM_sinh.trans (Real.sinh_strictMono.monotone (by linarith))
        have hB_le : (1 - Real.exp (-u)) ^ α ≤ Real.exp (-Real.pi * d * (n : ℝ)) := by
          have h1 : 1 - Real.exp (-u) ≤ Real.exp (-Real.pi * Real.sinh (-x)) := by
            have he_eq : Real.exp (-u) = (1 + Real.exp (Real.pi * Real.sinh x))⁻¹ := by
              dsimp [u]; rw [deTransform_def, Real.exp_neg, Real.exp_log (by positivity)]
            have hdiv : 1 - (1 + Real.exp (Real.pi * Real.sinh x))⁻¹ =
                Real.exp (Real.pi * Real.sinh x) / (1 + Real.exp (Real.pi * Real.sinh x)) := by
              have hne : 1 + Real.exp (Real.pi * Real.sinh x) ≠ 0 := by positivity
              field_simp [hne]; ring
            rw [he_eq, hdiv, show -Real.pi * Real.sinh (-x) = Real.pi * Real.sinh x by
              rw [Real.sinh_neg]; ring]
            exact div_le_self (Real.exp_pos _).le
              (by linarith [Real.exp_pos (Real.pi * Real.sinh x)])
          have hBnn : 0 ≤ 1 - Real.exp (-u) :=
            sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [deTransform_pos x]))
          calc (1 - Real.exp (-u)) ^ α
              ≤ (Real.exp (-Real.pi * Real.sinh (-x))) ^ α := Real.rpow_le_rpow hBnn h1 hα0.le
            _ = Real.exp (-Real.pi * α * Real.sinh (-x)) := by
                rw [← Real.exp_mul]; congr 1; ring
            _ ≤ Real.exp (-Real.pi * d * (n : ℝ)) := by
                refine Real.exp_le_exp.mpr ?_
                have h2 : Real.pi * d * (n : ℝ) ≤ Real.pi * α * Real.sinh (-x) := by
                  calc Real.pi * d * (n : ℝ) = Real.pi * α * (d * (n : ℝ) / α) := by
                        field_simp [hα0.ne']
                    _ ≤ Real.pi * α * Real.sinh (-x) :=
                        mul_le_mul_of_nonneg_left hsinh_ge (by positivity)
                linarith
        have hBnn : 0 ≤ 1 - Real.exp (-u) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [deTransform_pos x]))
        have he_le1 : Real.exp (-u) ^ β ≤ 1 := Real.rpow_le_one (Real.exp_pos _).le
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (deTransform_pos x).le)) hβ0.le
        exact (hterm_pt j hjn).trans ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
          (Real.rpow_nonneg hBnn _) he_le1) (by positivity)).trans
          (mul_le_mul_of_nonneg_left hB_le (by positivity)))
      · rw [Finset.sum_const, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
  have hright_bd : ‖∑ j ∈ Finset.Icc ((N : ℤ) + 1) (n : ℤ), term j‖ ≤
      C_side * (n : ℝ) ^ 2 * Real.exp (-Real.pi * d * (n : ℝ)) := by
    by_cases heq : min α β = α
    · have hNeq : N = Nat.ceil (Real.arsinh ((α / β) * Real.sinh ((n : ℝ) * h)) / h) := by
        dsimp [N]; rw [deTruncN_eq, ite_eq_left_iff.mpr fun h' ↦ absurd heq h']
      have hN_sinh : d * (n : ℝ) / β ≤ Real.sinh ((N : ℝ) * h) := by
        have hc1 : Real.arsinh ((α / β) * Real.sinh ((n : ℝ) * h)) ≤ (N : ℝ) * h := by
          rw [hNeq]; exact (div_le_iff₀ hh).mp (Nat.le_ceil _)
        have hsh := (Real.sinh_arsinh _).symm.trans_le (Real.sinh_strictMono.monotone hc1)
        have hnh : Real.sinh ((n : ℝ) * h) = d * (n : ℝ) / α := by
          dsimp [h]; rw [nat_mul_deStep d μ hn, Real.sinh_arsinh]; simp only [μ, heq]
        rw [hnh] at hsh; rwa [show (α / β) * (d * (n : ℝ) / α) = d * (n : ℝ) / β by
          field_simp [hα0.ne', hβ0.ne']] at hsh
      have hcard : ((Finset.Icc ((N : ℤ) + 1) (n : ℤ)).card : ℝ) ≤ (n : ℝ) := by
        rw [Int.card_Icc]; exact_mod_cast (by omega : ((n : ℤ) + 1 - ((N : ℤ) + 1)).toNat ≤ n)
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ C_side * (n : ℝ) * Real.exp (-Real.pi * d * (n : ℝ)))
          fun j hj ↦ ?_).trans ?_)
      · rw [Finset.mem_Icc] at hj
        set x := (j : ℝ) * h; set u := deTransform x
        have hjn : ‖(j : ℝ)‖ ≤ (n : ℝ) := by rw [Real.norm_eq_abs, abs_le]; exact_mod_cast
          (by omega : -(n : ℤ) ≤ j ∧ j ≤ (n : ℤ))
        have hx_ge : (N : ℝ) * h ≤ x := by
          have hk' : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : (N : ℤ) ≤ j)
          dsimp [x]; exact mul_le_mul_of_nonneg_right hk' hh.le
        have hsinh_ge : d * (n : ℝ) / β ≤ Real.sinh x :=
          hN_sinh.trans (Real.sinh_strictMono.monotone hx_ge)
        have he_le : Real.exp (-u) ^ β ≤ Real.exp (-Real.pi * d * (n : ℝ)) := by
          have h1 : Real.exp (-u) ≤ Real.exp (-Real.pi * Real.sinh x) := by
            have he_eq : Real.exp (-u) = (1 + Real.exp (Real.pi * Real.sinh x))⁻¹ := by
              dsimp [u]; rw [deTransform_def, Real.exp_neg, Real.exp_log (by positivity)]
            rw [he_eq]
            exact (inv_anti₀ (Real.exp_pos _) (by linarith)).trans_eq
              (by rw [← Real.exp_neg, neg_mul])
          calc Real.exp (-u) ^ β
              ≤ (Real.exp (-Real.pi * Real.sinh x)) ^ β :=
                Real.rpow_le_rpow (Real.exp_pos _).le h1 hβ0.le
            _ = Real.exp (-Real.pi * β * Real.sinh x) := by rw [← Real.exp_mul]; congr 1; ring
            _ ≤ Real.exp (-Real.pi * d * (n : ℝ)) := by
                refine Real.exp_le_exp.mpr ?_
                have h2 : Real.pi * d * (n : ℝ) ≤ Real.pi * β * Real.sinh x := by
                  calc Real.pi * d * (n : ℝ) = Real.pi * β * (d * (n : ℝ) / β) := by
                        field_simp [hβ0.ne']
                    _ ≤ Real.pi * β * Real.sinh x :=
                        mul_le_mul_of_nonneg_left hsinh_ge (by positivity)
                linarith
        have hB_le1 : (1 - Real.exp (-u)) ^ α ≤ 1 := Real.rpow_le_one
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (deTransform_pos x).le)))
          (by linarith [Real.exp_pos (-u)]) hα0.le
        exact (hterm_pt j hjn).trans ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
          (Real.rpow_nonneg (Real.exp_pos _).le _) hB_le1) (by positivity)).trans
          (mul_le_mul_of_nonneg_left he_le (by positivity)))
      · rw [Finset.sum_const, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
    · have hNeq : N = n := by
        dsimp [N]; rw [deTruncN_eq, ite_eq_right_iff.mpr fun h' ↦ absurd h' heq]
      have hEmp : Finset.Icc ((N : ℤ) + 1) (n : ℤ) = ∅ := by
        ext j; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hEmp, Finset.sum_empty, norm_zero]; positivity
  exact (hsplit ▸ norm_add_le _ _).trans ((add_le_add hleft_bd hright_bd).trans_eq (by ring))

/-- **Symmetric `(n, n)` DE-Sinc indefinite integration convergence theorem** (Section 6.2):
using `Finset.Icc (-n) n` instead of `(deTruncM α β d n, deTruncN α β d n)`, `deSincIndefApprox`
still achieves the full `O((arsinh(d n / μ) / n) * exp(-π d n / arsinh(d n / μ)))` rate. -/
theorem thm_deSinc_indef_symm {f : ℂ → ℂ} {d cDagger α β : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hc : 0 < cDagger) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hf_diff : DifferentiableOn ℂ f (deDomainHol d))
    (hf_bound : ∀ z ∈ deDomainHol d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 < t →
      ‖(∫ s in (0 : ℝ)..t, f (s : ℂ)) -
          deSincIndefApprox f n n (deStep d (min α β) n) t‖ ≤
        C * (Real.arsinh (d * (n : ℝ) / min α β) / (n : ℝ)) *
          Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / min α β)) := by
  set μ := min α β; have hμ0 : 0 < μ := lt_min hα0 hβ0
  obtain ⟨C₀, hC₀_pos, hmain⟩ := thm_deSinc_indef hd0 hd hc hα0 hα1 hβ0 hf_diff hf_bound
  obtain ⟨C_diff, hC_diff_pos, htail⟩ := deSincIndef_tail_diff_bound hd0 hc hα0 hα1 hβ0 hf_bound
  obtain ⟨C_red, hC_red_pos, hred⟩ := nat_pow_mul_exp_neg_pi_div_le hd0 hμ0 zero_lt_one 2
  refine ⟨C₀ + C_diff * C_red, by positivity, fun n hn t ht ↦ ?_⟩
  have h1 := hmain n hn t ht
  have h2 : ‖deSincIndefApprox f n n (deStep d μ n) t -
      deSincIndefApprox f (deTruncM α β d n) (deTruncN α β d n) (deStep d μ n) t‖ ≤
      (C_diff * C_red) * (Real.arsinh (d * (n : ℝ) / μ) / (n : ℝ)) *
        Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) := by
    have hred' := hred n hn
    rw [div_one] at hred'
    calc ‖deSincIndefApprox f n n (deStep d μ n) t -
            deSincIndefApprox f (deTruncM α β d n) (deTruncN α β d n) (deStep d μ n) t‖
        ≤ C_diff * ((n : ℝ) ^ 2 * Real.exp (-Real.pi * d * (n : ℝ))) :=
          (htail n hn t).trans_eq (by ring)
      _ ≤ C_diff * (C_red * (Real.arsinh (d * (n : ℝ) / μ) / (n : ℝ)) *
            Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ))) :=
          mul_le_mul_of_nonneg_left hred' hC_diff_pos.le
      _ = _ := by ring
  calc ‖(∫ s in (0 : ℝ)..t, f (s : ℂ)) - deSincIndefApprox f n n (deStep d μ n) t‖
      ≤ ‖(∫ s in (0 : ℝ)..t, f (s : ℂ)) - deSincIndefApprox f (deTruncM α β d n)
            (deTruncN α β d n) (deStep d μ n) t‖ +
          ‖deSincIndefApprox f (deTruncM α β d n) (deTruncN α β d n) (deStep d μ n) t -
            deSincIndefApprox f n n (deStep d μ n) t‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C₀ * (Real.arsinh (d * (n : ℝ) / μ) / (n : ℝ)) *
          Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) +
        (C_diff * C_red) * (Real.arsinh (d * (n : ℝ) / μ) / (n : ℝ)) *
          Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) := by
        rw [norm_sub_rev (deSincIndefApprox f (deTruncM α β d n) _ _ _)]
        exact add_le_add h1 h2
    _ = _ := by ring

/-- Uniform supremum form of `thm_deSinc_indef_symm` over `(0, ∞)`. -/
theorem thm_deSinc_indef_symm_sSup {f : ℂ → ℂ} {d cDagger α β : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hc : 0 < cDagger) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hf_diff : DifferentiableOn ℂ f (deDomainHol d))
    (hf_bound : ∀ z ∈ deDomainHol d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      sSup (Set.range fun t : Set.Ioi (0 : ℝ) ↦
          ‖(∫ s in (0 : ℝ)..(t : ℝ), f (s : ℂ)) -
            deSincIndefApprox f n n (deStep d (min α β) n) (t : ℝ)‖) ≤
        C * (Real.arsinh (d * (n : ℝ) / min α β) / (n : ℝ)) *
          Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / min α β)) := by
  obtain ⟨C, hC_pos, hpt⟩ := thm_deSinc_indef_symm hd0 hd hc hα0 hα1 hβ0 hf_diff hf_bound
  have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
  exact ⟨C, hC_pos, fun n hn ↦
    csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun t ↦ hpt n hn t.1 t.2)⟩

/-! ### 2. Symmetric `(n, n)` DE-Sinc-Nyström Convergence Theorems -/

private lemma sum_fin_eq_sum_Icc_symm {α : Type*} [AddCommMonoid α] (n : ℕ) (F : ℤ → α) :
    ∑ q2 : Fin (n + n + 1), F ((q2.val : ℤ) - (n : ℤ)) =
      ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), F j :=
  Finset.sum_bij (fun q2 _ ↦ (q2.val : ℤ) - (n : ℤ)) (fun _ _ ↦ Finset.mem_Icc.mpr ⟨by omega,
    by omega⟩) (fun _ _ _ _ _ ↦ Fin.ext (by omega)) (fun j hj ↦ let ⟨_, _⟩ := Finset.mem_Icc.mp hj
    ⟨⟨(j + (n : ℤ)).toNat, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩) (fun _ _ ↦ rfl)

private lemma deSincNystrom_residual_eq_symm {m : ℕ} (r : Fin m → ℂ)
    (K : ℂ → Matrix (Fin m) (Fin m) ℂ) (g : ℂ → Fin m → ℂ)
    (yNodes : ℤ → Fin m → ℂ) (n : ℕ) {h : ℝ} (hh : 0 < h) (p : Fin m × Fin (n + n + 1)) :
    (deSincNystromSystemMatrix K n n h *ᵥ deNystromVec n yNodes - deNystromRhs r g n n h) p =
      yNodes ((p.2.val : ℤ) - (n : ℤ)) p.1 - deSincNystromApprox r K g yNodes n n h
        (deTransform (((p.2.val : ℤ) - (n : ℤ) : ℝ) * h)) p.1 := by
  rw [Pi.sub_apply, deSincNystromSystemMatrix_eq, Matrix.sub_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, deNystromVec_apply, deNystromRhs_apply, deSincNystromApprox_eq]
  have hsinc : ∀ q2 : Fin (n + n + 1), (sincIndefInt ((q2.val : ℤ) - (n : ℤ)) h
      (deInv (deTransform (((p.2.val : ℤ) - (n : ℤ) : ℝ) * h))) : ℂ) =
      (h : ℂ) * nystromIndefMatrix n n p.2 q2 := fun q2 ↦ by
    rw [deInv_deTransform, sincIndefInt_eq, nystromIndefMatrix_eq, ← Complex.ofReal_mul]
    congr 2; rw [show Real.pi * (((p.2.val : ℤ) - (n : ℤ) : ℝ) * h - (((q2.val : ℤ) -
      (n : ℤ) : ℤ) : ℝ) * h) / h = Real.pi * ((p.2.val : ℝ) - (q2.val : ℝ)) by
      push_cast; field_simp [hh.ne']; ring]
  let w := fun j : ℤ ↦ (deTransformDeriv ((j : ℝ) * h) : ℂ) *
    (sincIndefInt j h (deInv (deTransform (((p.2.val : ℤ) - (n : ℤ) : ℝ) * h))) : ℂ)
  have hK : ((Matrix.of fun a b ↦ (h : ℂ) * nystromIndefMatrix n n a.2 b.2 *
      (deTransformDeriv (((b.2.val : ℤ) - (n : ℤ) : ℝ) * h) : ℂ) *
      K (deTransform (((b.2.val : ℤ) - (n : ℤ) : ℝ) * h)) a.1 b.1) *ᵥ
      deNystromVec n yNodes) p = ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      (∑ k : Fin m, K (deTransform ((j : ℝ) * h)) p.1 k * yNodes j k) * w j := by
    change ∑ q : Fin m × Fin (n + n + 1), _ = _
    rw [Fintype.sum_prod_type, Finset.sum_comm, ← sum_fin_eq_sum_Icc_symm n]
    refine Finset.sum_congr rfl fun q2 _ ↦ ?_
    simp only [Matrix.of_apply, deNystromVec_apply, Finset.sum_mul, w, hsinc q2]
    exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
  have hG : ∑ q2 : Fin (n + n + 1), (h : ℂ) * nystromIndefMatrix n n p.2 q2 *
      (deTransformDeriv (((q2.val : ℤ) - (n : ℤ) : ℝ) * h) : ℂ) *
      g (deTransform (((q2.val : ℤ) - (n : ℤ) : ℝ) * h)) p.1 =
      ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g (deTransform ((j : ℝ) * h)) p.1 * w j := by
    rw [← sum_fin_eq_sum_Icc_symm n]
    exact Finset.sum_congr rfl fun q2 _ ↦ by dsimp [w]; rw [hsinc q2]; push_cast; ring
  rw [hK, hG]; simp only [w, add_mul, Finset.sum_add_distrib]; ring

private lemma sum_Icc_even_eq_symm (f : ℤ → ℝ) (hf : ∀ j, f (-j) = f j) (n : ℕ) :
    ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), f j =
      f 0 + 2 * ∑ k ∈ Finset.range n, f ((k + 1 : ℕ) : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsub : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) = insert ((n + 1 : ℕ) : ℤ)
        (insert (-((n + 1 : ℕ) : ℤ)) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsub, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, Finset.sum_range_succ, hf]
    ring

private lemma sum_deStep_mul_deTransformDeriv_symm_le {d μ : ℝ} (hd0 : 0 < d) (hμ0 : 0 < μ)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), deStep d μ n * deTransformDeriv ((j : ℝ) * deStep d μ n) ≤
      (2 * Real.pi * (1 + Real.arsinh (d / μ)) * (1 + 2 * d / μ)) * (n : ℝ) := by
  set h := deStep d μ n
  have hh0 : 0 < h := deStep_pos hd0 hμ0 hn
  have hars_nn : 0 ≤ Real.arsinh (d / μ) := (Real.arsinh_pos_iff.mpr (div_pos hd0 hμ0)).le
  have hderiv_le : ∀ x : ℝ, deTransformDeriv x ≤ Real.pi * Real.cosh x := fun x ↦ by
    rw [deTransformDeriv_eq, mul_div_assoc]; exact mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith [Real.exp_pos (Real.pi * Real.sinh x)]))
  have hsum1 : ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), h * deTransformDeriv ((j : ℝ) * h) ≤
      Real.pi * h * ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), Real.cosh ((j : ℝ) * h) := by
    refine (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hderiv_le _) hh0.le).trans_eq ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcosh_sum : ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), Real.cosh ((j : ℝ) * h) ≤
      2 * ∑ k ∈ Finset.range (n + 1), Real.exp ((k : ℝ) * h) := by
    rw [sum_Icc_even_eq_symm (fun j : ℤ ↦ Real.cosh ((j : ℝ) * h))
      (fun j ↦ by simp [neg_mul, Real.cosh_neg]) n, Finset.sum_range_succ' _ n]
    have h0 : Real.cosh ((0 : ℤ) * h) ≤ 2 * Real.exp ((0 : ℕ) * h) := by simp
    have hrest : ∑ k ∈ Finset.range n, Real.cosh ((((k + 1 : ℕ) : ℤ) : ℝ) * h) ≤
        ∑ k ∈ Finset.range n, Real.exp (((k + 1 : ℕ) : ℝ) * h) := Finset.sum_le_sum fun k _ ↦ by
      have hk : -(((k + 1 : ℕ) : ℝ) * h) ≤ ((k + 1 : ℕ) : ℝ) * h := by
        linarith [mul_nonneg (Nat.cast_nonneg (k + 1)) hh0.le]
      simp only [Int.cast_natCast, Real.cosh_eq]; linarith [Real.exp_le_exp.mpr hk]
    linarith
  have hexp_nh : Real.exp ((n : ℝ) * h) ≤ (1 + 2 * d / μ) * (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [nat_mul_deStep d μ hn]; set u := d * (n : ℝ) / μ
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have hcosh_arsinh : Real.cosh (Real.arsinh u) ≤ 1 + u := by
      have hid := Real.cosh_sq_sub_sinh_sq (Real.arsinh u); rw [Real.sinh_arsinh] at hid
      nlinarith [Real.cosh_pos (Real.arsinh u), (by nlinarith : Real.cosh (Real.arsinh u) ^ 2 ≤
        (1 + u) ^ 2)]
    rw [show Real.exp (Real.arsinh u) = Real.sinh (Real.arsinh u) + Real.cosh (Real.arsinh u) by
      rw [Real.sinh_eq, Real.cosh_eq]; ring, Real.sinh_arsinh,
      show (1 + 2 * d / μ) * (n : ℝ) = (n : ℝ) + 2 * ((d / μ) * (n : ℝ)) by ring,
      show (d / μ) * (n : ℝ) = u by dsimp [u]; ring]
    linarith
  have hgeom : h * ∑ k ∈ Finset.range (n + 1), Real.exp ((k : ℝ) * h) ≤
      (1 + Real.arsinh (d / μ)) * Real.exp ((n : ℝ) * h) := by
    have h1 : h * ∑ k ∈ Finset.range n, Real.exp ((k : ℝ) * h) ≤ Real.exp ((n : ℝ) * h) := by
      have hh1 : h ≤ Real.exp h - 1 := by linarith [Real.add_one_le_exp h]
      refine (mul_le_mul_of_nonneg_right hh1 (Finset.sum_nonneg fun _ _ ↦ by positivity)).trans ?_
      simp_rw [Real.exp_nat_mul]; rw [mul_comm, geom_sum_mul, ← Real.exp_nat_mul]; linarith
    rw [Finset.sum_range_succ, mul_add]
    linarith [mul_le_mul_of_nonneg_right (deStep_le_arsinh_symm hd0 hμ0 hn)
      (Real.exp_pos ((n : ℝ) * h)).le]
  calc ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), h * deTransformDeriv ((j : ℝ) * h)
      ≤ (2 * Real.pi) * (h * ∑ k ∈ Finset.range (n + 1), Real.exp ((k : ℝ) * h)) :=
        (hsum1.trans (mul_le_mul_of_nonneg_left hcosh_sum (by positivity))).trans_eq (by ring)
    _ ≤ (2 * Real.pi * (1 + Real.arsinh (d / μ)) * (1 + 2 * d / μ)) * (n : ℝ) :=
        (mul_le_mul_of_nonneg_left (hgeom.trans (mul_le_mul_of_nonneg_left hexp_nh
          (by linarith))) (by positivity)).trans_eq (by ring)

/-- **Symmetric `(n, n)` DE-Sinc-Nyström convergence theorem** (Section 6.2). -/
theorem thm_deSinc_Nystrom_symm {m : ℕ} {d α β M_K c_y c_g : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hMK : 0 < M_K) (_hcy : 0 < c_y) (_hcg : 0 < c_g)
    {K : ℂ → Matrix (Fin m) (Fin m) ℂ} {y : Fin m → ℂ → ℂ} {g : ℂ → Fin m → ℂ} {r : Fin m → ℂ}
    (hK_diff : ∀ i j : Fin m, DifferentiableOn ℂ (fun z ↦ K z i j) (deDomainHol d))
    (hK_bd : ∀ i j : Fin m, ∀ z ∈ deDomainHol d, ‖K z i j‖ ≤ M_K)
    (hy_diff : ∀ i : Fin m, DifferentiableOn ℂ (y i) (deDomainHol d))
    (hy_bd : ∀ i : Fin m, ∀ z ∈ deDomainHol d,
      ‖y i z‖ ≤ c_y * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hg_diff : ∀ i : Fin m, DifferentiableOn ℂ (fun z ↦ g z i) (deDomainHol d))
    (hg_bd : ∀ i : Fin m, ∀ z ∈ deDomainHol d,
      ‖g z i‖ ≤ c_g * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hy_eq : ∀ i : Fin m, ∀ t : ℝ, 0 < t → y i (t : ℂ) = r i + ∫ s in (0 : ℝ)..t,
      ((∑ k : Fin m, K (s : ℂ) i k * y k (s : ℂ)) + g (s : ℂ) i)) :
    ∃ C > 0, ∃ CHat > 0, ∀ n : ℕ, 1 ≤ n →
      let μ := min α β; let h := deStep d μ n; let B := deSincNystromSystemMatrix K n n h
      IsUnit B.det → ∀ yNodes : ℤ → Fin m → ℂ,
        B *ᵥ deNystromVec n yNodes = deNystromRhs r g n n h → ∀ i : Fin m, ∀ t : ℝ, 0 < t →
          ‖y i (t : ℂ) - deSincNystromApprox r K g yNodes n n h t i‖ ≤
            (C + CHat * ‖B⁻¹‖) * Real.arsinh (d * (n : ℝ) / μ) *
              Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) := by
  let f : Fin m → ℂ → ℂ := fun i z ↦ (∑ k : Fin m, K z i k * y k z) + g z i
  have hf_diff : ∀ i : Fin m, DifferentiableOn ℂ (f i) (deDomainHol d) := fun i ↦
    (DifferentiableOn.fun_sum fun k _ ↦ (hK_diff i k).mul (hy_diff k)).add (hg_diff i)
  have hf_bd : ∀ i : Fin m, ∀ z ∈ deDomainHol d,
      ‖f i z‖ ≤ ((m : ℝ) * M_K * c_y + c_g) * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β :=
    fun i z hz ↦ by
      have hsum : ‖∑ k : Fin m, K z i k * y k z‖ ≤ (m : ℝ) * M_K * c_y *
          ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ M_K * (c_y *
          ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)) fun k _ ↦ ?_).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul]; ring))
        rw [norm_mul]; exact mul_le_mul (hK_bd i k z hz) (hy_bd k z hz) (norm_nonneg _) hMK.le
      exact (norm_add_le _ _).trans ((add_le_add hsum (hg_bd i z hz)).trans_eq (by ring))
  have h_indef := fun i : Fin m ↦ thm_deSinc_indef_symm hd0 hd
    (by positivity : 0 < (m : ℝ) * M_K * c_y + c_g) hα0 hα1 hβ0 (hf_diff i) (hf_bd i)
  let C_indef : ℝ := 1 + ∑ i : Fin m, (h_indef i).choose
  have hC_pos : 0 < C_indef := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ ↦
    (h_indef i).choose_spec.1.le)
  set μ := min α β; have hμ0 : 0 < μ := lt_min hα0 hβ0
  let C_phi : ℝ := 2 * Real.pi * (1 + Real.arsinh (d / μ)) * (1 + 2 * d / μ)
  have hC_phi_pos : 0 < C_phi := by
    have := (Real.arsinh_pos_iff.mpr (div_pos hd0 hμ0)).le; dsimp [C_phi]; positivity
  let CHat : ℝ := ((m : ℝ) * M_K * (1 + 2 / Real.pi) + 1) * C_indef * C_phi
  refine ⟨C_indef, hC_pos, CHat, by dsimp [CHat]; positivity, fun n hn hB yNodes hy_sol i t ht ↦ ?_⟩
  set h := deStep d μ n; set B := deSincNystromSystemMatrix K n n h
  have hh : 0 < h := deStep_pos hd0 hμ0 hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hars_pos : 0 < Real.arsinh (d * (n : ℝ) / μ) :=
    Real.arsinh_pos_iff.mpr (div_pos (mul_pos hd0 hn_pos) hμ0)
  set rate := Real.arsinh (d * (n : ℝ) / μ) *
    Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ))
  set E_indef := C_indef * (Real.arsinh (d * (n : ℝ) / μ) / (n : ℝ)) *
    Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ))
  let yExact : ℤ → Fin m → ℂ := fun j k ↦ y k (deTransform ((j : ℝ) * h))
  have hexact_err : ∀ k : Fin m, ∀ u : ℝ, 0 < u →
      ‖y k (u : ℂ) - deSincNystromApprox r K g yExact n n h u k‖ ≤ E_indef := fun k u hu ↦ by
    rw [show deSincNystromApprox r K g yExact n n h u k = r k + deSincIndefApprox (f k) n n h u by
      rw [deSincNystromApprox_eq, deSincIndefApprox_def], hy_eq k u hu, add_sub_add_left_eq_sub]
    have hi_le : (h_indef k).choose ≤ C_indef := (Finset.single_le_sum (fun j _ ↦
      (h_indef j).choose_spec.1.le) (Finset.mem_univ k)).trans (le_add_of_nonneg_left zero_le_one)
    exact ((h_indef k).choose_spec.2 n hn u hu).trans (by dsimp [E_indef]; gcongr)
  have hdiff_norm :
      ‖deNystromVec (N := n) n yExact - deNystromVec (N := n) n yNodes‖ ≤ ‖B⁻¹‖ * E_indef := by
    have hres : ‖B *ᵥ (deNystromVec n yExact - deNystromVec n yNodes)‖ ≤ E_indef := by
      refine (pi_norm_le_iff_of_nonneg (by dsimp [E_indef]; positivity)).mpr fun p ↦ ?_
      rw [Matrix.mulVec_sub, Pi.sub_apply, hy_sol, ← Pi.sub_apply (B *ᵥ deNystromVec n yExact),
        deSincNystrom_residual_eq_symm r K g yExact n hh p]
      dsimp [yExact]; push_cast; exact hexact_err p.1 _ (deTransform_pos _)
    rw [show deNystromVec (N := n) n yExact - deNystromVec (N := n) n yNodes = B⁻¹ *ᵥ (B *ᵥ
      (deNystromVec (N := n) n yExact - deNystromVec (N := n) n yNodes)) by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hB, Matrix.one_mulVec]]
    exact (Matrix.linfty_opNorm_mulVec B⁻¹ _).trans (mul_le_mul_of_nonneg_left hres (norm_nonneg _))
  have hnode_err : ∀ k : Fin m, ∀ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      ‖yExact j k - yNodes j k‖ ≤ ‖B⁻¹‖ * E_indef := fun k j hj ↦ by
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj
    let p2 : Fin (n + n + 1) := ⟨(j + (n : ℤ)).toNat, by omega⟩
    have hpt := (norm_le_pi_norm (deNystromVec (N := n) n yExact -
      deNystromVec (N := n) n yNodes) (k, p2)).trans hdiff_norm
    simpa only [Pi.sub_apply, deNystromVec_apply, show (p2.val : ℤ) - (n : ℤ) = j by
      dsimp [p2]; omega] using hpt
  have hpert_err : ‖deSincNystromApprox r K g yExact n n h t i -
      deSincNystromApprox r K g yNodes n n h t i‖ ≤ CHat * ‖B⁻¹‖ * rate := by
    have hsub_eq : deSincNystromApprox r K g yExact n n h t i -
        deSincNystromApprox r K g yNodes n n h t i = ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (∑ k : Fin m, K (deTransform ((j : ℝ) * h)) i k * (yExact j k - yNodes j k)) *
          ((deTransformDeriv ((j : ℝ) * h) : ℂ) * (sincIndefInt j h (deInv t) : ℂ)) := by
      simp only [deSincNystromApprox_eq, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← sub_mul, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      congr 1; simp_rw [← mul_sub]
    have hterm_bd : ∀ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        ‖(∑ k : Fin m, K (deTransform ((j : ℝ) * h)) i k * (yExact j k - yNodes j k)) *
          ((deTransformDeriv ((j : ℝ) * h) : ℂ) * (sincIndefInt j h (deInv t) : ℂ))‖ ≤
          ((m : ℝ) * M_K * (1 + 2 / Real.pi) * (‖B⁻¹‖ * E_indef)) *
            (h * deTransformDeriv ((j : ℝ) * h)) := fun j hj ↦ by
      have hKsum : ‖∑ k : Fin m, K (deTransform ((j : ℝ) * h)) i k * (yExact j k - yNodes j k)‖ ≤
          (m : ℝ) * M_K * (‖B⁻¹‖ * E_indef) := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ M_K * (‖B⁻¹‖ * E_indef))
          fun k _ ↦ ?_).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]; ring))
        rw [norm_mul]; exact mul_le_mul (hK_bd i k _ (ofReal_mem_deDomainHol hd0
          (deTransform_pos _))) (hnode_err k j hj) (norm_nonneg _) hMK.le
      have hwt : ‖(deTransformDeriv ((j : ℝ) * h) : ℂ) * (sincIndefInt j h (deInv t) : ℂ)‖ ≤
          (1 + 2 / Real.pi) * (h * deTransformDeriv ((j : ℝ) * h)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (deTransformDeriv_pos _).le,
          Complex.norm_real, Real.norm_eq_abs, sincIndefInt_eq, abs_mul, abs_of_pos hh]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Approximation.abs_one_half_add_sineIntegral_div_pi_le _) hh.le)
          (deTransformDeriv_pos _).le).trans_eq (by ring)
      rw [norm_mul]; exact (mul_le_mul hKsum hwt (norm_nonneg _)
        (by dsimp [E_indef]; positivity)).trans_eq (by ring)
    calc ‖deSincNystromApprox r K g yExact n n h t i - deSincNystromApprox r K g yNodes n n h t i‖
        ≤ ((m : ℝ) * M_K * (1 + 2 / Real.pi) * (‖B⁻¹‖ * E_indef)) *
            ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), h * deTransformDeriv ((j : ℝ) * h) := by
          rw [hsub_eq, Finset.mul_sum]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_bd)
      _ ≤ ((m : ℝ) * M_K * (1 + 2 / Real.pi) * (‖B⁻¹‖ * E_indef)) * (C_phi * (n : ℝ)) := by
          have := sum_deStep_mul_deTransformDeriv_symm_le hd0 hμ0 hn
          dsimp [E_indef] at *; gcongr
      _ = ((m : ℝ) * M_K * (1 + 2 / Real.pi)) * C_indef * C_phi * ‖B⁻¹‖ * rate := by
          dsimp [E_indef, rate]; field_simp [hn_pos.ne']
      _ ≤ CHat * ‖B⁻¹‖ * rate := by
          dsimp [CHat, rate]; gcongr; exact le_add_of_nonneg_right zero_le_one
  have hE_le_rate : E_indef ≤ C_indef * rate := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_self hars_pos.le (by exact_mod_cast hn)) hC_pos.le)
    (Real.exp_pos _).le).trans_eq (by dsimp [rate]; ring)
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ((hexact_err i t ht).trans
    hE_le_rate) hpert_err)).trans_eq (by dsimp [rate]; ring)

/-- ODE-hypothesis form of `thm_deSinc_Nystrom_symm` (Section 6.2). -/
theorem thm_deSinc_Nystrom_symm_of_ode {m : ℕ} {d α β M_K c_y c_g : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hMK : 0 < M_K) (hcy : 0 < c_y) (hcg : 0 < c_g)
    {K : ℂ → Matrix (Fin m) (Fin m) ℂ} {y : Fin m → ℂ → ℂ} {g : ℂ → Fin m → ℂ} {r : Fin m → ℂ}
    (hK_diff : ∀ i j : Fin m, DifferentiableOn ℂ (fun z ↦ K z i j) (deDomainHol d))
    (hK_bd : ∀ i j : Fin m, ∀ z ∈ deDomainHol d, ‖K z i j‖ ≤ M_K)
    (hy_diff : ∀ i : Fin m, DifferentiableOn ℂ (y i) (deDomainHol d))
    (hy_bd : ∀ i : Fin m, ∀ z ∈ deDomainHol d,
      ‖y i z‖ ≤ c_y * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hg_diff : ∀ i : Fin m, DifferentiableOn ℂ (fun z ↦ g z i) (deDomainHol d))
    (hg_bd : ∀ i : Fin m, ∀ z ∈ deDomainHol d,
      ‖g z i‖ ≤ c_g * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hy_cont : ∀ i : Fin m, ContinuousOn (fun t : ℝ ↦ y i (t : ℂ)) (Set.Ici 0))
    (hy_init : ∀ i : Fin m, y i 0 = r i)
    (hy_ode : ∀ i : Fin m, ∀ t : ℝ, 0 < t → HasDerivAt (fun s : ℝ ↦ y i (s : ℂ))
      ((∑ k : Fin m, K (t : ℂ) i k * y k (t : ℂ)) + g (t : ℂ) i) t) :
    ∃ C > 0, ∃ CHat > 0, ∀ n : ℕ, 1 ≤ n →
      let μ := min α β; let h := deStep d μ n; let B := deSincNystromSystemMatrix K n n h
      IsUnit B.det → ∀ yNodes : ℤ → Fin m → ℂ,
        B *ᵥ deNystromVec n yNodes = deNystromRhs r g n n h → ∀ i : Fin m, ∀ t : ℝ, 0 < t →
          ‖y i (t : ℂ) - deSincNystromApprox r K g yNodes n n h t i‖ ≤
            (C + CHat * ‖B⁻¹‖) * Real.arsinh (d * (n : ℝ) / μ) *
              Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) :=
  thm_deSinc_Nystrom_symm hd0 hd hα0 hα1 hβ0 hMK hcy hcg hK_diff hK_bd hy_diff hy_bd hg_diff hg_bd
    (volterra_eq_of_ode_de hd0 hα0 hα1 hβ0 hMK hcy hcg
      hK_diff hK_bd hy_diff hy_bd hg_diff hg_bd hy_cont hy_init hy_ode)

/-- Uniform $\max_{1 \le i \le m} \sup_{t \in (0, \infty)}$ form of `thm_deSinc_Nystrom_symm`. -/
theorem thm_deSinc_Nystrom_symm_max_sSup {m : ℕ} (hm : 0 < m) {d α β M_K c_y c_g : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hMK : 0 < M_K) (hcy : 0 < c_y) (hcg : 0 < c_g)
    {K : ℂ → Matrix (Fin m) (Fin m) ℂ} {y : Fin m → ℂ → ℂ} {g : ℂ → Fin m → ℂ} {r : Fin m → ℂ}
    (hK_diff : ∀ i j : Fin m, DifferentiableOn ℂ (fun z ↦ K z i j) (deDomainHol d))
    (hK_bd : ∀ i j : Fin m, ∀ z ∈ deDomainHol d, ‖K z i j‖ ≤ M_K)
    (hy_diff : ∀ i : Fin m, DifferentiableOn ℂ (y i) (deDomainHol d))
    (hy_bd : ∀ i : Fin m, ∀ z ∈ deDomainHol d,
      ‖y i z‖ ≤ c_y * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hg_diff : ∀ i : Fin m, DifferentiableOn ℂ (fun z ↦ g z i) (deDomainHol d))
    (hg_bd : ∀ i : Fin m, ∀ z ∈ deDomainHol d,
      ‖g z i‖ ≤ c_g * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hy_eq : ∀ i : Fin m, ∀ t : ℝ, 0 < t → y i (t : ℂ) = r i + ∫ s in (0 : ℝ)..t,
      ((∑ k : Fin m, K (s : ℂ) i k * y k (s : ℂ)) + g (s : ℂ) i)) :
    ∃ C > 0, ∃ CHat > 0, ∀ n : ℕ, 1 ≤ n →
      let μ := min α β; let h := deStep d μ n; let B := deSincNystromSystemMatrix K n n h
      IsUnit B.det → ∀ yNodes : ℤ → Fin m → ℂ,
        B *ᵥ deNystromVec n yNodes = deNystromRhs r g n n h →
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
          (fun i ↦ sSup (Set.range fun t : Set.Ioi (0 : ℝ) ↦
            ‖y i (t : ℂ) - deSincNystromApprox r K g yNodes n n h t.1 i‖)) ≤
          (C + CHat * ‖B⁻¹‖) * Real.arsinh (d * (n : ℝ) / μ) *
            Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) := by
  obtain ⟨C, hC_pos, CHat, hCHat_pos, hpt⟩ := thm_deSinc_Nystrom_symm hd0 hd hα0 hα1 hβ0 hMK hcy
    hcg hK_diff hK_bd hy_diff hy_bd hg_diff hg_bd hy_eq
  exact ⟨C, hC_pos, CHat, hCHat_pos, fun n hn hB yNodes hy_sol ↦ Finset.sup'_le _ _ fun i _ ↦
    csSup_le ⟨_, ⟨⟨1, zero_lt_one⟩, rfl⟩⟩ (Set.forall_mem_range.mpr fun t ↦
      hpt n hn hB yNodes hy_sol i t.1 t.2)⟩

/-! ### 3. Symmetric `(n, n)` DE-Sinc-Collocation Convergence (Section 6.2) -/

private lemma hoelder_exponent_normalize_symm {m : ℕ} {d α β H : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hα0 : 0 < α) (hβ0 : 0 < β) (hH : 0 < H)
    {y : Fin m → ℂ → ℂ} {r : Fin m → ℂ}
    (hy_r : ∀ i : Fin m, ∀ z ∈ deDomainHol d, ‖y i z - r i‖ ≤ H * ‖z‖ ^ α)
    (hy_exp : ∀ i : Fin m, ∀ z ∈ deDomainHol d, ‖y i z‖ ≤ H * ‖Complex.exp (-z)‖ ^ β) :
    ∃ H' > 0,
      (∀ i : Fin m, ∀ z ∈ deDomainHol d, ‖y i z - r i‖ ≤ H' * ‖z‖ ^ min α β) ∧
      (∀ i : Fin m, ∀ z ∈ deDomainHol d, ‖y i z‖ ≤ H' * ‖Complex.exp (-z)‖ ^ min α β) := by
  set μ := min α β; have hμ0 : 0 < μ := lt_min hα0 hβ0
  have hsin_pos : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith)
  have hsin_lt : Real.sin d < 1 := by
    simpa [Real.sin_pi_div_two] using
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := d) (by linarith [Real.pi_pos]) le_rfl hd
  have hcos_pos : 0 < Real.cos ((Real.pi / 2) * Real.sin d) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hsin_pos],
      by nlinarith [Real.pi_pos, hsin_lt]⟩
  let M_e : ℝ := 1 / Real.cos ((Real.pi / 2) * Real.sin d)
  have hMe1 : 1 ≤ M_e := one_le_one_div hcos_pos (Real.cos_le_one _)
  have hMe_bmu : 1 ≤ M_e ^ (β - μ) := Real.one_le_rpow hMe1 (sub_nonneg.mpr (min_le_right α β))
  let R_sum : ℝ := ∑ i : Fin m, ‖r i‖
  let H' : ℝ := H * M_e ^ (β - μ) + H * M_e ^ β + R_sum
  have hH_le : H ≤ H' := by
    have h1 : H ≤ H * M_e ^ (β - μ) := le_mul_of_one_le_right hH.le hMe_bmu
    have h2 : 0 ≤ H * M_e ^ β + R_sum := by
      have : 0 ≤ R_sum := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      positivity
    dsimp [H']; linarith
  have hexp_all : ∀ i : Fin m, ∀ z ∈ deDomainHol d, ‖y i z‖ ≤ H' * ‖Complex.exp (-z)‖ ^ μ :=
    fun i z hz ↦ by
      have hexp_pos : 0 < ‖Complex.exp (-z)‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
      have hpow : ‖Complex.exp (-z)‖ ^ β =
          ‖Complex.exp (-z)‖ ^ (β - μ) * ‖Complex.exp (-z)‖ ^ μ := by
        rw [← Real.rpow_add hexp_pos, sub_add_cancel]
      have hbd : ‖Complex.exp (-z)‖ ^ (β - μ) ≤ M_e ^ (β - μ) :=
        Real.rpow_le_rpow (norm_nonneg _) (norm_exp_neg_le_of_mem_deDomainHol hd0 hd hz)
          (sub_nonneg.mpr (min_le_right α β))
      have h1 : ‖y i z‖ ≤ (H * M_e ^ (β - μ)) * ‖Complex.exp (-z)‖ ^ μ := by
        calc ‖y i z‖ ≤ H * ‖Complex.exp (-z)‖ ^ β := hy_exp i z hz
          _ = H * ‖Complex.exp (-z)‖ ^ (β - μ) * ‖Complex.exp (-z)‖ ^ μ := by rw [hpow]; ring
          _ ≤ (H * M_e ^ (β - μ)) * ‖Complex.exp (-z)‖ ^ μ := by gcongr
      have hHmu_le : H * M_e ^ (β - μ) ≤ H' := by
        have hRnn : 0 ≤ R_sum := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        have hHMb : 0 ≤ H * M_e ^ β := by positivity
        dsimp [H']; linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hHmu_le (Real.rpow_nonneg (norm_nonneg _) _))
  refine ⟨H', lt_of_lt_of_le hH hH_le, fun i z hz ↦ ?_, hexp_all⟩
  rcases le_or_gt ‖z‖ 1 with hz1 | hz1
  · have hpow : ‖z‖ ^ α ≤ ‖z‖ ^ μ := by
      rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hzpos
      · rw [← hz0, Real.zero_rpow hα0.ne', Real.zero_rpow hμ0.ne']
      · exact Real.rpow_le_rpow_of_exponent_ge hzpos hz1 (min_le_left α β)
    exact (hy_r i z hz).trans (mul_le_mul hH_le hpow (by positivity) (hH.le.trans hH_le))
  · have hzmu : 1 ≤ ‖z‖ ^ μ := Real.one_le_rpow hz1.le hμ0.le
    have hri : ‖r i‖ ≤ R_sum := Finset.single_le_sum (fun k _ ↦ norm_nonneg (r k))
      (Finset.mem_univ i)
    have h1 : ‖y i z‖ ≤ H * M_e ^ β := (hy_exp i z hz).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (norm_exp_neg_le_of_mem_deDomainHol hd0 hd hz)
        hβ0.le) hH.le)
    have h2 : ‖y i z - r i‖ ≤ H' := by
      have htri : ‖y i z - r i‖ ≤ ‖y i z‖ + ‖r i‖ := norm_sub_le _ _
      have hHM : 0 ≤ H * M_e ^ (β - μ) := by positivity
      dsimp [H']; linarith
    exact h2.trans (le_mul_of_one_le_right (hH.le.trans hH_le) hzmu)

/-- **Symmetric `(n, n)` DE-Sinc-collocation convergence theorem**
(`\label{thm:DE-Sinc-collocation}`, matching Section 6.2 `∑ k ∈ Finset.Icc (-n) n` and
`deSincCollocation_error_decomp`): for all `0 < α ≤ 1` and `β > 0`, `deSincCollocationApprox`
with symmetric truncation `(n, n)` converges at rate
`O((C + CHat * ‖B⁻¹‖) * arsinh(d n / μ) * log(n + 1) * exp(-π d n / arsinh(d n / μ)))`. -/
theorem thm_deSinc_collocation_symm {m : ℕ} {d α β M_K c_y c_g H : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hMK : 0 < M_K) (hcy : 0 < c_y) (hcg : 0 < c_g) (hH : 0 < H)
    {K : ℂ → Matrix (Fin m) (Fin m) ℂ} {y : Fin m → ℂ → ℂ} {g : ℂ → Fin m → ℂ} {r : Fin m → ℂ}
    (hK_diff : ∀ i j : Fin m, DifferentiableOn ℂ (fun z ↦ K z i j) (deDomainHol d))
    (hK_bd : ∀ i j : Fin m, ∀ z ∈ deDomainHol d, ‖K z i j‖ ≤ M_K)
    (hy_diff : ∀ i : Fin m, DifferentiableOn ℂ (y i) (deDomainHol d))
    (hy_bd : ∀ i : Fin m, ∀ z ∈ deDomainHol d,
      ‖y i z‖ ≤ c_y * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hg_diff : ∀ i : Fin m, DifferentiableOn ℂ (fun z ↦ g z i) (deDomainHol d))
    (hg_bd : ∀ i : Fin m, ∀ z ∈ deDomainHol d,
      ‖g z i‖ ≤ c_g * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hy_eq : ∀ i : Fin m, ∀ t : ℝ, 0 < t → y i (t : ℂ) = r i + ∫ s in (0 : ℝ)..t,
      ((∑ k : Fin m, K (s : ℂ) i k * y k (s : ℂ)) + g (s : ℂ) i))
    (hy_r : ∀ i : Fin m, ∀ z ∈ deDomainHol d, ‖y i z - r i‖ ≤ H * ‖z‖ ^ α)
    (hy_exp : ∀ i : Fin m, ∀ z ∈ deDomainHol d, ‖y i z‖ ≤ H * ‖Complex.exp (-z)‖ ^ β) :
    ∃ C > 0, ∃ CHat > 0, ∀ n : ℕ, 1 ≤ n →
      let μ := min α β; let h := deStep d μ n; let B := deSincNystromSystemMatrix K n n h
      IsUnit B.det → ∀ yNodes : ℤ → Fin m → ℂ,
        B *ᵥ deNystromVec n yNodes = deNystromRhs r g n n h → ∀ i : Fin m, ∀ t : ℝ, 0 < t →
          ‖y i (t : ℂ) - deSincCollocationApprox r K g yNodes n n h t i‖ ≤
            (C + CHat * ‖B⁻¹‖) * Real.arsinh (d * (n : ℝ) / μ) * Real.log ((n : ℝ) + 1) *
              Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) := by
  set μ := min α β; have hμ0 : 0 < μ := lt_min hα0 hβ0
  have hμ1 : μ ≤ 1 := (min_le_left α β).trans hα1
  obtain ⟨C_n, hC_n_pos, CHat_n, hCHat_n_pos, hnys⟩ := thm_deSinc_Nystrom_symm hd0 hd hα0 hα1 hβ0
    hMK hcy hcg hK_diff hK_bd hy_diff hy_bd hg_diff hg_bd hy_eq
  obtain ⟨H', hH'_pos, hy_r', hy_exp'⟩ :=
    hoelder_exponent_normalize_symm hd0 hd hα0 hβ0 hH hy_r hy_exp
  have hsin_pos : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith)
  have hsin_lt : Real.sin d < 1 := by
    simpa [Real.sin_pi_div_two] using
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := d) (by linarith [Real.pi_pos]) le_rfl hd
  have hcos_pos : 0 < Real.cos ((Real.pi / 2) * Real.sin d) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hsin_pos],
      by nlinarith [Real.pi_pos, hsin_lt]⟩
  have hcD_pos : 0 < cD d / Real.log (1 + cD d) := by
    have hc1 : 1 < cD d := by rw [cD_def]; linarith [one_div_pos.mpr hcos_pos]
    exact div_pos (by linarith) (Real.log_pos (by linarith))
  have hcosd : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hd⟩
  have hars_d : 0 < Real.arsinh (d / μ) := Real.arsinh_pos_iff.mpr (div_pos hd0 hμ0)
  have h1m : 0 < 1 - Real.exp (-2 * Real.pi * d / Real.arsinh (d / μ)) := by
    have hlt : Real.exp (-2 * Real.pi * d / Real.arsinh (d / μ)) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos, hd0]) hars_d)
    linarith
  have hconst_pos : 0 < deSincConstExact 1 d μ := by rw [deSincConstExact_def]; positivity
  let C_bd : ℝ := (H' / Real.cos ((Real.pi / 2) * Real.sin d) ^ (1 - μ)) *
    ((cD d / Real.log (1 + cD d)) ^ μ + 1) * deSincConstExact 1 d μ
  have hC_bd_pos : 0 < C_bd := by dsimp [C_bd]; positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hγ_pos : 0 < Real.eulerMascheroniConstant := by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  let K_st : ℝ := ((Real.pi + 6 + 4 * Real.eulerMascheroniConstant) / Real.pi) / Real.log 2 +
    4 / Real.pi
  have hK_st_pos : 0 < K_st := by dsimp [K_st]; positivity
  refine ⟨C_bd / (Real.arsinh (d / μ) * Real.log 2) + K_st * C_n,
    by positivity, K_st * CHat_n, by positivity, ?_⟩
  intro n hn; dsimp only
  set h := deStep d (min α β) n; set B := deSincNystromSystemMatrix K n n h
  intro hB yNodes hsys i t ht
  have hh : 0 < h := deStep_pos hd0 hμ0 hn
  have hars_pos : 0 < Real.arsinh (d * (n : ℝ) / μ) :=
    Real.arsinh_pos_iff.mpr (div_pos (mul_pos hd0 (Nat.cast_pos.mpr hn)) hμ0)
  set S := Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ))
  set R_ars := Real.arsinh (d * (n : ℝ) / μ) * S
  have hS_nn : 0 ≤ S := (Real.exp_pos _).le
  have hR_nn : 0 ≤ R_ars := mul_nonneg hars_pos.le hS_nn
  set E_nys := (C_n + CHat_n * ‖B⁻¹‖) * R_ars
  have hE_nys_nn : 0 ≤ E_nys := by dsimp [E_nys]; positivity
  have hnys_pt : ∀ s : ℝ, 0 < s →
      ‖y i (s : ℂ) - deSincNystromApprox r K g yNodes n n h s i‖ ≤ E_nys := fun s hs ↦ by
    have h1 := hnys n hn hB yNodes hsys i s hs
    simpa [h, B, E_nys, R_ars, S, μ, mul_assoc] using h1
  have hp_bd : ‖deSincCollocationLimit r K g yNodes n n h i - 0‖ ≤ E_nys :=
    norm_sub_deSincCollocationLimit_le r K g yNodes n n hh y hβ0 i hnys_pt
      (fun s hs ↦ hy_exp i (s : ℂ) (ofReal_mem_deDomainHol hd0 hs))
  have hyNodes_bd : ∀ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      ‖yNodes j i - y i (deTransform ((j : ℝ) * h))‖ ≤ E_nys := fun j hj ↦ by
    have hcol := (deNystrom_system_iff_collocation r K g yNodes n n hh).mp hsys i j hj
    rw [hcol, norm_sub_rev]
    exact hnys_pt (deTransform ((j : ℝ) * h)) (deTransform_pos _)
  have hdecomp := deSincCollocation_error_decomp hn hα0 hβ0 hd0 rfl y 0 r K g yNodes i
    hyNodes_bd hp_bd ht
  have hbd_i : ‖y i (t : ℂ) - deSincBoundaryApprox (y i) 0 (r i) n h t‖ ≤ C_bd * S := by
    have hy_r'' : ∀ z ∈ deDomainHol d, ‖y i z - r i‖ ≤ H' * ‖z‖ ^ μ := hy_r' i
    have hy_exp'' : ∀ z ∈ deDomainHol d, ‖y i z - 0‖ ≤ H' * ‖Complex.exp (-z)‖ ^ μ :=
      fun z hz ↦ by simpa only [sub_zero] using hy_exp' i z hz
    simpa [h, C_bd, S] using
      thm_deSinc_boundary_hoelder hd0 hd hH'_pos hμ0 hμ1 (hy_diff i) hy_r'' hy_exp'' hn ht
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hars_div : 1 ≤ Real.arsinh (d * (n : ℝ) / μ) / Real.arsinh (d / μ) :=
    (one_le_div hars_d).mpr (Real.arsinh_strictMono.monotone
      (div_le_div_of_nonneg_right (le_mul_of_one_le_right hd0.le hn1) hμ0.le))
  have hlog_div : 1 ≤ Real.log ((n : ℝ) + 1) / Real.log 2 :=
    (one_le_div hlog2_pos).mpr (Real.log_le_log (by norm_num) (by linarith))
  have h1_le : C_bd * S ≤
      (C_bd / (Real.arsinh (d / μ) * Real.log 2)) * Real.log ((n : ℝ) + 1) * R_ars := by
    have hmul : 1 ≤ (Real.arsinh (d * (n : ℝ) / μ) / Real.arsinh (d / μ)) *
        (Real.log ((n : ℝ) + 1) / Real.log 2) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left hmul hC_bd_pos.le
    rw [mul_one] at h2
    exact (mul_le_mul_of_nonneg_right h2 hS_nn).trans_eq
      (by dsimp [R_ars]; field_simp [hars_d.ne', hlog2_pos.ne'])
  have hst_le : 1 + (6 + 4 * Real.eulerMascheroniConstant + 4 * Real.log ((n : ℝ) + 1)) /
      Real.pi ≤ K_st * Real.log ((n : ℝ) + 1) := by
    have hc_nn : 0 ≤ (Real.pi + 6 + 4 * Real.eulerMascheroniConstant) / Real.pi := by positivity
    calc 1 + (6 + 4 * Real.eulerMascheroniConstant + 4 * Real.log ((n : ℝ) + 1)) / Real.pi
        = (Real.pi + 6 + 4 * Real.eulerMascheroniConstant) / Real.pi * 1 +
            (4 / Real.pi) * Real.log ((n : ℝ) + 1) := by field_simp [Real.pi_ne_zero]; ring
      _ ≤ (Real.pi + 6 + 4 * Real.eulerMascheroniConstant) / Real.pi *
            (Real.log ((n : ℝ) + 1) / Real.log 2) +
            (4 / Real.pi) * Real.log ((n : ℝ) + 1) := by gcongr
      _ = K_st * Real.log ((n : ℝ) + 1) := by dsimp [K_st]; ring
  have h3_le : (1 + (6 + 4 * Real.eulerMascheroniConstant + 4 * Real.log ((n : ℝ) + 1)) /
      Real.pi) * E_nys ≤ K_st * Real.log ((n : ℝ) + 1) * E_nys :=
    mul_le_mul_of_nonneg_right hst_le hE_nys_nn
  exact (hdecomp.trans (add_le_add hbd_i h3_le)).trans
    ((add_le_add h1_le le_rfl).trans_eq (by dsimp [E_nys, R_ars]; ring))

/-- ODE-hypothesis form of `thm_deSinc_collocation_symm` (Section 6.2). -/
theorem thm_deSinc_collocation_symm_of_ode {m : ℕ} {d α β M_K c_y c_g H : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hMK : 0 < M_K) (hcy : 0 < c_y) (hcg : 0 < c_g) (hH : 0 < H)
    {K : ℂ → Matrix (Fin m) (Fin m) ℂ} {y : Fin m → ℂ → ℂ} {g : ℂ → Fin m → ℂ} {r : Fin m → ℂ}
    (hK_diff : ∀ i j : Fin m, DifferentiableOn ℂ (fun z ↦ K z i j) (deDomainHol d))
    (hK_bd : ∀ i j : Fin m, ∀ z ∈ deDomainHol d, ‖K z i j‖ ≤ M_K)
    (hy_diff : ∀ i : Fin m, DifferentiableOn ℂ (y i) (deDomainHol d))
    (hy_bd : ∀ i : Fin m, ∀ z ∈ deDomainHol d,
      ‖y i z‖ ≤ c_y * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hg_diff : ∀ i : Fin m, DifferentiableOn ℂ (fun z ↦ g z i) (deDomainHol d))
    (hg_bd : ∀ i : Fin m, ∀ z ∈ deDomainHol d,
      ‖g z i‖ ≤ c_g * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hy_cont : ∀ i : Fin m, ContinuousOn (fun t : ℝ ↦ y i (t : ℂ)) (Set.Ici 0))
    (hy_init : ∀ i : Fin m, y i 0 = r i)
    (hy_ode : ∀ i : Fin m, ∀ t : ℝ, 0 < t → HasDerivAt (fun s : ℝ ↦ y i (s : ℂ))
      ((∑ k : Fin m, K (t : ℂ) i k * y k (t : ℂ)) + g (t : ℂ) i) t)
    (hy_r : ∀ i : Fin m, ∀ z ∈ deDomainHol d, ‖y i z - r i‖ ≤ H * ‖z‖ ^ α)
    (hy_exp : ∀ i : Fin m, ∀ z ∈ deDomainHol d, ‖y i z‖ ≤ H * ‖Complex.exp (-z)‖ ^ β) :
    ∃ C > 0, ∃ CHat > 0, ∀ n : ℕ, 1 ≤ n →
      let μ := min α β; let h := deStep d μ n; let B := deSincNystromSystemMatrix K n n h
      IsUnit B.det → ∀ yNodes : ℤ → Fin m → ℂ,
        B *ᵥ deNystromVec n yNodes = deNystromRhs r g n n h → ∀ i : Fin m, ∀ t : ℝ, 0 < t →
          ‖y i (t : ℂ) - deSincCollocationApprox r K g yNodes n n h t i‖ ≤
            (C + CHat * ‖B⁻¹‖) * Real.arsinh (d * (n : ℝ) / μ) * Real.log ((n : ℝ) + 1) *
              Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) :=
  thm_deSinc_collocation_symm hd0 hd hα0 hα1 hβ0 hMK hcy hcg hH hK_diff hK_bd hy_diff hy_bd
    hg_diff hg_bd (volterra_eq_of_ode_de hd0 hα0 hα1 hβ0 hMK hcy hcg hK_diff hK_bd hy_diff
      hy_bd hg_diff hg_bd hy_cont hy_init hy_ode) hy_r hy_exp

/-- Uniform $\max_{1 \le i \le m} \sup_{t \in (0, \infty)}$ form of `thm_deSinc_collocation_symm`
(Section 6.2). -/
theorem thm_deSinc_collocation_symm_max_sSup {m : ℕ} (hm : 0 < m) {d α β M_K c_y c_g H : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hMK : 0 < M_K) (hcy : 0 < c_y) (hcg : 0 < c_g) (hH : 0 < H)
    {K : ℂ → Matrix (Fin m) (Fin m) ℂ} {y : Fin m → ℂ → ℂ} {g : ℂ → Fin m → ℂ} {r : Fin m → ℂ}
    (hK_diff : ∀ i j : Fin m, DifferentiableOn ℂ (fun z ↦ K z i j) (deDomainHol d))
    (hK_bd : ∀ i j : Fin m, ∀ z ∈ deDomainHol d, ‖K z i j‖ ≤ M_K)
    (hy_diff : ∀ i : Fin m, DifferentiableOn ℂ (y i) (deDomainHol d))
    (hy_bd : ∀ i : Fin m, ∀ z ∈ deDomainHol d,
      ‖y i z‖ ≤ c_y * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hg_diff : ∀ i : Fin m, DifferentiableOn ℂ (fun z ↦ g z i) (deDomainHol d))
    (hg_bd : ∀ i : Fin m, ∀ z ∈ deDomainHol d,
      ‖g z i‖ ≤ c_g * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hy_eq : ∀ i : Fin m, ∀ t : ℝ, 0 < t → y i (t : ℂ) = r i + ∫ s in (0 : ℝ)..t,
      ((∑ k : Fin m, K (s : ℂ) i k * y k (s : ℂ)) + g (s : ℂ) i))
    (hy_r : ∀ i : Fin m, ∀ z ∈ deDomainHol d, ‖y i z - r i‖ ≤ H * ‖z‖ ^ α)
    (hy_exp : ∀ i : Fin m, ∀ z ∈ deDomainHol d, ‖y i z‖ ≤ H * ‖Complex.exp (-z)‖ ^ β) :
    ∃ C > 0, ∃ CHat > 0, ∀ n : ℕ, 1 ≤ n →
      let μ := min α β; let h := deStep d μ n; let B := deSincNystromSystemMatrix K n n h
      IsUnit B.det → ∀ yNodes : ℤ → Fin m → ℂ,
        B *ᵥ deNystromVec n yNodes = deNystromRhs r g n n h →
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
          (fun i ↦ sSup (Set.range fun t : Set.Ioi (0 : ℝ) ↦
            ‖y i (t.1 : ℂ) - deSincCollocationApprox r K g yNodes n n h t.1 i‖)) ≤
          (C + CHat * ‖B⁻¹‖) * Real.arsinh (d * (n : ℝ) / μ) * Real.log ((n : ℝ) + 1) *
            Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) := by
  obtain ⟨C, hC_pos, CHat, hCHat_pos, hpt⟩ := thm_deSinc_collocation_symm hd0 hd hα0 hα1 hβ0
    hMK hcy hcg hH hK_diff hK_bd hy_diff hy_bd hg_diff hg_bd hy_eq hy_r hy_exp
  refine ⟨C, hC_pos, CHat, hCHat_pos, fun n hn hB yNodes hsys ↦ Finset.sup'_le _ _ fun i _ ↦
    csSup_le ⟨_, ⟨⟨1, zero_lt_one⟩, rfl⟩⟩ (Set.forall_mem_range.mpr fun t ↦ ?_)⟩
  have h1 := hpt n hn; dsimp only at h1
  exact h1 hB yNodes hsys i t.1 t.2

/-! ### 4. Standing-Hypothesis Non-Vacuity Witness -/

/-- Coupled `m = 1` symmetric `(n, n)` non-vacuity witness for
`thm_deSinc_collocation_symm_of_ode`: `y(t) = e^{-t}` solves
`y'(t) = -(1/20) e^{-t} y(t) + (-e^{-t} + (1/20) e^{-2t})`, `y(0) = 1` on `[0, ∞)` with all
`deDomainHol (1 / 2)` analyticity and Hölder decay assumptions (`α = 1`, `β = 1`, `d = 1 / 2`),
`IsUnit B.det` holds for all `n ≥ 1`, and symmetric `deSincCollocationApprox` converges at rate
`O((C + CHat * ‖B⁻¹‖) * arsinh((1/2) n) * log(n + 1) * exp(-π (1/2) n / arsinh((1/2) n)))`. -/
theorem deSincCollocationSymm_witness :
    let K : ℂ → Matrix (Fin 1) (Fin 1) ℂ := fun z _ _ ↦ -(1 / 20 : ℂ) * Complex.exp (-z)
    let y : Fin 1 → ℂ → ℂ := fun _ z ↦ Complex.exp (-z)
    let g : ℂ → Fin 1 → ℂ := fun z _ ↦ -Complex.exp (-z) + (1 / 20 : ℂ) * Complex.exp (-(2 * z))
    let r : Fin 1 → ℂ := fun _ ↦ 1
    ∃ C > 0, ∃ CHat > 0, ∀ n : ℕ, 1 ≤ n →
      let h := deStep (1 / 2) 1 n; let B := deSincNystromSystemMatrix K n n h
      IsUnit B.det ∧ ∀ t : ℝ, 0 < t →
        ‖y 0 (t : ℂ) -
            deSincCollocationApprox r K g (deNystromSol r K g n n h) n n h t 0‖ ≤
          (C + CHat * ‖B⁻¹‖) * Real.arsinh ((1 / 2 : ℝ) * (n : ℝ)) * Real.log ((n : ℝ) + 1) *
            Real.exp (-Real.pi * (1 / 2 : ℝ) * (n : ℝ) /
              Real.arsinh ((1 / 2 : ℝ) * (n : ℝ))) := by
  intro K y g r
  have hd0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hd : (1 / 2 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hcos_ge : (1 / 2 : ℝ) < Real.cos ((Real.pi / 2) * Real.sin (1 / 2)) := by
    have hsin_nn : 0 ≤ Real.sin (1 / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_gt_three])
    simpa [Real.cos_pi_div_three] using Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, Real.sin_le (by norm_num : (0 : ℝ) ≤
        1 / 2)] : (Real.pi / 2) * Real.sin (1 / 2) < Real.pi / 3)
  have hexp_dom : ∀ z ∈ deDomainHol (1 / 2), ‖Complex.exp (-z)‖ ≤ 2 := fun z hz ↦
    (norm_exp_neg_le_of_mem_deDomainHol hd0 hd hz).trans
      (by rw [div_le_iff₀ (by linarith)]; linarith)
  have h120 : ‖(1 / 20 : ℂ)‖ = 1 / 20 := by rw [norm_div, norm_one]; norm_num
  have hK_bd : ∀ i j : Fin 1, ∀ z ∈ deDomainHol (1 / 2), ‖K z i j‖ ≤ 1 / 10 := fun _ _ z hz ↦ by
    dsimp [K]; rw [norm_mul, norm_neg, h120]; linarith [hexp_dom z hz]
  have hg_bd : ∀ i : Fin 1, ∀ z ∈ deDomainHol (1 / 2),
      ‖g z i‖ ≤ (11 / 10 : ℝ) * ‖z / (1 + z)‖ ^ ((1 : ℝ) - 1) * ‖Complex.exp (-z)‖ ^ (1 : ℝ) :=
    fun _ z hz ↦ by
      simp only [sub_self, Real.rpow_zero, mul_one, Real.rpow_one]
      have h2 : Complex.exp (-(2 * z)) = Complex.exp (-z) * Complex.exp (-z) := by
        rw [← Complex.exp_add]; congr 1; ring
      have hle := hexp_dom z hz; dsimp [g]
      calc ‖-Complex.exp (-z) + (1 / 20 : ℂ) * Complex.exp (-(2 * z))‖
          ≤ ‖Complex.exp (-z)‖ + (1 / 20 : ℝ) * (‖Complex.exp (-z)‖ * ‖Complex.exp (-z)‖) := by
            refine (norm_add_le _ _).trans_eq ?_; rw [norm_neg, norm_mul, h2, norm_mul, h120]
        _ ≤ ‖Complex.exp (-z)‖ + (1 / 20 : ℝ) * (2 * ‖Complex.exp (-z)‖) := by gcongr
        _ = (11 / 10 : ℝ) * ‖Complex.exp (-z)‖ := by ring
  have hy_init : ∀ i : Fin 1, y i 0 = r i := fun _ ↦ by simp [y, r]
  have hy_ode : ∀ i : Fin 1, ∀ t : ℝ, 0 < t → HasDerivAt (fun s : ℝ ↦ y i (s : ℂ))
      ((∑ k : Fin 1, K (t : ℂ) i k * y k (t : ℂ)) + g (t : ℂ) i) t := fun _ t _ ↦ by
    refine (((Complex.hasDerivAt_exp (-(t : ℂ))).comp (t : ℂ)
      (hasDerivAt_id (t : ℂ)).neg).comp_ofReal).congr_deriv ?_
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, K, y, g]
    rw [show -(2 * (t : ℂ)) = -(t : ℂ) + -(t : ℂ) by ring, Complex.exp_add]; ring
  let H : ℝ := max 1 (cD (1 / 2) / Real.log (1 + cD (1 / 2)))
  have hH_ge1 : 1 ≤ H := le_max_left 1 _
  have hy_r : ∀ i : Fin 1, ∀ z ∈ deDomainHol (1 / 2), ‖y i z - r i‖ ≤ H * ‖z‖ ^ (1 : ℝ) :=
    fun _ z hz ↦ by
      dsimp [y, r]; rw [norm_sub_rev, Real.rpow_one]
      exact (norm_one_sub_exp_neg_le_of_mem_deDomainHol_maki hd0 hd hz).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg z))
  have hy_exp : ∀ i : Fin 1, ∀ z ∈ deDomainHol (1 / 2),
      ‖y i z‖ ≤ H * ‖Complex.exp (-z)‖ ^ (1 : ℝ) := fun _ z _ ↦ by
    dsimp [y]; rw [Real.rpow_one]; exact le_mul_of_one_le_left (norm_nonneg _) hH_ge1
  obtain ⟨C, hC_pos, CHat, hCHat_pos, hmain⟩ := thm_deSinc_collocation_symm_of_ode (r := r)
    hd0 hd zero_lt_one le_rfl zero_lt_one (by norm_num : (0 : ℝ) < 1 / 10) zero_lt_one
    (by norm_num : (0 : ℝ) < 11 / 10) (lt_of_lt_of_le zero_lt_one hH_ge1)
    (fun _ _ ↦ by dsimp [K]; fun_prop) hK_bd (fun _ ↦ by dsimp [y]; fun_prop)
    (fun _ z _ ↦ by simp [y]) (fun _ ↦ by dsimp [g]; fun_prop) hg_bd
    (fun _ ↦ (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-(t : ℂ))).continuousOn)
    hy_init hy_ode hy_r hy_exp
  obtain ⟨_, _, _, _, hw⟩ := deSincNystrom_witness
  refine ⟨C, hC_pos, CHat, hCHat_pos, fun n hn ↦ ?_⟩
  have hM : deTruncM 1 1 (1 / 2) n = n := by
    rw [deTruncM_eq, ite_eq_left_iff.mpr fun hne ↦ absurd (min_self (1 : ℝ)) hne]
  have hN : deTruncN 1 1 (1 / 2) n = n := by
    rw [deTruncN_eq, ite_eq_left_iff.mpr fun hne ↦ absurd (min_self (1 : ℝ)) hne, min_self,
      div_one, one_mul, Real.arsinh_sinh,
      mul_div_cancel_right₀ _ (deStep_pos hd0 zero_lt_one hn).ne', Nat.ceil_natCast]
  have hB : IsUnit (deSincNystromSystemMatrix K n n (deStep (1 / 2) 1 n)).det := by
    have hB1 : IsUnit (deSincNystromSystemMatrix K
        (deTruncM 1 1 (1 / 2) n) (deTruncN 1 1 (1 / 2) n) (deStep (1 / 2) 1 n)).det :=
      (hw n hn).1
    rwa [hM, hN] at hB1
  refine ⟨hB, fun t ht ↦ ?_⟩
  have hmin : min (1 : ℝ) 1 = 1 := min_self 1
  have hB' : IsUnit (deSincNystromSystemMatrix K n n (deStep (1 / 2) (min (1 : ℝ) 1) n)).det := by
    rw [hmin]; exact hB
  have hpt := hmain n hn hB' _ (deNystrom_sol_spec r K g n n _ hB') 0 t ht
  rw [hmin, div_one] at hpt; exact hpt

end Papers.arxiv_2306_15175
