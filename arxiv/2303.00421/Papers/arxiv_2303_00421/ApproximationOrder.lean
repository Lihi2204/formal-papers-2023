module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. N. Vabishchevich, "Operator-difference
   schemes on non-uniform grids for second-order evolutionary equations", arXiv:2303.00421 (v1),
   https://arxiv.org/abs/2303.00421v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2303_00421.BiParabolicExperiment
public import Papers.arxiv_2303_00421.FirstOrderSystem
public import Papers.arxiv_2303_00421.NonuniformSchemes
public import Papers.arxiv_2303_00421.UniformThreeLevel

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Truncation Error Bounds, Elimination Uniqueness, Two-Stage Factorization, and Undamped Witnesses

Formalization of the approximation-order (truncation error) bounds for the uniform three-level
scheme, the weighted two-level scheme (general `σ` and Crank–Nicolson `σ = 1 / 2`), and the
Hilbert-space non-uniform midpoint weight; uniqueness of the auxiliary sequence in the algebraic
elimination; the monic `(D + c I)` two-stage factorization of the bi-parabolic step operator; and
concrete non-degenerate witnesses for the undamped (`B = 0`, Remark 3) nonzero-forcing case and
smooth non-constant truncation bounds, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_00421.uniformThreeLevel_truncation_error`
- `Papers.arxiv_2303_00421.vectorTwoLevel_first_order_truncation_error`
- `Papers.arxiv_2303_00421.vectorTwoLevel_crankNicolson_second_order_truncation_error`
- `Papers.arxiv_2303_00421.nonuniformWeight_second_order_approx_hilbert`
- `Papers.arxiv_2303_00421.nonuniformThreeLevel_existsUnique_twoLevel`
- `Papers.arxiv_2303_00421.biParabolicStepOp_half_monic_factorization`
- `Papers.arxiv_2303_00421.biParabolicStepOp_twoStage_solve`
- `Papers.arxiv_2303_00421.undamped_nonzeroForcing_witness`

## Source correspondence

- `nonunifrm.tex` (`arXiv:2303.00421v1`, Section 2, line 176;
  Section 3, Remark 3; Section 4, lines 376--377 and 494--499; Section 5, line 574).
-/

public section

namespace Papers.arxiv_2303_00421

open scoped InnerProductSpace Topology

section ScalarReductionAndTaylor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_le_of_forall_abs_inner_le {z : E} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : E, ‖v‖ = 1 → |⟪z, v⟫_ℝ| ≤ C) : ‖z‖ ≤ C := by
  by_cases hz : z = 0
  · simpa [hz] using hC
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hv : ‖‖z‖⁻¹ • z‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    have h1 := h (‖z‖⁻¹ • z) hv
    rw [inner_smul_right, real_inner_self_eq_norm_sq, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hpos.le), abs_of_nonneg (sq_nonneg ‖z‖)] at h1
    rwa [show ‖z‖⁻¹ * ‖z‖ ^ 2 = ‖z‖ by rw [sq, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]]
      at h1

private lemma norm_twoOp_residual_le (Bop Aop : E →L[ℝ] E) {x x₀ y y₀ f : E}
    (heq : Bop x₀ + Aop y₀ = f) :
    ‖Bop x + Aop y - f‖ ≤ ‖Bop‖ * ‖x - x₀‖ + ‖Aop‖ * ‖y - y₀‖ := by
  rw [show Bop x + Aop y - f = Bop (x - x₀) + Aop (y - y₀) by rw [← heq, map_sub, map_sub]; abel]
  exact (norm_add_le _ _).trans (add_le_add (Bop.le_opNorm _) (Aop.le_opNorm _))

private lemma inner_iteratedDeriv_comp_of_mem_Ioo {u : ℝ → E} {a b : ℝ} (k : ℕ)
    (hu : ContDiffOn ℝ k u (Set.Icc a b)) (v : E) :
    ∀ j : ℕ, j ≤ k → ∀ s ∈ Set.Ioo a b,
      iteratedDeriv j (fun r ↦ ⟪u r, v⟫_ℝ) s = ⟪iteratedDeriv j u s, v⟫_ℝ := by
  intro j
  induction j with
  | zero => intro _ _ _; rfl
  | succ j ih =>
    intro hjk s hs
    have heq : iteratedDeriv j (fun r ↦ ⟪u r, v⟫_ℝ) =ᶠ[𝓝 s]
        fun r ↦ ⟪iteratedDeriv j u r, v⟫_ℝ :=
      Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2)
        fun r hr ↦ ih (Nat.le_of_succ_le hjk) r hr
    rw [iteratedDeriv_succ, heq.deriv_eq]
    have hu_ioo : ContDiffOn ℝ k u (Set.Ioo a b) := hu.mono Set.Ioo_subset_Icc_self
    have hd_w : DifferentiableAt ℝ (iteratedDerivWithin j u (Set.Ioo a b)) s :=
      (hu_ioo.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_of_succ_le hjk)
        isOpen_Ioo.uniqueDiffOn s hs).differentiableAt (Ioo_mem_nhds hs.1 hs.2)
    have hweq : iteratedDerivWithin j u (Set.Ioo a b) =ᶠ[𝓝 s] iteratedDeriv j u :=
      Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun r hr ↦
        iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn
          ((hu_ioo.contDiffAt (Ioo_mem_nhds hr.1 hr.2)).of_le
            (by exact_mod_cast Nat.le_of_succ_le hjk)) hr
    have hd : DifferentiableAt ℝ (iteratedDeriv j u) s := hd_w.congr_of_eventuallyEq hweq.symm
    rw [(by simpa only [inner_zero_right, zero_add] using
      hd.hasDerivAt.inner ℝ (hasDerivAt_const s v) :
        HasDerivAt (fun r ↦ ⟪iteratedDeriv j u r, v⟫_ℝ)
          ⟪deriv (iteratedDeriv j u) s, v⟫_ℝ s).deriv, iteratedDeriv_succ]

private noncomputable def scalarCutoff (g₀ : ℝ → ℝ) (a b : ℝ) (s : ℝ) : ℝ := by
  classical
  exact if s ∈ Set.Icc a b then g₀ s else if s < a then g₀ a + 1 else g₀ b + 1

private lemma scalarCutoff_eq_on_Icc (g₀ : ℝ → ℝ) {a b s : ℝ} (hs : s ∈ Set.Icc a b) :
    scalarCutoff g₀ a b s = g₀ s := by
  classical simp [scalarCutoff, hs]

private lemma deriv_zero_of_const_jump {f : ℝ → ℝ} {a c : ℝ} (hne : f a ≠ c)
    {s : Set ℝ} [Filter.NeBot (𝓝[s] a)] (h : ∀ r ∈ s, f r = c) : deriv f a = 0 :=
  deriv_zero_of_not_differentiableAt fun hd ↦ hne <|
    tendsto_nhds_unique hd.continuousAt.continuousWithinAt
      (tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr ↦
        (h r hr).symm))

private lemma scalarCutoff_iteratedDeriv_zero_outside (g₀ : ℝ → ℝ) {a b : ℝ} (hab : a < b) :
    ∀ j : ℕ, 1 ≤ j →
      (∀ s ≤ a, iteratedDeriv j (scalarCutoff g₀ a b) s = 0) ∧
      (∀ s ≥ b, iteratedDeriv j (scalarCutoff g₀ a b) s = 0) := by
  classical
  intro j hj
  induction j with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · have hL : ∀ r ∈ Set.Iio a, scalarCutoff g₀ a b r = g₀ a + 1 := fun r hr ↦ by
        have hr' : r < a := hr
        simp [scalarCutoff, show r ∉ Set.Icc a b from fun h ↦ not_lt_of_ge h.1 hr', hr']
      have hR : ∀ r ∈ Set.Ioi b, scalarCutoff g₀ a b r = g₀ b + 1 := fun r hr ↦ by
        have hr' : b < r := hr
        simp [scalarCutoff, show r ∉ Set.Icc a b from fun h ↦ not_lt_of_ge h.2 hr',
          not_lt.mpr (hab.le.trans hr'.le)]
      refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
      · rw [iteratedDeriv_one]
        rcases lt_or_eq_of_le hs with hlt | hEq
        · rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Iio_mem_nhds hlt) hL),
            deriv_const]
        · rw [hEq]; exact deriv_zero_of_const_jump
            (by rw [scalarCutoff_eq_on_Icc g₀ (Set.left_mem_Icc.mpr hab.le)]; linarith) hL
      · rw [iteratedDeriv_one]
        rcases lt_or_eq_of_le hs with hlt | hEq
        · rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioi_mem_nhds hlt) hR),
            deriv_const]
        · rw [← hEq]; exact deriv_zero_of_const_jump
            (by rw [scalarCutoff_eq_on_Icc g₀ (Set.right_mem_Icc.mpr hab.le)]; linarith) hR
    · obtain ⟨ihL, ihR⟩ := ih (Nat.succ_pos m)
      refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
      · rw [iteratedDeriv_succ]
        rcases lt_or_eq_of_le hs with hlt | hEq
        · rw [Filter.EventuallyEq.deriv_eq
            (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun r hr ↦ ihL r hr.le), deriv_const]
        · rw [hEq]; exact ((hasDerivWithinAt_const a (Set.Iic a) (0 : ℝ)).congr
            (fun r hr ↦ ihL r hr) (ihL a le_rfl)).deriv_eq_zero (uniqueDiffWithinAt_Iic a)
      · rw [iteratedDeriv_succ]
        rcases lt_or_eq_of_le hs with hlt | hEq
        · rw [Filter.EventuallyEq.deriv_eq
            (Filter.eventually_of_mem (Ioi_mem_nhds hlt) fun r hr ↦ ihR r hr.le), deriv_const]
        · rw [← hEq]; exact ((hasDerivWithinAt_const b (Set.Ici b) (0 : ℝ)).congr
            (fun r hr ↦ ihR r hr) (ihR b le_rfl)).deriv_eq_zero (uniqueDiffWithinAt_Ici b)

private lemma scalarCutoff_proj_spec {u : ℝ → E} {a b : ℝ} (k : ℕ) (hab : a < b)
    (hu : ContDiffOn ℝ k u (Set.Icc a b)) {v : E} (hv : ‖v‖ = 1) :
    let g := scalarCutoff (fun r ↦ ⟪u r, v⟫_ℝ) a b
    ContDiffOn ℝ k g (Set.Icc a b) ∧
    (∀ s ∈ Set.Icc a b, g s = ⟪u s, v⟫_ℝ) ∧
    (∀ j ≤ k, ∀ s ∈ Set.Ioo a b, iteratedDeriv j g s = ⟪iteratedDeriv j u s, v⟫_ℝ) ∧
    (∀ j, 1 ≤ j → j ≤ k → ∀ M, (∀ s ∈ Set.Icc a b, ‖iteratedDeriv j u s‖ ≤ M) →
      ∀ s ∈ Set.Icc a b, |iteratedDeriv j g s| ≤ M) := by
  let g₀ : ℝ → ℝ := fun r ↦ ⟪u r, v⟫_ℝ
  let g : ℝ → ℝ := scalarCutoff g₀ a b
  have hge : ∀ s ∈ Set.Icc a b, g s = ⟪u s, v⟫_ℝ := fun _ hs ↦ scalarCutoff_eq_on_Icc g₀ hs
  have hgd : ∀ j ≤ k, ∀ s ∈ Set.Ioo a b, iteratedDeriv j g s = ⟪iteratedDeriv j u s, v⟫_ℝ := by
    intro j hjk s hs
    have hev : g =ᶠ[𝓝 s] g₀ := Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2)
      fun r hr ↦ hge r (Set.Ioo_subset_Icc_self hr)
    rw [hev.iteratedDeriv_eq j]
    exact inner_iteratedDeriv_comp_of_mem_Ioo k hu v j hjk s hs
  refine ⟨(((innerSL ℝ).flip v).contDiff.comp_contDiffOn hu).congr fun _ hs ↦ hge _ hs,
    hge, hgd, fun j hj1 hjk M hM s hs ↦ ?_⟩
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM ((a + b) / 2) ⟨by linarith, by linarith⟩)
  rcases eq_or_lt_of_le hs.1 with hEqL | hltL
  · rw [← hEqL, (scalarCutoff_iteratedDeriv_zero_outside g₀ hab j hj1).1 a le_rfl, abs_zero]
    exact hM_nn
  · rcases eq_or_lt_of_le hs.2 with hEqR | hltR
    · rw [hEqR, (scalarCutoff_iteratedDeriv_zero_outside g₀ hab j hj1).2 b le_rfl, abs_zero]
      exact hM_nn
    · rw [hgd j hjk s ⟨hltL, hltR⟩]
      exact (abs_real_inner_le_norm _ _).trans (by rw [hv, mul_one]; exact hM s hs)

private lemma taylorWithinEval_one_eq_local (f : ℝ → ℝ) (s : Set ℝ) (x₀ x : ℝ) :
    taylorWithinEval f 1 s x₀ x = f x₀ + (x - x₀) * derivWithin f s x₀ := by
  simp [taylorWithinEval_succ, iteratedDerivWithin_one]

private lemma taylorWithinEval_two_eq_local (f : ℝ → ℝ) (s : Set ℝ) (x₀ x : ℝ) :
    taylorWithinEval f 2 s x₀ x =
      f x₀ + (x - x₀) * derivWithin f s x₀ +
        (x - x₀) ^ 2 / 2 * iteratedDerivWithin 2 f s x₀ := by
  rw [taylorWithinEval_succ, taylorWithinEval_one_eq_local]
  simp only [Nat.factorial_one, Nat.cast_one, smul_eq_mul]; ring

private lemma taylor_order1_rem_bound {f : ℝ → ℝ} {a b c x M₂ : ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc a b))
    (hc : c ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) (hd : DifferentiableAt ℝ f c)
    (hM₂ : ∀ s ∈ Set.Ioo a b, |iteratedDeriv 2 f s| ≤ M₂) :
    |f x - f c - (x - c) * deriv f c| ≤ (M₂ / 2) * (x - c) ^ 2 := by
  rcases eq_or_ne c x with rfl | hne
  · simp
  · obtain ⟨ξ, hξ, hlag⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (n :=
        1) hne (hf.mono (Set.uIcc_subset_Icc hc hx))
    have hd_eq : derivWithin f (Set.uIcc c x) c = deriv f c :=
      hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_uIcc hne c Set.left_mem_uIcc)
    rw [taylorWithinEval_one_eq_local, hd_eq] at hlag
    simp only [Nat.reduceAdd, show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num] at hlag
    have hξ_ioo : ξ ∈ Set.Ioo a b := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [Set.uIoo_of_lt hlt] at hξ
        exact ⟨lt_of_le_of_lt hc.1 hξ.1, lt_of_lt_of_le hξ.2 hx.2⟩
      · rw [Set.uIoo_of_gt hgt] at hξ
        exact ⟨lt_of_le_of_lt hx.1 hξ.1, lt_of_lt_of_le hξ.2 hc.2⟩
    rw [show f x - f c - (x - c) * deriv f c = iteratedDeriv 2 f ξ * (x - c) ^ 2 / 2 by linarith,
      abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg (x - c))]
    nlinarith [hM₂ ξ hξ_ioo, sq_nonneg (x - c)]

private lemma abs_centeredFirstDiff_sub_deriv_le_local {f : ℝ → ℝ} {t τ M₃ : ℝ} (hτ : 0 < τ)
    (hf : ContDiffOn ℝ 3 f (Set.Icc (t - τ) (t + τ)))
    (hM₃ : ∀ s ∈ Set.Ioo (t - τ) (t + τ), |iteratedDeriv 3 f s| ≤ M₃) :
    |(f (t + τ) - f (t - τ)) / (2 * τ) - deriv f t| ≤ (1 / 6 : ℝ) * M₃ * τ ^ 2 := by
  obtain ⟨ξ₁, hξ₁, hlag₁⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2)
    (show t ≠ t + τ by linarith)
    (hf.mono (Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩))
  obtain ⟨ξ₂, hξ₂, hlag₂⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2)
    (show t ≠ t - τ by linarith)
    (hf.mono (Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨le_rfl, by linarith⟩))
  have ht_at2 : ContDiffAt ℝ 2 f t :=
    (hf.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))).of_le (by norm_num)
  have hwithin : ∀ (x : ℝ) (hx : t ≠ x) (j : ℕ), j ≤ 2 →
      iteratedDerivWithin j f (Set.uIcc t x) t = iteratedDeriv j f t := fun x hx j hj ↦ by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hx)
        (ht_at2.of_le (by exact_mod_cast hj)) Set.left_mem_uIcc]
  have hfact : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num
  rw [taylorWithinEval_two_eq_local, ← iteratedDerivWithin_one,
    hwithin (t + τ) (by linarith) 1 (by omega), hwithin (t + τ) (by linarith) 2 le_rfl,
    iteratedDeriv_one] at hlag₁
  rw [taylorWithinEval_two_eq_local, ← iteratedDerivWithin_one,
    hwithin (t - τ) (by linarith) 1 (by omega), hwithin (t - τ) (by linarith) 2 le_rfl,
    iteratedDeriv_one] at hlag₂
  simp only [Nat.reduceAdd, hfact] at hlag₁ hlag₂
  have hdiff : f (t + τ) - f (t - τ) - 2 * τ * deriv f t =
      (iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂) / 6 * τ ^ 3 := by linarith
  have hid : (f (t + τ) - f (t - τ)) / (2 * τ) - deriv f t =
      (iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂) / 12 * τ ^ 2 := by
    rw [show (f (t + τ) - f (t - τ)) / (2 * τ) - deriv f t =
      (f (t + τ) - f (t - τ) - 2 * τ * deriv f t) / (2 * τ) by field_simp [hτ.ne'], hdiff]
    field_simp [hτ.ne']; ring
  rw [hid, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12),
    abs_of_nonneg (sq_nonneg τ)]
  rw [Set.uIoo_of_lt (by linarith)] at hξ₁; rw [Set.uIoo_of_gt (by linarith)] at hξ₂
  have h1 := hM₃ ξ₁ ⟨by linarith [hξ₁.1], hξ₁.2⟩
  have h2 := hM₃ ξ₂ ⟨hξ₂.1, by linarith [hξ₂.2]⟩
  exact mul_le_mul_of_nonneg_right
    (by linarith [abs_add_le (iteratedDeriv 3 f ξ₁) (iteratedDeriv 3 f ξ₂)]) (sq_nonneg τ)

private lemma abs_diffQuot_sub_deriv_weighted_local {f : ℝ → ℝ} {t τ σ M₂ : ℝ}
    (hτ : 0 < τ) (hσ : σ ∈ Set.Icc (0 : ℝ) 1)
    (hf : ContDiffOn ℝ 2 f (Set.Icc t (t + τ)))
    (hd : DifferentiableAt ℝ f (t + σ * τ))
    (hM₂ : ∀ s ∈ Set.Ioo t (t + τ), |iteratedDeriv 2 f s| ≤ M₂) :
    |(f (t + τ) - f t) / τ - deriv f (t + σ * τ)| ≤ (1 / 2 : ℝ) * M₂ * τ := by
  let c : ℝ := t + σ * τ
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ (t + τ / 2) ⟨by linarith, by linarith⟩)
  have hc_mem : c ∈ Set.Icc t (t + τ) := ⟨by nlinarith [hσ.1], by nlinarith [hσ.2]⟩
  have hR := taylor_order1_rem_bound hf hc_mem ⟨by linarith, le_rfl⟩ hd hM₂
  have hL := taylor_order1_rem_bound hf hc_mem ⟨le_rfl, by linarith⟩ hd hM₂
  have hsq : (t + τ - c) ^ 2 + (t - c) ^ 2 = ((1 - σ) ^ 2 + σ ^ 2) * τ ^ 2 := by
    dsimp only [c]; ring
  have hσ_le : (1 - σ) ^ 2 + σ ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hσ.1 (sub_nonneg.mpr hσ.2)]
  have hnum : |(f (t + τ) - f t) - τ * deriv f c| ≤ (1 / 2 : ℝ) * M₂ * τ ^ 2 := by
    have htri : |(f (t + τ) - f t) - τ * deriv f c| ≤
        (M₂ / 2) * (((1 - σ) ^ 2 + σ ^ 2) * τ ^ 2) := by
      rw [← hsq, show (f (t + τ) - f t) - τ * deriv f c =
        (f (t + τ) - f c - (t + τ - c) * deriv f c) - (f t - f c - (t - c) * deriv f c) by ring]
      linarith [abs_sub (f (t + τ) - f c - (t + τ - c) * deriv f c)
        (f t - f c - (t - c) * deriv f c)]
    linarith [mul_le_mul_of_nonneg_left
      (show ((1 - σ) ^ 2 + σ ^ 2) * τ ^ 2 ≤ τ ^ 2 by nlinarith [sq_nonneg τ])
      (by linarith : 0 ≤ M₂ / 2)]
  rw [show (f (t + τ) - f t) / τ - deriv f c = ((f (t + τ) - f t) - τ * deriv f c) / τ by
    field_simp [hτ.ne'], abs_div, abs_of_pos hτ, div_le_iff₀ hτ]
  linarith [hnum]

end ScalarReductionAndTaylor

section TruncationErrorBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Second-order `O(τ ^ 2)` truncation error bound for the uniform three-level operator-difference
scheme in a real Hilbert space: for `u ∈ C^4([t - τ, t + τ])` solving
`C u''(t) + B u'(t) + A u(t) = f`, the discrete residual is bounded by
`((1 / 12) * ‖C‖ * M₄ + (1 / 6) * ‖B‖ * M₃ + |σ| * ‖A‖ * M₂) * τ ^ 2`. -/
theorem uniformThreeLevel_truncation_error
    (C B A : H →L[ℝ] H) {u : ℝ → H} {t τ σ M₂ M₃ M₄ : ℝ} (hτ : 0 < τ)
    (hu : ContDiffOn ℝ 4 u (Set.Icc (t - τ) (t + τ)))
    (hM₂ : ∀ s ∈ Set.Icc (t - τ) (t + τ), ‖iteratedDeriv 2 u s‖ ≤ M₂)
    (hM₃ : ∀ s ∈ Set.Icc (t - τ) (t + τ), ‖iteratedDeriv 3 u s‖ ≤ M₃)
    (hM₄ : ∀ s ∈ Set.Icc (t - τ) (t + τ), ‖iteratedDeriv 4 u s‖ ≤ M₄)
    {f : H} (heq : C (iteratedDeriv 2 u t) + B (deriv u t) + A (u t) = f) :
    ‖C ((τ ^ 2)⁻¹ • (u (t + τ) - (2 : ℝ) • u t + u (t - τ))) +
        B ((2 * τ)⁻¹ • (u (t + τ) - u (t - τ))) +
        A (threeLevelWeight σ (u (t - τ)) (u t) (u (t + τ))) - f‖ ≤
      ((1 / 12 : ℝ) * ‖C‖ * M₄ + (1 / 6 : ℝ) * ‖B‖ * M₃ + |σ| * ‖A‖ * M₂) * τ ^ 2 := by
  have hab : t - τ < t + τ := by linarith
  have ht_ioo : t ∈ Set.Ioo (t - τ) (t + τ) := ⟨by linarith, by linarith⟩
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ t (Set.Ioo_subset_Icc_self ht_ioo))
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ t (Set.Ioo_subset_Icc_self ht_ioo))
  have hM₄_nn : 0 ≤ M₄ := (norm_nonneg _).trans (hM₄ t (Set.Ioo_subset_Icc_self ht_ioo))
  have hC_diff : ‖(τ ^ 2)⁻¹ • (u (t + τ) - (2 : ℝ) • u t + u (t - τ)) - iteratedDeriv 2 u t‖ ≤
      (1 / 12 : ℝ) * M₄ * τ ^ 2 := by
    refine norm_le_of_forall_abs_inner_le (by positivity) fun v hv ↦ ?_
    obtain ⟨hg, hge, hgd, hgM⟩ := scalarCutoff_proj_spec 4 hab hu hv
    have hsc := NumericalAnalysis.centeredSecondDiff_sub_iteratedDeriv_two_le hτ
      (by simpa only [Nat.cast_ofNat] using hg) (hgM 4 (by omega) le_rfl M₄ hM₄)
    rw [show ⟪(τ ^ 2)⁻¹ • (u (t + τ) - (2 : ℝ) • u t + u (t - τ)) - iteratedDeriv 2 u t, v⟫_ℝ =
        (scalarCutoff (fun r ↦ ⟪u r, v⟫_ℝ) (t - τ) (t + τ) (t + τ) -
          2 * scalarCutoff (fun r ↦ ⟪u r, v⟫_ℝ) (t - τ) (t + τ) t +
          scalarCutoff (fun r ↦ ⟪u r, v⟫_ℝ) (t - τ) (t + τ) (t - τ)) / τ ^ 2 -
        iteratedDeriv 2 (scalarCutoff (fun r ↦ ⟪u r, v⟫_ℝ) (t - τ) (t + τ)) t by
      rw [hge (t + τ) ⟨by linarith, le_rfl⟩, hge (t - τ) ⟨le_rfl, by linarith⟩,
        hge t (Set.Ioo_subset_Icc_self ht_ioo), hgd 2 (by omega) t ht_ioo,
        inner_sub_left, inner_smul_left, inner_add_left, inner_sub_left, inner_smul_left,
        RCLike.conj_to_real, RCLike.conj_to_real]; ring]
    linarith [hsc]
  have hB_diff : ‖(2 * τ)⁻¹ • (u (t + τ) - u (t - τ)) - deriv u t‖ ≤
      (1 / 6 : ℝ) * M₃ * τ ^ 2 := by
    refine norm_le_of_forall_abs_inner_le (by positivity) fun v hv ↦ ?_
    let g₀ : ℝ → ℝ := fun r ↦ ⟪u r, v⟫_ℝ
    have hg₀ : ContDiffOn ℝ 3 g₀ (Set.Icc (t - τ) (t + τ)) :=
      (((innerSL ℝ).flip v).contDiff.comp_contDiffOn hu).of_le (by norm_num)
    have hsc := abs_centeredFirstDiff_sub_deriv_le_local hτ hg₀ fun s hs ↦ by
      rw [inner_iteratedDeriv_comp_of_mem_Ioo 4 hu v 3 (by omega) s hs]
      exact (abs_real_inner_le_norm _ _).trans
        (by rw [hv, mul_one]; exact hM₃ s (Set.Ioo_subset_Icc_self hs))
    have hgd1 : deriv g₀ t = ⟪deriv u t, v⟫_ℝ := by
      rw [← iteratedDeriv_one, ← iteratedDeriv_one]
      exact inner_iteratedDeriv_comp_of_mem_Ioo 4 hu v 1 (by omega) t ht_ioo
    rw [show ⟪(2 * τ)⁻¹ • (u (t + τ) - u (t - τ)) - deriv u t, v⟫_ℝ =
      (g₀ (t + τ) - g₀ (t - τ)) / (2 * τ) - deriv g₀ t by
      rw [hgd1, inner_sub_left, inner_smul_left, inner_sub_left, RCLike.conj_to_real]
      dsimp only [g₀]; ring]
    exact hsc
  have hA_diff : ‖threeLevelWeight σ (u (t - τ)) (u t) (u (t + τ)) - u t‖ ≤
      |σ| * M₂ * τ ^ 2 := by
    rw [show threeLevelWeight σ (u (t - τ)) (u t) (u (t + τ)) - u t =
      σ • (u (t + τ) - (2 : ℝ) • u t + u (t - τ)) by rw [threeLevelWeight_apply]; module,
      norm_smul, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left (norm_le_of_forall_abs_inner_le (by positivity) fun v hv ↦ ?_)
      (abs_nonneg σ)
    let g₀ : ℝ → ℝ := fun r ↦ ⟪u r, v⟫_ℝ
    have hg₀ : ContDiffOn ℝ 2 g₀ (Set.Icc (t - τ) (t + τ)) :=
      (((innerSL ℝ).flip v).contDiff.comp_contDiffOn hu).of_le (by norm_num)
    have hd : DifferentiableAt ℝ g₀ t :=
      (hg₀.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))).differentiableAt (by norm_num)
    have hM₂_ioo : ∀ s ∈ Set.Ioo (t - τ) (t + τ), |iteratedDeriv 2 g₀ s| ≤ M₂ := fun s hs ↦ by
      rw [inner_iteratedDeriv_comp_of_mem_Ioo 4 hu v 2 (by omega) s hs]
      exact (abs_real_inner_le_norm _ _).trans
        (by rw [hv, mul_one]; exact hM₂ s (Set.Ioo_subset_Icc_self hs))
    have hR := taylor_order1_rem_bound hg₀ (Set.Ioo_subset_Icc_self ht_ioo)
      ⟨by linarith, le_rfl⟩ hd hM₂_ioo
    have hL := taylor_order1_rem_bound hg₀ (Set.Ioo_subset_Icc_self ht_ioo)
      ⟨le_rfl, by linarith⟩ hd hM₂_ioo
    rw [show ⟪u (t + τ) - (2 : ℝ) • u t + u (t - τ), v⟫_ℝ =
      (g₀ (t + τ) - g₀ t - (t + τ - t) * deriv g₀ t) +
        (g₀ (t - τ) - g₀ t - (t - τ - t) * deriv g₀ t) by
      rw [inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
      dsimp only [g₀]; ring]
    rw [show (t + τ - t) ^ 2 = τ ^ 2 by ring] at hR
    rw [show (t - τ - t) ^ 2 = τ ^ 2 by ring] at hL
    linarith [abs_add_le (g₀ (t + τ) - g₀ t - (t + τ - t) * deriv g₀ t)
      (g₀ (t - τ) - g₀ t - (t - τ - t) * deriv g₀ t)]
  rw [show C ((τ ^ 2)⁻¹ • (u (t + τ) - (2 : ℝ) • u t + u (t - τ))) +
        B ((2 * τ)⁻¹ • (u (t + τ) - u (t - τ))) +
        A (threeLevelWeight σ (u (t - τ)) (u t) (u (t + τ))) - f =
      C ((τ ^ 2)⁻¹ • (u (t + τ) - (2 : ℝ) • u t + u (t - τ)) - iteratedDeriv 2 u t) +
        B ((2 * τ)⁻¹ • (u (t + τ) - u (t - τ)) - deriv u t) +
        A (threeLevelWeight σ (u (t - τ)) (u t) (u (t + τ)) - u t) by
      rw [← heq, map_sub, map_sub, map_sub]; abel]
  calc _ ≤ ‖C ((τ ^ 2)⁻¹ • (u (t + τ) - (2 : ℝ) • u t + u (t - τ)) - iteratedDeriv 2 u t)‖ +
          ‖B ((2 * τ)⁻¹ • (u (t + τ) - u (t - τ)) - deriv u t)‖ +
          ‖A (threeLevelWeight σ (u (t - τ)) (u t) (u (t + τ)) - u t)‖ := norm_add₃_le
    _ ≤ ‖C‖ * ((1 / 12 : ℝ) * M₄ * τ ^ 2) + ‖B‖ * ((1 / 6 : ℝ) * M₃ * τ ^ 2) +
          ‖A‖ * (|σ| * M₂ * τ ^ 2) := by
        gcongr
        · exact (C.le_opNorm _).trans (mul_le_mul_of_nonneg_left hC_diff (norm_nonneg C))
        · exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left hB_diff (norm_nonneg B))
        · exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hA_diff (norm_nonneg A))
    _ = ((1 / 12 : ℝ) * ‖C‖ * M₄ + (1 / 6 : ℝ) * ‖B‖ * M₃ + |σ| * ‖A‖ * M₂) * τ ^ 2 := by ring

private lemma norm_twoLevelWeight_sub_eval_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : ℝ → E} {t τ σ M₂ : ℝ}
    (hτ : 0 < τ) (hσ : σ ∈ Set.Icc (0 : ℝ) 1)
    (hu : ContDiffOn ℝ 2 u (Set.Icc t (t + τ)))
    (hM₂ : ∀ s ∈ Set.Icc t (t + τ), ‖iteratedDeriv 2 u s‖ ≤ M₂) :
    ‖twoLevelWeight σ (u t) (u (t + τ)) - u (t + σ * τ)‖ ≤
      (σ * (1 - σ) / 2) * M₂ * τ ^ 2 := by
  have hab : t < t + τ := by linarith
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ t (Set.left_mem_Icc.mpr hab.le))
  have hσ_prod : 0 ≤ σ * (1 - σ) := mul_nonneg hσ.1 (sub_nonneg.mpr hσ.2)
  refine norm_le_of_forall_abs_inner_le (by positivity) fun v hv ↦ ?_
  obtain ⟨hg, hge, _, hgM⟩ := scalarCutoff_proj_spec 2 hab hu hv
  have hsc := NumericalAnalysis.abs_thetaWeight_sub_eval_le (n := 0)
    (show 2 * σ - 1 ∈ Set.Icc (-1 : ℝ) 1 from ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
    hτ.le
    (by simpa only [Nat.cast_ofNat, Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one,
      one_mul] using hg)
    (by simpa only [Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul] using
      hgM 2 (by omega) le_rfl M₂ hM₂)
  simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul] at hsc
  rw [show NumericalAnalysis.thetaTime t τ (2 * σ - 1) 0 = t + σ * τ by
        rw [NumericalAnalysis.thetaTime_def]; simp only [Nat.cast_zero, zero_mul, add_zero]; ring,
    NumericalAnalysis.thetaWeight_def, hge t ⟨le_rfl, hab.le⟩, hge (t + τ) ⟨hab.le, le_rfl⟩,
    hge (t + σ * τ) ⟨by nlinarith [hσ.1], by nlinarith [hσ.2]⟩,
    show (1 - (2 * σ - 1) ^ 2) / 8 = σ * (1 - σ) / 2 by ring] at hsc
  rw [show ⟪twoLevelWeight σ (u t) (u (t + τ)) - u (t + σ * τ), v⟫_ℝ =
      ((1 + (2 * σ - 1)) / 2) • ⟪u (t + τ), v⟫_ℝ + ((1 - (2 * σ - 1)) / 2) • ⟪u t, v⟫_ℝ -
        ⟪u (t + σ * τ), v⟫_ℝ by
    rw [twoLevelWeight_apply, inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, RCLike.conj_to_real, smul_eq_mul, smul_eq_mul]; ring]
  exact hsc

/-- First-order `O(τ)` truncation error bound for the weighted two-level operator-difference
scheme on `[t, t + τ]` for `σ ∈ [0, 1]`. -/
theorem vectorTwoLevel_first_order_truncation_error {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Bop Aop : E →L[ℝ] E) {u : ℝ → E} {t τ σ M₂ : ℝ}
    (hτ : 0 < τ) (hσ : σ ∈ Set.Icc (0 : ℝ) 1)
    (hu : ContDiffOn ℝ 2 u (Set.Icc t (t + τ)))
    (hd : DifferentiableAt ℝ u (t + σ * τ))
    (hM₂ : ∀ s ∈ Set.Icc t (t + τ), ‖iteratedDeriv 2 u s‖ ≤ M₂)
    {f : E} (heq : Bop (deriv u (t + σ * τ)) + Aop (u (t + σ * τ)) = f) :
    ‖Bop (τ⁻¹ • (u (t + τ) - u t)) + Aop (twoLevelWeight σ (u t) (u (t + τ))) - f‖ ≤
      ((1 / 2 : ℝ) * ‖Bop‖ * M₂ + (σ * (1 - σ) / 2) * ‖Aop‖ * M₂ * τ) * τ := by
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ t (Set.left_mem_Icc.mpr (by linarith)))
  have hB_diff : ‖τ⁻¹ • (u (t + τ) - u t) - deriv u (t + σ * τ)‖ ≤ (1 / 2 : ℝ) * M₂ * τ := by
    refine norm_le_of_forall_abs_inner_le (by positivity) fun v hv ↦ ?_
    let g₀ : ℝ → ℝ := fun r ↦ ⟪u r, v⟫_ℝ
    have hg₀ : ContDiffOn ℝ 2 g₀ (Set.Icc t (t + τ)) :=
      ((innerSL ℝ).flip v).contDiff.comp_contDiffOn hu
    have hdg₀ : HasDerivAt g₀ ⟪deriv u (t + σ * τ), v⟫_ℝ (t + σ * τ) := by
      simpa only [g₀, inner_zero_right, zero_add] using
        hd.hasDerivAt.inner ℝ (hasDerivAt_const (t + σ * τ) v)
    have hsc := abs_diffQuot_sub_deriv_weighted_local hτ hσ hg₀ hdg₀.differentiableAt fun s hs ↦ by
      rw [inner_iteratedDeriv_comp_of_mem_Ioo 2 hu v 2 le_rfl s hs]
      exact (abs_real_inner_le_norm _ _).trans
        (by rw [hv, mul_one]; exact hM₂ s (Set.Ioo_subset_Icc_self hs))
    rw [show ⟪τ⁻¹ • (u (t + τ) - u t) - deriv u (t + σ * τ), v⟫_ℝ =
      (g₀ (t + τ) - g₀ t) / τ - deriv g₀ (t + σ * τ) by
      rw [hdg₀.deriv, inner_sub_left, inner_smul_left, inner_sub_left, RCLike.conj_to_real]
      dsimp only [g₀]; ring]
    exact hsc
  have hA_diff := norm_twoLevelWeight_sub_eval_le hτ hσ hu hM₂
  calc _ ≤ ‖Bop‖ * ‖τ⁻¹ • (u (t + τ) - u t) - deriv u (t + σ * τ)‖ +
          ‖Aop‖ * ‖twoLevelWeight σ (u t) (u (t + τ)) - u (t + σ * τ)‖ :=
        norm_twoOp_residual_le Bop Aop heq
    _ ≤ ‖Bop‖ * ((1 / 2 : ℝ) * M₂ * τ) + ‖Aop‖ * ((σ * (1 - σ) / 2) * M₂ * τ ^ 2) := by gcongr
    _ = ((1 / 2 : ℝ) * ‖Bop‖ * M₂ + (σ * (1 - σ) / 2) * ‖Aop‖ * M₂ * τ) * τ := by ring

/-- Second-order `O(τ ^ 2)` truncation error bound for the Crank–Nicolson (`σ = 1 / 2`) two-level
operator-difference scheme on `[t, t + τ]`. -/
theorem vectorTwoLevel_crankNicolson_second_order_truncation_error {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Bop Aop : E →L[ℝ] E) {u : ℝ → E} {t τ M₂ M₃ : ℝ} (hτ : 0 < τ)
    (hu : ContDiffOn ℝ 3 u (Set.Icc t (t + τ)))
    (hM₂ : ∀ s ∈ Set.Icc t (t + τ), ‖iteratedDeriv 2 u s‖ ≤ M₂)
    (hM₃ : ∀ s ∈ Set.Icc t (t + τ), ‖iteratedDeriv 3 u s‖ ≤ M₃)
    {f : E} (heq : Bop (deriv u (t + τ / 2)) + Aop (u (t + τ / 2)) = f) :
    ‖Bop (τ⁻¹ • (u (t + τ) - u t)) + Aop (twoLevelWeight (1 / 2) (u t) (u (t + τ))) - f‖ ≤
      ((1 / 24 : ℝ) * ‖Bop‖ * M₃ + (1 / 8 : ℝ) * ‖Aop‖ * M₂) * τ ^ 2 := by
  have hab : t < t + τ := by linarith
  have hmid : t + τ / 2 ∈ Set.Ioo t (t + τ) := ⟨by linarith, by linarith⟩
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ _ (Set.Ioo_subset_Icc_self hmid))
  have hB_diff : ‖τ⁻¹ • (u (t + τ) - u t) - deriv u (t + τ / 2)‖ ≤ (1 / 24 : ℝ) * M₃ * τ ^ 2 := by
    refine norm_le_of_forall_abs_inner_le (by positivity) fun v hv ↦ ?_
    obtain ⟨hg, hge, hgd, hgM⟩ := scalarCutoff_proj_spec 3 hab hu hv
    have hsc := NumericalAnalysis.abs_diffQuot_sub_deriv_crankNicolson_le hτ
      (by simpa only [Nat.cast_ofNat] using hg) (hgM 3 (by omega) le_rfl M₃ hM₃)
    have hgd1 : deriv (scalarCutoff (fun r ↦ ⟪u r, v⟫_ℝ) t (t + τ)) (t + τ / 2) =
        ⟪deriv u (t + τ / 2), v⟫_ℝ := by
      rw [← iteratedDeriv_one, ← iteratedDeriv_one]
      exact hgd 1 (by omega) (t + τ / 2) hmid
    rw [show ⟪τ⁻¹ • (u (t + τ) - u t) - deriv u (t + τ / 2), v⟫_ℝ =
      (scalarCutoff (fun r ↦ ⟪u r, v⟫_ℝ) t (t + τ) (t + τ) -
        scalarCutoff (fun r ↦ ⟪u r, v⟫_ℝ) t (t + τ) t) / τ -
      deriv (scalarCutoff (fun r ↦ ⟪u r, v⟫_ℝ) t (t + τ)) (t + τ / 2) by
      rw [hge t ⟨le_rfl, hab.le⟩, hge (t + τ) ⟨hab.le, le_rfl⟩, hgd1,
        inner_sub_left, inner_smul_left, inner_sub_left, RCLike.conj_to_real]; ring]
    exact hsc
  have hA_diff : ‖twoLevelWeight (1 / 2) (u t) (u (t + τ)) - u (t + τ / 2)‖ ≤
      (1 / 8 : ℝ) * M₂ * τ ^ 2 := by
    have h1 := norm_twoLevelWeight_sub_eval_le hτ
      (show (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num) (hu.of_le (by norm_num)) hM₂
    rwa [show t + (1 / 2 : ℝ) * τ = t + τ / 2 by ring,
      show ((1 / 2 : ℝ) * (1 - 1 / 2) / 2) = (1 / 8 : ℝ) by norm_num] at h1
  calc _ ≤ ‖Bop‖ * ‖τ⁻¹ • (u (t + τ) - u t) - deriv u (t + τ / 2)‖ +
          ‖Aop‖ * ‖twoLevelWeight (1 / 2) (u t) (u (t + τ)) - u (t + τ / 2)‖ :=
        norm_twoOp_residual_le Bop Aop heq
    _ ≤ ‖Bop‖ * ((1 / 24 : ℝ) * M₃ * τ ^ 2) + ‖Aop‖ * ((1 / 8 : ℝ) * M₂ * τ ^ 2) := by gcongr
    _ = ((1 / 24 : ℝ) * ‖Bop‖ * M₃ + (1 / 8 : ℝ) * ‖Aop‖ * M₂) * τ ^ 2 := by ring

/-- Hilbert-space second-order midpoint approximation bound on a non-uniform time grid: for
`C^2` Hilbert-valued `φ` with `‖φ''‖ ≤ M` on `[t^{n-1/2}, t^{n+1/2}]`,
`‖σ̄_{n+1} • φ(t^{n+1/2}) + (1 - σ̄_{n+1}) • φ(t^{n-1/2}) - φ(t̄^n)‖ ≤`
`(M / 8) * (τ_{n+1} + τ_n) ^ 2`. -/
theorem nonuniformWeight_second_order_approx_hilbert {φ : ℝ → H} {τ : ℕ → ℝ} {M : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hτn : 0 < τ n) (hτn1 : 0 < τ (n + 1))
    (hφ : ContDiffOn ℝ 2 φ
      (Set.Icc ((gridTime τ (n - 1) + gridTime τ n) / 2)
        ((gridTime τ n + gridTime τ (n + 1)) / 2)))
    (hM : ∀ s ∈ Set.Icc ((gridTime τ (n - 1) + gridTime τ n) / 2)
        ((gridTime τ n + gridTime τ (n + 1)) / 2),
      ‖iteratedDeriv 2 φ s‖ ≤ M) :
    ‖nonuniformWeight τ n • φ ((gridTime τ n + gridTime τ (n + 1)) / 2) +
        (1 - nonuniformWeight τ n) • φ ((gridTime τ (n - 1) + gridTime τ n) / 2) -
        φ ((gridTime τ (n + 1) + gridTime τ (n - 1)) / 2)‖ ≤
      (M / 8) * (τ (n + 1) + τ n) ^ 2 := by
  let a : ℝ := (gridTime τ (n - 1) + gridTime τ n) / 2
  let b : ℝ := (gridTime τ n + gridTime τ (n + 1)) / 2
  let c : ℝ := (gridTime τ (n + 1) + gridTime τ (n - 1)) / 2
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hab : a < b := by simp only [a, b, Nat.add_sub_cancel, gridTime_succ]; linarith
  have hc_mem : c ∈ Set.Icc a b := by
    simp only [a, b, c, Nat.add_sub_cancel, gridTime_succ]; exact ⟨by linarith, by linarith⟩
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM c hc_mem)
  refine norm_le_of_forall_abs_inner_le (by positivity) fun v hv ↦ ?_
  obtain ⟨hg, hge, _, hgM⟩ := scalarCutoff_proj_spec 2 hab hφ hv
  have hsc := nonuniformWeight_second_order_approx (n := m + 1) (by omega) hτn hτn1
    (by simpa only [Nat.cast_ofNat] using hg) (hgM 2 (by omega) le_rfl M hM)
  change |⟪nonuniformWeight τ (m + 1) • φ b + (1 - nonuniformWeight τ (m + 1)) • φ a - φ c, v⟫_ℝ| ≤
    (M / 8) * (τ (m + 2) + τ (m + 1)) ^ 2
  rw [show ⟪nonuniformWeight τ (m + 1) • φ b + (1 - nonuniformWeight τ (m + 1)) • φ a - φ c, v⟫_ℝ =
      nonuniformWeight τ (m + 1) * scalarCutoff (fun r ↦ ⟪φ r, v⟫_ℝ) a b b +
        (1 - nonuniformWeight τ (m + 1)) * scalarCutoff (fun r ↦ ⟪φ r, v⟫_ℝ) a b a -
        scalarCutoff (fun r ↦ ⟪φ r, v⟫_ℝ) a b c by
    rw [hge a ⟨le_rfl, hab.le⟩, hge b ⟨hab.le, le_rfl⟩, hge c hc_mem,
      inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, RCLike.conj_to_real]]
  exact hsc

end TruncationErrorBounds

section EliminationUniquenessAndTwoStageFactorization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Existence and uniqueness of the reconstructed auxiliary sequence `w` in the algebraic
equivalence between the non-uniform three-level scheme for `y` and the coupled Crank–Nicolson
(`σ = 1 / 2`) two-level system `(y, w)`. -/
theorem nonuniformThreeLevel_existsUnique_twoLevel
    {C B A : H →L[ℝ] H} {τ : ℕ → ℝ} (hτ : ∀ k : ℕ, 1 ≤ k → 0 < τ k)
    {fHalf y : ℕ → H} {w0 : H}
    (hinit : C ((τ 1)⁻¹ • (y 1 - y 0)) + B (twoLevelWeight (1 / 2) (y 0) (y 1)) -
      twoLevelWeight (1 / 2) w0
        (w0 + τ 1 • (fHalf 0 - A (twoLevelWeight (1 / 2) (y 0) (y 1)))) = 0)
    (h3 : ∀ n : ℕ, 1 ≤ n → IsNonuniformThreeLevelEq C B A τ fHalf y n) :
    ∃! w : ℕ → H, IsComponentTwoLevelSol C B A τ (1 / 2) (y 0) w0 fHalf y w := by
  obtain ⟨w, hw⟩ := nonuniformThreeLevel_exists_twoLevel hτ hinit h3
  refine ⟨w, hw, fun w' hw' ↦ ?_⟩
  rcases (isComponentTwoLevelSol_iff C B A τ (1 / 2) (y 0) w0 fHalf y w).mp hw with ⟨_, hw0, heq⟩
  rcases (isComponentTwoLevelSol_iff C B A τ (1 / 2) (y 0) w0 fHalf y w').mp hw' with
    ⟨_, hw'0, heq'⟩
  funext n
  induction n with
  | zero => exact hw'0.trans hw0.symm
  | succ m ih =>
    have hτm : τ (m + 1) ≠ 0 := (hτ (m + 1) (by omega)).ne'
    have h1 := congrArg (fun z : H ↦ τ (m + 1) • z) (heq m).2
    have h2 := congrArg (fun z : H ↦ τ (m + 1) • z) (heq' m).2
    simp only [smul_add, smul_smul, mul_inv_cancel₀ hτm, one_smul] at h1 h2
    have hsub := add_right_cancel (h2.trans h1.symm)
    rw [ih] at hsub; exact sub_left_inj.mp hsub

/-- Monic `(D + c I)` factorization of the Crank–Nicolson (`σ = 1 / 2`) bi-parabolic step
operator for `α ≠ 0` and `τ ≠ 0`:
`R = (α * (τ / 2) ^ 2) • ((D + (τ / 2)⁻¹ • 1) ∘L (D + (α⁻¹ + (τ / 2)⁻¹) • 1))`. -/
theorem biParabolicStepOp_half_monic_factorization
    (D : H →L[ℝ] H) {α τ : ℝ} (hα : α ≠ 0) (hτ : τ ≠ 0) :
    twoLevelStepOp (biParabolicC α) (biParabolicB D α) (biParabolicA D α) τ (1 / 2) =
      (α * (τ / 2) ^ 2) • ((D + (τ / 2)⁻¹ • (1 : H →L[ℝ] H)) ∘L
        (D + (α⁻¹ + (τ / 2)⁻¹) • (1 : H →L[ℝ] H))) := by
  rw [biParabolicStepOp_half_factorization D α τ]; ext x
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, one_apply_eq_self,
    map_add, map_smul, smul_add, smul_smul]
  rw [show α * (τ / 2) ^ 2 * (α⁻¹ + (τ / 2)⁻¹) = τ / 2 * (τ / 2 + α) by field_simp [hα, hτ],
    show α * (τ / 2) ^ 2 * (τ / 2)⁻¹ = α * (τ / 2) by field_simp [hτ],
    show α * (τ / 2) ^ 2 * ((α⁻¹ + (τ / 2)⁻¹) * (τ / 2)⁻¹) = τ / 2 + α by field_simp [hα, hτ],
    show α * (τ / 2) * (τ / 2) = α * (τ / 2) ^ 2 by ring]; module

/-- Two-stage `(D + c I)` inversion of the Crank–Nicolson (`σ = 1 / 2`) bi-parabolic step
operator for self-adjoint nonnegative `D`, `0 < α`, and `0 < τ`: both monic factors
`L₁ = D + (τ / 2)⁻¹ • 1` and `L₂ = D + (α⁻¹ + (τ / 2)⁻¹) • 1` are strictly positive, and
solving `L₁ z = (α * (τ / 2) ^ 2)⁻¹ • χ`, `L₂ yNext = z` yields the unique solution of
`twoLevelStepOp (biParabolicC α) (biParabolicB D α) (biParabolicA D α) τ (1 / 2) yNext = χ`. -/
theorem biParabolicStepOp_twoStage_solve [CompleteSpace H]
    {D : H →L[ℝ] H} (hD_sa : IsSelfAdjoint D) (hD_nonneg : 0 ≤ D)
    {α τ : ℝ} (hα : 0 < α) (hτ : 0 < τ) (χ : H) :
    let L₁ : H →L[ℝ] H := D + (τ / 2)⁻¹ • (1 : H →L[ℝ] H)
    let L₂ : H →L[ℝ] H := D + (α⁻¹ + (τ / 2)⁻¹) • (1 : H →L[ℝ] H)
    let z : H := Ring.inverse L₁ ((α * (τ / 2) ^ 2)⁻¹ • χ)
    let yNext : H := Ring.inverse L₂ z
    IsStrictlyPositive L₁ ∧ IsStrictlyPositive L₂ ∧
      L₁ z = (α * (τ / 2) ^ 2)⁻¹ • χ ∧ L₂ yNext = z ∧
      (∀ y : H,
        twoLevelStepOp (biParabolicC α) (biParabolicB D α) (biParabolicA D α) τ (1 / 2) y = χ ↔
          y = yNext) := by
  let L₁ : H →L[ℝ] H := D + (τ / 2)⁻¹ • (1 : H →L[ℝ] H)
  let L₂ : H →L[ℝ] H := D + (α⁻¹ + (τ / 2)⁻¹) • (1 : H →L[ℝ] H)
  have hL₁ : IsStrictlyPositive L₁ := by
    simpa only [one_smul] using isStrictlyPositive_smul_add_smul_one hD_sa hD_nonneg
      (a := 1) (b := (τ / 2)⁻¹) zero_le_one (by positivity)
  have hL₂ : IsStrictlyPositive L₂ := by
    simpa only [one_smul] using isStrictlyPositive_smul_add_smul_one hD_sa hD_nonneg
      (a := 1) (b := α⁻¹ + (τ / 2)⁻¹) zero_le_one (by positivity)
  let z : H := Ring.inverse L₁ ((α * (τ / 2) ^ 2)⁻¹ • χ)
  let yNext : H := Ring.inverse L₂ z
  have hz : L₁ z = (α * (τ / 2) ^ 2)⁻¹ • χ := apply_ringInverse_self hL₁ _
  have hyNext : L₂ yNext = z := apply_ringInverse_self hL₂ z
  have hc_ne : α * (τ / 2) ^ 2 ≠ 0 := by positivity
  refine ⟨hL₁, hL₂, hz, hyNext, fun y ↦ ?_⟩
  rw [biParabolicStepOp_half_monic_factorization D hα.ne' hτ.ne']
  simp only [smul_apply, ContinuousLinearMap.comp_apply]
  change (α * (τ / 2) ^ 2) • L₁ (L₂ y) = χ ↔ y = yNext
  constructor
  · intro h
    have h1 : L₁ (L₂ y) = (α * (τ / 2) ^ 2)⁻¹ • χ := by
      have hmul := congrArg (fun w : H ↦ (α * (τ / 2) ^ 2)⁻¹ • w) h
      rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hmul
    have h2 : L₂ y = z := by
      simpa only [ringInverse_apply_self hL₁] using congrArg (fun w : H ↦ Ring.inverse L₁ w) h1
    simpa only [ringInverse_apply_self hL₂] using congrArg (fun w : H ↦ Ring.inverse L₂ w) h2
  · rintro rfl
    rw [hyNext, hz, smul_smul, mul_inv_cancel₀ hc_ne, one_smul]

end EliminationUniquenessAndTwoStageFactorization

section UndampedAndTruncationWitness

private lemma hasDerivAt_exp_neg_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u0 : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-s) • u0) ((-Real.exp (-t)) • u0) t :=
  (by simpa only [mul_neg, mul_one] using (hasDerivAt_neg t).exp :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t).smul_const u0

private lemma iteratedDeriv_exp_neg_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u0 : E) :
    ∀ k : ℕ, iteratedDeriv k (fun s : ℝ ↦ Real.exp (-s) • u0) =
      fun t : ℝ ↦ ((-1 : ℝ) ^ k * Real.exp (-t)) • u0 := by
  intro k
  induction k with
  | zero => ext t; simp
  | succ k ih =>
    ext t
    rw [iteratedDeriv_succ, ih,
      ((by simpa only [mul_neg, mul_one] using (hasDerivAt_neg t).exp :
        HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t).const_mul
        ((-1 : ℝ) ^ k)).smul_const u0 |>.deriv, pow_succ]
    congr 1; ring

/-- Concrete non-degenerate intended-domain witness on `DiscreteL2Space (Fin 2) (1 / 3)` verifying:
1. the undamped case `B = 0` (`ν_B = 0`, Remark 3) with strictly positive `C = 1`,
   `A = dirichletLaplacian1DCLM 2 (1 / 3)`, and nonzero constant forcing `f = fun _ ↦ u0`
   (`u0 = biParabolicInitialGrid 2 (1 / 3) ≠ 0`), solving `IsSecondOrderEvolutionSol` and
   instantiating `firstOrderSystem_apriori_estimate`, `existsUnique_componentTwoLevelSol`, and
   `componentTwoLevel_stability` on non-uniform time steps;
2. non-vacuous instantiations of both `uniformThreeLevel_truncation_error` and
   `vectorTwoLevel_crankNicolson_second_order_truncation_error` on the smooth non-constant
   trajectory `t ↦ Real.exp (-t) • u0` with nonzero forcing. -/
theorem undamped_nonzeroForcing_witness :
    let h : ℝ := 1 / 3
    let _inst : Fact (0 < h) := ⟨by norm_num⟩
    let H := NumericalAnalysis.DiscreteL2Space (Fin 2) h
    let C : H →L[ℝ] H := 1
    let B : H →L[ℝ] H := 0
    let A : H →L[ℝ] H := dirichletLaplacian1DCLM 2 h
    let u0 : H := biParabolicInitialGrid 2 h
    let f : ℝ → H := fun _ ↦ u0
    let fDisc : ℕ → H := fun _ ↦ u0
    let τ : ℕ → ℝ := randomTimeStep (1 / 10) (1 / 2) (fun k ↦ if Even k then 0 else 1)
    let uExp : ℝ → H := fun s ↦ Real.exp (-s) • u0
    let M : ℝ := Real.exp (1 / 10) * ‖u0‖
    u0 ≠ 0 ∧ (∀ z : H, 0 ≤ ⟪B z, z⟫_ℝ) ∧
    IsSecondOrderEvolutionSol C B A f (fun _ ↦ Ring.inverse A u0) (fun _ ↦ 0) (fun _ ↦ 0)
      (Ring.inverse A u0) 0 ∧
    (∀ t : ℝ, 0 ≤ t →
      Real.sqrt (C.deformedNorm (Ring.inverse A u0) ^ 2 + (Ring.inverse A).deformedNorm 0 ^ 2) ≤
        Real.sqrt (C.deformedNorm (Ring.inverse A u0) ^ 2 + (Ring.inverse A).deformedNorm 0 ^ 2) +
          ∫ s in (0 : ℝ)..t, (Ring.inverse A).deformedNorm (f s)) ∧
    (∃! sol : (ℕ → H) × (ℕ → H),
      IsComponentTwoLevelSol C B A τ (1 / 2) (Ring.inverse A u0) 0 fDisc sol.1 sol.2 ∧
      ∀ n : ℕ,
        Real.sqrt (C.deformedNorm (sol.1 (n + 1)) ^ 2 +
            (Ring.inverse A).deformedNorm (sol.2 (n + 1)) ^ 2) ≤
          Real.sqrt (C.deformedNorm (Ring.inverse A u0) ^ 2 + (Ring.inverse A).deformedNorm 0 ^ 2) +
            ∑ k ∈ Finset.range (n + 1), τ (k + 1) * (Ring.inverse A).deformedNorm (fDisc k)) ∧
    uExp 0 ≠ uExp (1 / 10) ∧ A (uExp 0) ≠ 0 ∧
    ‖C (((1 / 10 : ℝ) ^ 2)⁻¹ • (uExp (1 / 10) - (2 : ℝ) • uExp 0 + uExp (-(1 / 10 : ℝ)))) +
        (1 : H →L[ℝ] H) ((2 * (1 / 10 : ℝ))⁻¹ • (uExp (1 / 10) - uExp (-(1 / 10 : ℝ)))) +
        A (threeLevelWeight (1 / 4) (uExp (-(1 / 10 : ℝ))) (uExp 0) (uExp (1 / 10))) -
        A (uExp 0)‖ ≤
      ((1 / 12 : ℝ) * ‖C‖ * M + (1 / 6 : ℝ) * ‖(1 : H →L[ℝ] H)‖ * M +
        |(1 / 4 : ℝ)| * ‖A‖ * M) * (1 / 10 : ℝ) ^ 2 ∧
    ‖(1 : H →L[ℝ] H) ((1 / 10 : ℝ)⁻¹ • (uExp (1 / 10) - uExp 0)) +
        A (twoLevelWeight (1 / 2) (uExp 0) (uExp (1 / 10))) -
        (-uExp (1 / 20) + A (uExp (1 / 20)))‖ ≤
      ((1 / 24 : ℝ) * ‖(1 : H →L[ℝ] H)‖ * M + (1 / 8 : ℝ) * ‖A‖ * M) * (1 / 10 : ℝ) ^ 2 := by
  intro h _inst H C B A u0 f fDisc τ uExp M
  have hu0_ne : u0 ≠ 0 := by
    intro h0
    have hval : (biParabolicInitialGrid 2 h) ⟨0, by omega⟩ = 0 :=
      congrArg (fun v : H ↦ v ⟨0, by omega⟩) h0
    rw [biParabolicInitialGrid_apply] at hval; norm_num [h] at hval
  have hC : IsStrictlyPositive C := isStrictlyPositive_one
  have hB_sa : IsSelfAdjoint B := by rw [IsSelfAdjoint, star_zero]
  have hB_nn : ∀ z : H, 0 ≤ ⟪B z, z⟫_ℝ := fun z ↦ by simp [B]
  have hA_sa : IsSelfAdjoint A := isSelfAdjoint_dirichletLaplacian1DCLM 2 h
  have hA : IsStrictlyPositive A := isStrictlyPositive_dirichletLaplacian1DCLM 2 h
  have hA_nn : ∀ z : H, 0 ≤ ⟪A z, z⟫_ℝ := fun z ↦
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hA.nonneg).inner_nonneg_left z
  have h2nd : IsSecondOrderEvolutionSol C B A f (fun _ ↦ Ring.inverse A u0) (fun _ ↦ 0)
      (fun _ ↦ 0) (Ring.inverse A u0) 0 := by
    rw [isSecondOrderEvolutionSol_iff]
    exact ⟨rfl, rfl, fun t _ ↦ hasDerivWithinAt_const t (Set.Ici 0) _,
      fun t _ ↦ hasDerivWithinAt_const t (Set.Ici 0) _,
      fun t _ ↦ by simp only [C, B, f, map_zero, zero_add, apply_ringInverse_self hA]⟩
  have h1st : IsFirstOrderSystemSol C B A f (fun _ ↦ Ring.inverse A u0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 0) (Ring.inverse A u0) 0 := by
    simpa only [C, B, map_zero, zero_apply, add_zero] using firstOrderSystem_of_secondOrder hA h2nd
  have hτ : ∀ k : ℕ, 1 ≤ k → 0 < τ k := fun k _ ↦
    (randomTimeStep_bounds (by norm_num) (fun j ↦ by split_ifs <;> simp) k 0).2.2.1
  have huExp_smooth : ContDiff ℝ ⊤ uExp :=
    (Real.contDiff_exp.comp contDiff_neg).smul contDiff_const
  have hM_bound : ∀ k : ℕ, ∀ s ∈ Set.Icc (-(1 / 10 : ℝ)) (1 / 10),
      ‖iteratedDeriv k uExp s‖ ≤ M := fun k s hs ↦ by
    rw [iteratedDeriv_exp_neg_smul u0 k, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hs.1])) (norm_nonneg u0)
  refine ⟨hu0_ne, hB_nn, h2nd,
    fun t ht ↦ firstOrderSystem_apriori_estimate hC hB_nn hA h1st continuousOn_const ht, ?_,
    ?_, ?_, ?_, ?_⟩
  · obtain ⟨⟨y, w⟩, hsol, huniq⟩ := existsUnique_componentTwoLevelSol hC hB_sa hB_nn hA_sa hA_nn
      (by norm_num : (0 : ℝ) ≤ 1 / 2) hτ (Ring.inverse A u0) 0 fDisc
    exact ⟨(y, w), ⟨hsol, fun n ↦ componentTwoLevel_stability hC hB_nn hA le_rfl hτ hsol n⟩,
      fun ⟨y', w'⟩ ⟨hsol', _⟩ ↦ huniq (y', w') hsol'⟩
  · intro heq
    rcases smul_eq_zero.mp (by rw [sub_smul]; exact sub_eq_zero.mpr heq :
      (Real.exp (-0) - Real.exp (-(1 / 10 : ℝ))) • u0 = 0) with hsc | hu0
    · linarith [Real.exp_lt_exp.mpr (by norm_num : -(1 / 10 : ℝ) < -0)]
    · exact hu0_ne hu0
  · intro h0
    have h1 : uExp 0 = 0 := by
      calc uExp 0 = Ring.inverse A (A (uExp 0)) := (ringInverse_apply_self hA _).symm
        _ = 0 := by rw [h0, map_zero]
    simp only [uExp, neg_zero, Real.exp_zero, one_smul] at h1; exact hu0_ne h1
  · have h3_eq : C (iteratedDeriv 2 uExp 0) + (1 : H →L[ℝ] H) (deriv uExp 0) + A (uExp 0) =
        A (uExp 0) := by
      rw [iteratedDeriv_exp_neg_smul u0 2, (hasDerivAt_exp_neg_smul u0 0).deriv]
      simp only [C, one_apply_eq_self, neg_zero, Real.exp_zero, even_two, Even.neg_pow, one_pow,
        mul_one, one_smul, neg_smul, add_neg_cancel, zero_add]
    simpa only [zero_add, zero_sub] using uniformThreeLevel_truncation_error C (1 : H →L[ℝ] H) A
      (u := uExp) (t := 0) (τ := 1 / 10) (σ := 1 / 4) (M₂ := M) (M₃ := M) (M₄ := M) (by norm_num)
      (huExp_smooth.of_le le_top).contDiffOn
      (fun s hs ↦ hM_bound 2 s (by simpa only [zero_sub, zero_add] using hs))
      (fun s hs ↦ hM_bound 3 s (by simpa only [zero_sub, zero_add] using hs))
      (fun s hs ↦ hM_bound 4 s (by simpa only [zero_sub, zero_add] using hs)) h3_eq
  · have h2_eq : (1 : H →L[ℝ] H) (deriv uExp (0 + (1 / 10 : ℝ) / 2)) +
        A (uExp (0 + (1 / 10 : ℝ) / 2)) = -uExp (1 / 20) + A (uExp (1 / 20)) := by
      rw [show (0 : ℝ) + (1 / 10 : ℝ) / 2 = 1 / 20 by norm_num,
        (hasDerivAt_exp_neg_smul u0 (1 / 20)).deriv]
      simp only [uExp, one_apply_eq_self, neg_smul]
    simpa only [zero_add] using vectorTwoLevel_crankNicolson_second_order_truncation_error
      (1 : H →L[ℝ] H) A (u := uExp) (t := 0) (τ := 1 / 10) (M₂ := M) (M₃ := M) (by norm_num)
      (huExp_smooth.of_le le_top).contDiffOn
      (fun s hs ↦ hM_bound 2 s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (fun s hs ↦ hM_bound 3 s ⟨by linarith [hs.1], by linarith [hs.2]⟩) h2_eq

end UndampedAndTruncationWitness

end Papers.arxiv_2303_00421
