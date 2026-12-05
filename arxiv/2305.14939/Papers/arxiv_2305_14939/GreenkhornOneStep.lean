module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianzhou Luo, Dingchuan Yang, Ke Wei,
   "Improved Complexity Analysis of the Sinkhorn and Greenkhorn Algorithms for Optimal
   Transport", arXiv:2305.14939, https://arxiv.org/abs/2305.14939. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14939.Defs
public import Papers.arxiv_2305_14939.KantorovichAndPinsker
public import Papers.arxiv_2305_14939.DualTransformsAndEquicontinuity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Generalized Pinsker, Greenkhorn One-Step Improvement, and Nonexpansiveness

This module formalizes nonnegativity and the generalized Pinsker inequality for the unnormalized
scalar Bregman/KL divergence (`\eqref{eq:tmp_ke03}`), the one-step dual objective improvement of
the Greenkhorn algorithm in both small-KL and large-KL regimes (Lemma 3.3), and the
`ℓ_∞`-nonexpansiveness of Greenkhorn dual iterates (Lemma 3.4) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Both canonical deterministic tie-breaking
(`greenkhornUV`) and general rectangular greedy updates (`Algorithm 3`, arbitrary tie-breaking) are
supported.

## Main declarations

* `Papers.arxiv_2305_14939.scalarKL_nonneg`,
  `Papers.arxiv_2305_14939.scalarKL_nonneg_of_eq_zero`,
  `Papers.arxiv_2305_14939.klDivVec_eq_sum_log`,
  `Papers.arxiv_2305_14939.generalized_pinsker_scalarKL`: nonnegativity and generalized Pinsker
  inequality (`\eqref{eq:tmp_ke03}`) for `scalarKL`.
* `Papers.arxiv_2305_14939.greenkhornGreedyStep`,
  `Papers.arxiv_2305_14939.greenkhornGreedyStep_one_step_improve_le_one`,
  `Papers.arxiv_2305_14939.greenkhornGreedyStep_one_step_improve_gt_one`,
  `Papers.arxiv_2305_14939.greenkhorn_dual_one_step_improve_le_one`,
  `Papers.arxiv_2305_14939.greenkhorn_dual_one_step_improve_gt_one`: one-step dual objective
  improvement bounds (Lemma 3.3).
* `Papers.arxiv_2305_14939.greenkhornGreedyStep_linfty_nonincreasing`,
  `Papers.arxiv_2305_14939.greenkhorn_linfty_nonincreasing`: `ℓ_∞`-nonexpansiveness of
  Greenkhorn dual iterates (Lemma 3.4).

## Source correspondence

* Section 3 and Appendix C (`\eqref{eq:tmp_ke03}`):
  all results in this module.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_14939

section GeneralizedPinsker

variable {ι : Type*}

/-- Nonnegativity of the scalar Bregman/KL divergence `ρ(x, y) = y - x + x log(x / y)` for
`x ≥ 0` and `y > 0`. -/
theorem scalarKL_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ scalarKL x y := by
  rcases eq_or_lt_of_le hx with rfl | hx0
  · simp [hy.le]
  · rw [scalarKL_def]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hy hx0)
    have hinv : Real.log (x / y) = -Real.log (y / x) := by
      rw [Real.log_div hx0.ne' hy.ne', Real.log_div hy.ne' hx0.ne']; ring
    have hxne : x ≠ 0 := hx0.ne'
    have hmul : x * (y / x - 1) = y - x := by field_simp
    have hle : x * (-(y / x - 1)) ≤ x * (-Real.log (y / x)) :=
      mul_le_mul_of_nonneg_left (neg_le_neg hlog) hx
    calc 0 = x * (-(y / x - 1)) + (y - x) := by linarith
      _ ≤ x * (-Real.log (y / x)) + (y - x) := by linarith
      _ = y - x + x * Real.log (x / y) := by rw [hinv]; ring

/-- Nonnegativity of `scalarKL x y` for `x ≥ 0` and `y ≥ 0` under absolute continuity
`y = 0 → x = 0`. -/
theorem scalarKL_nonneg_of_eq_zero {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : y = 0 → x = 0) :
    0 ≤ scalarKL x y := by
  rcases eq_or_lt_of_le hy with rfl | hy0
  · simp [hxy rfl]
  · exact scalarKL_nonneg hx hy0

/-- When `x` and `y` have the same total mass, `klDivVec x y = ∑ i, x i * Real.log (x i / y i)`. -/
theorem klDivVec_eq_sum_log [Fintype ι] {x y : ι → ℝ} (hsum : ∑ i, x i = ∑ i, y i) :
    klDivVec x y = ∑ i, x i * Real.log (x i / y i) := by
  rw [klDivVec_def]
  simp only [scalarKL_def, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith

private theorem sub_one_sub_log_ge_fifth_sq {S : ℝ} (hS : 0 < S)
    (hbound : S - 1 - Real.log S ≤ 1) :
    (S - 1) ^ 2 ≤ 5 * (S - 1 - Real.log S) := by
  let g : ℝ → ℝ := fun t ↦ t - 1 - Real.log t - (t - 1) ^ 2 / 5
  have hg_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g (-(2 * t - 5) * (t - 1) / (5 * t)) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.ne'
    have h1 : HasDerivAt (fun t ↦ t - 1) 1 t := (hasDerivAt_id t).sub_const 1
    have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
    have h3 : HasDerivAt (fun t ↦ (t - 1) ^ 2 / 5) ((2 * (t - 1) ^ 1 * 1) / 5) t :=
      (((hasDerivAt_id t).sub_const 1).pow 2).div_const 5
    convert (h1.sub h2).sub h3 using 1; field_simp; ring
  have hg_cont : ∀ s ⊆ Set.Ioi (0 : ℝ), ContinuousOn g s :=
    fun _ hs t ht ↦ (hg_deriv t (hs ht)).continuousAt.continuousWithinAt
  have hg_diff : ∀ s : Set ℝ, interior s ⊆ Set.Ioi (0 : ℝ) → DifferentiableOn ℝ g (interior s) :=
    fun _ hs t ht ↦ (hg_deriv t (hs ht)).differentiableAt.differentiableWithinAt
  have hg1 : g 1 = 0 := by simp [g]
  have hlog32 : Real.log (3.2 : ℝ) < 1.2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1.2 by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum; linarith
  have hS_le : S ≤ 3.2 := by
    by_contra hgt; push Not at hgt
    have hmono : MonotoneOn (fun t ↦ t - 1 - Real.log t) (Set.Ici (3.2 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 3.2) ?_ ?_ ?_
      · intro t ht; have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
        exact (((hasDerivAt_id t).sub_const 1).sub
          (Real.hasDerivAt_log ht0.ne')).continuousAt.continuousWithinAt
      · intro t ht; rw [interior_Ici] at ht
        have ht0 : 0 < t := lt_trans (by norm_num : (0 : ℝ) < 3.2) ht
        exact (((hasDerivAt_id t).sub_const 1).sub
          (Real.hasDerivAt_log ht0.ne')).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Ici] at ht
        have ht0 : 0 < t := lt_trans (by norm_num : (0 : ℝ) < 3.2) ht
        have hderiv : HasDerivAt (fun t ↦ t - 1 - Real.log t) (1 - t⁻¹) t :=
          ((hasDerivAt_id t).sub_const 1).sub (Real.hasDerivAt_log ht0.ne')
        rw [hderiv.deriv]
        have hinv : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_trans (by norm_num) ht.le)
        linarith
    have hge := hmono Set.self_mem_Ici hgt.le hgt.le
    dsimp only at hge; linarith
  have hg_nonneg : 0 ≤ g S := by
    rcases le_total S 1 with hS1 | h1S
    · have ganti : AntitoneOn g (Set.Ioc (0 : ℝ) 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
          (hg_cont _ fun _ ht ↦ ht.1)
          (hg_diff _ fun _ ht ↦ by rw [interior_Ioc] at ht; exact ht.1)
          (fun t ht ↦ by
            rw [interior_Ioc] at ht; rw [(hg_deriv t ht.1).deriv]
            exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [ht.1, ht.2])
              (mul_nonneg (by norm_num) ht.1.le))
      exact hg1 ▸ ganti ⟨hS, hS1⟩ (Set.right_mem_Ioc.mpr zero_lt_one) hS1
    · rcases le_total S 2.5 with hS25 | h25S
      · have gmono : MonotoneOn g (Set.Icc (1 : ℝ) 2.5) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 1 2.5)
            (hg_cont _ fun _ ht ↦ lt_of_lt_of_le zero_lt_one ht.1)
            (hg_diff _ fun _ ht ↦ by rw [interior_Icc] at ht; exact lt_trans zero_lt_one ht.1)
            (fun t ht ↦ by
              rw [interior_Icc] at ht; have ht0 := lt_trans zero_lt_one ht.1
              rw [(hg_deriv t ht0).deriv]
              exact div_nonneg (by nlinarith [ht.1, ht.2]) (mul_nonneg (by norm_num) ht0.le))
        exact hg1 ▸ gmono ⟨le_rfl, by norm_num⟩ ⟨h1S, hS25⟩ h1S
      · have ganti2 : AntitoneOn g (Set.Icc (2.5 : ℝ) 3.2) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc 2.5 3.2)
            (hg_cont _ fun _ ht ↦ lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2.5) ht.1)
            (hg_diff _ fun _ ht ↦ by
              rw [interior_Icc] at ht; exact lt_trans (by norm_num : (0 : ℝ) < 2.5) ht.1)
            (fun t ht ↦ by
              rw [interior_Icc] at ht
              have ht0 := lt_trans (by norm_num : (0 : ℝ) < 2.5) ht.1
              rw [(hg_deriv t ht0).deriv]
              exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [ht.1, ht.2])
                (mul_nonneg (by norm_num) ht0.le))
        have hg32 : 0 ≤ g 3.2 := by dsimp [g]; linarith
        exact hg32.trans (ganti2 ⟨h25S, hS_le⟩ ⟨by norm_num, le_rfl⟩ hS_le)
  dsimp [g] at hg_nonneg; linarith

/-- Generalized Pinsker inequality for the unnormalized scalar KL (`\eqref{eq:tmp_ke03}`):
for `x ∈ Δ_ι` and `y > 0` with `∑_i ρ(x_i, y_i) ≤ 1`, `‖x - y‖₁^2 ≤ 7 ∑_i ρ(x_i, y_i)`. -/
theorem generalized_pinsker_scalarKL [Fintype ι] {x y : ι → ℝ}
    (hx : IsProbVec x) (hy : ∀ i, 0 < y i) (hkl : klDivVec x y ≤ 1) :
    l1NormVec (fun i ↦ x i - y i) ^ 2 ≤ 7 * klDivVec x y := by
  have : Nonempty ι := hx.nonempty
  obtain ⟨hx0, hx_sum⟩ := (isProbVec_iff x).1 hx
  let S : ℝ := ∑ i, y i
  have hS : 0 < S := Finset.sum_pos (fun i _ ↦ hy i) Finset.univ_nonempty
  let ybar : ι → ℝ := fun i ↦ y i / S
  have hybar_pos : ∀ i, 0 < ybar i := fun i ↦ div_pos (hy i) hS
  have hybar_sum : ∑ i, ybar i = 1 := by
    simp only [ybar, div_eq_mul_inv, ← Finset.sum_mul]; exact mul_inv_cancel₀ hS.ne'
  have hybar : IsProbVec ybar := (isProbVec_iff ybar).2 ⟨fun i ↦ (hybar_pos i).le, hybar_sum⟩
  have hdecomp : klDivVec x y = (S - 1 - Real.log S) + klDivVec x ybar := by
    rw [klDivVec_def, klDivVec_eq_sum_log (hx_sum.trans hybar_sum.symm)]
    have h1 : ∑ i, scalarKL (x i) (y i) = S - 1 + ∑ i, x i * Real.log (x i / y i) := by
      simp only [scalarKL_def, Finset.sum_add_distrib, Finset.sum_sub_distrib]; dsimp [S]; linarith
    have h2 : ∑ i, x i * Real.log (x i / ybar i) =
        (∑ i, x i * Real.log (x i / y i)) + Real.log S := by
      have hterm : ∀ i, x i * Real.log (x i / ybar i) =
          x i * Real.log (x i / y i) + x i * Real.log S := by
        intro i; rcases eq_or_lt_of_le (hx0 i) with hxi0 | hxipos
        · simp [← hxi0]
        · dsimp [ybar]
          rw [div_div_eq_mul_div, Real.log_div (mul_ne_zero hxipos.ne' hS.ne') (hy i).ne',
            Real.log_mul hxipos.ne' hS.ne', Real.log_div hxipos.ne' (hy i).ne']; ring
      simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hx_sum, one_mul]
    linarith
  have hybar_kl_nonneg : 0 ≤ klDivVec x ybar := by
    rw [klDivVec_def]; exact Finset.sum_nonneg fun i _ ↦ scalarKL_nonneg (hx0 i) (hybar_pos i)
  have hS_sq : (S - 1) ^ 2 ≤ 5 * (S - 1 - Real.log S) :=
    sub_one_sub_log_ge_fifth_sq hS (by linarith)
  have hpinsker : l1NormVec (fun i ↦ x i - ybar i) ^ 2 ≤ 2 * klDivVec x ybar :=
    two_mul_klDivVec_ge_sq_l1NormVec hx hybar (fun i hi ↦ absurd hi (hybar_pos i).ne')
  have htri : l1NormVec (fun i ↦ x i - y i) ≤ |S - 1| + l1NormVec (fun i ↦ x i - ybar i) := by
    have hdiff : l1NormVec (fun i ↦ ybar i - y i) = |S - 1| := by
      rw [l1NormVec_def]
      have hterm : ∀ i, |ybar i - y i| = y i * (|S - 1| / S) := fun i ↦ by
        dsimp [ybar]
        have heq : y i / S - y i = y i * ((1 - S) / S) := by field_simp
        rw [heq, abs_mul, abs_of_pos (hy i), abs_div, abs_of_pos hS, abs_sub_comm]
      simp only [hterm, ← Finset.sum_mul]; dsimp [S]; rw [mul_div_cancel₀ _ hS.ne']
    rw [← hdiff, l1NormVec_def, l1NormVec_def, l1NormVec_def, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by
      have heq : x i - y i = (ybar i - y i) + (x i - ybar i) := by ring
      rw [heq]; exact abs_add_le _ _
  let u : ℝ := |S - 1|
  let v : ℝ := l1NormVec (fun i ↦ x i - ybar i)
  have hsq1 : l1NormVec (fun i ↦ x i - y i) ^ 2 ≤ (u + v) ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg (l1NormVec_nonneg _),
        abs_of_nonneg (add_nonneg (abs_nonneg _) (l1NormVec_nonneg _))]
      exact htri)
  have hsq2 : (u + v) ^ 2 ≤ (7 / 5 : ℝ) * u ^ 2 + (7 / 2 : ℝ) * v ^ 2 := by
    nlinarith [sq_nonneg (2 * u - 5 * v)]
  have husq : u ^ 2 = (S - 1) ^ 2 := sq_abs (S - 1)
  dsimp [u, v] at hsq1 hsq2 husq
  linarith [hdecomp, hS_sq, hpinsker]

end GeneralizedPinsker

section GreenkhornOneStepAndNonexpansive

variable {ι κ : Type*}

/-- One greedy Greenkhorn coordinate-scaling step choosing row `I` when
`ρ(a I, (diag(u) K diag(v) 1) I) > ρ(b J, ((diag(u) K diag(v))ᵀ 1) J)` and column `J`
otherwise (Algorithm 3 with arbitrary tie-breaking). -/
noncomputable def greenkhornGreedyStep [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (K : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (I : ι) (J : κ)
    (u : ι → ℝ) (v : κ → ℝ) : (ι → ℝ) × (κ → ℝ) :=
  let P := diagScalingMat K u v
  if scalarKL (a I) (rowSums P I) > scalarKL (b J) (colSums P J) then
    (Function.update u I (K.sinkhornUpdate a v I), v)
  else
    (u, Function.update v J (K.transpose.sinkhornUpdate b u J))

theorem greenkhornGreedyStep_def [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (K : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (I : ι) (J : κ) (u : ι → ℝ) (v : κ → ℝ) :
    greenkhornGreedyStep K a b I J u v =
      if scalarKL (a I) (rowSums (diagScalingMat K u v) I) >
          scalarKL (b J) (colSums (diagScalingMat K u v) J) then
        (Function.update u I (K.sinkhornUpdate a v I), v)
      else
        (u, Function.update v J (K.transpose.sinkhornUpdate b u J)) :=
  (rfl)

theorem greenkhornGreedyStep_pos [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    [DecidableEq ι] [DecidableEq κ]
    {K : Matrix ι κ ℝ} (hK : ∀ i j, 0 < K i j) {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    {b : κ → ℝ} (hb : ∀ j, 0 < b j) {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    {v : κ → ℝ} (hv : ∀ j, 0 < v j) (I : ι) (J : κ) :
    (∀ i, 0 < (greenkhornGreedyStep K a b I J u v).1 i) ∧
      (∀ j, 0 < (greenkhornGreedyStep K a b I J u v).2 j) := by
  rw [greenkhornGreedyStep_def]
  split_ifs
  · refine ⟨fun i ↦ ?_, hv⟩
    dsimp only; rw [Function.update_apply]
    split_ifs
    · exact Matrix.sinkhornUpdate_pos hK ha hv _
    · exact hu i
  · refine ⟨hu, fun j ↦ ?_⟩
    dsimp only; rw [Function.update_apply]
    split_ifs
    · have hKt : ∀ j' i', 0 < K.transpose j' i' := fun j' i' ↦ by simpa using hK i' j'
      exact Matrix.sinkhornUpdate_pos hKt hb hu _
    · exact hv j

theorem greenkhornStep_eq_greedy [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    [DecidableEq ι] [DecidableEq κ]
    (K : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (uv : (ι → ℝ) × (κ → ℝ)) :
    let P := diagScalingMat K uv.1 uv.2
    greenkhornStep K a b uv =
      greenkhornGreedyStep K a b (greenkhornRowIdx a P) (greenkhornColIdx b P) uv.1 uv.2 := by
  intro P
  by_cases hcond :
      scalarKL (a (greenkhornRowIdx a P)) (rowSums P (greenkhornRowIdx a P)) >
        scalarKL (b (greenkhornColIdx b P)) (colSums P (greenkhornColIdx b P))
  · rw [greenkhornStep_row K a b uv hcond, greenkhornGreedyStep_def]
    exact (ite_eq_left_of_eq_true _ _ (eq_true hcond)).symm
  · rw [greenkhornStep_col K a b uv hcond, greenkhornGreedyStep_def]
    exact (ite_eq_right_of_eq_false _ _ (eq_false hcond)).symm

private theorem greenkhornGreedyStep_dual_diff [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    [DecidableEq ι] [DecidableEq κ]
    (C : Matrix ι κ ℝ) {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    {b : κ → ℝ} (hb : ∀ j, 0 < b j) {γ : ℝ} (hγ : 0 < γ)
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) {v : κ → ℝ} (hv : ∀ j, 0 < v j)
    (I : ι) (J : κ) :
    let K := gibbsKernel C γ
    let P := diagScalingMat K u v
    let uv' := greenkhornGreedyStep K a b I J u v
    entropicDualObj C a b γ (fun i ↦ γ * Real.log (uv'.1 i))
        (fun j ↦ γ * Real.log (uv'.2 j)) -
      entropicDualObj C a b γ (fun i ↦ γ * Real.log (u i))
        (fun j ↦ γ * Real.log (v j)) =
      γ * max (scalarKL (a I) (rowSums P I)) (scalarKL (b J) (colSums P J)) := by
  intro K P uv'
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hexp_eq : ∀ (u₀ : ι → ℝ) (v₀ : κ → ℝ) (i : ι) (j : κ), 0 < u₀ i → 0 < v₀ j →
      Real.exp ((γ * Real.log (u₀ i) + γ * Real.log (v₀ j) - C i j) / γ) =
        u₀ i * K i j * v₀ j := by
    intro u₀ v₀ i j hu₀ hv₀
    have h1 : (γ * Real.log (u₀ i) + γ * Real.log (v₀ j) - C i j) / γ =
        Real.log (u₀ i) + (-C i j / γ) + Real.log (v₀ j) := by field_simp; ring
    rw [h1, Real.exp_add, Real.exp_add, Real.exp_log hu₀, Real.exp_log hv₀]
    simp only [K, gibbsKernel_apply]
  by_cases hcond : scalarKL (a I) (rowSums P I) > scalarKL (b J) (colSums P J)
  · have huv' : uv' = (Function.update u I (K.sinkhornUpdate a v I), v) := by
      dsimp [uv']; rw [greenkhornGreedyStep_def]; exact ite_eq_left_of_eq_true _ _ (eq_true hcond)
    have hrowP : 0 < rowSums P I := by
      rw [rowSums_apply]; refine Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty
      simp only [P, diagScalingMat_apply]
      exact mul_pos (mul_pos (hu I) (gibbsKernel_pos C γ I j)) (hv j)
    have hu'I : uv'.1 I = a I * u I / rowSums P I := by
      rw [huv']; simp only [Function.update_self, Matrix.sinkhornUpdate_apply, Matrix.mulVec,
        dotProduct, rowSums_apply, P, diagScalingMat_apply]
      have hsum : ∑ j, u I * K I j * v j = u I * ∑ j, K I j * v j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum]; have huI0 : u I ≠ 0 := (hu I).ne'; field_simp
    have hu'I_pos : 0 < uv'.1 I := by rw [hu'I]; exact div_pos (mul_pos (ha I) (hu I)) hrowP
    have hu'_other : ∀ i ≠ I, uv'.1 i = u i := fun i hi ↦ by
      rw [huv']; simp [Function.update_of_ne hi]
    have hv'_eq : uv'.2 = v := by rw [huv']
    rw [entropicDualObj_def, entropicDualObj_def]
    have hlin_a : (∑ i, (γ * Real.log (uv'.1 i)) * a i) - (∑ i, (γ * Real.log (u i)) * a i) =
        γ * a I * Real.log (a I / rowSums P I) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_erase_add _ _ (Finset.mem_univ I)]
      have hzero : ∑ i ∈ Finset.univ.erase I,
          ((γ * Real.log (uv'.1 i)) * a i - (γ * Real.log (u i)) * a i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hu'_other i (Finset.ne_of_mem_erase hi), sub_self]
      rw [hzero, zero_add, hu'I, mul_div_right_comm,
        Real.log_mul (div_pos (ha I) hrowP).ne' (hu I).ne']; ring
    have hlin_b : (∑ j, (γ * Real.log (uv'.2 j)) * b j) -
        (∑ j, (γ * Real.log (v j)) * b j) = 0 := by rw [hv'_eq, sub_self]
    have hexp_diff :
        (∑ i, ∑ j, Real.exp ((γ * Real.log (uv'.1 i) + γ * Real.log (uv'.2 j) - C i j) / γ)) -
          (∑ i, ∑ j, Real.exp ((γ * Real.log (u i) + γ * Real.log (v j) - C i j) / γ)) =
        a I - rowSums P I := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_erase_add _ _ (Finset.mem_univ I)]
      have hzero : ∑ i ∈ Finset.univ.erase I,
          ((∑ j, Real.exp ((γ * Real.log (uv'.1 i) + γ * Real.log (uv'.2 j) - C i j) / γ)) -
            (∑ j, Real.exp ((γ * Real.log (u i) + γ * Real.log (v j) - C i j) / γ))) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [hu'_other i (Finset.ne_of_mem_erase hi), hv'_eq, sub_self]
      rw [hzero, zero_add]
      have hs1 : ∑ j, Real.exp ((γ * Real.log (uv'.1 I) + γ * Real.log (uv'.2 j) - C I j) / γ) =
          a I := by
        calc _ = ∑ j, uv'.1 I * K I j * v j := Finset.sum_congr rfl fun j _ ↦ by
              rw [hv'_eq]; exact hexp_eq uv'.1 v I j hu'I_pos (hv j)
          _ = (a I / rowSums P I) * rowSums P I := by
              rw [hu'I, rowSums_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [P, diagScalingMat_apply]
              have hr0 : rowSums P I ≠ 0 := hrowP.ne'; field_simp
          _ = a I := div_mul_cancel₀ _ hrowP.ne'
      have hs2 : ∑ j, Real.exp ((γ * Real.log (u I) + γ * Real.log (v j) - C I j) / γ) =
          rowSums P I := by
        rw [rowSums_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [P, diagScalingMat_apply]; exact hexp_eq u v I j (hu I) (hv j)
      rw [hs1, hs2]
    have hmax : max (scalarKL (a I) (rowSums P I)) (scalarKL (b J) (colSums P J)) =
        scalarKL (a I) (rowSums P I) := max_eq_left hcond.le
    calc _ = (∑ i, γ * Real.log (uv'.1 i) * a i - ∑ i, γ * Real.log (u i) * a i) +
          (∑ j, γ * Real.log (uv'.2 j) * b j - ∑ j, γ * Real.log (v j) * b j) -
          γ * ((∑ i, ∑ j, Real.exp
              ((γ * Real.log (uv'.1 i) + γ * Real.log (uv'.2 j) - C i j) / γ)) -
            (∑ i, ∑ j, Real.exp ((γ * Real.log (u i) + γ * Real.log (v j) - C i j) / γ))) := by
          ring
      _ = _ := by rw [hmax, scalarKL_def, hlin_a, hlin_b, hexp_diff]; ring
  · have huv' : uv' = (u, Function.update v J (K.transpose.sinkhornUpdate b u J)) := by
      dsimp [uv']; rw [greenkhornGreedyStep_def]
      exact ite_eq_right_of_eq_false _ _ (eq_false hcond)
    have hcolP : 0 < colSums P J := by
      rw [colSums_apply]; refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
      simp only [P, diagScalingMat_apply]
      exact mul_pos (mul_pos (hu i) (gibbsKernel_pos C γ i J)) (hv J)
    have hv'J : uv'.2 J = b J * v J / colSums P J := by
      rw [huv']; simp only [Function.update_self, Matrix.sinkhornUpdate_apply,
        Matrix.transpose_apply, Matrix.mulVec, dotProduct, colSums_apply, P, diagScalingMat_apply]
      have hsum : ∑ i, u i * K i J * v J = (∑ i, K i J * u i) * v J := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum]; have hvJ0 : v J ≠ 0 := (hv J).ne'; field_simp
    have hv'J_pos : 0 < uv'.2 J := by rw [hv'J]; exact div_pos (mul_pos (hb J) (hv J)) hcolP
    have hv'_other : ∀ j ≠ J, uv'.2 j = v j := fun j hj ↦ by
      rw [huv']; simp [Function.update_of_ne hj]
    have hu'_eq : uv'.1 = u := by rw [huv']
    rw [entropicDualObj_def, entropicDualObj_def]
    have hlin_a : (∑ i, (γ * Real.log (uv'.1 i)) * a i) -
        (∑ i, (γ * Real.log (u i)) * a i) = 0 := by rw [hu'_eq, sub_self]
    have hlin_b : (∑ j, (γ * Real.log (uv'.2 j)) * b j) - (∑ j, (γ * Real.log (v j)) * b j) =
        γ * b J * Real.log (b J / colSums P J) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_erase_add _ _ (Finset.mem_univ J)]
      have hzero : ∑ j ∈ Finset.univ.erase J,
          ((γ * Real.log (uv'.2 j)) * b j - (γ * Real.log (v j)) * b j) = 0 :=
        Finset.sum_eq_zero fun j hi ↦ by rw [hv'_other j (Finset.ne_of_mem_erase hi), sub_self]
      rw [hzero, zero_add, hv'J, mul_div_right_comm,
        Real.log_mul (div_pos (hb J) hcolP).ne' (hv J).ne']; ring
    have hexp_diff :
        (∑ i, ∑ j, Real.exp ((γ * Real.log (uv'.1 i) + γ * Real.log (uv'.2 j) - C i j) / γ)) -
          (∑ i, ∑ j, Real.exp ((γ * Real.log (u i) + γ * Real.log (v j) - C i j) / γ)) =
        b J - colSums P J := by
      rw [Finset.sum_comm (f := fun i j ↦
          Real.exp ((γ * Real.log (uv'.1 i) + γ * Real.log (uv'.2 j) - C i j) / γ)),
        Finset.sum_comm (f := fun i j ↦
          Real.exp ((γ * Real.log (u i) + γ * Real.log (v j) - C i j) / γ)),
        ← Finset.sum_sub_distrib, ← Finset.sum_erase_add _ _ (Finset.mem_univ J)]
      have hzero : ∑ j ∈ Finset.univ.erase J,
          ((∑ i, Real.exp ((γ * Real.log (uv'.1 i) + γ * Real.log (uv'.2 j) - C i j) / γ)) -
            (∑ i, Real.exp ((γ * Real.log (u i) + γ * Real.log (v j) - C i j) / γ))) = 0 :=
        Finset.sum_eq_zero fun j hi ↦ by
          rw [hu'_eq, hv'_other j (Finset.ne_of_mem_erase hi), sub_self]
      rw [hzero, zero_add]
      have hs1 : ∑ i, Real.exp ((γ * Real.log (uv'.1 i) + γ * Real.log (uv'.2 J) - C i J) / γ) =
          b J := by
        calc _ = ∑ i, u i * K i J * uv'.2 J := Finset.sum_congr rfl fun i _ ↦ by
              rw [hu'_eq]; exact hexp_eq u uv'.2 i J (hu i) hv'J_pos
          _ = (b J / colSums P J) * colSums P J := by
              rw [hv'J, colSums_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [P, diagScalingMat_apply]
              have hc0 : colSums P J ≠ 0 := hcolP.ne'; field_simp
          _ = b J := div_mul_cancel₀ _ hcolP.ne'
      have hs2 : ∑ i, Real.exp ((γ * Real.log (u i) + γ * Real.log (v J) - C i J) / γ) =
          colSums P J := by
        rw [colSums_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [P, diagScalingMat_apply]; exact hexp_eq u v i J (hu i) (hv J)
      rw [hs1, hs2]
    have hmax : max (scalarKL (a I) (rowSums P I)) (scalarKL (b J) (colSums P J)) =
        scalarKL (b J) (colSums P J) := max_eq_right (not_lt.mp hcond)
    calc _ = (∑ i, γ * Real.log (uv'.1 i) * a i - ∑ i, γ * Real.log (u i) * a i) +
          (∑ j, γ * Real.log (uv'.2 j) * b j - ∑ j, γ * Real.log (v j) * b j) -
          γ * ((∑ i, ∑ j, Real.exp
              ((γ * Real.log (uv'.1 i) + γ * Real.log (uv'.2 j) - C i j) / γ)) -
            (∑ i, ∑ j, Real.exp ((γ * Real.log (u i) + γ * Real.log (v j) - C i j) / γ))) := by
          ring
      _ = _ := by rw [hmax, scalarKL_def, hlin_a, hlin_b, hexp_diff]; ring

/-- Rectangular one-step dual objective improvement for any greedy Greenkhorn step in the
small-KL regime (Lemma 3.3, first bound, supporting arbitrary tie-breaking and dimensions at most
`N`). -/
theorem greenkhornGreedyStep_one_step_improve_le_one [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (C : Matrix ι κ ℝ) {a : ι → ℝ} (ha : IsPosProbVec a) {b : κ → ℝ} (hb : IsPosProbVec b)
    {γ : ℝ} (hγ : 0 < γ) {u : ι → ℝ} (hu : ∀ i, 0 < u i) {v : κ → ℝ} (hv : ∀ j, 0 < v j)
    {N : ℕ} (hiN : Fintype.card ι ≤ N) (hjN : Fintype.card κ ≤ N)
    (I : ι) (J : κ)
    (hI : ∀ i, scalarKL (a i) (rowSums (diagScalingMat (gibbsKernel C γ) u v) i) ≤
      scalarKL (a I) (rowSums (diagScalingMat (gibbsKernel C γ) u v) I))
    (hJ : ∀ j, scalarKL (b j) (colSums (diagScalingMat (gibbsKernel C γ) u v) j) ≤
      scalarKL (b J) (colSums (diagScalingMat (gibbsKernel C γ) u v) J))
    (hkl : max (klDivVec a (rowSums (diagScalingMat (gibbsKernel C γ) u v)))
      (klDivVec b (colSums (diagScalingMat (gibbsKernel C γ) u v))) ≤ 1) :
    let K := gibbsKernel C γ
    let P := diagScalingMat K u v
    let uv' := greenkhornGreedyStep K a b I J u v
    (γ / (28 * (N : ℝ))) * marginalError P a b ^ 2 ≤
      entropicDualObj C a b γ (fun i ↦ γ * Real.log (uv'.1 i))
          (fun j ↦ γ * Real.log (uv'.2 j)) -
        entropicDualObj C a b γ (fun i ↦ γ * Real.log (u i))
          (fun j ↦ γ * Real.log (v j)) := by
  have : Nonempty ι := ha.nonempty
  have : Nonempty κ := hb.nonempty
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := le_trans Fintype.card_pos hiN
    exact Nat.cast_pos.mpr (by omega)
  let K := gibbsKernel C γ
  let P := diagScalingMat K u v
  let m : ℝ := max (scalarKL (a I) (rowSums P I)) (scalarKL (b J) (colSums P J))
  have hrow_pos : ∀ i, 0 < rowSums P i := fun i ↦ by
    rw [rowSums_apply]; refine Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty
    simp only [P, diagScalingMat_apply]
    exact mul_pos (mul_pos (hu i) (gibbsKernel_pos C γ i j)) (hv j)
  have hcol_pos : ∀ j, 0 < colSums P j := fun j ↦ by
    rw [colSums_apply]; refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
    simp only [P, diagScalingMat_apply]
    exact mul_pos (mul_pos (hu i) (gibbsKernel_pos C γ i j)) (hv j)
  obtain ⟨ha_pos, _⟩ := (isPosProbVec_iff a).1 ha
  obtain ⟨hb_pos, _⟩ := (isPosProbVec_iff b).1 hb
  have hm_nonneg : 0 ≤ m :=
    (scalarKL_nonneg (ha_pos I).le (hrow_pos I)).trans (le_max_left _ _)
  have hrow_kl : klDivVec a (rowSums P) ≤ (N : ℝ) * m := by
    rw [klDivVec_def]
    calc ∑ i : ι, scalarKL (a i) (rowSums P i)
        ≤ ∑ _i : ι, m := Finset.sum_le_sum fun i _ ↦ (hI i).trans (le_max_left _ _)
      _ = (Fintype.card ι : ℝ) * m := by simp
      _ ≤ (N : ℝ) * m := mul_le_mul_of_nonneg_right (by exact_mod_cast hiN) hm_nonneg
  have hcol_kl : klDivVec b (colSums P) ≤ (N : ℝ) * m := by
    rw [klDivVec_def]
    calc ∑ j : κ, scalarKL (b j) (colSums P j)
        ≤ ∑ _j : κ, m := Finset.sum_le_sum fun j _ ↦ (hJ j).trans (le_max_right _ _)
      _ = (Fintype.card κ : ℝ) * m := by simp
      _ ≤ (N : ℝ) * m := mul_le_mul_of_nonneg_right (by exact_mod_cast hjN) hm_nonneg
  have hp1 := generalized_pinsker_scalarKL ha.isProbVec hrow_pos (le_trans (le_max_left _ _) hkl)
  have hp2 := generalized_pinsker_scalarKL hb.isProbVec hcol_pos (le_trans (le_max_right _ _) hkl)
  have hl1_row : l1NormVec (fun i ↦ rowSums P i - a i) = l1NormVec (fun i ↦ a i - rowSums P i) := by
    rw [l1NormVec_def, l1NormVec_def]; exact Finset.sum_congr rfl fun i _ ↦ abs_sub_comm _ _
  have hl1_col : l1NormVec (fun j ↦ colSums P j - b j) = l1NormVec (fun j ↦ b j - colSums P j) := by
    rw [l1NormVec_def, l1NormVec_def]; exact Finset.sum_congr rfl fun j _ ↦ abs_sub_comm _ _
  let u1 : ℝ := l1NormVec (fun i ↦ a i - rowSums P i)
  let v1 : ℝ := l1NormVec (fun j ↦ b j - colSums P j)
  have herr_sq : marginalError P a b ^ 2 ≤ 28 * ((N : ℝ) * m) := by
    rw [marginalError_def, hl1_row, hl1_col]
    calc (u1 + v1) ^ 2 ≤ 2 * (u1 ^ 2 + v1 ^ 2) := by nlinarith [sq_nonneg (u1 - v1)]
      _ ≤ 2 * (7 * klDivVec a (rowSums P) + 7 * klDivVec b (colSums P)) := by linarith [hp1, hp2]
      _ ≤ 2 * (7 * ((N : ℝ) * m) + 7 * ((N : ℝ) * m)) := by linarith [hrow_kl, hcol_kl]
      _ = 28 * ((N : ℝ) * m) := by ring
  have hstep := greenkhornGreedyStep_dual_diff C ha_pos hb_pos hγ hu hv I J
  dsimp only at hstep ⊢
  rw [hstep]
  calc (γ / (28 * (N : ℝ))) * marginalError P a b ^ 2
      ≤ (γ / (28 * (N : ℝ))) * (28 * ((N : ℝ) * m)) :=
        mul_le_mul_of_nonneg_left herr_sq (div_pos hγ (by positivity)).le
    _ = γ * m := by field_simp

/-- Rectangular one-step dual objective improvement for any greedy Greenkhorn step in the
large-KL regime (Lemma 3.3, second bound, supporting arbitrary tie-breaking and dimensions at most
`N`). -/
theorem greenkhornGreedyStep_one_step_improve_gt_one [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] [DecidableEq ι] [DecidableEq κ]
    (C : Matrix ι κ ℝ) {a : ι → ℝ} (ha : ∀ i, 0 < a i) {b : κ → ℝ} (hb : ∀ j, 0 < b j)
    {γ : ℝ} (hγ : 0 < γ) {u : ι → ℝ} (hu : ∀ i, 0 < u i) {v : κ → ℝ} (hv : ∀ j, 0 < v j)
    {N : ℕ} (hiN : Fintype.card ι ≤ N) (hjN : Fintype.card κ ≤ N)
    (I : ι) (J : κ)
    (hI : ∀ i, scalarKL (a i) (rowSums (diagScalingMat (gibbsKernel C γ) u v) i) ≤
      scalarKL (a I) (rowSums (diagScalingMat (gibbsKernel C γ) u v) I))
    (hJ : ∀ j, scalarKL (b j) (colSums (diagScalingMat (gibbsKernel C γ) u v) j) ≤
      scalarKL (b J) (colSums (diagScalingMat (gibbsKernel C γ) u v) J))
    (hkl : 1 < klDivVec a (rowSums (diagScalingMat (gibbsKernel C γ) u v)) ∨
      1 < klDivVec b (colSums (diagScalingMat (gibbsKernel C γ) u v))) :
    let K := gibbsKernel C γ
    let uv' := greenkhornGreedyStep K a b I J u v
    γ / (N : ℝ) ≤
      entropicDualObj C a b γ (fun i ↦ γ * Real.log (uv'.1 i))
          (fun j ↦ γ * Real.log (uv'.2 j)) -
        entropicDualObj C a b γ (fun i ↦ γ * Real.log (u i))
          (fun j ↦ γ * Real.log (v j)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := le_trans Fintype.card_pos hiN
    exact Nat.cast_pos.mpr (by omega)
  let K := gibbsKernel C γ
  let P := diagScalingMat K u v
  let m : ℝ := max (scalarKL (a I) (rowSums P I)) (scalarKL (b J) (colSums P J))
  have hrow_pos : ∀ i, 0 < rowSums P i := fun i ↦ by
    rw [rowSums_apply]; refine Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty
    simp only [P, diagScalingMat_apply]
    exact mul_pos (mul_pos (hu i) (gibbsKernel_pos C γ i j)) (hv j)
  have hm_nonneg : 0 ≤ m := (scalarKL_nonneg (ha I).le (hrow_pos I)).trans (le_max_left _ _)
  have hrow_kl : klDivVec a (rowSums P) ≤ (N : ℝ) * m := by
    rw [klDivVec_def]
    calc ∑ i : ι, scalarKL (a i) (rowSums P i)
        ≤ ∑ _i : ι, m := Finset.sum_le_sum fun i _ ↦ (hI i).trans (le_max_left _ _)
      _ = (Fintype.card ι : ℝ) * m := by simp
      _ ≤ (N : ℝ) * m := mul_le_mul_of_nonneg_right (by exact_mod_cast hiN) hm_nonneg
  have hcol_kl : klDivVec b (colSums P) ≤ (N : ℝ) * m := by
    rw [klDivVec_def]
    calc ∑ j : κ, scalarKL (b j) (colSums P j)
        ≤ ∑ _j : κ, m := Finset.sum_le_sum fun j _ ↦ (hJ j).trans (le_max_right _ _)
      _ = (Fintype.card κ : ℝ) * m := by simp
      _ ≤ (N : ℝ) * m := mul_le_mul_of_nonneg_right (by exact_mod_cast hjN) hm_nonneg
  have h1_lt : 1 < (N : ℝ) * m := by rcases hkl with hrow | hcol <;> linarith
  have hm_ge : 1 / (N : ℝ) ≤ m := by rw [div_le_iff₀ hN_pos]; linarith
  have hstep := greenkhornGreedyStep_dual_diff C ha hb hγ hu hv I J
  dsimp only at hstep ⊢
  rw [hstep]
  calc γ / (N : ℝ) = γ * (1 / (N : ℝ)) := by ring
    _ ≤ γ * m := mul_le_mul_of_nonneg_left hm_ge hγ.le

/-- One-step dual objective improvement for Greenkhorn in the small-KL regime (Lemma 3.3, first
bound): if `max(KL(a ‖ P_k 1), KL(b ‖ P_kᵀ 1)) ≤ 1`, then
`h(f_{k+1}, g_{k+1}) - h(f_k, g_k) ≥ (γ / (28 n)) (‖a - P_k 1‖₁ + ‖b - P_kᵀ 1‖₁)^2`. -/
theorem greenkhorn_dual_one_step_improve_le_one {n : ℕ} [NeZero n]
    (C : Matrix (Fin n) (Fin n) ℝ) {a b : Fin n → ℝ} (ha : IsPosProbVec a)
    (hb : IsPosProbVec b) {γ : ℝ} (hγ : 0 < γ) (k : ℕ)
    (hkl : max (klDivVec a (rowSums (greenkhornPlanAt (gibbsKernel C γ) a b k)))
      (klDivVec b (colSums (greenkhornPlanAt (gibbsKernel C γ) a b k))) ≤ 1) :
    let K := gibbsKernel C γ
    let Pk := greenkhornPlanAt K a b k
    (γ / (28 * (n : ℝ))) * marginalError Pk a b ^ 2 ≤
      entropicDualObj C a b γ
          (greenkhornDualAt K a b γ (k + 1)).1 (greenkhornDualAt K a b γ (k + 1)).2 -
        entropicDualObj C a b γ
          (greenkhornDualAt K a b γ k).1 (greenkhornDualAt K a b γ k).2 := by
  intro K Pk
  obtain ⟨ha_pos, _⟩ := (isPosProbVec_iff a).1 ha
  obtain ⟨hb_pos, _⟩ := (isPosProbVec_iff b).1 hb
  let uv := greenkhornUV K a b k
  let P := diagScalingMat K uv.1 uv.2
  have hP_eq : P = greenkhornPlanAt (gibbsKernel C γ) a b k :=
    Matrix.ext fun i j ↦ by simp [P, K, uv, diagScalingMat_apply, greenkhornPlanAt_apply]
  obtain ⟨hu, hv⟩ := greenkhornUV_pos (gibbsKernel_pos C γ) ha_pos hb_pos k
  have hkl' : max (klDivVec a (rowSums P)) (klDivVec b (colSums P)) ≤ 1 := by
    rw [hP_eq]; exact hkl
  have himp := greenkhornGreedyStep_one_step_improve_le_one C ha hb hγ hu hv
    (Fintype.card_fin n).le (Fintype.card_fin n).le
    (greenkhornRowIdx a P) (greenkhornColIdx b P)
    (fun i ↦ greenkhornRowIdx_spec a P i) (fun j ↦ greenkhornColIdx_spec b P j) hkl'
  have hstep := (greenkhornUV_succ K a b k).trans (greenkhornStep_eq_greedy K a b uv)
  have hdual : ∀ m,
      (greenkhornDualAt K a b γ m).1 = (fun i ↦ γ * Real.log ((greenkhornUV K a b m).1 i)) ∧
      (greenkhornDualAt K a b γ m).2 = (fun j ↦ γ * Real.log ((greenkhornUV K a b m).2 j)) :=
    fun m ↦ ⟨funext fun i ↦ greenkhornDualAt_fst _ _ _ _ m i,
      funext fun j ↦ greenkhornDualAt_snd _ _ _ _ m j⟩
  rw [(hdual (k + 1)).1, (hdual (k + 1)).2, (hdual k).1, (hdual k).2, hstep]
  dsimp only [K, uv, P, Pk] at himp hP_eq ⊢
  rw [← hP_eq]
  exact himp

/-- One-step dual objective improvement for Greenkhorn in the large-KL regime (Lemma 3.3, second
bound): if `KL(a ‖ P_k 1) > 1` or `KL(b ‖ P_kᵀ 1) > 1`, then
`h(f_{k+1}, g_{k+1}) - h(f_k, g_k) ≥ γ / n`. -/
theorem greenkhorn_dual_one_step_improve_gt_one {n : ℕ} [NeZero n]
    (C : Matrix (Fin n) (Fin n) ℝ) {a b : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) {γ : ℝ} (hγ : 0 < γ) (k : ℕ)
    (hkl : 1 < klDivVec a (rowSums (greenkhornPlanAt (gibbsKernel C γ) a b k)) ∨
      1 < klDivVec b (colSums (greenkhornPlanAt (gibbsKernel C γ) a b k))) :
    let K := gibbsKernel C γ
    γ / (n : ℝ) ≤
      entropicDualObj C a b γ
          (greenkhornDualAt K a b γ (k + 1)).1 (greenkhornDualAt K a b γ (k + 1)).2 -
        entropicDualObj C a b γ
          (greenkhornDualAt K a b γ k).1 (greenkhornDualAt K a b γ k).2 := by
  intro K
  let uv := greenkhornUV K a b k
  let P := diagScalingMat K uv.1 uv.2
  have hP_eq : P = greenkhornPlanAt (gibbsKernel C γ) a b k :=
    Matrix.ext fun i j ↦ by simp [P, K, uv, diagScalingMat_apply, greenkhornPlanAt_apply]
  obtain ⟨hu, hv⟩ := greenkhornUV_pos (gibbsKernel_pos C γ) ha hb k
  have hkl' : 1 < klDivVec a (rowSums P) ∨ 1 < klDivVec b (colSums P) := by rw [hP_eq]; exact hkl
  have himp := greenkhornGreedyStep_one_step_improve_gt_one C ha hb hγ hu hv
    (Fintype.card_fin n).le (Fintype.card_fin n).le
    (greenkhornRowIdx a P) (greenkhornColIdx b P)
    (fun i ↦ greenkhornRowIdx_spec a P i) (fun j ↦ greenkhornColIdx_spec b P j) hkl'
  have hstep := (greenkhornUV_succ K a b k).trans (greenkhornStep_eq_greedy K a b uv)
  have hdual : ∀ m,
      (greenkhornDualAt K a b γ m).1 = (fun i ↦ γ * Real.log ((greenkhornUV K a b m).1 i)) ∧
      (greenkhornDualAt K a b γ m).2 = (fun j ↦ γ * Real.log ((greenkhornUV K a b m).2 j)) :=
    fun m ↦ ⟨funext fun i ↦ greenkhornDualAt_fst _ _ _ _ m i,
      funext fun j ↦ greenkhornDualAt_snd _ _ _ _ m j⟩
  rw [(hdual (k + 1)).1, (hdual (k + 1)).2, (hdual k).1, (hdual k).2, hstep]
  dsimp only [K, uv, P] at himp ⊢
  exact himp

private theorem abs_cBarTransform_sub_le [Fintype κ] [Nonempty κ] (C : Matrix ι κ ℝ)
    (a : ι → ℝ) {γ : ℝ} (hγ : 0 < γ) (g gstar : κ → ℝ) (i : ι) :
    |cBarTransform C a γ g i - cBarTransform C a γ gstar i| ≤
      linftyNormVec (fun j ↦ g j - gstar j) := by
  let D : ℝ := linftyNormVec (fun j ↦ g j - gstar j)
  let S : ℝ := ∑ j, Real.exp ((g j - C i j) / γ)
  let Sstar : ℝ := ∑ j, Real.exp ((gstar j - C i j) / γ)
  have hS_pos : 0 < S := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hSstar_pos : 0 < Sstar := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hS_le : S ≤ Real.exp (D / γ) * Sstar := by
    dsimp [S, Sstar]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj : g j - gstar j ≤ D :=
      (le_abs_self _).trans (abs_le_linftyNormVec (fun j' ↦ g j' - gstar j') j)
    rw [← Real.exp_add, ← add_div]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hγ.le)
  have hS_ge : Real.exp (-D / γ) * Sstar ≤ S := by
    dsimp [S, Sstar]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj : -D ≤ g j - gstar j :=
      neg_le_of_abs_le (abs_le_linftyNormVec (fun j' ↦ g j' - gstar j') j)
    rw [← Real.exp_add, ← add_div]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hγ.le)
  have hlog_upper : Real.log S ≤ D / γ + Real.log Sstar := by
    calc Real.log S ≤ Real.log (Real.exp (D / γ) * Sstar) := Real.log_le_log hS_pos hS_le
      _ = D / γ + Real.log Sstar := by
        rw [Real.log_mul (Real.exp_pos _).ne' hSstar_pos.ne', Real.log_exp]
  have hlog_lower : -D / γ + Real.log Sstar ≤ Real.log S := by
    calc -D / γ + Real.log Sstar
        = Real.log (Real.exp (-D / γ) * Sstar) := by
          rw [Real.log_mul (Real.exp_pos _).ne' hSstar_pos.ne', Real.log_exp]
      _ ≤ Real.log S := Real.log_le_log (mul_pos (Real.exp_pos _) hSstar_pos) hS_ge
  have habs_log : |Real.log Sstar - Real.log S| ≤ D / γ := by
    rw [abs_le]; constructor <;> linarith [neg_div γ D]
  rw [cBarTransform_apply, cBarTransform_apply]
  have heq : (γ * Real.log (a i) - γ * Real.log S) - (γ * Real.log (a i) - γ * Real.log Sstar) =
      γ * (Real.log Sstar - Real.log S) := by ring
  rw [heq, abs_mul, abs_of_pos hγ]
  have hγ0 : γ ≠ 0 := hγ.ne'
  calc γ * |Real.log Sstar - Real.log S| ≤ γ * (D / γ) := mul_le_mul_of_nonneg_left habs_log hγ.le
    _ = D := mul_div_cancel₀ _ hγ0

private theorem abs_cTransform_sub_le [Fintype ι] [Nonempty ι] (C : Matrix ι κ ℝ)
    (b : κ → ℝ) {γ : ℝ} (hγ : 0 < γ) (f fstar : ι → ℝ) (j : κ) :
    |cTransform C b γ f j - cTransform C b γ fstar j| ≤ linftyNormVec (fun i ↦ f i - fstar i) := by
  have h := abs_cBarTransform_sub_le C.transpose b hγ f fstar j
  simpa only [cTransform_apply, cBarTransform_apply, Matrix.transpose_apply] using h

private theorem sinkhornUpdate_dual_eq_cBarTransform [Fintype κ] [Nonempty κ]
    (C : Matrix ι κ ℝ) {a : ι → ℝ} (ha : ∀ i, 0 < a i) {v : κ → ℝ} (hv : ∀ j, 0 < v j)
    {γ : ℝ} (hγ : 0 < γ) (I : ι) :
    γ * Real.log ((gibbsKernel C γ).sinkhornUpdate a v I) =
      cBarTransform C a γ (fun j ↦ γ * Real.log (v j)) I := by
  have hγ0 : γ ≠ 0 := hγ.ne'
  simp only [Matrix.sinkhornUpdate_apply, Matrix.mulVec, dotProduct, gibbsKernel_apply,
    cBarTransform_apply]
  have hsum : (∑ j, Real.exp (-C I j / γ) * v j) =
      ∑ j, Real.exp ((γ * Real.log (v j) - C I j) / γ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : (γ * Real.log (v j) - C I j) / γ = -C I j / γ + Real.log (v j) := by
      field_simp; ring
    rw [hexp, Real.exp_add, Real.exp_log (hv j)]
  have hpos : 0 < ∑ j, Real.exp ((γ * Real.log (v j) - C I j) / γ) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  rw [hsum, Real.log_div (ha I).ne' hpos.ne', mul_sub]

/-- `ℓ_∞`-nonexpansiveness for one greedy coordinate-scaling Greenkhorn step (Lemma 3.4,
supporting arbitrary tie-breaking). -/
theorem greenkhornGreedyStep_linfty_nonincreasing [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    [DecidableEq ι] [DecidableEq κ]
    {C : Matrix ι κ ℝ} {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    {b : κ → ℝ} (hb : ∀ j, 0 < b j) {γ : ℝ} (hγ : 0 < γ)
    {fstar : ι → ℝ} {gstar : κ → ℝ}
    (hopt : ∀ f g, entropicDualObj C a b γ f g ≤ entropicDualObj C a b γ fstar gstar)
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) {v : κ → ℝ} (hv : ∀ j, 0 < v j) (I : ι) (J : κ) :
    let K := gibbsKernel C γ
    let uv' := greenkhornGreedyStep K a b I J u v
    let f := fun i ↦ γ * Real.log (u i)
    let g := fun j ↦ γ * Real.log (v j)
    let f' := fun i ↦ γ * Real.log (uv'.1 i)
    let g' := fun j ↦ γ * Real.log (uv'.2 j)
    max (linftyNormVec (fun i ↦ f' i - fstar i)) (linftyNormVec (fun j ↦ g' j - gstar j)) ≤
      max (linftyNormVec (fun i ↦ f i - fstar i)) (linftyNormVec (fun j ↦ g j - gstar j)) := by
  intro K uv' f g f' g'
  obtain ⟨hf_opt, hg_opt⟩ := optimal_dual_cTransform_fixed C ha hb hγ hopt
  let P := diagScalingMat K u v
  by_cases hcond : scalarKL (a I) (rowSums P I) > scalarKL (b J) (colSums P J)
  · have hstep : uv' = (Function.update u I (K.sinkhornUpdate a v I), v) := by
      dsimp [uv']; rw [greenkhornGreedyStep_def]; exact ite_eq_left_of_eq_true _ _ (eq_true hcond)
    have hg' : g' = g := funext fun j ↦ by simp [g', g, hstep]
    have hf'_I : f' I = cBarTransform C a γ g I := by
      have h1 : f' I = γ * Real.log (K.sinkhornUpdate a v I) := by simp [f', hstep]
      rw [h1]; exact sinkhornUpdate_dual_eq_cBarTransform C ha hv hγ I
    have hf'_other : ∀ i ≠ I, f' i = f i := fun i hi ↦ by
      simp [f', f, hstep, Function.update_of_ne hi]
    have hf'_le : linftyNormVec (fun i ↦ f' i - fstar i) ≤
        max (linftyNormVec (fun i ↦ f i - fstar i)) (linftyNormVec (fun j ↦ g j - gstar j)) := by
      rw [linftyNormVec_le_iff]; intro i; by_cases hi : i = I
      · rw [hi, hf'_I, hf_opt]
        exact (abs_cBarTransform_sub_le C a hγ g gstar I).trans (le_max_right _ _)
      · rw [hf'_other i hi]
        exact (abs_le_linftyNormVec (fun i' ↦ f i' - fstar i') i).trans (le_max_left _ _)
    rw [hg']; exact max_le hf'_le (le_max_right _ _)
  · have hstep : uv' = (u, Function.update v J (K.transpose.sinkhornUpdate b u J)) := by
      dsimp [uv']; rw [greenkhornGreedyStep_def]
      exact ite_eq_right_of_eq_false _ _ (eq_false hcond)
    have hf' : f' = f := funext fun i ↦ by simp [f', f, hstep]
    have hg'_J : g' J = cTransform C b γ f J := by
      have h1 : g' J = γ * Real.log ((gibbsKernel C.transpose γ).sinkhornUpdate b u J) := by
        have hKt : (gibbsKernel C γ).transpose = gibbsKernel C.transpose γ :=
          Matrix.ext fun j i ↦ by simp [gibbsKernel_apply]
        simp [g', hstep, K, hKt]
      rw [h1, sinkhornUpdate_dual_eq_cBarTransform C.transpose hb hu hγ J]
      simp [cTransform_apply, cBarTransform_apply, f]
    have hg'_other : ∀ j ≠ J, g' j = g j := fun j hj ↦ by
      simp [g', g, hstep, Function.update_of_ne hj]
    have hg'_le : linftyNormVec (fun j ↦ g' j - gstar j) ≤
        max (linftyNormVec (fun i ↦ f i - fstar i)) (linftyNormVec (fun j ↦ g j - gstar j)) := by
      rw [linftyNormVec_le_iff]; intro j; by_cases hj : j = J
      · rw [hj, hg'_J, hg_opt]
        exact (abs_cTransform_sub_le C b hγ f fstar J).trans (le_max_left _ _)
      · rw [hg'_other j hj]
        exact (abs_le_linftyNormVec (fun j' ↦ g j' - gstar j') j).trans (le_max_right _ _)
    rw [hf']; exact max_le (le_max_left _ _) hg'_le

/-- `ℓ_∞`-nonexpansiveness of the Greenkhorn dual iterates (Lemma 3.4):
for any optimal dual pair `(fstar, gstar)`,
`max(‖f_{k+1} - f^*‖_∞, ‖g_{k+1} - g^*‖_∞) ≤ max(‖f_k - f^*‖_∞, ‖g_k - g^*‖_∞)`. -/
theorem greenkhorn_linfty_nonincreasing [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {C : Matrix ι κ ℝ} {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    {b : κ → ℝ} (hb : ∀ j, 0 < b j) {γ : ℝ} (hγ : 0 < γ)
    {fstar : ι → ℝ} {gstar : κ → ℝ}
    (hopt : ∀ f g, entropicDualObj C a b γ f g ≤ entropicDualObj C a b γ fstar gstar)
    (k : ℕ) :
    let K := gibbsKernel C γ
    let fk := (greenkhornDualAt K a b γ k).1
    let gk := (greenkhornDualAt K a b γ k).2
    let fk1 := (greenkhornDualAt K a b γ (k + 1)).1
    let gk1 := (greenkhornDualAt K a b γ (k + 1)).2
    max (linftyNormVec (fun i ↦ fk1 i - fstar i))
        (linftyNormVec (fun j ↦ gk1 j - gstar j)) ≤
      max (linftyNormVec (fun i ↦ fk i - fstar i))
        (linftyNormVec (fun j ↦ gk j - gstar j)) := by
  classical
  let K := gibbsKernel C γ
  let uv := greenkhornUV K a b k
  let P := diagScalingMat K uv.1 uv.2
  obtain ⟨hu, hv⟩ := greenkhornUV_pos (gibbsKernel_pos C γ) ha hb k
  have hnon := greenkhornGreedyStep_linfty_nonincreasing ha hb hγ hopt hu hv
    (greenkhornRowIdx a P) (greenkhornColIdx b P)
  have hstep := (greenkhornUV_succ K a b k).trans (greenkhornStep_eq_greedy K a b uv)
  have hdual : ∀ m, greenkhornDualAt K a b γ m =
      (fun i ↦ γ * Real.log ((greenkhornUV K a b m).1 i),
       fun j ↦ γ * Real.log ((greenkhornUV K a b m).2 j)) := fun m ↦
    Prod.ext (funext fun i ↦ greenkhornDualAt_fst K a b γ m i)
      (funext fun j ↦ greenkhornDualAt_snd K a b γ m j)
  dsimp only at hnon hstep ⊢; rw [hdual (k + 1), hdual k, hstep]; exact hnon

end GreenkhornOneStepAndNonexpansive

end Papers.arxiv_2305_14939
