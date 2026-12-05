module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Capacity of the treelike
   sign perceptrons neural networks with one hidden layer – RDT based upper bounds",
   arXiv:2312.08244, https://arxiv.org/abs/2312.08244, DOI:
   https://doi.org/10.1109/tit.2026.3732615. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08244.Defs
public import Papers.arxiv_2312_08244.RowSignProjection

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2312_08244.OrderStatistics
import Papers.arxiv_2312_08244.RandomDual
import Papers.arxiv_2312_08244.RandomDualComparison
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Exact Random Dual Reduction and Asymptotic Expectation Limit

Exact inner saddle-point evaluation of `randomDual`, genuine-carrier counterexample refuting the
un-truncated square-root formula in `\label{eq:ta18}`, deterministic Frobenius and subcritical
lower bounds, and the exact asymptotic limit of `𝔼[randomDual]` across both supercritical and
subcritical regimes under standard Lean axioms.

## Main declarations

* `dualColumnResidual`, `iInf_iSup_randomDualObj_eq`, `randomDual_eq_inf_columnResidual`.
* `exists_matrices_randomDual_ne_ta18_formula`.
* `frobenius_lower_bound_randomDual`, `subcritical_lower_bound_randomDual`.
* `asymptoticDualLimit`, `asymptoticDualLimit_of_ge`, `asymptoticDualLimit_of_lt`,
  `asymptoticDualLimit_pos_iff`.
* `tendsto_integral_randomDual`, `tendsto_integral_randomDual_of_pos`,
  `tendsto_integral_randomDual_of_ge`, `tendsto_integral_randomDual_three_of_ge`,
  `tendsto_integral_randomDual_three_alpha_one_ne_ta28`.

## Source correspondence

* `nncapsph2lay.tex` (`arXiv:2312.08244v1`):
  Section 2.1.3 ("3) Handling the random dual"), `\label{eq:ta18}`–`\label{eq:ta28}`,
  `\label{eq:supp6a3}`–`\label{eq:ta18a0a0}`, `\label{eq:ta33}`, `\label{eq:supp25}`.
-/

public section

namespace Papers.arxiv_2312_08244

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Topology

/-! ### 1. Exact inner saddle-point evaluation of `randomDual` -/

/-- Columnwise residual `‖(G - Q)_{:, j}‖₂ - ‖H_{:, j}‖₂` appearing in the inner saddle point of
`randomDual`. -/
noncomputable def dualColumnResidual {d δ m : ℕ} (G Q : Matrix (Fin m) (Fin d) ℝ)
    (H : Matrix (Fin δ) (Fin d) ℝ) (j : Fin d) : ℝ :=
  ‖WithLp.toLp 2 fun i : Fin m ↦ (G - Q) i j‖ - ‖WithLp.toLp 2 fun u : Fin δ ↦ H u j‖

/-- Unfolding definition of `dualColumnResidual`. -/
theorem dualColumnResidual_def {d δ m : ℕ} (G Q : Matrix (Fin m) (Fin d) ℝ)
    (H : Matrix (Fin δ) (Fin d) ℝ) :
    dualColumnResidual G Q H = fun j : Fin d ↦
      ‖WithLp.toLp 2 fun i : Fin m ↦ (G - Q) i j‖ - ‖WithLp.toLp 2 fun u : Fin δ ↦ H u j‖ := by
  rfl

/-- Pointwise evaluation of `dualColumnResidual`. -/
@[simp] theorem dualColumnResidual_apply {d δ m : ℕ} (G Q : Matrix (Fin m) (Fin d) ℝ)
    (H : Matrix (Fin δ) (Fin d) ℝ) (j : Fin d) :
    dualColumnResidual G Q H j =
      ‖WithLp.toLp 2 fun i : Fin m ↦ (G - Q) i j‖ - ‖WithLp.toLp 2 fun u : Fin δ ↦ H u j‖ := by
  rfl

private noncomputable def innerResidualVal {d : ℕ} (hd : 1 ≤ d) (r : Fin d → ℝ) : ℝ :=
  if ∃ j : Fin d, 0 ≤ r j then
    √(∑ j : Fin d, (max (r j) 0) ^ 2)
  else
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) r

private lemma sum_sq_le_sq_sum_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), mul_nonneg hfa hfs]

private lemma sum_mul_le_sqrt_mul_sqrt {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    ∑ j : ι, a j * b j ≤ √(∑ j : ι, (a j) ^ 2) * √(∑ j : ι, (b j) ^ 2) := by
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 a
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 b
  have hinner : ∑ j : ι, a j * b j = @inner ℝ _ _ u v := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, u, v]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hnorm (c : ι → ℝ) : ‖WithLp.toLp 2 c‖ = √(∑ j : ι, (c j) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [hinner, ← hnorm a, ← hnorm b]; exact real_inner_le_norm u v

private lemma sum_indicator_sq {d : ℕ} (j₀ : Fin d) :
    ∑ j : Fin d, (if j = j₀ then (1 : ℝ) else 0) ^ 2 = 1 := by
  classical
  simp [Finset.sum_ite_eq']

private lemma sum_mul_le_innerResidualVal {d : ℕ} (hd : 1 ≤ d) (r α : Fin d → ℝ)
    (hα_nn : ∀ j, 0 ≤ α j) (hα_sq : ∑ j : Fin d, (α j) ^ 2 = 1) :
    ∑ j : Fin d, α j * r j ≤ innerResidualVal hd r := by
  dsimp only [innerResidualVal]
  split_ifs with hpos
  · calc ∑ j : Fin d, α j * r j
        ≤ ∑ j : Fin d, α j * max (r j) 0 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (le_max_left _ _) (hα_nn j)
      _ ≤ √(∑ j : Fin d, (α j) ^ 2) * √(∑ j : Fin d, (max (r j) 0) ^ 2) :=
          sum_mul_le_sqrt_mul_sqrt α (fun j ↦ max (r j) 0)
      _ = √(∑ j : Fin d, (max (r j) 0) ^ 2) := by rw [hα_sq, Real.sqrt_one, one_mul]
  · push Not at hpos
    let hne : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
    let M := Finset.univ.sup' hne r
    have hM_neg : M < 0 := (Finset.sup'_lt_iff hne).mpr fun j _ ↦ hpos j
    have hsum_nn : 0 ≤ ∑ j : Fin d, α j := Finset.sum_nonneg fun j _ ↦ hα_nn j
    have hsum_ge_one : 1 ≤ ∑ j : Fin d, α j := by
      have h1 : (1 : ℝ) ≤ (∑ j : Fin d, α j) ^ 2 :=
        hα_sq ▸ sum_sq_le_sq_sum_nonneg Finset.univ fun j _ ↦ hα_nn j
      nlinarith
    calc ∑ j : Fin d, α j * r j
        ≤ ∑ j : Fin d, α j * M := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (Finset.le_sup' r (Finset.mem_univ j)) (hα_nn j)
      _ = (∑ j : Fin d, α j) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * M := mul_le_mul_of_nonpos_right hsum_ge_one hM_neg.le
      _ = M := one_mul M

private lemma exists_unit_nonneg_eq_innerResidualVal {d : ℕ} (hd : 1 ≤ d) (r : Fin d → ℝ) :
    ∃ α : Fin d → ℝ, (∀ j, 0 ≤ α j) ∧ (∑ j : Fin d, (α j) ^ 2 = 1) ∧
      ∑ j : Fin d, α j * r j = innerResidualVal hd r := by
  classical
  dsimp only [innerResidualVal]
  split_ifs with hpos
  · obtain ⟨j₀, hj₀⟩ := hpos
    let s : ℝ := √(∑ j : Fin d, (max (r j) 0) ^ 2)
    by_cases hs : s = 0
    · refine ⟨fun j ↦ if j = j₀ then 1 else 0,
        fun j ↦ by dsimp only; split_ifs <;> norm_num, sum_indicator_sq j₀, ?_⟩
      have hsum0 : ∑ j : Fin d, (max (r j) 0) ^ 2 = 0 :=
        (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hs
      have hmax0 : max (r j₀) 0 = 0 := sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 j₀ (Finset.mem_univ j₀))
      have hr0 : r j₀ = 0 := le_antisymm (max_eq_right_iff.mp hmax0) hj₀
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hr0.trans hs.symm
    · have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs)
      have hs_sq : s ^ 2 = ∑ j : Fin d, (max (r j) 0) ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      refine ⟨fun j ↦ max (r j) 0 / s, fun j ↦ div_nonneg (le_max_right _ _) hs_pos.le, ?_, ?_⟩
      · simp_rw [div_pow, ← Finset.sum_div, ← hs_sq, div_self (pow_ne_zero 2 hs_pos.ne')]
      · have hpt (j : Fin d) : max (r j) 0 * r j = (max (r j) 0) ^ 2 := by
          rcases le_total (r j) 0 with hle | hge
          · rw [max_eq_right hle]; ring
          · rw [max_eq_left hge, sq]
        simp_rw [div_mul_eq_mul_div, hpt, ← Finset.sum_div, ← hs_sq, sq,
          mul_div_cancel_right₀ _ hs_pos.ne', Real.sqrt_mul_self hs_pos.le]
  · let hne : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne r
    exact ⟨fun j ↦ if j = j₀ then 1 else 0,
      fun j ↦ by dsimp only; split_ifs <;> norm_num, sum_indicator_sq j₀, by simp [hj₀]⟩

private lemma exists_unit_vec_inner_eq_norm {n : ℕ} (hn : 1 ≤ n) (v : Fin n → ℝ) :
    ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧
      ∑ i : Fin n, u.ofLp i * v i = ‖WithLp.toLp 2 v‖ := by
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  by_cases hx : x = 0
  · refine ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp, ?_⟩
    have hv0 : ∀ i : Fin n, v i = 0 := fun i ↦ congr_fun (congr_arg WithLp.ofLp hx) i
    simp [x, hx, hv0]
  · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    refine ⟨‖x‖⁻¹ • x, by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnx],
      ?_⟩
    have hsq : ∑ i : Fin n, v i * v i = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [x, Real.norm_eq_abs, sq]
    change ∑ i : Fin n, (‖x‖⁻¹ * v i) * v i = ‖x‖
    simp_rw [mul_assoc, ← Finset.mul_sum, hsq, sq, inv_mul_cancel_left₀ hnx]

private lemma exists_unit_vec_inner_eq_neg_norm {n : ℕ} (hn : 1 ≤ n) (v : Fin n → ℝ) :
    ∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∑ i : Fin n, v i * u.1.ofLp i = -‖WithLp.toLp 2 v‖ := by
  obtain ⟨u, hu_norm, hu_eq⟩ := exists_unit_vec_inner_eq_norm hn v
  refine ⟨⟨-u, by rw [mem_sphere_zero_iff_norm, norm_neg, hu_norm]⟩, ?_⟩
  have hsum : ∑ i : Fin n, v i * (-u).ofLp i = -(∑ i : Fin n, u.ofLp i * v i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by change v i * (-u.ofLp i) = -(u.ofLp i * v i); ring
  rw [hsum, hu_eq]

private lemma randomDualObj_eq_sum_col {d δ m : ℕ} (G Q : Matrix (Fin m) (Fin d) ℝ)
    (H : Matrix (Fin δ) (Fin d) ℝ) (z : SphericalTcmWeights d δ)
    (Λ : Matrix (Fin m) (Fin d) ℝ) :
    randomDualObj G H Q z Λ = ∑ j : Fin d,
      ((∑ i : Fin m, Λ i j * (G - Q) i j) +
        ‖WithLp.toLp 2 fun i : Fin m ↦ Λ i j‖ * ∑ u : Fin δ, H u j * (z j).1 u) := by
  rw [randomDualObj_def, Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply]
  rw [Finset.sum_add_distrib]
  have hdiff : (∑ j : Fin d, ∑ i : Fin m, Λ i j * G i j) -
      (∑ j : Fin d, ∑ i : Fin m, Λ i j * Q i j) =
      ∑ j : Fin d, ∑ i : Fin m, Λ i j * (G i j - Q i j) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Exact inner saddle-point evaluation over `z` and `Λ` for fixed pre-activations `Q`:
when at least one column residual is nonnegative, the value is the `ℓ²` norm of the positive parts
`max (r j) 0`; when all column residuals are negative, the value is the maximum residual
`max_j r j`. -/
theorem iInf_iSup_randomDualObj_eq {d δ m : ℕ} (hd : 1 ≤ d) (hδ : 1 ≤ δ) (hm : 1 ≤ m)
    (G Q : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin δ) (Fin d) ℝ) :
    (⨅ z : SphericalTcmWeights d δ,
      ⨆ Λ : {Λ : Matrix (Fin m) (Fin d) ℝ // frobeniusNorm Λ = 1}, randomDualObj G H Q z Λ.1) =
      if ∃ j : Fin d, 0 ≤ dualColumnResidual G Q H j then
        √(∑ j : Fin d, (max (dualColumnResidual G Q H j) 0) ^ 2)
      else
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
          (fun j : Fin d ↦ dualColumnResidual G Q H j) := by
  change (⨅ z : SphericalTcmWeights d δ, ⨆ Λ : UnitFrob m d, randomDualObj G H Q z Λ.1) =
    innerResidualVal hd (dualColumnResidual G Q H)
  have : Nonempty (SphericalTcmWeights d δ) := nonempty_sphericalWeights d hδ
  have : Nonempty (UnitFrob m d) := nonempty_unitFrob hm hd
  choose zStar hzStar using fun j : Fin d ↦
    exists_unit_vec_inner_eq_neg_norm hδ (fun u : Fin δ ↦ H u j)
  have hbdd_sup (z : SphericalTcmWeights d δ) :
      BddAbove (Set.range fun Λ : UnitFrob m d ↦ randomDualObj G H Q z Λ.1) :=
    (isCompact_range (continuous_randomDualObj_unitFrob G H Q z)).bddAbove
  have hz_ge (z : SphericalTcmWeights d δ) (j : Fin d) :
      -‖WithLp.toLp 2 fun u : Fin δ ↦ H u j‖ ≤ ∑ u : Fin δ, H u j * (z j).1 u := by
    let hj : EuclideanSpace ℝ (Fin δ) := WithLp.toLp 2 fun u ↦ H u j
    have hinner : ∑ u : Fin δ, H u j * (z j).1 u = @inner ℝ _ _ hj (z j).1 := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, hj]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hcs : |@inner ℝ _ _ hj (z j).1| ≤ ‖hj‖ := by
      have h1 := abs_real_inner_le_norm hj (z j).1
      rwa [mem_sphere_zero_iff_norm.mp (z j).2, mul_one] at h1
    rw [hinner]; exact neg_le_of_abs_le hcs
  have hobj_ge (z : SphericalTcmWeights d δ) (Λ : UnitFrob m d) :
      randomDualObj G H Q zStar Λ.1 ≤ randomDualObj G H Q z Λ.1 := by
    rw [randomDualObj_eq_sum_col, randomDualObj_eq_sum_col]
    refine Finset.sum_le_sum fun j _ ↦ add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ((hzStar j).symm ▸ hz_ge z j) (norm_nonneg _))
  have hsup_ge (z : SphericalTcmWeights d δ) :
      (⨆ Λ : UnitFrob m d, randomDualObj G H Q zStar Λ.1) ≤
        ⨆ Λ : UnitFrob m d, randomDualObj G H Q z Λ.1 :=
    ciSup_le fun Λ ↦ (hobj_ge z Λ).trans (le_ciSup (hbdd_sup z) Λ)
  have hinf_eq : (⨅ z : SphericalTcmWeights d δ, ⨆ Λ : UnitFrob m d, randomDualObj G H Q z Λ.1) =
      ⨆ Λ : UnitFrob m d, randomDualObj G H Q zStar Λ.1 :=
    le_antisymm (ciInf_le ⟨_, by rintro _ ⟨z, rfl⟩; exact hsup_ge z⟩ zStar) (le_ciInf hsup_ge)
  rw [hinf_eq]
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun Λ ↦ ?_
    have hle_sum : randomDualObj G H Q zStar Λ.1 ≤
        ∑ j : Fin d, ‖WithLp.toLp 2 fun i : Fin m ↦ Λ.1 i j‖ * dualColumnResidual G Q H j := by
      rw [randomDualObj_eq_sum_col]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [hzStar j, dualColumnResidual_apply, mul_sub]
      have hcol : ∑ i : Fin m, Λ.1 i j * (G - Q) i j ≤
          ‖WithLp.toLp 2 fun i : Fin m ↦ Λ.1 i j‖ *
            ‖WithLp.toLp 2 fun i : Fin m ↦ (G - Q) i j‖ := by
        have h1 := sum_mul_le_sqrt_mul_sqrt (fun i : Fin m ↦ Λ.1 i j) (fun i : Fin m ↦ (G - Q) i j)
        have hn (v : Fin m → ℝ) : √(∑ i : Fin m, (v i) ^ 2) = ‖WithLp.toLp 2 v‖ := by
          rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 v)), EuclideanSpace.norm_sq_eq]
          simp [Real.norm_eq_abs, sq_abs]
        rwa [hn, hn] at h1
      linarith
    exact hle_sum.trans (sum_mul_le_innerResidualVal hd _ _ (fun j ↦ norm_nonneg _)
      (by rw [sum_col_norm_sq_eq_frobeniusNorm_sq, Λ.2, one_pow]))
  · obtain ⟨α, hα_nn, hα_sq, hα_eq⟩ :=
      exists_unit_nonneg_eq_innerResidualVal hd (dualColumnResidual G Q H)
    choose u hu_norm hu_eq using fun j : Fin d ↦
      exists_unit_vec_inner_eq_norm hm (fun i : Fin m ↦ (G - Q) i j)
    let Λ₀ : Matrix (Fin m) (Fin d) ℝ := Matrix.of fun i j ↦ α j * (u j).ofLp i
    have hcol_norm (j : Fin d) : ‖WithLp.toLp 2 fun i : Fin m ↦ Λ₀ i j‖ = α j := by
      have heq : (WithLp.toLp 2 fun i : Fin m ↦ Λ₀ i j) = α j • u j := by ext i; rfl
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα_nn j), hu_norm j, mul_one]
    have hΛ₀_unit : frobeniusNorm Λ₀ = 1 := by
      have hsq : frobeniusNorm Λ₀ ^ 2 = 1 := by
        rw [← sum_col_norm_sq_eq_frobeniusNorm_sq]; simp_rw [hcol_norm]; exact hα_sq
      nlinarith [frobeniusNorm_nonneg Λ₀]
    have hobj_eq : randomDualObj G H Q zStar Λ₀ =
        ∑ j : Fin d, α j * dualColumnResidual G Q H j := by
      rw [randomDualObj_eq_sum_col]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hcol_norm j, hzStar j, dualColumnResidual_apply]
      have hdot : ∑ i : Fin m, Λ₀ i j * (G - Q) i j =
          α j * ‖WithLp.toLp 2 fun i : Fin m ↦ (G - Q) i j‖ := by
        rw [← hu_eq j, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [Λ₀, mul_assoc]
      rw [hdot]; ring
    exact hα_eq ▸ hobj_eq ▸ le_ciSup (hbdd_sup zStar) ⟨Λ₀, hΛ₀_unit⟩

/-- Exact reduction of `randomDual` to an infimum over sign-feasible matrices `Q` of the piecewise
column-residual functional. -/
theorem randomDual_eq_inf_columnResidual {d δ m : ℕ} (hd : 1 ≤ d) (hδ : 1 ≤ δ) (hm : 1 ≤ m)
    (G : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin δ) (Fin d) ℝ) :
    randomDual d δ m G H = (1 / √(d * δ : ℝ)) *
      ⨅ Q : {Q : Matrix (Fin m) (Fin d) ℝ // signDiscrepancy Q = 0},
        if ∃ j : Fin d, 0 ≤ dualColumnResidual G Q.1 H j then
          √(∑ j : Fin d, (max (dualColumnResidual G Q.1 H j) 0) ^ 2)
        else
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
            (fun j : Fin d ↦ dualColumnResidual G Q.1 H j) := by
  rw [randomDual_def]; simp_rw [iInf_iSup_randomDualObj_eq hd hδ hm]

/-! ### 2. Counterexample to the un-truncated formula in `\label{eq:ta18}` -/

private lemma bddBelow_innerResidualVal {d δ m : ℕ} (hd : 1 ≤ d)
    (G : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin δ) (Fin d) ℝ) :
    BddBelow (Set.range fun Q : FeasibleQ m d ↦
      innerResidualVal hd (dualColumnResidual G Q.1 H)) := by
  refine ⟨-frobeniusNorm H, ?_⟩
  rintro _ ⟨Q, rfl⟩
  dsimp only [innerResidualVal]
  split_ifs
  · linarith [frobeniusNorm_nonneg H, Real.sqrt_nonneg (∑ j : Fin d,
      (max (dualColumnResidual G Q.1 H j) 0) ^ 2)]
  · let j₀ : Fin d := ⟨0, hd⟩
    have hsup : dualColumnResidual G Q.1 H j₀ ≤ Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) (dualColumnResidual G Q.1 H) :=
      Finset.le_sup' (dualColumnResidual G Q.1 H) (Finset.mem_univ j₀)
    have hle : ‖WithLp.toLp 2 fun u : Fin δ ↦ H u j₀‖ ≤ frobeniusNorm H := by
      have hsq : ‖WithLp.toLp 2 fun u : Fin δ ↦ H u j₀‖ ^ 2 ≤ frobeniusNorm H ^ 2 := by
        rw [← sum_col_norm_sq_eq_frobeniusNorm_sq]
        exact Finset.single_le_sum
          (f := fun j : Fin d ↦ ‖WithLp.toLp 2 fun u : Fin δ ↦ H u j‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀)
      nlinarith [norm_nonneg (WithLp.toLp 2 fun u : Fin δ ↦ H u j₀), frobeniusNorm_nonneg H]
    rw [dualColumnResidual_apply] at hsup
    linarith [norm_nonneg (WithLp.toLp 2 fun i : Fin m ↦ (G - Q.1) i j₀)]

/-- Genuine-carrier counterexample refuting the un-truncated square-root formula in
`\label{eq:ta18}`: for `d = 3`, `δ = 1`, `m = 1`, taking all-ones matrices `G` and `H` gives
`randomDual 3 1 1 G H < 0`, whereas the un-truncated square-root infimum is nonnegative. -/
theorem exists_matrices_randomDual_ne_ta18_formula :
    ∃ (G : Matrix (Fin 1) (Fin 3) ℝ) (H : Matrix (Fin 1) (Fin 3) ℝ),
      randomDual 3 1 1 G H < 0 ∧
      randomDual 3 1 1 G H ≠ (1 / √(3 * 1 : ℝ)) *
        ⨅ Q : {Q : Matrix (Fin 1) (Fin 3) ℝ // signDiscrepancy Q = 0},
          √(∑ j : Fin 3, (dualColumnResidual G Q.1 H j) ^ 2) := by
  let G : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ _ ↦ 1
  let H : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ _ ↦ 1
  have hG_feas : signDiscrepancy G = 0 :=
    signDiscrepancy_eq_zero_iff_sum_ge_one.mpr fun _ ↦ by simp [G]
  have hres (j : Fin 3) : dualColumnResidual G G H j = -1 := by
    rw [dualColumnResidual_apply, sub_self]
    have h0 : ‖WithLp.toLp 2 fun i : Fin 1 ↦ (0 : Matrix (Fin 1) (Fin 3) ℝ) i j‖ = 0 := by
      have : (WithLp.toLp 2 fun i : Fin 1 ↦ (0 : Matrix (Fin 1) (Fin 3) ℝ) i j) = 0 := by
        ext i; rfl
      rw [this, norm_zero]
    have h1 : ‖WithLp.toLp 2 fun u : Fin 1 ↦ H u j‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]; simp [H]
    rw [h0, h1]; norm_num
  have hval_G : innerResidualVal (by decide : 1 ≤ 3) (dualColumnResidual G G H) = -1 := by
    dsimp only [innerResidualVal]
    have hno : ¬ ∃ j : Fin 3, 0 ≤ dualColumnResidual G G H j := by
      push Not; intro j; rw [hres j]; norm_num
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hno]
    exact le_antisymm (Finset.sup'_le _ _ fun j _ ↦ (hres j).le)
      ((hres 0).symm.le.trans (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 3))))
  have hneg : randomDual 3 1 1 G H < 0 := by
    rw [randomDual_eq_inf_columnResidual (by decide) (by decide) (by decide)]
    have hle : (⨅ Q : FeasibleQ 1 3,
        innerResidualVal (by decide : 1 ≤ 3) (dualColumnResidual G Q.1 H)) ≤ -1 :=
      hval_G ▸ ciInf_le (bddBelow_innerResidualVal (by decide : 1 ≤ 3) G H) ⟨G, hG_feas⟩
    have hc : (0 : ℝ) < 1 / √((3 : ℕ) * (1 : ℕ) : ℝ) := by positivity
    exact mul_neg_of_pos_of_neg hc (lt_of_le_of_lt hle (by norm_num))
  have hnn : 0 ≤ (1 / √(3 * 1 : ℝ)) *
      ⨅ Q : {Q : Matrix (Fin 1) (Fin 3) ℝ // signDiscrepancy Q = 0},
        √(∑ j : Fin 3, (dualColumnResidual G Q.1 H j) ^ 2) :=
    mul_nonneg (by positivity) (Real.iInf_nonneg fun _ ↦ Real.sqrt_nonneg _)
  exact ⟨G, H, hneg, ne_of_lt (hneg.trans_le hnn)⟩

/-! ### 3. Deterministic Frobenius and subcritical lower bounds -/

private lemma sqrt_sum_rowSignDistSq_le_frobeniusNorm {m d : ℕ} (hd : 1 ≤ d)
    (G : Matrix (Fin m) (Fin d) ℝ) (Q : FeasibleQ m d) :
    √(∑ i : Fin m, rowSignDistSq (G i)) ≤ frobeniusNorm (G - Q.1) := by
  rw [← inf_frobeniusNorm_signDiscrepancy_eq_zero hd G]
  exact ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact frobeniusNorm_nonneg _⟩ Q

/-- Cauchy–Schwarz Frobenius lower bound (`\label{eq:supp6a3}`–`\label{eq:ta18a0a0}`) on
`randomDual`, valid for all dimensions `1 ≤ d`, `1 ≤ δ`, `1 ≤ m` and all matrices `G`, `H`. -/
theorem frobenius_lower_bound_randomDual {d δ m : ℕ} (hd : 1 ≤ d) (hδ : 1 ≤ δ) (hm : 1 ≤ m)
    (G : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin δ) (Fin d) ℝ) :
    (1 / √(d * δ : ℝ)) * (√(∑ i : Fin m, rowSignDistSq (G i)) - frobeniusNorm H) ≤
      randomDual d δ m G H := by
  have : Nonempty (FeasibleQ m d) := nonempty_feasibleQ m hd
  rw [randomDual_eq_inf_columnResidual hd hδ hm]
  refine mul_le_mul_of_nonneg_left (le_ciInf fun Q ↦ ?_) (by positivity)
  change _ ≤ innerResidualVal hd (dualColumnResidual G Q.1 H)
  let c : Fin d → ℝ := fun j ↦ ‖WithLp.toLp 2 fun i : Fin m ↦ (G - Q.1) i j‖
  let h : Fin d → ℝ := fun j ↦ ‖WithLp.toLp 2 fun u : Fin δ ↦ H u j‖
  have hQ_ge := sqrt_sum_rowSignDistSq_le_frobeniusNorm hd G Q
  suffices hmain : frobeniusNorm (G - Q.1) - frobeniusNorm H ≤
      innerResidualVal hd (dualColumnResidual G Q.1 H) by linarith
  by_cases hf : frobeniusNorm (G - Q.1) = 0
  · let j₀ : Fin d := ⟨0, hd⟩
    have hle := sum_mul_le_innerResidualVal hd (dualColumnResidual G Q.1 H)
      (fun j ↦ if j = j₀ then 1 else 0) (fun j ↦ by split_ifs <;> norm_num)
      (sum_indicator_sq j₀)
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      dualColumnResidual_apply] at hle
    have hh_le : h j₀ ≤ frobeniusNorm H := by
      have hsq : (h j₀) ^ 2 ≤ frobeniusNorm H ^ 2 := by
        rw [← sum_col_norm_sq_eq_frobeniusNorm_sq]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ j₀)
      nlinarith [norm_nonneg (WithLp.toLp 2 fun u : Fin δ ↦ H u j₀), frobeniusNorm_nonneg H]
    change c j₀ - h j₀ ≤ _ at hle
    linarith [norm_nonneg (WithLp.toLp 2 fun i : Fin m ↦ (G - Q.1) i j₀)]
  · have hf_pos : 0 < frobeniusNorm (G - Q.1) :=
      lt_of_le_of_ne (frobeniusNorm_nonneg _) (Ne.symm hf)
    have hα_sq : ∑ j : Fin d, (c j / frobeniusNorm (G - Q.1)) ^ 2 = 1 := by
      dsimp only [c]; simp_rw [div_pow]
      rw [← Finset.sum_div, sum_col_norm_sq_eq_frobeniusNorm_sq,
        div_self (pow_ne_zero 2 hf_pos.ne')]
    have hle := sum_mul_le_innerResidualVal hd (dualColumnResidual G Q.1 H)
      (fun j ↦ c j / frobeniusNorm (G - Q.1)) (fun j ↦ div_nonneg (norm_nonneg _) hf_pos.le) hα_sq
    have hcs : ∑ j : Fin d, c j * h j ≤ frobeniusNorm (G - Q.1) * frobeniusNorm H := by
      calc ∑ j : Fin d, c j * h j
          ≤ √(∑ j : Fin d, (c j) ^ 2) * √(∑ j : Fin d, (h j) ^ 2) := sum_mul_le_sqrt_mul_sqrt c h
        _ = frobeniusNorm (G - Q.1) * frobeniusNorm H := by
            rw [sum_col_norm_sq_eq_frobeniusNorm_sq, sum_col_norm_sq_eq_frobeniusNorm_sq,
              Real.sqrt_sq (frobeniusNorm_nonneg _), Real.sqrt_sq (frobeniusNorm_nonneg _)]
    have heq : ∑ j : Fin d, (c j / frobeniusNorm (G - Q.1)) * dualColumnResidual G Q.1 H j =
        (frobeniusNorm (G - Q.1) ^ 2 - ∑ j : Fin d, c j * h j) / frobeniusNorm (G - Q.1) := by
      simp_rw [dualColumnResidual_apply]
      change ∑ j : Fin d, (c j / frobeniusNorm (G - Q.1)) * (c j - h j) = _
      simp_rw [div_mul_eq_mul_div, mul_sub]
      rw [← Finset.sum_div, Finset.sum_sub_distrib]
      simp_rw [← sq]
      rw [sum_col_norm_sq_eq_frobeniusNorm_sq]
    have hlb : frobeniusNorm (G - Q.1) - frobeniusNorm H ≤
        (frobeniusNorm (G - Q.1) ^ 2 - ∑ j : Fin d, c j * h j) / frobeniusNorm (G - Q.1) := by
      rw [le_div_iff₀ hf_pos]; nlinarith
    exact hlb.trans (heq ▸ hle)

/-- Subcritical deterministic lower bound on `randomDual` obtained by concentrating the unit-norm
multiplier `Λ` on a single column of `G - Q` of maximal Euclidean norm. -/
theorem subcritical_lower_bound_randomDual {d δ m : ℕ} (hd : 1 ≤ d) (hδ : 1 ≤ δ) (hm : 1 ≤ m)
    (G : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin δ) (Fin d) ℝ) :
    (1 / √(d * δ : ℝ)) *
        (√(∑ i : Fin m, rowSignDistSq (G i)) / √(d : ℝ) -
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
            (fun j : Fin d ↦ ‖WithLp.toLp 2 fun u : Fin δ ↦ H u j‖)) ≤
      randomDual d δ m G H := by
  have : Nonempty (FeasibleQ m d) := nonempty_feasibleQ m hd
  rw [randomDual_eq_inf_columnResidual hd hδ hm]
  refine mul_le_mul_of_nonneg_left (le_ciInf fun Q ↦ ?_) (by positivity)
  change _ ≤ innerResidualVal hd (dualColumnResidual G Q.1 H)
  let hne : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
  let c : Fin d → ℝ := fun j ↦ ‖WithLp.toLp 2 fun i : Fin m ↦ (G - Q.1) i j‖
  let h : Fin d → ℝ := fun j ↦ ‖WithLp.toLp 2 fun u : Fin δ ↦ H u j‖
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne c
  have hcj₀ : frobeniusNorm (G - Q.1) / √(d : ℝ) ≤ c j₀ := by
    have hsq : frobeniusNorm (G - Q.1) ^ 2 ≤ (d : ℝ) * (c j₀) ^ 2 := by
      rw [← sum_col_norm_sq_eq_frobeniusNorm_sq]
      calc ∑ j : Fin d, (c j) ^ 2
          ≤ ∑ _ : Fin d, (c j₀) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            have hle : c j ≤ c j₀ := hj₀ ▸ Finset.le_sup' c (Finset.mem_univ j)
            nlinarith [norm_nonneg (WithLp.toLp 2 fun i : Fin m ↦ (G - Q.1) i j)]
        _ = (d : ℝ) * (c j₀) ^ 2 := by simp
    have hsqrt_d : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
    rw [div_le_iff₀ hsqrt_d]
    have hprod : (c j₀ * √(d : ℝ)) ^ 2 = (d : ℝ) * (c j₀) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
    have hnn : 0 ≤ c j₀ * √(d : ℝ) := mul_nonneg (norm_nonneg _) hsqrt_d.le
    nlinarith [frobeniusNorm_nonneg (G - Q.1), hsq, hprod, hnn]
  have hQ_ge : √(∑ i : Fin m, rowSignDistSq (G i)) / √(d : ℝ) ≤ c j₀ :=
    (div_le_div_of_nonneg_right (sqrt_sum_rowSignDistSq_le_frobeniusNorm hd G Q)
      (Real.sqrt_nonneg _)).trans hcj₀
  have hh_le : h j₀ ≤ Finset.univ.sup' hne h := Finset.le_sup' h (Finset.mem_univ j₀)
  have hle := sum_mul_le_innerResidualVal hd (dualColumnResidual G Q.1 H)
    (fun j ↦ if j = j₀ then 1 else 0) (fun j ↦ by split_ifs <;> norm_num)
    (sum_indicator_sq j₀)
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    dualColumnResidual_apply] at hle
  change c j₀ - h j₀ ≤ _ at hle
  linarith

/-! ### 4. Exact asymptotic limit of `𝔼[randomDual]` across all regimes -/

/-- Exact asymptotic limit of `𝔼[randomDual d δ (m δ)]` when `m δ / (d * δ) → α`:
equals `√(α / rdtCapacityUpperBound d) - 1` in the supercritical/critical regime
`rdtCapacityUpperBound d ≤ α`, and `(√(α / rdtCapacityUpperBound d) - 1) / √d` in the
subcritical regime `α < rdtCapacityUpperBound d`. -/
noncomputable def asymptoticDualLimit (d : ℕ) (α : ℝ) : ℝ :=
  if rdtCapacityUpperBound d ≤ α then
    √(α / rdtCapacityUpperBound d) - 1
  else
    (√(α / rdtCapacityUpperBound d) - 1) / √(d : ℝ)

/-- Unfolding definition of `asymptoticDualLimit`. -/
theorem asymptoticDualLimit_def (d : ℕ) (α : ℝ) :
    asymptoticDualLimit d α =
      if rdtCapacityUpperBound d ≤ α then
        √(α / rdtCapacityUpperBound d) - 1
      else
        (√(α / rdtCapacityUpperBound d) - 1) / √(d : ℝ) := by
  rfl

/-- Supercritical/critical regime formula for `asymptoticDualLimit`. -/
@[simp] theorem asymptoticDualLimit_of_ge {d : ℕ} {α : ℝ} (h : rdtCapacityUpperBound d ≤ α) :
    asymptoticDualLimit d α = √(α / rdtCapacityUpperBound d) - 1 := by
  rw [asymptoticDualLimit_def, ite_eq_left_iff.mpr fun h' ↦ absurd h h']

/-- Subcritical regime formula for `asymptoticDualLimit`. -/
@[simp] theorem asymptoticDualLimit_of_lt {d : ℕ} {α : ℝ} (h : α < rdtCapacityUpperBound d) :
    asymptoticDualLimit d α = (√(α / rdtCapacityUpperBound d) - 1) / √(d : ℝ) := by
  rw [asymptoticDualLimit_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_le.mpr h)]

/-- For every odd hidden width `d`, `asymptoticDualLimit d α` is strictly positive if and only if
`α` strictly exceeds `rdtCapacityUpperBound d`. -/
theorem asymptoticDualLimit_pos_iff {d : ℕ} (hd : Odd d) (α : ℝ) :
    0 < asymptoticDualLimit d α ↔ rdtCapacityUpperBound d < α := by
  have hd1 : 1 ≤ d := by obtain ⟨k, rfl⟩ := hd; omega
  have hc_pos : 0 < rdtCapacityUpperBound d := rdtCapacityUpperBound_pos hd
  have hsd_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd1)
  by_cases hle : rdtCapacityUpperBound d ≤ α
  · rw [asymptoticDualLimit_of_ge hle, sub_pos,
      ← Real.sqrt_one, Real.sqrt_lt_sqrt_iff zero_le_one, one_lt_div hc_pos]
  · have hlt : α < rdtCapacityUpperBound d := not_le.mp hle
    rw [asymptoticDualLimit_of_lt hlt]
    have hdiv_lt : α / rdtCapacityUpperBound d < 1 := (div_lt_one hc_pos).mpr hlt
    have hsqrt_lt : √(α / rdtCapacityUpperBound d) < 1 := by
      rcases le_or_gt (α / rdtCapacityUpperBound d) 0 with h0 | h0
      · rw [Real.sqrt_eq_zero_of_nonpos h0]; exact zero_lt_one
      · calc √(α / rdtCapacityUpperBound d) < √1 := Real.sqrt_lt_sqrt h0.le hdiv_lt
          _ = 1 := Real.sqrt_one
    exact ⟨fun h ↦ False.elim (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (by linarith)
      hsd_pos.le) h), fun h ↦ absurd h (not_lt.mpr hlt.le)⟩

private noncomputable def dualPiecewise (d : ℕ) (x : ℝ) : ℝ :=
  max x 0 + min x 0 / √(d : ℝ)

private lemma dualPiecewise_eq_ite (d : ℕ) (x : ℝ) :
    dualPiecewise d x = if 0 ≤ x then x else x / √(d : ℝ) := by
  dsimp only [dualPiecewise]
  split_ifs with h
  · rw [max_eq_left h, min_eq_right h, zero_div, add_zero]
  · have hlt : x < 0 := not_le.mp h
    rw [max_eq_right hlt.le, min_eq_left hlt.le, zero_add]

private lemma continuous_dualPiecewise (d : ℕ) : Continuous (dualPiecewise d) :=
  (continuous_id.max continuous_const).add ((continuous_id.min continuous_const).div_const _)

private lemma monotone_dualPiecewise (d : ℕ) : Monotone (dualPiecewise d) := fun _ _ hab ↦
  add_le_add (max_le_max_right 0 hab)
    (div_le_div_of_nonneg_right (min_le_min_right 0 hab) (Real.sqrt_nonneg _))

private lemma asymptoticDualLimit_eq_dualPiecewise {d : ℕ} (hd : Odd d) (α : ℝ) :
    asymptoticDualLimit d α = dualPiecewise d (√(α * (rdtCapacityUpperBound d)⁻¹) - 1) := by
  have hc_pos : 0 < rdtCapacityUpperBound d := rdtCapacityUpperBound_pos hd
  rw [dualPiecewise_eq_ite, ← div_eq_mul_inv]
  by_cases hle : rdtCapacityUpperBound d ≤ α
  · have hge : 0 ≤ √(α / rdtCapacityUpperBound d) - 1 := by
      linarith [Real.sqrt_le_sqrt ((one_le_div hc_pos).mpr hle), Real.sqrt_one]
    rw [asymptoticDualLimit_of_ge hle, ite_eq_left_iff.mpr fun h ↦ absurd hge h]
  · have hlt : α < rdtCapacityUpperBound d := not_le.mp hle
    have hneg : √(α / rdtCapacityUpperBound d) - 1 < 0 := by
      have h1 : α / rdtCapacityUpperBound d < 1 := (div_lt_one hc_pos).mpr hlt
      rcases le_or_gt (α / rdtCapacityUpperBound d) 0 with h0 | h0
      · rw [Real.sqrt_eq_zero_of_nonpos h0]; norm_num
      · linarith [Real.sqrt_lt_sqrt h0.le h1, Real.sqrt_one]
    rw [asymptoticDualLimit_of_lt hlt, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hneg)]

private lemma innerResidualVal_le_shift {d : ℕ} (hd : 1 ≤ d) (r : Fin d → ℝ) (w : ℝ) :
    innerResidualVal hd r ≤
      (if 0 ≤ w then √(d : ℝ) * w else w) + ∑ j : Fin d, |r j - w| := by
  obtain ⟨u, hu_nn, hu_sq, hu_eq⟩ := exists_unit_nonneg_eq_innerResidualVal hd r
  rw [← hu_eq]
  have hdecomp : ∑ j : Fin d, u j * r j =
      w * (∑ j : Fin d, u j) + ∑ j : Fin d, u j * (r j - w) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdecomp]
  have h1 : w * (∑ j : Fin d, u j) ≤ if 0 ≤ w then √(d : ℝ) * w else w := by
    split_ifs with hw
    · have hcs : ∑ j : Fin d, u j ≤ √(d : ℝ) := by
        have h := sum_mul_le_sqrt_mul_sqrt u (fun _ : Fin d ↦ (1 : ℝ))
        simp only [hu_sq, Real.sqrt_one, one_mul, one_pow, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one] at h
        exact h
      nlinarith
    · have hw_neg : w < 0 := not_le.mp hw
      have hsum_nn : 0 ≤ ∑ j : Fin d, u j := Finset.sum_nonneg fun j _ ↦ hu_nn j
      have hsum_ge : 1 ≤ ∑ j : Fin d, u j := by
        have hsq : (1 : ℝ) ≤ (∑ j : Fin d, u j) ^ 2 :=
          hu_sq ▸ sum_sq_le_sq_sum_nonneg Finset.univ fun j _ ↦ hu_nn j
        nlinarith
      nlinarith
  have h2 : ∑ j : Fin d, u j * (r j - w) ≤ ∑ j : Fin d, |r j - w| :=
    Finset.sum_le_sum fun j _ ↦ by
      have huj_le : u j ≤ 1 := by
        have hsq : (u j) ^ 2 ≤ 1 := hu_sq ▸ Finset.single_le_sum (fun k _ ↦ sq_nonneg (u k))
          (Finset.mem_univ j)
        nlinarith [hu_nn j]
      exact (mul_le_mul_of_nonneg_left (le_abs_self (r j - w)) (hu_nn j)).trans
        (mul_le_of_le_one_left (abs_nonneg _) huj_le)
  linarith

private lemma sq_sqrt_sub_sqrt_le_abs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (√a - √b) ^ 2 ≤ |a - b| := by
  rcases le_total b a with hba | hab
  · have hdiff : 0 ≤ √a - √b := sub_nonneg.mpr (Real.sqrt_le_sqrt hba)
    rw [abs_of_nonneg (sub_nonneg.mpr hba),
      show a - b = (√a - √b) * (√a + √b) by nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb], sq]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg b]) hdiff
  · have hdiff : 0 ≤ √b - √a := sub_nonneg.mpr (Real.sqrt_le_sqrt hab)
    rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub,
      show b - a = (√b - √a) * (√b + √a) by nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb],
      show (√a - √b) ^ 2 = (√b - √a) * (√b - √a) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg a]) hdiff

private lemma mp_integral_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} {φ : β → ℝ}
    (hf : MeasurePreserving f μ ν) (hφ : AEStronglyMeasurable φ ν) :
    ∫ x, φ (f x) ∂μ = ∫ y, φ y ∂ν := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hφ)]

private lemma tendsto_finset_sum_real {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_le_sqrt_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) (hf_nn : ∀ x, 0 ≤ f x) :
    ∫ x, f x ∂μ ≤ √(∫ x, (f x) ^ 2 ∂μ) := by
  have hvar := variance_nonneg f μ
  rw [variance_eq_sub hf] at hvar
  have hint_nn : 0 ≤ ∫ x, f x ∂μ := integral_nonneg hf_nn
  have hsq : (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, (f x) ^ 2 ∂μ := by
    change 0 ≤ (∫ x, (f x) ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2 at hvar; linarith
  exact (Real.sqrt_sq hint_nn) ▸ Real.sqrt_le_sqrt hsq

private lemma measurePreserving_rows_stdGaussianMatrix (m d : ℕ) :
    MeasurePreserving (fun G : Matrix (Fin m) (Fin d) ℝ ↦ fun i : Fin m ↦ G i)
      (TauCeti.Probability.stdGaussianMatrix m d)
      (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) :=
  (TauCeti.measurePreserving_piCurry (fun (_ : Fin m) (_ : Fin d) ↦ gaussianReal 0 1)).comp
    ((TauCeti.measurePreserving_pi_comp_embedding
      (fun _ : Fin m × Fin d ↦ gaussianReal 0 1)
      (Equiv.sigmaEquivProd (Fin m) (Fin d)).toEmbedding).comp
      (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix m d))

private lemma measurePreserving_row_stdGaussianMatrix (m d : ℕ) (i : Fin m) :
    MeasurePreserving (fun G : Matrix (Fin m) (Fin d) ℝ ↦ G i)
      (TauCeti.Probability.stdGaussianMatrix m d)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) :=
  (measurePreserving_eval (fun _ : Fin m ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) i).comp
    (measurePreserving_rows_stdGaussianMatrix m d)

private lemma measurePreserving_row_pair_stdGaussianMatrix (m d : ℕ) {i k : Fin m} (hik : i ≠ k) :
    MeasurePreserving (fun G : Matrix (Fin m) (Fin d) ℝ ↦ (G i, G k))
      (TauCeti.Probability.stdGaussianMatrix m d)
      ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) := by
  let μd := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  let e : Fin 2 ↪ Fin m := ⟨fun t ↦ if t = 0 then i else k, fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> simp_all⟩
  exact ((MeasureTheory.measurePreserving_piFinTwo (fun _ : Fin 2 ↦ μd)).comp
    (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin m ↦ μd) e)).comp
    (measurePreserving_rows_stdGaussianMatrix m d)

private lemma measurePreserving_col_stdGaussianMatrix (δ d : ℕ) (j : Fin d) :
    MeasurePreserving (fun H : Matrix (Fin δ) (Fin d) ℝ ↦ fun u : Fin δ ↦ H u j)
      (TauCeti.Probability.stdGaussianMatrix δ d)
      (Measure.pi fun _ : Fin δ ↦ gaussianReal 0 1) := by
  let e : Fin δ ↪ Fin δ × Fin d := ⟨fun u ↦ (u, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  exact (TauCeti.measurePreserving_pi_comp_embedding
    (fun _ : Fin δ × Fin d ↦ gaussianReal 0 1) e).comp
    (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix δ d)

private lemma integral_row_sum_sq_sub_eq {m d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) :
    let μd := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
    let ν := ∫ g, f g ∂μd
    ∫ G, (∑ i : Fin m, f (G i) - (m : ℝ) * ν) ^ 2 ∂(TauCeti.Probability.stdGaussianMatrix m d) =
      (m : ℝ) * ∫ g, (f g - ν) ^ 2 ∂μd := by
  intro μd ν
  let μG := TauCeti.Probability.stdGaussianMatrix m d
  let h : (Fin d → ℝ) → ℝ := fun g ↦ f g - ν
  have hh2 : MemLp h 2 μd := hf.sub (memLp_const ν)
  have hh_zero : ∫ g, h g ∂μd = 0 := by
    dsimp only [h, ν, μd]
    rw [integral_sub (hf.integrable one_le_two) (integrable_const _), integral_const]
    simp
  have hrow2 (i : Fin m) : MemLp (fun G : Matrix (Fin m) (Fin d) ℝ ↦ h (G i)) 2 μG :=
    hh2.comp_measurePreserving (measurePreserving_row_stdGaussianMatrix m d i)
  have hmul_int (i k : Fin m) :
      Integrable (fun G : Matrix (Fin m) (Fin d) ℝ ↦ h (G i) * h (G k)) μG :=
    (hrow2 i).integrable_mul (hrow2 k)
  have hexp (G : Matrix (Fin m) (Fin d) ℝ) :
      (∑ i : Fin m, f (G i) - (m : ℝ) * ν) ^ 2 =
        ∑ i : Fin m, ∑ k : Fin m, h (G i) * h (G k) := by
    have hs : ∑ i : Fin m, f (G i) - (m : ℝ) * ν = ∑ i : Fin m, h (G i) := by
      simp [h, Finset.sum_sub_distrib]
    rw [hs, sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp]
  rw [integral_finset_sum_real Finset.univ fun i _ ↦
    integrable_finset_sum_real Finset.univ fun k _ ↦ hmul_int i k]
  have hterm (i : Fin m) :
      ∫ G, (∑ k : Fin m, h (G i) * h (G k)) ∂μG = ∫ g, (h g) ^ 2 ∂μd := by
    rw [integral_finset_sum_real Finset.univ fun k _ ↦ hmul_int i k, Finset.sum_eq_single i]
    · simp_rw [← sq]
      exact mp_integral_comp (measurePreserving_row_stdGaussianMatrix m d i)
        hh2.integrable_sq.aestronglyMeasurable
    · intro k _ hki
      have hprod_meas : AEStronglyMeasurable
          (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ h p.1 * h p.2) (μd.prod μd) :=
        (hh2.aestronglyMeasurable.comp_fst).mul (hh2.aestronglyMeasurable.comp_snd)
      rw [mp_integral_comp (measurePreserving_row_pair_stdGaussianMatrix m d (Ne.symm hki))
        hprod_meas, integral_prod_mul, hh_zero, mul_zero]
    · simp
  simp_rw [hterm]; simp [h]

private lemma memLp_sqrt_row_sum {m d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) (hf_nn : ∀ g, 0 ≤ f g) :
    MemLp (fun G : Matrix (Fin m) (Fin d) ℝ ↦ √(∑ i : Fin m, f (G i))) 2
      (TauCeti.Probability.stdGaussianMatrix m d) := by
  let μG := TauCeti.Probability.stdGaussianMatrix m d
  have hsum_int : Integrable (fun G : Matrix (Fin m) (Fin d) ℝ ↦ ∑ i : Fin m, f (G i)) μG :=
    integrable_finset_sum_real Finset.univ fun i _ ↦
      (measurePreserving_row_stdGaussianMatrix m d i).integrable_comp_of_integrable
        (hf.integrable one_le_two)
  rw [memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
    hsum_int.aestronglyMeasurable)]
  have hsq : (fun G : Matrix (Fin m) (Fin d) ℝ ↦ √(∑ i : Fin m, f (G i)) ^ 2) =
      fun G ↦ ∑ i : Fin m, f (G i) :=
    funext fun G ↦ Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ hf_nn (G i))
  rwa [hsq]

private lemma integral_abs_sqrt_row_sum_sub_le {m d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) (hf_nn : ∀ g, 0 ≤ f g) :
    let μd := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
    let ν := ∫ g, f g ∂μd
    let V := ∫ g, (f g - ν) ^ 2 ∂μd
    ∫ G, |√(∑ i : Fin m, f (G i)) - √((m : ℝ) * ν)| ∂(TauCeti.Probability.stdGaussianMatrix m d) ≤
      √(√((m : ℝ) * V)) := by
  intro μd ν V
  let μG := TauCeti.Probability.stdGaussianMatrix m d
  have hψ2 : MemLp (fun G : Matrix (Fin m) (Fin d) ℝ ↦
      |√(∑ i : Fin m, f (G i)) - √((m : ℝ) * ν)|) 2 μG :=
    ((memLp_sqrt_row_sum hf hf_nn).sub (memLp_const _)).abs
  have hdiff2 : MemLp (fun G : Matrix (Fin m) (Fin d) ℝ ↦
      |∑ i : Fin m, f (G i) - (m : ℝ) * ν|) 2 μG := by
    have hsum2 : MemLp (fun G : Matrix (Fin m) (Fin d) ℝ ↦ ∑ i : Fin m, f (G i)) 2 μG := by
      suffices ∀ s : Finset (Fin m),
          MemLp (fun G : Matrix (Fin m) (Fin d) ℝ ↦ ∑ i ∈ s, f (G i)) 2 μG from this Finset.univ
      intro s; induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        simpa [Finset.sum_insert ha, Pi.add_def] using
          (hf.comp_measurePreserving (measurePreserving_row_stdGaussianMatrix m d a)).add ih
    exact (hsum2.sub (memLp_const _)).abs
  have h2 : ∫ G, |√(∑ i : Fin m, f (G i)) - √((m : ℝ) * ν)| ^ 2 ∂μG ≤
      ∫ G, |∑ i : Fin m, f (G i) - (m : ℝ) * ν| ∂μG :=
    integral_mono hψ2.integrable_sq (hdiff2.integrable one_le_two) fun G ↦ by
      rw [sq_abs]
      exact sq_sqrt_sub_sqrt_le_abs (Finset.sum_nonneg fun i _ ↦ hf_nn (G i))
        (mul_nonneg (Nat.cast_nonneg m) (integral_nonneg hf_nn))
  have h3 : ∫ G, |∑ i : Fin m, f (G i) - (m : ℝ) * ν| ∂μG ≤ √((m : ℝ) * V) := by
    have hcs := integral_le_sqrt_integral_sq hdiff2 (fun _ ↦ abs_nonneg _)
    simp_rw [sq_abs] at hcs; rwa [integral_row_sum_sq_sub_eq hf] at hcs
  exact (integral_le_sqrt_integral_sq hψ2 (fun _ ↦ abs_nonneg _)).trans
    (Real.sqrt_le_sqrt (h2.trans h3))

private lemma integral_frobeniusNorm_le (δ d : ℕ) :
    Integrable (frobeniusNorm (m := δ) (k := d)) (TauCeti.Probability.stdGaussianMatrix δ d) ∧
    ∫ H, frobeniusNorm H ∂(TauCeti.Probability.stdGaussianMatrix δ d) ≤ √(d * δ : ℝ) := by
  let μH := TauCeti.Probability.stdGaussianMatrix δ d
  have hsq1d : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
  have hentry (u : Fin δ) (j : Fin d) :
      Integrable (fun H : Matrix (Fin δ) (Fin d) ℝ ↦ (H u j) ^ 2) μH ∧
      ∫ H : Matrix (Fin δ) (Fin d) ℝ, (H u j) ^ 2 ∂μH = 1 := by
    have hmp : MeasurePreserving (fun H : Matrix (Fin δ) (Fin d) ℝ ↦ H u j) μH
        (gaussianReal 0 1) :=
      (measurePreserving_eval (fun _ : Fin δ × Fin d ↦ gaussianReal 0 1) (u, j)).comp
        (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix δ d)
    refine ⟨hmp.integrable_comp_of_integrable hsq1d, ?_⟩
    rw [mp_integral_comp hmp hsq1d.aestronglyMeasurable]
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hsq_int : Integrable (fun H : Matrix (Fin δ) (Fin d) ℝ ↦ frobeniusNorm H ^ 2) μH := by
    simp_rw [frobeniusNorm_sq]
    exact integrable_finset_sum_real Finset.univ fun u _ ↦
      integrable_finset_sum_real Finset.univ fun j _ ↦ (hentry u j).1
  have hcont : Continuous (frobeniusNorm (m := δ) (k := d)) := by
    rw [funext frobeniusNorm_def]; fun_prop
  have hmem2 : MemLp (frobeniusNorm (m := δ) (k := d)) 2 μH :=
    (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr hsq_int
  have hsq_val : ∫ H, frobeniusNorm H ^ 2 ∂μH = (d * δ : ℝ) := by
    simp_rw [frobeniusNorm_sq]
    rw [integral_finset_sum_real Finset.univ fun u _ ↦
      integrable_finset_sum_real Finset.univ fun j _ ↦ (hentry u j).1]
    simp_rw [integral_finset_sum_real Finset.univ fun j _ ↦ (hentry _ j).1,
      fun u j ↦ (hentry u j).2]
    simp [mul_comm]
  exact ⟨hmem2.integrable one_le_two,
    hsq_val ▸ integral_le_sqrt_integral_sq hmem2 frobeniusNorm_nonneg⟩

private lemma integral_abs_colNorm_sub_sqrt_le (δ d : ℕ) (j : Fin d) :
    Integrable (fun H : Matrix (Fin δ) (Fin d) ℝ ↦
      |‖WithLp.toLp 2 fun u : Fin δ ↦ H u j‖ - √(δ : ℝ)|)
      (TauCeti.Probability.stdGaussianMatrix δ d) ∧
    ∫ H, |‖WithLp.toLp 2 fun u : Fin δ ↦ H u j‖ - √(δ : ℝ)|
      ∂(TauCeti.Probability.stdGaussianMatrix δ d) ≤ √2 := by
  let μδ := Measure.pi fun _ : Fin δ ↦ gaussianReal 0 1
  let X : (Fin δ → ℝ) → ℝ := fun g ↦ ‖WithLp.toLp 2 g‖
  have hsq1d : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
  have hsq_int : Integrable (fun g : Fin δ → ℝ ↦ (X g) ^ 2) μδ ∧
      ∫ g, (X g) ^ 2 ∂μδ = (δ : ℝ) := by
    have heq : (fun g : Fin δ → ℝ ↦ (X g) ^ 2) = fun g ↦ ∑ u : Fin δ, (g u) ^ 2 := by
      ext g; simp only [X, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    have hu (u : Fin δ) : Integrable (fun g : Fin δ → ℝ ↦ (g u) ^ 2) μδ ∧
        ∫ g : Fin δ → ℝ, (g u) ^ 2 ∂μδ = 1 := by
      have hmp := measurePreserving_eval (fun _ : Fin δ ↦ gaussianReal 0 1) u
      refine ⟨hmp.integrable_comp_of_integrable hsq1d, ?_⟩
      rw [mp_integral_comp hmp hsq1d.aestronglyMeasurable]
      simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
    rw [heq]
    refine ⟨integrable_finset_sum_real Finset.univ fun u _ ↦ (hu u).1, ?_⟩
    rw [integral_finset_sum_real Finset.univ fun u _ ↦ (hu u).1]; simp [fun u ↦ (hu u).2]
  have hX2 : MemLp X 2 μδ :=
    (memLp_two_iff_integrable_sq
      (by dsimp only [X]; fun_prop : Continuous X).aestronglyMeasurable).mpr hsq_int.1
  have hdiff2 : MemLp (fun g : Fin δ → ℝ ↦ |X g - √(δ : ℝ)|) 2 μδ :=
    (hX2.sub (memLp_const _)).abs
  have hsq_le : ∫ g, (X g - √(δ : ℝ)) ^ 2 ∂μδ ≤ 2 := by
    have hexp : (fun g : Fin δ → ℝ ↦ (X g - √(δ : ℝ)) ^ 2) =
        fun g ↦ ((X g) ^ 2 - (2 * √(δ : ℝ)) * X g) + (δ : ℝ) := by
      ext g; nlinarith [Real.sq_sqrt (Nat.cast_nonneg δ)]
    have hmulX : Integrable (fun g : Fin δ → ℝ ↦ (2 * √(δ : ℝ)) * X g) μδ :=
      (hX2.integrable one_le_two).const_mul _
    have hsubX : Integrable (fun g : Fin δ → ℝ ↦ (X g) ^ 2 - (2 * √(δ : ℝ)) * X g) μδ :=
      hsq_int.1.sub hmulX
    rw [hexp, integral_add hsubX (integrable_const _), integral_sub hsq_int.1 hmulX,
      integral_const_mul, integral_const, hsq_int.2]
    simp only [probReal_univ, one_smul]
    have hlb := (integral_norm_pi_gaussianReal_bounds δ).1
    have hprod : (δ : ℝ) - 1 ≤ √(δ : ℝ) * ∫ g, X g ∂μδ := by
      rcases Nat.eq_zero_or_pos δ with rfl | hδ
      · simp
      · have hδ1 : (0 : ℝ) ≤ (δ : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
          linarith
        have h1 : √((δ : ℝ) - 1) ≤ ∫ g, X g ∂μδ := by rwa [max_eq_right hδ1] at hlb
        calc (δ : ℝ) - 1 = √((δ : ℝ) - 1) * √((δ : ℝ) - 1) := (Real.mul_self_sqrt hδ1).symm
          _ ≤ √(δ : ℝ) * ∫ g, X g ∂μδ := mul_le_mul (Real.sqrt_le_sqrt (by linarith)) h1
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith
  have hmp := measurePreserving_col_stdGaussianMatrix δ d j
  refine ⟨hmp.integrable_comp_of_integrable (hdiff2.integrable one_le_two), ?_⟩
  rw [mp_integral_comp hmp (hdiff2.integrable one_le_two).aestronglyMeasurable]
  have hcs := integral_le_sqrt_integral_sq hdiff2 (fun _ ↦ abs_nonneg _)
  simp_rw [sq_abs] at hcs
  exact hcs.trans (Real.sqrt_le_sqrt hsq_le)

private lemma tendsto_sqrt_sqrt_err {d : ℕ} (hd : 1 ≤ d) {m : ℕ → ℕ} {α V : ℝ}
    (hV : 0 ≤ V) (hlim : Tendsto (fun δ : ℕ ↦ (m δ : ℝ) / (d * δ : ℝ)) atTop (𝓝 α)) :
    Tendsto (fun δ : ℕ ↦ √(√((m δ : ℝ) * V)) / √(d * δ : ℝ)) atTop (𝓝 0) := by
  have hdiv0 : Tendsto (fun δ : ℕ ↦ V / (d * δ : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop (by exact_mod_cast hd) tendsto_natCast_atTop_atTop)
  have hprod : Tendsto (fun δ : ℕ ↦ √(√(((m δ : ℝ) / (d * δ : ℝ)) * (V / (d * δ : ℝ)))))
      atTop (𝓝 0) := by
    simpa [mul_zero, Real.sqrt_zero] using ((hlim.mul hdiv0).sqrt).sqrt
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with δ hδ
  have hdd_pos : (0 : ℝ) < (d * δ : ℝ) := by exact_mod_cast Nat.mul_pos hd hδ
  have hinner : √(((m δ : ℝ) / (d * δ : ℝ)) * (V / (d * δ : ℝ))) =
      √((m δ : ℝ) * V) / (d * δ : ℝ) := by
    rw [show ((m δ : ℝ) / (d * δ : ℝ)) * (V / (d * δ : ℝ)) =
        ((m δ : ℝ) * V) / ((d * δ : ℝ) ^ 2) by ring,
      Real.sqrt_div (mul_nonneg (Nat.cast_nonneg _) hV), Real.sqrt_sq hdd_pos.le]
  rw [hinner, Real.sqrt_div (Real.sqrt_nonneg _)]

private lemma tendsto_const_div_sqrt_mul {d : ℕ} (hd : 1 ≤ d) (C : ℝ) :
    Tendsto (fun δ : ℕ ↦ C / √(d * δ : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop (by exact_mod_cast hd)
      tendsto_natCast_atTop_atTop))

/-- Exact asymptotic limit of `𝔼[randomDual d δ (m δ)]` for every odd hidden width `d`, any
asymptotic sample ratio `α ≥ 0`, and any sample schedule `m` eventually satisfying `1 ≤ m δ`
with `m δ / (d * δ) → α`. -/
theorem tendsto_integral_randomDual {d : ℕ} (hd : Odd d) {m : ℕ → ℕ} {α : ℝ}
    (hα : 0 ≤ α) (hm : ∀ᶠ δ : ℕ in atTop, 1 ≤ m δ)
    (hlim : Tendsto (fun δ : ℕ ↦ (m δ : ℝ) / (d * δ : ℝ)) atTop (𝓝 α)) :
    Tendsto (fun δ : ℕ ↦ ∫ p, randomDual d δ (m δ) p.1 p.2
      ∂((TauCeti.Probability.stdGaussianMatrix (m δ) d).prod
        (TauCeti.Probability.stdGaussianMatrix δ d)))
      atTop (𝓝 (asymptoticDualLimit d α)) := by
  have hd1 : 1 ≤ d := by obtain ⟨k, rfl⟩ := hd; omega
  have hc_pos : 0 < rdtCapacityUpperBound d := rdtCapacityUpperBound_pos hd
  have hsd_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd1)
  let μd := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hν₀ : ∫ g, rowSignDistSq g ∂μd = (rdtCapacityUpperBound d)⁻¹ := by
    rw [rdtCapacityUpperBound_eq_inv_integral_rowSignDistSq hd, inv_inv]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlow_ev : ∀ᶠ δ : ℕ in atTop,
      asymptoticDualLimit d α - ε < ∫ p, randomDual d δ (m δ) p.1 p.2
        ∂((TauCeti.Probability.stdGaussianMatrix (m δ) d).prod
          (TauCeti.Probability.stdGaussianMatrix δ d)) := by
    let V₀ := ∫ g, (rowSignDistSq g - (rdtCapacityUpperBound d)⁻¹) ^ 2 ∂μd
    have hV₀_nn : 0 ≤ V₀ := integral_nonneg fun _ ↦ sq_nonneg _
    have hrow_err (δ : ℕ) :
        √((m δ : ℝ) * (rdtCapacityUpperBound d)⁻¹) - √(√((m δ : ℝ) * V₀)) ≤
          ∫ G, √(∑ i : Fin (m δ), rowSignDistSq (G i))
            ∂(TauCeti.Probability.stdGaussianMatrix (m δ) d) := by
      have hint_s : Integrable (fun G : Matrix (Fin (m δ)) (Fin d) ℝ ↦
          √(∑ i : Fin (m δ), rowSignDistSq (G i)))
          (TauCeti.Probability.stdGaussianMatrix (m δ) d) :=
        (memLp_sqrt_row_sum (memLp_rowSignDistSq d) rowSignDistSq_nonneg).integrable one_le_two
      have h1 := integral_abs_sqrt_row_sum_sub_le (m := m δ) (memLp_rowSignDistSq d)
        rowSignDistSq_nonneg
      dsimp only at h1; rw [hν₀] at h1
      have hsub_int : Integrable (fun G : Matrix (Fin (m δ)) (Fin d) ℝ ↦
          √((m δ : ℝ) * (rdtCapacityUpperBound d)⁻¹) -
            √(∑ i : Fin (m δ), rowSignDistSq (G i)))
          (TauCeti.Probability.stdGaussianMatrix (m δ) d) := (integrable_const _).sub hint_s
      have h2 : ∫ G, (√((m δ : ℝ) * (rdtCapacityUpperBound d)⁻¹) -
            √(∑ i : Fin (m δ), rowSignDistSq (G i)))
            ∂(TauCeti.Probability.stdGaussianMatrix (m δ) d) ≤
          ∫ G, |√(∑ i : Fin (m δ), rowSignDistSq (G i)) -
            √((m δ : ℝ) * (rdtCapacityUpperBound d)⁻¹)|
            ∂(TauCeti.Probability.stdGaussianMatrix (m δ) d) :=
        integral_mono hsub_int (hint_s.sub (integrable_const _)).abs
          fun G ↦ by rw [abs_sub_comm]; exact le_abs_self _
      rw [integral_sub (integrable_const _) hint_s, integral_const] at h2
      simp only [probReal_univ, one_smul] at h2; linarith
    by_cases hregime : rdtCapacityUpperBound d ≤ α
    · rw [asymptoticDualLimit_of_ge hregime]
      let lb : ℕ → ℝ := fun δ ↦
        √(((m δ : ℝ) / (d * δ : ℝ)) * (rdtCapacityUpperBound d)⁻¹) -
          √(√((m δ : ℝ) * V₀)) / √(d * δ : ℝ) - 1
      have hlb_lim : Tendsto lb atTop (𝓝 (√(α / rdtCapacityUpperBound d) - 1)) := by
        have h1 : Tendsto (fun δ ↦ √(((m δ : ℝ) / (d * δ : ℝ)) * (rdtCapacityUpperBound d)⁻¹))
            atTop (𝓝 (√(α / rdtCapacityUpperBound d))) := by
          rw [div_eq_mul_inv]; exact (hlim.mul_const _).sqrt
        simpa [lb, sub_zero] using (h1.sub (tendsto_sqrt_sqrt_err hd1 hV₀_nn hlim)).sub_const 1
      filter_upwards [hlb_lim.eventually (Ioi_mem_nhds (by linarith :
        √(α / rdtCapacityUpperBound d) - 1 - ε < √(α / rdtCapacityUpperBound d) - 1)),
        eventually_ge_atTop 1, hm] with δ hδ_lim hδ1 hm1
      let μG := TauCeti.Probability.stdGaussianMatrix (m δ) d
      let μH := TauCeti.Probability.stdGaussianMatrix δ d
      have hdd_pos : (0 : ℝ) < (d * δ : ℝ) := by exact_mod_cast Nat.mul_pos hd1 hδ1
      have hintG : Integrable (fun G : Matrix (Fin (m δ)) (Fin d) ℝ ↦
          √(∑ i : Fin (m δ), rowSignDistSq (G i))) μG :=
        (memLp_sqrt_row_sum (memLp_rowSignDistSq d) rowSignDistSq_nonneg).integrable one_le_two
      have hint1 : Integrable (fun p : Matrix (Fin (m δ)) (Fin d) ℝ × Matrix (Fin δ) (Fin d) ℝ ↦
          √(∑ i : Fin (m δ), rowSignDistSq (p.1 i))) (μG.prod μH) :=
        measurePreserving_fst.integrable_comp_of_integrable hintG
      have hint2 : Integrable (fun p : Matrix (Fin (m δ)) (Fin d) ℝ × Matrix (Fin δ) (Fin d) ℝ ↦
          frobeniusNorm p.2) (μG.prod μH) :=
        measurePreserving_snd.integrable_comp_of_integrable (integral_frobeniusNorm_le δ d).1
      have hint_sub : Integrable (fun p : Matrix (Fin (m δ)) (Fin d) ℝ × Matrix (Fin δ) (Fin d) ℝ ↦
          √(∑ i : Fin (m δ), rowSignDistSq (p.1 i)) - frobeniusNorm p.2) (μG.prod μH) :=
        hint1.sub hint2
      have hint_lhs : Integrable (fun p : Matrix (Fin (m δ)) (Fin d) ℝ × Matrix (Fin δ) (Fin d) ℝ ↦
          (1 / √(d * δ : ℝ)) * (√(∑ i : Fin (m δ), rowSignDistSq (p.1 i)) - frobeniusNorm p.2))
          (μG.prod μH) := hint_sub.const_mul _
      have hmono := integral_mono hint_lhs (integrable_randomDual d δ (m δ))
        (fun p ↦ frobenius_lower_bound_randomDual hd1 hδ1 hm1 p.1 p.2)
      rw [integral_const_mul, integral_sub hint1 hint2,
        mp_integral_comp measurePreserving_fst hintG.aestronglyMeasurable,
        mp_integral_comp measurePreserving_snd
          (integral_frobeniusNorm_le δ d).1.aestronglyMeasurable] at hmono
      have hstep : √((m δ : ℝ) * (rdtCapacityUpperBound d)⁻¹) / √(d * δ : ℝ) =
          √(((m δ : ℝ) / (d * δ : ℝ)) * (rdtCapacityUpperBound d)⁻¹) := by
        rw [← Real.sqrt_div (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr hc_pos.le)),
          mul_div_right_comm]
      have h1 : (√((m δ : ℝ) * (rdtCapacityUpperBound d)⁻¹) - √(√((m δ : ℝ) * V₀))) /
          √(d * δ : ℝ) ≤ (∫ G, √(∑ i : Fin (m δ), rowSignDistSq (G i)) ∂μG) / √(d * δ : ℝ) :=
        div_le_div_of_nonneg_right (hrow_err δ) (Real.sqrt_nonneg _)
      have h2 : (∫ H, frobeniusNorm H ∂μH) / √(d * δ : ℝ) ≤ 1 :=
        (div_le_one (Real.sqrt_pos.mpr hdd_pos)).mpr (integral_frobeniusNorm_le δ d).2
      have hlb_le : lb δ ≤ (1 / √(d * δ : ℝ)) *
          ((∫ G, √(∑ i : Fin (m δ), rowSignDistSq (G i)) ∂μG) - ∫ H, frobeniusNorm H ∂μH) := by
        dsimp only [lb]
        rw [← hstep, one_div, inv_mul_eq_div, sub_div]; rw [sub_div] at h1; linarith
      exact hδ_lim.trans_le (hlb_le.trans hmono)
    · have hlt : α < rdtCapacityUpperBound d := not_le.mp hregime
      rw [asymptoticDualLimit_of_lt hlt]
      let lb : ℕ → ℝ := fun δ ↦
        (√(((m δ : ℝ) / (d * δ : ℝ)) * (rdtCapacityUpperBound d)⁻¹) - 1) / √(d : ℝ) -
          √(√((m δ : ℝ) * V₀)) / √(d * δ : ℝ) / √(d : ℝ) - ((d : ℝ) * √2) / √(d * δ : ℝ)
      have hlb_lim : Tendsto lb atTop (𝓝 ((√(α / rdtCapacityUpperBound d) - 1) / √(d : ℝ))) := by
        have h1 : Tendsto (fun δ ↦ (√(((m δ : ℝ) / (d * δ : ℝ)) *
            (rdtCapacityUpperBound d)⁻¹) - 1) / √(d : ℝ))
            atTop (𝓝 ((√(α / rdtCapacityUpperBound d) - 1) / √(d : ℝ))) := by
          rw [div_eq_mul_inv]; exact (((hlim.mul_const _).sqrt).sub_const 1).div_const _
        have h2 : Tendsto (fun δ ↦ √(√((m δ : ℝ) * V₀)) / √(d * δ : ℝ) / √(d : ℝ)) atTop (𝓝 0) := by
          simpa using (tendsto_sqrt_sqrt_err hd1 hV₀_nn hlim).div_const √(d : ℝ)
        simpa [lb, sub_zero] using (h1.sub h2).sub (tendsto_const_div_sqrt_mul hd1 ((d : ℝ) * √2))
      filter_upwards [hlb_lim.eventually (Ioi_mem_nhds (by linarith :
        (√(α / rdtCapacityUpperBound d) - 1) / √(d : ℝ) - ε <
          (√(α / rdtCapacityUpperBound d) - 1) / √(d : ℝ))),
        eventually_ge_atTop 1, hm] with δ hδ_lim hδ1 hm1
      let μG := TauCeti.Probability.stdGaussianMatrix (m δ) d
      let μH := TauCeti.Probability.stdGaussianMatrix δ d
      have hintG : Integrable (fun G : Matrix (Fin (m δ)) (Fin d) ℝ ↦
          √(∑ i : Fin (m δ), rowSignDistSq (G i)) / √(d : ℝ)) μG :=
        ((memLp_sqrt_row_sum (memLp_rowSignDistSq d) rowSignDistSq_nonneg).integrable
          one_le_two).div_const _
      have hintH_sum : Integrable (fun H : Matrix (Fin δ) (Fin d) ℝ ↦
          ∑ j : Fin d, |‖WithLp.toLp 2 fun u : Fin δ ↦ H u j‖ - √(δ : ℝ)|) μH :=
        integrable_finset_sum_real Finset.univ fun j _ ↦ (integral_abs_colNorm_sub_sqrt_le δ d j).1
      have hintH : Integrable (fun H : Matrix (Fin δ) (Fin d) ℝ ↦
          √(δ : ℝ) + ∑ j : Fin d, |‖WithLp.toLp 2 fun u : Fin δ ↦ H u j‖ - √(δ : ℝ)|) μH :=
        (integrable_const _).add hintH_sum
      have hint1 : Integrable (fun p : Matrix (Fin (m δ)) (Fin d) ℝ × Matrix (Fin δ) (Fin d) ℝ ↦
          √(∑ i : Fin (m δ), rowSignDistSq (p.1 i)) / √(d : ℝ)) (μG.prod μH) :=
        measurePreserving_fst.integrable_comp_of_integrable hintG
      have hint2 : Integrable (fun p : Matrix (Fin (m δ)) (Fin d) ℝ × Matrix (Fin δ) (Fin d) ℝ ↦
          √(δ : ℝ) + ∑ j : Fin d, |‖WithLp.toLp 2 fun u : Fin δ ↦ p.2 u j‖ - √(δ : ℝ)|)
          (μG.prod μH) :=
        measurePreserving_snd.integrable_comp_of_integrable hintH
      have hpt (p : Matrix (Fin (m δ)) (Fin d) ℝ × Matrix (Fin δ) (Fin d) ℝ) :
          (1 / √(d * δ : ℝ)) * (√(∑ i : Fin (m δ), rowSignDistSq (p.1 i)) / √(d : ℝ) -
            (√(δ : ℝ) + ∑ j : Fin d, |‖WithLp.toLp 2 fun u : Fin δ ↦ p.2 u j‖ - √(δ : ℝ)|)) ≤
          randomDual d δ (m δ) p.1 p.2 := by
        refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans
          (subcritical_lower_bound_randomDual hd1 hδ1 hm1 p.1 p.2)
        have hsup : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd1⟩⟩)
            (fun j : Fin d ↦ ‖WithLp.toLp 2 fun u : Fin δ ↦ p.2 u j‖) ≤
            √(δ : ℝ) + ∑ j : Fin d, |‖WithLp.toLp 2 fun u : Fin δ ↦ p.2 u j‖ - √(δ : ℝ)| :=
          Finset.sup'_le _ _ fun j _ ↦ by
            have h1 := le_abs_self (‖WithLp.toLp 2 fun u : Fin δ ↦ p.2 u j‖ - √(δ : ℝ))
            have h2 := Finset.single_le_sum
              (f := fun k : Fin d ↦ |‖WithLp.toLp 2 fun u : Fin δ ↦ p.2 u k‖ - √(δ : ℝ)|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
            linarith
        linarith
      have hint_sub : Integrable (fun p : Matrix (Fin (m δ)) (Fin d) ℝ × Matrix (Fin δ) (Fin d) ℝ ↦
          √(∑ i : Fin (m δ), rowSignDistSq (p.1 i)) / √(d : ℝ) -
            (√(δ : ℝ) + ∑ j : Fin d, |‖WithLp.toLp 2 fun u : Fin δ ↦ p.2 u j‖ - √(δ : ℝ)|))
          (μG.prod μH) := hint1.sub hint2
      have hint_lhs : Integrable (fun p : Matrix (Fin (m δ)) (Fin d) ℝ × Matrix (Fin δ) (Fin d) ℝ ↦
          (1 / √(d * δ : ℝ)) * (√(∑ i : Fin (m δ), rowSignDistSq (p.1 i)) / √(d : ℝ) -
            (√(δ : ℝ) + ∑ j : Fin d, |‖WithLp.toLp 2 fun u : Fin δ ↦ p.2 u j‖ - √(δ : ℝ)|)))
          (μG.prod μH) := hint_sub.const_mul _
      have hmono := integral_mono hint_lhs (integrable_randomDual d δ (m δ)) hpt
      rw [integral_const_mul, integral_sub hint1 hint2,
        mp_integral_comp measurePreserving_fst hintG.aestronglyMeasurable,
        mp_integral_comp measurePreserving_snd hintH.aestronglyMeasurable,
        integral_div, integral_add (integrable_const _) hintH_sum, integral_const,
        integral_finset_sum_real Finset.univ fun j _ ↦ (integral_abs_colNorm_sub_sqrt_le δ d j).1]
        at hmono
      simp only [probReal_univ, one_smul] at hmono
      have hH_le : ∑ j : Fin d, ∫ H, |‖WithLp.toLp 2 fun u : Fin δ ↦ H u j‖ - √(δ : ℝ)| ∂μH ≤
          (d : ℝ) * √2 :=
        (Finset.sum_le_sum fun j _ ↦ (integral_abs_colNorm_sub_sqrt_le δ d j).2).trans_eq (by simp)
      have hstep : √((m δ : ℝ) * (rdtCapacityUpperBound d)⁻¹) / √(d * δ : ℝ) =
          √(((m δ : ℝ) / (d * δ : ℝ)) * (rdtCapacityUpperBound d)⁻¹) := by
        rw [← Real.sqrt_div (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr hc_pos.le)),
          mul_div_right_comm]
      have hsdδ : √(δ : ℝ) / √(d * δ : ℝ) = 1 / √(d : ℝ) := by
        have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ1
        have hsd_ne : √(δ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hδ_pos).ne'
        rw [Real.sqrt_mul (Nat.cast_nonneg d)]; field_simp
      let IG : ℝ := ∫ G, √(∑ i : Fin (m δ), rowSignDistSq (G i)) ∂μG
      let IH : ℝ := ∑ j : Fin d, ∫ H, |‖WithLp.toLp 2 fun u : Fin δ ↦ H u j‖ - √(δ : ℝ)| ∂μH
      have hlb_le : lb δ ≤ (1 / √(d * δ : ℝ)) * (IG / √(d : ℝ) - (√(δ : ℝ) + IH)) := by
        dsimp only [lb]
        rw [← hstep, one_div, inv_mul_eq_div, sub_div, sub_div, add_div, hsdδ]
        have h1 : (√((m δ : ℝ) * (rdtCapacityUpperBound d)⁻¹) - √(√((m δ : ℝ) * V₀))) /
            √(d : ℝ) / √(d * δ : ℝ) ≤ IG / √(d : ℝ) / √(d * δ : ℝ) :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hrow_err δ) hsd_pos.le)
            (Real.sqrt_nonneg _)
        have h2 : IH / √(d * δ : ℝ) ≤ ((d : ℝ) * √2) / √(d * δ : ℝ) :=
          div_le_div_of_nonneg_right hH_le (Real.sqrt_nonneg (d * δ : ℝ))
        have h3 : (√((m δ : ℝ) * (rdtCapacityUpperBound d)⁻¹) - √(√((m δ : ℝ) * V₀))) /
            √(d : ℝ) / √(d * δ : ℝ) =
            √((m δ : ℝ) * (rdtCapacityUpperBound d)⁻¹) / √(d * δ : ℝ) / √(d : ℝ) -
              √(√((m δ : ℝ) * V₀)) / √(d * δ : ℝ) / √(d : ℝ) := by ring
        rw [h3] at h1; linarith
      exact hδ_lim.trans_le (hlb_le.trans hmono)
  have hup_ev : ∀ᶠ δ : ℕ in atTop,
      ∫ p, randomDual d δ (m δ) p.1 p.2
        ∂((TauCeti.Probability.stdGaussianMatrix (m δ) d).prod
          (TauCeti.Probability.stdGaussianMatrix δ d)) <
      asymptoticDualLimit d α + ε := by
    have hcont_η : Continuous fun η : ℝ ↦
        dualPiecewise d (√(α * ((rdtCapacityUpperBound d)⁻¹ + η)) - 1) :=
      (continuous_dualPiecewise d).comp (by fun_prop)
    have hη_mem : ∀ᶠ η : ℝ in 𝓝 0,
        dualPiecewise d (√(α * ((rdtCapacityUpperBound d)⁻¹ + η)) - 1) <
          asymptoticDualLimit d α + ε / 2 :=
      (hcont_η.tendsto 0).eventually (Iio_mem_nhds (by
        rw [add_zero, ← asymptoticDualLimit_eq_dualPiecewise hd α]; linarith))
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hη_mem
    let η : ℝ := r / 2
    have hη_pos : 0 < η := half_pos hr_pos
    have hη_lt : dualPiecewise d (√(α * ((rdtCapacityUpperBound d)⁻¹ + η)) - 1) <
        asymptoticDualLimit d α + ε / 2 :=
      hr (by rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]; dsimp only [η]; linarith)
    let fη : Fin d → (Fin d → ℝ) → ℝ := fun j g ↦ (g j - optRowQ η g j) ^ 2
    let ση : ℝ := ∫ g, fη ⟨0, hd1⟩ g ∂μd
    have hση_eq (j : Fin d) : ∫ g, fη j g ∂μd = ση := integral_sq_sub_optRowQ_eq hd η j ⟨0, hd1⟩
    have hση_nn : 0 ≤ ση := integral_nonneg fun _ ↦ sq_nonneg _
    have hdση_le : (d : ℝ) * ση ≤ (rdtCapacityUpperBound d)⁻¹ + η := by
      have hsum : (d : ℝ) * ση = ∫ g, (∑ j : Fin d, fη j g) ∂μd := by
        rw [integral_finset_sum_real Finset.univ fun j _ ↦ integrable_sq_sub_optRowQ hη_pos j]
        have hconst (j : Fin d) :
            ∫ g : Fin d → ℝ, (g j - optRowQ η g j) ^ 2 ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
              ση := hση_eq j
        simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hrhs : Integrable (fun g : Fin d → ℝ ↦ rowSignDistSq g + η) μd :=
        (integrable_rowSignDistSq d).add (integrable_const η)
      have hmono := integral_mono
        (integrable_finset_sum_real Finset.univ fun j _ ↦ integrable_sq_sub_optRowQ hη_pos j)
        hrhs (sum_sq_sub_optRowQ_le hd1 hη_pos)
      rw [integral_add (integrable_rowSignDistSq d) (integrable_const η), integral_const] at hmono
      simp only [probReal_univ, one_smul] at hmono
      rw [hsum, ← hν₀]; exact hmono
    let Vη : Fin d → ℝ := fun j ↦ ∫ g, (fη j g - ση) ^ 2 ∂μd
    have hVη_nn (j : Fin d) : 0 ≤ Vη j := integral_nonneg fun _ ↦ sq_nonneg _
    let ub : ℕ → ℝ := fun δ ↦
      dualPiecewise d (√(((m δ : ℝ) / (d * δ : ℝ)) * ((d : ℝ) * ση)) - 1) +
        ∑ j : Fin d, (√(√((m δ : ℝ) * Vη j)) / √(d * δ : ℝ) + √2 / √(d * δ : ℝ))
    have hub_lim : Tendsto ub atTop (𝓝 (dualPiecewise d (√(α * ((d : ℝ) * ση)) - 1))) := by
      have hmain : Tendsto (fun δ ↦
          dualPiecewise d (√(((m δ : ℝ) / (d * δ : ℝ)) * ((d : ℝ) * ση)) - 1))
          atTop (𝓝 (dualPiecewise d (√(α * ((d : ℝ) * ση)) - 1))) :=
        ((continuous_dualPiecewise d).tendsto _).comp (((hlim.mul_const _).sqrt).sub_const 1)
      have herr : Tendsto (fun δ : ℕ ↦
          ∑ j : Fin d, (√(√((m δ : ℝ) * Vη j)) / √(d * δ : ℝ) + √2 / √(d * δ : ℝ)))
          atTop (𝓝 0) := by
        have hsum0 : (∑ _ : Fin d, (0 : ℝ)) = 0 := by simp
        rw [← hsum0]
        exact tendsto_finset_sum_real Finset.univ fun j _ ↦ by
          simpa only [add_zero] using (tendsto_sqrt_sqrt_err hd1 (hVη_nn j) hlim).add
            (tendsto_const_div_sqrt_mul hd1 √2)
      simpa [ub, add_zero] using hmain.add herr
    have hub_lt : dualPiecewise d (√(α * ((d : ℝ) * ση)) - 1) < asymptoticDualLimit d α + ε :=
      (monotone_dualPiecewise d (sub_le_sub_right
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdση_le hα)) 1)).trans_lt
        (hη_lt.trans (by linarith))
    filter_upwards [hub_lim.eventually (Iio_mem_nhds hub_lt),
      eventually_ge_atTop 1, hm] with δ hδ_lim hδ1 hm1
    let μG := TauCeti.Probability.stdGaussianMatrix (m δ) d
    let μH := TauCeti.Probability.stdGaussianMatrix δ d
    let w : ℝ := √((m δ : ℝ) * ση) - √(δ : ℝ)
    let c0 : ℝ := (1 / √(d * δ : ℝ)) * (if 0 ≤ w then √(d : ℝ) * w else w)
    have hc0_eq : c0 = dualPiecewise d (√(((m δ : ℝ) / (d * δ : ℝ)) * ((d : ℝ) * ση)) - 1) := by
      have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ1
      have hsd_ne : √(δ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hδ_pos).ne'
      have hw_div : w / √(δ : ℝ) = √(((m δ : ℝ) / (d * δ : ℝ)) * ((d : ℝ) * ση)) - 1 := by
        rw [sub_div, div_self hsd_ne, ← Real.sqrt_div (mul_nonneg (Nat.cast_nonneg _) hση_nn)]
        congr 2; field_simp
      rw [dualPiecewise_eq_ite, ← hw_div]
      dsimp only [c0]; rw [Real.sqrt_mul (Nat.cast_nonneg d)]
      by_cases hw : 0 ≤ w
      · have hw' : 0 ≤ w / √(δ : ℝ) := div_nonneg hw (Real.sqrt_nonneg _)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h, ite_eq_left_iff.mpr fun h ↦ absurd hw' h]
        field_simp
      · have hw' : ¬ 0 ≤ w / √(δ : ℝ) := fun h ↦ hw (by
          have := mul_nonneg h (Real.sqrt_nonneg (δ : ℝ))
          rwa [div_mul_cancel₀ _ hsd_ne] at this)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw, ite_eq_right_iff.mpr fun h ↦ absurd h hw']
        field_simp
    have hpt (p : Matrix (Fin (m δ)) (Fin d) ℝ × Matrix (Fin δ) (Fin d) ℝ) :
        randomDual d δ (m δ) p.1 p.2 ≤ c0 + (1 / √(d * δ : ℝ)) * ∑ j : Fin d,
          (|√(∑ i : Fin (m δ), fη j (p.1 i)) - √((m δ : ℝ) * ση)| +
            |‖WithLp.toLp 2 fun u : Fin δ ↦ p.2 u j‖ - √(δ : ℝ)|) := by
      let Qη : FeasibleQ (m δ) d := ⟨Matrix.of fun i j ↦ optRowQ η (p.1 i) j,
        signDiscrepancy_eq_zero_iff.mpr fun i ↦ sign_sum_sign_optRowQ hd1 hη_pos (p.1 i)⟩
      rw [randomDual_eq_inf_columnResidual hd1 hδ1 hm1]
      have h1 : (⨅ Q : FeasibleQ (m δ) d,
          innerResidualVal hd1 (dualColumnResidual p.1 Q.1 p.2)) ≤
          innerResidualVal hd1 (dualColumnResidual p.1 Qη.1 p.2) :=
        ciInf_le (bddBelow_innerResidualVal hd1 p.1 p.2) Qη
      have h2 := innerResidualVal_le_shift hd1 (dualColumnResidual p.1 Qη.1 p.2) w
      have h3 : ∑ j : Fin d, |dualColumnResidual p.1 Qη.1 p.2 j - w| ≤
          ∑ j : Fin d, (|√(∑ i : Fin (m δ), fη j (p.1 i)) - √((m δ : ℝ) * ση)| +
            |‖WithLp.toLp 2 fun u : Fin δ ↦ p.2 u j‖ - √(δ : ℝ)|) :=
        Finset.sum_le_sum fun j _ ↦ by
          have hcol_eq : ‖WithLp.toLp 2 fun i : Fin (m δ) ↦ (p.1 - Qη.1) i j‖ =
              √(∑ i : Fin (m δ), fη j (p.1 i)) := by
            rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
            simp [Qη, fη, Real.norm_eq_abs, sq_abs]
          rw [dualColumnResidual_apply, hcol_eq,
            show (√(∑ i : Fin (m δ), fη j (p.1 i)) - ‖WithLp.toLp 2 fun u : Fin δ ↦ p.2 u j‖) - w =
              (√(∑ i : Fin (m δ), fη j (p.1 i)) - √((m δ : ℝ) * ση)) -
                (‖WithLp.toLp 2 fun u : Fin δ ↦ p.2 u j‖ - √(δ : ℝ)) by dsimp [w]; ring]
          exact abs_sub _ _
      change (1 / √(d * δ : ℝ)) * _ ≤ _
      have hmul := mul_le_mul_of_nonneg_left (h1.trans (h2.trans (add_le_add le_rfl h3)))
        (by positivity : (0 : ℝ) ≤ 1 / √(d * δ : ℝ))
      rwa [mul_add] at hmul
    have hintG_j (j : Fin d) : Integrable (fun G : Matrix (Fin (m δ)) (Fin d) ℝ ↦
        |√(∑ i : Fin (m δ), fη j (G i)) - √((m δ : ℝ) * ση)|) μG :=
      (((memLp_sqrt_row_sum (memLp_sq_sub_optRowQ hη_pos j) (fun _ ↦ sq_nonneg _)).sub
        (memLp_const _)).abs).integrable one_le_two
    have hint_j (j : Fin d) :
        Integrable (fun p : Matrix (Fin (m δ)) (Fin d) ℝ × Matrix (Fin δ) (Fin d) ℝ ↦
          |√(∑ i : Fin (m δ), fη j (p.1 i)) - √((m δ : ℝ) * ση)| +
            |‖WithLp.toLp 2 fun u : Fin δ ↦ p.2 u j‖ - √(δ : ℝ)|) (μG.prod μH) :=
      (measurePreserving_fst.integrable_comp_of_integrable (hintG_j j)).add
        (measurePreserving_snd.integrable_comp_of_integrable
          (integral_abs_colNorm_sub_sqrt_le δ d j).1)
    have hint_rhs_tail : Integrable
        (fun p : Matrix (Fin (m δ)) (Fin d) ℝ × Matrix (Fin δ) (Fin d) ℝ ↦
          (1 / √(d * δ : ℝ)) * ∑ j : Fin d,
            (|√(∑ i : Fin (m δ), fη j (p.1 i)) - √((m δ : ℝ) * ση)| +
              |‖WithLp.toLp 2 fun u : Fin δ ↦ p.2 u j‖ - √(δ : ℝ)|)) (μG.prod μH) :=
      (integrable_finset_sum_real Finset.univ fun j _ ↦ hint_j j).const_mul _
    have hint_rhs : Integrable (fun p : Matrix (Fin (m δ)) (Fin d) ℝ × Matrix (Fin δ) (Fin d) ℝ ↦
        c0 + (1 / √(d * δ : ℝ)) * ∑ j : Fin d,
          (|√(∑ i : Fin (m δ), fη j (p.1 i)) - √((m δ : ℝ) * ση)| +
            |‖WithLp.toLp 2 fun u : Fin δ ↦ p.2 u j‖ - √(δ : ℝ)|)) (μG.prod μH) :=
      (integrable_const c0).add hint_rhs_tail
    have hmono := integral_mono (integrable_randomDual d δ (m δ)) hint_rhs hpt
    rw [integral_add (integrable_const c0) hint_rhs_tail, integral_const, integral_const_mul,
      integral_finset_sum_real Finset.univ fun j _ ↦ hint_j j] at hmono
    simp only [probReal_univ, one_smul] at hmono
    have hsum_le : (1 / √(d * δ : ℝ)) * ∑ j : Fin d,
        ∫ p, (|√(∑ i : Fin (m δ), fη j (p.1 i)) - √((m δ : ℝ) * ση)| +
          |‖WithLp.toLp 2 fun u : Fin δ ↦ p.2 u j‖ - √(δ : ℝ)|) ∂(μG.prod μH) ≤
        ∑ j : Fin d, (√(√((m δ : ℝ) * Vη j)) / √(d * δ : ℝ) + √2 / √(d * δ : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hG_p : Integrable (fun p : Matrix (Fin (m δ)) (Fin d) ℝ × Matrix (Fin δ) (Fin d) ℝ ↦
          |√(∑ i : Fin (m δ), fη j (p.1 i)) - √((m δ : ℝ) * ση)|) (μG.prod μH) :=
        measurePreserving_fst.integrable_comp_of_integrable (hintG_j j)
      have hH_p : Integrable (fun p : Matrix (Fin (m δ)) (Fin d) ℝ × Matrix (Fin δ) (Fin d) ℝ ↦
          |‖WithLp.toLp 2 fun u : Fin δ ↦ p.2 u j‖ - √(δ : ℝ)|) (μG.prod μH) :=
        measurePreserving_snd.integrable_comp_of_integrable
          (integral_abs_colNorm_sub_sqrt_le δ d j).1
      rw [integral_add hG_p hH_p,
        mp_integral_comp measurePreserving_fst (hintG_j j).aestronglyMeasurable,
        mp_integral_comp measurePreserving_snd
          (integral_abs_colNorm_sub_sqrt_le δ d j).1.aestronglyMeasurable]
      have hG_le := integral_abs_sqrt_row_sum_sub_le (m := m δ)
        (memLp_sq_sub_optRowQ hη_pos j) (fun _ ↦ sq_nonneg _)
      dsimp only at hG_le; rw [hση_eq j] at hG_le
      rw [one_div, inv_mul_eq_div, add_div]
      exact add_le_add (div_le_div_of_nonneg_right hG_le (Real.sqrt_nonneg _))
        (div_le_div_of_nonneg_right (integral_abs_colNorm_sub_sqrt_le δ d j).2 (Real.sqrt_nonneg _))
    exact (hmono.trans (hc0_eq ▸ add_le_add le_rfl hsum_le)).trans_lt hδ_lim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlow_ev.and hup_ev)
  exact ⟨N, fun δ hδ ↦ by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [(hN δ hδ).1], by linarith [(hN δ hδ).2]⟩⟩

/-- Exact asymptotic limit of `𝔼[randomDual d δ (m δ)]` for every odd `d` and strictly positive
ratio `0 < α` (which automatically forces `1 ≤ m δ` eventually). -/
theorem tendsto_integral_randomDual_of_pos {d : ℕ} (hd : Odd d) {m : ℕ → ℕ} {α : ℝ}
    (hα : 0 < α)
    (hlim : Tendsto (fun δ : ℕ ↦ (m δ : ℝ) / (d * δ : ℝ)) atTop (𝓝 α)) :
    Tendsto (fun δ : ℕ ↦ ∫ p, randomDual d δ (m δ) p.1 p.2
      ∂((TauCeti.Probability.stdGaussianMatrix (m δ) d).prod
        (TauCeti.Probability.stdGaussianMatrix δ d)))
      atTop (𝓝 (asymptoticDualLimit d α)) := by
  have hd1 : 1 ≤ d := by obtain ⟨k, rfl⟩ := hd; omega
  have hm : ∀ᶠ δ : ℕ in atTop, 1 ≤ m δ := by
    filter_upwards [hlim.eventually (Ioi_mem_nhds hα), eventually_ge_atTop 1] with δ hδ_pos hδ1
    have hdd_pos : (0 : ℝ) < (d * δ : ℝ) := by exact_mod_cast Nat.mul_pos hd1 hδ1
    have hm_pos : (0 : ℝ) < (m δ : ℝ) := by
      by_contra hle; push Not at hle
      exact not_le_of_gt hδ_pos (div_nonpos_of_nonpos_of_nonneg hle hdd_pos.le)
    exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hm_pos
  exact tendsto_integral_randomDual hd hα.le hm hlim

/-- Supercritical/critical asymptotic expectation limit (`\label{eq:ta28}` and `\label{eq:ta33}`):
whenever `rdtCapacityUpperBound d ≤ α`, the expected random dual converges to
`√(α / rdtCapacityUpperBound d) - 1`. -/
theorem tendsto_integral_randomDual_of_ge {d : ℕ} (hd : Odd d) {m : ℕ → ℕ} {α : ℝ}
    (hα : rdtCapacityUpperBound d ≤ α)
    (hlim : Tendsto (fun δ : ℕ ↦ (m δ : ℝ) / (d * δ : ℝ)) atTop (𝓝 α)) :
    Tendsto (fun δ : ℕ ↦ ∫ p, randomDual d δ (m δ) p.1 p.2
      ∂((TauCeti.Probability.stdGaussianMatrix (m δ) d).prod
        (TauCeti.Probability.stdGaussianMatrix δ d)))
      atTop (𝓝 (√(α / rdtCapacityUpperBound d) - 1)) := by
  simpa only [asymptoticDualLimit_of_ge hα] using
    tendsto_integral_randomDual_of_pos hd (lt_of_lt_of_le (rdtCapacityUpperBound_pos hd) hα) hlim

/-- Three-neuron specialization (`d = 3`) of `tendsto_integral_randomDual_of_ge` matching
`\label{eq:ta28}` verbatim in terms of `rdtCapacityUpperBoundThree`. -/
theorem tendsto_integral_randomDual_three_of_ge {m : ℕ → ℕ} {α : ℝ}
    (hα : rdtCapacityUpperBoundThree ≤ α)
    (hlim : Tendsto (fun δ : ℕ ↦ (m δ : ℝ) / (3 * δ : ℝ)) atTop (𝓝 α)) :
    Tendsto (fun δ : ℕ ↦ ∫ p, randomDual 3 δ (m δ) p.1 p.2
      ∂((TauCeti.Probability.stdGaussianMatrix (m δ) 3).prod
        (TauCeti.Probability.stdGaussianMatrix δ 3)))
      atTop (𝓝 (√(α / rdtCapacityUpperBoundThree) - 1)) := by
  rw [← rdtCapacityUpperBound_three_eq] at hα ⊢
  exact tendsto_integral_randomDual_of_ge (by decide : Odd 3) hα
    (by simpa only [Nat.cast_ofNat] using hlim)

/-- Subcritical genuine-carrier counterexample refuting the unqualified `\label{eq:ta28}` formula
below the threshold: for `d = 3` and `m δ = 3 * δ` (`α = 1 < rdtCapacityUpperBoundThree`),
`𝔼[randomDual 3 δ (3 * δ)]` converges to `(√(1 / rdtCapacityUpperBoundThree) - 1) / √3`,
which is strictly distinct from `√(1 / rdtCapacityUpperBoundThree) - 1`. -/
theorem tendsto_integral_randomDual_three_alpha_one_ne_ta28 :
    Tendsto (fun δ : ℕ ↦ ((3 * δ : ℕ) : ℝ) / (3 * δ : ℝ)) atTop (𝓝 (1 : ℝ)) ∧
    Tendsto (fun δ : ℕ ↦ ∫ p, randomDual 3 δ (3 * δ) p.1 p.2
      ∂((TauCeti.Probability.stdGaussianMatrix (3 * δ) 3).prod
        (TauCeti.Probability.stdGaussianMatrix δ 3)))
      atTop (𝓝 ((√(1 / rdtCapacityUpperBoundThree) - 1) / √(3 : ℝ))) ∧
    (√(1 / rdtCapacityUpperBoundThree) - 1) / √(3 : ℝ) ≠
      √(1 / rdtCapacityUpperBoundThree) - 1 := by
  have hlim : Tendsto (fun δ : ℕ ↦ ((3 * δ : ℕ) : ℝ) / (3 * δ : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with δ hδ
    have hne : (3 * (δ : ℝ)) ≠ 0 := by positivity
    push_cast; exact (div_self hne).symm
  have hlt : (1 : ℝ) < rdtCapacityUpperBound 3 :=
    rdtCapacityUpperBound_three_eq ▸ one_lt_rdtCapacityUpperBoundThree
  have htend : Tendsto (fun δ : ℕ ↦ ∫ p, randomDual 3 δ (3 * δ) p.1 p.2
      ∂((TauCeti.Probability.stdGaussianMatrix (3 * δ) 3).prod
        (TauCeti.Probability.stdGaussianMatrix δ 3)))
      atTop (𝓝 ((√(1 / rdtCapacityUpperBoundThree) - 1) / √(3 : ℝ))) := by
    have h := tendsto_integral_randomDual_of_pos (d := 3) (by decide : Odd 3) zero_lt_one
      (by simpa only [Nat.cast_ofNat] using hlim)
    rwa [asymptoticDualLimit_of_lt hlt, rdtCapacityUpperBound_three_eq] at h
  have hne : (√(1 / rdtCapacityUpperBoundThree) - 1) / √(3 : ℝ) ≠
      √(1 / rdtCapacityUpperBoundThree) - 1 := by
    have hc_gt := one_lt_rdtCapacityUpperBoundThree
    have hdiv_lt : 1 / rdtCapacityUpperBoundThree < 1 :=
      (div_lt_one (zero_lt_one.trans hc_gt)).mpr hc_gt
    have hsqrt_lt : √(1 / rdtCapacityUpperBoundThree) < 1 :=
      (Real.sqrt_lt_sqrt (by positivity) hdiv_lt).trans_eq Real.sqrt_one
    have hsqrt3_gt : (1 : ℝ) < √(3 : ℝ) :=
      Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one (by norm_num))
    intro heq
    have hmul := (div_eq_iff (zero_lt_one.trans hsqrt3_gt).ne').mp heq
    nlinarith
  exact ⟨hlim, htend, hne⟩

end Papers.arxiv_2312_08244
