module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zishun Liu, Yongxin Chen, "Data-Driven
   Adversarial Online Control for Unknown Linear Systems", arXiv:2308.08138 (v1),
   https://arxiv.org/abs/2308.08138. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08138.TrajectoryEstimation

import Mathlib.Analysis.Normed.Ring.Units

/-!
# Hankel Predictor Perturbation and Closed-Loop Stability Radius

This module formalizes the Hankel linear predictor perturbation analysis and closed-loop
stability radius condition of Section 4.2 of Liu and Chen (`arXiv:2308.08138v1`):

1. **Predictor block extraction and norm bounds (`paper.tex:463-471`)**:
   `hankelPredictorInputBlock`, `hankelPredictorStateBlock`, submatrix column-selection
   operator norm bounds `hankelPredictorInputBlock_sub_norm_le` and
   `hankelPredictorStateBlock_sub_norm_le`, and the exact state block identity
   `hankelPredictorStateBlock_eq_pow` ($H_2 = A^{L - 1}$).
2. **Perturbation bound (Lemma 5, `\label{lemma: H-hatH}`)**:
   `hankelPredictorConstant` and `hankelPredictor_sub_norm_le` bounding
   $\|\hat{H} - H\| \le C_H(h, \|P^{-1}\|)\,\delta_d$ and $\|\hat{P}^{-1}\|$.
3. **Closed-loop stability radius (`paper.tex:486-499`, Remark 1)**:
   `closed_loop_stability_radius` showing $\|\hat{H}_2\| \le \varrho^{L - 1}$ with
   $\varrho = ((1 + \rho^{L - 1}) / 2)^{1 / (L - 1)} \in (0, 1)$.

All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2308_08138

open Filter Matrix Optimization Real
open scoped Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. Hankel Predictor Blocks and Submatrix Norm Bounds -/

section HankelPredictorPerturbation

/-- Input block $H_1 \in \mathbb{R}^{n \times m(L - 1)}$ of the minimum-norm Hankel linear
predictor $H = [H_1 \mid H_0 \mid H_2]$. -/
noncomputable def hankelPredictorInputBlock {m n : ℕ} (L N : ℕ) (hL : 0 < L)
    (u : ℕ → Fin m → ℝ) (x : ℕ → Fin n → ℝ) :
    Matrix (Fin n) (Fin (L - 1) × Fin m) ℝ :=
  Matrix.of fun r p ↦
    hankelPredictor L N hL u x r (Sum.inl (⟨p.1.1, Nat.lt_of_lt_of_le p.1.2 (Nat.sub_le L 1)⟩, p.2))

/-- Initial-state block $H_2 \in \mathbb{R}^{n \times n}$ of the minimum-norm Hankel linear
predictor $H = [H_1 \mid H_0 \mid H_2]$. -/
noncomputable def hankelPredictorStateBlock {m n : ℕ} (L N : ℕ) (hL : 0 < L)
    (u : ℕ → Fin m → ℝ) (x : ℕ → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c ↦ hankelPredictor L N hL u x r (Sum.inr c)

@[simp]
lemma hankelPredictorStateBlock_apply {m n : ℕ} (L N : ℕ) (hL : 0 < L)
    (u : ℕ → Fin m → ℝ) (x : ℕ → Fin n → ℝ) (r c : Fin n) :
    hankelPredictorStateBlock L N hL u x r c = hankelPredictor L N hL u x r (Sum.inr c) := rfl

private lemma opNorm_submatrix_cols_le {r c c' : Type*} [Fintype r] [Fintype c] [Fintype c']
    [DecidableEq c] [DecidableEq c'] (M : Matrix r c ℝ) (f : c' → c) (hf : Function.Injective f) :
    ‖Matrix.of fun i j ↦ M i (f j)‖ ≤ ‖M‖ := by
  classical
  let M' : Matrix r c' ℝ := Matrix.of fun i j ↦ M i (f j)
  refine l2_opNorm_le_of_sq_mulVec_le M' (norm_nonneg M) fun v ↦ ?_
  let vExt : EuclideanSpace ℝ c := WithLp.toLp 2 fun k ↦
    if h : ∃ j : c', f j = k then v.ofLp h.choose else 0
  have hmul : (toEuclideanLin M') v = (toEuclideanLin M) vExt := by
    ext i
    simp only [toEuclideanLin_ofLp_eq_mulVec, Matrix.mulVec, dotProduct, M', Matrix.of_apply,
      vExt, mul_dite, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ hf h)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hex : ∃ j', f j' = f j := ⟨j, rfl⟩
      simp only [hex, ↓reduceDIte, hf hex.choose_spec]
    · intro k _ hk
      have hnex : ¬ ∃ j, f j = k := by
        rintro ⟨j, rfl⟩
        exact hk (Finset.mem_image_of_mem f (Finset.mem_univ j))
      simp only [hnex, ↓reduceDIte]
  have hvNorm : ‖vExt‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, vExt]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ hf h)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hex : ∃ j', f j' = f j := ⟨j, rfl⟩
      simp only [hex, ↓reduceDIte, hf hex.choose_spec]
    · intro k _ hk
      have hnex : ¬ ∃ j, f j = k := by
        rintro ⟨j, rfl⟩
        exact hk (Finset.mem_image_of_mem f (Finset.mem_univ j))
      simp only [hnex, ↓reduceDIte]
      norm_num
  rw [hmul]
  have hsq : ‖(toEuclideanLin M) vExt‖ ^ 2 ≤ (‖M‖ * ‖vExt‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (M.l2_opNorm_mulVec vExt) 2
  calc ‖(toEuclideanLin M) vExt‖ ^ 2
      ≤ (‖M‖ * ‖vExt‖) ^ 2 := hsq
    _ = ‖M‖ ^ 2 * ‖vExt‖ ^ 2 := by ring
    _ = ‖M‖ ^ 2 * ‖v‖ ^ 2 := by rw [hvNorm]
    _ = (‖M‖ * ‖v‖) ^ 2 := by ring

/-- Column-submatrix operator norm bound for the input block $H_1$. -/
lemma hankelPredictorInputBlock_sub_norm_le {m n : ℕ} (L N : ℕ) (hL : 0 < L)
    (uData : ℕ → Fin m → ℝ) (xHatData xData : ℕ → Fin n → ℝ) :
    ‖hankelPredictorInputBlock L N hL uData xHatData -
        hankelPredictorInputBlock L N hL uData xData‖ ≤
      ‖hankelPredictor L N hL uData xHatData - hankelPredictor L N hL uData xData‖ := by
  let emb : Fin (L - 1) × Fin m → Fin L × Fin m ⊕ Fin n :=
    fun p ↦ Sum.inl ((⟨p.1.1, Nat.lt_of_lt_of_le p.1.2 (Nat.sub_le L 1)⟩ : Fin L), p.2)
  have hembInj : Function.Injective emb := by
    intro p₁ p₂ h
    rcases Prod.mk.inj (Sum.inl.inj h) with ⟨h1, h2⟩
    exact Prod.ext (Fin.ext (congr_arg (Fin.val : Fin L → ℕ) h1)) h2
  have hEq : hankelPredictorInputBlock L N hL uData xHatData -
      hankelPredictorInputBlock L N hL uData xData =
      Matrix.of fun r p ↦
        (hankelPredictor L N hL uData xHatData - hankelPredictor L N hL uData xData) r (emb p) := by
    ext r p; rfl
  rw [hEq]
  exact opNorm_submatrix_cols_le _ emb hembInj

/-- Column-submatrix operator norm bound for the initial-state block $H_2$. -/
lemma hankelPredictorStateBlock_sub_norm_le {m n : ℕ} (L N : ℕ) (hL : 0 < L)
    (uData : ℕ → Fin m → ℝ) (xHatData xData : ℕ → Fin n → ℝ) :
    ‖hankelPredictorStateBlock L N hL uData xHatData -
        hankelPredictorStateBlock L N hL uData xData‖ ≤
      ‖hankelPredictor L N hL uData xHatData - hankelPredictor L N hL uData xData‖ := by
  have hEq : hankelPredictorStateBlock L N hL uData xHatData -
      hankelPredictorStateBlock L N hL uData xData =
      Matrix.of fun r c ↦
        (hankelPredictor L N hL uData xHatData - hankelPredictor L N hL uData xData)
          r (Sum.inr c) := by
    ext r c; rfl
  rw [hEq]
  exact opNorm_submatrix_cols_le _ Sum.inr Sum.inr_injective

/-- Exact identity $H_2 = A^{L - 1}$ (`paper.tex:495`) whenever $(u^d, x^d)$ is a clean LTI
trajectory on horizon $N$ and $H_{ux} H_{ux}^\top$ is invertible. -/
theorem hankelPredictorStateBlock_eq_pow {n m L N : ℕ} {lti : LTIMatrices n m}
    (hL : 0 < L) (hLN : L ≤ N) {uData : ℕ → Fin m → ℝ} {xData : ℕ → Fin n → ℝ}
    (hclean : IsCleanLTITrajectory lti.A lti.B N uData xData)
    (hP : IsUnit ((hankelStackedUI L N hL uData xData) * (hankelStackedUI L N hL uData xData)ᵀ)) :
    hankelPredictorStateBlock L N hL uData xData = lti.A ^ (L - 1) := by
  ext r c
  let v : Fin n → ℝ := Pi.single c 1
  let H_ux := hankelStackedUI L N hL uData xData
  let P := H_ux * H_uxᵀ
  let α : Fin (N - L + 1) → ℝ := (H_uxᵀ * P⁻¹) *ᵥ Sum.elim (0 : Fin L × Fin m → ℝ) v
  have hHuxα : H_ux *ᵥ α = Sum.elim (0 : Fin L × Fin m → ℝ) v := by
    have hPinv : P * P⁻¹ = 1 :=
      Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP)
    calc H_ux *ᵥ α = (H_ux * (H_uxᵀ * P⁻¹)) *ᵥ Sum.elim (0 : Fin L × Fin m → ℝ) v := by
          simp [α, mulVec_mulVec]
      _ = ((H_ux * H_uxᵀ) * P⁻¹) *ᵥ Sum.elim (0 : Fin L × Fin m → ℝ) v := by rw [Matrix.mul_assoc]
      _ = (P * P⁻¹) *ᵥ Sum.elim (0 : Fin L × Fin m → ℝ) v := rfl
      _ = Sum.elim (0 : Fin L × Fin m → ℝ) v := by rw [hPinv, Matrix.one_mulVec]
  have huα : ∀ (k : ℕ) (hk : k < L),
      (Matrix.blockHankelRow L N uData ⟨k, hk⟩) *ᵥ α = 0 := by
    intro k hk; ext j
    have h := congr_fun hHuxα (Sum.inl (⟨k, hk⟩, j))
    simpa [H_ux, mulVec, dotProduct, blockHankelRow_apply] using h
  have hxα : ∀ (k : ℕ) (hk : k < L),
      (Matrix.blockHankelRow L N xData ⟨k, hk⟩) *ᵥ α = (lti.A ^ k) *ᵥ v := by
    intro k
    induction k with
    | zero =>
      intro hk; ext i
      rw [pow_zero, Matrix.one_mulVec]
      have h := congr_fun hHuxα (Sum.inr i)
      simpa [H_ux, hankelStackedUI_apply_inr, mulVec, dotProduct, blockHankelRow_apply] using h
    | succ k ih =>
      intro hk
      have hk' : k < L := Nat.lt_of_succ_lt hk
      ext i
      simp only [mulVec, dotProduct, blockHankelRow_apply]
      have hstep : ∀ j : Fin (N - L + 1),
          xData (j.1 + (k + 1)) i =
            (lti.A *ᵥ xData (j.1 + k) + lti.B *ᵥ uData (j.1 + k)) i := by
        intro j
        have hj := j.2
        rw [show j.1 + (k + 1) = j.1 + k + 1 by omega]
        exact congr_fun (hclean (j.1 + k) (by omega)) i
      simp_rw [hstep, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      have hA_term : ∑ j : Fin (N - L + 1), (lti.A *ᵥ xData (j.1 + k)) i * α j =
          (lti.A *ᵥ ((Matrix.blockHankelRow L N xData ⟨k, hk'⟩) *ᵥ α)) i := by
        simp only [mulVec, dotProduct, blockHankelRow_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
      have hB_term : ∑ j : Fin (N - L + 1), (lti.B *ᵥ uData (j.1 + k)) i * α j =
          (lti.B *ᵥ ((Matrix.blockHankelRow L N uData ⟨k, hk'⟩) *ᵥ α)) i := by
        simp only [mulVec, dotProduct, blockHankelRow_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hA_term, hB_term, ih hk', huα k hk', mulVec_zero]
      simp only [Pi.zero_apply, add_zero]
      change (lti.A *ᵥ ((lti.A ^ k) *ᵥ v)) i = ((lti.A ^ (k + 1)) *ᵥ v) i
      rw [Matrix.mulVec_mulVec, ← pow_succ']
  have hlast := congr_fun (hxα (L - 1) (Nat.sub_lt hL Nat.one_pos)) r
  have hcol : hankelPredictorStateBlock L N hL uData xData r c =
      ((Matrix.blockHankelRow L N xData ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩) *ᵥ α) r := by
    rw [hankelPredictorStateBlock_apply, hankelPredictor_def, Matrix.mul_assoc]
    simp only [Matrix.mul_apply, mulVec, dotProduct, α]
    refine Finset.sum_congr (M := ℝ) rfl fun j _ ↦ ?_
    rw [Fintype.sum_sum_type]
    simp [Pi.single_apply, v, H_ux, P, hankelStackedUI_apply_inl, hankelStackedUI_apply_inr,
      blockHankelRow_apply]
  rw [hcol, hlast]
  simp [v, mulVec_single]

/-- Explicit polynomial Lipschitz constant $C_H(h, \|P^{-1}\|) =
(2h + 1)\|P^{-1}\|(1 + (2h^2 + 2h + 1)\|P^{-1}\|)$ for the Hankel linear predictor perturbation
(`paper.tex:465-470`, `proof.tex:225-235`). -/
noncomputable def hankelPredictorConstant (h σ_min_inv : ℝ) : ℝ :=
  (2 * h + 1) * σ_min_inv * (1 + (2 * h ^ 2 + 2 * h + 1) * σ_min_inv)

/-- Definitional formula for `hankelPredictorConstant`. -/
theorem hankelPredictorConstant_def (h σ_min_inv : ℝ) :
    hankelPredictorConstant h σ_min_inv =
      (2 * h + 1) * σ_min_inv * (1 + (2 * h ^ 2 + 2 * h + 1) * σ_min_inv) := rfl

private lemma sum_abs_mul_le_norm_mul_sqrt {d : Type*} [Fintype d]
    (v : EuclideanSpace ℝ d) (w : d → ℝ) (hw : ∀ i : d, 0 ≤ w i) :
    ∑ i : d, |v.ofLp i| * w i ≤ ‖v‖ * Real.sqrt (∑ i : d, (w i) ^ 2) := by
  have habsEq : ∑ i : d, |v.ofLp i| * w i = |∑ i : d, |v.ofLp i| * w i| :=
    (abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (hw i))).symm
  rw [habsEq]
  have hnormAbs : ‖(WithLp.toLp 2 fun i : d ↦ |v.ofLp i|)‖ = ‖v‖ := by
    have h1 := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 fun i : d ↦ |v.ofLp i|)
    have h2 := EuclideanSpace.norm_sq_eq v
    simp only [Real.norm_eq_abs, sq_abs] at h1 h2
    nlinarith [norm_nonneg (WithLp.toLp 2 fun i : d ↦ |v.ofLp i|), norm_nonneg v]
  have hCS := abs_real_inner_le_norm (WithLp.toLp 2 fun i : d ↦ |v.ofLp i|) (WithLp.toLp 2 w)
  have hInner : inner ℝ (WithLp.toLp 2 fun i : d ↦ |v.ofLp i|) (WithLp.toLp 2 w) =
      ∑ i : d, |v.ofLp i| * w i := by
    simp [PiLp.inner_apply, mul_comm]
  have hNormW : ‖WithLp.toLp 2 w‖ = Real.sqrt (∑ i : d, (w i) ^ 2) := by
    have hSq := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 w)
    simp only [Real.norm_eq_abs, sq_abs] at hSq
    have hSqrtSq : (Real.sqrt (∑ i : d, (w i) ^ 2)) ^ 2 = ∑ i : d, (w i) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    nlinarith [norm_nonneg (WithLp.toLp 2 w), Real.sqrt_nonneg (∑ i : d, (w i) ^ 2)]
  rw [hInner, hnormAbs, hNormW] at hCS
  exact hCS

private lemma l2_opNorm_le_sqrt_sum_sq {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (M : Matrix r c ℝ) :
    ‖M‖ ≤ Real.sqrt (∑ i : r, ∑ j : c, (M i j) ^ 2) := by
  refine l2_opNorm_le_of_sq_mulVec_le M (Real.sqrt_nonneg _) fun v ↦ ?_
  have hsumNN : 0 ≤ ∑ i : r, ∑ j : c, (M i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hsumNN]
  conv_rhs => rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcoord : ((toEuclideanLin M) v).ofLp i = ∑ j : c, v.ofLp j * M i j := by
    rw [toEuclideanLin_ofLp_eq_mulVec, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hCS : |∑ j : c, v.ofLp j * M i j| ≤ ‖v‖ * Real.sqrt (∑ j : c, (M i j) ^ 2) := by
    calc |∑ j : c, v.ofLp j * M i j| ≤ ∑ j : c, |v.ofLp j * M i j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : c, |v.ofLp j| * |M i j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ‖v‖ * Real.sqrt (∑ j : c, |M i j| ^ 2) :=
          sum_abs_mul_le_norm_mul_sqrt v (fun j ↦ |M i j|) (fun _ ↦ abs_nonneg _)
      _ = ‖v‖ * Real.sqrt (∑ j : c, (M i j) ^ 2) := by simp [sq_abs]
  rw [← hcoord] at hCS
  calc ‖((toEuclideanLin M) v).ofLp i‖ ^ 2 = |((toEuclideanLin M) v).ofLp i| ^ 2 := by simp
    _ ≤ (‖v‖ * Real.sqrt (∑ j : c, (M i j) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hCS 2
    _ = (∑ j : c, (M i j) ^ 2) * ‖v‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_comm]

private lemma l2_opNorm_le_sqrt_cols_mul {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (M : Matrix r c ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hcol : ∀ j : c, ∑ i : r, (M i j) ^ 2 ≤ B ^ 2) :
    ‖M‖ ≤ Real.sqrt (Fintype.card c) * B := by
  have hsum : ∑ i : r, ∑ j : c, (M i j) ^ 2 ≤ (Fintype.card c : ℝ) * B ^ 2 := by
    rw [Finset.sum_comm]
    calc ∑ j : c, ∑ i : r, (M i j) ^ 2 ≤ ∑ _j : c, B ^ 2 := Finset.sum_le_sum fun j _ ↦ hcol j
      _ = (Fintype.card c : ℝ) * B ^ 2 := by simp
  calc ‖M‖ ≤ Real.sqrt (∑ i : r, ∑ j : c, (M i j) ^ 2) := l2_opNorm_le_sqrt_sum_sq M
    _ ≤ Real.sqrt ((Fintype.card c : ℝ) * B ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (Fintype.card c) * Real.sqrt (B ^ 2) := Real.sqrt_mul (Nat.cast_nonneg _) _
    _ = Real.sqrt (Fintype.card c) * B := by rw [Real.sqrt_sq hB]

private lemma blockHankelRow_sub_frob_sq_le {n L N : ℕ} (hLN : L ≤ N)
    (xHatData xData : ℕ → Fin n → ℝ) (k : Fin L) :
    ∑ r : Fin n, ∑ j : Fin (N - L + 1),
        (Matrix.blockHankelRow L N xHatData k r j - Matrix.blockHankelRow L N xData k r j) ^ 2 ≤
      euclideanVecNorm (stackTraj N xHatData - stackTraj N xData) ^ 2 := by
  rw [← Fintype.sum_prod_type
    (f := fun p : Fin n × Fin (N - L + 1) ↦
      (Matrix.blockHankelRow L N xHatData k p.1 p.2 -
        Matrix.blockHankelRow L N xData k p.1 p.2) ^ 2)]
  have hδSq : euclideanVecNorm (stackTraj N xHatData - stackTraj N xData) ^ 2 =
      ∑ idx : Fin (N * n), (stackTraj N xHatData idx - stackTraj N xData idx) ^ 2 := by
    rw [euclideanVecNorm_def, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [hδSq]
  refine Finset.sum_le_sum_of_injOn
    (fun p : Fin n × Fin (N - L + 1) ↦
      finProdFinEquiv ((⟨p.2.1 + k.1, by omega⟩ : Fin N), p.1))
    (fun p₁ _ p₂ _ heq ↦ by
      rcases Prod.mk.inj (finProdFinEquiv.injective heq) with ⟨h1, h2⟩
      have hval : p₁.2.1 + k.1 = p₂.2.1 + k.1 := congr_arg Fin.val h1
      exact Prod.ext h2 (Fin.ext (by omega)))
    (Finset.subset_univ _)
    (fun p _ ↦ le_of_eq (by
      simp only [stackTraj_apply, Equiv.symm_apply_apply]
      rfl))
    (fun _ _ _ ↦ sq_nonneg _)

lemma blockHankelRow_sub_opNorm_le {n L N : ℕ} (hLN : L ≤ N)
    (xHatData xData : ℕ → Fin n → ℝ) (k : Fin L) :
    ‖Matrix.blockHankelRow L N xHatData k - Matrix.blockHankelRow L N xData k‖ ≤
      euclideanVecNorm (stackTraj N xHatData - stackTraj N xData) := by
  calc _ ≤ Real.sqrt (∑ r : Fin n, ∑ j : Fin (N - L + 1),
            (Matrix.blockHankelRow L N xHatData k r j -
              Matrix.blockHankelRow L N xData k r j) ^ 2) :=
          l2_opNorm_le_sqrt_sum_sq _
    _ ≤ Real.sqrt (euclideanVecNorm (stackTraj N xHatData - stackTraj N xData) ^ 2) :=
          Real.sqrt_le_sqrt (blockHankelRow_sub_frob_sq_le hLN xHatData xData k)
    _ = euclideanVecNorm (stackTraj N xHatData - stackTraj N xData) :=
          Real.sqrt_sq (euclideanVecNorm_nonneg _)

/-- Operator norm bound $\|H_{ux}(\hat{x}^d) - H_{ux}(x^d)\| \le \|\hat{x}^d - x^d\|_2$. -/
lemma hankelStackedUI_sub_opNorm_le {m n L N : ℕ} (hL : 0 < L) (hLN : L ≤ N)
    (uData : ℕ → Fin m → ℝ) (xHatData xData : ℕ → Fin n → ℝ) :
    ‖hankelStackedUI L N hL uData xHatData - hankelStackedUI L N hL uData xData‖ ≤
      euclideanVecNorm (stackTraj N xHatData - stackTraj N xData) := by
  have hsum : ∑ idx : Fin L × Fin m ⊕ Fin n, ∑ j : Fin (N - L + 1),
      ((hankelStackedUI L N hL uData xHatData - hankelStackedUI L N hL uData xData) idx j) ^ 2 ≤
      euclideanVecNorm (stackTraj N xHatData - stackTraj N xData) ^ 2 := by
    rw [Fintype.sum_sum_type]
    have h0 : ∑ p : Fin L × Fin m, ∑ j : Fin (N - L + 1),
        ((hankelStackedUI L N hL uData xHatData -
          hankelStackedUI L N hL uData xData) (Sum.inl p) j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        simp [Matrix.sub_apply, hankelStackedUI_apply_inl]
    rw [h0, zero_add]
    exact blockHankelRow_sub_frob_sq_le hLN xHatData xData ⟨0, hL⟩
  calc _ ≤ Real.sqrt (∑ idx : Fin L × Fin m ⊕ Fin n, ∑ j : Fin (N - L + 1),
            ((hankelStackedUI L N hL uData xHatData -
              hankelStackedUI L N hL uData xData) idx j) ^ 2) :=
          l2_opNorm_le_sqrt_sum_sq _
    _ ≤ Real.sqrt (euclideanVecNorm (stackTraj N xHatData - stackTraj N xData) ^ 2) :=
          Real.sqrt_le_sqrt hsum
    _ = euclideanVecNorm (stackTraj N xHatData - stackTraj N xData) :=
          Real.sqrt_sq (euclideanVecNorm_nonneg _)

/-- Upper bounds $\|H_{ux}\| \le N + \frac{N\|B\|}{1 - \rho}$ and
$\|H_L(x^d)[L,:]\| \le N + \frac{N\|B\|}{1 - \rho}$ (`proof.tex:207-215`). -/
lemma hankelStackedUI_opNorm_le {n m L N : ℕ} {lti : LTIMatrices n m} {ρ : ℝ}
    (hA : ExpStable lti.A 1 ρ) (hL : 0 < L) (hLN : L ≤ N)
    {uData : ℕ → Fin m → ℝ} {xData : ℕ → Fin n → ℝ}
    (huData : ∑ t : Fin N, euclideanVecNorm (uData t.1) ^ 2 ≤ 1)
    (hxData0 : xData 0 = 0)
    (hxDataClean : IsCleanLTITrajectory lti.A lti.B N uData xData) :
    ‖hankelStackedUI L N hL uData xData‖ ≤ (N : ℝ) + (N : ℝ) * ‖lti.B‖ / (1 - ρ) ∧
      ‖Matrix.blockHankelRow L N xData ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩‖ ≤
        (N : ℝ) + (N : ℝ) * ‖lti.B‖ / (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hA.rho_lt_one
  have huVecLe : ∀ t : ℕ, t < N → euclideanVecNorm (uData t) ≤ 1 := by
    intro t ht
    have hsq : euclideanVecNorm (uData t) ^ 2 ≤ 1 :=
      (Finset.single_le_sum (f := fun s : Fin N ↦ euclideanVecNorm (uData s.1) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨t, ht⟩ : Fin N))).trans huData
    nlinarith [euclideanVecNorm_nonneg (uData t)]
  have hxVecLe : ∀ t : ℕ, t < N → euclideanVecNorm (xData t) ≤ ‖lti.B‖ / (1 - ρ) := by
    intro t ht
    rw [hxDataClean.eq_controlTrajectory ht, hxData0, controlTrajectory_eq_pow_add_sum,
      mulVec_zero, zero_add]
    have hgeom : ∑ s ∈ Finset.range t, ρ ^ (t - 1 - s) ≤ 1 / (1 - ρ) := by
      rw [Finset.sum_range_reflect (fun j ↦ ρ ^ j) t, geom_sum_eq (ne_of_lt hA.rho_lt_one),
        ← neg_div_neg_eq, neg_sub, neg_sub]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hA.rho_pos.le t]) h1ρ.le
    calc euclideanVecNorm (∑ s ∈ Finset.range t, (lti.A ^ (t - 1 - s) * lti.B) *ᵥ uData s)
        ≤ ∑ s ∈ Finset.range t, euclideanVecNorm ((lti.A ^ (t - 1 - s) * lti.B) *ᵥ uData s) :=
          euclideanVecNorm_sum_le _ _
      _ ≤ ∑ s ∈ Finset.range t, ρ ^ (t - 1 - s) * ‖lti.B‖ := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          have hsN : s < N := Nat.lt_trans (Finset.mem_range.mp hs) ht
          calc euclideanVecNorm ((lti.A ^ (t - 1 - s) * lti.B) *ᵥ uData s)
              ≤ ‖lti.A ^ (t - 1 - s) * lti.B‖ * euclideanVecNorm (uData s) :=
                euclideanVecNorm_mulVec_le _ _
            _ ≤ (ρ ^ (t - 1 - s) * ‖lti.B‖) * 1 :=
                mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans
                  (mul_le_mul_of_nonneg_right (hA.norm_pow_le_one (t - 1 - s)) (norm_nonneg _)))
                  (huVecLe s hsN) (euclideanVecNorm_nonneg _)
                  (mul_nonneg (pow_nonneg hA.rho_pos.le _) (norm_nonneg _))
            _ = ρ ^ (t - 1 - s) * ‖lti.B‖ := by rw [mul_one]
      _ = (∑ s ∈ Finset.range t, ρ ^ (t - 1 - s)) * ‖lti.B‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 / (1 - ρ)) * ‖lti.B‖ := mul_le_mul_of_nonneg_right hgeom (norm_nonneg _)
      _ = ‖lti.B‖ / (1 - ρ) := by ring
  have hSqrtLeN : Real.sqrt (Fintype.card (Fin (N - L + 1))) ≤ (N : ℝ) := by
    rw [Fintype.card_fin]
    have hNL : ((N - L + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show N - L + 1 ≤ N by omega)
    have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hN_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    calc Real.sqrt ((N - L + 1 : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hNL
      _ ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt hN_sq
      _ = (N : ℝ) := Real.sqrt_sq (Nat.cast_nonneg N)
  have hRowLe : ∀ k : Fin L,
      ‖Matrix.blockHankelRow L N xData k‖ ≤ (N : ℝ) * ‖lti.B‖ / (1 - ρ) := by
    intro k
    have hcol : ∀ j : Fin (N - L + 1),
        ∑ r : Fin n, (Matrix.blockHankelRow L N xData k r j) ^ 2 ≤ (‖lti.B‖ / (1 - ρ)) ^ 2 := by
      intro j
      have hsq : ∑ r : Fin n, (Matrix.blockHankelRow L N xData k r j) ^ 2 =
          euclideanVecNorm (xData (j.1 + k.1)) ^ 2 := by
        rw [euclideanVecNorm_def, EuclideanSpace.norm_sq_eq]
        simp [Matrix.blockHankelRow_apply, Real.norm_eq_abs, sq_abs]
      rw [hsq]
      exact pow_le_pow_left₀ (euclideanVecNorm_nonneg _) (hxVecLe (j.1 + k.1) (by omega)) 2
    calc ‖Matrix.blockHankelRow L N xData k‖
        ≤ Real.sqrt (Fintype.card (Fin (N - L + 1))) * (‖lti.B‖ / (1 - ρ)) :=
          l2_opNorm_le_sqrt_cols_mul _ (by positivity) hcol
      _ ≤ (N : ℝ) * (‖lti.B‖ / (1 - ρ)) := mul_le_mul_of_nonneg_right hSqrtLeN (by positivity)
      _ = (N : ℝ) * ‖lti.B‖ / (1 - ρ) := by ring
  have hStackLe : ‖hankelStackedUI L N hL uData xData‖ ≤
      (N : ℝ) + (N : ℝ) * ‖lti.B‖ / (1 - ρ) := by
    have hcol : ∀ j : Fin (N - L + 1),
        ∑ idx : Fin L × Fin m ⊕ Fin n, (hankelStackedUI L N hL uData xData idx j) ^ 2 ≤
          (1 + ‖lti.B‖ / (1 - ρ)) ^ 2 := by
      intro j
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      have hU : ∑ k : Fin L, ∑ c : Fin m, (uData (j.1 + k.1) c) ^ 2 ≤ 1 := by
        have h1 : ∀ k : Fin L, ∑ c : Fin m, (uData (j.1 + k.1) c) ^ 2 =
            euclideanVecNorm (uData (j.1 + k.1)) ^ 2 := by
          intro k; rw [euclideanVecNorm_def, EuclideanSpace.norm_sq_eq]
          simp [Real.norm_eq_abs, sq_abs]
        simp_rw [h1]
        have hSub : ∑ k : Fin L, euclideanVecNorm (uData (j.1 + k.1)) ^ 2 ≤
            ∑ t : Fin N, euclideanVecNorm (uData t.1) ^ 2 :=
          Finset.sum_le_sum_of_injOn
            (fun k : Fin L ↦ (⟨j.1 + k.1, by omega⟩ : Fin N))
            (fun k₁ _ k₂ _ heq ↦ by
              have hval : j.1 + k₁.1 = j.1 + k₂.1 := congr_arg Fin.val heq
              exact Fin.ext (by omega))
            (Finset.subset_univ _)
            (fun _ _ ↦ le_rfl)
            (fun _ _ _ ↦ sq_nonneg _)
        exact hSub.trans huData
      have hX : ∑ r : Fin n, (xData j.1 r) ^ 2 ≤ (‖lti.B‖ / (1 - ρ)) ^ 2 := by
        have hsq : ∑ r : Fin n, (xData j.1 r) ^ 2 = euclideanVecNorm (xData j.1) ^ 2 := by
          rw [euclideanVecNorm_def, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
        rw [hsq]
        exact pow_le_pow_left₀ (euclideanVecNorm_nonneg _) (hxVecLe j.1 (by omega)) 2
      have hcross : 0 ≤ 2 * (‖lti.B‖ / (1 - ρ)) := by positivity
      calc ∑ k : Fin L, ∑ c : Fin m, (uData (j.1 + k.1) c) ^ 2 + ∑ r : Fin n, (xData j.1 r) ^ 2
          ≤ 1 + (‖lti.B‖ / (1 - ρ)) ^ 2 := add_le_add hU hX
        _ ≤ 1 + (‖lti.B‖ / (1 - ρ)) ^ 2 + 2 * (‖lti.B‖ / (1 - ρ)) := le_add_of_nonneg_right hcross
        _ = (1 + ‖lti.B‖ / (1 - ρ)) ^ 2 := by ring
    calc ‖hankelStackedUI L N hL uData xData‖
        ≤ Real.sqrt (Fintype.card (Fin (N - L + 1))) * (1 + ‖lti.B‖ / (1 - ρ)) :=
          l2_opNorm_le_sqrt_cols_mul _ (by positivity) hcol
      _ ≤ (N : ℝ) * (1 + ‖lti.B‖ / (1 - ρ)) := mul_le_mul_of_nonneg_right hSqrtLeN (by positivity)
      _ = (N : ℝ) + (N : ℝ) * ‖lti.B‖ / (1 - ρ) := by ring
  refine ⟨hStackLe, (hRowLe ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩).trans ?_⟩
  have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  linarith

private lemma gram_inv_perturbation_bound {q r c : Type*}
    [Fintype q] [Fintype r] [Fintype c] [DecidableEq r] [DecidableEq c]
    {Y YHat : Matrix q c ℝ} {H HHat : Matrix r c ℝ} {h δ_d : ℝ}
    (hhnn : 0 ≤ h) (hδnn : 0 ≤ δ_d)
    (hHLe : ‖H‖ ≤ h) (hYLe : ‖Y‖ ≤ h)
    (hYDiff : ‖YHat - Y‖ ≤ δ_d) (hHDiff : ‖HHat - H‖ ≤ δ_d)
    (hP : IsUnit (H * Hᵀ))
    (hδHalf : δ_d ≤ 1 / 2)
    (hSmall : (2 * ‖H‖ * δ_d + δ_d ^ 2) * ‖(H * Hᵀ)⁻¹‖ ≤ 1 / 2) :
    IsUnit (HHat * HHatᵀ) ∧
      ‖(HHat * HHatᵀ)⁻¹‖ ≤ ‖(H * Hᵀ)⁻¹‖ * (1 + (2 * h + 1) * ‖(H * Hᵀ)⁻¹‖) ∧
      ‖YHat * HHatᵀ * (HHat * HHatᵀ)⁻¹ - Y * Hᵀ * (H * Hᵀ)⁻¹‖ ≤
        hankelPredictorConstant h ‖(H * Hᵀ)⁻¹‖ * δ_d := by
  set σ_min_inv : ℝ := ‖(H * Hᵀ)⁻¹‖
  have hσnn : 0 ≤ σ_min_inv := norm_nonneg _
  let P := H * Hᵀ
  let PHat := HHat * HHatᵀ
  let δ₁ := YHat - Y
  let δ₂ := HHatᵀ - Hᵀ
  have hδ₂Norm : ‖δ₂‖ ≤ δ_d := by
    have htrans : δ₂ = (HHat - H)ᵀ := by ext i j; rfl
    rw [htrans, l2_opNorm_transpose]
    exact hHDiff
  have hHTNorm : ‖Hᵀ‖ ≤ h := by
    rw [l2_opNorm_transpose]
    exact hHLe
  let δ_P := PHat - P
  have hδP_eq : δ_P = H * δ₂ + (HHat - H) * Hᵀ + (HHat - H) * δ₂ := by
    ext i j
    simp only [δ_P, PHat, P, δ₂, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply]
    simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  have hδPNorm : ‖δ_P‖ ≤ 2 * ‖H‖ * δ_d + δ_d ^ 2 := by
    rw [hδP_eq]
    calc ‖H * δ₂ + (HHat - H) * Hᵀ + (HHat - H) * δ₂‖
        ≤ ‖H * δ₂ + (HHat - H) * Hᵀ‖ + ‖(HHat - H) * δ₂‖ := norm_add_le _ _
      _ ≤ (‖H * δ₂‖ + ‖(HHat - H) * Hᵀ‖) + ‖(HHat - H) * δ₂‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (‖H‖ * ‖δ₂‖ + ‖HHat - H‖ * ‖Hᵀ‖) + ‖HHat - H‖ * ‖δ₂‖ :=
          add_le_add (add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _))
            (Matrix.l2_opNorm_mul _ _)
      _ ≤ (‖H‖ * δ_d + δ_d * ‖H‖) + δ_d * δ_d := by
          rw [l2_opNorm_transpose]
          gcongr
      _ = 2 * ‖H‖ * δ_d + δ_d ^ 2 := by ring
  have hδPPinv : ‖δ_P * P⁻¹‖ ≤ 1 / 2 := by
    calc ‖δ_P * P⁻¹‖ ≤ ‖δ_P‖ * ‖P⁻¹‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (2 * ‖H‖ * δ_d + δ_d ^ 2) * σ_min_inv :=
          mul_le_mul_of_nonneg_right hδPNorm hσnn
      _ ≤ 1 / 2 := hSmall
  have hOnePlusUnit : IsUnit ((1 : Matrix r r ℝ) + δ_P * P⁻¹) := by
    have hlt1 : ‖-(δ_P * P⁻¹)‖ < 1 := by rw [norm_neg]; linarith
    have hu := (Units.oneSub (-(δ_P * P⁻¹)) hlt1).isUnit
    simpa [sub_neg_eq_add] using hu
  have hPHatUnit : IsUnit PHat := by
    have hfac : PHat = ((1 : Matrix r r ℝ) + δ_P * P⁻¹) * P := by
      have hPinv : P⁻¹ * P = 1 :=
        Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP)
      calc PHat = P + δ_P := by dsimp [δ_P]; abel
        _ = 1 * P + δ_P * (P⁻¹ * P) := by rw [Matrix.one_mul, hPinv, Matrix.mul_one]
        _ = (1 + δ_P * P⁻¹) * P := by rw [Matrix.add_mul, Matrix.mul_assoc]
    rw [hfac]
    exact hOnePlusUnit.mul hP
  have hOnePlusInvNorm : ‖((1 : Matrix r r ℝ) + δ_P * P⁻¹)⁻¹‖ ≤ 2 := by
    let U := (1 : Matrix r r ℝ) + δ_P * P⁻¹
    have hUinv : U * U⁻¹ = 1 :=
      Matrix.mul_nonsing_inv U ((Matrix.isUnit_iff_isUnit_det U).mp hOnePlusUnit)
    have hdecomp : U⁻¹ = 1 - (δ_P * P⁻¹) * U⁻¹ := by
      calc U⁻¹ = 1 * U⁻¹ := (Matrix.one_mul _).symm
        _ = (U - δ_P * P⁻¹) * U⁻¹ := by simp [U]
        _ = U * U⁻¹ - (δ_P * P⁻¹) * U⁻¹ := Matrix.sub_mul _ _ _
        _ = 1 - (δ_P * P⁻¹) * U⁻¹ := by rw [hUinv]
    have hnormLe : ‖U⁻¹‖ ≤ 1 + (1 / 2) * ‖U⁻¹‖ := by
      calc ‖U⁻¹‖ = ‖(1 : Matrix r r ℝ) - (δ_P * P⁻¹) * U⁻¹‖ := by conv_lhs => rw [hdecomp]
        _ ≤ ‖(1 : Matrix r r ℝ)‖ + ‖(δ_P * P⁻¹) * U⁻¹‖ := norm_sub_le _ _
        _ ≤ 1 + ‖δ_P * P⁻¹‖ * ‖U⁻¹‖ :=
            add_le_add Matrix.l2_opNorm_one_le (Matrix.l2_opNorm_mul _ _)
        _ ≤ 1 + (1 / 2) * ‖U⁻¹‖ := by gcongr
    linarith
  let δ₃ := PHat⁻¹ - P⁻¹
  have hδ₃Eq : δ₃ = -(P⁻¹ * δ_P * P⁻¹ * ((1 : Matrix r r ℝ) + δ_P * P⁻¹)⁻¹) := by
    have hPadd : P + δ_P = PHat := by dsimp [δ_P]; abel
    have hm := miller_matrix_inv_sub (A := P) (δA := δ_P) hP (hPadd.symm ▸ hPHatUnit)
    rwa [hPadd] at hm
  have hδPNormH : ‖δ_P‖ ≤ (2 * h + 1) * δ_d := by
    have h1 : 2 * ‖H‖ * δ_d ≤ 2 * h * δ_d := by gcongr
    have h2 : δ_d ^ 2 ≤ (1 / 2) * δ_d := by nlinarith
    linarith
  have hδ₃Norm : ‖δ₃‖ ≤ 2 * (2 * h + 1) * σ_min_inv ^ 2 * δ_d := by
    rw [hδ₃Eq, norm_neg]
    calc ‖P⁻¹ * δ_P * P⁻¹ * ((1 : Matrix r r ℝ) + δ_P * P⁻¹)⁻¹‖
        ≤ ‖P⁻¹ * δ_P * P⁻¹‖ * ‖((1 : Matrix r r ℝ) + δ_P * P⁻¹)⁻¹‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖P⁻¹ * δ_P‖ * ‖P⁻¹‖) * 2 :=
          mul_le_mul (Matrix.l2_opNorm_mul _ _) hOnePlusInvNorm (norm_nonneg _) (by positivity)
      _ ≤ ((‖P⁻¹‖ * ‖δ_P‖) * ‖P⁻¹‖) * 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) hσnn)
            (by norm_num)
      _ ≤ ((σ_min_inv * ((2 * h + 1) * δ_d)) * σ_min_inv) * 2 := by gcongr
      _ = 2 * (2 * h + 1) * σ_min_inv ^ 2 * δ_d := by ring
  have hδ₃Bound : ‖δ₃‖ ≤ (2 * h + 1) * σ_min_inv ^ 2 := by
    calc ‖δ₃‖ ≤ 2 * (2 * h + 1) * σ_min_inv ^ 2 * δ_d := hδ₃Norm
      _ ≤ 2 * (2 * h + 1) * σ_min_inv ^ 2 * (1 / 2) := by gcongr
      _ = (2 * h + 1) * σ_min_inv ^ 2 := by ring
  have hPinvNorm : ‖P⁻¹‖ ≤ σ_min_inv := le_rfl
  have hPHatInvNorm : ‖PHat⁻¹‖ ≤ σ_min_inv * (1 + (2 * h + 1) * σ_min_inv) := by
    calc ‖PHat⁻¹‖ = ‖P⁻¹ + δ₃‖ := by dsimp [δ₃]; abel_nf
      _ ≤ ‖P⁻¹‖ + ‖δ₃‖ := norm_add_le _ _
      _ ≤ σ_min_inv + (2 * h + 1) * σ_min_inv ^ 2 := add_le_add hPinvNorm hδ₃Bound
      _ = σ_min_inv * (1 + (2 * h + 1) * σ_min_inv) := by ring
  have hHHatTNorm : ‖HHatᵀ‖ ≤ h + 1 / 2 := by
    calc ‖HHatᵀ‖ = ‖Hᵀ + δ₂‖ := by dsimp [δ₂]; abel_nf
      _ ≤ ‖Hᵀ‖ + ‖δ₂‖ := norm_add_le _ _
      _ ≤ h + δ_d := add_le_add hHTNorm hδ₂Norm
      _ ≤ h + 1 / 2 := by linarith
  have hPredDiff :
      YHat * HHatᵀ * PHat⁻¹ - Y * Hᵀ * P⁻¹ =
      δ₁ * HHatᵀ * PHat⁻¹ + Y * δ₂ * PHat⁻¹ + Y * Hᵀ * δ₃ := by
    dsimp [δ₁, δ₂, δ₃]
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel
  refine ⟨hPHatUnit, hPHatInvNorm, ?_⟩
  rw [hPredDiff]
  have hTerm1 : ‖δ₁ * HHatᵀ * PHat⁻¹‖ ≤
      δ_d * (h + 1) * (σ_min_inv * (1 + (2 * h + 1) * σ_min_inv)) := by
    have hmul : ‖δ₁ * HHatᵀ * PHat⁻¹‖ ≤ (‖δ₁‖ * ‖HHatᵀ‖) * ‖PHat⁻¹‖ :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    have h1 : ‖δ₁‖ * ‖HHatᵀ‖ ≤ δ_d * (h + 1) :=
      mul_le_mul hYDiff (hHHatTNorm.trans (by linarith)) (norm_nonneg _) hδnn
    exact hmul.trans (mul_le_mul h1 hPHatInvNorm (norm_nonneg _) (by positivity))
  have hTerm2 : ‖Y * δ₂ * PHat⁻¹‖ ≤
      h * δ_d * (σ_min_inv * (1 + (2 * h + 1) * σ_min_inv)) := by
    have hmul : ‖Y * δ₂ * PHat⁻¹‖ ≤ (‖Y‖ * ‖δ₂‖) * ‖PHat⁻¹‖ :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    have h1 : ‖Y‖ * ‖δ₂‖ ≤ h * δ_d := mul_le_mul hYLe hδ₂Norm (norm_nonneg _) hhnn
    exact hmul.trans (mul_le_mul h1 hPHatInvNorm (norm_nonneg _) (by positivity))
  have hTerm3 : ‖Y * Hᵀ * δ₃‖ ≤ h * h * (2 * (2 * h + 1) * σ_min_inv ^ 2 * δ_d) := by
    have hmul : ‖Y * Hᵀ * δ₃‖ ≤ (‖Y‖ * ‖Hᵀ‖) * ‖δ₃‖ :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    have h1 : ‖Y‖ * ‖Hᵀ‖ ≤ h * h := mul_le_mul hYLe hHTNorm (norm_nonneg _) hhnn
    exact hmul.trans (mul_le_mul h1 hδ₃Norm (norm_nonneg _) (by positivity))
  calc ‖δ₁ * HHatᵀ * PHat⁻¹ + Y * δ₂ * PHat⁻¹ + Y * Hᵀ * δ₃‖
      ≤ ‖δ₁ * HHatᵀ * PHat⁻¹ + Y * δ₂ * PHat⁻¹‖ + ‖Y * Hᵀ * δ₃‖ := norm_add_le _ _
    _ ≤ (‖δ₁ * HHatᵀ * PHat⁻¹‖ + ‖Y * δ₂ * PHat⁻¹‖) + ‖Y * Hᵀ * δ₃‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (δ_d * (h + 1) * (σ_min_inv * (1 + (2 * h + 1) * σ_min_inv)) +
          h * δ_d * (σ_min_inv * (1 + (2 * h + 1) * σ_min_inv))) +
          h * h * (2 * (2 * h + 1) * σ_min_inv ^ 2 * δ_d) :=
        add_le_add (add_le_add hTerm1 hTerm2) hTerm3
    _ = hankelPredictorConstant h σ_min_inv * δ_d := by
        dsimp [hankelPredictorConstant]; ring

/-- Lemma 5 (`paper.tex:463-471`, `\label{lemma: H-hatH}`): under small clean-trajectory
estimation error $\delta_d = \|\hat{x}^d - x^d\|_2 \le 1 / 2$ and
$(2\|H_{ux}\|\delta_d + \delta_d^2)\|P^{-1}\| \le 1 / 2$, the perturbed Gram matrix
$\hat{P} = \hat{H}_{ux}\hat{H}_{ux}^\top$ remains invertible and
$\|\hat{H} - H\| \le C_H(h, \|P^{-1}\|)\,\delta_d$. -/
theorem hankelPredictor_sub_norm_le {n m L N : ℕ} {lti : LTIMatrices n m} {ρ : ℝ}
    (hA : ExpStable lti.A 1 ρ) (hL : 0 < L) (hLN : L ≤ N)
    {uData : ℕ → Fin m → ℝ} {xData xHatData : ℕ → Fin n → ℝ}
    (huData : ∑ t : Fin N, euclideanVecNorm (uData t.1) ^ 2 ≤ 1)
    (hxData0 : xData 0 = 0)
    (hxDataClean : IsCleanLTITrajectory lti.A lti.B N uData xData)
    (hP : IsUnit ((hankelStackedUI L N hL uData xData) * (hankelStackedUI L N hL uData xData)ᵀ))
    (hδHalf : euclideanVecNorm (stackTraj N xHatData - stackTraj N xData) ≤ 1 / 2)
    (hSmall :
      (2 * ‖hankelStackedUI L N hL uData xData‖ *
          euclideanVecNorm (stackTraj N xHatData - stackTraj N xData) +
        euclideanVecNorm (stackTraj N xHatData - stackTraj N xData) ^ 2) *
        ‖((hankelStackedUI L N hL uData xData) *
          (hankelStackedUI L N hL uData xData)ᵀ)⁻¹‖ ≤ 1 / 2) :
    IsUnit ((hankelStackedUI L N hL uData xHatData) *
      (hankelStackedUI L N hL uData xHatData)ᵀ) ∧
    ‖((hankelStackedUI L N hL uData xHatData) *
      (hankelStackedUI L N hL uData xHatData)ᵀ)⁻¹‖ ≤
      ‖((hankelStackedUI L N hL uData xData) *
        (hankelStackedUI L N hL uData xData)ᵀ)⁻¹‖ *
        (1 + (2 * ((N : ℝ) + (N : ℝ) * ‖lti.B‖ / (1 - ρ)) + 1) *
          ‖((hankelStackedUI L N hL uData xData) *
            (hankelStackedUI L N hL uData xData)ᵀ)⁻¹‖) ∧
    ‖hankelPredictor L N hL uData xHatData - hankelPredictor L N hL uData xData‖ ≤
      hankelPredictorConstant ((N : ℝ) + (N : ℝ) * ‖lti.B‖ / (1 - ρ))
        ‖((hankelStackedUI L N hL uData xData) *
          (hankelStackedUI L N hL uData xData)ᵀ)⁻¹‖ *
        euclideanVecNorm (stackTraj N xHatData - stackTraj N xData) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hA.rho_lt_one
  have hhnn : 0 ≤ (N : ℝ) + (N : ℝ) * ‖lti.B‖ / (1 - ρ) := by positivity
  obtain ⟨hHuxLe, hYLe⟩ := hankelStackedUI_opNorm_le hA hL hLN huData hxData0 hxDataClean
  exact gram_inv_perturbation_bound hhnn (euclideanVecNorm_nonneg _) hHuxLe hYLe
    (blockHankelRow_sub_opNorm_le hLN xHatData xData ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩)
    (hankelStackedUI_sub_opNorm_le hL hLN uData xHatData xData)
    hP hδHalf hSmall

/-- Closed-loop stability radius (`paper.tex:486-499`): when $2 \le L \le N$ and
$C_H \delta_d \le \frac{1 - \rho^{L - 1}}{2}$, setting
$\varrho = \left(\frac{1 + \rho^{L - 1}}{2}\right)^{1 / (L - 1)}$ yields $0 < \varrho < 1$ and
$\|\hat{H}_2\| \le \varrho^{L - 1}$. -/
theorem closed_loop_stability_radius {n m L N : ℕ} {lti : LTIMatrices n m} {ρ : ℝ}
    (hA : ExpStable lti.A 1 ρ) (hL2 : 2 ≤ L) (hLN : L ≤ N)
    {uData : ℕ → Fin m → ℝ} {xData xHatData : ℕ → Fin n → ℝ}
    (hclean : IsCleanLTITrajectory lti.A lti.B N uData xData)
    (hP : IsUnit ((hankelStackedUI L N (by omega) uData xData) *
      (hankelStackedUI L N (by omega) uData xData)ᵀ))
    {C_H δ_d : ℝ}
    (hH2Diff : ‖hankelPredictorStateBlock L N (by omega) uData xHatData -
      hankelPredictorStateBlock L N (by omega) uData xData‖ ≤ C_H * δ_d)
    (hRadius : C_H * δ_d ≤ (1 - ρ ^ (L - 1)) / 2) :
    let ϱ := ((1 + ρ ^ (L - 1)) / 2) ^ (1 / (L - 1 : ℝ))
    0 < ϱ ∧ ϱ < 1 ∧ ‖hankelPredictorStateBlock L N (by omega) uData xHatData‖ ≤ ϱ ^ (L - 1) := by
  intro ϱ
  have hL : 0 < L := by omega
  have hLm1Pos : (0 : ℝ) < (L - 1 : ℝ) := by
    have : (1 : ℝ) ≤ (L - 1 : ℕ) := by exact_mod_cast (show 1 ≤ L - 1 by omega)
    have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  have hPowPos : 0 < ρ ^ (L - 1) := pow_pos hA.rho_pos (L - 1)
  have hPowLtOne : ρ ^ (L - 1) < 1 := pow_lt_one₀ hA.rho_pos.le hA.rho_lt_one (by omega)
  have hBasePos : 0 < (1 + ρ ^ (L - 1)) / 2 := by linarith
  have hBaseLtOne : (1 + ρ ^ (L - 1)) / 2 < 1 := by linarith
  have hϱPos : 0 < ϱ := Real.rpow_pos_of_pos hBasePos _
  have hϱLtOne : ϱ < 1 := Real.rpow_lt_one hBasePos.le hBaseLtOne (one_div_pos.mpr hLm1Pos)
  have hϱPow : ϱ ^ (L - 1) = (1 + ρ ^ (L - 1)) / 2 := by
    dsimp [ϱ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hBasePos.le, Nat.cast_sub (by omega), Nat.cast_one,
      one_div_mul_cancel hLm1Pos.ne', Real.rpow_one]
  have hH2Eq : hankelPredictorStateBlock L N hL uData xData = lti.A ^ (L - 1) :=
    hankelPredictorStateBlock_eq_pow hL hLN hclean hP
  have hH2Norm : ‖hankelPredictorStateBlock L N hL uData xData‖ ≤ ρ ^ (L - 1) := by
    rw [hH2Eq]; exact hA.norm_pow_le_one (L - 1)
  refine ⟨hϱPos, hϱLtOne, ?_⟩
  rw [hϱPow]
  calc ‖hankelPredictorStateBlock L N hL uData xHatData‖
      = ‖(hankelPredictorStateBlock L N hL uData xHatData -
          hankelPredictorStateBlock L N hL uData xData) +
          hankelPredictorStateBlock L N hL uData xData‖ := by simp
    _ ≤ ‖hankelPredictorStateBlock L N hL uData xHatData -
          hankelPredictorStateBlock L N hL uData xData‖ +
        ‖hankelPredictorStateBlock L N hL uData xData‖ := norm_add_le _ _
    _ ≤ C_H * δ_d + ρ ^ (L - 1) := add_le_add hH2Diff hH2Norm
    _ ≤ (1 - ρ ^ (L - 1)) / 2 + ρ ^ (L - 1) := by linarith
    _ = (1 + ρ ^ (L - 1)) / 2 := by ring

end HankelPredictorPerturbation

end Papers.arxiv_2308_08138
