module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Fully lifted
   interpolating comparisons of bilinearly indexed random processes", arXiv:2311.18092,
   https://arxiv.org/abs/2311.18092. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18092.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Linear-Exponential Envelope Bounds and Continuity of the Moment Cascade

This module establishes the Gaussian exponential integrability bounds, two-sided linear-exponential
envelope estimates, strict positivity, level-independence, and joint continuity of the $r$-level
fractional moment cascade `zetaCascade` from `arXiv:2311.18092v1` (`nflgscompxy.tex`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_18092.matrixL1Norm`, `Papers.arxiv_2311_18092.levelL1Norm`,
  `Papers.arxiv_2311_18092.tailL1Norm`: coordinatewise $\ell^1$ envelopes on coupling matrices
  and auxiliary Gaussian levels, with `tailL1Norm_update_of_lt` and `tailL1Norm_update_eq`.
- `Papers.arxiv_2311_18092.integrable_exp_abs_gaussianReal`,
  `Papers.arxiv_2311_18092.integrable_exp_levelL1Norm`,
  `Papers.arxiv_2311_18092.integrable_exp_matrixL1Norm`,
  `Papers.arxiv_2311_18092.integrable_exp_tailL1Norm_outer`: exponential moment integrability
  under the scalar, level, matrix, and outer product Gaussian laws.
- `Papers.arxiv_2311_18092.abs_bilinearProcess_le_Icc`,
  `Papers.arxiv_2311_18092.abs_bilinearProcess_le`,
  `Papers.arxiv_2311_18092.rpow_exp_bounds`,
  `Papers.arxiv_2311_18092.zetaCascade_exp_bounds_Icc_gen`,
  `Papers.arxiv_2311_18092.zetaCascade_exp_bounds_Icc`,
  `Papers.arxiv_2311_18092.zetaCascade_exp_bounds`: two-sided linear-exponential bounds on the
  interpolating field and moment cascade.
- `Papers.arxiv_2311_18092.zetaCascade_pos`,
  `Papers.arxiv_2311_18092.continuous_zetaCascade`,
  `Papers.arxiv_2311_18092.zetaCascade_update_of_lt`: strict positivity, joint continuity in
  `(t, G, U)`, and invariance under updates at lower cascade levels.

## Source correspondence

- `arXiv:2311.18092v1` (`nflgscompxy.tex`):
  - `\label{eq:rthlev2genanal7}`–`\label{eq:rthlev2genanal7b}`: well-definedness, strict positivity,
    exponential moment integrability, and continuity of the nested cascade $\zeta_k$.
-/

@[expose] public section

namespace Papers.arxiv_2311_18092

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

local instance instFirstCountableMatrix {m n : ℕ} :
    FirstCountableTopology (Matrix (Fin m) (Fin n) ℝ) :=
  inferInstanceAs (FirstCountableTopology (Fin m → Fin n → ℝ))

/-! ### 1. Linear-exponential envelope and Gaussian integrability -/

/-- Entrywise $\ell^1$ norm of a coupling matrix `G : Matrix (Fin m) (Fin n) ℝ`. -/
def matrixL1Norm {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ j : Fin m, ∑ a : Fin n, |G j a|

lemma matrixL1Norm_def {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    matrixL1Norm G = ∑ j : Fin m, ∑ a : Fin n, |G j a| := rfl

/-- Coordinatewise $\ell^1$ norm of an auxiliary Gaussian level triple `LevelSample m n`. -/
def levelL1Norm {m n : ℕ} (u : LevelSample m n) : ℝ :=
  |u.1| + (∑ j : Fin m, |u.2.1.ofLp j|) + (∑ a : Fin n, |u.2.2.ofLp a|)

lemma levelL1Norm_def {m n : ℕ} (u : LevelSample m n) :
    levelL1Norm u = |u.1| + (∑ j : Fin m, |u.2.1.ofLp j|) + (∑ a : Fin n, |u.2.2.ofLp a|) := rfl

/-- Tail $\ell^1$ envelope summing `matrixL1Norm G` and `levelL1Norm (U c)` over levels `c ≥ k`. -/
def tailL1Norm {m n r : ℕ} (k : ℕ) (G : Matrix (Fin m) (Fin n) ℝ)
    (U : Fin (r + 1) → LevelSample m n) : ℝ :=
  matrixL1Norm G + ∑ c : Fin (r + 1), if k ≤ c.1 then levelL1Norm (U c) else 0

lemma tailL1Norm_def {m n r : ℕ} (k : ℕ) (G : Matrix (Fin m) (Fin n) ℝ)
    (U : Fin (r + 1) → LevelSample m n) :
    tailL1Norm k G U =
      matrixL1Norm G + ∑ c : Fin (r + 1), if k ≤ c.1 then levelL1Norm (U c) else 0 := rfl

lemma matrixL1Norm_nonneg {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ matrixL1Norm G :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma levelL1Norm_nonneg {m n : ℕ} (u : LevelSample m n) : 0 ≤ levelL1Norm u :=
  add_nonneg (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

@[simp]
lemma levelL1Norm_zero {m n : ℕ} : levelL1Norm (0 : LevelSample m n) = 0 := by
  simp [levelL1Norm]

lemma tailL1Norm_nonneg {m n r : ℕ} (k : ℕ) (G : Matrix (Fin m) (Fin n) ℝ)
    (U : Fin (r + 1) → LevelSample m n) : 0 ≤ tailL1Norm k G U := by
  refine add_nonneg (matrixL1Norm_nonneg G) (Finset.sum_nonneg fun c _ ↦ ?_)
  split_ifs <;> [exact levelL1Norm_nonneg _; exact le_rfl]

lemma tailL1Norm_zero {m n r : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (U : Fin (r + 1) → LevelSample m n) :
    tailL1Norm 0 G U = matrixL1Norm G + ∑ c : Fin (r + 1), levelL1Norm (U c) := by
  simp [tailL1Norm]

lemma tailL1Norm_antitone {m n r : ℕ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n) :
    tailL1Norm k₂ G U ≤ tailL1Norm k₁ G U := by
  refine add_le_add_right (Finset.sum_le_sum fun c _ ↦ ?_) _
  by_cases h₂ : k₂ ≤ c.1
  · simp [h₂, hk.trans h₂]
  · by_cases h₁ : k₁ ≤ c.1 <;> simp [h₁, h₂, levelL1Norm_nonneg]

/-- Subadditivity of `matrixL1Norm` under matrix addition. -/
theorem matrixL1Norm_add_le {m n : ℕ} (G₁ G₂ : Matrix (Fin m) (Fin n) ℝ) :
    matrixL1Norm (G₁ + G₂) ≤ matrixL1Norm G₁ + matrixL1Norm G₂ := by
  simp only [matrixL1Norm, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun a _ ↦ abs_add_le (G₁ j a) (G₂ j a)

/-- Scalar homogeneity of `matrixL1Norm`. -/
theorem matrixL1Norm_smul {m n : ℕ} (c : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) :
    matrixL1Norm (c • G) = |c| * matrixL1Norm G := by
  simp only [matrixL1Norm, Matrix.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

/-- Subadditivity of `levelL1Norm` under addition on `LevelSample m n`. -/
theorem levelL1Norm_add_le {m n : ℕ} (u₁ u₂ : LevelSample m n) :
    levelL1Norm (u₁ + u₂) ≤ levelL1Norm u₁ + levelL1Norm u₂ := by
  have h1 : |(u₁ + u₂).1| ≤ |u₁.1| + |u₂.1| := abs_add_le u₁.1 u₂.1
  have h2 : (∑ j : Fin m, |(u₁ + u₂).2.1.ofLp j|) ≤
      (∑ j : Fin m, |u₁.2.1.ofLp j|) + ∑ j : Fin m, |u₂.2.1.ofLp j| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ abs_add_le (u₁.2.1.ofLp j) (u₂.2.1.ofLp j)
  have h3 : (∑ a : Fin n, |(u₁ + u₂).2.2.ofLp a|) ≤
      (∑ a : Fin n, |u₁.2.2.ofLp a|) + ∑ a : Fin n, |u₂.2.2.ofLp a| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ ↦ abs_add_le (u₁.2.2.ofLp a) (u₂.2.2.ofLp a)
  simp only [levelL1Norm]; linarith

/-- Scalar homogeneity of `levelL1Norm`. -/
theorem levelL1Norm_smul {m n : ℕ} (c : ℝ) (u : LevelSample m n) :
    levelL1Norm (c • u) = |c| * levelL1Norm u := by
  simp only [levelL1Norm, Prod.smul_fst, Prod.smul_snd, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, abs_mul, ← Finset.mul_sum, mul_add]

/-- Subadditivity of `tailL1Norm` under affine perturbations `(G + θ • ΔG, U + θ • ΔU)`. -/
theorem tailL1Norm_add_smul_le {m n r : ℕ} (k : ℕ) (G ΔG : Matrix (Fin m) (Fin n) ℝ)
    (U ΔU : Fin (r + 1) → LevelSample m n) (θ : ℝ) :
    tailL1Norm k (G + θ • ΔG) (U + θ • ΔU) ≤
      tailL1Norm k G U + |θ| * tailL1Norm k ΔG ΔU := by
  have hG : matrixL1Norm (G + θ • ΔG) ≤ matrixL1Norm G + |θ| * matrixL1Norm ΔG :=
    (matrixL1Norm_add_le G (θ • ΔG)).trans_eq (by rw [matrixL1Norm_smul])
  have hU : (∑ c : Fin (r + 1), if k ≤ c.1 then levelL1Norm ((U + θ • ΔU) c) else 0) ≤
      (∑ c : Fin (r + 1), if k ≤ c.1 then levelL1Norm (U c) else 0) +
        |θ| * ∑ c : Fin (r + 1), if k ≤ c.1 then levelL1Norm (ΔU c) else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    split_ifs with hc
    · exact (levelL1Norm_add_le (U c) (θ • ΔU c)).trans_eq (by rw [levelL1Norm_smul])
    · simp
  simp only [tailL1Norm]; linarith

lemma continuous_matrixL1Norm {m n : ℕ} : Continuous (matrixL1Norm (m := m) (n := n)) := by
  unfold matrixL1Norm; fun_prop

lemma continuous_levelL1Norm {m n : ℕ} : Continuous (levelL1Norm (m := m) (n := n)) := by
  unfold levelL1Norm; fun_prop

lemma continuous_tailL1Norm {m n r : ℕ} (k : ℕ) :
    Continuous (fun ω : Matrix (Fin m) (Fin n) ℝ × (Fin (r + 1) → LevelSample m n) ↦
      tailL1Norm k ω.1 ω.2) := by
  have hL : Continuous (levelL1Norm (m := m) (n := n)) := continuous_levelL1Norm
  have hM : Continuous (matrixL1Norm (m := m) (n := n)) := continuous_matrixL1Norm
  have hc (c : Fin (r + 1)) : Continuous
      (fun ω : Matrix (Fin m) (Fin n) ℝ × (Fin (r + 1) → LevelSample m n) ↦
        if k ≤ c.1 then levelL1Norm (ω.2 c) else 0) := by
    split_ifs <;> fun_prop
  unfold tailL1Norm; fun_prop

/-- Updating a level strictly below `k` leaves `tailL1Norm k` unchanged. -/
theorem tailL1Norm_update_of_lt {m n r : ℕ} {k : ℕ} {idx : Fin (r + 1)} (h : idx.1 < k)
    (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n) (uk : LevelSample m n) :
    tailL1Norm k G (Function.update U idx uk) = tailL1Norm k G U := by
  simp only [tailL1Norm, add_right_inj]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  split_ifs with hc
  · have hne : c ≠ idx := fun hEq ↦ by omega
    simp [Function.update_of_ne hne]
  · rfl

/-- Updating level `idx` with `idx.1 = k` splits `tailL1Norm k` into `tailL1Norm (k + 1)` plus
`levelL1Norm uk`. -/
theorem tailL1Norm_update_eq {m n r : ℕ} {k : ℕ} {idx : Fin (r + 1)} (h : idx.1 = k)
    (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n) (uk : LevelSample m n) :
    tailL1Norm k G (Function.update U idx uk) = tailL1Norm (k + 1) G U + levelL1Norm uk := by
  have hsum : (∑ c : Fin (r + 1),
      if k ≤ c.1 then levelL1Norm (Function.update U idx uk c) else 0) =
      (∑ c : Fin (r + 1), if k + 1 ≤ c.1 then levelL1Norm (U c) else 0) +
        ∑ c : Fin (r + 1), if c = idx then levelL1Norm uk else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hc : c = idx
    · subst hc; simp [h]
    · have hne : c.1 ≠ k := fun hv ↦ hc (Fin.ext (hv.trans h.symm))
      have hk_iff : (k ≤ c.1) ↔ (k + 1 ≤ c.1) := by omega
      simp [hc, hk_iff]
  simp only [tailL1Norm, hsum, Fintype.sum_ite_eq']
  ring

/-- Exponential of `B * |x|` is integrable under any centered scalar Gaussian measure. -/
theorem integrable_exp_abs_gaussianReal (B : ℝ) (v : ℝ≥0) :
    Integrable (fun x ↦ Real.exp (B * |x|)) (gaussianReal 0 v) := by
  refine ((integrable_exp_mul_gaussianReal B).add
    (integrable_exp_mul_gaussianReal (-B))).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rcases abs_choice x with hx | hx
  · rw [hx]; linarith [Real.exp_pos (-B * x)]
  · rw [hx, show B * -x = -B * x by ring]; linarith [Real.exp_pos (B * x)]

private lemma integrable_exp_vecL1Norm (d : ℕ) (v B : ℝ) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.exp (B * ∑ i : Fin d, |w.ofLp i|))
      (isoVecGaussian d v) := by
  have hmp := measurePreserving_toLp_isoVecGaussian d v
  rw [← hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  have heq : ((fun w : EuclideanSpace ℝ (Fin d) ↦ Real.exp (B * ∑ i : Fin d, |w.ofLp i|)) ∘
      MeasurableEquiv.toLp 2 (Fin d → ℝ)) =
      fun w : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (B * |w i|) := by
    ext w; simp [Finset.mul_sum, Real.exp_sum]
  rw [heq]
  exact Integrable.fintype_prod fun _ ↦ integrable_exp_abs_gaussianReal B v.toNNReal

/-- Exponential of `B * levelL1Norm uk` is integrable under `levelMeasure m n p q idx`. -/
theorem integrable_exp_levelL1Norm {m n r : ℕ} (p q : Fin (r + 2) → ℝ)
    (idx : Fin (r + 1)) (B : ℝ) :
    Integrable (fun uk ↦ Real.exp (B * levelL1Norm uk)) (levelMeasure m n p q idx) := by
  rw [levelMeasure_def, levelGaussian_def]
  have heq : (fun uk : LevelSample m n ↦ Real.exp (B * levelL1Norm uk)) =
      fun uk : LevelSample m n ↦
        Real.exp (B * |uk.1|) *
          (Real.exp (B * ∑ j : Fin m, |uk.2.1.ofLp j|) *
            Real.exp (B * ∑ a : Fin n, |uk.2.2.ofLp a|)) := by
    ext uk; simp only [levelL1Norm, mul_add, Real.exp_add, mul_assoc]
  rw [heq]
  exact Integrable.mul_prod (integrable_exp_abs_gaussianReal B _)
    (Integrable.mul_prod (integrable_exp_vecL1Norm m _ B) (integrable_exp_vecL1Norm n _ B))

/-- Exponential of `B * matrixL1Norm G` is integrable under `matrixStdGaussian m n`. -/
theorem integrable_exp_matrixL1Norm (m n : ℕ) (B : ℝ) :
    Integrable (fun G ↦ Real.exp (B * matrixL1Norm G)) (matrixStdGaussian m n) := by
  have hmp := measurePreserving_piToMatrix m n
  rw [← hmp.integrable_comp_emb (piToMatrixMeasurableEquiv m n).measurableEmbedding]
  have heq : ((fun G ↦ Real.exp (B * matrixL1Norm G)) ∘ piToMatrixMeasurableEquiv m n) =
      fun g : Fin n × Fin m → ℝ ↦ ∏ ij : Fin n × Fin m, Real.exp (B * |g ij|) := by
    ext g
    simp only [Function.comp_apply, matrixL1Norm, piToMatrixMeasurableEquiv_apply]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun ij : Fin n × Fin m ↦ |g ij|),
      Finset.mul_sum, Real.exp_sum]
  rw [heq]
  exact Integrable.fintype_prod fun _ ↦ integrable_exp_abs_gaussianReal B 1

/-- Exponential of `B * tailL1Norm k` evaluated at `(G, Function.update 0 (Fin.last r) u_r)` is
integrable under the outer product Gaussian law. -/
theorem integrable_exp_tailL1Norm_outer {m n r : ℕ} (p q : Fin (r + 2) → ℝ) (k : ℕ) (B : ℝ) :
    Integrable
      (fun ω : Matrix (Fin m) (Fin n) ℝ × LevelSample m n ↦
        Real.exp (B * tailL1Norm k ω.1 (Function.update 0 (Fin.last r) ω.2)))
      ((matrixStdGaussian m n).prod (levelMeasure m n p q (Fin.last r))) := by
  have htail (G : Matrix (Fin m) (Fin n) ℝ) (ur : LevelSample m n) :
      tailL1Norm k G (Function.update 0 (Fin.last r) ur) =
        matrixL1Norm G + if k ≤ r then levelL1Norm ur else 0 := by
    simp only [tailL1Norm, add_right_inj]
    rw [Fintype.sum_eq_single (Fin.last r)]
    · simp [Fin.val_last]
    · intro c hc; simp [Function.update_of_ne hc]
  by_cases hkr : k ≤ r
  · have heq : (fun ω : Matrix (Fin m) (Fin n) ℝ × LevelSample m n ↦
        Real.exp (B * tailL1Norm k ω.1 (Function.update 0 (Fin.last r) ω.2))) =
        fun ω ↦ Real.exp (B * matrixL1Norm ω.1) * Real.exp (B * levelL1Norm ω.2) := by
      ext ω; simp [htail, hkr, mul_add, Real.exp_add]
    rw [heq]
    exact Integrable.mul_prod (integrable_exp_matrixL1Norm m n B)
      (integrable_exp_levelL1Norm p q (Fin.last r) B)
  · have heq : (fun ω : Matrix (Fin m) (Fin n) ℝ × LevelSample m n ↦
        Real.exp (B * tailL1Norm k ω.1 (Function.update 0 (Fin.last r) ω.2))) =
        fun ω ↦ Real.exp (B * matrixL1Norm ω.1) * (fun _ ↦ (1 : ℝ)) ω.2 := by
      ext ω; simp [htail, hkr]
    rw [heq]
    exact Integrable.mul_prod (integrable_exp_matrixL1Norm m n B) (integrable_const 1)

/-! ### 2. Exponential bounds, positivity, independence, and continuity of `zetaCascade` -/

lemma abs_ofLp_le_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |v.ofLp i| ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt <|
    (by simp [Real.norm_eq_abs] : (v.ofLp i) ^ 2 ≤ ‖v.ofLp i‖ ^ 2).trans <|
      Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v.ofLp j‖) (Finset.mem_univ i)

lemma abs_inner_le_norm_mul_l1 {d : ℕ} (v u : EuclideanSpace ℝ (Fin d)) :
    |⟪v, u⟫_ℝ| ≤ ‖v‖ * ∑ i : Fin d, |u.ofLp i| := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, mul_comm |u.ofLp i|]
  exact mul_le_mul_of_nonneg_right (abs_ofLp_le_norm v i) (abs_nonneg _)

lemma abs_inner_toEuclideanLin_le {m n : ℕ} (y : EuclideanSpace ℝ (Fin m))
    (G : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    |⟪y, G.toEuclideanLin x⟫_ℝ| ≤ (‖x‖ * ‖y‖) * matrixL1Norm G := by
  rw [inner_toEuclideanLin_eq_sum, matrixL1Norm, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [abs_mul, abs_mul]
  have hy := abs_ofLp_le_norm y j
  have hx := abs_ofLp_le_norm x a
  calc |y.ofLp j| * |G j a| * |x.ofLp a| ≤ ‖y‖ * |G j a| * ‖x‖ := by gcongr
    _ = ‖x‖ * ‖y‖ * |G j a| := by ring

private lemma abs_bilinearProcess_pointwise_le {I₁ I₂ : Type*} {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (t : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n)
    (i₁ : I₁) (i₂ : I₂) :
    |bilinearProcess x y t G U i₁ i₂| ≤
      2 * (Real.sqrt t + Real.sqrt (1 - t)) * (‖x i₁‖ * ‖y i₂‖) * tailL1Norm 0 G U := by
  have ht1 : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have ht2 : 0 ≤ Real.sqrt (1 - t) := Real.sqrt_nonneg (1 - t)
  have hG : Real.sqrt t * |⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ| ≤
      Real.sqrt t * (‖x i₁‖ * ‖y i₂‖) * matrixL1Norm G := by
    simpa [mul_assoc] using
      mul_le_mul_of_nonneg_left (abs_inner_toEuclideanLin_le (y i₂) G (x i₁)) ht1
  have hU2 : |⟪y i₂, ∑ k : Fin (r + 1), (U k).2.1⟫_ℝ| ≤
      ‖y i₂‖ * ∑ k : Fin (r + 1), levelL1Norm (U k) := by
    rw [inner_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    refine (abs_inner_le_norm_mul_l1 (y i₂) (U k).2.1).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have h22 : 0 ≤ ∑ a : Fin n, |(U k).2.2.ofLp a| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    simp only [levelL1Norm]; linarith [abs_nonneg (U k).1]
  have hU4 : |∑ k : Fin (r + 1), (U k).1| ≤ ∑ k : Fin (r + 1), levelL1Norm (U k) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have h21 : 0 ≤ ∑ j : Fin m, |(U k).2.1.ofLp j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h22 : 0 ≤ ∑ a : Fin n, |(U k).2.2.ofLp a| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    simp only [levelL1Norm]; linarith
  have hU3 : |⟪∑ k : Fin (r + 1), (U k).2.2, x i₁⟫_ℝ| ≤
      ‖x i₁‖ * ∑ k : Fin (r + 1), levelL1Norm (U k) := by
    rw [sum_inner, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [real_inner_comm]
    refine (abs_inner_le_norm_mul_l1 (x i₁) (U k).2.2).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have h21 : 0 ≤ ∑ j : Fin m, |(U k).2.1.ofLp j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    simp only [levelL1Norm]; linarith [abs_nonneg (U k).1]
  have hb2 := mul_le_mul_of_nonneg_left hU2 (mul_nonneg ht2 (norm_nonneg (x i₁)))
  have hb4 := mul_le_mul_of_nonneg_left hU4
    (mul_nonneg (mul_nonneg ht1 (norm_nonneg (x i₁))) (norm_nonneg (y i₂)))
  have hb3 := mul_le_mul_of_nonneg_left hU3 (mul_nonneg ht2 (norm_nonneg (y i₂)))
  rw [bilinearProcess_def, tailL1Norm_zero]
  have hxy : 0 ≤ ‖x i₁‖ * ‖y i₂‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hMG : 0 ≤ matrixL1Norm G := matrixL1Norm_nonneg G
  have hSU : 0 ≤ ∑ k : Fin (r + 1), levelL1Norm (U k) :=
    Finset.sum_nonneg fun _ _ ↦ levelL1Norm_nonneg _
  have h1 := abs_add_le (Real.sqrt t * ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ +
    Real.sqrt (1 - t) * ‖x i₁‖ * ⟪y i₂, ∑ k : Fin (r + 1), (U k).2.1⟫_ℝ +
    Real.sqrt t * ‖x i₁‖ * ‖y i₂‖ * ∑ k : Fin (r + 1), (U k).1)
    (Real.sqrt (1 - t) * ‖y i₂‖ * ⟪∑ k : Fin (r + 1), (U k).2.2, x i₁⟫_ℝ)
  have h2 := abs_add_le (Real.sqrt t * ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ +
    Real.sqrt (1 - t) * ‖x i₁‖ * ⟪y i₂, ∑ k : Fin (r + 1), (U k).2.1⟫_ℝ)
    (Real.sqrt t * ‖x i₁‖ * ‖y i₂‖ * ∑ k : Fin (r + 1), (U k).1)
  have h3 := abs_add_le (Real.sqrt t * ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ)
    (Real.sqrt (1 - t) * ‖x i₁‖ * ⟪y i₂, ∑ k : Fin (r + 1), (U k).2.1⟫_ℝ)
  simp only [abs_mul, abs_of_nonneg ht1, abs_of_nonneg ht2, abs_norm] at h1 h2 h3
  linarith [mul_nonneg (mul_nonneg ht1 hxy) hMG, mul_nonneg (mul_nonneg ht2 hxy) hMG,
    mul_nonneg (mul_nonneg ht1 hxy) hSU, mul_nonneg (mul_nonneg ht2 hxy) hSU]

/-- Uniform linear envelope bound on `bilinearProcess` over any bounded time interval `[a, b]`. -/
theorem abs_bilinearProcess_le_Icc {I₁ I₂ : Type*} [Finite I₁] [Finite I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m)) (a b : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc a b,
      ∀ (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n) (i₁ : I₁) (i₂ : I₂),
        |bilinearProcess x y t G U i₁ i₂| ≤ K * tailL1Norm 0 G U := by
  let _ : Fintype I₁ := Fintype.ofFinite I₁
  let _ : Fintype I₂ := Fintype.ofFinite I₂
  let Mx : ℝ := ∑ j : I₁, ‖x j‖; let My : ℝ := ∑ j : I₂, ‖y j‖
  let R : ℝ := Real.sqrt (max b 0) + Real.sqrt (max (1 - a) 0)
  refine ⟨2 * R * (Mx * My), by positivity, fun t ht G U i₁ i₂ ↦ ?_⟩
  have hxy : ‖x i₁‖ * ‖y i₂‖ ≤ Mx * My := mul_le_mul
    (Finset.single_le_sum (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i₁))
    (Finset.single_le_sum (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i₂))
    (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hR : Real.sqrt t + Real.sqrt (1 - t) ≤ R :=
    add_le_add (Real.sqrt_le_sqrt (ht.2.trans (le_max_left _ _)))
      (Real.sqrt_le_sqrt ((sub_le_sub_left ht.1 1).trans (le_max_left _ _)))
  refine (abs_bilinearProcess_pointwise_le x y t G U i₁ i₂).trans
    (mul_le_mul_of_nonneg_right ?_ (tailL1Norm_nonneg 0 G U))
  exact mul_le_mul (mul_le_mul_of_nonneg_left hR zero_le_two) hxy
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)

/-- Uniform linear envelope bound on `bilinearProcess` for `t ∈ Set.Icc 0 1`. -/
theorem abs_bilinearProcess_le {I₁ I₂ : Type*} [Finite I₁] [Finite I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc 0 1,
      ∀ (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n) (i₁ : I₁) (i₂ : I₂),
        |bilinearProcess x y t G U i₁ i₂| ≤ K * tailL1Norm 0 G U :=
  abs_bilinearProcess_le_Icc x y 0 1

/-- Linear envelope bound on `bilinearProcess` at an arbitrary fixed parameter `t : ℝ`. -/
theorem abs_bilinearProcess_le_fixed {I₁ I₂ : Type*} [Finite I₁] [Finite I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n) (i₁ : I₁) (i₂ : I₂),
        |bilinearProcess x y t G U i₁ i₂| ≤ K * tailL1Norm 0 G U := by
  obtain ⟨K, hK0, hK⟩ := abs_bilinearProcess_le_Icc x y t t
  exact ⟨K, hK0, fun G U i₁ i₂ ↦ hK t ⟨le_rfl, le_rfl⟩ G U i₁ i₂⟩

/-- Two-sided exponential bounds preserved under arbitrary real powers `z ^ α`. -/
theorem rpow_exp_bounds {c C B L z : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hlo : c * Real.exp (-B * L) ≤ z) (hhi : z ≤ C * Real.exp (B * L)) (α : ℝ) :
    min (c ^ α) (C ^ α) * Real.exp (-(|α| * B) * L) ≤ z ^ α ∧
      z ^ α ≤ max (c ^ α) (C ^ α) * Real.exp ((|α| * B) * L) := by
  have hz : 0 < z := lt_of_lt_of_le (mul_pos hc (Real.exp_pos _)) hlo
  rcases le_or_gt 0 α with hα | hα
  · rw [abs_of_nonneg hα]; refine ⟨?_, ?_⟩
    · calc min (c ^ α) (C ^ α) * Real.exp (-(α * B) * L)
          ≤ c ^ α * (Real.exp (-B * L)) ^ α := by
            rw [← Real.exp_mul, show (-B * L) * α = -(α * B) * L by ring]
            exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le
        _ = (c * Real.exp (-B * L)) ^ α := (Real.mul_rpow hc.le (Real.exp_pos _).le).symm
        _ ≤ z ^ α := Real.rpow_le_rpow (mul_pos hc (Real.exp_pos _)).le hlo hα
    · calc z ^ α ≤ (C * Real.exp (B * L)) ^ α := Real.rpow_le_rpow hz.le hhi hα
        _ = C ^ α * (Real.exp (B * L)) ^ α := Real.mul_rpow hC.le (Real.exp_pos _).le
        _ ≤ max (c ^ α) (C ^ α) * Real.exp ((α * B) * L) := by
            rw [← Real.exp_mul, show (B * L) * α = (α * B) * L by ring]
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · rw [abs_of_neg hα]; have hα' : 0 ≤ -α := by linarith
    refine ⟨?_, ?_⟩
    · calc min (c ^ α) (C ^ α) * Real.exp (-(-α * B) * L)
          ≤ C ^ α * (Real.exp (B * L)) ^ α := by
            rw [← Real.exp_mul, show (B * L) * α = -(-α * B) * L by ring]
            exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le
        _ = (C * Real.exp (B * L)) ^ α := (Real.mul_rpow hC.le (Real.exp_pos _).le).symm
        _ ≤ z ^ α := by
            rw [← neg_neg α, Real.rpow_neg (mul_pos hC (Real.exp_pos _)).le, Real.rpow_neg hz.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hz (-α)) (Real.rpow_le_rpow hz.le hhi hα')
    · calc z ^ α ≤ (c * Real.exp (-B * L)) ^ α := by
            rw [← neg_neg α, Real.rpow_neg (mul_pos hc (Real.exp_pos _)).le, Real.rpow_neg hz.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos (mul_pos hc (Real.exp_pos _)) (-α))
              (Real.rpow_le_rpow (mul_pos hc (Real.exp_pos _)).le hlo hα')
        _ = c ^ α * (Real.exp (-B * L)) ^ α := Real.mul_rpow hc.le (Real.exp_pos _).le
        _ ≤ max (c ^ α) (C ^ α) * Real.exp ((-α * B) * L) := by
            rw [← Real.exp_mul, show (-B * L) * α = (-α * B) * L by ring]
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

private lemma integral_exp_levelL1Norm_pos {m n r : ℕ} (p q : Fin (r + 2) → ℝ)
    (idx : Fin (r + 1)) (B : ℝ) :
    0 < ∫ uk, Real.exp (B * levelL1Norm uk) ∂(levelMeasure m n p q idx) := by
  rw [integral_pos_iff_support_of_nonneg (fun uk ↦ (Real.exp_pos _).le)
    (integrable_exp_levelL1Norm p q idx B)]
  have hsupp : Function.support (fun uk : LevelSample m n ↦ Real.exp (B * levelL1Norm uk)) =
      Set.univ := by ext uk; simp [(Real.exp_pos _).ne']
  rw [hsupp, measure_univ]; exact zero_lt_one

/-- Joint continuity of `bilinearProcess` in `(t, G, U)`. -/
theorem continuous_bilinearProcess {I₁ I₂ : Type*} {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m)) (i₁ : I₁) (i₂ : I₂) :
    Continuous (fun p' : ℝ × Matrix (Fin m) (Fin n) ℝ × (Fin (r + 1) → LevelSample m n) ↦
      bilinearProcess x y p'.1 p'.2.1 p'.2.2 i₁ i₂) := by
  simp only [bilinearProcess_def, inner_toEuclideanLin_eq_sum]; fun_prop

lemma continuous_update_triple {m n r : ℕ} (idx : Fin (r + 1)) :
    Continuous (fun q' :
        (ℝ × Matrix (Fin m) (Fin n) ℝ × (Fin (r + 1) → LevelSample m n)) × LevelSample m n ↦
        (q'.1.1, q'.1.2.1, Function.update q'.1.2.2 idx q'.2)) :=
  (continuous_fst.comp continuous_fst).prodMk <|
    (continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk <|
      continuous_pi fun j ↦ by
        by_cases hj : j = idx
        · subst hj; simp only [Function.update_self]; exact continuous_snd
        · simp only [Function.update_of_ne hj]
          exact (continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp continuous_fst))

private lemma zetaCascade_master {I₁ I₂ : Type*} [Fintype I₁] [Nonempty I₁]
    [Fintype I₂] [Nonempty I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s : ℝ) :
    ∀ (k : ℕ) (hk : k ≤ r),
      (∀ a b : ℝ, ∃ c C B : ℝ, 0 < c ∧ 0 < C ∧ 0 ≤ B ∧
        ∀ t ∈ Set.Icc a b, ∀ G U,
          c * Real.exp (-B * tailL1Norm k G U) ≤ zetaCascade x y p q mVec β s t k hk G U ∧
          zetaCascade x y p q mVec β s t k hk G U ≤ C * Real.exp (B * tailL1Norm k G U)) ∧
      Continuous (fun p' : ℝ × Matrix (Fin m) (Fin n) ℝ × (Fin (r + 1) → LevelSample m n) ↦
        zetaCascade x y p q mVec β s p'.1 k hk p'.2.1 p'.2.2) := by
  intro k; induction k with
  | zero =>
    intro hk; refine ⟨fun a b ↦ ?_, ?_⟩
    · obtain ⟨K, hK0, hK⟩ := abs_bilinearProcess_le_Icc (r := r) x y a b
      let B₀ : ℝ := |β| * K; let N₂ : ℝ := Fintype.card I₂; let N₁ : ℝ := Fintype.card I₁
      have hN₂ : 0 < N₂ := Nat.cast_pos.mpr Fintype.card_pos
      have hN₁ : 0 < N₁ := Nat.cast_pos.mpr Fintype.card_pos
      have hc₀ : 0 < N₂ ^ s := Real.rpow_pos_of_pos hN₂ s
      refine ⟨N₁ * N₂ ^ s, N₁ * N₂ ^ s, |s| * B₀, by positivity, by positivity, by positivity,
        fun t ht G U ↦ ?_⟩
      simp only [zetaCascade_zero, partitionZ_def]
      have hrow (i₁ : I₁) :
          N₂ ^ s * Real.exp (-(|s| * B₀) * tailL1Norm 0 G U) ≤
            (innerPartition x y β t G U i₁) ^ s ∧
          (innerPartition x y β t G U i₁) ^ s ≤
            N₂ ^ s * Real.exp ((|s| * B₀) * tailL1Norm 0 G U) := by
        have hC_lo : N₂ * Real.exp (-B₀ * tailL1Norm 0 G U) ≤ innerPartition x y β t G U i₁ := by
          simp only [innerPartition_def, boltzmannWeight_def]
          calc N₂ * Real.exp (-B₀ * tailL1Norm 0 G U)
              = ∑ _i₂ : I₂, Real.exp (-B₀ * tailL1Norm 0 G U) := by simp [N₂, Finset.sum_const]
            _ ≤ ∑ i₂ : I₂, Real.exp (β * bilinearProcess x y t G U i₁ i₂) :=
                Finset.sum_le_sum fun i₂ _ ↦ Real.exp_le_exp.mpr <| by
                  have hb := mul_le_mul_of_nonneg_left (hK t ht G U i₁ i₂) (abs_nonneg β)
                  rw [← abs_mul] at hb; linarith [(abs_le.mp hb).1]
        have hC_hi : innerPartition x y β t G U i₁ ≤ N₂ * Real.exp (B₀ * tailL1Norm 0 G U) := by
          simp only [innerPartition_def, boltzmannWeight_def]
          calc ∑ i₂ : I₂, Real.exp (β * bilinearProcess x y t G U i₁ i₂)
              ≤ ∑ _i₂ : I₂, Real.exp (B₀ * tailL1Norm 0 G U) :=
                Finset.sum_le_sum fun i₂ _ ↦ Real.exp_le_exp.mpr <| by
                  have hb := mul_le_mul_of_nonneg_left (hK t ht G U i₁ i₂) (abs_nonneg β)
                  rw [← abs_mul] at hb; linarith [(abs_le.mp hb).2]
            _ = N₂ * Real.exp (B₀ * tailL1Norm 0 G U) := by simp [N₂, Finset.sum_const]
        simpa using rpow_exp_bounds hN₂ hN₂ hC_lo hC_hi s
      refine ⟨?_, ?_⟩
      · calc N₁ * N₂ ^ s * Real.exp (-(|s| * B₀) * tailL1Norm 0 G U)
            = ∑ _i₁ : I₁, N₂ ^ s * Real.exp (-(|s| * B₀) * tailL1Norm 0 G U) := by
              simp [N₁, Finset.sum_const, mul_assoc]
          _ ≤ ∑ i₁ : I₁, (innerPartition x y β t G U i₁) ^ s :=
              Finset.sum_le_sum fun i₁ _ ↦ (hrow i₁).1
      · calc ∑ i₁ : I₁, (innerPartition x y β t G U i₁) ^ s
            ≤ ∑ _i₁ : I₁, N₂ ^ s * Real.exp ((|s| * B₀) * tailL1Norm 0 G U) :=
              Finset.sum_le_sum fun i₁ _ ↦ (hrow i₁).2
          _ = N₁ * N₂ ^ s * Real.exp ((|s| * B₀) * tailL1Norm 0 G U) := by
              simp [N₁, Finset.sum_const, mul_assoc]
    · simp only [zetaCascade_zero, partitionZ_def]
      have hbp := fun i₁ i₂ ↦ continuous_bilinearProcess (r := r) x y i₁ i₂
      have hC (i₁ : I₁) : Continuous (fun p' : ℝ × Matrix (Fin m) (Fin n) ℝ ×
          (Fin (r + 1) → LevelSample m n) ↦ innerPartition x y β p'.1 p'.2.1 p'.2.2 i₁) := by
        simp only [innerPartition_def, boltzmannWeight_def]; fun_prop
      have hrp (i₁ : I₁) : Continuous (fun p' : ℝ × Matrix (Fin m) (Fin n) ℝ ×
          (Fin (r + 1) → LevelSample m n) ↦ (innerPartition x y β p'.1 p'.2.1 p'.2.2 i₁) ^ s) :=
        Continuous.rpow_const (hC i₁) fun _ ↦ Or.inl (innerPartition_pos _ _ _ _ _ _ _).ne'
      fun_prop
  | succ k ih =>
    intro hk; obtain ⟨hbds, hcont⟩ := ih (Nat.le_of_succ_le hk)
    let idx : Fin (r + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
    let α : ℝ := mVec idx.succ / mVec idx.castSucc
    have hpos_k (t : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n) :
        0 < zetaCascade x y p q mVec β s t k (Nat.le_of_succ_le hk) G U := by
      obtain ⟨c, _, _, hc, _, _, h⟩ := hbds t t
      exact lt_of_lt_of_le (mul_pos hc (Real.exp_pos _)) (h t ⟨le_rfl, le_rfl⟩ G U).1
    have hcont_int : Continuous (fun q' :
        (ℝ × Matrix (Fin m) (Fin n) ℝ × (Fin (r + 1) → LevelSample m n)) × LevelSample m n ↦
        (zetaCascade x y p q mVec β s q'.1.1 k (Nat.le_of_succ_le hk) q'.1.2.1
          (Function.update q'.1.2.2 idx q'.2)) ^ α) :=
      Continuous.rpow_const (hcont.comp (continuous_update_triple idx)) fun _ ↦
        Or.inl (hpos_k _ _ _).ne'
    have hcont_uk (t : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n) :
        Continuous (fun uk : LevelSample m n ↦
          (zetaCascade x y p q mVec β s t k (Nat.le_of_succ_le hk) G
            (Function.update U idx uk)) ^ α) :=
      hcont_int.comp ((continuous_const (y := (t, G, U))).prodMk continuous_id)
    refine ⟨fun a b ↦ ?_, ?_⟩
    · obtain ⟨ck, Ck, Bk, hck, hCk, hBk, hk_ab⟩ := hbds a b
      let c' : ℝ := min (ck ^ α) (Ck ^ α); let C' : ℝ := max (ck ^ α) (Ck ^ α)
      let B' : ℝ := |α| * Bk
      have hc' : 0 < c' := lt_min (Real.rpow_pos_of_pos hck α) (Real.rpow_pos_of_pos hCk α)
      have hC' : 0 < C' := lt_of_lt_of_le (Real.rpow_pos_of_pos hck α) (le_max_left _ _)
      have hB' : 0 ≤ B' := mul_nonneg (abs_nonneg α) hBk
      let m_lo : ℝ := ∫ uk, Real.exp (-B' * levelL1Norm uk) ∂(levelMeasure m n p q idx)
      let m_hi : ℝ := ∫ uk, Real.exp (B' * levelL1Norm uk) ∂(levelMeasure m n p q idx)
      refine ⟨c' * m_lo, C' * m_hi, B', mul_pos hc' (integral_exp_levelL1Norm_pos p q idx (-B')),
        mul_pos hC' (integral_exp_levelL1Norm_pos p q idx B'), hB', fun t ht G U ↦ ?_⟩
      rw [zetaCascade_succ]
      have hpw (uk : LevelSample m n) :
          (c' * Real.exp (-B' * tailL1Norm (k + 1) G U)) * Real.exp (-B' * levelL1Norm uk) ≤
            (zetaCascade x y p q mVec β s t k (Nat.le_of_succ_le hk) G
              (Function.update U idx uk)) ^ α ∧
          (zetaCascade x y p q mVec β s t k (Nat.le_of_succ_le hk) G
              (Function.update U idx uk)) ^ α ≤
            (C' * Real.exp (B' * tailL1Norm (k + 1) G U)) * Real.exp (B' * levelL1Norm uk) := by
        have hstep := rpow_exp_bounds hck hCk (hk_ab t ht G (Function.update U idx uk)).1
          (hk_ab t ht G (Function.update U idx uk)).2 α
        rw [tailL1Norm_update_eq (rfl : idx.1 = k)] at hstep
        simpa [c', C', B', mul_add, Real.exp_add, mul_assoc] using hstep
      have hint_mid : Integrable (fun uk ↦
          (zetaCascade x y p q mVec β s t k (Nat.le_of_succ_le hk) G
            (Function.update U idx uk)) ^ α) (levelMeasure m n p q idx) := by
        refine ((integrable_exp_levelL1Norm p q idx B').const_mul
          (C' * Real.exp (B' * tailL1Norm (k + 1) G U))).mono'
          (hcont_uk t G U).aestronglyMeasurable (ae_of_all _ fun uk ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (hpos_k _ _ _) α)]
        exact (hpw uk).2
      refine ⟨?_, ?_⟩
      · calc c' * m_lo * Real.exp (-B' * tailL1Norm (k + 1) G U)
            = ∫ uk, (c' * Real.exp (-B' * tailL1Norm (k + 1) G U)) *
                Real.exp (-B' * levelL1Norm uk) ∂(levelMeasure m n p q idx) := by
              rw [integral_const_mul]; ring
          _ ≤ _ := integral_mono
              ((integrable_exp_levelL1Norm p q idx (-B')).const_mul _) hint_mid fun uk ↦ (hpw uk).1
      · calc _ ≤ ∫ uk, (C' * Real.exp (B' * tailL1Norm (k + 1) G U)) *
                Real.exp (B' * levelL1Norm uk) ∂(levelMeasure m n p q idx) :=
              integral_mono hint_mid
                ((integrable_exp_levelL1Norm p q idx B').const_mul _) fun uk ↦ (hpw uk).2
          _ = C' * m_hi * Real.exp (B' * tailL1Norm (k + 1) G U) := by
              rw [integral_const_mul]; ring
    · rw [continuous_iff_continuousAt]; intro x₀
      obtain ⟨ck, Ck, Bk, hck, hCk, hBk, hk_loc⟩ := hbds (x₀.1 - 1) (x₀.1 + 1)
      let C' : ℝ := max (ck ^ α) (Ck ^ α); let B' : ℝ := |α| * Bk
      have hB' : 0 ≤ B' := mul_nonneg (abs_nonneg α) hBk
      have hC' : 0 < C' := lt_of_lt_of_le (Real.rpow_pos_of_pos hck α) (le_max_left _ _)
      let L₀ : ℝ := tailL1Norm (k + 1) x₀.2.1 x₀.2.2 + 1
      let bound : LevelSample m n → ℝ :=
        fun uk ↦ (C' * Real.exp (B' * L₀)) * Real.exp (B' * levelL1Norm uk)
      have hnhds : ∀ᶠ x : ℝ × Matrix (Fin m) (Fin n) ℝ × (Fin (r + 1) → LevelSample m n) in 𝓝 x₀,
          x.1 ∈ Set.Icc (x₀.1 - 1) (x₀.1 + 1) ∧ tailL1Norm (k + 1) x.2.1 x.2.2 ≤ L₀ :=
        (continuous_fst.continuousAt.eventually (Icc_mem_nhds (by linarith) (by linarith))).and
          (((continuous_tailL1Norm (k + 1)).comp continuous_snd).continuousAt.eventually
            (Iic_mem_nhds (by simp [L₀])))
      have hFun : (fun p' : ℝ × Matrix (Fin m) (Fin n) ℝ × (Fin (r + 1) → LevelSample m n) ↦
          zetaCascade x y p q mVec β s p'.1 (k + 1) hk p'.2.1 p'.2.2) =
          fun p' ↦ ∫ uk, (zetaCascade x y p q mVec β s p'.1 k (Nat.le_of_succ_le hk) p'.2.1
            (Function.update p'.2.2 idx uk)) ^ α ∂(levelMeasure m n p q idx) := by
        ext p'; exact zetaCascade_succ _ _ _ _ _ _ _ _ _ _ _ _
      rw [hFun]
      refine continuousAt_of_dominated (bound := bound)
        (Eventually.of_forall fun x ↦ (hcont_uk x.1 x.2.1 x.2.2).aestronglyMeasurable)
        (hnhds.mono fun x hx ↦ ae_of_all _ fun uk ↦ ?_)
        ((integrable_exp_levelL1Norm p q idx B').const_mul (C' * Real.exp (B' * L₀)))
        (ae_of_all _ fun uk ↦
          (hcont_int.comp (continuous_id.prodMk continuous_const)).continuousAt)
      rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (hpos_k _ _ _) α)]
      have hstep := (rpow_exp_bounds hck hCk
        (hk_loc x.1 hx.1 x.2.1 (Function.update x.2.2 idx uk)).1
        (hk_loc x.1 hx.1 x.2.1 (Function.update x.2.2 idx uk)).2 α).2
      rw [tailL1Norm_update_eq (rfl : idx.1 = k)] at hstep
      refine hstep.trans ?_
      have hexp : Real.exp (B' * tailL1Norm (k + 1) x.2.1 x.2.2) ≤ Real.exp (B' * L₀) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hB')
      simpa only [C', B', bound, mul_add, Real.exp_add, mul_assoc] using
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hC'.le)
          (Real.exp_pos (B' * levelL1Norm uk)).le

/-- Two-sided exponential envelope bounds on `zetaCascade` uniformly over `t ∈ Set.Icc a b`. -/
theorem zetaCascade_exp_bounds_Icc_gen {I₁ I₂ : Type*} [Fintype I₁] [Nonempty I₁]
    [Fintype I₂] [Nonempty I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s : ℝ) (k : ℕ) (hk : k ≤ r) (a b : ℝ) :
    ∃ c C B : ℝ, 0 < c ∧ 0 < C ∧ 0 ≤ B ∧ ∀ t ∈ Set.Icc a b, ∀ G U,
      c * Real.exp (-B * tailL1Norm k G U) ≤ zetaCascade x y p q mVec β s t k hk G U ∧
      zetaCascade x y p q mVec β s t k hk G U ≤ C * Real.exp (B * tailL1Norm k G U) :=
  (zetaCascade_master x y p q mVec β s k hk).1 a b

/-- Two-sided exponential envelope bounds on `zetaCascade` uniformly over `t ∈ Set.Icc 0 1`. -/
theorem zetaCascade_exp_bounds_Icc {I₁ I₂ : Type*} [Fintype I₁] [Nonempty I₁]
    [Fintype I₂] [Nonempty I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s : ℝ) (k : ℕ) (hk : k ≤ r) :
    ∃ c C B : ℝ, 0 < c ∧ 0 < C ∧ 0 ≤ B ∧ ∀ t ∈ Set.Icc 0 1, ∀ G U,
      c * Real.exp (-B * tailL1Norm k G U) ≤ zetaCascade x y p q mVec β s t k hk G U ∧
      zetaCascade x y p q mVec β s t k hk G U ≤ C * Real.exp (B * tailL1Norm k G U) :=
  zetaCascade_exp_bounds_Icc_gen x y p q mVec β s k hk 0 1

/-- Two-sided exponential envelope bounds on `zetaCascade` at an arbitrary fixed `t : ℝ`. -/
theorem zetaCascade_exp_bounds {I₁ I₂ : Type*} [Fintype I₁] [Nonempty I₁]
    [Fintype I₂] [Nonempty I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) (k : ℕ) (hk : k ≤ r) :
    ∃ c C B : ℝ, 0 < c ∧ 0 < C ∧ 0 ≤ B ∧ ∀ G U,
      c * Real.exp (-B * tailL1Norm k G U) ≤ zetaCascade x y p q mVec β s t k hk G U ∧
      zetaCascade x y p q mVec β s t k hk G U ≤ C * Real.exp (B * tailL1Norm k G U) := by
  obtain ⟨c, C, B, hc, hC, hB, h⟩ := zetaCascade_exp_bounds_Icc_gen x y p q mVec β s k hk t t
  exact ⟨c, C, B, hc, hC, hB, fun G U ↦ h t ⟨le_rfl, le_rfl⟩ G U⟩

/-- Strict positivity of `zetaCascade` at every cascade level and every `t : ℝ`. -/
theorem zetaCascade_pos {I₁ I₂ : Type*} [Fintype I₁] [Nonempty I₁]
    [Fintype I₂] [Nonempty I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) (k : ℕ) (hk : k ≤ r)
    (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n) :
    0 < zetaCascade x y p q mVec β s t k hk G U := by
  obtain ⟨c, _, _, hc, _, _, h⟩ := zetaCascade_exp_bounds x y p q mVec β s t k hk
  exact lt_of_lt_of_le (mul_pos hc (Real.exp_pos _)) (h G U).1

/-- Joint continuity of `zetaCascade` in `(t, G, U)`. -/
theorem continuous_zetaCascade {I₁ I₂ : Type*} [Fintype I₁] [Nonempty I₁]
    [Fintype I₂] [Nonempty I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s : ℝ) (k : ℕ) (hk : k ≤ r) :
    Continuous (fun p' : ℝ × Matrix (Fin m) (Fin n) ℝ × (Fin (r + 1) → LevelSample m n) ↦
      zetaCascade x y p q mVec β s p'.1 k hk p'.2.1 p'.2.2) :=
  (zetaCascade_master x y p q mVec β s k hk).2

/-- Updating an auxiliary level strictly below `k` leaves `zetaCascade` at level `k` unchanged. -/
theorem zetaCascade_update_of_lt {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) {k : ℕ} (hk : k ≤ r)
    {idx : Fin (r + 1)} (h : idx.1 < k)
    (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n) (uk : LevelSample m n) :
    zetaCascade x y p q mVec β s t k hk G (Function.update U idx uk) =
      zetaCascade x y p q mVec β s t k hk G U := by
  induction k generalizing U with
  | zero => omega
  | succ k ih =>
    rw [zetaCascade_succ, zetaCascade_succ]
    refine integral_congr_ae (ae_of_all _ fun uk' ↦ ?_)
    dsimp only; congr 1
    by_cases hEq : idx = ⟨k, Nat.lt_succ_of_lt hk⟩
    · rw [← hEq, Function.update_idem]
    · have hlt : idx.1 < k := by
        have hne : idx.1 ≠ k := fun hv ↦ hEq (Fin.ext hv)
        omega
      rw [Function.update_comm hEq]
      exact ih (Nat.le_of_succ_le hk) hlt (Function.update U ⟨k, Nat.lt_succ_of_lt hk⟩ uk')

end Papers.arxiv_2311_18092
