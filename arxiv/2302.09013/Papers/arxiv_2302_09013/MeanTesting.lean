module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Cassandra Marcussen, "Uniformity
   Testing over Hypergrids with Subcube Conditioning", arXiv:2302.09013 (v2),
   https://arxiv.org/abs/2302.09013. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09013.SampleCombinators

/-!
# Boolean Hypercube Mean Testing

Unconditional Boolean hypercube mean vector API and the quadratic-U-statistic mean tester for
Xi Chen and Cassandra Marcussen, *"Uniformity Testing over Hypergrids with Subcube Conditioning"*
(`arXiv:2302.09013v2`), Section 5 (`main.tex:1426-1448`):

- **Boolean hypercube mean vector**: sign encoding `zmodTwoSign`, `cubeCoordMean`, `cubeMeanNormSq`,
  `cubeMeanNorm`, and `biasNormSq_eq_two_mul_cubeMeanNormSq`.
- **Unconditional Boolean hypercube mean tester**: `innerSign`, `meanTesterSampleCount`,
  `meanTesterAlg`, and `meanTester_performance` (`400 * ⌈max (1 / (ε² √n)) (1 / ε)⌉₊` samples,
  distinguishing uniform from `ε √n ≤ ‖μ(p)‖₂`).

## Main declarations

- `Papers.arxiv_2302_09013.zmodTwoSign`, `Papers.arxiv_2302_09013.cubeCoordMean`,
  `Papers.arxiv_2302_09013.cubeMeanNormSq`, `Papers.arxiv_2302_09013.cubeMeanNorm`,
  `Papers.arxiv_2302_09013.biasNormSq_eq_two_mul_cubeMeanNormSq`
- `Papers.arxiv_2302_09013.innerSign`, `Papers.arxiv_2302_09013.meanTesterSampleCount`,
  `Papers.arxiv_2302_09013.meanTesterAlg`, `Papers.arxiv_2302_09013.meanTester_performance`

## Source correspondence

- Section 5 (`main.tex:1426-1448`): `cubeCoordMean`, `cubeMeanNorm`,
  `meanTesterAlg`, `meanTester_performance`.

## Formalization Notes

In `main.tex:1446`, the soundness threshold over $\{-1, 1\}^n$ is
written $\|\mu(p)\|_2 \ge \epsilon$ with sample complexity $O(\max\{1/(\epsilon^2\sqrt{n}),
1/\epsilon\})$, omitting the factor $\sqrt{n}$ in $\|\mu(p)\|_2 \ge \epsilon\sqrt{n}$ used in
`main.tex:1508`. The repaired statement `ε * √n ≤ cubeMeanNorm p` is proved unconditionally below,
and the counterexample to the unscaled statement is formalized in `ErrataCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2302_09013

open Finset ProbabilityTheory
open scoped BigOperators

/-! ### 1. Boolean hypercube sign encoding and mean vector -/

section BooleanHypercubeMean

/-- Sign encoding of $\mathbb{Z}_2$ into $\{\pm 1\} \subset \mathbb{R}$ ($1 \mapsto 1$,
$0 \mapsto -1$). -/
def zmodTwoSign (b : ZMod 2) : ℝ :=
  if b = 1 then 1 else -1

lemma zmodTwoSign_def (b : ZMod 2) :
    zmodTwoSign b = if b = 1 then 1 else -1 := by rfl

@[simp, grind =]
lemma zmodTwoSign_zero : zmodTwoSign 0 = -1 := by
  rw [zmodTwoSign_def, ite_eq_right_iff]; intro h; cases h

@[simp, grind =]
lemma zmodTwoSign_one : zmodTwoSign 1 = 1 := by
  rw [zmodTwoSign_def, ite_eq_left_iff]; intro h; exact absurd rfl h

@[simp]
lemma sq_zmodTwoSign (b : ZMod 2) : (zmodTwoSign b) ^ 2 = 1 := by
  rw [zmodTwoSign_def]
  split_ifs <;> norm_num

@[simp]
lemma abs_zmodTwoSign (b : ZMod 2) : |zmodTwoSign b| = 1 := by
  rw [zmodTwoSign_def]
  split_ifs <;> norm_num

/-- Coordinate mean $\mu_i(p) = \Pr_{x \sim p}[x_i = 1] - \Pr_{x \sim p}[x_i = 0]$ over
$\mathbb{Z}_2^\iota$. -/
noncomputable def cubeCoordMean {ι : Type*}
    (p : PMF (Hypergrid (fun _ : ι ↦ 2))) (i : ι) : ℝ :=
  coordMarginal p i 1 - coordMarginal p i 0

lemma cubeCoordMean_def {ι : Type*}
    (p : PMF (Hypergrid (fun _ : ι ↦ 2))) (i : ι) :
    cubeCoordMean p i = coordMarginal p i 1 - coordMarginal p i 0 := by rfl

lemma cubeCoordMean_eq_expectPMF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : PMF (Hypergrid (fun _ : ι ↦ 2))) (i : ι) :
    cubeCoordMean p i = expectPMF p (fun x ↦ zmodTwoSign (x i)) := by
  rw [← expectPMF_map p (fun x : Hypergrid (fun _ : ι ↦ 2) ↦ x i) zmodTwoSign, expectPMF_def]
  have h2 : ∑ x : ZMod 2, (p.map (fun x : Hypergrid (fun _ : ι ↦ 2) ↦ x i)).toProbDist x *
      zmodTwoSign x =
      (p.map (fun x : Hypergrid (fun _ : ι ↦ 2) ↦ x i)).toProbDist 0 * zmodTwoSign 0 +
      (p.map (fun x : Hypergrid (fun _ : ι ↦ 2) ↦ x i)).toProbDist 1 * zmodTwoSign 1 :=
    Fin.sum_univ_two _
  rw [h2, zmodTwoSign_zero, zmodTwoSign_one, cubeCoordMean_def, coordMarginal_def,
    coordMarginal_def]
  ring

lemma abs_cubeCoordMean_le_one {ι : Type*}
    (p : PMF (Hypergrid (fun _ : ι ↦ 2))) (i : ι) :
    |cubeCoordMean p i| ≤ 1 := by
  have hsum : coordMarginal p i 0 + coordMarginal p i 1 = 1 :=
    (Fin.sum_univ_two (fun b : ZMod 2 ↦ coordMarginal p i b)).symm.trans (sum_coordMarginal p i)
  have h0 := coordMarginal_nonneg p i 0
  have h1 := coordMarginal_nonneg p i 1
  rw [cubeCoordMean_def, abs_le]
  exact ⟨by linarith, by linarith⟩

@[simp]
lemma cubeCoordMean_uniform {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    cubeCoordMean (uniformPMF (Hypergrid (fun _ : ι ↦ 2))) i = 0 := by
  simp [cubeCoordMean_def, coordMarginal_uniform]

/-- Squared Euclidean norm $\sum_{i \in \iota} \mu_i(p)^2$ of the Boolean hypercube mean vector. -/
noncomputable def cubeMeanNormSq {ι : Type*} [Fintype ι]
    (p : PMF (Hypergrid (fun _ : ι ↦ 2))) : ℝ :=
  ∑ i : ι, (cubeCoordMean p i) ^ 2

lemma cubeMeanNormSq_def {ι : Type*} [Fintype ι]
    (p : PMF (Hypergrid (fun _ : ι ↦ 2))) :
    cubeMeanNormSq p = ∑ i : ι, (cubeCoordMean p i) ^ 2 := by rfl

/-- Euclidean norm $\sqrt{\sum_{i \in \iota} \mu_i(p)^2}$ of the Boolean hypercube mean vector. -/
noncomputable def cubeMeanNorm {ι : Type*} [Fintype ι]
    (p : PMF (Hypergrid (fun _ : ι ↦ 2))) : ℝ :=
  √(cubeMeanNormSq p)

lemma cubeMeanNorm_def {ι : Type*} [Fintype ι]
    (p : PMF (Hypergrid (fun _ : ι ↦ 2))) :
    cubeMeanNorm p = √(cubeMeanNormSq p) := by rfl

lemma cubeMeanNormSq_nonneg {ι : Type*} [Fintype ι]
    (p : PMF (Hypergrid (fun _ : ι ↦ 2))) : 0 ≤ cubeMeanNormSq p :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma cubeMeanNorm_nonneg {ι : Type*} [Fintype ι]
    (p : PMF (Hypergrid (fun _ : ι ↦ 2))) : 0 ≤ cubeMeanNorm p :=
  Real.sqrt_nonneg _

@[simp]
lemma sq_cubeMeanNorm {ι : Type*} [Fintype ι]
    (p : PMF (Hypergrid (fun _ : ι ↦ 2))) : (cubeMeanNorm p) ^ 2 = cubeMeanNormSq p :=
  Real.sq_sqrt (cubeMeanNormSq_nonneg p)

lemma cubeMeanNorm_le_sqrt_card {ι : Type*} [Fintype ι]
    (p : PMF (Hypergrid (fun _ : ι ↦ 2))) :
    cubeMeanNorm p ≤ √(Fintype.card ι : ℝ) := by
  refine Real.sqrt_le_sqrt ?_
  calc cubeMeanNormSq p
      ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        have h := abs_cubeCoordMean_le_one p i
        nlinarith [abs_nonneg (cubeCoordMean p i), sq_abs (cubeCoordMean p i)]
    _ = (Fintype.card ι : ℝ) := by simp

/-- On $\mathbb{Z}_2^\iota$, `biasNormSq p = 2 * cubeMeanNormSq p`. -/
theorem biasNormSq_eq_two_mul_cubeMeanNormSq {ι : Type*} [Fintype ι]
    (p : PMF (Hypergrid (fun _ : ι ↦ 2))) :
    biasNormSq p = 2 * cubeMeanNormSq p := by
  rw [biasNormSq_def, cubeMeanNormSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsum : coordMarginal p i 0 + coordMarginal p i 1 = 1 :=
    (Fin.sum_univ_two (fun b : ZMod 2 ↦ coordMarginal p i b)).symm.trans (sum_coordMarginal p i)
  have hsum' : coordMarginal p i 1 + coordMarginal p i 0 = 1 := by linarith
  have h2 (f : ZMod 2 → ℝ) : ∑ x : ZMod 2, f x = f 0 + f 1 := Fin.sum_univ_two _
  rw [h2, h2, h2]
  simp only [coordBias_self, coordBias_def, hsum, hsum', div_one, cubeCoordMean_def]
  ring

end BooleanHypercubeMean

/-! ### 2. Unconditional Boolean hypercube mean tester (`meanTesterAlg`) -/

section MeanTester

/-- Inner product $\langle x, y \rangle = \sum_{i \in \iota} z_i(x) z_i(y)$ of the $\{\pm 1\}$
vectors corresponding to $x, y \in \mathbb{Z}_2^\iota$. -/
def innerSign {ι : Type*} [Fintype ι] (x y : Hypergrid (fun _ : ι ↦ 2)) : ℝ :=
  ∑ i : ι, zmodTwoSign (x i) * zmodTwoSign (y i)

lemma innerSign_comm {ι : Type*} [Fintype ι] (x y : Hypergrid (fun _ : ι ↦ 2)) :
    innerSign x y = innerSign y x :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

lemma abs_innerSign_le {ι : Type*} [Fintype ι] (x y : Hypergrid (fun _ : ι ↦ 2)) :
    |innerSign x y| ≤ (Fintype.card ι : ℝ) := by
  calc |innerSign x y|
      ≤ ∑ i : ι, |zmodTwoSign (x i) * zmodTwoSign (y i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _i : ι, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
        rw [abs_mul, abs_zmodTwoSign, abs_zmodTwoSign, mul_one]
    _ = (Fintype.card ι : ℝ) := by simp

/-- Batch size used by `meanTesterAlg` for Boolean hypercube mean testing at tolerance `ε`. -/
noncomputable def meanTesterSampleCount {ι : Type*} [Fintype ι] (ε : ℝ) : ℕ :=
  let ε₀ := min (max ε 0) 1
  max 40 ⌈400 * max (1 / (ε₀ ^ 2 * √(Fintype.card ι : ℝ))) (1 / ε₀)⌉₊

/-- Unconditional Boolean hypercube mean tester (`\textsc{MeanTester}`, Theorem 12 /
`\label{mainfromprevious}`) using pairwise inner-product U-statistics $Z$ and $W$. -/
noncomputable def meanTesterAlg {ι : Type*} [Fintype ι] (ε : ℝ) :
    SampleAlg (Hypergrid (fun _ : ι ↦ 2)) :=
  let ε₀ := min (max ε 0) 1
  let N := meanTesterSampleCount (ι := ι) ε
  SampleAlg.ofBatch N fun xs ↦
    decide (uStat (fun x y ↦ (innerSign x y) ^ 2) xs ≤ 2 * (Fintype.card ι : ℝ) ∧
      uStat innerSign xs < (1 / 2 : ℝ) * ε₀ ^ 2 * (Fintype.card ι : ℝ))

private lemma expectPMF_uniform_flip_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (f : Hypergrid (fun _ : ι ↦ 2) → ℝ)
    (hf : ∀ x, f (coordUpdate x i (x i + 1)) = -f x) :
    expectPMF (uniformPMF (Hypergrid (fun _ : ι ↦ 2))) f = 0 := by
  let σ : Hypergrid (fun _ : ι ↦ 2) ≃ Hypergrid (fun _ : ι ↦ 2) :=
    { toFun := fun x ↦ coordUpdate x i (x i + 1)
      invFun := fun x ↦ coordUpdate x i (x i + 1)
      left_inv := fun x ↦ by
        ext j; by_cases hj : j = i
        · subst hj
          simp only [coordUpdate_same]
          rw [add_assoc, show (1 + 1 : ZMod 2) = 0 by decide, add_zero]
        · simp [coordUpdate_of_ne, hj]
      right_inv := fun x ↦ by
        ext j; by_cases hj : j = i
        · subst hj
          simp only [coordUpdate_same]
          rw [add_assoc, show (1 + 1 : ZMod 2) = 0 by decide, add_zero]
        · simp [coordUpdate_of_ne, hj] }
  have hsum : expectPMF (uniformPMF (Hypergrid (fun _ : ι ↦ 2))) f =
      expectPMF (uniformPMF (Hypergrid (fun _ : ι ↦ 2))) (fun x ↦ -f x) := by
    rw [expectPMF_def, expectPMF_def, ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [toProbDist_uniformPMF, toProbDist_uniformPMF]
    change _ * f (coordUpdate x i (x i + 1)) = _ * (-f x)
    rw [hf x]
  rw [expectPMF_def, expectPMF_def] at hsum
  have hneg : ∑ x : Hypergrid (fun _ : ι ↦ 2),
      (uniformPMF (Hypergrid (fun _ : ι ↦ 2))).toProbDist x * (-f x) =
      -expectPMF (uniformPMF (Hypergrid (fun _ : ι ↦ 2))) f := by
    rw [expectPMF_def, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [← expectPMF_def] at hsum
  linarith

private lemma zmodTwoSign_add_one (b : ZMod 2) :
    zmodTwoSign (b + 1) = -zmodTwoSign b := by
  fin_cases b
  · change zmodTwoSign (0 + 1) = -zmodTwoSign 0
    simp
  · change zmodTwoSign (1 + 1) = -zmodTwoSign 1
    rw [show (1 + 1 : ZMod 2) = 0 by decide]
    simp

private lemma expectPMF_uniform_innerSign_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : Hypergrid (fun _ : ι ↦ 2)) :
    expectPMF (uniformPMF (Hypergrid (fun _ : ι ↦ 2))) (fun y ↦ (innerSign x y) ^ 2) =
      (Fintype.card ι : ℝ) := by
  have hexp (y : Hypergrid (fun _ : ι ↦ 2)) : (innerSign x y) ^ 2 =
      ∑ i : ι, ∑ j : ι, zmodTwoSign (x i) * zmodTwoSign (x j) *
        (zmodTwoSign (y i) * zmodTwoSign (y j)) := by
    dsimp [innerSign]; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexp, expectPMF_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ i : ι, ∑ y : Hypergrid (fun _ : ι ↦ 2), ∑ j : ι,
        (uniformPMF _).toProbDist y *
          (zmodTwoSign (x i) * zmodTwoSign (x j) * (zmodTwoSign (y i) * zmodTwoSign (y j)))
      = ∑ i : ι, ∑ j : ι, zmodTwoSign (x i) * zmodTwoSign (x j) *
          expectPMF (uniformPMF (Hypergrid (fun _ : ι ↦ 2)))
            (fun y ↦ zmodTwoSign (y i) * zmodTwoSign (y j)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [expectPMF_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ by ring
    _ = ∑ _i : ι, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · have h1 (y : Hypergrid (fun _ : ι ↦ 2)) :
              zmodTwoSign (y i) * zmodTwoSign (y i) = 1 := by
            rw [← sq, sq_zmodTwoSign]
          simp_rw [h1, expectPMF_const, mul_one]
        · intro j _ hji
          have h0 : expectPMF (uniformPMF (Hypergrid (fun _ : ι ↦ 2)))
              (fun y ↦ zmodTwoSign (y i) * zmodTwoSign (y j)) = 0 := by
            refine expectPMF_uniform_flip_zero i _ fun y ↦ ?_
            rw [coordUpdate_same, coordUpdate_of_ne y _ hji, zmodTwoSign_add_one]
            ring
          rw [h0, mul_zero]
        · intro hi; exact absurd (mem_univ i) hi
    _ = (Fintype.card ι : ℝ) := by simp

private lemma expectPMF_uniform_innerSign_pow_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : Hypergrid (fun _ : ι ↦ 2)) :
    expectPMF (uniformPMF (Hypergrid (fun _ : ι ↦ 2))) (fun y ↦ (innerSign x y) ^ 4) ≤
      3 * (Fintype.card ι : ℝ) ^ 2 := by
  have hsq : ∀ y, (innerSign x y) ^ 2 = (Fintype.card ι : ℝ) +
      ∑ i : ι, ∑ j ∈ univ.filter (fun j ↦ j ≠ i),
        zmodTwoSign (x i) * zmodTwoSign (x j) * zmodTwoSign (y i) * zmodTwoSign (y j) := by
    intro y
    have hdiag : ∑ i : ι, zmodTwoSign (x i) * zmodTwoSign (x i) *
        (zmodTwoSign (y i) * zmodTwoSign (y i)) = (Fintype.card ι : ℝ) := by
      have h1 (i : ι) : zmodTwoSign (x i) * zmodTwoSign (x i) *
          (zmodTwoSign (y i) * zmodTwoSign (y i)) = 1 := by
        have hx := sq_zmodTwoSign (x i); have hy := sq_zmodTwoSign (y i)
        nlinarith [sq (zmodTwoSign (x i)), sq (zmodTwoSign (y i))]
      simp [h1]
    dsimp [innerSign]; rw [sq, Finset.sum_mul]
    calc ∑ i : ι, zmodTwoSign (x i) * zmodTwoSign (y i) *
          ∑ j : ι, zmodTwoSign (x j) * zmodTwoSign (y j)
        = ∑ i : ι, ∑ j : ι, zmodTwoSign (x i) * zmodTwoSign (x j) *
            (zmodTwoSign (y i) * zmodTwoSign (y j)) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : ι, (zmodTwoSign (x i) * zmodTwoSign (x i) *
              (zmodTwoSign (y i) * zmodTwoSign (y i)) +
            ∑ j ∈ univ.filter (fun j ↦ j ≠ i), zmodTwoSign (x i) * zmodTwoSign (x j) *
              (zmodTwoSign (y i) * zmodTwoSign (y j))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.add_sum_erase univ _ (mem_univ i)]
          congr 1; refine Finset.sum_congr (by ext j; simp [ne_comm]) fun _ _ ↦ rfl
      _ = _ := by
          rw [Finset.sum_add_distrib, hdiag]; congr 1
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  let n : ℝ := (Fintype.card ι : ℝ)
  let R : Hypergrid (fun _ : ι ↦ 2) → ℝ := fun y ↦
    ∑ i : ι, ∑ j ∈ univ.filter (fun j ↦ j ≠ i),
      zmodTwoSign (x i) * zmodTwoSign (x j) * zmodTwoSign (y i) * zmodTwoSign (y j)
  have hER : expectPMF (uniformPMF (Hypergrid (fun _ : ι ↦ 2))) R = 0 := by
    have h1 := expectPMF_uniform_innerSign_sq x
    have hpt : (fun y ↦ (innerSign x y) ^ 2) = fun y ↦ n + R y := by ext y; exact hsq y
    rw [hpt, expectPMF_add, expectPMF_const] at h1; linarith
  have hER2 : expectPMF (uniformPMF (Hypergrid (fun _ : ι ↦ 2))) (fun y ↦ (R y) ^ 2) ≤
      2 * n ^ 2 := by
    let term (i j : ι) (y : Hypergrid (fun _ : ι ↦ 2)) : ℝ :=
      zmodTwoSign (x i) * zmodTwoSign (x j) * zmodTwoSign (y i) * zmodTwoSign (y j)
    have hR2 (y : Hypergrid (fun _ : ι ↦ 2)) : (R y) ^ 2 =
        ∑ i₁ : ι, ∑ j₁ ∈ univ.filter (fun j ↦ j ≠ i₁),
          ∑ i₂ : ι, ∑ j₂ ∈ univ.filter (fun j ↦ j ≠ i₂), term i₁ j₁ y * term i₂ j₂ y := by
      dsimp [R, term]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      exact Finset.mul_sum _ _ _
    simp_rw [hR2, expectPMF_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ i₁ : ι, ∑ y : Hypergrid (fun _ : ι ↦ 2), ∑ j₁ ∈ univ.filter (fun j ↦ j ≠ i₁),
          ∑ i₂ : ι, ∑ j₂ ∈ univ.filter (fun j ↦ j ≠ i₂),
            (uniformPMF _).toProbDist y * (term i₁ j₁ y * term i₂ j₂ y)
        = ∑ i₁ : ι, ∑ j₁ ∈ univ.filter (fun j ↦ j ≠ i₁),
          ∑ i₂ : ι, ∑ j₂ ∈ univ.filter (fun j ↦ j ≠ i₂),
            expectPMF (uniformPMF (Hypergrid (fun _ : ι ↦ 2)))
              (fun y ↦ term i₁ j₁ y * term i₂ j₂ y) := by
          refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₂ _ ↦ (expectPMF_def _ _).symm
      _ ≤ ∑ _i₁ : ι, ∑ _j₁ ∈ univ.filter (fun j ↦ j ≠ _i₁), (2 : ℝ) := by
          refine Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun j₁ hj₁ ↦ ?_
          have hne1 : j₁ ≠ i₁ := (Finset.mem_filter.mp hj₁).2
          let S₂ : Finset (ι × ι) := {(i₁, j₁), (j₁, i₁)}
          have hzero : ∀ i₂ j₂, j₂ ≠ i₂ → (i₂, j₂) ∉ S₂ →
              expectPMF (uniformPMF (Hypergrid (fun _ : ι ↦ 2)))
                (fun y ↦ term i₁ j₁ y * term i₂ j₂ y) = 0 := by
            intro i₂ j₂ hne2 hnot
            have hflip_one (u v c d : ι) (huv : u ≠ v) (hvc : v ≠ c) (hvd : v ≠ d) :
                expectPMF (uniformPMF (Hypergrid (fun _ : ι ↦ 2)))
                  (fun y ↦ term u v y * term c d y) = 0 := by
              refine expectPMF_uniform_flip_zero v _ fun y ↦ ?_
              simp only [term]
              rw [coordUpdate_same, coordUpdate_of_ne y _ huv, coordUpdate_of_ne y _ hvc.symm,
                coordUpdate_of_ne y _ hvd.symm, zmodTwoSign_add_one]
              ring
            by_cases h2disj : j₁ ≠ i₂ ∧ j₁ ≠ j₂
            · exact hflip_one i₁ j₁ i₂ j₂ hne1.symm h2disj.1 h2disj.2
            · by_cases h1disj : i₁ ≠ i₂ ∧ i₁ ≠ j₂
              · have hrew : (fun y ↦ term i₁ j₁ y * term i₂ j₂ y) =
                    fun y ↦ term j₁ i₁ y * term i₂ j₂ y := by
                  ext y; dsimp [term]; ring
                rw [hrew]
                exact hflip_one j₁ i₁ i₂ j₂ hne1 h1disj.1 h1disj.2
              · exfalso
                have h2mem : j₁ = i₂ ∨ j₁ = j₂ := by
                  by_contra hcon; exact h2disj ⟨fun h ↦ hcon (.inl h), fun h ↦ hcon (.inr h)⟩
                have h1mem : i₁ = i₂ ∨ i₁ = j₂ := by
                  by_contra hcon; exact h1disj ⟨fun h ↦ hcon (.inl h), fun h ↦ hcon (.inr h)⟩
                rcases h1mem with h1 | h1 <;> rcases h2mem with h2 | h2
                · exact hne1 (h2.trans h1.symm)
                · exact hnot (Finset.mem_insert.mpr (.inl (Prod.ext h1.symm h2.symm)))
                · exact hnot (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr
                    (Prod.ext h2.symm h1.symm))))
                · exact hne1 (h2.trans h1.symm)
          have hle1 (i₂ j₂ : ι) :
              expectPMF (uniformPMF (Hypergrid (fun _ : ι ↦ 2)))
                (fun y ↦ term i₁ j₁ y * term i₂ j₂ y) ≤ 1 := by
            refine expectPMF_le_of_le _ fun y ↦ ?_
            have ht (u v : ι) : |term u v y| = 1 := by
              simp [term, abs_mul, abs_zmodTwoSign]
            nlinarith [le_abs_self (term i₁ j₁ y * term i₂ j₂ y),
              abs_mul (term i₁ j₁ y) (term i₂ j₂ y), ht i₁ j₁, ht i₂ j₂]
          calc ∑ i₂ : ι, ∑ j₂ ∈ univ.filter (fun j ↦ j ≠ i₂),
                expectPMF (uniformPMF (Hypergrid (fun _ : ι ↦ 2)))
                  (fun y ↦ term i₁ j₁ y * term i₂ j₂ y)
              = ∑ q ∈ S₂, expectPMF (uniformPMF (Hypergrid (fun _ : ι ↦ 2)))
                  (fun y ↦ term i₁ j₁ y * term q.1 q.2 y) := by
                rw [Finset.sum_sigma' (s := (univ : Finset ι))
                  (t := fun i₂ ↦ univ.filter fun j₂ ↦ j₂ ≠ i₂)]
                have hzero' : ∑ p ∈ (univ.sigma fun i₂ : ι ↦ univ.filter fun j₂ ↦ j₂ ≠ i₂).filter
                    (fun p ↦ (p.1, p.2) ∉ S₂),
                    expectPMF (uniformPMF (Hypergrid (fun _ : ι ↦ 2)))
                      (fun y ↦ term i₁ j₁ y * term p.1 p.2 y) = 0 :=
                  Finset.sum_eq_zero fun p hp ↦ by
                    have hp' := Finset.mem_filter.mp hp
                    exact hzero p.1 p.2 (Finset.mem_filter.mp (Finset.mem_sigma.mp hp'.1).2).2 hp'.2
                have hsplit := Finset.sum_filter_add_sum_filter_not
                  (s := univ.sigma fun i₂ : ι ↦ univ.filter fun j₂ ↦ j₂ ≠ i₂)
                  (p := fun p ↦ (p.1, p.2) ∈ S₂)
                  (f := fun p ↦ expectPMF (uniformPMF (Hypergrid (fun _ : ι ↦ 2)))
                    (fun y ↦ term i₁ j₁ y * term p.1 p.2 y))
                rw [← hsplit, hzero', add_zero]
                refine Finset.sum_bij (fun p _ ↦ (p.1, p.2)) ?_ ?_ ?_ ?_
                · intro p hp; exact (Finset.mem_filter.mp hp).2
                · intro ⟨_, _⟩ _ ⟨_, _⟩ _ h; cases h; rfl
                · intro q hq; refine ⟨⟨q.1, q.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
                    ⟨mem_univ _, Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩⟩, hq⟩, rfl⟩
                  rcases Finset.mem_insert.mp hq with rfl | hq'
                  · exact hne1
                  · rw [Finset.mem_singleton.mp hq']; exact hne1.symm
                · intro _ _; rfl
            _ ≤ ∑ _q ∈ S₂, (1 : ℝ) := Finset.sum_le_sum fun q _ ↦ hle1 q.1 q.2
            _ ≤ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one]
                exact_mod_cast (Finset.card_insert_le _ _).trans (by simp)
      _ ≤ 2 * n ^ 2 := by
          have hsub : ∀ i₁ : ι,
              ((univ.filter (fun j : ι ↦ j ≠ i₁)).card : ℝ) ≤ n := fun i₁ ↦ by
            change ((univ.filter (fun j : ι ↦ j ≠ i₁)).card : ℝ) ≤ (Fintype.card ι : ℝ)
            exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_univ)
          calc ∑ i₁ : ι, ∑ _j₁ ∈ univ.filter (fun j ↦ j ≠ i₁), (2 : ℝ)
              = ∑ i₁ : ι, ((univ.filter (fun j : ι ↦ j ≠ i₁)).card : ℝ) * 2 := by
                refine Finset.sum_congr rfl fun i₁ _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ _i₁ : ι, n * 2 :=
                Finset.sum_le_sum fun i₁ _ ↦ mul_le_mul_of_nonneg_right (hsub i₁) (by norm_num)
            _ = 2 * n ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [n]; ring
  have h4 : (fun y ↦ (innerSign x y) ^ 4) = fun y ↦ n ^ 2 + 2 * n * R y + (R y) ^ 2 := by
    ext y; have h := hsq y
    rw [show (innerSign x y) ^ 4 = ((innerSign x y) ^ 2) ^ 2 by ring, h]; ring
  rw [h4, expectPMF_add, expectPMF_add, expectPMF_const, expectPMF_const_mul, hER, mul_zero,
    add_zero]
  nlinarith

private lemma meanTester_caseA_var_algebra {N_r μ SV Q : ℝ}
    (hN_pos : 0 < N_r) (hNm1 : N_r / 2 ≤ N_r - 1) (hμ_nn : 0 ≤ μ)
    (hSV_nn : 0 ≤ SV) (hSV_le : √SV ≤ (1 / 80 : ℝ) * N_r * μ) (hQ_le : Q ≤ √SV * μ) :
    (4 / N_r) * Q + (2 / (N_r * (N_r - 1))) * SV ≤ (1 / 16 : ℝ) * μ ^ 2 := by
  have hden_pos : 0 < N_r * (N_r - 1) := by nlinarith
  have hSV_sq : SV ≤ (1 / 6400 : ℝ) * N_r ^ 2 * μ ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hSV_le 2
    rw [Real.sq_sqrt hSV_nn, mul_pow, mul_pow] at h1
    linarith
  have hterm1 : (4 / N_r) * Q ≤ (1 / 20 : ℝ) * μ ^ 2 := by
    calc (4 / N_r) * Q ≤ (4 / N_r) * (√SV * μ) := mul_le_mul_of_nonneg_left hQ_le (by positivity)
      _ ≤ (4 / N_r) * (((1 / 80 : ℝ) * N_r * μ) * μ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSV_le hμ_nn) (by positivity)
      _ = (1 / 20 : ℝ) * μ ^ 2 := by field_simp [hN_pos.ne']; ring
  have hterm2 : (2 / (N_r * (N_r - 1))) * SV ≤ (1 / 1600 : ℝ) * μ ^ 2 := by
    calc (2 / (N_r * (N_r - 1))) * SV
        ≤ (2 / (N_r * (N_r - 1))) * ((1 / 6400 : ℝ) * N_r ^ 2 * μ ^ 2) :=
          mul_le_mul_of_nonneg_left hSV_sq (by positivity)
      _ ≤ (4 / N_r ^ 2) * ((1 / 6400 : ℝ) * N_r ^ 2 * μ ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_div_iff₀ hden_pos (sq_pos_of_pos hN_pos)]
          nlinarith
      _ = (1 / 1600 : ℝ) * μ ^ 2 := by field_simp [hN_pos.ne']; ring
  nlinarith [sq_nonneg μ]

private lemma meanTester_caseB_var_algebra {N_r n ε μ S : ℝ}
    (hN40 : 40 ≤ N_r) (hN_sq : 400 / (ε ^ 2 * √n) ≤ N_r) (hN_inv : 400 / ε ≤ N_r)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hn : 1 ≤ n) (hp_sq : ε ^ 2 * n ≤ μ)
    (hS_case : (1 / 80 : ℝ) * N_r * μ < √S) (hS_nn : 0 ≤ S) :
    25 * n < S ∧
      (4 * n * S * √S / N_r + 2 * n ^ 2 * S / (N_r * (N_r - 1))) / ((23 / 25 : ℝ) * S) ^ 2 ≤
        1 / 4 := by
  have hn_pos : 0 < n := by linarith
  have hN_pos : 0 < N_r := by linarith
  have hsqrt_pos : 0 < √n := Real.sqrt_pos.mpr hn_pos
  have hNm1 : N_r / 2 ≤ N_r - 1 := by linarith
  have hsqrtS_lb : (5 : ℝ) * √n < √S := by
    calc (5 : ℝ) * √n = (1 / 80 : ℝ) * (400 / (ε ^ 2 * √n)) * (ε ^ 2 * n) := by
          field_simp [hε.ne', hsqrt_pos.ne']
          rw [Real.sq_sqrt hn_pos.le]
          ring
      _ ≤ (1 / 80 : ℝ) * N_r * μ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hN_sq (by positivity)) hp_sq
            (by positivity) (by positivity)
      _ < √S := hS_case
  have hS_lb : 25 * n < S := by
    have h1 := pow_lt_pow_left₀ hsqrtS_lb (by positivity) (by norm_num : 2 ≠ 0)
    rw [Real.sq_sqrt hS_nn, mul_pow, Real.sq_sqrt hn_pos.le] at h1
    linarith
  have hS_pos : 0 < S := by linarith
  have hε_sq_le : ε ^ 2 ≤ 1 := by nlinarith
  have hterm1 : 4 * n * S * √S / N_r ≤ (1 / 16 : ℝ) * S ^ 2 := by
    have hNε : 400 ≤ N_r * ε := (div_le_iff₀ hε).mp hN_inv
    have hNε_sq : 160000 ≤ N_r ^ 2 * ε ^ 2 := by
      have h1 : (400 : ℝ) ^ 2 ≤ (N_r * ε) ^ 2 := pow_le_pow_left₀ (by norm_num) hNε 2
      nlinarith
    have hS_eps : (1 / 80 : ℝ) * N_r * (ε ^ 2 * n) < √S := by
      have h1 : (1 / 80 : ℝ) * N_r * (ε ^ 2 * n) ≤ (1 / 80 : ℝ) * N_r * μ :=
        mul_le_mul_of_nonneg_left hp_sq (by positivity)
      exact lt_of_le_of_lt h1 hS_case
    have hN_sqrtS : 2000 * n < N_r * √S := by
      have h1 : N_r * ((1 / 80 : ℝ) * N_r * (ε ^ 2 * n)) < N_r * √S :=
        mul_lt_mul_of_pos_left hS_eps hN_pos
      have h2 : 2000 * n ≤ N_r * ((1 / 80 : ℝ) * N_r * (ε ^ 2 * n)) := by
        calc 2000 * n = (1 / 80 : ℝ) * 160000 * n := by ring
          _ ≤ (1 / 80 : ℝ) * (N_r ^ 2 * ε ^ 2) * n := by
              nlinarith [hn_pos]
          _ = N_r * ((1 / 80 : ℝ) * N_r * (ε ^ 2 * n)) := by ring
      exact lt_of_le_of_lt h2 h1
    have h1 : 4 * n * S * √S ≤ (1 / 16 : ℝ) * S ^ 2 * N_r := by
      have h4n : 4 * n ≤ (1 / 500 : ℝ) * (N_r * √S) := by linarith
      calc 4 * n * S * √S ≤ ((1 / 500 : ℝ) * (N_r * √S)) * S * √S := by
            nlinarith [mul_nonneg hS_nn (Real.sqrt_nonneg S)]
        _ = (1 / 500 : ℝ) * S * (√S * √S) * N_r := by ring
        _ = (1 / 500 : ℝ) * S ^ 2 * N_r := by rw [Real.mul_self_sqrt hS_nn]; ring
        _ ≤ (1 / 16 : ℝ) * S ^ 2 * N_r := by nlinarith [sq_nonneg S, hN_pos]
    exact (div_le_iff₀ hN_pos).mpr h1
  have hterm2 : 2 * n ^ 2 * S / (N_r * (N_r - 1)) ≤ (1 / 16 : ℝ) * S ^ 2 := by
    have hS_eps_n : 5 * ε * n < √S := by
      calc 5 * ε * n = (1 / 80 : ℝ) * (400 / ε) * (ε ^ 2 * n) := by
            field_simp [hε.ne']; ring
        _ ≤ (1 / 80 : ℝ) * N_r * μ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hN_inv (by positivity)) hp_sq
              (by positivity) (by positivity)
        _ < √S := hS_case
    have hS_sq_eps : 25 * ε ^ 2 * n ^ 2 < S := by
      have h1 := pow_lt_pow_left₀ hS_eps_n (by positivity) (by norm_num : 2 ≠ 0)
      rw [Real.sq_sqrt hS_nn, mul_pow, mul_pow] at h1
      linarith
    have hNN_eps : 80000 / ε ^ 2 ≤ N_r * (N_r - 1) := by
      have h1 : (400 / ε) ^ 2 ≤ N_r ^ 2 := pow_le_pow_left₀ (by positivity) hN_inv 2
      have h2 : N_r ^ 2 / 2 ≤ N_r * (N_r - 1) := by nlinarith
      have h3 : (400 / ε) ^ 2 / 2 = 80000 / ε ^ 2 := by ring
      linarith
    have hden : 0 < N_r * (N_r - 1) := by nlinarith
    rw [div_le_iff₀ hden]
    have hprod : (25 * ε ^ 2 * n ^ 2) * (80000 / ε ^ 2) ≤ S * (N_r * (N_r - 1)) :=
      mul_le_mul hS_sq_eps.le hNN_eps (by positivity) hS_nn
    have heq : (25 * ε ^ 2 * n ^ 2) * (80000 / ε ^ 2) = 2000000 * n ^ 2 := by
      field_simp [hε.ne']; ring
    have h32 : 32 * n ^ 2 ≤ S * (N_r * (N_r - 1)) := by linarith [sq_nonneg n]
    nlinarith
  refine ⟨hS_lb, ?_⟩
  have hden : 0 < ((23 / 25 : ℝ) * S) ^ 2 := by positivity
  rw [div_le_iff₀ hden]
  nlinarith [sq_nonneg S]

/-- Completeness and soundness guarantee for `meanTesterAlg` (repaired Theorem 12 /
`\label{mainfromprevious}`). -/
theorem meanTester_performance {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ε : ℝ} (hε : 0 < ε) :
    (meanTesterAlg (ι := ι) ε).sampleCost ≤
        400 * ⌈max (1 / (ε ^ 2 * √(Fintype.card ι : ℝ))) (1 / ε)⌉₊ ∧
      (2 / 3 : ℝ) ≤
        (meanTesterAlg (ι := ι) ε).acceptProb (uniformPMF (Hypergrid (fun _ : ι ↦ 2))) ∧
      ∀ p : PMF (Hypergrid (fun _ : ι ↦ 2)),
        ε * √(Fintype.card ι : ℝ) ≤ cubeMeanNorm p →
        (2 / 3 : ℝ) ≤ (meanTesterAlg (ι := ι) ε).rejectProb p := by
  let ε₀ := min (max ε 0) 1
  let N := meanTesterSampleCount (ι := ι) ε
  let n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ge : 1 ≤ n := Nat.one_le_cast.mpr Fintype.card_pos
  have hsqrt_pos : 0 < √n := Real.sqrt_pos.mpr hn_pos
  have hε₀_pos : 0 < ε₀ := lt_min (lt_max_of_lt_left hε) zero_lt_one
  have hε₀_le_one : ε₀ ≤ 1 := min_le_right _ _
  have hε₀_le_ε : ε₀ ≤ ε := (min_le_left _ _).trans (max_eq_left hε.le).le
  have hN40 : 40 ≤ N := le_max_left _ _
  have hN2 : 2 ≤ N := le_trans (by norm_num) hN40
  have hN_ge_inv : 400 / ε₀ ≤ (N : ℝ) := by
    have h1 : 400 * (1 / ε₀) ≤ (N : ℝ) := by
      refine le_trans ?_ (Nat.cast_le.mpr (le_max_right 40 _))
      exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)).trans (Nat.le_ceil _)
    linarith [show 400 / ε₀ = 400 * (1 / ε₀) by ring]
  have hN_ge_sq : 400 / (ε₀ ^ 2 * √n) ≤ (N : ℝ) := by
    have h1 : 400 * (1 / (ε₀ ^ 2 * √n)) ≤ (N : ℝ) := by
      refine le_trans ?_ (Nat.cast_le.mpr (le_max_right 40 _))
      exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)).trans (Nat.le_ceil _)
    linarith [show 400 / (ε₀ ^ 2 * √n) = 400 * (1 / (ε₀ ^ 2 * √n)) by ring]
  have hN_pos : (0 : ℝ) < N := by positivity
  have hNm1 : (N : ℝ) / 2 ≤ (N : ℝ) - 1 := by
    have : (40 : ℝ) ≤ N := by exact_mod_cast hN40
    linarith
  let decideFn : (Fin N → Hypergrid (fun _ : ι ↦ 2)) → Bool := fun xs ↦
    decide (uStat (fun x y ↦ (innerSign x y) ^ 2) xs ≤ 2 * n ∧
      uStat innerSign xs < (1 / 2 : ℝ) * ε₀ ^ 2 * n)
  let Z : (Fin N → Hypergrid (fun _ : ι ↦ 2)) → ℝ := uStat innerSign
  let W : (Fin N → Hypergrid (fun _ : ι ↦ 2)) → ℝ := uStat (fun x y ↦ (innerSign x y) ^ 2)
  have hcost : (meanTesterAlg (ι := ι) ε).sampleCost ≤
      400 * ⌈max (1 / (ε ^ 2 * √n)) (1 / ε)⌉₊ := by
    refine (SampleAlg.sampleCost_ofBatch_le N _).trans ?_
    let M := max (1 / (ε ^ 2 * √n)) (1 / ε)
    have hM_pos : 0 < M := lt_max_of_lt_right (one_div_pos.mpr hε)
    have hceil_ge1 : 1 ≤ ⌈M⌉₊ := Nat.ceil_pos.mpr hM_pos
    refine max_le (by have : 1 ≤ ⌈M⌉₊ := hceil_ge1; nlinarith) ?_
    by_cases hε1 : ε ≤ 1
    · have hε₀_eq : ε₀ = ε := by dsimp [ε₀]; rw [max_eq_left hε.le, min_eq_left hε1]
      change ⌈400 * max (1 / (ε₀ ^ 2 * √n)) (1 / ε₀)⌉₊ ≤ 400 * ⌈M⌉₊
      rw [hε₀_eq]
      exact Nat.ceil_le.mpr
        (by push_cast; exact mul_le_mul_of_nonneg_left (Nat.le_ceil M) (by norm_num))
    · have hε1' : 1 < ε := lt_of_not_ge hε1
      have hε₀_eq : ε₀ = 1 := by dsimp [ε₀]; rw [max_eq_left hε.le, min_eq_right hε1'.le]
      have hsqrt_ge1 : 1 ≤ √n := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn_ge
      have hle1 : max (1 / (ε₀ ^ 2 * √n)) (1 / ε₀) ≤ 1 := by
        rw [hε₀_eq]; refine max_le ?_ (by norm_num)
        rw [one_pow, one_mul, div_le_one (by positivity)]; exact hsqrt_ge1
      calc ⌈400 * max (1 / (ε₀ ^ 2 * √n)) (1 / ε₀)⌉₊
          ≤ ⌈(400 : ℝ) * 1⌉₊ := Nat.ceil_mono (mul_le_mul_of_nonneg_left hle1 (by norm_num))
        _ = 400 := by norm_num
        _ ≤ 400 * ⌈M⌉₊ := Nat.le_mul_of_pos_right 400 (Nat.ceil_pos.mpr hM_pos)
  refine ⟨hcost, ?_, ?_⟩
  · -- Completeness on `uniformPMF`
    let u := uniformPMF (Hypergrid (fun _ : ι ↦ 2))
    have hZ_mean : expectPMF u (fun x ↦ expectPMF u (innerSign x)) = 0 := by
      have h1 (x : Hypergrid (fun _ : ι ↦ 2)) : expectPMF u (innerSign x) = 0 := by
        change expectPMF u (fun y ↦ ∑ i : ι, zmodTwoSign (x i) * zmodTwoSign (y i)) = 0
        have hlin : expectPMF u (fun y ↦ ∑ i : ι, zmodTwoSign (x i) * zmodTwoSign (y i)) =
            ∑ i : ι, zmodTwoSign (x i) * expectPMF u (fun y ↦ zmodTwoSign (y i)) := by
          rw [expectPMF_def]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [expectPMF_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ by ring
        rw [hlin]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [← cubeCoordMean_eq_expectPMF u i, cubeCoordMean_uniform, mul_zero]
      simp [h1]
    have hZ_var : expectPMF (iidPMF N u) (fun xs ↦ (Z xs - 0) ^ 2) ≤
        2 * n / ((N : ℝ) * ((N : ℝ) - 1)) := by
      have hv := variance_uStat_le hN2 u innerSign innerSign_comm
      rw [hZ_mean] at hv
      have hK1 (x : Hypergrid (fun _ : ι ↦ 2)) : expectPMF u (innerSign x) = 0 := by
        change expectPMF u (fun y ↦ ∑ i : ι, zmodTwoSign (x i) * zmodTwoSign (y i)) = 0
        rw [expectPMF_def]; simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hmul : ∑ y, u.toProbDist y * (zmodTwoSign (x i) * zmodTwoSign (y i)) =
            zmodTwoSign (x i) * expectPMF u (fun y ↦ zmodTwoSign (y i)) := by
          rw [expectPMF_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
        rw [hmul, ← cubeCoordMean_eq_expectPMF, cubeCoordMean_uniform, mul_zero]
      have h2_sq : expectPMF u (fun x ↦ expectPMF u (fun y ↦ (innerSign x y - 0 - 0 + 0) ^ 2)) =
          n := by
        have hpt : (fun x : Hypergrid (fun _ : ι ↦ 2) ↦
            expectPMF u (fun y ↦ (innerSign x y - 0 - 0 + 0) ^ 2)) = fun _ ↦ n := by
          ext x; simp only [sub_zero, add_zero]; exact expectPMF_uniform_innerSign_sq x
        rw [hpt, expectPMF_const]
      have hterm0 : expectPMF u (fun x ↦ (expectPMF u (innerSign x) - 0) ^ 2) = 0 := by
        have hpt : (fun x ↦ (expectPMF u (innerSign x) - 0) ^ 2) = fun _ ↦ 0 := by
          ext x; rw [hK1 x, sub_zero, sq, mul_zero]
        rw [hpt, expectPMF_const]
      have hinner_eq : expectPMF u (fun x ↦ expectPMF u (fun y ↦
          (innerSign x y - expectPMF u (innerSign x) -
            expectPMF u (fun z ↦ innerSign y z) + 0) ^ 2)) = n := by
        have hpt : (fun x ↦ expectPMF u (fun y ↦
            (innerSign x y - expectPMF u (innerSign x) -
              expectPMF u (fun z ↦ innerSign y z) + 0) ^ 2)) =
            fun x ↦ expectPMF u (fun y ↦ (innerSign x y - 0 - 0 + 0) ^ 2) := by
          ext x; refine congrArg (expectPMF u) (funext fun y ↦ ?_)
          rw [hK1 x, hK1 y]
        rw [hpt, h2_sq]
      rw [hterm0, hinner_eq, mul_zero, zero_add] at hv
      have hsub0 : (fun xs ↦ (Z xs - 0) ^ 2) = fun xs ↦ (uStat innerSign xs - 0) ^ 2 := rfl
      rw [hsub0]
      exact hv.trans_eq (by ring)
    have hW_mean : expectPMF u (fun x ↦ expectPMF u (fun y ↦ (innerSign x y) ^ 2)) = n := by
      have hpt : (fun x : Hypergrid (fun _ : ι ↦ 2) ↦
          expectPMF u (fun y ↦ (innerSign x y) ^ 2)) = fun _ ↦ n :=
        funext fun x ↦ expectPMF_uniform_innerSign_sq x
      rw [hpt, expectPMF_const]
    have hW_var : expectPMF (iidPMF N u) (fun xs ↦ (W xs - n) ^ 2) ≤
        4 * n ^ 2 / ((N : ℝ) * ((N : ℝ) - 1)) := by
      have hv := variance_uStat_le hN2 u (fun x y ↦ (innerSign x y) ^ 2)
        (fun x y ↦ by rw [innerSign_comm])
      have hK1w (x : Hypergrid (fun _ : ι ↦ 2)) :
          expectPMF u (fun y ↦ (innerSign x y) ^ 2) = n :=
        expectPMF_uniform_innerSign_sq x
      have hKw_const : expectPMF u (fun x ↦ expectPMF u (fun y ↦ (innerSign x y) ^ 2)) = n :=
        hW_mean
      have hK2w (y : Hypergrid (fun _ : ι ↦ 2)) :
          expectPMF u (fun z ↦ (innerSign y z) ^ 2) = n :=
        hK1w y
      rw [hKw_const] at hv
      have hpt1 : (fun x ↦ (expectPMF u (fun y ↦ (innerSign x y) ^ 2) - n) ^ 2) = fun _ ↦ 0 := by
        ext x; rw [hK1w x, sub_self, sq, mul_zero]
      have hpt2 : (fun x ↦ expectPMF u (fun y ↦ ((innerSign x y) ^ 2 -
          expectPMF u (fun z ↦ (innerSign x z) ^ 2) -
          expectPMF u (fun z ↦ (innerSign y z) ^ 2) + n) ^ 2)) =
          fun x ↦ expectPMF u (fun y ↦ ((innerSign x y) ^ 2 - n - n + n) ^ 2) := by
        ext x; refine congrArg (expectPMF u) (funext fun y ↦ ?_)
        rw [hK1w x, hK2w y]
      rw [hpt1, hpt2, expectPMF_const, mul_zero, zero_add] at hv
      have hinner :
          expectPMF u (fun x ↦ expectPMF u (fun y ↦ ((innerSign x y) ^ 2 - n - n + n) ^ 2)) ≤
            2 * n ^ 2 := by
        refine expectPMF_le_of_le u fun x ↦ ?_
        have hpt : (fun y ↦ ((innerSign x y) ^ 2 - n - n + n) ^ 2) =
            fun y ↦ (innerSign x y) ^ 4 - 2 * n * (innerSign x y) ^ 2 + n ^ 2 := by ext y; ring
        rw [hpt, expectPMF_add, expectPMF_sub, expectPMF_const_mul, expectPMF_const,
          expectPMF_uniform_innerSign_sq]
        linarith [expectPMF_uniform_innerSign_pow_four x]
      have hden_pos : 0 < (N : ℝ) * ((N : ℝ) - 1) := by nlinarith [hN_pos, hNm1]
      refine hv.trans ?_
      calc (2 / ((N : ℝ) * ((N : ℝ) - 1))) * _ ≤ (2 / ((N : ℝ) * ((N : ℝ) - 1))) * (2 * n ^ 2) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = 4 * n ^ 2 / ((N : ℝ) * ((N : ℝ) - 1)) := by ring
    let EW := univ.filter fun xs : Fin N → Hypergrid (fun _ : ι ↦ 2) ↦ 2 * n < W xs
    let EZ := univ.filter fun xs : Fin N → Hypergrid (fun _ : ι ↦ 2) ↦
      (1 / 2 : ℝ) * ε₀ ^ 2 * n ≤ Z xs
    have hEW_prob : probEvent (iidPMF N u) EW ≤ 1 / 12 := by
      have hcheb := probEvent_chebyshev_le (iidPMF N u) W n hn_pos EW
        (fun xs hxs ↦ le_trans (by linarith [(Finset.mem_filter.mp hxs).2]) (le_abs_self _))
      refine hcheb.trans (div_le_of_le_mul₀ (by positivity) (by norm_num) ?_)
      have hN1560 : (1560 : ℝ) ≤ (N : ℝ) * ((N : ℝ) - 1) := by
        have : (40 : ℝ) ≤ N := by exact_mod_cast hN40
        nlinarith
      refine hW_var.trans ?_
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg n]
    have hEZ_prob : probEvent (iidPMF N u) EZ ≤ 1 / 12 := by
      have ht_pos : 0 < (1 / 2 : ℝ) * ε₀ ^ 2 * n := by positivity
      have hcheb := probEvent_chebyshev_le (iidPMF N u) Z 0 ht_pos EZ
        (fun xs hxs ↦ by rw [sub_zero]; exact (Finset.mem_filter.mp hxs).2.trans (le_abs_self _))
      refine hcheb.trans ?_
      have hdenom : 400 ^ 2 / 2 * (1 / (ε₀ ^ 4 * n)) ≤ (N : ℝ) * ((N : ℝ) - 1) := by
        have hsq : (400 / (ε₀ ^ 2 * √n)) ^ 2 ≤ (N : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hN_ge_sq 2
        have hsq_eq : (400 / (ε₀ ^ 2 * √n)) ^ 2 = 400 ^ 2 / (ε₀ ^ 4 * n) := by
          rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring
        rw [hsq_eq] at hsq
        calc 400 ^ 2 / 2 * (1 / (ε₀ ^ 4 * n)) = (1 / 2 : ℝ) * (400 ^ 2 / (ε₀ ^ 4 * n)) := by ring
          _ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ 2 := by nlinarith
          _ ≤ (N : ℝ) * ((N : ℝ) - 1) := by nlinarith
      have hden_pos : 0 < (N : ℝ) * ((N : ℝ) - 1) := by nlinarith
      refine (div_le_div_of_nonneg_right hZ_var (sq_nonneg _)).trans ?_
      rw [div_div, div_le_div_iff₀ (mul_pos hden_pos (sq_pos_of_pos ht_pos)) (by norm_num)]
      have h1 : 2 * n * 12 ≤ ((1 / 2 * ε₀ ^ 2 * n) ^ 2) * ((N : ℝ) * ((N : ℝ) - 1)) := by
        have hpow : (1 / 2 * ε₀ ^ 2 * n) ^ 2 = (1 / 4 : ℝ) * ε₀ ^ 4 * n ^ 2 := by ring
        rw [hpow]
        have hmul := mul_le_mul_of_nonneg_left hdenom
          (show (0 : ℝ) ≤ (1 / 4 : ℝ) * ε₀ ^ 4 * n ^ 2 by positivity)
        have hlhs :
            (1 / 4 : ℝ) * ε₀ ^ 4 * n ^ 2 * (400 ^ 2 / 2 * (1 / (ε₀ ^ 4 * n))) = 20000 * n := by
          field_simp [hε₀_pos.ne', hn_pos.ne']; ring
        nlinarith [hn_pos]
      linarith
    have hsum := (meanTesterAlg (ι := ι) ε).acceptProb_add_rejectProb u
    suffices hrej : (meanTesterAlg (ι := ι) ε).rejectProb u ≤ 1 / 6 by
      have heq : u = uniformPMF (Hypergrid (fun _ : ι ↦ 2)) := rfl
      rw [← heq]; linarith
    rw [SampleAlg.rejectProb_def, meanTesterAlg, SampleAlg.eval_ofBatch, toProbDist_map,
      ← probEvent_def]
    have hsub : univ.filter (fun xs ↦ decideFn xs = false) ⊆ EW ∪ EZ := by
      intro xs hxs
      have h := (Finset.mem_filter.mp hxs).2
      dsimp [decideFn] at h
      rw [decide_eq_false_iff_not, not_and_or, not_le, not_lt] at h
      rcases h with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem_univ _, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_univ _, h⟩)
    calc probEvent (iidPMF N u) (univ.filter fun xs ↦ decideFn xs = false)
        ≤ probEvent (iidPMF N u) (EW ∪ EZ) := by
          rw [probEvent_def, probEvent_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ PMF.toProbDist_nonneg _ _
      _ ≤ probEvent (iidPMF N u) EW + probEvent (iidPMF N u) EZ := by
          rw [probEvent_def, probEvent_def, probEvent_def]
          have hui := Finset.sum_union_inter (s₁ := EW) (s₂ := EZ)
            (f := fun xs ↦ (iidPMF N u).toProbDist xs)
          have hinter : 0 ≤ ∑ xs ∈ EW ∩ EZ, (iidPMF N u).toProbDist xs :=
            Finset.sum_nonneg fun _ _ ↦ PMF.toProbDist_nonneg _ _
          linarith
      _ ≤ 1 / 12 + 1 / 12 := add_le_add hEW_prob hEZ_prob
      _ = 1 / 6 := by norm_num
  · -- Soundness
    intro p hp_norm
    have hp_sq : ε ^ 2 * n ≤ cubeMeanNormSq p := by
      have hsq := pow_le_pow_left₀ (by positivity) hp_norm 2
      rwa [mul_pow, Real.sq_sqrt hn_pos.le, sq_cubeMeanNorm] at hsq
    have hε1 : ε ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hlt : n < ε ^ 2 * n := lt_mul_of_one_lt_left hn_pos (one_lt_pow₀ hgt (by norm_num))
      linarith [cubeMeanNorm_le_sqrt_card p |> fun h ↦ by
        have hsq := pow_le_pow_left₀ (cubeMeanNorm_nonneg p) h 2
        rwa [sq_cubeMeanNorm, Real.sq_sqrt hn_pos.le] at hsq]
    have hε₀_eq : ε₀ = ε := by dsimp [ε₀]; rw [max_eq_left hε.le, min_eq_left hε1]
    let μ := cubeMeanNormSq p
    let μ_vec : ι → ℝ := cubeCoordMean p
    let covMat : ι → ι → ℝ := fun i j ↦ expectPMF p (fun x ↦ zmodTwoSign (x i) * zmodTwoSign (x j))
    let V_mat : ι → ι → ℝ := fun i j ↦ covMat i j - μ_vec i * μ_vec j
    let S : ℝ := ∑ i : ι, ∑ j : ι, (covMat i j) ^ 2
    let SV : ℝ := ∑ i : ι, ∑ j : ι, (V_mat i j) ^ 2
    have hK₁Z (x : Hypergrid (fun _ : ι ↦ 2)) :
        expectPMF p (innerSign x) = ∑ i : ι, zmodTwoSign (x i) * μ_vec i := by
      change expectPMF p (fun y ↦ ∑ i : ι, zmodTwoSign (x i) * zmodTwoSign (y i)) =
        ∑ i : ι, zmodTwoSign (x i) * μ_vec i
      rw [expectPMF_def]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ∑ y : Hypergrid (fun _ : ι ↦ 2),
          p.toProbDist y * (zmodTwoSign (x i) * zmodTwoSign (y i)) =
        zmodTwoSign (x i) * cubeCoordMean p i
      rw [cubeCoordMean_eq_expectPMF, expectPMF_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    have hEZ : expectPMF p (fun x ↦ expectPMF p (innerSign x)) = μ := by
      simp_rw [hK₁Z]
      rw [expectPMF_def]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hci : ∑ x : Hypergrid (fun _ : ι ↦ 2),
          p.toProbDist x * (zmodTwoSign (x i) * μ_vec i) =
          (∑ x : Hypergrid (fun _ : ι ↦ 2), p.toProbDist x * zmodTwoSign (x i)) * μ_vec i := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ by ring
      have h1 : (∑ x : Hypergrid (fun _ : ι ↦ 2),
          p.toProbDist x * zmodTwoSign (x i)) = μ_vec i := by
        rw [← expectPMF_def, ← cubeCoordMean_eq_expectPMF]
      rw [hci, h1, sq]
    have hV_expect (i j : ι) :
        expectPMF p (fun x ↦ (zmodTwoSign (x i) - μ_vec i) * (zmodTwoSign (x j) - μ_vec j)) =
          V_mat i j := by
      have hpt : (fun x : Hypergrid (fun _ : ι ↦ 2) ↦
            (zmodTwoSign (x i) - μ_vec i) * (zmodTwoSign (x j) - μ_vec j)) =
          fun x : Hypergrid (fun _ : ι ↦ 2) ↦
            zmodTwoSign (x i) * zmodTwoSign (x j) - μ_vec i * zmodTwoSign (x j) -
              μ_vec j * zmodTwoSign (x i) + μ_vec i * μ_vec j := by ext x; ring
      rw [hpt, expectPMF_add, expectPMF_sub, expectPMF_sub, expectPMF_const_mul,
        expectPMF_const_mul, expectPMF_const, ← cubeCoordMean_eq_expectPMF,
        ← cubeCoordMean_eq_expectPMF]
      change covMat i j - μ_vec i * μ_vec j - μ_vec j * μ_vec i + μ_vec i * μ_vec j = V_mat i j
      dsimp [V_mat]; ring
    have hquad_V : ∑ i : ι, ∑ j : ι, V_mat i j * μ_vec i * μ_vec j =
        expectPMF p (fun x ↦ (expectPMF p (innerSign x) - μ) ^ 2) := by
      have hpt (x : Hypergrid (fun _ : ι ↦ 2)) :
          expectPMF p (innerSign x) - μ = ∑ i : ι, (zmodTwoSign (x i) - μ_vec i) * μ_vec i := by
        rw [hK₁Z x]; dsimp [μ, cubeMeanNormSq, μ_vec]; simp_rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hsq (x : Hypergrid (fun _ : ι ↦ 2)) :
          (expectPMF p (innerSign x) - μ) ^ 2 = ∑ i : ι, ∑ j : ι,
            ((zmodTwoSign (x i) - μ_vec i) * (zmodTwoSign (x j) - μ_vec j)) *
              (μ_vec i * μ_vec j) := by
        rw [hpt x, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hsq]; rw [expectPMF_def]; simp_rw [Finset.mul_sum]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmul : ∑ x : Hypergrid (fun _ : ι ↦ 2), p.toProbDist x *
            (((zmodTwoSign (x i) - μ_vec i) * (zmodTwoSign (x j) - μ_vec j)) *
              (μ_vec i * μ_vec j)) =
          V_mat i j * (μ_vec i * μ_vec j) := by
        rw [← hV_expect i j, expectPMF_def, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hmul]; ring
    have hquad_nonneg : 0 ≤ ∑ i : ι, ∑ j : ι, V_mat i j * μ_vec i * μ_vec j := by
      rw [hquad_V]; exact expectPMF_nonneg p fun _ ↦ sq_nonneg _
    have hSV_le_S : SV ≤ S := by
      have hS_eq : S = SV + 2 * ∑ i : ι, ∑ j : ι, V_mat i j * μ_vec i * μ_vec j + μ ^ 2 := by
        have hμ2 : μ ^ 2 = ∑ i : ι, ∑ j : ι, (μ_vec i * μ_vec j) ^ 2 := by
          dsimp [μ, cubeMeanNormSq, μ_vec]; rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        calc S = ∑ i : ι, ∑ j : ι, ((V_mat i j) ^ 2 + 2 * (V_mat i j * μ_vec i * μ_vec j) +
                (μ_vec i * μ_vec j) ^ 2) := Finset.sum_congr rfl fun i _ ↦
              Finset.sum_congr rfl fun j _ ↦ by dsimp [V_mat]; ring
          _ = SV + 2 * ∑ i : ι, ∑ j : ι, V_mat i j * μ_vec i * μ_vec j + μ ^ 2 := by
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hμ2]; rfl
      linarith [sq_nonneg μ]
    have hSV_nonneg : 0 ≤ SV := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hS_nonneg : 0 ≤ S := hSV_nonneg.trans hSV_le_S
    have hquad_cs : ∑ i : ι, ∑ j : ι, V_mat i j * μ_vec i * μ_vec j ≤ √SV * μ := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (ι × ι))
        (fun p ↦ V_mat p.1 p.2) (fun p ↦ μ_vec p.1 * μ_vec p.2)
      have h1 : ∑ q : ι × ι, V_mat q.1 q.2 * (μ_vec q.1 * μ_vec q.2) =
          ∑ i : ι, ∑ j : ι, V_mat i j * μ_vec i * μ_vec j := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have h2 : ∑ q : ι × ι, (V_mat q.1 q.2) ^ 2 = SV := Fintype.sum_prod_type _
      have h3 : ∑ q : ι × ι, (μ_vec q.1 * μ_vec q.2) ^ 2 = μ ^ 2 := by
        rw [Fintype.sum_prod_type]; dsimp [μ, cubeMeanNormSq, μ_vec]; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, h2, h3] at hcs
      have hle := Real.sqrt_le_sqrt hcs
      rw [Real.sqrt_mul hSV_nonneg, Real.sqrt_sq (cubeMeanNormSq_nonneg p)] at hle
      exact (le_abs_self _).trans (by rwa [Real.sqrt_sq_eq_abs] at hle)
    have hZ_h2_sq : expectPMF p (fun x ↦ expectPMF p (fun y ↦
        (innerSign x y - expectPMF p (innerSign x) - expectPMF p (fun z ↦ innerSign z y) +
          μ) ^ 2)) = SV := by
      have hpt (x y : Hypergrid (fun _ : ι ↦ 2)) :
          innerSign x y - expectPMF p (innerSign x) - expectPMF p (fun z ↦ innerSign z y) + μ =
            ∑ i : ι, (zmodTwoSign (x i) - μ_vec i) * (zmodTwoSign (y i) - μ_vec i) := by
        have hy : expectPMF p (fun z ↦ innerSign z y) = expectPMF p (innerSign y) :=
          congrArg (expectPMF p) (funext fun z ↦ innerSign_comm z y)
        rw [hy, hK₁Z x, hK₁Z y]
        dsimp [innerSign, μ, cubeMeanNormSq, μ_vec]
        calc ∑ i : ι, zmodTwoSign (x i) * zmodTwoSign (y i) -
              ∑ i : ι, zmodTwoSign (x i) * μ_vec i -
              ∑ i : ι, zmodTwoSign (y i) * μ_vec i + ∑ i : ι, μ_vec i ^ 2
            = ∑ i : ι, (zmodTwoSign (x i) * zmodTwoSign (y i) - zmodTwoSign (x i) * μ_vec i -
                zmodTwoSign (y i) * μ_vec i + μ_vec i ^ 2) := by
              simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ = _ := Finset.sum_congr rfl fun i _ ↦ by ring
      have hsq (x y : Hypergrid (fun _ : ι ↦ 2)) :
          (innerSign x y - expectPMF p (innerSign x) -
              expectPMF p (fun z ↦ innerSign z y) + μ) ^ 2 =
            ∑ i : ι, ∑ j : ι,
              ((zmodTwoSign (x i) - μ_vec i) * (zmodTwoSign (x j) - μ_vec j)) *
              ((zmodTwoSign (y i) - μ_vec i) * (zmodTwoSign (y j) - μ_vec j)) := by
        rw [hpt x y, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hin (x : Hypergrid (fun _ : ι ↦ 2)) :
          expectPMF p (fun y ↦ (innerSign x y - expectPMF p (innerSign x) -
              expectPMF p (fun z ↦ innerSign z y) + μ) ^ 2) =
            ∑ i : ι, ∑ j : ι, ((zmodTwoSign (x i) - μ_vec i) * (zmodTwoSign (x j) - μ_vec j)) *
              V_mat i j := by
        simp_rw [hsq x]; rw [expectPMF_def]; simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← hV_expect i j, expectPMF_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by ring
      simp_rw [hin]; rw [expectPMF_def]; simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc ∑ x : Hypergrid (fun _ : ι ↦ 2), p.toProbDist x *
            (((zmodTwoSign (x i) - μ_vec i) * (zmodTwoSign (x j) - μ_vec j)) * V_mat i j)
          = (∑ x : Hypergrid (fun _ : ι ↦ 2), p.toProbDist x *
              ((zmodTwoSign (x i) - μ_vec i) * (zmodTwoSign (x j) - μ_vec j))) * V_mat i j := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ by ring
        _ = V_mat i j * V_mat i j := by rw [← expectPMF_def, hV_expect i j]
        _ = (V_mat i j) ^ 2 := (sq _).symm
    have hW_K1 (x : Hypergrid (fun _ : ι ↦ 2)) :
        expectPMF p (fun y ↦ (innerSign x y) ^ 2) =
          ∑ i : ι, ∑ j : ι, zmodTwoSign (x i) * zmodTwoSign (x j) * covMat i j := by
      have hsq (y : Hypergrid (fun _ : ι ↦ 2)) : (innerSign x y) ^ 2 =
          ∑ i : ι, ∑ j : ι, zmodTwoSign (x i) * zmodTwoSign (x j) *
            (zmodTwoSign (y i) * zmodTwoSign (y j)) := by
        dsimp [innerSign]; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [expectPMF_def]; simp_rw [hsq, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ∑ y : Hypergrid (fun _ : ι ↦ 2),
          p.toProbDist y * (zmodTwoSign (x i) * zmodTwoSign (x j) *
            (zmodTwoSign (y i) * zmodTwoSign (y j))) =
        zmodTwoSign (x i) * zmodTwoSign (x j) *
          expectPMF p (fun y ↦ zmodTwoSign (y i) * zmodTwoSign (y j))
      rw [expectPMF_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    have hEW : expectPMF p (fun x ↦ expectPMF p (fun y ↦ (innerSign x y) ^ 2)) = S := by
      simp_rw [hW_K1]; rw [expectPMF_def]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : ∑ x, p.toProbDist x * (zmodTwoSign (x i) * zmodTwoSign (x j) * covMat i j) =
          covMat i j * covMat i j := by
        change ∑ x, p.toProbDist x * (zmodTwoSign (x i) * zmodTwoSign (x j) * covMat i j) =
          expectPMF p (fun x ↦ zmodTwoSign (x i) * zmodTwoSign (x j)) * covMat i j
        rw [expectPMF_def, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [h1, sq]
    by_cases hcase : √S ≤ (1 / 80 : ℝ) * (N : ℝ) * μ
    · -- Case A: `Z < (1/2) * ε^2 * n` has probability `≤ 1/4 ≤ 1/3`
      have hZ_var : expectPMF (iidPMF N p) (fun xs ↦ (Z xs - μ) ^ 2) ≤ (1 / 16 : ℝ) * μ ^ 2 := by
        have hv := variance_uStat_le hN2 p innerSign innerSign_comm
        rw [hEZ] at hv
        have hZ_h2_sq' : expectPMF p (fun x ↦ expectPMF p (fun y ↦
            (innerSign x y - expectPMF p (innerSign x) - expectPMF p (fun z ↦ innerSign y z) +
              μ) ^ 2)) = SV := by
          simpa only [innerSign_comm] using hZ_h2_sq
        rw [← hquad_V, hZ_h2_sq'] at hv
        exact hv.trans (meanTester_caseA_var_algebra hN_pos hNm1 (cubeMeanNormSq_nonneg p)
          hSV_nonneg ((Real.sqrt_le_sqrt hSV_le_S).trans hcase) hquad_cs)
      have hμ_pos : 0 < μ := lt_of_lt_of_le (by positivity) hp_sq
      have hacc_le : (meanTesterAlg (ι := ι) ε).acceptProb p ≤ 1 / 4 := by
        rw [SampleAlg.acceptProb_def, meanTesterAlg, SampleAlg.eval_ofBatch, toProbDist_map,
          ← probEvent_def]
        let EZ := univ.filter fun xs : Fin N → Hypergrid (fun _ : ι ↦ 2) ↦
          Z xs < (1 / 2 : ℝ) * ε ^ 2 * n
        have hsub : univ.filter (fun xs ↦ decideFn xs = true) ⊆ EZ := by
          intro xs hxs; have h := (Finset.mem_filter.mp hxs).2
          dsimp [decideFn] at h; rw [decide_eq_true_eq, hε₀_eq] at h
          exact Finset.mem_filter.mpr ⟨mem_univ _, h.2⟩
        have hprob_le : probEvent (iidPMF N p) (univ.filter fun xs ↦ decideFn xs = true) ≤
            probEvent (iidPMF N p) EZ := by
          rw [probEvent_def, probEvent_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ PMF.toProbDist_nonneg _ _
        refine hprob_le.trans ?_
        have hcheb := probEvent_chebyshev_le (iidPMF N p) Z μ (by positivity : 0 < (1 / 2 : ℝ) * μ)
          EZ fun xs hxs ↦ by
            have hlt : Z xs < (1 / 2 : ℝ) * ε ^ 2 * n := (Finset.mem_filter.mp hxs).2
            have hgap : (1 / 2 : ℝ) * μ ≤ μ - Z xs := by
              have h12 : (1 / 2 : ℝ) * ε ^ 2 * n ≤ (1 / 2 : ℝ) * μ := by
                have hmul := mul_le_mul_of_nonneg_left hp_sq (show (0 : ℝ) ≤ 1 / 2 by norm_num)
                linarith
              have hhalf : (1 / 2 : ℝ) * μ = μ - (1 / 2 : ℝ) * μ := by ring
              rw [hhalf]
              exact sub_le_sub_left (hlt.le.trans h12) μ
            exact hgap.trans (by rw [← neg_sub]; exact neg_le_abs _)
        refine hcheb.trans ?_
        calc expectPMF (iidPMF N p) (fun xs ↦ (Z xs - μ) ^ 2) / ((1 / 2 : ℝ) * μ) ^ 2
            ≤ ((1 / 16 : ℝ) * μ ^ 2) / ((1 / 2 : ℝ) * μ) ^ 2 :=
              div_le_div_of_nonneg_right hZ_var (sq_nonneg _)
          _ = 1 / 4 := by field_simp [hμ_pos.ne']; ring
      have hsum_ar := (meanTesterAlg (ι := ι) ε).acceptProb_add_rejectProb p
      have hrej_eq : (meanTesterAlg (ι := ι) ε).rejectProb p =
          1 - (meanTesterAlg (ι := ι) ε).acceptProb p := eq_sub_of_add_eq' hsum_ar
      rw [hrej_eq]
      exact le_sub_comm.mp (hacc_le.trans (by norm_num))
    · -- Case B: `(1/80) * N * μ < √S` so `W ≤ 2 * n` has probability `≤ 1/3`
      push Not at hcase
      have hN40_r : (40 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN40
      have hN_sq_r : 400 / (ε ^ 2 * √n) ≤ (N : ℝ) := by rwa [← hε₀_eq]
      have hN_inv_r : 400 / ε ≤ (N : ℝ) := by rwa [← hε₀_eq]
      obtain ⟨hS_lb, hB_alg⟩ := meanTester_caseB_var_algebra hN40_r hN_sq_r hN_inv_r
        hε hε1 hn_ge hp_sq hcase hS_nonneg
      have hS_pos : 0 < S := lt_of_le_of_lt (by positivity) hS_lb
      have hW_K1_bound (x : Hypergrid (fun _ : ι ↦ 2)) :
          0 ≤ expectPMF p (fun y ↦ (innerSign x y) ^ 2) ∧
            expectPMF p (fun y ↦ (innerSign x y) ^ 2) ≤ n * √S := by
        refine ⟨expectPMF_nonneg p fun _ ↦ sq_nonneg _, ?_⟩
        rw [hW_K1 x]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (ι × ι))
          (fun q ↦ zmodTwoSign (x q.1) * zmodTwoSign (x q.2)) (fun q ↦ covMat q.1 q.2)
        have hsum1 : ∑ q : ι × ι, (zmodTwoSign (x q.1) * zmodTwoSign (x q.2)) * covMat q.1 q.2 =
            ∑ i : ι, ∑ j : ι, zmodTwoSign (x i) * zmodTwoSign (x j) * covMat i j :=
          Fintype.sum_prod_type _
        have hsum2 : ∑ q : ι × ι, (zmodTwoSign (x q.1) * zmodTwoSign (x q.2)) ^ 2 = n ^ 2 := by
          rw [Fintype.sum_prod_type]
          have h1 (i j : ι) : (zmodTwoSign (x i) * zmodTwoSign (x j)) ^ 2 = 1 := by
            rw [mul_pow, sq_zmodTwoSign, sq_zmodTwoSign, mul_one]
          simp [h1, n, sq]
        have hsum3 : ∑ q : ι × ι, (covMat q.1 q.2) ^ 2 = S := Fintype.sum_prod_type _
        rw [hsum1, hsum2, hsum3] at hcs
        have hle := Real.sqrt_le_sqrt hcs
        rw [Real.sqrt_mul (sq_nonneg n), Real.sqrt_sq hn_pos.le] at hle
        exact (le_abs_self _).trans (by rwa [Real.sqrt_sq_eq_abs] at hle)
      have hW_var : expectPMF (iidPMF N p) (fun xs ↦ (W xs - S) ^ 2) ≤
          4 * n * S * √S / (N : ℝ) + 2 * n ^ 2 * S / ((N : ℝ) * ((N : ℝ) - 1)) := by
        have hv := variance_uStat_le hN2 p (fun x y ↦ (innerSign x y) ^ 2)
          (fun x y ↦ by rw [innerSign_comm])
        rw [hEW] at hv
        have h1 : expectPMF p (fun x ↦ (expectPMF p (fun y ↦ (innerSign x y) ^ 2) - S) ^ 2) ≤
            n * S * √S := by
          have hexp : expectPMF p (fun x ↦ (expectPMF p (fun y ↦ (innerSign x y) ^ 2) - S) ^ 2) =
              expectPMF p (fun x ↦ (expectPMF p (fun y ↦ (innerSign x y) ^ 2)) ^ 2) - S ^ 2 := by
            have hpt : (fun x ↦ (expectPMF p (fun y ↦ (innerSign x y) ^ 2) - S) ^ 2) =
                fun x ↦ (expectPMF p (fun y ↦ (innerSign x y) ^ 2)) ^ 2 -
                  2 * S * expectPMF p (fun y ↦ (innerSign x y) ^ 2) + S ^ 2 := by ext x; ring
            rw [hpt, expectPMF_add, expectPMF_sub, expectPMF_const_mul, expectPMF_const, hEW]; ring
          have hle : expectPMF p (fun x ↦ (expectPMF p (fun y ↦ (innerSign x y) ^ 2)) ^ 2) ≤
              expectPMF p (fun x ↦ (n * √S) * expectPMF p (fun y ↦ (innerSign x y) ^ 2)) :=
            expectPMF_mono p fun x ↦ by
              have hb := hW_K1_bound x
              rw [sq]; exact mul_le_mul_of_nonneg_right hb.2 hb.1
          rw [expectPMF_const_mul, hEW] at hle
          have hS2_nn : 0 ≤ S ^ 2 := sq_nonneg S
          rw [hexp]; exact (sub_le_self _ hS2_nn).trans (hle.trans_eq (by ring))
        have h2 : expectPMF p (fun x ↦ expectPMF p (fun y ↦
            ((innerSign x y) ^ 2 - expectPMF p (fun z ↦ (innerSign x z) ^ 2) -
              expectPMF p (fun z ↦ (innerSign y z) ^ 2) + S) ^ 2)) ≤ n ^ 2 * S := by
          have hK_sym : ∀ x y : Hypergrid (fun _ : ι ↦ 2),
              (innerSign x y) ^ 2 = (innerSign y x) ^ 2 := fun x y ↦ by rw [innerSign_comm]
          let c : Hypergrid (fun _ : ι ↦ 2) → ℝ :=
            fun x ↦ expectPMF p (fun y ↦ (innerSign x y) ^ 2) - S
          have hEc : expectPMF p c = 0 := by
            dsimp [c]; rw [expectPMF_sub, expectPMF_const, hEW, sub_self]
          have hEK_c (x : Hypergrid (fun _ : ι ↦ 2)) :
              expectPMF p (fun y ↦ ((innerSign x y) ^ 2 - S) * c x) = c x ^ 2 := by
            rw [show (fun y ↦ ((innerSign x y) ^ 2 - S) * c x) =
                  fun y ↦ c x * ((innerSign x y) ^ 2 - S) by ext y; ring,
              expectPMF_const_mul, expectPMF_sub, expectPMF_const]
            dsimp [c]; ring
          have hE_K_cy :
              expectPMF p (fun x ↦ expectPMF p (fun y ↦ ((innerSign x y) ^ 2 - S) * c y)) =
                expectPMF p (fun y ↦ c y ^ 2) := by
            rw [expectPMF_def]; simp_rw [expectPMF_def, Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            have hsum1 : ∑ x : Hypergrid (fun _ : ι ↦ 2), p.toProbDist x *
                  (p.toProbDist y * (((innerSign x y) ^ 2 - S) * c y)) =
                p.toProbDist y * (c y * ∑ x : Hypergrid (fun _ : ι ↦ 2),
                  p.toProbDist x * ((innerSign y x) ^ 2 - S)) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [hK_sym x y]; ring
            have hsum2 : ∑ x : Hypergrid (fun _ : ι ↦ 2),
                p.toProbDist x * ((innerSign y x) ^ 2 - S) = c y := by
              rw [← expectPMF_def, expectPMF_sub, expectPMF_const]
            rw [hsum1, hsum2]; ring
          have hE_c_xy : expectPMF p (fun x ↦ expectPMF p (fun y ↦ c x * c y)) = 0 := by
            have hrow (x : Hypergrid (fun _ : ι ↦ 2)) :
                expectPMF p (fun y ↦ c x * c y) = 0 := by
              rw [expectPMF_const_mul, hEc, mul_zero]
            simp [hrow]
          have hid : expectPMF p (fun x ↦ expectPMF p (fun y ↦
              ((innerSign x y) ^ 2 - expectPMF p (fun z ↦ (innerSign x z) ^ 2) -
                expectPMF p (fun z ↦ (innerSign y z) ^ 2) + S) ^ 2)) =
              expectPMF p (fun x ↦ expectPMF p (fun y ↦ ((innerSign x y) ^ 2 - S) ^ 2)) -
              2 * expectPMF p (fun x ↦ c x ^ 2) := by
            have hpt (x y : Hypergrid (fun _ : ι ↦ 2)) :
                ((innerSign x y) ^ 2 - expectPMF p (fun z ↦ (innerSign x z) ^ 2) -
                  expectPMF p (fun z ↦ (innerSign y z) ^ 2) + S) ^ 2 =
                  (((innerSign x y) ^ 2 - S) ^ 2 - 2 * (((innerSign x y) ^ 2 - S) * c x) -
                    2 * (((innerSign x y) ^ 2 - S) * c y)) +
                    (c x ^ 2 + c y ^ 2 + 2 * (c x * c y)) := by
              dsimp [c]; ring
            have hrow (x : Hypergrid (fun _ : ι ↦ 2)) :
                expectPMF p (fun y ↦
                  ((innerSign x y) ^ 2 - expectPMF p (fun z ↦ (innerSign x z) ^ 2) -
                    expectPMF p (fun z ↦ (innerSign y z) ^ 2) + S) ^ 2) =
                  expectPMF p (fun y ↦ ((innerSign x y) ^ 2 - S) ^ 2) - 2 * c x ^ 2 -
                    2 * expectPMF p (fun y ↦ ((innerSign x y) ^ 2 - S) * c y) +
                    c x ^ 2 + expectPMF p (fun y ↦ c y ^ 2) +
                    2 * expectPMF p (fun y ↦ c x * c y) := by
              simp_rw [hpt]
              rw [expectPMF_add, expectPMF_sub, expectPMF_sub, expectPMF_add, expectPMF_add,
                expectPMF_const_mul, expectPMF_const_mul, expectPMF_const_mul, expectPMF_const,
                hEK_c x]
              ring
            simp_rw [hrow]
            rw [expectPMF_add, expectPMF_add, expectPMF_add, expectPMF_sub, expectPMF_sub,
              expectPMF_const_mul, expectPMF_const_mul, expectPMF_const_mul,
              expectPMF_const, hE_K_cy, hE_c_xy]
            ring
          have hcy_nn : 0 ≤ expectPMF p (fun x ↦ c x ^ 2) :=
            expectPMF_nonneg p fun _ ↦ sq_nonneg _
          have hEK2 : expectPMF p (fun x ↦ expectPMF p (fun y ↦ ((innerSign x y) ^ 2 - S) ^ 2)) ≤
              n ^ 2 * S := by
            have hexp1 : expectPMF p (fun x ↦ expectPMF p (fun y ↦ ((innerSign x y) ^ 2 - S) ^ 2)) =
                expectPMF p (fun x ↦ expectPMF p (fun y ↦ ((innerSign x y) ^ 2) ^ 2)) - S ^ 2 := by
              have hpt (x y : Hypergrid (fun _ : ι ↦ 2)) :
                  ((innerSign x y) ^ 2 - S) ^ 2 =
                    ((innerSign x y) ^ 2) ^ 2 - 2 * S * (innerSign x y) ^ 2 + S ^ 2 := by ring
              have hrow (x : Hypergrid (fun _ : ι ↦ 2)) :
                  expectPMF p (fun y ↦ ((innerSign x y) ^ 2 - S) ^ 2) =
                    expectPMF p (fun y ↦ ((innerSign x y) ^ 2) ^ 2) -
                      2 * S * expectPMF p (fun y ↦ (innerSign x y) ^ 2) + S ^ 2 := by
                simp_rw [hpt]
                rw [expectPMF_add, expectPMF_sub, expectPMF_const_mul, expectPMF_const]
              simp_rw [hrow]
              rw [expectPMF_add, expectPMF_sub, expectPMF_const_mul, expectPMF_const, hEW]; ring
            have hK2_pt (x y : Hypergrid (fun _ : ι ↦ 2)) :
                ((innerSign x y) ^ 2) ^ 2 ≤ n ^ 2 * (innerSign x y) ^ 2 := by
              have hb : (innerSign x y) ^ 2 ≤ n ^ 2 := by
                have h := abs_innerSign_le x y
                have hsq2 := pow_le_pow_left₀ (abs_nonneg _) h 2
                rwa [sq_abs] at hsq2
              rw [sq ((innerSign x y) ^ 2)]
              exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
            have hle : expectPMF p (fun x ↦ expectPMF p (fun y ↦ ((innerSign x y) ^ 2) ^ 2)) ≤
                n ^ 2 * S := by
              have hm1 : expectPMF p (fun x ↦ expectPMF p (fun y ↦ ((innerSign x y) ^ 2) ^ 2)) ≤
                  expectPMF p (fun x ↦ n ^ 2 * expectPMF p (fun y ↦ (innerSign x y) ^ 2)) :=
                expectPMF_mono p fun x ↦
                  (expectPMF_mono p fun y ↦ hK2_pt x y).trans_eq (expectPMF_const_mul p _ _)
              rw [expectPMF_const_mul, hEW] at hm1
              exact hm1
            have hS2_nn : 0 ≤ S ^ 2 := sq_nonneg S
            rw [hexp1]; exact (sub_le_self _ hS2_nn).trans hle
          exact hid.trans_le ((sub_le_self _ (mul_nonneg (by norm_num) hcy_nn)).trans hEK2)
        have hterm1 : (4 / (N : ℝ)) * expectPMF p (fun x ↦
            (expectPMF p (fun y ↦ (innerSign x y) ^ 2) - S) ^ 2) ≤
            4 * n * S * √S / (N : ℝ) := by
          calc (4 / (N : ℝ)) * expectPMF p (fun x ↦
                (expectPMF p (fun y ↦ (innerSign x y) ^ 2) - S) ^ 2)
              ≤ (4 / (N : ℝ)) * (n * S * √S) :=
                mul_le_mul_of_nonneg_left h1 (div_nonneg (by norm_num) hN_pos.le)
            _ = _ := by ring
        have hden_pos : 0 < (N : ℝ) * ((N : ℝ) - 1) :=
          mul_pos hN_pos (lt_of_lt_of_le (div_pos hN_pos two_pos) hNm1)
        have hterm2 : (2 / ((N : ℝ) * ((N : ℝ) - 1))) * expectPMF p (fun x ↦ expectPMF p (fun y ↦
            ((innerSign x y) ^ 2 - expectPMF p (fun z ↦ (innerSign x z) ^ 2) -
              expectPMF p (fun z ↦ (innerSign y z) ^ 2) + S) ^ 2)) ≤
            2 * n ^ 2 * S / ((N : ℝ) * ((N : ℝ) - 1)) := by
          calc (2 / ((N : ℝ) * ((N : ℝ) - 1))) * expectPMF p (fun x ↦ expectPMF p (fun y ↦
                ((innerSign x y) ^ 2 - expectPMF p (fun z ↦ (innerSign x z) ^ 2) -
                  expectPMF p (fun z ↦ (innerSign y z) ^ 2) + S) ^ 2))
              ≤ (2 / ((N : ℝ) * ((N : ℝ) - 1))) * (n ^ 2 * S) :=
                mul_le_mul_of_nonneg_left h2 (div_nonneg (by norm_num) hden_pos.le)
            _ = _ := by ring
        exact hv.trans (add_le_add hterm1 hterm2)
      have hacc_le : (meanTesterAlg (ι := ι) ε).acceptProb p ≤ 1 / 4 := by
        rw [SampleAlg.acceptProb_def, meanTesterAlg, SampleAlg.eval_ofBatch, toProbDist_map,
          ← probEvent_def]
        let EW := univ.filter fun xs : Fin N → Hypergrid (fun _ : ι ↦ 2) ↦ W xs ≤ 2 * n
        have hsub : univ.filter (fun xs ↦ decideFn xs = true) ⊆ EW := by
          intro xs hxs; have h := (Finset.mem_filter.mp hxs).2
          dsimp [decideFn] at h; rw [decide_eq_true_eq] at h
          exact Finset.mem_filter.mpr ⟨mem_univ _, h.1⟩
        have hprob_le : probEvent (iidPMF N p) (univ.filter fun xs ↦ decideFn xs = true) ≤
            probEvent (iidPMF N p) EW := by
          rw [probEvent_def, probEvent_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ PMF.toProbDist_nonneg _ _
        refine hprob_le.trans ?_
        have ht_pos : 0 < (23 / 25 : ℝ) * S := mul_pos (by norm_num) hS_pos
        have hcheb := probEvent_chebyshev_le (iidPMF N p) W S ht_pos EW fun xs hxs ↦ by
          have hle : W xs ≤ 2 * n := (Finset.mem_filter.mp hxs).2
          have hgap : (23 / 25 : ℝ) * S ≤ S - W xs := by
            have h2n : 2 * n ≤ (2 / 25 : ℝ) * S := by
              have hmul := mul_le_mul_of_nonneg_left hS_lb.le (by norm_num : (0 : ℝ) ≤ 2 / 25)
              have heq : (2 / 25 : ℝ) * (25 * n) = 2 * n := by ring
              rwa [heq] at hmul
            have hS_sub : (23 / 25 : ℝ) * S = S - (2 / 25 : ℝ) * S := by ring
            rw [hS_sub]
            exact sub_le_sub_left (hle.trans h2n) S
          exact hgap.trans (by rw [← neg_sub]; exact neg_le_abs _)
        refine hcheb.trans ?_
        refine (div_le_div_of_nonneg_right hW_var (sq_nonneg _)).trans hB_alg
      have hsum_ar := (meanTesterAlg (ι := ι) ε).acceptProb_add_rejectProb p
      have hrej_eq : (meanTesterAlg (ι := ι) ε).rejectProb p =
          1 - (meanTesterAlg (ι := ι) ε).acceptProb p := eq_sub_of_add_eq' hsum_ar
      rw [hrej_eq]
      exact le_sub_comm.mp (hacc_le.trans (by norm_num))

end MeanTester

end Papers.arxiv_2302_09013
