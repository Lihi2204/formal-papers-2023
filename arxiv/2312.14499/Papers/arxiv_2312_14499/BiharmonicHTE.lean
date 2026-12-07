module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyuan Hu, Zekun Shi, George Em
   Karniadakis, Kenji Kawaguchi, "Hutchinson Trace Estimation for High-Dimensional and
   High-Order Physics-Informed Neural Networks", arXiv:2312.14499 (v2),
   https://arxiv.org/abs/2312.14499, DOI: https://doi.org/10.1016/j.cma.2024.116883. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14499.Defs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Biharmonic Hutchinson Trace Estimation and Spherical-Shell Benchmarks

This module formalizes the fourth-order biharmonic operator results and spherical-shell
benchmark boundary conditions from Z. Hu, Z. Shi, G. E. Karniadakis, and K. Kawaguchi,
*Hutchinson Trace Estimation for High-Dimensional and High-Order Physics-Informed Neural
Networks* (`arXiv:2312.14499v2`). All theorems are proved with zero `sorry`s under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2312_14499.laplacian_eq_sum_partialDeriv`,
  `Papers.arxiv_2312_14499.biharmonic_eq_sum_fourthGrad`: coordinate expansions of the
  Laplacian $\Delta f(x) = \sum_{i=1}^d \partial_{x_i}^2 f(x)$ and biharmonic operator
  $\Delta^2 u(x) = \sum_{i,j=1}^d \partial_{x_i}^2 \partial_{x_j}^2 u(x)$.
- `Papers.arxiv_2312_14499.partialDeriv_comm`,
  `Papers.arxiv_2312_14499.fourthGrad_swap_12`,
  `Papers.arxiv_2312_14499.fourthGrad_swap_23`,
  `Papers.arxiv_2312_14499.fourthGrad_swap_34`: Schwarz symmetry of second- and
  fourth-order coordinate partial derivatives.
- `Papers.arxiv_2312_14499.IsStdGaussianVector.integral_fourthTensorVP_of_symm`,
  `Papers.arxiv_2312_14499.IsStdGaussianVector.integral_hessianFourthTVP`: Gaussian
  fourth-order tensor-vector product (TVP) identity
  $\Delta^2 u(x) = \frac{1}{3} \mathbb{E}_{v \sim \mathcal{N}(0, I_d)}[\nabla^4 u(x)[v,v,v,v]]$.
- `Papers.arxiv_2312_14499.biharmonicHTEEst_unbiased`,
  `Papers.arxiv_2312_14499.biharmonicHTEEst_tendsto_ae`: unbiasedness and almost-sure
  strong-law convergence of the $V$-sample Gaussian HTE estimator for $\Delta^2 u(x)$.
- `Papers.arxiv_2312_14499.annulusAnsatz_eq_zero_of_norm_eq_one`,
  `Papers.arxiv_2312_14499.annulusAnsatz_eq_zero_of_norm_eq_two`,
  `Papers.arxiv_2312_14499.biharmonicExactSol_eq_zero_of_norm_eq_one`,
  `Papers.arxiv_2312_14499.biharmonicExactSol_eq_zero_of_norm_eq_two`: homogeneous Dirichlet
  boundary conditions on the spherical shell $\{1 < \|x\|_2 < 2\}$.

## Source correspondence

- `main.tex` Section 3.4 (lines 286–307) and Appendix A.4 (lines 728–756): biharmonic
  coordinate expansion (`eq` at line 288) and Theorem 3.4 (`thm:biharmonic`, line 292).
- `main.tex` Section 4.3 (lines 530–546): three-body inseparable biharmonic exact solution
  and hard-constraint spherical-shell neural network ansatz on $\{1 < \|x\|_2 < 2\}$.
-/

namespace Papers.arxiv_2312_14499

open MeasureTheory ProbabilityTheory Filter TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

public section

section CoordinateCalculus

variable {d : ℕ}

/-- Smoothness preservation for coordinate partial derivatives on `EuclideanSpace ℝ (Fin d)`:
if $f \in C^n$, then $\partial_{x_i} f \in C^m$ whenever $m + 1 \le n$. -/
theorem contDiff_partialDeriv_of_le {n m : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ n f) (hm : m + 1 ≤ n) (i : Fin d) :
    ContDiff ℝ m (partialDeriv i f) := by
  have heq : partialDeriv i f =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)) ∘ fderiv ℝ f := by
    ext x
    rfl
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.comp
    (hf.fderiv_right hm)

/-- Smoothness preservation for coordinate partial derivatives of order $n + 1$: if
$f \in C^{n+1}$, then $\partial_{x_i} f \in C^n$. -/
theorem contDiff_partialDeriv {n : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ (n + 1) f) (i : Fin d) :
    ContDiff ℝ n (partialDeriv i f) :=
  contDiff_partialDeriv_of_le hf le_rfl i

private lemma partialDeriv_eq_fun (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    partialDeriv i f = fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1) :=
  rfl

private lemma partialDeriv_finset_sum {ι : Type*} (s : Finset ι)
    {g : ι → EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hg : ∀ j ∈ s, DifferentiableAt ℝ (g j) x) (i : Fin d) :
    partialDeriv i (fun y ↦ ∑ j ∈ s, g j y) x = ∑ j ∈ s, partialDeriv i (g j) x := by
  simp only [partialDeriv_def]
  rw [fderiv_fun_sum hg, sum_apply]

/-- Coordinate expansion of the Laplacian on `EuclideanSpace ℝ (Fin d)`: for $f \in C^2$,
$\Delta f(x) = \sum_{i=1}^d \partial_{x_i}^2 f(x)$. -/
theorem laplacian_eq_sum_partialDeriv {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin d)) :
    Laplacian.laplacian f x = ∑ i : Fin d, partialDeriv i (partialDeriv i f) x := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero x
  rw [laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hf1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [EuclideanSpace.basisFun_apply]
  rw [partialDeriv_def, partialDeriv_eq_fun]

/-- Coordinate expansion of the biharmonic operator on `EuclideanSpace ℝ (Fin d)`
(`main.tex` line 288): for $u \in C^4$,
$\Delta^2 u(x) = \sum_{i=1}^d \sum_{j=1}^d \partial_{x_i}^2 \partial_{x_j}^2 u(x)$. -/
theorem biharmonic_eq_sum_fourthGrad {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 4 u) (x : EuclideanSpace ℝ (Fin d)) :
    biharmonic u x = ∑ i : Fin d, ∑ j : Fin d, fourthGrad u x i i j j := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)
  have hΔu : ContDiff ℝ 2 (Laplacian.laplacian u) :=
    hu.laplacian (by norm_num : (2 : WithTop ℕ∞) + 2 ≤ 4)
  rw [biharmonic_def, laplacian_eq_sum_partialDeriv hΔu x]
  have hfun : Laplacian.laplacian u =
      fun y ↦ ∑ j : Fin d, partialDeriv j (partialDeriv j u) y := by
    ext y
    exact laplacian_eq_sum_partialDeriv hu2 y
  rw [hfun]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h2 : ∀ j : Fin d, ContDiff ℝ 2 (partialDeriv j (partialDeriv j u)) := fun j ↦
    contDiff_partialDeriv (n := 2) (contDiff_partialDeriv (n := 3) hu j) j
  have hinner : partialDeriv i (fun y ↦ ∑ j : Fin d, partialDeriv j (partialDeriv j u) y) =
      fun y ↦ ∑ j : Fin d, partialDeriv i (partialDeriv j (partialDeriv j u)) y := by
    ext y
    exact partialDeriv_finset_sum Finset.univ
      (fun j _ ↦ (h2 j).differentiable (by norm_num) y) i
  rw [hinner, partialDeriv_finset_sum Finset.univ]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rfl
  · intro j _
    exact (contDiff_partialDeriv (n := 1) (h2 j) i).differentiable one_ne_zero x

/-- Symmetry of second-order coordinate partial derivatives: for $f \in C^2$,
$\partial_{x_i} \partial_{x_j} f(x) = \partial_{x_j} \partial_{x_i} f(x)$. -/
theorem partialDeriv_comm {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero x
  have hsymm : IsSymmSndFDerivAt ℝ f x :=
    hf.contDiffAt.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2)
  have hstep : ∀ a b : Fin d, partialDeriv a (partialDeriv b f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    rw [partialDeriv_def, partialDeriv_eq_fun,
      fderiv_clm_apply hf1 (differentiableAt_const (EuclideanSpace.single b 1))]
    simp
  rw [hstep i j, hstep j i, hsymm.eq]

/-- Swap symmetry in the first two indices of the fourth-order derivative tensor:
$\partial_{x_i}\partial_{x_j}\partial_{x_k}\partial_{x_l} u(x) =
\partial_{x_j}\partial_{x_i}\partial_{x_k}\partial_{x_l} u(x)$. -/
theorem fourthGrad_swap_12 {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 4 u) (x : EuclideanSpace ℝ (Fin d)) (i j k l : Fin d) :
    fourthGrad u x i j k l = fourthGrad u x j i k l := by
  have hkl : ContDiff ℝ 2 (partialDeriv k (partialDeriv l u)) :=
    contDiff_partialDeriv (n := 2) (contDiff_partialDeriv (n := 3) hu l) k
  exact partialDeriv_comm hkl i j x

/-- Swap symmetry in the middle two indices of the fourth-order derivative tensor:
$\partial_{x_i}\partial_{x_j}\partial_{x_k}\partial_{x_l} u(x) =
\partial_{x_i}\partial_{x_k}\partial_{x_j}\partial_{x_l} u(x)$. -/
theorem fourthGrad_swap_23 {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 4 u) (x : EuclideanSpace ℝ (Fin d)) (i j k l : Fin d) :
    fourthGrad u x i j k l = fourthGrad u x i k j l := by
  have hl : ContDiff ℝ 2 (partialDeriv l u) :=
    (contDiff_partialDeriv (n := 3) hu l).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hfun : partialDeriv j (partialDeriv k (partialDeriv l u)) =
      partialDeriv k (partialDeriv j (partialDeriv l u)) := by
    ext y
    exact partialDeriv_comm hl j k y
  simp only [fourthGrad_def, hfun]

/-- Swap symmetry in the last two indices of the fourth-order derivative tensor:
$\partial_{x_i}\partial_{x_j}\partial_{x_k}\partial_{x_l} u(x) =
\partial_{x_i}\partial_{x_j}\partial_{x_l}\partial_{x_k} u(x)$. -/
theorem fourthGrad_swap_34 {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 4 u) (x : EuclideanSpace ℝ (Fin d)) (i j k l : Fin d) :
    fourthGrad u x i j k l = fourthGrad u x i j l k := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)
  have hfun : partialDeriv k (partialDeriv l u) = partialDeriv l (partialDeriv k u) := by
    ext y
    exact partialDeriv_comm hu2 k l y
  simp only [fourthGrad_def, hfun]

end CoordinateCalculus

section GaussianBiharmonicHTE

variable {d : ℕ}

private def coordCount (i j k l m : Fin d) : ℕ :=
  (if i = m then 1 else 0) + (if j = m then 1 else 0) +
    (if k = m then 1 else 0) + (if l = m then 1 else 0)

private lemma coordCount_le_four (i j k l m : Fin d) : coordCount i j k l m ≤ 4 := by
  simp only [coordCount]
  split_ifs <;> omega

private lemma prod_pow_ite_eq (w : Fin d → ℝ) (a : Fin d) :
    ∏ m : Fin d, w m ^ (if a = m then 1 else 0) = w a := by
  rw [Finset.prod_eq_single a]
  · simp
  · intro m _ hma
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hma), pow_zero]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

private lemma prod_pow_coordCount (w : Fin d → ℝ) (i j k l : Fin d) :
    ∏ m : Fin d, w m ^ coordCount i j k l m = w i * w j * w k * w l := by
  simp only [coordCount, pow_add, Finset.prod_mul_distrib, prod_pow_ite_eq]

private def gaussFourthWeight (i j k l : Fin d) : ℝ :=
  if i = j ∧ j = k ∧ k = l then 3
  else if (i = j ∧ k = l ∧ i ≠ k) ∨ (i = k ∧ j = l ∧ i ≠ j) ∨ (i = l ∧ j = k ∧ i ≠ j) then 1
  else 0

private lemma IsStdGaussianVector.integral_pow_three_coord {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {v : Ω → Fin d → ℝ} (hv : IsStdGaussianVector P v) (i : Fin d) :
    ∫ ω, v ω i ^ 3 ∂P = 0 := by
  change ∫ ω, ((fun x : ℝ ↦ x ^ 3) ∘ (fun ω ↦ v ω i)) ω ∂P = 0
  rw [(hv.2 i).integral_comp (continuous_pow 3).measurable.aestronglyMeasurable]
  have h3 := centralMoment_id_two_mul_add_one_gaussianReal 0 1 1
  simp only [centralMoment, Pi.pow_apply, Pi.sub_apply, id_eq,
    Nat.reduceMul, Nat.reduceAdd] at h3
  rw [integral_id_gaussianReal] at h3
  simpa only [sub_zero] using h3

private lemma IsStdGaussianVector.integral_pow_coordCount_of_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v : Ω → Fin d → ℝ}
    (hv : IsStdGaussianVector P v) (i j k l m : Fin d) :
    (coordCount i j k l m = 0 → ∫ ω, v ω m ^ coordCount i j k l m ∂P = 1) ∧
    (coordCount i j k l m = 1 → ∫ ω, v ω m ^ coordCount i j k l m ∂P = 0) ∧
    (coordCount i j k l m = 2 → ∫ ω, v ω m ^ coordCount i j k l m ∂P = 1) ∧
    (coordCount i j k l m = 3 → ∫ ω, v ω m ^ coordCount i j k l m ∂P = 0) ∧
    (coordCount i j k l m = 4 → ∫ ω, v ω m ^ coordCount i j k l m ∂P = 3) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · simp [h]
  · simpa [h] using hv.integral_coord m
  · simpa [h] using hv.integral_sq_coord m
  · simpa [h] using hv.integral_pow_three_coord m
  · simpa [h] using hv.integral_pow_four_coord m

private lemma coordCount_eq_four_imp (i j k l m : Fin d) (h : coordCount i j k l m = 4) :
    i = m ∧ j = m ∧ k = m ∧ l = m := by
  simp only [coordCount] at h
  split_ifs at h <;> omega

private lemma coordCount_self_eq_two_imp (i j k l : Fin d) (h : coordCount i j k l i = 2) :
    (i = j ∧ i ≠ k ∧ i ≠ l) ∨ (i = k ∧ i ≠ j ∧ i ≠ l) ∨ (i = l ∧ i ≠ j ∧ i ≠ k) := by
  simp only [coordCount, ↓reduceIte] at h
  split_ifs at h <;> omega

private lemma prod_integral_pow_coordCount_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {v : Ω → Fin d → ℝ} (hv : IsStdGaussianVector P v)
    (i j k l : Fin d) :
    (∏ m : Fin d, ∫ ω, v ω m ^ coordCount i j k l m ∂P) = gaussFourthWeight i j k l := by
  by_cases hodd : ∃ m : Fin d, coordCount i j k l m = 1 ∨ coordCount i j k l m = 3
  · rcases hodd with ⟨m₀, hm₀ | hm₀⟩
    · have hzero : ∫ ω, v ω m₀ ^ coordCount i j k l m₀ ∂P = 0 :=
        (hv.integral_pow_coordCount_of_eq i j k l m₀).2.1 hm₀
      rw [Finset.prod_eq_zero (Finset.mem_univ m₀) hzero]
      simp only [gaussFourthWeight]
      split_ifs with h1 h2
      · exfalso; simp only [coordCount] at hm₀; split_ifs at hm₀ <;> omega
      · exfalso; simp only [coordCount] at hm₀; split_ifs at hm₀ <;> omega
      · rfl
    · have hzero : ∫ ω, v ω m₀ ^ coordCount i j k l m₀ ∂P = 0 :=
        (hv.integral_pow_coordCount_of_eq i j k l m₀).2.2.2.1 hm₀
      rw [Finset.prod_eq_zero (Finset.mem_univ m₀) hzero]
      simp only [gaussFourthWeight]
      split_ifs with h1 h2
      · exfalso; simp only [coordCount] at hm₀; split_ifs at hm₀ <;> omega
      · exfalso; simp only [coordCount] at hm₀; split_ifs at hm₀ <;> omega
      · rfl
  · push Not at hodd
    have heven : ∀ m : Fin d,
        coordCount i j k l m = 0 ∨ coordCount i j k l m = 2 ∨ coordCount i j k l m = 4 := by
      intro m
      have hle := coordCount_le_four i j k l m
      have h1 := (hodd m).1
      have h3 := (hodd m).2
      omega
    simp only [gaussFourthWeight]
    split_ifs with h1 h2
    · rcases h1 with ⟨rfl, rfl, rfl⟩
      rw [Finset.prod_eq_single i]
      · have hci : coordCount i i i i i = 4 := by simp [coordCount]
        exact (hv.integral_pow_coordCount_of_eq i i i i i).2.2.2.2 hci
      · intro m _ hmi
        have hcm : coordCount i i i i m = 0 := by simp [coordCount, Ne.symm hmi]
        exact (hv.integral_pow_coordCount_of_eq i i i i m).1 hcm
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · refine Finset.prod_eq_one fun m _ ↦ ?_
      rcases heven m with hm | hm | hm
      · exact (hv.integral_pow_coordCount_of_eq i j k l m).1 hm
      · exact (hv.integral_pow_coordCount_of_eq i j k l m).2.2.1 hm
      · exfalso
        obtain ⟨rfl, rfl, rfl, rfl⟩ := coordCount_eq_four_imp i j k l m hm
        exact h1 ⟨rfl, rfl, rfl⟩
    · exfalso
      have hi_pos : 1 ≤ coordCount i j k l i := by simp only [coordCount, ↓reduceIte]; omega
      rcases heven i with hci | hci | hci
      · omega
      · rcases coordCount_self_eq_two_imp i j k l hci with
          ⟨rfl, hik, hil⟩ | ⟨rfl, hij, hil⟩ | ⟨rfl, hij, hik⟩
        · have hk_pos : 1 ≤ coordCount i i k l k := by simp only [coordCount, ↓reduceIte]; omega
          rcases heven k with hck | hck | hck
          · omega
          · simp only [coordCount, ↓reduceIte, hik] at hck
            split_ifs at hck with hkl <;> [exact h2 (Or.inl ⟨rfl, hkl.symm, hik⟩); omega]
          · obtain ⟨h1', _, _, _⟩ := coordCount_eq_four_imp i i k l k hck
            exact hik h1'
        · have hj_pos : 1 ≤ coordCount i j i l j := by simp only [coordCount, ↓reduceIte]; omega
          rcases heven j with hcj | hcj | hcj
          · omega
          · simp only [coordCount, ↓reduceIte, hij] at hcj
            split_ifs at hcj with hjl <;> [exact h2 (Or.inr (Or.inl ⟨rfl, hjl.symm, hij⟩)); omega]
          · obtain ⟨h1', _, _, _⟩ := coordCount_eq_four_imp i j i l j hcj
            exact hij h1'
        · have hj_pos : 1 ≤ coordCount i j k i j := by simp only [coordCount, ↓reduceIte]; omega
          rcases heven j with hcj | hcj | hcj
          · omega
          · simp only [coordCount, ↓reduceIte, hij] at hcj
            split_ifs at hcj with hjk <;>
              [exact h2 (Or.inr (Or.inr ⟨rfl, hjk.symm, hij⟩)); omega]
          · obtain ⟨h1', _, _, _⟩ := coordCount_eq_four_imp i j k i j hcj
            exact hij h1'
      · obtain ⟨_, hj, hk, hl⟩ := coordCount_eq_four_imp i j k l i hci
        exact h1 ⟨hj.symm, hj.trans hk.symm, hk.trans hl.symm⟩

private lemma gaussFourthWeight_decomp (T : Fin d → Fin d → Fin d → Fin d → ℝ)
    (i j k l : Fin d) :
    T i j k l * gaussFourthWeight i j k l =
      (if i = j ∧ j = k ∧ k = l then 3 * T i j k l else 0) +
      (if i = j ∧ k = l ∧ i ≠ k then T i j k l else 0) +
      (if i = k ∧ j = l ∧ i ≠ j then T i j k l else 0) +
      (if i = l ∧ j = k ∧ i ≠ j then T i j k l else 0) := by
  by_cases h1 : i = j ∧ j = k ∧ k = l
  · rcases h1 with ⟨rfl, rfl, rfl⟩
    simp only [gaussFourthWeight, true_and, ↓reduceIte, ne_eq, not_true_eq_false,
      and_false, add_zero]
    ring
  · by_cases h2 : i = j ∧ k = l ∧ i ≠ k
    · rcases h2 with ⟨rfl, rfl, hik⟩
      simp [gaussFourthWeight, hik]
    · by_cases h3 : i = k ∧ j = l ∧ i ≠ j
      · rcases h3 with ⟨rfl, rfl, hij⟩
        simp [gaussFourthWeight, hij]
      · by_cases h4 : i = l ∧ j = k ∧ i ≠ j
        · rcases h4 with ⟨rfl, rfl, hij⟩
          simp [gaussFourthWeight, hij]
        · simp [gaussFourthWeight, h1, h2, h3, h4]

private lemma sum_gaussFourthWeight_of_symm (T : Fin d → Fin d → Fin d → Fin d → ℝ)
    (h23 : ∀ i j k l, T i j k l = T i k j l)
    (h34 : ∀ i j k l, T i j k l = T i j l k) :
    (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      T i j k l * gaussFourthWeight i j k l) =
      3 * ∑ i : Fin d, ∑ j : Fin d, T i i j j := by
  simp_rw [gaussFourthWeight_decomp, Finset.sum_add_distrib]
  have hs1 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      if i = j ∧ j = k ∧ k = l then 3 * T i j k l else 0) =
      ∑ i : Fin d, 3 * T i i i i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hli; simp [Ne.symm hli]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro k _ hki
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        simp [Ne.symm hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro j _ hji
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hs2 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      if i = j ∧ k = l ∧ i ≠ k then T i j k l else 0) =
      ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, T i i j j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hik : i ≠ k := (Finset.ne_of_mem_erase hk).symm
      rw [Finset.sum_eq_single k]
      · simp [hik]
      · intro l _ hlk; simp [Ne.symm hlk]
      · intro hk'; exact absurd (Finset.mem_univ k) hk'
    · intro j _ hji
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hs3 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      if i = k ∧ j = l ∧ i ≠ j then T i j k l else 0) =
      ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, T i i j j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [hij, h23 i j i j]
      · intro l _ hlj; simp [Ne.symm hlj]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    · intro k _ hki
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      simp [Ne.symm hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hs4 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      if i = l ∧ j = k ∧ i ≠ j then T i j k l else 0) =
      ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, T i i j j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp [hij, h34 i j j i, h23 i j i j]
      · intro l _ hli; simp [Ne.symm hli]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro k _ hkj
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      simp [Ne.symm hkj]
    · intro hj'; exact absurd (Finset.mem_univ j) hj'
  rw [hs1, hs2, hs3, hs4]
  have hcombine : ∀ i : Fin d,
      3 * T i i i i +
        (∑ j ∈ Finset.univ.erase i, T i i j j) +
        (∑ j ∈ Finset.univ.erase i, T i i j j) +
        (∑ j ∈ Finset.univ.erase i, T i i j j) =
      3 * ∑ j : Fin d, T i i j j := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hcombine i

private lemma IsStdGaussianVector.integrable_pow_four_coord {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {v : Ω → Fin d → ℝ} (hv : IsStdGaussianVector P v) (i : Fin d) :
    Integrable (fun ω ↦ v ω i ^ 4) P := by
  have hm := (hv.memLp_coord i 4).integrable_norm_rpow (by norm_num) (by norm_num)
  refine hm.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, show ((4 : ℝ≥0) : ℝ≥0∞).toReal = (4 : ℕ) by norm_num, Real.rpow_natCast]
  calc |v ω i| ^ (4 : ℕ) = (|v ω i| ^ 2) ^ 2 := by ring
    _ = (v ω i ^ 2) ^ 2 := by rw [sq_abs]
    _ = v ω i ^ 4 := by ring

private lemma abs_four_mul_le_sum_pow_four (a b c e : ℝ) :
    |a * b * c * e| ≤ a ^ 4 + b ^ 4 + c ^ 4 + e ^ 4 := by
  have h1 : 2 * (a ^ 2 * b ^ 2) ≤ a ^ 4 + b ^ 4 := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  have h2 : 2 * (c ^ 2 * e ^ 2) ≤ c ^ 4 + e ^ 4 := by nlinarith [sq_nonneg (c ^ 2 - e ^ 2)]
  have h3 : 2 * (a * b * (c * e)) ≤ (a * b) ^ 2 + (c * e) ^ 2 := by
    nlinarith [sq_nonneg (a * b - c * e)]
  have h4 : -2 * (a * b * (c * e)) ≤ (a * b) ^ 2 + (c * e) ^ 2 := by
    nlinarith [sq_nonneg (a * b + c * e)]
  rw [abs_le]
  constructor <;> nlinarith

/-- Integrability of any four-fold coordinate product $v_i v_j v_k v_l$ of a standard Gaussian
vector $v \sim \mathcal{N}(0, I_d)$. -/
theorem IsStdGaussianVector.integrable_coord_four_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {v : Ω → Fin d → ℝ} (hv : IsStdGaussianVector P v) (i j k l : Fin d) :
    Integrable (fun ω ↦ v ω i * v ω j * v ω k * v ω l) P := by
  have hdom : Integrable (fun ω ↦ v ω i ^ 4 + v ω j ^ 4 + v ω k ^ 4 + v ω l ^ 4) P :=
    (((hv.integrable_pow_four_coord i).add (hv.integrable_pow_four_coord j)).add
      (hv.integrable_pow_four_coord k)).add (hv.integrable_pow_four_coord l)
  have hmeas : AEStronglyMeasurable (fun ω ↦ v ω i * v ω j * v ω k * v ω l) P :=
    (((hv.aemeasurable_coord i).aestronglyMeasurable.mul
      (hv.aemeasurable_coord j).aestronglyMeasurable).mul
      (hv.aemeasurable_coord k).aestronglyMeasurable).mul
      (hv.aemeasurable_coord l).aestronglyMeasurable
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  simpa only [Real.norm_eq_abs] using abs_four_mul_le_sum_pow_four (v ω i) (v ω j) (v ω k) (v ω l)

/-- Integrability of any fourth-order tensor-vector product $T[v, v, v, v]$ for a standard
Gaussian vector $v \sim \mathcal{N}(0, I_d)$. -/
theorem IsStdGaussianVector.integrable_fourthTensorVP {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {v : Ω → Fin d → ℝ} (hv : IsStdGaussianVector P v)
    (T : Fin d → Fin d → Fin d → Fin d → ℝ) :
    Integrable (fun ω ↦ fourthTensorVP T (v ω)) P := by
  simp_rw [fourthTensorVP_def]
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ ?_
  have hmul : Integrable (fun ω ↦ T i j k l * (v ω i * v ω j * v ω k * v ω l)) P :=
    (hv.integrable_coord_four_mul i j k l).const_mul (T i j k l)
  refine hmul.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  ring

/-- Integrability of the fourth-order derivative tensor-vector product
$\frac{\partial^4 u}{\partial x^4}(x)[v, v, v, v]$ for a standard Gaussian vector
$v \sim \mathcal{N}(0, I_d)$. -/
theorem IsStdGaussianVector.integrable_hessianFourthTVP {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {v : Ω → Fin d → ℝ} (hv : IsStdGaussianVector P v)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ hessianFourthTVP u x (v ω)) P :=
  hv.integrable_fourthTensorVP (fourthGrad u x)

/-- Gaussian fourth-order tensor-vector product identity (`main.tex` Appendix A.4, lines
746–755): for any symmetric 4-tensor $T \in \mathbb{R}^{d \times d \times d \times d}$ and
$v \sim \mathcal{N}(0, I_d)$,
$\mathbb{E}[T[v, v, v, v]] = 3 \sum_{i,j=1}^d T_{iijj}$. -/
theorem IsStdGaussianVector.integral_fourthTensorVP_of_symm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v : Ω → Fin d → ℝ}
    (hv : IsStdGaussianVector P v) (T : Fin d → Fin d → Fin d → Fin d → ℝ)
    (h12 : ∀ i j k l, T i j k l = T j i k l)
    (h23 : ∀ i j k l, T i j k l = T i k j l)
    (h34 : ∀ i j k l, T i j k l = T i j l k) :
    ∫ ω, fourthTensorVP T (v ω) ∂P = 3 * ∑ i : Fin d, ∑ j : Fin d, T i i j j := by
  have _ := h12
  simp_rw [fourthTensorVP_def]
  have hint : ∀ i j k l : Fin d,
      Integrable (fun ω ↦ T i j k l * v ω i * v ω j * v ω k * v ω l) P := by
    intro i j k l
    refine ((hv.integrable_coord_four_mul i j k l).const_mul (T i j k l)).congr
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    ring
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint i j k l]
  have hsum : (∑ i : Fin d, ∫ ω, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      T i j k l * v ω i * v ω j * v ω k * v ω l ∂P) =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        T i j k l * gaussFourthWeight i j k l := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun l _ ↦ hint i j k l]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint i j k l]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ hint i j k l]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have heq : (fun ω ↦ T i j k l * v ω i * v ω j * v ω k * v ω l) =
        fun ω ↦ T i j k l * (∏ m : Fin d, v ω m ^ coordCount i j k l m) := by
      ext ω
      rw [prod_pow_coordCount]
      ring
    rw [heq, integral_const_mul,
      hv.1.integral_fun_prod_comp (fun m ↦ hv.aemeasurable_coord m)
        (fun m ↦ (continuous_pow (coordCount i j k l m)).measurable.aestronglyMeasurable),
      prod_integral_pow_coordCount_eq hv i j k l]
  rw [hsum, sum_gaussFourthWeight_of_symm T h23 h34]

/-- **Theorem 3.4** (`thm:biharmonic`, `main.tex` line 292): for $u \in C^4$ and
$v \sim \mathcal{N}(0, I_d)$, the biharmonic operator admits the unbiased Gaussian
fourth-order tensor-vector product representation
$\Delta^2 u(x) = \frac{1}{3} \mathbb{E}_{v \sim \mathcal{N}(0, I_d)}
\left[\frac{\partial^4 u}{\partial x^4}(x)[v, v, v, v]\right]$. -/
theorem IsStdGaussianVector.integral_hessianFourthTVP {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v : Ω → Fin d → ℝ}
    (hv : IsStdGaussianVector P v) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 4 u) (x : EuclideanSpace ℝ (Fin d)) :
    biharmonic u x = (1 / 3 : ℝ) * ∫ ω, hessianFourthTVP u x (v ω) ∂P := by
  simp_rw [hessianFourthTVP_def]
  rw [hv.integral_fourthTensorVP_of_symm (fourthGrad u x)
    (fourthGrad_swap_12 hu x) (fourthGrad_swap_23 hu x) (fourthGrad_swap_34 hu x),
    ← biharmonic_eq_sum_fourthGrad hu x]
  ring

/-- Unbiasedness of the $V$-sample Gaussian HTE biharmonic estimator (`main.tex` line 296):
for $V > 0$, $u \in C^4$, and standard Gaussian probes $v_1, \dots, v_V \sim \mathcal{N}(0, I_d)$,
$\mathbb{E}\left[\frac{1}{3V} \sum_{k=1}^V \frac{\partial^4 u}{\partial x^4}(x)
[v_k, v_k, v_k, v_k]\right] = \Delta^2 u(x)$. -/
theorem biharmonicHTEEst_unbiased {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V : ℕ} (hV : 0 < V) {v : Fin V → Ω → Fin d → ℝ}
    (hv : ∀ k : Fin V, IsStdGaussianVector P (v k))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 4 u)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, biharmonicHTEEst u x V (fun k ↦ v k ω) ∂P = biharmonic u x := by
  simp_rw [biharmonicHTEEst_def]
  rw [integral_const_mul,
    integral_finsetSum _ fun k _ ↦ (hv k).integrable_hessianFourthTVP u x]
  have hterm : ∀ k : Fin V, ∫ ω, hessianFourthTVP u x (v k ω) ∂P = 3 * biharmonic u x := by
    intro k
    have h := (hv k).integral_hessianFourthTVP hu x
    linarith
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hVne : (V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hV)
  field_simp

/-- Almost-sure convergence (Strong Law of Large Numbers) of the Gaussian HTE biharmonic
estimator as the sample size $V \to \infty$ for i.i.d. standard Gaussian probes
$v_k \sim \mathcal{N}(0, I_d)$. -/
theorem biharmonicHTEEst_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {v : ℕ → Ω → Fin d → ℝ}
    (hv0 : IsStdGaussianVector P (v 0))
    (hindep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) v))
    (hident : ∀ k : ℕ, IdentDistrib (v k) (v 0) P P)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 4 u)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P, Tendsto (fun V : ℕ ↦ biharmonicHTEEst u x V (fun k ↦ v k.1 ω))
      atTop (𝓝 (biharmonic u x)) := by
  let φ : (Fin d → ℝ) → ℝ := fun w ↦ (1 / 3 : ℝ) * hessianFourthTVP u x w
  have hφ_cont : Continuous φ := by
    simp only [φ, hessianFourthTVP_def, fourthTensorVP_def]
    fun_prop
  let X : ℕ → Ω → ℝ := fun k ω ↦ φ (v k ω)
  have hint : Integrable (X 0) P := (hv0.integrable_hessianFourthTVP u x).const_mul (1 / 3)
  have hindepX : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) X) :=
    fun i j hij ↦ (hindep hij).comp hφ_cont.measurable hφ_cont.measurable
  have hidentX : ∀ k : ℕ, IdentDistrib (X k) (X 0) P P :=
    fun k ↦ (hident k).comp hφ_cont.measurable
  have hmean : ∫ ω, X 0 ω ∂P = biharmonic u x := by
    simp only [X, φ]
    rw [integral_const_mul, ← hv0.integral_hessianFourthTVP hu x]
  filter_upwards [ProbabilityTheory.strong_law_ae_real X hint hindepX hidentX] with ω hω
  rw [hmean] at hω
  have hrewrite : (fun V : ℕ ↦ (∑ k ∈ Finset.range V, X k ω) / (V : ℝ)) =
      fun V : ℕ ↦ biharmonicHTEEst u x V (fun k ↦ v k.1 ω) := by
    ext V
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [X, φ, biharmonicHTEEst_def, ← Finset.mul_sum]
    ring
  rwa [hrewrite] at hω

end GaussianBiharmonicHTE

section SphericalShellBenchmarks

variable {d : ℕ}

private lemma biharmonicExactSol_eq (c : Fin (d - 2) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    biharmonicExactSol c x = (1 - ‖x‖ ^ 2) * (4 - ‖x‖ ^ 2) * ∑ i : Fin (d - 2),
      let i0 : Fin d := ⟨i.1, by omega⟩
      let i1 : Fin d := ⟨i.1 + 1, by omega⟩
      let i2 : Fin d := ⟨i.1 + 2, by omega⟩
      c i * Real.exp (x i0 * x i1 * x i2) :=
  rfl

/-- Hard-constraint spherical-shell ansatz vanishes on the inner sphere $\|x\|_2 = 1$
(`main.tex` line 545). -/
theorem annulusAnsatz_eq_zero_of_norm_eq_one (u : EuclideanSpace ℝ (Fin d) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1) :
    annulusAnsatz u x = 0 := by
  rw [annulusAnsatz_def, hx]
  norm_num

/-- Hard-constraint spherical-shell ansatz vanishes on the outer sphere $\|x\|_2 = 2$
(`main.tex` line 545). -/
theorem annulusAnsatz_eq_zero_of_norm_eq_two (u : EuclideanSpace ℝ (Fin d) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 2) :
    annulusAnsatz u x = 0 := by
  rw [annulusAnsatz_def, hx]
  norm_num

/-- Three-body inseparable biharmonic exact solution vanishes on the inner boundary
$\|x\|_2 = 1$ (`main.tex` lines 531, 539). -/
theorem biharmonicExactSol_eq_zero_of_norm_eq_one (c : Fin (d - 2) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1) :
    biharmonicExactSol c x = 0 := by
  rw [biharmonicExactSol_eq, hx]
  norm_num

/-- Three-body inseparable biharmonic exact solution vanishes on the outer boundary
$\|x\|_2 = 2$ (`main.tex` lines 531, 539). -/
theorem biharmonicExactSol_eq_zero_of_norm_eq_two (c : Fin (d - 2) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 2) :
    biharmonicExactSol c x = 0 := by
  rw [biharmonicExactSol_eq, hx]
  norm_num

end SphericalShellBenchmarks

end

end Papers.arxiv_2312_14499
