module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiachen Jiang, Jinxin Zhou, Peng Wang, Qing
   Qu, Dustin Mixon, Chong You, Zhihui Zhu, "Generalized Neural Collapse for a Large Number of
   Classes", arXiv:2310.05351 (v1), https://arxiv.org/abs/2310.05351v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.SphereCodeEquidistribution
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Problem Setup, Spherical UFM, and Softmax Codes (`arXiv:2310.05351v1`, Section 2)

Foundational definitions, compactness and continuity properties, and existence of optimal
configurations for Generalized Neural Collapse (`arXiv:2310.05351v1`, Sections 2–3):

1. **Oblique manifolds `OB d K` and `FeatureOB d K n`**: `K`-tuples of unit vectors on
   `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` representing classifier weights
   `W = [w_1 ... w_K]` and `(K × n)`-tuples of unit-norm last-layer features `H = {h_{k,i}}`,
   together with class means `classMean H k` and the homeomorphism `featureOBEquivOB`.
2. **Spherical Unconstrained Features Model (UFM) Cross-Entropy and HardMax objectives**:
   temperature-scaled cross-entropy sample loss `ceSampleLoss`, empirical UFM risk `ufmCELoss`,
   compactness-based existence `exists_isCEMinimizer`, and the asymptotic `HardMax` objective
   `hardMaxLoss`.
3. **One-vs-rest and one-vs-one distances, Softmax Codes, Tammes Codes, and Rattlers**:
   convex-hull distance `oneVsRestDist W k = infDist w_k (conv {w_j | j ≠ k})`, global
   one-vs-rest margin `rhoOneVsRest W`, pairwise distance `oneVsOneDist W k`, global one-vs-one
   margin `rhoOneVsOne W`, optimality predicates `IsSoftmaxCode` and `IsTammesCode`, existence of
   global optimizers via compactness of `OB d K`, rattler predicates `IsSoftmaxRattler` and
   `IsTammesRattler`, and the empirical collapse/self-duality metrics `withinClassCov`,
   `betweenClassCov`, `gnc1Metric` (via `Matrix.covariancePseudoInverse`), and `gnc3Metric`.

## Main declarations

* `Papers.arxiv_2310_05351.OB`, `Papers.arxiv_2310_05351.FeatureOB`,
  `Papers.arxiv_2310_05351.featureOBEquivOB`, `Papers.arxiv_2310_05351.classMean`.
* `Papers.arxiv_2310_05351.ceSampleLoss`, `Papers.arxiv_2310_05351.ufmCELoss`,
  `Papers.arxiv_2310_05351.IsCEMinimizer`, `Papers.arxiv_2310_05351.exists_isCEMinimizer`,
  `Papers.arxiv_2310_05351.sampleHardMax`, `Papers.arxiv_2310_05351.hardMaxLoss`,
  `Papers.arxiv_2310_05351.IsHardMaxMinimizer`.
* `Papers.arxiv_2310_05351.otherWeightsHull`, `Papers.arxiv_2310_05351.oneVsRestDist`,
  `Papers.arxiv_2310_05351.rhoOneVsRest`, `Papers.arxiv_2310_05351.IsSoftmaxCode`,
  `Papers.arxiv_2310_05351.exists_isSoftmaxCode`.
* `Papers.arxiv_2310_05351.oneVsOneDist`, `Papers.arxiv_2310_05351.rhoOneVsOne`,
  `Papers.arxiv_2310_05351.IsTammesCode`, `Papers.arxiv_2310_05351.exists_isTammesCode`.
* `Papers.arxiv_2310_05351.IsSoftmaxRattler`, `Papers.arxiv_2310_05351.IsTammesRattler`,
  `Papers.arxiv_2310_05351.withinClassCov`, `Papers.arxiv_2310_05351.betweenClassCov`,
  `Papers.arxiv_2310_05351.betweenClassCov_posSemidef`,
  `Papers.arxiv_2310_05351.gnc1Metric`, `Papers.arxiv_2310_05351.gnc3Metric`.

## Source correspondence

* Section 2.1: `OB`, `FeatureOB`, `classMean`,
  `ceSampleLoss`, `ufmCELoss`, `IsCEMinimizer`, `exists_isCEMinimizer`.
* Section 2.2: `otherWeightsHull`,
  `oneVsRestDist`, `rhoOneVsRest`, `IsSoftmaxCode`, `withinClassCov`, `betweenClassCov`,
  `gnc1Metric`, `gnc3Metric`.
* Section 3.1: `sampleHardMax`, `hardMaxLoss`, `IsHardMaxMinimizer`.
* Section 3.2 (Definition 3.4, , and Tammes rattler definition):
  `IsSoftmaxRattler`, `oneVsOneDist`, `rhoOneVsOne`, `IsTammesCode`, `IsTammesRattler`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2310_05351

/-- For `2 ≤ K` and any `k : Fin K`, `Finset.univ.erase k` is nonempty. -/
theorem erase_fin_nonempty {K : ℕ} (hK : 2 ≤ K) (k : Fin K) :
    (Finset.univ.erase k).Nonempty := by
  refine ⟨⟨(k.1 + 1) % K, Nat.mod_lt _ (by omega)⟩, Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩⟩
  intro h
  have hval : (k.1 + 1) % K = k.1 := congrArg Fin.val h
  rcases Nat.lt_or_ge (k.1 + 1) K with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · have hk1 : k.1 + 1 = K := by omega
    rw [hk1, Nat.mod_self] at hval; omega

private lemma univ_fin_nonempty {K : ℕ} (hK : 2 ≤ K) :
    (Finset.univ : Finset (Fin K)).Nonempty :=
  ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

private lemma univ_prod_fin_nonempty {K n : ℕ} (hn : 1 ≤ n) (hK : 2 ≤ K) :
    (Finset.univ : Finset (Fin K × Fin n)).Nonempty :=
  ⟨(⟨0, by omega⟩, ⟨0, hn⟩), Finset.mem_univ _⟩

/-! ### 1. Oblique Manifolds and Class-Mean Features -/

/-- The oblique manifold `OB(d, K)` of `K` unit-norm classifier weight vectors in `ℝ^d`. -/
abbrev OB (d K : ℕ) : Type :=
  Fin K → sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-- The feature oblique manifold `OB(d, nK)` indexed by class `k : Fin K` and sample `i : Fin n`.
-/
abbrev FeatureOB (d K n : ℕ) : Type :=
  Fin K → Fin n → sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-- Canonical homeomorphism identifying `FeatureOB d K n` with `OB d (K * n)`. -/
def featureOBEquivOB (d K n : ℕ) : FeatureOB d K n ≃ₜ OB d (K * n) where
  toFun H := fun p ↦ H (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  invFun W := fun k i ↦ W (finProdFinEquiv (k, i))
  left_inv H := by ext k i; simp
  right_inv W := by
    ext p
    change (W (finProdFinEquiv (finProdFinEquiv.symm p)) : EuclideanSpace ℝ (Fin d)) _ = _
    rw [finProdFinEquiv.apply_symm_apply]
  continuous_toFun := continuous_pi fun p ↦
    (continuous_apply _).comp (continuous_apply _)
  continuous_invFun := continuous_pi fun k ↦ continuous_pi fun i ↦ continuous_apply _

/-- Canonical unit vector `e₀` in `EuclideanSpace ℝ (Fin d)` when `1 ≤ d`. -/
noncomputable def stdUnitVec {d : ℕ} (hd : 1 ≤ d) :
    sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp⟩

/-- When `1 ≤ d`, `OB d K` is nonempty. -/
theorem nonempty_ob {d K : ℕ} (hd : 1 ≤ d) : Nonempty (OB d K) :=
  ⟨fun _ ↦ stdUnitVec hd⟩

/-- When `1 ≤ d`, `FeatureOB d K n` is nonempty. -/
theorem nonempty_featureOB {d K n : ℕ} (hd : 1 ≤ d) : Nonempty (FeatureOB d K n) :=
  ⟨fun _ _ ↦ stdUnitVec hd⟩

/-- Every unit vector on the `0`-sphere in `EuclideanSpace ℝ (Fin 1)` has coordinate `±1`. -/
theorem fin_one_sphere_coord (u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    (u : EuclideanSpace ℝ (Fin 1)) 0 = 1 ∨ (u : EuclideanSpace ℝ (Fin 1)) 0 = -1 := by
  have h1 : ⟪(u : EuclideanSpace ℝ (Fin 1)), (u : EuclideanSpace ℝ (Fin 1))⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 u.2, one_pow]
  rw [PiLp.inner_apply, Fin.sum_univ_one] at h1
  exact mul_self_eq_one_iff.1 h1

/-- Every entry of `W : OB d K` has Euclidean norm `1`. -/
theorem ob_norm_eq_one {d K : ℕ} (W : OB d K) (k : Fin K) :
    ‖(W k : EuclideanSpace ℝ (Fin d))‖ = 1 :=
  mem_sphere_zero_iff_norm.1 (W k).2

/-- Every entry of `W : OB d K` has squared Euclidean norm `1`. -/
theorem ob_inner_self_eq_one {d K : ℕ} (W : OB d K) (k : Fin K) :
    ⟪(W k : EuclideanSpace ℝ (Fin d)), (W k : EuclideanSpace ℝ (Fin d))⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, ob_norm_eq_one, one_pow]

/-- Every entry of `H : FeatureOB d K n` has Euclidean norm `1`. -/
theorem featureOB_norm_eq_one {d K n : ℕ} (H : FeatureOB d K n) (k : Fin K) (i : Fin n) :
    ‖(H k i : EuclideanSpace ℝ (Fin d))‖ = 1 :=
  mem_sphere_zero_iff_norm.1 (H k i).2

/-- Every entry of `H : FeatureOB d K n` has squared Euclidean norm `1`. -/
theorem featureOB_inner_self_eq_one {d K n : ℕ} (H : FeatureOB d K n) (k : Fin K) (i : Fin n) :
    ⟪(H k i : EuclideanSpace ℝ (Fin d)), (H k i : EuclideanSpace ℝ (Fin d))⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, featureOB_norm_eq_one, one_pow]

/-- The class-mean feature vector `h̄_k = (1 / n) ∑_{i=1}^n h_{k,i}` for class `k`. -/
noncomputable def classMean {d K n : ℕ} (H : FeatureOB d K n) (k : Fin K) :
    EuclideanSpace ℝ (Fin d) :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, (H k i : EuclideanSpace ℝ (Fin d))

/-- Definitional unfolding of `classMean`. -/
theorem classMean_def {d K n : ℕ} (H : FeatureOB d K n) (k : Fin K) :
    classMean H k = ((n : ℝ)⁻¹) • ∑ i : Fin n, (H k i : EuclideanSpace ℝ (Fin d)) := rfl

/-- If all samples in class `k` equal `v`, then `classMean H k = v`. -/
theorem classMean_eq_of_const {d K n : ℕ} (hn : 1 ≤ n) (H : FeatureOB d K n) (k : Fin K)
    (v : EuclideanSpace ℝ (Fin d)) (hv : ∀ i : Fin n, (H k i : EuclideanSpace ℝ (Fin d)) = v) :
    classMean H k = v := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [classMean_def, Finset.sum_congr rfl fun i _ ↦ hv i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ n v, smul_smul, inv_mul_cancel₀ hn0, one_smul]

/-! ### 2. Spherical UFM Cross-Entropy and HardMax Objectives -/

/-- Temperature-scaled Cross-Entropy loss for feature `h ∈ S^{d-1}`, classifier `W`, class `k`,
and temperature `τ`: `-log(exp(⟪w_k, h⟫ / τ) / ∑_j exp(⟪w_j, h⟫ / τ))`. -/
noncomputable def ceSampleLoss {d K : ℕ} (W : OB d K)
    (h : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (k : Fin K) (τ : ℝ) : ℝ :=
  -Real.log
    (Real.exp (⟪(W k : EuclideanSpace ℝ (Fin d)), (h : EuclideanSpace ℝ (Fin d))⟫ / τ) /
      ∑ j : Fin K,
        Real.exp (⟪(W j : EuclideanSpace ℝ (Fin d)), (h : EuclideanSpace ℝ (Fin d))⟫ / τ))

/-- Definitional unfolding of `ceSampleLoss`. -/
theorem ceSampleLoss_def {d K : ℕ} (W : OB d K)
    (h : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (k : Fin K) (τ : ℝ) :
    ceSampleLoss W h k τ =
      -Real.log
        (Real.exp (⟪(W k : EuclideanSpace ℝ (Fin d)), (h : EuclideanSpace ℝ (Fin d))⟫ / τ) /
          ∑ j : Fin K,
            Real.exp
              (⟪(W j : EuclideanSpace ℝ (Fin d)), (h : EuclideanSpace ℝ (Fin d))⟫ / τ)) :=
  rfl

/-- Margin-difference log-sum-exp identity for `ceSampleLoss`:
`ceSampleLoss W h k τ = log (1 + ∑_{j ≠ k} exp (⟪w_j - w_k, h⟫ / τ))`. -/
theorem ceSampleLoss_eq_log_one_add_sum_erase {d K : ℕ} (W : OB d K)
    (h : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (k : Fin K) (τ : ℝ) :
    ceSampleLoss W h k τ =
      Real.log (1 + ∑ j ∈ Finset.univ.erase k,
        Real.exp (⟪(W j : EuclideanSpace ℝ (Fin d)) - (W k : EuclideanSpace ℝ (Fin d)),
          (h : EuclideanSpace ℝ (Fin d))⟫ / τ)) := by
  let a : Fin K → ℝ := fun j ↦
    ⟪(W j : EuclideanSpace ℝ (Fin d)), (h : EuclideanSpace ℝ (Fin d))⟫ / τ
  have hexp_pos : 0 < Real.exp (a k) := Real.exp_pos _
  have hsum_split : ∑ j : Fin K, Real.exp (a j) =
      Real.exp (a k) + ∑ j ∈ Finset.univ.erase k, Real.exp (a j) :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ Real.exp (a j)) (Finset.mem_univ k)).symm
  have hsum_pos : 0 < ∑ j : Fin K, Real.exp (a j) :=
    lt_of_lt_of_le hexp_pos
      (Finset.single_le_sum (f := fun j ↦ Real.exp (a j)) (fun _ _ ↦ (Real.exp_pos _).le)
        (Finset.mem_univ k))
  rw [ceSampleLoss_def]
  change -Real.log (Real.exp (a k) / ∑ j : Fin K, Real.exp (a j)) = _
  rw [← Real.log_inv, inv_div, hsum_split, add_div, div_self hexp_pos.ne', Finset.sum_div]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Real.exp_sub, inner_sub_left, sub_div]

/-- For `2 ≤ K`, `ceSampleLoss W h k τ` is strictly positive for all `τ`. -/
theorem ceSampleLoss_pos {d K : ℕ} (hK : 2 ≤ K) (W : OB d K)
    (h : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (k : Fin K) (τ : ℝ) :
    0 < ceSampleLoss W h k τ := by
  rw [ceSampleLoss_eq_log_one_add_sum_erase]
  obtain ⟨j, hj⟩ := erase_fin_nonempty hK k
  let f : Fin K → ℝ := fun j' ↦
    Real.exp (⟪(W j' : EuclideanSpace ℝ (Fin d)) - (W k : EuclideanSpace ℝ (Fin d)),
      (h : EuclideanSpace ℝ (Fin d))⟫ / τ)
  have hterm : 0 < f j := Real.exp_pos _
  have hsum : 0 < ∑ j' ∈ Finset.univ.erase k, f j' :=
    lt_of_lt_of_le hterm (Finset.single_le_sum (f := f) (fun _ _ ↦ (Real.exp_pos _).le) hj)
  exact Real.log_pos (by linarith)

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have heq : (fun a ↦ ∑ j ∈ insert i s, f j a) =
        fun a ↦ f i a + ∑ j ∈ s, f j a :=
      funext fun a ↦ Finset.sum_insert hi
    rw [heq]
    exact Continuous.add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_ceSampleLoss_comp {α : Type*} [TopologicalSpace α] {d K : ℕ}
    {W : α → OB d K} {h : α → sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hW : Continuous W) (hh : Continuous h) (k : Fin K) (τ : ℝ) :
    Continuous (fun a ↦ ceSampleLoss (W a) (h a) k τ) := by
  have hterm : ∀ j ∈ Finset.univ.erase k,
      Continuous (fun a ↦
        Real.exp (⟪(W a j : EuclideanSpace ℝ (Fin d)) - (W a k : EuclideanSpace ℝ (Fin d)),
          (h a : EuclideanSpace ℝ (Fin d))⟫ / τ)) := fun j _ ↦
    Real.continuous_exp.comp
      ((((continuous_subtype_val.comp ((continuous_apply j).comp hW)).sub
        (continuous_subtype_val.comp ((continuous_apply k).comp hW))).inner
        (continuous_subtype_val.comp hh)).div_const τ)
  have h_arg : Continuous (fun a ↦
      1 + ∑ j ∈ Finset.univ.erase k,
        Real.exp (⟪(W a j : EuclideanSpace ℝ (Fin d)) - (W a k : EuclideanSpace ℝ (Fin d)),
          (h a : EuclideanSpace ℝ (Fin d))⟫ / τ)) :=
    continuous_const.add (continuous_sum_finset (Finset.univ.erase k) _ hterm)
  have h_pos : ∀ a,
      1 + ∑ j ∈ Finset.univ.erase k,
        Real.exp (⟪(W a j : EuclideanSpace ℝ (Fin d)) - (W a k : EuclideanSpace ℝ (Fin d)),
          (h a : EuclideanSpace ℝ (Fin d))⟫ / τ) ≠ 0 := fun a ↦ by
    have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase k,
        Real.exp (⟪(W a j : EuclideanSpace ℝ (Fin d)) - (W a k : EuclideanSpace ℝ (Fin d)),
          (h a : EuclideanSpace ℝ (Fin d))⟫ / τ) :=
      Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
    linarith
  simpa only [ceSampleLoss_eq_log_one_add_sum_erase] using h_arg.log h_pos

/-- Continuity of `ceSampleLoss` on `OB d K × sphere 0 1` for any nonzero `τ`. -/
theorem continuous_ceSampleLoss {d K : ℕ} (k : Fin K) {τ : ℝ} (_hτ : τ ≠ 0) :
    Continuous (fun p : OB d K × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ceSampleLoss p.1 p.2 k τ) :=
  continuous_ceSampleLoss_comp continuous_fst continuous_snd k τ

/-- Empirical UFM Cross-Entropy risk `(1 / (nK)) ∑_{k,i} L_CE(W^T h_{k,i}, y_k, τ)`. -/
noncomputable def ufmCELoss {d K n : ℕ} (W : OB d K) (H : FeatureOB d K n) (τ : ℝ) : ℝ :=
  (((n * K : ℕ) : ℝ)⁻¹) * ∑ k : Fin K, ∑ i : Fin n, ceSampleLoss W (H k i) k τ

/-- Definitional unfolding of `ufmCELoss`. -/
theorem ufmCELoss_def {d K n : ℕ} (W : OB d K) (H : FeatureOB d K n) (τ : ℝ) :
    ufmCELoss W H τ =
      (((n * K : ℕ) : ℝ)⁻¹) * ∑ k : Fin K, ∑ i : Fin n, ceSampleLoss W (H k i) k τ :=
  rfl

/-- For `1 ≤ n` and `2 ≤ K`, `ufmCELoss W H τ` is strictly positive. -/
theorem ufmCELoss_pos {d K n : ℕ} (hn : 1 ≤ n) (hK : 2 ≤ K) (W : OB d K) (H : FeatureOB d K n)
    (τ : ℝ) : 0 < ufmCELoss W H τ := by
  rw [ufmCELoss_def]
  have hnK : (0 : ℝ) < (n * K : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hn (by omega))
  let k : Fin K := ⟨0, by omega⟩
  let i : Fin n := ⟨0, hn⟩
  have hsum : 0 < ∑ k' : Fin K, ∑ i' : Fin n, ceSampleLoss W (H k' i') k' τ := by
    have hi : 0 < ∑ i' : Fin n, ceSampleLoss W (H k i') k τ :=
      lt_of_lt_of_le (ceSampleLoss_pos hK W (H k i) k τ)
        (Finset.single_le_sum (f := fun j ↦ ceSampleLoss W (H k j) k τ)
          (fun j _ ↦ (ceSampleLoss_pos hK W (H k j) k τ).le) (Finset.mem_univ i))
    exact lt_of_lt_of_le hi
      (Finset.single_le_sum (f := fun k' ↦ ∑ i' : Fin n, ceSampleLoss W (H k' i') k' τ)
        (fun k' _ ↦ Finset.sum_nonneg fun i' _ ↦ (ceSampleLoss_pos hK W (H k' i') k' τ).le)
        (Finset.mem_univ k))
  exact mul_pos (inv_pos.mpr hnK) hsum

/-- Continuity of `ufmCELoss` on `OB d K × FeatureOB d K n` for any nonzero `τ`. -/
theorem continuous_ufmCELoss {d K n : ℕ} {τ : ℝ} (_hτ : τ ≠ 0) :
    Continuous (fun p : OB d K × FeatureOB d K n ↦ ufmCELoss p.1 p.2 τ) := by
  simp only [ufmCELoss_def]
  refine continuous_const.mul
    (continuous_sum_finset Finset.univ
      (fun k (p : OB d K × FeatureOB d K n) ↦ ∑ i : Fin n, ceSampleLoss p.1 (p.2 k i) k τ)
      fun k _ ↦ ?_)
  refine continuous_sum_finset Finset.univ
    (fun i (p : OB d K × FeatureOB d K n) ↦ ceSampleLoss p.1 (p.2 k i) k τ)
    fun i _ ↦ ?_
  exact continuous_ceSampleLoss_comp continuous_fst
    ((continuous_apply i).comp ((continuous_apply k).comp continuous_snd)) k τ

/-- Predicate asserting that `(W, H)` is a global minimizer of `ufmCELoss · · τ` on
`OB d K × FeatureOB d K n`. -/
def IsCEMinimizer {d K n : ℕ} (τ : ℝ) (W : OB d K) (H : FeatureOB d K n) : Prop :=
  ∀ W' : OB d K, ∀ H' : FeatureOB d K n, ufmCELoss W H τ ≤ ufmCELoss W' H' τ

@[simp, grind =]
theorem isCEMinimizer_iff {d K n : ℕ} {τ : ℝ} {W : OB d K} {H : FeatureOB d K n} :
    IsCEMinimizer τ W H ↔
      ∀ W' : OB d K, ∀ H' : FeatureOB d K n, ufmCELoss W H τ ≤ ufmCELoss W' H' τ :=
  Iff.rfl

/-- Existence of a global Cross-Entropy minimizer `(W, H)` on `OB d K × FeatureOB d K n`
for all `1 ≤ d` and nonzero `τ : ℝ`. -/
theorem exists_isCEMinimizer {d K n : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : τ ≠ 0) :
    ∃ (W : OB d K) (H : FeatureOB d K n), IsCEMinimizer τ W H := by
  have : Nonempty (OB d K) := nonempty_ob hd
  have : Nonempty (OB d (K * n)) := nonempty_ob hd
  let e : OB d K × OB d (K * n) ≃ₜ OB d K × FeatureOB d K n :=
    (Homeomorph.refl (OB d K)).prodCongr (featureOBEquivOB d K n).symm
  obtain ⟨p, _, hp⟩ :=
    isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := OB d K × OB d (K * n)))
      ((continuous_ufmCELoss (d := d) (K := K) (n := n) hτ).comp e.continuous).continuousOn
  refine ⟨(e p).1, (e p).2, fun W' H' ↦ ?_⟩
  simpa using hp (Set.mem_univ (e.symm (W', H')))

/-- Per-sample HardMax margin objective `max_{k' ≠ k} ⟪w_{k'} - w_k, h⟫`. -/
noncomputable def sampleHardMax {d K : ℕ} (W : OB d K)
    (h : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (k : Fin K) : ℝ :=
  sSup ((fun k' : Fin K ↦
    ⟪(W k' : EuclideanSpace ℝ (Fin d)) - (W k : EuclideanSpace ℝ (Fin d)),
      (h : EuclideanSpace ℝ (Fin d))⟫) '' ↑(Finset.univ.erase k))

/-- Definitional unfolding of `sampleHardMax`. -/
theorem sampleHardMax_def {d K : ℕ} (W : OB d K)
    (h : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (k : Fin K) :
    sampleHardMax W h k =
      sSup ((fun k' : Fin K ↦
        ⟪(W k' : EuclideanSpace ℝ (Fin d)) - (W k : EuclideanSpace ℝ (Fin d)),
          (h : EuclideanSpace ℝ (Fin d))⟫) '' ↑(Finset.univ.erase k)) :=
  rfl

/-- Equivalence between `sampleHardMax` and `Finset.sup'` over `Finset.univ.erase k` when `2 ≤ K`.
-/
theorem sampleHardMax_eq_sup' {d K : ℕ} (hK : 2 ≤ K) (W : OB d K)
    (h : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (k : Fin K) :
    sampleHardMax W h k =
      (Finset.univ.erase k).sup' (by exact erase_fin_nonempty hK k)
        (fun k' ↦ ⟪(W k' : EuclideanSpace ℝ (Fin d)) - (W k : EuclideanSpace ℝ (Fin d)),
          (h : EuclideanSpace ℝ (Fin d))⟫) := by
  simpa only [sampleHardMax_def, Finset.coe_image] using
    ((Finset.univ.erase k).sup'_eq_csSup_image (erase_fin_nonempty hK k)
      (fun k' ↦ ⟪(W k' : EuclideanSpace ℝ (Fin d)) - (W k : EuclideanSpace ℝ (Fin d)),
        (h : EuclideanSpace ℝ (Fin d))⟫)).symm

/-- Upper bound on each pairwise difference `⟪w_{k'} - w_k, h⟫` (`k' ≠ k`) by `sampleHardMax`. -/
theorem inner_sub_le_sampleHardMax {d K : ℕ} (hK : 2 ≤ K) (W : OB d K)
    (h : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {k k' : Fin K} (hk' : k' ≠ k) :
    ⟪(W k' : EuclideanSpace ℝ (Fin d)) - (W k : EuclideanSpace ℝ (Fin d)),
      (h : EuclideanSpace ℝ (Fin d))⟫ ≤ sampleHardMax W h k := by
  rw [sampleHardMax_eq_sup' hK]
  exact Finset.le_sup' (f := fun j ↦
    ⟪(W j : EuclideanSpace ℝ (Fin d)) - (W k : EuclideanSpace ℝ (Fin d)),
      (h : EuclideanSpace ℝ (Fin d))⟫)
    (Finset.mem_erase.2 ⟨hk', Finset.mem_univ k'⟩)

/-- Characterization of `sampleHardMax W h k ≤ c` for `2 ≤ K`. -/
theorem sampleHardMax_le_iff {d K : ℕ} (hK : 2 ≤ K) (W : OB d K)
    (h : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (k : Fin K) {c : ℝ} :
    sampleHardMax W h k ≤ c ↔
      ∀ k' : Fin K, k' ≠ k →
        ⟪(W k' : EuclideanSpace ℝ (Fin d)) - (W k : EuclideanSpace ℝ (Fin d)),
          (h : EuclideanSpace ℝ (Fin d))⟫ ≤ c := by
  rw [sampleHardMax_eq_sup' hK]
  refine ⟨fun hsup k' hk' ↦ ?_, fun hk' ↦ ?_⟩
  · exact le_trans (Finset.le_sup' (f := fun j ↦
      ⟪(W j : EuclideanSpace ℝ (Fin d)) - (W k : EuclideanSpace ℝ (Fin d)),
        (h : EuclideanSpace ℝ (Fin d))⟫)
      (Finset.mem_erase.2 ⟨hk', Finset.mem_univ k'⟩)) hsup
  · exact Finset.sup'_le (erase_fin_nonempty hK k) _ fun k' hmem ↦
      hk' k' (Finset.mem_erase.1 hmem).1

private lemma continuous_sup'_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ s.sup' hs (fun i ↦ f i a)) := by
  classical
  revert hs
  induction s using Finset.induction with
  | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
    intro hs
    rcases t.eq_empty_or_nonempty with rfl | ht
    · have heq : (fun x ↦ (insert a (∅ : Finset ι)).sup' hs (fun i ↦ f i x)) = fun x ↦ f a x :=
        funext fun x ↦ @Finset.sup'_singleton ℝ ι _ (fun i ↦ f i x) a
      rw [heq]
      exact hf a (Finset.mem_insert_self a ∅)
    · have hcur : Continuous (fun x ↦ f a x) := hf a (Finset.mem_insert_self a t)
      have hrest : Continuous (fun x ↦ t.sup' ht (fun i ↦ f i x)) :=
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) ht
      have heq : (fun x ↦ (insert a t).sup' hs (fun i ↦ f i x)) =
          fun x ↦ f a x ⊔ t.sup' ht (fun i ↦ f i x) :=
        funext fun x ↦ Finset.sup'_insert (b := a) (f := fun i ↦ f i x) ht
      rw [heq]
      exact hcur.sup hrest

private lemma continuous_sampleHardMax_comp {α : Type*} [TopologicalSpace α] {d K : ℕ}
    (hK : 2 ≤ K) {W : α → OB d K} {h : α → sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hW : Continuous W) (hh : Continuous h) (k : Fin K) :
    Continuous (fun a ↦ sampleHardMax (W a) (h a) k) := by
  simp_rw [sampleHardMax_eq_sup' hK]
  exact continuous_sup'_finset (Finset.univ.erase k) (erase_fin_nonempty hK k) _ fun k' _ ↦
    ((continuous_subtype_val.comp ((continuous_apply k').comp hW)).sub
      (continuous_subtype_val.comp ((continuous_apply k).comp hW))).inner
      (continuous_subtype_val.comp hh)

/-- Continuity of `sampleHardMax` on `OB d K × sphere 0 1` for `2 ≤ K`. -/
theorem continuous_sampleHardMax {d K : ℕ} (hK : 2 ≤ K) (k : Fin K) :
    Continuous (fun p : OB d K × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      sampleHardMax p.1 p.2 k) :=
  continuous_sampleHardMax_comp hK continuous_fst continuous_snd k

/-- Global HardMax objective `L_HardMax(W, H) = max_{k, i, k' ≠ k} ⟪w_{k'} - w_k, h_{k,i}⟫`. -/
noncomputable def hardMaxLoss {d K n : ℕ} (W : OB d K) (H : FeatureOB d K n) : ℝ :=
  sSup (Set.range fun p : Fin K × Fin n ↦ sampleHardMax W (H p.1 p.2) p.1)

/-- Definitional unfolding of `hardMaxLoss`. -/
theorem hardMaxLoss_def {d K n : ℕ} (W : OB d K) (H : FeatureOB d K n) :
    hardMaxLoss W H =
      sSup (Set.range fun p : Fin K × Fin n ↦ sampleHardMax W (H p.1 p.2) p.1) :=
  rfl

/-- `Finset.sup'` formula for `hardMaxLoss` when `1 ≤ n` and `2 ≤ K`. -/
theorem hardMaxLoss_eq_sup' {d K n : ℕ} (hn : 1 ≤ n) (hK : 2 ≤ K)
    (W : OB d K) (H : FeatureOB d K n) :
    hardMaxLoss W H =
      (Finset.univ : Finset (Fin K × Fin n)).sup'
        ⟨(⟨0, by omega⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
        (fun p ↦ sampleHardMax W (H p.1 p.2) p.1) := by
  simpa only [hardMaxLoss_def, Set.image_univ, Finset.coe_univ, Finset.coe_image] using
    ((Finset.univ : Finset (Fin K × Fin n)).sup'_eq_csSup_image
      (univ_prod_fin_nonempty hn hK)
      (fun p : Fin K × Fin n ↦ sampleHardMax W (H p.1 p.2) p.1)).symm

/-- Every sample HardMax value is at most `hardMaxLoss W H` when `1 ≤ n` and `2 ≤ K`. -/
theorem sampleHardMax_le_hardMaxLoss {d K n : ℕ} (hn : 1 ≤ n) (hK : 2 ≤ K)
    (W : OB d K) (H : FeatureOB d K n) (k : Fin K) (i : Fin n) :
    sampleHardMax W (H k i) k ≤ hardMaxLoss W H := by
  rw [hardMaxLoss_eq_sup' hn hK]
  exact Finset.le_sup' (f := fun p : Fin K × Fin n ↦ sampleHardMax W (H p.1 p.2) p.1)
    (Finset.mem_univ (k, i))

/-- Characterization of `hardMaxLoss W H ≤ c` when `1 ≤ n` and `2 ≤ K`. -/
theorem hardMaxLoss_le_iff {d K n : ℕ} (hn : 1 ≤ n) (hK : 2 ≤ K)
    (W : OB d K) (H : FeatureOB d K n) {c : ℝ} :
    hardMaxLoss W H ≤ c ↔
      ∀ (k : Fin K) (i : Fin n) (k' : Fin K), k' ≠ k →
        ⟪(W k' : EuclideanSpace ℝ (Fin d)) - (W k : EuclideanSpace ℝ (Fin d)),
          (H k i : EuclideanSpace ℝ (Fin d))⟫ ≤ c := by
  rw [hardMaxLoss_eq_sup' hn hK]
  refine ⟨fun h k i k' hk' ↦ ?_, fun h ↦ ?_⟩
  · have hki := Finset.le_sup' (f := fun p : Fin K × Fin n ↦ sampleHardMax W (H p.1 p.2) p.1)
      (Finset.mem_univ (k, i))
    exact (sampleHardMax_le_iff hK W (H k i) k).1 (hki.trans h) k' hk'
  · exact Finset.sup'_le (univ_prod_fin_nonempty hn hK) _ fun ⟨k, i⟩ _ ↦
      (sampleHardMax_le_iff hK W (H k i) k).2 (h k i)

/-- Attainment of `hardMaxLoss W H` at some triple `(k, i, k')` with `k' ≠ k`. -/
theorem exists_eq_hardMaxLoss {d K n : ℕ} (hn : 1 ≤ n) (hK : 2 ≤ K)
    (W : OB d K) (H : FeatureOB d K n) :
    ∃ (k : Fin K) (i : Fin n) (k' : Fin K), k' ≠ k ∧
      hardMaxLoss W H =
        ⟪(W k' : EuclideanSpace ℝ (Fin d)) - (W k : EuclideanSpace ℝ (Fin d)),
          (H k i : EuclideanSpace ℝ (Fin d))⟫ := by
  rw [hardMaxLoss_eq_sup' hn hK]
  obtain ⟨⟨k, i⟩, _, hki⟩ := Finset.exists_mem_eq_sup' (univ_prod_fin_nonempty hn hK)
    (fun p : Fin K × Fin n ↦ sampleHardMax W (H p.1 p.2) p.1)
  rw [sampleHardMax_eq_sup' hK] at hki
  obtain ⟨k', hk', hkk'⟩ := Finset.exists_mem_eq_sup' (erase_fin_nonempty hK k)
    (fun k' ↦ ⟪(W k' : EuclideanSpace ℝ (Fin d)) - (W k : EuclideanSpace ℝ (Fin d)),
      (H k i : EuclideanSpace ℝ (Fin d))⟫)
  exact ⟨k, i, k', (Finset.mem_erase.1 hk').1, hki.trans hkk'⟩

/-- Continuity of `hardMaxLoss` on `OB d K × FeatureOB d K n` when `1 ≤ n` and `2 ≤ K`. -/
theorem continuous_hardMaxLoss {d K n : ℕ} (hn : 1 ≤ n) (hK : 2 ≤ K) :
    Continuous (fun p : OB d K × FeatureOB d K n ↦ hardMaxLoss p.1 p.2) := by
  simp_rw [hardMaxLoss_eq_sup' hn hK]
  exact continuous_sup'_finset (Finset.univ : Finset (Fin K × Fin n))
    (univ_prod_fin_nonempty hn hK)
    (fun (q : Fin K × Fin n) (p : OB d K × FeatureOB d K n) ↦
      sampleHardMax p.1 (p.2 q.1 q.2) q.1)
    fun q _ ↦ continuous_sampleHardMax_comp hK continuous_fst
      ((continuous_apply q.2).comp ((continuous_apply q.1).comp continuous_snd)) q.1

/-- Predicate asserting that `(W, H)` is a global minimizer of `hardMaxLoss` on
`OB d K × FeatureOB d K n`. -/
def IsHardMaxMinimizer {d K n : ℕ} (W : OB d K) (H : FeatureOB d K n) : Prop :=
  ∀ W' : OB d K, ∀ H' : FeatureOB d K n, hardMaxLoss W H ≤ hardMaxLoss W' H'

@[simp, grind =]
theorem isHardMaxMinimizer_iff {d K n : ℕ} {W : OB d K} {H : FeatureOB d K n} :
    IsHardMaxMinimizer W H ↔
      ∀ W' : OB d K, ∀ H' : FeatureOB d K n, hardMaxLoss W H ≤ hardMaxLoss W' H' :=
  Iff.rfl

/-! ### 3. One-vs-Rest and One-vs-One Distances, Softmax Codes, and Tammes Codes -/

/-- Convex hull `conv({w_j | j ≠ k})` of all classifier weights except `w_k`. -/
def otherWeightsHull {d K : ℕ} (W : OB d K) (k : Fin K) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  convexHull ℝ ((fun j : Fin K ↦ (W j : EuclideanSpace ℝ (Fin d))) '' ↑(Finset.univ.erase k))

/-- Definitional unfolding of `otherWeightsHull`. -/
theorem otherWeightsHull_def {d K : ℕ} (W : OB d K) (k : Fin K) :
    otherWeightsHull W k =
      convexHull ℝ
        ((fun j : Fin K ↦ (W j : EuclideanSpace ℝ (Fin d))) '' ↑(Finset.univ.erase k)) :=
  rfl

/-- `otherWeightsHull W k` is convex. -/
theorem convex_otherWeightsHull {d K : ℕ} (W : OB d K) (k : Fin K) :
    Convex ℝ (otherWeightsHull W k) :=
  convex_convexHull ℝ _

/-- `otherWeightsHull W k` is nonempty whenever `2 ≤ K`. -/
theorem nonempty_otherWeightsHull {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) (k : Fin K) :
    (otherWeightsHull W k).Nonempty := by
  obtain ⟨j, hj⟩ := erase_fin_nonempty hK k
  exact ⟨(W j : EuclideanSpace ℝ (Fin d)), subset_convexHull ℝ _ ⟨j, hj, rfl⟩⟩

/-- `otherWeightsHull W k` is compact (and hence closed). -/
theorem isCompact_otherWeightsHull {d K : ℕ} (W : OB d K) (k : Fin K) :
    IsCompact (otherWeightsHull W k) :=
  Set.Finite.isCompact_convexHull (𝕜 := ℝ) ((Finset.univ.erase k).finite_toSet.image _)

/-- Simplex representation of `otherWeightsHull W k`: `y ∈ otherWeightsHull W k` if and only if
`y = ∑ j ∈ univ.erase k, w j • W j` for nonnegative weights `w` summing to `1`. -/
theorem mem_otherWeightsHull_iff {d K : ℕ} (W : OB d K) (k : Fin K)
    {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ otherWeightsHull W k ↔
      ∃ w : Fin K → ℝ, (∀ j, 0 ≤ w j) ∧ w k = 0 ∧ (∑ j : Fin K, w j = 1) ∧
        y = ∑ j : Fin K, w j • (W j : EuclideanSpace ℝ (Fin d)) := by
  classical
  constructor
  · intro hy
    rw [otherWeightsHull_def, mem_convexHull_iff_exists_fintype] at hy
    obtain ⟨ι, _, c, z, hc_nonneg, hc_sum, hz_mem, rfl⟩ := hy
    choose idx hidx_erase hidx_eq using hz_mem
    let w : Fin K → ℝ := fun j ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ idx i = j), c i
    refine ⟨w, fun j ↦ Finset.sum_nonneg fun i _ ↦ hc_nonneg i, ?_, ?_, ?_⟩
    · simp only [w]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hik : idx i = k := (Finset.mem_filter.1 hi).2
      exact absurd hik (Finset.mem_erase.1 (hidx_erase i)).1
    · have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ι))
        (t := (Finset.univ : Finset (Fin K))) (g := idx) (f := c)
        (fun _ _ ↦ Finset.mem_univ _)
      simpa only [w] using hfib.trans hc_sum
    · have hterm : ∀ i : ι, c i • z i = c i • (W (idx i) : EuclideanSpace ℝ (Fin d)) :=
        fun i ↦ by rw [← hidx_eq i]
      simp_rw [hterm]
      have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ι))
        (t := (Finset.univ : Finset (Fin K))) (g := idx)
        (f := fun i ↦ c i • (W (idx i) : EuclideanSpace ℝ (Fin d)))
        (fun _ _ ↦ Finset.mem_univ _)
      rw [← hfib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.1 hi).2]
  · rintro ⟨w, hw_nonneg, hwk, hw_sum, rfl⟩
    have hsum1 : ∑ j ∈ Finset.univ.erase k, w j = 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hwk, zero_add] at hw_sum
      exact hw_sum
    have hvec : ∑ j : Fin K, w j • (W j : EuclideanSpace ℝ (Fin d)) =
        ∑ j ∈ Finset.univ.erase k, w j • (W j : EuclideanSpace ℝ (Fin d)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hwk, zero_smul, zero_add]
    rw [hvec, otherWeightsHull_def]
    exact (convex_convexHull ℝ _).sum_mem (fun j _ ↦ hw_nonneg j) hsum1
      fun j hj ↦ subset_convexHull ℝ _ ⟨j, hj, rfl⟩

/-- One-vs-rest distance `dist(w_k, {w_j}_{j ≠ k}) = inf_{w ∈ conv({w_j}_{j ≠ k})} ‖w_k - w‖`.
-/
noncomputable def oneVsRestDist {d K : ℕ} (W : OB d K) (k : Fin K) : ℝ :=
  infDist (W k : EuclideanSpace ℝ (Fin d)) (otherWeightsHull W k)

/-- Definitional unfolding of `oneVsRestDist`. -/
theorem oneVsRestDist_def {d K : ℕ} (W : OB d K) (k : Fin K) :
    oneVsRestDist W k = infDist (W k : EuclideanSpace ℝ (Fin d)) (otherWeightsHull W k) :=
  rfl

/-- `oneVsRestDist W k` is nonnegative. -/
theorem oneVsRestDist_nonneg {d K : ℕ} (W : OB d K) (k : Fin K) :
    0 ≤ oneVsRestDist W k :=
  infDist_nonneg

/-- `oneVsRestDist W k ≤ ‖w_k - y‖` for every `y ∈ otherWeightsHull W k`. -/
theorem oneVsRestDist_le_norm_sub {d K : ℕ} {W : OB d K} {k : Fin K}
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ otherWeightsHull W k) :
    oneVsRestDist W k ≤ ‖(W k : EuclideanSpace ℝ (Fin d)) - y‖ := by
  rw [oneVsRestDist_def, ← dist_eq_norm]
  exact infDist_le_dist_of_mem hy

/-- Characterization of `r ≤ oneVsRestDist W k` for `2 ≤ K`. -/
theorem le_oneVsRestDist_iff {d K : ℕ} (hK : 2 ≤ K) {W : OB d K} {k : Fin K} {r : ℝ} :
    r ≤ oneVsRestDist W k ↔
      ∀ y ∈ otherWeightsHull W k, r ≤ ‖(W k : EuclideanSpace ℝ (Fin d)) - y‖ := by
  rw [oneVsRestDist_def, le_infDist (nonempty_otherWeightsHull hK W k)]
  simp_rw [dist_eq_norm]

/-- Positive one-vs-rest distance is equivalent to `w_k ∉ otherWeightsHull W k` (`2 ≤ K`). -/
theorem oneVsRestDist_pos_iff_notMem {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) (k : Fin K) :
    0 < oneVsRestDist W k ↔ (W k : EuclideanSpace ℝ (Fin d)) ∉ otherWeightsHull W k := by
  rw [oneVsRestDist_def,
    ← (isCompact_otherWeightsHull W k).isClosed.notMem_iff_infDist_pos
      (nonempty_otherWeightsHull hK W k)]

/-- Distinct unit columns guarantee `w_k ∉ otherWeightsHull W k`. -/
theorem notMem_otherWeightsHull_of_injective {d K : ℕ} (W : OB d K)
    (hinj : Function.Injective W) (k : Fin K) :
    (W k : EuclideanSpace ℝ (Fin d)) ∉ otherWeightsHull W k := by
  intro hmem
  rw [otherWeightsHull_def, mem_convexHull_iff_exists_fintype] at hmem
  obtain ⟨ι, _, w, z, hw_nonneg, hw_sum, hz_mem, hcomb⟩ := hmem
  have h1 : ⟪(W k : EuclideanSpace ℝ (Fin d)), ∑ i : ι, w i • z i⟫ = 1 := by
    rw [hcomb, ob_inner_self_eq_one]
  rw [inner_sum] at h1
  have hlt : ∀ i : ι, ⟪(W k : EuclideanSpace ℝ (Fin d)), z i⟫ < 1 := by
    intro i
    obtain ⟨j, hj, hzj⟩ := hz_mem i
    rw [← hzj]
    have hj_ne : j ≠ k := (Finset.mem_erase.1 hj).1
    have hne : (W k : EuclideanSpace ℝ (Fin d)) ≠ (W j : EuclideanSpace ℝ (Fin d)) :=
      fun h ↦ hj_ne (hinj (Subtype.ext h)).symm
    have hsq : 0 < ‖(W k : EuclideanSpace ℝ (Fin d)) - (W j : EuclideanSpace ℝ (Fin d))‖ ^ 2 :=
      sq_pos_of_pos (norm_sub_pos_iff.2 hne)
    rw [norm_sub_sq_real, ob_norm_eq_one, ob_norm_eq_one] at hsq
    linarith
  have hstrict : ∑ i : ι, w i * ⟪(W k : EuclideanSpace ℝ (Fin d)), z i⟫ <
      ∑ i : ι, w i * 1 := by
    by_cases hzero : ∀ i : ι, w i = 0
    · simp [hzero] at hw_sum
    · push Not at hzero
      obtain ⟨i₁, hi₁⟩ := hzero
      have hi₁_pos : 0 < w i₁ := lt_of_le_of_ne (hw_nonneg i₁) (Ne.symm hi₁)
      exact Finset.sum_lt_sum
        (fun i _ ↦ mul_le_mul_of_nonneg_left (hlt i).le (hw_nonneg i))
        ⟨i₁, Finset.mem_univ i₁, mul_lt_mul_of_pos_left (hlt i₁) hi₁_pos⟩
  have heq : ∑ i : ι, ⟪(W k : EuclideanSpace ℝ (Fin d)), w i • z i⟫ =
      ∑ i : ι, w i * ⟪(W k : EuclideanSpace ℝ (Fin d)), z i⟫ :=
    Finset.sum_congr rfl fun i _ ↦ real_inner_smul_right _ _ _
  simp only [mul_one, hw_sum] at hstrict
  linarith

/-- Uniform continuity of `W ↦ oneVsRestDist W k` on `OB d K` (`2 ≤ K`). -/
theorem continuous_oneVsRestDist {d K : ℕ} (hK : 2 ≤ K) (k : Fin K) :
    Continuous (fun W : OB d K ↦ oneVsRestDist W k) := by
  rw [Metric.continuous_iff]
  intro W₀ ε hε
  refine ⟨ε / 3, by positivity, fun W hW ↦ ?_⟩
  have hcol : ∀ j : Fin K, ‖(W j : EuclideanSpace ℝ (Fin d)) -
      (W₀ j : EuclideanSpace ℝ (Fin d))‖ < ε / 3 := fun j ↦ by
    have hj : dist (W j) (W₀ j) < ε / 3 := (dist_pi_lt_iff (by positivity)).1 hW j
    simpa [Subtype.dist_eq, dist_eq_norm] using hj
  have hdiff : ∀ (A B : OB d K),
      (∀ j : Fin K, ‖(A j : EuclideanSpace ℝ (Fin d)) -
        (B j : EuclideanSpace ℝ (Fin d))‖ < ε / 3) →
      oneVsRestDist A k ≤ oneVsRestDist B k + 2 * (ε / 3) := by
    intro A B hAB
    obtain ⟨yB, hyB_mem, hyB_min⟩ :=
      (isCompact_otherWeightsHull B k).exists_isMinOn (nonempty_otherWeightsHull hK B k)
        (continuous_const.dist continuous_id).continuousOn
    have hyB_eq : oneVsRestDist B k = ‖(B k : EuclideanSpace ℝ (Fin d)) - yB‖ := by
      rw [oneVsRestDist_def, ← dist_eq_norm]
      exact le_antisymm (infDist_le_dist_of_mem hyB_mem)
        ((le_infDist (nonempty_otherWeightsHull hK B k)).2 fun y hy ↦ hyB_min hy)
    obtain ⟨w, hw_nonneg, hwk, hw_sum, rfl⟩ := (mem_otherWeightsHull_iff B k).1 hyB_mem
    let yB' : EuclideanSpace ℝ (Fin d) := ∑ j : Fin K, w j • (B j : EuclideanSpace ℝ (Fin d))
    let yA : EuclideanSpace ℝ (Fin d) := ∑ j : Fin K, w j • (A j : EuclideanSpace ℝ (Fin d))
    have hyA_mem : yA ∈ otherWeightsHull A k :=
      (mem_otherWeightsHull_iff A k).2 ⟨w, hw_nonneg, hwk, hw_sum, rfl⟩
    have hsum_norm : ‖yA - yB'‖ ≤ ε / 3 := by
      have hsub : yA - yB' =
          ∑ j : Fin K, w j • ((A j : EuclideanSpace ℝ (Fin d)) -
            (B j : EuclideanSpace ℝ (Fin d))) := by
        simp only [yA, yB', ← Finset.sum_sub_distrib, ← smul_sub]
      rw [hsub]
      calc ‖∑ j : Fin K, w j • ((A j : EuclideanSpace ℝ (Fin d)) -
              (B j : EuclideanSpace ℝ (Fin d)))‖
          ≤ ∑ j : Fin K, ‖w j • ((A j : EuclideanSpace ℝ (Fin d)) -
              (B j : EuclideanSpace ℝ (Fin d)))‖ := norm_sum_le _ _
        _ = ∑ j : Fin K, w j * ‖(A j : EuclideanSpace ℝ (Fin d)) -
              (B j : EuclideanSpace ℝ (Fin d))‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (hw_nonneg j)]
        _ ≤ ∑ j : Fin K, w j * (ε / 3) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hAB j).le (hw_nonneg j)
        _ = ε / 3 := by rw [← Finset.sum_mul, hw_sum, one_mul]
    have htri : ‖(A k : EuclideanSpace ℝ (Fin d)) - yA‖ ≤
        ‖(A k : EuclideanSpace ℝ (Fin d)) - (B k : EuclideanSpace ℝ (Fin d))‖ +
          ‖(B k : EuclideanSpace ℝ (Fin d)) - yB'‖ + ‖yA - yB'‖ := by
      calc ‖(A k : EuclideanSpace ℝ (Fin d)) - yA‖
          = ‖((A k : EuclideanSpace ℝ (Fin d)) - (B k : EuclideanSpace ℝ (Fin d))) +
              (((B k : EuclideanSpace ℝ (Fin d)) - yB') + (yB' - yA))‖ := by
            congr 1; abel
        _ ≤ ‖(A k : EuclideanSpace ℝ (Fin d)) - (B k : EuclideanSpace ℝ (Fin d))‖ +
              ‖((B k : EuclideanSpace ℝ (Fin d)) - yB') + (yB' - yA)‖ := norm_add_le _ _
        _ ≤ ‖(A k : EuclideanSpace ℝ (Fin d)) - (B k : EuclideanSpace ℝ (Fin d))‖ +
              (‖(B k : EuclideanSpace ℝ (Fin d)) - yB'‖ + ‖yB' - yA‖) :=
            add_le_add le_rfl (norm_add_le _ _)
        _ = ‖(A k : EuclideanSpace ℝ (Fin d)) - (B k : EuclideanSpace ℝ (Fin d))‖ +
              ‖(B k : EuclideanSpace ℝ (Fin d)) - yB'‖ + ‖yA - yB'‖ := by
            rw [norm_sub_rev yB' yA]; ring
    calc oneVsRestDist A k
        ≤ ‖(A k : EuclideanSpace ℝ (Fin d)) - yA‖ := oneVsRestDist_le_norm_sub hyA_mem
      _ ≤ ‖(A k : EuclideanSpace ℝ (Fin d)) - (B k : EuclideanSpace ℝ (Fin d))‖ +
            ‖(B k : EuclideanSpace ℝ (Fin d)) - yB'‖ + ‖yA - yB'‖ := htri
      _ ≤ ε / 3 + oneVsRestDist B k + ε / 3 := by
          rw [hyB_eq]
          exact add_le_add (add_le_add (hAB k).le le_rfl) hsum_norm
      _ = oneVsRestDist B k + 2 * (ε / 3) := by ring
  have h1 := hdiff W W₀ hcol
  have h2 := hdiff W₀ W fun j ↦ by rw [norm_sub_rev]; exact hcol j
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Global one-vs-rest margin `ρ_{one-vs-rest}(W) = min_{k ∈ [K]} dist(w_k, {w_j}_{j ≠ k})`. -/
noncomputable def rhoOneVsRest {d K : ℕ} (W : OB d K) : ℝ :=
  InnerProductGeometry.oneVsRestSphereMargin W

/-- Definitional unfolding of `rhoOneVsRest`. -/
theorem rhoOneVsRest_def {d K : ℕ} (W : OB d K) :
    rhoOneVsRest W = sInf (Set.range (oneVsRestDist W)) := rfl

/-- `Finset.inf'` representation of `rhoOneVsRest W` for `2 ≤ K`. -/
theorem rhoOneVsRest_eq_inf' {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) :
    rhoOneVsRest W =
      (Finset.univ : Finset (Fin K)).inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (oneVsRestDist W) := by
  simpa only [rhoOneVsRest_def, Set.image_univ, Finset.coe_univ, Finset.coe_image] using
    ((Finset.univ : Finset (Fin K)).inf'_eq_csInf_image
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (oneVsRestDist W)).symm

/-- `rhoOneVsRest W` is nonnegative. -/
theorem rhoOneVsRest_nonneg {d K : ℕ} (W : OB d K) : 0 ≤ rhoOneVsRest W := by
  by_cases hK : 2 ≤ K
  · rw [rhoOneVsRest_eq_inf' hK]
    exact Finset.le_inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ _ fun k _ ↦ oneVsRestDist_nonneg W k
  · rcases eq_or_ne K 0 with rfl | hK0
    · simp [rhoOneVsRest_def]
    · have hK1 : K = 1 := by omega
      subst hK1
      rw [rhoOneVsRest_def]
      have hrange : Set.range (oneVsRestDist W) = {oneVsRestDist W 0} := by
        ext x
        simp only [Set.mem_range, Fin.exists_fin_one, Set.mem_singleton_iff, eq_comm]
      rw [hrange, csInf_singleton]
      exact oneVsRestDist_nonneg W 0

/-- `rhoOneVsRest W ≤ oneVsRestDist W k` for every `k : Fin K`. -/
theorem rhoOneVsRest_le {d K : ℕ} (W : OB d K) (k : Fin K) :
    rhoOneVsRest W ≤ oneVsRestDist W k :=
  csInf_le (Set.Finite.bddBelow (Set.finite_range _)) ⟨k, rfl⟩

/-- Characterization of `r ≤ rhoOneVsRest W` for `2 ≤ K`. -/
theorem le_rhoOneVsRest_iff {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) {r : ℝ} :
    r ≤ rhoOneVsRest W ↔ ∀ k : Fin K, r ≤ oneVsRestDist W k := by
  rw [rhoOneVsRest_eq_inf' hK]
  refine ⟨fun h k ↦ le_trans h (Finset.inf'_le (oneVsRestDist W) (Finset.mem_univ k)), fun h ↦ ?_⟩
  exact Finset.le_inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ _ fun k _ ↦ h k

private lemma continuous_inf'_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ s.inf' hs (fun i ↦ f i a)) := by
  classical
  revert hs
  induction s using Finset.induction with
  | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
    intro hs
    rcases t.eq_empty_or_nonempty with rfl | ht
    · have heq : (fun x ↦ (insert a (∅ : Finset ι)).inf' hs (fun i ↦ f i x)) = fun x ↦ f a x :=
        funext fun x ↦ @Finset.inf'_singleton ℝ ι _ (fun i ↦ f i x) a
      rw [heq]
      exact hf a (Finset.mem_insert_self a ∅)
    · have hcur : Continuous (fun x ↦ f a x) := hf a (Finset.mem_insert_self a t)
      have hrest : Continuous (fun x ↦ t.inf' ht (fun i ↦ f i x)) :=
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) ht
      have heq : (fun x ↦ (insert a t).inf' hs (fun i ↦ f i x)) =
          fun x ↦ f a x ⊓ t.inf' ht (fun i ↦ f i x) :=
        funext fun x ↦ Finset.inf'_insert (b := a) (f := fun i ↦ f i x) ht
      rw [heq]
      exact hcur.inf hrest

/-- Continuity of `rhoOneVsRest` on `OB d K` for `2 ≤ K`. -/
theorem continuous_rhoOneVsRest {d K : ℕ} (hK : 2 ≤ K) :
    Continuous (fun W : OB d K ↦ rhoOneVsRest W) := by
  simp_rw [rhoOneVsRest_eq_inf' hK]
  exact continuous_inf'_finset (Finset.univ : Finset (Fin K)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ _
    fun k _ ↦ continuous_oneVsRestDist hK k

/-- Predicate asserting that `W : OB d K` is a Softmax Code (maximizes `rhoOneVsRest` over
`OB d K`). -/
def IsSoftmaxCode {d K : ℕ} (W : OB d K) : Prop :=
  InnerProductGeometry.IsMaxOneVsRestSphereCode W

@[simp, grind =]
theorem isSoftmaxCode_iff {d K : ℕ} {W : OB d K} :
    IsSoftmaxCode W ↔ ∀ W' : OB d K, rhoOneVsRest W' ≤ rhoOneVsRest W :=
  Iff.rfl

/-- Existence of a Softmax Code in `OB d K` for all `1 ≤ d` and `2 ≤ K`. -/
theorem exists_isSoftmaxCode {d K : ℕ} (hd : 1 ≤ d) (hK : 2 ≤ K) :
    ∃ W : OB d K, IsSoftmaxCode W := by
  have : Nonempty (OB d K) := nonempty_ob hd
  obtain ⟨W, _, hW⟩ :=
    isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := OB d K))
      (continuous_rhoOneVsRest hK).continuousOn
  exact ⟨W, fun W' ↦ hW (Set.mem_univ W')⟩

/-- Per-class minimum pairwise distance `min_{k' ≠ k} ‖w_k - w_{k'}‖`. -/
noncomputable def oneVsOneDist {d K : ℕ} (W : OB d K) (k : Fin K) : ℝ :=
  sInf ((fun j : Fin K ↦
    ‖(W k : EuclideanSpace ℝ (Fin d)) - (W j : EuclideanSpace ℝ (Fin d))‖) ''
      ↑(Finset.univ.erase k))

/-- Definitional unfolding of `oneVsOneDist`. -/
theorem oneVsOneDist_def {d K : ℕ} (W : OB d K) (k : Fin K) :
    oneVsOneDist W k =
      sInf ((fun j : Fin K ↦
        ‖(W k : EuclideanSpace ℝ (Fin d)) - (W j : EuclideanSpace ℝ (Fin d))‖) ''
          ↑(Finset.univ.erase k)) :=
  rfl

/-- `Finset.inf'` representation of `oneVsOneDist W k` for `2 ≤ K`. -/
theorem oneVsOneDist_eq_inf' {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) (k : Fin K) :
    oneVsOneDist W k =
      (Finset.univ.erase k).inf' (erase_fin_nonempty hK k)
        (fun j ↦ ‖(W k : EuclideanSpace ℝ (Fin d)) - (W j : EuclideanSpace ℝ (Fin d))‖) := by
  simpa only [oneVsOneDist_def, Finset.coe_image] using
    ((Finset.univ.erase k).inf'_eq_csInf_image (erase_fin_nonempty hK k)
      (fun j ↦ ‖(W k : EuclideanSpace ℝ (Fin d)) - (W j : EuclideanSpace ℝ (Fin d))‖)).symm

/-- Continuity of `W ↦ oneVsOneDist W k` on `OB d K` for `2 ≤ K`. -/
theorem continuous_oneVsOneDist {d K : ℕ} (hK : 2 ≤ K) (k : Fin K) :
    Continuous (fun W : OB d K ↦ oneVsOneDist W k) := by
  simp_rw [oneVsOneDist_eq_inf' hK]
  exact continuous_inf'_finset (Finset.univ.erase k) (erase_fin_nonempty hK k) _
    fun j _ ↦ Continuous.norm
      ((continuous_subtype_val.comp (continuous_apply k)).sub
        (continuous_subtype_val.comp (continuous_apply j)))

/-- Global one-vs-one margin `ρ_{one-vs-one}(W) = min_{k ≠ k'} ‖w_k - w_{k'}‖`. -/
noncomputable def rhoOneVsOne {d K : ℕ} (W : OB d K) : ℝ :=
  sInf (Set.range (oneVsOneDist W))

/-- Definitional unfolding of `rhoOneVsOne`. -/
theorem rhoOneVsOne_def {d K : ℕ} (W : OB d K) :
    rhoOneVsOne W = sInf (Set.range (oneVsOneDist W)) := rfl

/-- `Finset.inf'` representation of `rhoOneVsOne W` for `2 ≤ K`. -/
theorem rhoOneVsOne_eq_inf' {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) :
    rhoOneVsOne W =
      (Finset.univ : Finset (Fin K)).inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (oneVsOneDist W) := by
  simpa only [rhoOneVsOne_def, Set.image_univ, Finset.coe_univ, Finset.coe_image] using
    ((Finset.univ : Finset (Fin K)).inf'_eq_csInf_image
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (oneVsOneDist W)).symm

/-- `rhoOneVsOne W` is nonnegative. -/
theorem rhoOneVsOne_nonneg {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) : 0 ≤ rhoOneVsOne W := by
  rw [rhoOneVsOne_eq_inf' hK]
  refine Finset.le_inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ _ fun k _ ↦ ?_
  rw [oneVsOneDist_eq_inf' hK]
  exact Finset.le_inf' (erase_fin_nonempty hK k) _ fun j _ ↦ norm_nonneg _

/-- `rhoOneVsOne W ≤ ‖w_k - w_j‖` for any `k ≠ j`. -/
theorem rhoOneVsOne_le {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) {k j : Fin K} (hkj : k ≠ j) :
    rhoOneVsOne W ≤ ‖(W k : EuclideanSpace ℝ (Fin d)) - (W j : EuclideanSpace ℝ (Fin d))‖ := by
  have h1 : rhoOneVsOne W ≤ oneVsOneDist W k := by
    rw [rhoOneVsOne_eq_inf' hK]
    exact Finset.inf'_le (oneVsOneDist W) (Finset.mem_univ k)
  have h2 : oneVsOneDist W k ≤
      ‖(W k : EuclideanSpace ℝ (Fin d)) - (W j : EuclideanSpace ℝ (Fin d))‖ := by
    rw [oneVsOneDist_eq_inf' hK]
    exact Finset.inf'_le (f := fun m ↦
      ‖(W k : EuclideanSpace ℝ (Fin d)) - (W m : EuclideanSpace ℝ (Fin d))‖)
      (Finset.mem_erase.2 ⟨hkj.symm, Finset.mem_univ j⟩)
  exact h1.trans h2

/-- Characterization of `r ≤ rhoOneVsOne W` for `2 ≤ K`. -/
theorem le_rhoOneVsOne_iff {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) {r : ℝ} :
    r ≤ rhoOneVsOne W ↔
      ∀ k j : Fin K, k ≠ j →
        r ≤ ‖(W k : EuclideanSpace ℝ (Fin d)) - (W j : EuclideanSpace ℝ (Fin d))‖ := by
  refine ⟨fun h k j hkj ↦ h.trans (rhoOneVsOne_le hK W hkj), fun h ↦ ?_⟩
  rw [rhoOneVsOne_eq_inf' hK]
  refine Finset.le_inf' (univ_fin_nonempty hK) _ fun k _ ↦ ?_
  rw [oneVsOneDist_eq_inf' hK]
  exact Finset.le_inf' (erase_fin_nonempty hK k) _ fun j hj ↦
    h k j (Finset.mem_erase.1 hj).1.symm

/-- Attainment of `rhoOneVsOne W` at some distinct pair `k ≠ j`. -/
theorem exists_eq_rhoOneVsOne {d K : ℕ} (hK : 2 ≤ K) (W : OB d K) :
    ∃ k j : Fin K, k ≠ j ∧
      rhoOneVsOne W = ‖(W k : EuclideanSpace ℝ (Fin d)) - (W j : EuclideanSpace ℝ (Fin d))‖ := by
  rw [rhoOneVsOne_eq_inf' hK]
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' (univ_fin_nonempty hK) (oneVsOneDist W)
  rw [oneVsOneDist_eq_inf' hK] at hk
  obtain ⟨j, hj, hkj⟩ := Finset.exists_mem_eq_inf' (erase_fin_nonempty hK k)
    (fun m ↦ ‖(W k : EuclideanSpace ℝ (Fin d)) - (W m : EuclideanSpace ℝ (Fin d))‖)
  exact ⟨k, j, (Finset.mem_erase.1 hj).1.symm, hk.trans hkj⟩

/-- Continuity of `rhoOneVsOne` on `OB d K` for `2 ≤ K`. -/
theorem continuous_rhoOneVsOne {d K : ℕ} (hK : 2 ≤ K) :
    Continuous (fun W : OB d K ↦ rhoOneVsOne W) := by
  simp_rw [rhoOneVsOne_eq_inf' hK]
  exact continuous_inf'_finset (Finset.univ : Finset (Fin K)) (univ_fin_nonempty hK) _
    fun k _ ↦ continuous_oneVsOneDist hK k

/-- Predicate asserting that `W : OB d K` solves the Tammes problem (maximizes `rhoOneVsOne` over
`OB d K`). -/
def IsTammesCode {d K : ℕ} (W : OB d K) : Prop :=
  ∀ W' : OB d K, rhoOneVsOne W' ≤ rhoOneVsOne W

@[simp, grind =]
theorem isTammesCode_iff {d K : ℕ} {W : OB d K} :
    IsTammesCode W ↔ ∀ W' : OB d K, rhoOneVsOne W' ≤ rhoOneVsOne W :=
  Iff.rfl

/-- Existence of a Tammes Code in `OB d K` for all `1 ≤ d` and `2 ≤ K`. -/
theorem exists_isTammesCode {d K : ℕ} (hd : 1 ≤ d) (hK : 2 ≤ K) :
    ∃ W : OB d K, IsTammesCode W := by
  have : Nonempty (OB d K) := nonempty_ob hd
  obtain ⟨W, _, hW⟩ :=
    isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := OB d K))
      (continuous_rhoOneVsOne hK).continuousOn
  exact ⟨W, fun W' ↦ hW (Set.mem_univ W')⟩

/-- Index `k` is a rattler of a Softmax Code `W` if its one-vs-rest distance strictly exceeds
`rhoOneVsRest W`. -/
def IsSoftmaxRattler {d K : ℕ} (W : OB d K) (k : Fin K) : Prop :=
  rhoOneVsRest W ≠ oneVsRestDist W k

@[simp, grind =]
theorem isSoftmaxRattler_iff {d K : ℕ} {W : OB d K} {k : Fin K} :
    IsSoftmaxRattler W k ↔ rhoOneVsRest W ≠ oneVsRestDist W k :=
  Iff.rfl

/-- If `k` is not a rattler of `W`, then `oneVsRestDist W k = rhoOneVsRest W`. -/
theorem oneVsRestDist_eq_of_not_isSoftmaxRattler {d K : ℕ} {W : OB d K} {k : Fin K}
    (hk : ¬ IsSoftmaxRattler W k) : oneVsRestDist W k = rhoOneVsRest W :=
  (not_ne_iff.1 hk).symm

/-- Index `k` is a rattler of a Tammes Code `W` if its minimum pairwise distance `oneVsOneDist W k`
differs from `rhoOneVsOne W`. -/
def IsTammesRattler {d K : ℕ} (W : OB d K) (k : Fin K) : Prop :=
  rhoOneVsOne W ≠ oneVsOneDist W k

@[simp, grind =]
theorem isTammesRattler_iff {d K : ℕ} {W : OB d K} {k : Fin K} :
    IsTammesRattler W k ↔ rhoOneVsOne W ≠ oneVsOneDist W k :=
  Iff.rfl

/-! ### 4. Empirical GNC₁ and GNC₃ Collapse Metrics -/

/-- Within-class covariance matrix `Σ_W = (1 / (nK)) ∑_{k,i} (h_{k,i} - h̄_k)(h_{k,i} - h̄_k)^T`.
-/
noncomputable def withinClassCov {d K n : ℕ} (H : FeatureOB d K n) :
    Matrix (Fin d) (Fin d) ℝ :=
  (((n * K : ℕ) : ℝ)⁻¹) • ∑ k : Fin K, ∑ i : Fin n,
    Matrix.of fun a b : Fin d ↦
      ((H k i : EuclideanSpace ℝ (Fin d)) a - classMean H k a) *
        ((H k i : EuclideanSpace ℝ (Fin d)) b - classMean H k b)

/-- Definitional unfolding of `withinClassCov`. -/
theorem withinClassCov_def {d K n : ℕ} (H : FeatureOB d K n) :
    withinClassCov H =
      (((n * K : ℕ) : ℝ)⁻¹) • ∑ k : Fin K, ∑ i : Fin n,
        Matrix.of fun a b : Fin d ↦
          ((H k i : EuclideanSpace ℝ (Fin d)) a - classMean H k a) *
            ((H k i : EuclideanSpace ℝ (Fin d)) b - classMean H k b) :=
  rfl

/-- Between-class covariance matrix `Σ_B = (1 / K) ∑_k h̄_k h̄_k^T`. -/
noncomputable def betweenClassCov {d K n : ℕ} (H : FeatureOB d K n) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((K : ℝ)⁻¹) • ∑ k : Fin K,
    Matrix.of fun a b : Fin d ↦ classMean H k a * classMean H k b

/-- Definitional unfolding of `betweenClassCov`. -/
theorem betweenClassCov_def {d K n : ℕ} (H : FeatureOB d K n) :
    betweenClassCov H =
      ((K : ℝ)⁻¹) • ∑ k : Fin K,
        Matrix.of fun a b : Fin d ↦ classMean H k a * classMean H k b :=
  rfl

/-- The between-class covariance matrix `betweenClassCov H` is positive semidefinite. -/
theorem betweenClassCov_posSemidef {d K n : ℕ} (H : FeatureOB d K n) :
    (betweenClassCov H).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext a b
    simp only [betweenClassCov_def, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.sum_apply, Matrix.of_apply, star_trivial, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  · simp only [betweenClassCov_def, Matrix.smul_mulVec, Matrix.sum_mulVec,
      dotProduct_smul, dotProduct_sum, smul_eq_mul, star_trivial]
    refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg K)) (Finset.sum_nonneg fun k _ ↦ ?_)
    have hterm :
        dotProduct x
          (Matrix.mulVec (Matrix.of fun a b : Fin d ↦ classMean H k a * classMean H k b) x) =
          (∑ a : Fin d, x a * classMean H k a) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hterm]
    exact sq_nonneg _

/-- Within-class variability collapse metric
`GNC₁ = (1 / K) tr(Σ_W Σ_B^†)`, using the canonical covariance Moore–Penrose pseudoinverse
`Matrix.covariancePseudoInverse` on `betweenClassCov H`. -/
noncomputable def gnc1Metric {d K n : ℕ} (H : FeatureOB d K n) : ℝ :=
  ((K : ℝ)⁻¹) *
    Matrix.trace (withinClassCov H * Matrix.covariancePseudoInverse (betweenClassCov H))

/-- Definitional unfolding of `gnc1Metric`. -/
theorem gnc1Metric_def {d K n : ℕ} (H : FeatureOB d K n) :
    gnc1Metric H =
      ((K : ℝ)⁻¹) *
        Matrix.trace (withinClassCov H * Matrix.covariancePseudoInverse (betweenClassCov H)) :=
  rfl

/-- If every feature collapses to its class mean (`h_{k,i} = h̄_k` for all `k, i`), then
`withinClassCov H = 0` and `gnc1Metric H = 0`. -/
theorem gnc1Metric_eq_zero_of_collapse {d K n : ℕ} (H : FeatureOB d K n)
    (hcol : ∀ (k : Fin K) (i : Fin n),
      (H k i : EuclideanSpace ℝ (Fin d)) = classMean H k) :
    gnc1Metric H = 0 := by
  have hcov : withinClassCov H = 0 := by
    rw [withinClassCov_def]
    have hzero : ∀ (k : Fin K) (i : Fin n),
        Matrix.of (fun a b : Fin d ↦
          ((H k i : EuclideanSpace ℝ (Fin d)) a - classMean H k a) *
            ((H k i : EuclideanSpace ℝ (Fin d)) b - classMean H k b)) = 0 := fun k i ↦ by
      ext a b
      rw [hcol k i]
      simp
    simp [hzero]
  rw [gnc1Metric_def, hcov, Matrix.zero_mul, Matrix.trace_zero, mul_zero]

/-- Self-duality alignment metric `GNC₃ = (1 / K) ∑_{k=1}^K (1 - ⟪w_k, h̄_k⟫)`. -/
noncomputable def gnc3Metric {d K n : ℕ} (W : OB d K) (H : FeatureOB d K n) : ℝ :=
  ((K : ℝ)⁻¹) * ∑ k : Fin K,
    (1 - ⟪(W k : EuclideanSpace ℝ (Fin d)), classMean H k⟫)

/-- Definitional unfolding of `gnc3Metric`. -/
theorem gnc3Metric_def {d K n : ℕ} (W : OB d K) (H : FeatureOB d K n) :
    gnc3Metric W H =
      ((K : ℝ)⁻¹) * ∑ k : Fin K,
        (1 - ⟪(W k : EuclideanSpace ℝ (Fin d)), classMean H k⟫) :=
  rfl

/-- If `h_{k,i} = w_k` for all `k, i` (`1 ≤ n`), then `gnc3Metric W H = 0`. -/
theorem gnc3Metric_eq_zero_of_selfDual {d K n : ℕ} (hn : 1 ≤ n)
    (W : OB d K) (H : FeatureOB d K n)
    (hdual : ∀ (k : Fin K) (i : Fin n),
      (H k i : EuclideanSpace ℝ (Fin d)) = (W k : EuclideanSpace ℝ (Fin d))) :
    gnc3Metric W H = 0 := by
  rw [gnc3Metric_def]
  have hterm : ∀ k : Fin K, (1 : ℝ) - ⟪(W k : EuclideanSpace ℝ (Fin d)), classMean H k⟫ = 0 :=
    fun k ↦ by
      rw [classMean_eq_of_const hn H k (W k : EuclideanSpace ℝ (Fin d)) (hdual k),
        ob_inner_self_eq_one, sub_self]
  simp [hterm]

end Papers.arxiv_2310_05351
