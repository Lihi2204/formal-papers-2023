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

public import Papers.arxiv_2311_18092.GaussianIBP

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Coordinate Group Evaluations, Recursive Level Scaling, and Summation by Parts

Closed-form evaluations of the coupling-matrix expectation group $T_G$ and single-level auxiliary
expectation groups $T_{k,1,j}$, $T_{k,2}$, and $T_{k,3}$, recursive scaling relations between
consecutive lifting levels, and summation by parts across all $r + 1$ levels assembling into
`phiTerm`, `phi01Term`, and `phi02Term` from `arXiv:2311.18092v1` (`nflgscompxy.tex`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_18092.sum_termTGEntry_eq`,
  `Papers.arxiv_2311_18092.sum_termTk1_level_eq`,
  `Papers.arxiv_2311_18092.sum_termTk2_level_eq`,
  `Papers.arxiv_2311_18092.sum_termTk3_level_eq`: closed-form evaluations of the coupling-matrix
  and single-level auxiliary expectation groups.
- `Papers.arxiv_2311_18092.sum_termTk1_succ_rec`,
  `Papers.arxiv_2311_18092.sum_termTk2_succ_rec`,
  `Papers.arxiv_2311_18092.sum_termTk3_succ_rec`,
  `Papers.arxiv_2311_18092.sum_termTk1_succ_div_eq`,
  `Papers.arxiv_2311_18092.sum_termTk2_succ_div_eq`,
  `Papers.arxiv_2311_18092.sum_termTk3_succ_div_eq`: division-free and ratio recursive scaling
  identities relating level `k₀ + 1` to level `k₀`.
- `Papers.arxiv_2311_18092.sum_all_termTk1_eq`,
  `Papers.arxiv_2311_18092.sum_all_termTk2_eq`,
  `Papers.arxiv_2311_18092.sum_all_termTk3_eq`,
  `Papers.arxiv_2311_18092.sum_termTG_sub_termTk_eq_phi`: summation by parts across all levels
  and assembly into `phiTerm`, `phi01Term`, and `phi02Term`.

## Source correspondence

- `arXiv:2311.18092v1` (`nflgscompxy.tex`):
  - `\label{sec:scaledcanout}`, `\label{eq:rthlev2genanal27}`–`\label{eq:rthlev2genanal29}`,
    `\label{eq:rthlev2genanal45}`: recursive scaling identities across consecutive lifting levels.
  - `\label{sec:rthTG}`, `\label{eq:rthlev2genanal39}`: coupling-matrix $T_G$ evaluation
    `sum_termTGEntry_eq`.
  - `\label{sec:connect}`, `\label{eq:rthlev2genanal40}`–`\label{eq:rthlev2genanal48}`,
    `\label{eq:thm3eq6}`: single-level evaluations, summation by parts, and
    combination into the overlap functionals.

## Formalization Notes

In `\label{eq:rthlev2genanal29}`, the scaling denominator of $T_{k_1+1,3}$ and $T_{k_1,3}$ is
printed as $\sqrt{1 - t}$ rather than $\sqrt{t}$ (contrast `\label{eq:rthlev2genanal10f}`, and
`\label{eq:rthlev2genanal48}`); `sum_termTk3_succ_rec` and
`sum_termTk3_succ_div_eq` use $\sqrt{t}$. For the sign of `phi02Term` and normalization of
`gamma02`, see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2311_18092

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

local notation "Mat" m:max n:max => Matrix (Fin m) (Fin n) ℝ
local notation "Lev" m:max n:max r:max => Fin (r + 1) → LevelSample m n
local notation "CFn" m:max n:max r:max =>
  Matrix (Fin m) (Fin n) ℝ → (Fin (r + 1) → LevelSample m n) → ℝ

private lemma integral_finset_sum_outer {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  suffices Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ from this.2
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hint, hi⟩ := ih fun i hi' ↦ hf i (Finset.mem_insert_of_mem hi')
    have ha_int := hf a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add hint, by rw [integral_add ha_int hint, hi]⟩

/-! ### 1. Coordinate perturbation evaluations of `bilinearProcess` -/

section PerturbationValues
variable {I₁ I₂ : Type*} {n m r : ℕ}
  (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m)) (t : ℝ)

private lemma bilinearProcess_matrix_single (j : Fin m) (a : Fin n) (p₁ : I₁) (p₂ : I₂) :
    bilinearProcess x y t (Matrix.single j a (1 : ℝ)) (0 : Lev m n r) p₁ p₂ =
      Real.sqrt t * ((y p₂).ofLp j * (x p₁).ofLp a) := by
  rw [bilinearProcess_def, inner_toEuclideanLin_eq_sum]
  simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, Finset.sum_const_zero, inner_zero_right,
    inner_zero_left, mul_zero, add_zero]
  congr 1
  rw [Finset.sum_eq_single j (fun j' _ hj' ↦ Finset.sum_eq_zero fun a' _ ↦ by
      simp [hj'.symm]) (fun h ↦ absurd (Finset.mem_univ j) h),
    Finset.sum_eq_single a (fun a' _ ha' ↦ by
      simp [ha'.symm]) (fun h ↦ absurd (Finset.mem_univ a) h)]
  simp

private lemma bilinearProcess_update_u2 (k₀ : Fin (r + 1)) (j : Fin m) (p₁ : I₁) (p₂ : I₂) :
    bilinearProcess x y t 0
        (Function.update (0 : Lev m n r) k₀ (0, EuclideanSpace.single j (1 : ℝ), 0)) p₁ p₂ =
      Real.sqrt (1 - t) * (‖x p₁‖ * (y p₂).ofLp j) := by
  have hsum : (∑ k : Fin (r + 1),
      (Function.update (0 : Lev m n r) k₀ (0, EuclideanSpace.single j (1 : ℝ), 0) k).2.1) =
      EuclideanSpace.single j (1 : ℝ) := by
    rw [Finset.sum_eq_single k₀
      (fun k _ hk ↦ by simp [Function.update_of_ne hk]) (fun h ↦ absurd (Finset.mem_univ k₀) h)]
    simp
  have hsum1 : (∑ k : Fin (r + 1),
      (Function.update (0 : Lev m n r) k₀ (0, EuclideanSpace.single j (1 : ℝ), 0) k).1) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by by_cases hk : k = k₀ <;> simp [hk]
  have hsum3 : (∑ k : Fin (r + 1),
      (Function.update (0 : Lev m n r) k₀ (0, EuclideanSpace.single j (1 : ℝ), 0) k).2.2) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by by_cases hk : k = k₀ <;> simp [hk]
  rw [bilinearProcess_def, hsum, hsum1, hsum3]
  simp only [map_zero, LinearMap.zero_apply, inner_zero_right, inner_zero_left, mul_zero, zero_add,
    add_zero, EuclideanSpace.inner_single_right, conj_trivial, one_mul, mul_assoc]

private lemma bilinearProcess_update_h (k₀ : Fin (r + 1)) (a : Fin n) (p₁ : I₁) (p₂ : I₂) :
    bilinearProcess x y t 0
        (Function.update (0 : Lev m n r) k₀ (0, 0, EuclideanSpace.single a (1 : ℝ))) p₁ p₂ =
      Real.sqrt (1 - t) * (‖y p₂‖ * (x p₁).ofLp a) := by
  have hsum : (∑ k : Fin (r + 1),
      (Function.update (0 : Lev m n r) k₀ (0, 0, EuclideanSpace.single a (1 : ℝ)) k).2.2) =
      EuclideanSpace.single a (1 : ℝ) := by
    rw [Finset.sum_eq_single k₀
      (fun k _ hk ↦ by simp [Function.update_of_ne hk]) (fun h ↦ absurd (Finset.mem_univ k₀) h)]
    simp
  have hsum1 : (∑ k : Fin (r + 1),
      (Function.update (0 : Lev m n r) k₀ (0, 0, EuclideanSpace.single a (1 : ℝ)) k).1) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by by_cases hk : k = k₀ <;> simp [hk]
  have hsum2 : (∑ k : Fin (r + 1),
      (Function.update (0 : Lev m n r) k₀ (0, 0, EuclideanSpace.single a (1 : ℝ)) k).2.1) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by by_cases hk : k = k₀ <;> simp [hk]
  rw [bilinearProcess_def, hsum, hsum1, hsum2]
  simp only [map_zero, LinearMap.zero_apply, inner_zero_right, mul_zero, zero_add,
    EuclideanSpace.inner_single_left, conj_trivial, one_mul, mul_assoc]

private lemma bilinearProcess_update_fst (k₀ : Fin (r + 1)) (p₁ : I₁) (p₂ : I₂) :
    bilinearProcess x y t 0
        (Function.update (0 : Lev m n r) k₀ ((1 : ℝ), 0, 0)) p₁ p₂ =
      Real.sqrt t * (‖x p₁‖ * ‖y p₂‖) := by
  have hsum1 : (∑ k : Fin (r + 1),
      (Function.update (0 : Lev m n r) k₀ ((1 : ℝ), 0, 0) k).1) = 1 := by
    rw [Finset.sum_eq_single k₀
      (fun k _ hk ↦ by simp [Function.update_of_ne hk]) (fun h ↦ absurd (Finset.mem_univ k₀) h)]
    simp
  have hsum2 : (∑ k : Fin (r + 1),
      (Function.update (0 : Lev m n r) k₀ ((1 : ℝ), 0, 0) k).2.1) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by by_cases hk : k = k₀ <;> simp [hk]
  have hsum3 : (∑ k : Fin (r + 1),
      (Function.update (0 : Lev m n r) k₀ ((1 : ℝ), 0, 0) k).2.2) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by by_cases hk : k = k₀ <;> simp [hk]
  rw [bilinearProcess_def, hsum1, hsum2, hsum3]
  simp only [map_zero, LinearMap.zero_apply, inner_zero_right, inner_zero_left, mul_zero, zero_add,
    add_zero, mul_one, mul_assoc]

end PerturbationValues

/-! ### 2. Group evaluations, recursive scaling, and summation by parts across levels -/

section GroupEvaluationsAndScaling
variable {I₁ I₂ : Type*} [Fintype I₁] [Nonempty I₁] [Fintype I₂] [Nonempty I₂] {n m r : ℕ}
  (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
  (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ)

private lemma inner_eq_sum_ofLp {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, v⟫_ℝ = ∑ i : Fin d, u.ofLp i * v.ofLp i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma sum_expectOuter_eq {ι : Type*} [Fintype ι] {F : ι → CFn m n r}
    (hF : ∀ i, HasTailExpBound 0 (F i)) (w : ι → ℝ) :
    (∑ i : ι, w i * expectOuter p q (F i)) =
      expectOuter p q (fun G U ↦ ∑ i : ι, F i G U * w i) := by
  simp_rw [expectOuter_def]
  have hpull : (∑ i : ι, w i * ∫ ω, F i ω.1 (Function.update 0 (Fin.last r) ω.2)
      ∂(matrixStdGaussian m n).prod (levelMeasure m n p q (Fin.last r))) =
      ∑ i : ι, ∫ ω, w i * F i ω.1 (Function.update 0 (Fin.last r) ω.2)
      ∂(matrixStdGaussian m n).prod (levelMeasure m n p q (Fin.last r)) :=
    Finset.sum_congr rfl fun i _ ↦ (integral_const_mul (w i) _).symm
  rw [hpull, ← integral_finset_sum_outer _ Finset.univ
    (fun i _ ↦ ((hF i).integrable_outer p q).const_mul (w i))]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

private lemma hasTailExpBound_gamma01 (i₁ : I₁) (i₂ : I₂) :
    HasTailExpBound 0 (fun G U ↦ gamma01 x y p q mVec β s t G U i₁ i₂) := by
  simp_rw [gamma01_def]
  exact (hasTailExpBound_gamma0 x y β s t i₁ i₂).phiChain_zero x y p q mVec β s t 0 r le_rfl

private lemma hasTailExpBound_gamma02 (i₁ : I₁) (i₂ p₂ : I₂) :
    HasTailExpBound 0 (fun G U ↦ gamma02 x y p q mVec β s t G U i₁ i₂ p₂) := by
  simp_rw [gamma02_def]
  exact (hasTailExpBound_gamma02Base x y β s t i₁ i₂ p₂).phiChain_zero x y p q mVec β s t
    0 r le_rfl

private lemma hasTailExpBound_gammaPair (c : Fin (r + 1)) (i₁ p₁ : I₁) (i₂ p₂ : I₂) :
    HasTailExpBound 0 (fun G U ↦ gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂) := by
  let hc : c.1 ≤ r := Nat.le_of_lt_succ c.2
  simp_rw [gammaPair_def]
  exact (((hasTailExpBound_gamma0 x y β s t i₁ i₂).phiChain_zero x y p q mVec β s t 0 c.1 hc).mul
    ((hasTailExpBound_gamma0 x y β s t p₁ p₂).phiChain_zero x y p q mVec β s t
      0 c.1 hc)).phiChain_zero x y p q mVec β s t c.1 r le_rfl

private lemma sum_gamma01_mul_eq (w : I₁ → I₂ → ℝ) :
    (∑ i₁ : I₁, ∑ i₂ : I₂, w i₁ i₂ *
        expectOuter p q (fun G U ↦ gamma01 x y p q mVec β s t G U i₁ i₂)) =
      expectOuter p q (fun G U ↦ ∑ i₁ : I₁, ∑ i₂ : I₂,
        gamma01 x y p q mVec β s t G U i₁ i₂ * w i₁ i₂) := by
  simpa only [Fintype.sum_prod_type] using sum_expectOuter_eq p q
    (fun q' : I₁ × I₂ ↦ hasTailExpBound_gamma01 x y p q mVec β s t q'.1 q'.2)
    (fun q' : I₁ × I₂ ↦ w q'.1 q'.2)

private lemma sum_gamma02_mul_eq (w : I₁ → I₂ → I₂ → ℝ) :
    (∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₂ : I₂, w i₁ i₂ p₂ *
        expectOuter p q (fun G U ↦ gamma02 x y p q mVec β s t G U i₁ i₂ p₂)) =
      expectOuter p q (fun G U ↦ ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₂ : I₂,
        gamma02 x y p q mVec β s t G U i₁ i₂ p₂ * w i₁ i₂ p₂) := by
  simpa only [Fintype.sum_prod_type] using sum_expectOuter_eq p q
    (fun q' : I₁ × (I₂ × I₂) ↦ hasTailExpBound_gamma02 x y p q mVec β s t q'.1 q'.2.1 q'.2.2)
    (fun q' : I₁ × (I₂ × I₂) ↦ w q'.1 q'.2.1 q'.2.2)

private lemma sum_gammaPair_mul_eq (c : Fin (r + 1)) (w : I₁ → I₂ → I₁ → I₂ → ℝ) :
    (∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₁ : I₁, ∑ p₂ : I₂, w i₁ i₂ p₁ p₂ *
        expectOuter p q (fun G U ↦ gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂)) =
      expectOuter p q (fun G U ↦ ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₁ : I₁, ∑ p₂ : I₂,
        gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂ * w i₁ i₂ p₁ p₂) := by
  simpa only [Fintype.sum_prod_type] using sum_expectOuter_eq p q
    (fun q' : (I₁ × I₂) × (I₁ × I₂) ↦
      hasTailExpBound_gammaPair x y p q mVec β s t c q'.1.1 q'.2.1 q'.1.2 q'.2.2)
    (fun q' : (I₁ × I₂) × (I₁ × I₂) ↦ w q'.1.1 q'.1.2 q'.2.1 q'.2.2)

private lemma assemble_coordinate_sum {κ : Type*} [Fintype κ] (N : ℕ) (σ v : ℝ) (hσ : σ ≠ 0)
    (T : I₁ → I₂ → κ → ℝ) (a : κ → I₁ → I₂ → ℝ)
    (w₁ : I₁ → I₂ → ℝ) (w₂ : I₁ → I₂ → I₂ → ℝ) (w₃ : I₁ → I₂ → I₁ → I₂ → ℝ)
    (hT : ∀ i₁ i₂ idx, T i₁ i₂ idx = a idx i₁ i₂ * (v *
      (β * (σ * a idx i₁ i₂) *
          expectOuter p q (fun G U ↦ gamma01 x y p q mVec β s t G U i₁ i₂) +
        β * (s - 1) * (∑ p₂ : I₂, (σ * a idx i₁ p₂) *
          expectOuter p q (fun G U ↦ gamma02 x y p q mVec β s t G U i₁ i₂ p₂)) -
        β * s * ∑ c : Fin (r + 1), if c.1 < N then
          (mVec c.castSucc - mVec c.succ) * ∑ p₁ : I₁, ∑ p₂ : I₂, (σ * a idx p₁ p₂) *
            expectOuter p q (fun G U ↦ gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂)
        else 0)))
    (hw₁ : ∀ i₁ i₂, (∑ idx : κ, a idx i₁ i₂ * a idx i₁ i₂) = w₁ i₁ i₂)
    (hw₂ : ∀ i₁ i₂ p₂, (∑ idx : κ, a idx i₁ i₂ * a idx i₁ p₂) = w₂ i₁ i₂ p₂)
    (hw₃ : ∀ i₁ i₂ p₁ p₂, (∑ idx : κ, a idx i₁ i₂ * a idx p₁ p₂) = w₃ i₁ i₂ p₁ p₂) :
    (1 / σ) * (∑ i₁ : I₁, ∑ i₂ : I₂, ∑ idx : κ, T i₁ i₂ idx) =
      β * v * (expectOuter p q (fun G U ↦ ∑ i₁ : I₁, ∑ i₂ : I₂,
            gamma01 x y p q mVec β s t G U i₁ i₂ * w₁ i₁ i₂) +
          (s - 1) * expectOuter p q (fun G U ↦ ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₂ : I₂,
            gamma02 x y p q mVec β s t G U i₁ i₂ p₂ * w₂ i₁ i₂ p₂) -
          s * ∑ c : Fin (r + 1), if c.1 < N then
            (mVec c.castSucc - mVec c.succ) *
              expectOuter p q (fun G U ↦ ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₁ : I₁, ∑ p₂ : I₂,
                gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂ * w₃ i₁ i₂ p₁ p₂)
          else 0) := by
  have hinner (i₁ : I₁) (i₂ : I₂) : (1 / σ) * (∑ idx : κ, T i₁ i₂ idx) =
      β * v * (w₁ i₁ i₂ * expectOuter p q (fun G U ↦ gamma01 x y p q mVec β s t G U i₁ i₂) +
        (s - 1) * (∑ p₂ : I₂, w₂ i₁ i₂ p₂ *
          expectOuter p q (fun G U ↦ gamma02 x y p q mVec β s t G U i₁ i₂ p₂)) -
        s * ∑ c : Fin (r + 1), if c.1 < N then
          (mVec c.castSucc - mVec c.succ) * ∑ p₁ : I₁, ∑ p₂ : I₂, w₃ i₁ i₂ p₁ p₂ *
            expectOuter p q (fun G U ↦ gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂)
        else 0) := by
    simp_rw [hT]
    have hpull (idx : κ) : a idx i₁ i₂ * (v *
        (β * (σ * a idx i₁ i₂) *
            expectOuter p q (fun G U ↦ gamma01 x y p q mVec β s t G U i₁ i₂) +
          β * (s - 1) * (∑ p₂ : I₂, (σ * a idx i₁ p₂) *
            expectOuter p q (fun G U ↦ gamma02 x y p q mVec β s t G U i₁ i₂ p₂)) -
          β * s * ∑ c : Fin (r + 1), if c.1 < N then
            (mVec c.castSucc - mVec c.succ) * ∑ p₁ : I₁, ∑ p₂ : I₂, (σ * a idx p₁ p₂) *
              expectOuter p q (fun G U ↦ gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂)
          else 0)) =
        σ * (β * v * ((a idx i₁ i₂ * a idx i₁ i₂) *
            expectOuter p q (fun G U ↦ gamma01 x y p q mVec β s t G U i₁ i₂) +
          (s - 1) * (∑ p₂ : I₂, (a idx i₁ i₂ * a idx i₁ p₂) *
            expectOuter p q (fun G U ↦ gamma02 x y p q mVec β s t G U i₁ i₂ p₂)) -
          s * ∑ c : Fin (r + 1), if c.1 < N then
            (mVec c.castSucc - mVec c.succ) * ∑ p₁ : I₁, ∑ p₂ : I₂,
              (a idx i₁ i₂ * a idx p₁ p₂) *
                expectOuter p q (fun G U ↦ gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂)
          else 0)) := by
      have hc_eq (c : Fin (r + 1)) : a idx i₁ i₂ * (if c.1 < N then
            (mVec c.castSucc - mVec c.succ) * ∑ p₁ : I₁, ∑ p₂ : I₂, (σ * a idx p₁ p₂) *
              expectOuter p q (fun G U ↦ gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂)
          else 0) =
          σ * (if c.1 < N then
            (mVec c.castSucc - mVec c.succ) * ∑ p₁ : I₁, ∑ p₂ : I₂,
              (a idx i₁ i₂ * a idx p₁ p₂) *
                expectOuter p q (fun G U ↦ gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂)
          else 0) := by
        split_ifs
        · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p₂ _ ↦ by ring
        · ring
      have hsum_c : a idx i₁ i₂ * (∑ c : Fin (r + 1), if c.1 < N then
            (mVec c.castSucc - mVec c.succ) * ∑ p₁ : I₁, ∑ p₂ : I₂, (σ * a idx p₁ p₂) *
              expectOuter p q (fun G U ↦ gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂)
          else 0) =
          σ * ∑ c : Fin (r + 1), if c.1 < N then
            (mVec c.castSucc - mVec c.succ) * ∑ p₁ : I₁, ∑ p₂ : I₂,
              (a idx i₁ i₂ * a idx p₁ p₂) *
                expectOuter p q (fun G U ↦ gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂)
          else 0 := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ hc_eq c
      have hsum_p2 : a idx i₁ i₂ * (∑ p₂ : I₂, (σ * a idx i₁ p₂) *
            expectOuter p q (fun G U ↦ gamma02 x y p q mVec β s t G U i₁ i₂ p₂)) =
          σ * ∑ p₂ : I₂, (a idx i₁ i₂ * a idx i₁ p₂) *
            expectOuter p q (fun G U ↦ gamma02 x y p q mVec β s t G U i₁ i₂ p₂) := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun p₂ _ ↦ by ring
      let E₁ := expectOuter p q (fun G U ↦ gamma01 x y p q mVec β s t G U i₁ i₂)
      let S₂ := ∑ p₂ : I₂, (σ * a idx i₁ p₂) *
        expectOuter p q (fun G U ↦ gamma02 x y p q mVec β s t G U i₁ i₂ p₂)
      let S₂' := ∑ p₂ : I₂, (a idx i₁ i₂ * a idx i₁ p₂) *
        expectOuter p q (fun G U ↦ gamma02 x y p q mVec β s t G U i₁ i₂ p₂)
      let S₃ := ∑ c : Fin (r + 1), if c.1 < N then
        (mVec c.castSucc - mVec c.succ) * ∑ p₁ : I₁, ∑ p₂ : I₂, (σ * a idx p₁ p₂) *
          expectOuter p q (fun G U ↦ gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂) else 0
      let S₃' := ∑ c : Fin (r + 1), if c.1 < N then
        (mVec c.castSucc - mVec c.succ) * ∑ p₁ : I₁, ∑ p₂ : I₂, (a idx i₁ i₂ * a idx p₁ p₂) *
          expectOuter p q (fun G U ↦ gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂) else 0
      change a idx i₁ i₂ * (v * (β * (σ * a idx i₁ i₂) * E₁ + β * (s - 1) * S₂ - β * s * S₃)) =
        σ * (β * v * ((a idx i₁ i₂ * a idx i₁ i₂) * E₁ + (s - 1) * S₂' - s * S₃'))
      have h2' : a idx i₁ i₂ * S₂ = σ * S₂' := hsum_p2
      have h3' : a idx i₁ i₂ * S₃ = σ * S₃' := hsum_c
      calc a idx i₁ i₂ * (v * (β * (σ * a idx i₁ i₂) * E₁ + β * (s - 1) * S₂ - β * s * S₃))
          = σ * (β * v * ((a idx i₁ i₂ * a idx i₁ i₂) * E₁)) +
              β * v * (s - 1) * (a idx i₁ i₂ * S₂) - β * v * s * (a idx i₁ i₂ * S₃) := by ring
        _ = σ * (β * v * ((a idx i₁ i₂ * a idx i₁ i₂) * E₁ + (s - 1) * S₂' - s * S₃')) := by
              rw [h2', h3']; ring
    simp_rw [hpull, ← Finset.mul_sum, ← mul_assoc, one_div_mul_cancel hσ, one_mul]
    congr 1
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hw₁]
    congr 1
    · congr 2; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
      rw [← Finset.sum_mul, hw₂]
    · congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hcN : c.1 < N
      · simp only [hcN, ↓reduceIte, ← Finset.mul_sum]; congr 1
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
        rw [← Finset.sum_mul, hw₃]
      · simp [hcN]
  have houter : (1 / σ) * (∑ i₁ : I₁, ∑ i₂ : I₂, ∑ idx : κ, T i₁ i₂ idx) =
      ∑ i₁ : I₁, ∑ i₂ : I₂, (1 / σ) * ∑ idx : κ, T i₁ i₂ idx := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  rw [houter]
  simp_rw [hinner, ← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_gamma01_mul_eq, sum_gamma02_mul_eq]
  congr 2
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (i₂ : I₂) (c : Fin (r + 1)) ↦ _)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hcN : c.1 < N
  · simp only [hcN, ↓reduceIte, ← Finset.mul_sum, sum_gammaPair_mul_eq]
  · simp [hcN]

/-- Evaluation of the coupling-matrix expectation group $T_G$ across `(i₁, i₂, j, a)`. -/
theorem sum_termTGEntry_eq (hm0 : mVec 0 = 1) (hm_last : mVec (Fin.last (r + 1)) = 0)
    (hm_ne : ∀ j : Fin (r + 1), mVec j.castSucc ≠ 0) (ht : 0 < t) :
    (1 / Real.sqrt t) * (∑ i₁ : I₁, ∑ i₂ : I₂, ∑ j : Fin m, ∑ a : Fin n,
        termTGEntry x y p q mVec β s t i₁ i₂ j a) =
      β * (expectOuter p q (fun G U ↦ ∑ i₁ : I₁, ∑ i₂ : I₂,
            gamma01 x y p q mVec β s t G U i₁ i₂ * (‖x i₁‖ ^ 2 * ‖y i₂‖ ^ 2)) +
          (s - 1) * expectOuter p q (fun G U ↦ ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₂ : I₂,
            gamma02 x y p q mVec β s t G U i₁ i₂ p₂ * (‖x i₁‖ ^ 2 * ⟪y p₂, y i₂⟫_ℝ)) -
          s * ∑ c : Fin (r + 1), (mVec c.castSucc - mVec c.succ) *
            expectOuter p q (fun G U ↦ ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₁ : I₁, ∑ p₂ : I₂,
              gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂ *
                (⟪x p₁, x i₁⟫_ℝ * ⟪y p₂, y i₂⟫_ℝ))) := by
  have hprod : ∀ i₁ i₂ p₁ p₂, (∑ idx : Fin m × Fin n,
      ((y i₂).ofLp idx.1 * (x i₁).ofLp idx.2) * ((y p₂).ofLp idx.1 * (x p₁).ofLp idx.2)) =
      ⟪x p₁, x i₁⟫_ℝ * ⟪y p₂, y i₂⟫_ℝ := fun i₁ i₂ p₁ p₂ ↦ by
    rw [Fintype.sum_prod_type, inner_eq_sum_ofLp (x p₁) (x i₁), inner_eq_sum_ofLp (y p₂) (y i₂),
      Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  have hmain := assemble_coordinate_sum x y p q mVec β s t (r + 1) (Real.sqrt t) 1
    (Real.sqrt_pos.mpr ht).ne' (fun i₁ i₂ (idx : Fin m × Fin n) ↦
      termTGEntry x y p q mVec β s t i₁ i₂ idx.1 idx.2)
    (fun idx i₁ i₂ ↦ (y i₂).ofLp idx.1 * (x i₁).ofLp idx.2)
    (fun i₁ i₂ ↦ ‖x i₁‖ ^ 2 * ‖y i₂‖ ^ 2) (fun i₁ i₂ p₂ ↦ ‖x i₁‖ ^ 2 * ⟪y p₂, y i₂⟫_ℝ)
    (fun i₁ i₂ p₁ p₂ ↦ ⟪x p₁, x i₁⟫_ℝ * ⟪y p₂, y i₂⟫_ℝ)
    (fun i₁ i₂ ⟨j, a⟩ ↦ by
      have hFB := hasTailExpBound_cascadePowerProd_boltzmann x y p q mVec β s t i₁ i₂
      have hF0 := ((hasTailExpBound_innerPartition_rpow (r := r) x y β t i₁ (s - 1)).mul
        (hasTailExpBound_boltzmannWeight x y β t i₁ i₂)).mul
        ((hasTailExpBound_matrixEntry j a).const_mul ((y i₂).ofLp j * (x i₁).ofLp a))
      rw [termTGEntry_def, expectOuter_rawChain_div_eq_integral_cascadePowerProd x y p q mVec β s t
        hF0, show (∫ ω, cascadePowerProd x y p q mVec β s t ω.1 ω.2 *
          (((innerPartition x y β t ω.1 ω.2 i₁) ^ (s - 1) * boltzmannWeight x y β t ω.1 ω.2 i₁ i₂) *
            ((y i₂).ofLp j * (x i₁).ofLp a * ω.1 j a)) ∂fullGaussianMeasure m n p q) =
          ((y i₂).ofLp j * (x i₁).ofLp a) * ∫ ω, ω.1 j a *
            (cascadePowerProd x y p q mVec β s t ω.1 ω.2 *
              ((innerPartition x y β t ω.1 ω.2 i₁) ^ (s - 1) *
                boltzmannWeight x y β t ω.1 ω.2 i₁ i₂)) ∂fullGaussianMeasure m n p q from by
          rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring),
        integral_full_matrixEntry_mul_eq_deriv p q j a hFB
          (hasTailExpBound_cascadeBoltzmannDeriv x y p q mVec β s t (r + 1)
            (Matrix.single j a 1) (0 : Lev m n r) i₁ i₂)
          (hasDerivAt_cascadePowerProd_boltzmann_matrix x y p q mVec β s t hm0 hm_last hm_ne
            (ΔG := Matrix.single j a 1) (i₁ := i₁) (i₂ := i₂)),
        integral_cascadeBoltzmannDeriv_cutoff, one_mul]
      simp only [bilinearProcess_matrix_single])
    (fun i₁ i₂ ↦ by rw [hprod, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq])
    (fun i₁ i₂ p₂ ↦ by rw [hprod, real_inner_self_eq_norm_sq]) hprod
  simpa only [Fintype.sum_prod_type, mul_one, Fin.is_lt, ↓reduceIte] using hmain

private lemma eval_level_ibp_entry (hm0 : mVec 0 = 1) (hm_last : mVec (Fin.last (r + 1)) = 0)
    (hm_ne : ∀ j : Fin (r + 1), mVec j.castSucc ≠ 0) (k₀ : Fin (r + 1))
    (c v : ℝ) (g : LevelSample m n → ℝ) (δu : LevelSample m n) (i₁ : I₁) (i₂ : I₂)
    (hg : HasTailExpBound 0 (fun (_ : Mat m n) (U : Lev m n r) ↦ g (U k₀)))
    (hibp : ∀ {H D : CFn m n r}, HasTailExpBound 0 H → HasTailExpBound 0 D →
      (∀ G U (ε₀ : ℝ), HasDerivAt
        (fun ε : ℝ ↦ H G (U + ε • Function.update (0 : Lev m n r) k₀ δu))
        (D G (U + ε₀ • Function.update (0 : Lev m n r) k₀ δu)) ε₀) →
      (∫ ω, g (ω.2 k₀) * H ω.1 ω.2 ∂fullGaussianMeasure m n p q) =
        v * ∫ ω, D ω.1 ω.2 ∂fullGaussianMeasure m n p q) :
    expectOuter p q (fun G U ↦
      rawChain x y p q mVec β s t 0 r le_rfl (fun G' U' ↦
        ((innerPartition x y β t G' U' i₁) ^ (s - 1) * boltzmannWeight x y β t G' U' i₁ i₂) *
          (c * g (U' k₀))) G U /
        zetaCascade x y p q mVec β s t r le_rfl G U) =
      c * (v *
        (β * bilinearProcess x y t (0 : Mat m n) (Function.update (0 : Lev m n r) k₀ δu) i₁ i₂ *
            expectOuter p q (fun G U ↦ gamma01 x y p q mVec β s t G U i₁ i₂) +
          β * (s - 1) * (∑ p₂ : I₂,
            bilinearProcess x y t (0 : Mat m n) (Function.update (0 : Lev m n r) k₀ δu) i₁ p₂ *
              expectOuter p q (fun G U ↦ gamma02 x y p q mVec β s t G U i₁ i₂ p₂)) -
          β * s * ∑ c' : Fin (r + 1), if c'.1 < k₀.1 + 1 then
            (mVec c'.castSucc - mVec c'.succ) * ∑ p₁ : I₁, ∑ p₂ : I₂,
              bilinearProcess x y t (0 : Mat m n) (Function.update (0 : Lev m n r) k₀ δu) p₁ p₂ *
                expectOuter p q (fun G U ↦ gammaPair x y p q mVec β s t c' G U i₁ p₁ i₂ p₂)
          else 0)) := by
  have hFB := hasTailExpBound_cascadePowerProd_boltzmann x y p q mVec β s t i₁ i₂
  have hF0 := ((hasTailExpBound_innerPartition_rpow (r := r) x y β t i₁ (s - 1)).mul
    (hasTailExpBound_boltzmannWeight x y β t i₁ i₂)).mul (hg.const_mul c)
  rw [expectOuter_rawChain_div_eq_integral_cascadePowerProd x y p q mVec β s t hF0,
    show (∫ ω, cascadePowerProd x y p q mVec β s t ω.1 ω.2 *
      (((innerPartition x y β t ω.1 ω.2 i₁) ^ (s - 1) * boltzmannWeight x y β t ω.1 ω.2 i₁ i₂) *
        (c * g (ω.2 k₀))) ∂fullGaussianMeasure m n p q) =
      c * ∫ ω, g (ω.2 k₀) *
        (cascadePowerProd x y p q mVec β s t ω.1 ω.2 *
          ((innerPartition x y β t ω.1 ω.2 i₁) ^ (s - 1) *
            boltzmannWeight x y β t ω.1 ω.2 i₁ i₂)) ∂fullGaussianMeasure m n p q from by
      rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring),
    hibp hFB (hasTailExpBound_cascadeBoltzmannDeriv x y p q mVec β s t (k₀.1 + 1)
      0 (Function.update (0 : Lev m n r) k₀ δu) i₁ i₂)
      (hasDerivAt_cascadePowerProd_boltzmann_update x y p q mVec β s t hm0 hm_last hm_ne
        k₀ (δu := δu) (i₁ := i₁) (i₂ := i₂)),
    integral_cascadeBoltzmannDeriv_cutoff]

/-- Single-level closed-form evaluation of the $T_{k_0 + 1, 1, j}$ expectation group. -/
theorem sum_termTk1_level_eq (hm0 : mVec 0 = 1) (hm_last : mVec (Fin.last (r + 1)) = 0)
    (hm_ne : ∀ j : Fin (r + 1), mVec j.castSucc ≠ 0)
    (k₀ : Fin (r + 1)) (hp : p k₀.succ ≤ p k₀.castSucc) (ht : t < 1) :
    (1 / Real.sqrt (1 - t)) * (∑ i₁ : I₁, ∑ i₂ : I₂, ∑ j : Fin m,
        termTk1 x y p q mVec β s t k₀ i₁ i₂ j) =
      β * (p k₀.castSucc - p k₀.succ) *
        (expectOuter p q (fun G U ↦ ∑ i₁ : I₁, ∑ i₂ : I₂,
            gamma01 x y p q mVec β s t G U i₁ i₂ * (‖x i₁‖ ^ 2 * ‖y i₂‖ ^ 2)) +
          (s - 1) * expectOuter p q (fun G U ↦ ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₂ : I₂,
            gamma02 x y p q mVec β s t G U i₁ i₂ p₂ * (‖x i₁‖ ^ 2 * ⟪y p₂, y i₂⟫_ℝ)) -
          s * ∑ c : Fin (r + 1), if c ≤ k₀ then
            (mVec c.castSucc - mVec c.succ) *
              expectOuter p q (fun G U ↦ ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₁ : I₁, ∑ p₂ : I₂,
                gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂ *
                  (‖x i₁‖ * ‖x p₁‖ * ⟪y p₂, y i₂⟫_ℝ))
          else 0) := by
  have hprod : ∀ i₁ i₂ p₁ p₂, (∑ j : Fin m,
      (‖x i₁‖ * (y i₂).ofLp j) * (‖x p₁‖ * (y p₂).ofLp j)) =
      ‖x i₁‖ * ‖x p₁‖ * ⟪y p₂, y i₂⟫_ℝ := fun i₁ i₂ p₁ p₂ ↦ by
    rw [inner_eq_sum_ofLp (y p₂) (y i₂), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmain := assemble_coordinate_sum x y p q mVec β s t (k₀.1 + 1) (Real.sqrt (1 - t))
    (p k₀.castSucc - p k₀.succ) (Real.sqrt_pos.mpr (sub_pos.mpr ht)).ne'
    (termTk1 x y p q mVec β s t k₀) (fun j i₁ i₂ ↦ ‖x i₁‖ * (y i₂).ofLp j)
    (fun i₁ i₂ ↦ ‖x i₁‖ ^ 2 * ‖y i₂‖ ^ 2) (fun i₁ i₂ p₂ ↦ ‖x i₁‖ ^ 2 * ⟪y p₂, y i₂⟫_ℝ)
    (fun i₁ i₂ p₁ p₂ ↦ ‖x i₁‖ * ‖x p₁‖ * ⟪y p₂, y i₂⟫_ℝ)
    (fun i₁ i₂ j ↦ by
      rw [termTk1_def, eval_level_ibp_entry x y p q mVec β s t hm0 hm_last hm_ne k₀
        (‖x i₁‖ * (y i₂).ofLp j) (p k₀.castSucc - p k₀.succ) (fun u ↦ u.2.1.ofLp j)
        (0, EuclideanSpace.single j (1 : ℝ), 0) i₁ i₂ (hasTailExpBound_levelU2 k₀ j)
        (integral_full_levelU2_mul_eq_deriv p q k₀ j (sub_nonneg.mpr hp))]
      simp only [bilinearProcess_update_u2])
    (fun i₁ i₂ ↦ by rw [hprod, real_inner_self_eq_norm_sq]; ring)
    (fun i₁ i₂ p₂ ↦ by rw [hprod]; ring) hprod
  rw [hmain]; congr 3; refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [show (c.1 < k₀.1 + 1) ↔ c ≤ k₀ from ⟨fun h ↦ Fin.le_def.mpr (by omega),
    fun h ↦ Nat.lt_succ_of_le (Fin.le_def.mp h)⟩]

/-- Single-level closed-form evaluation of the $T_{k_0 + 1, 2}$ expectation group. -/
theorem sum_termTk2_level_eq (hm0 : mVec 0 = 1) (hm_last : mVec (Fin.last (r + 1)) = 0)
    (hm_ne : ∀ j : Fin (r + 1), mVec j.castSucc ≠ 0)
    (k₀ : Fin (r + 1)) (hq : q k₀.succ ≤ q k₀.castSucc) (ht : t < 1) :
    (1 / Real.sqrt (1 - t)) * (∑ i₁ : I₁, ∑ i₂ : I₂, ∑ a : Fin n,
        termTk2 x y p q mVec β s t k₀ i₁ i₂ a) =
      β * (q k₀.castSucc - q k₀.succ) *
        (expectOuter p q (fun G U ↦ ∑ i₁ : I₁, ∑ i₂ : I₂,
            gamma01 x y p q mVec β s t G U i₁ i₂ * (‖x i₁‖ ^ 2 * ‖y i₂‖ ^ 2)) +
          (s - 1) * expectOuter p q (fun G U ↦ ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₂ : I₂,
            gamma02 x y p q mVec β s t G U i₁ i₂ p₂ * (‖x i₁‖ ^ 2 * (‖y i₂‖ * ‖y p₂‖))) -
          s * ∑ c : Fin (r + 1), if c ≤ k₀ then
            (mVec c.castSucc - mVec c.succ) *
              expectOuter p q (fun G U ↦ ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₁ : I₁, ∑ p₂ : I₂,
                gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂ *
                  (⟪x p₁, x i₁⟫_ℝ * (‖y i₂‖ * ‖y p₂‖)))
          else 0) := by
  have hprod : ∀ i₁ i₂ p₁ p₂, (∑ a : Fin n,
      (‖y i₂‖ * (x i₁).ofLp a) * (‖y p₂‖ * (x p₁).ofLp a)) =
      ⟪x p₁, x i₁⟫_ℝ * (‖y i₂‖ * ‖y p₂‖) := fun i₁ i₂ p₁ p₂ ↦ by
    rw [inner_eq_sum_ofLp (x p₁) (x i₁), Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmain := assemble_coordinate_sum x y p q mVec β s t (k₀.1 + 1) (Real.sqrt (1 - t))
    (q k₀.castSucc - q k₀.succ) (Real.sqrt_pos.mpr (sub_pos.mpr ht)).ne'
    (termTk2 x y p q mVec β s t k₀) (fun a i₁ i₂ ↦ ‖y i₂‖ * (x i₁).ofLp a)
    (fun i₁ i₂ ↦ ‖x i₁‖ ^ 2 * ‖y i₂‖ ^ 2) (fun i₁ i₂ p₂ ↦ ‖x i₁‖ ^ 2 * (‖y i₂‖ * ‖y p₂‖))
    (fun i₁ i₂ p₁ p₂ ↦ ⟪x p₁, x i₁⟫_ℝ * (‖y i₂‖ * ‖y p₂‖))
    (fun i₁ i₂ a ↦ by
      rw [termTk2_def, eval_level_ibp_entry x y p q mVec β s t hm0 hm_last hm_ne k₀
        (‖y i₂‖ * (x i₁).ofLp a) (q k₀.castSucc - q k₀.succ) (fun u ↦ u.2.2.ofLp a)
        (0, 0, EuclideanSpace.single a (1 : ℝ)) i₁ i₂ (hasTailExpBound_levelH k₀ a)
        (integral_full_levelH_mul_eq_deriv p q k₀ a (sub_nonneg.mpr hq))]
      simp only [bilinearProcess_update_h])
    (fun i₁ i₂ ↦ by rw [hprod, real_inner_self_eq_norm_sq]; ring)
    (fun i₁ i₂ p₂ ↦ by rw [hprod, real_inner_self_eq_norm_sq]) hprod
  rw [hmain]; congr 3; refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [show (c.1 < k₀.1 + 1) ↔ c ≤ k₀ from ⟨fun h ↦ Fin.le_def.mpr (by omega),
    fun h ↦ Nat.lt_succ_of_le (Fin.le_def.mp h)⟩]

/-- Single-level closed-form evaluation of the $T_{k_0 + 1, 3}$ expectation group. -/
theorem sum_termTk3_level_eq (hm0 : mVec 0 = 1) (hm_last : mVec (Fin.last (r + 1)) = 0)
    (hm_ne : ∀ j : Fin (r + 1), mVec j.castSucc ≠ 0)
    (k₀ : Fin (r + 1)) (hpq : p k₀.succ * q k₀.succ ≤ p k₀.castSucc * q k₀.castSucc)
    (ht : 0 < t) :
    (1 / Real.sqrt t) * (∑ i₁ : I₁, ∑ i₂ : I₂, termTk3 x y p q mVec β s t k₀ i₁ i₂) =
      β * (p k₀.castSucc * q k₀.castSucc - p k₀.succ * q k₀.succ) *
        (expectOuter p q (fun G U ↦ ∑ i₁ : I₁, ∑ i₂ : I₂,
            gamma01 x y p q mVec β s t G U i₁ i₂ * (‖x i₁‖ ^ 2 * ‖y i₂‖ ^ 2)) +
          (s - 1) * expectOuter p q (fun G U ↦ ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₂ : I₂,
            gamma02 x y p q mVec β s t G U i₁ i₂ p₂ * (‖x i₁‖ ^ 2 * (‖y i₂‖ * ‖y p₂‖))) -
          s * ∑ c : Fin (r + 1), if c ≤ k₀ then
            (mVec c.castSucc - mVec c.succ) *
              expectOuter p q (fun G U ↦ ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₁ : I₁, ∑ p₂ : I₂,
                gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂ *
                  ((‖x i₁‖ * ‖x p₁‖) * (‖y i₂‖ * ‖y p₂‖)))
          else 0) := by
  have hmain := assemble_coordinate_sum x y p q mVec β s t (k₀.1 + 1) (Real.sqrt t)
    (p k₀.castSucc * q k₀.castSucc - p k₀.succ * q k₀.succ) (Real.sqrt_pos.mpr ht).ne'
    (fun i₁ i₂ (_ : Unit) ↦ termTk3 x y p q mVec β s t k₀ i₁ i₂)
    (fun _ i₁ i₂ ↦ ‖x i₁‖ * ‖y i₂‖)
    (fun i₁ i₂ ↦ ‖x i₁‖ ^ 2 * ‖y i₂‖ ^ 2) (fun i₁ i₂ p₂ ↦ ‖x i₁‖ ^ 2 * (‖y i₂‖ * ‖y p₂‖))
    (fun i₁ i₂ p₁ p₂ ↦ (‖x i₁‖ * ‖x p₁‖) * (‖y i₂‖ * ‖y p₂‖))
    (fun i₁ i₂ _ ↦ by
      rw [termTk3_def, eval_level_ibp_entry x y p q mVec β s t hm0 hm_last hm_ne k₀
        (‖x i₁‖ * ‖y i₂‖) (p k₀.castSucc * q k₀.castSucc - p k₀.succ * q k₀.succ)
        (fun u ↦ u.1) ((1 : ℝ), 0, 0) i₁ i₂ (hasTailExpBound_levelFst k₀)
        (integral_full_levelFst_mul_eq_deriv p q k₀ (sub_nonneg.mpr hpq))]
      simp only [bilinearProcess_update_fst])
    (fun _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring) (fun _ _ _ _ ↦ by simp; ring)
  simp only [Fintype.univ_punit, Finset.sum_singleton] at hmain
  rw [hmain]; congr 3; refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [show (c.1 < k₀.1 + 1) ↔ c ≤ k₀ from ⟨fun h ↦ Fin.le_def.mpr (by omega),
    fun h ↦ Nat.lt_succ_of_le (Fin.le_def.mp h)⟩]

private lemma sum_ite_le_succ (k₀ : Fin r) (B : Fin (r + 1) → ℝ) :
    (∑ c : Fin (r + 1), if c ≤ k₀.succ then B c else 0) =
      (∑ c : Fin (r + 1), if c ≤ k₀.castSucc then B c else 0) + B k₀.succ := by
  have hsplit : ∀ c : Fin (r + 1), (if c ≤ k₀.succ then B c else 0) =
      (if c ≤ k₀.castSucc then B c else 0) + if c = k₀.succ then B k₀.succ else 0 := fun c ↦ by
    by_cases hEq : c = k₀.succ
    · subst hEq
      have hnot : ¬ k₀.succ ≤ k₀.castSucc := by simp [Fin.le_def]
      simp [hnot]
    · have hiff : c ≤ k₀.succ ↔ c ≤ k₀.castSucc := by
        have hne : c.1 ≠ k₀.1 + 1 := Fin.val_ne_of_ne hEq
        simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega
      simp [hEq, hiff]
  simp_rw [hsplit, Finset.sum_add_distrib, Fintype.sum_ite_eq']

private lemma succ_rec_of_level_eq (w : Fin (r + 2) → ℝ) (S B : Fin (r + 1) → ℝ) (A : ℝ)
    (k₀ : Fin r)
    (h₀ : S k₀.castSucc = β * (w k₀.castSucc.castSucc - w k₀.castSucc.succ) *
      (A - s * ∑ c : Fin (r + 1), if c ≤ k₀.castSucc then B c else 0))
    (h₁ : S k₀.succ = β * (w k₀.succ.castSucc - w k₀.succ.succ) *
      (A - s * ∑ c : Fin (r + 1), if c ≤ k₀.succ then B c else 0)) :
    (w k₀.castSucc.castSucc - w k₀.castSucc.succ) * S k₀.succ =
      (w k₀.succ.castSucc - w k₀.succ.succ) * S k₀.castSucc -
        (w k₀.castSucc.castSucc - w k₀.castSucc.succ) *
          (s * β * (w k₀.succ.castSucc - w k₀.succ.succ) * B k₀.succ) := by
  rw [h₀, h₁, sum_ite_le_succ]; ring

/-- Division-free recursive scaling identity relating level `k₀.succ` to level `k₀.castSucc` in the
$T_{k, 1, j}$ sequence. -/
theorem sum_termTk1_succ_rec (hm0 : mVec 0 = 1) (hm_last : mVec (Fin.last (r + 1)) = 0)
    (hm_ne : ∀ j : Fin (r + 1), mVec j.castSucc ≠ 0) (k₀ : Fin r)
    (hp₀ : p k₀.castSucc.succ ≤ p k₀.castSucc.castSucc)
    (hp₁ : p k₀.succ.succ ≤ p k₀.succ.castSucc) (ht : t < 1) :
    (p k₀.castSucc.castSucc - p k₀.castSucc.succ) *
        ((1 / Real.sqrt (1 - t)) * ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ j : Fin m,
          termTk1 x y p q mVec β s t k₀.succ i₁ i₂ j) =
      (p k₀.succ.castSucc - p k₀.succ.succ) *
        ((1 / Real.sqrt (1 - t)) * ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ j : Fin m,
          termTk1 x y p q mVec β s t k₀.castSucc i₁ i₂ j) -
        (p k₀.castSucc.castSucc - p k₀.castSucc.succ) *
          (s * β * (p k₀.succ.castSucc - p k₀.succ.succ) *
            (mVec k₀.succ.castSucc - mVec k₀.succ.succ) *
            expectOuter p q (fun G U ↦ ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₁ : I₁, ∑ p₂ : I₂,
              gammaPair x y p q mVec β s t k₀.succ G U i₁ p₁ i₂ p₂ *
                (‖x i₁‖ * ‖x p₁‖ * ⟪y p₂, y i₂⟫_ℝ))) := by
  simpa only [mul_assoc] using succ_rec_of_level_eq β s p
    (fun k ↦ (1 / Real.sqrt (1 - t)) * ∑ i₁, ∑ i₂, ∑ j, termTk1 x y p q mVec β s t k i₁ i₂ j) _ _
    k₀ (sum_termTk1_level_eq x y p q mVec β s t hm0 hm_last hm_ne k₀.castSucc hp₀ ht)
    (sum_termTk1_level_eq x y p q mVec β s t hm0 hm_last hm_ne k₀.succ hp₁ ht)

/-- Ratio recursive scaling identity for the $T_{k, 1, j}$ sequence when
`p k₀.castSucc.castSucc ≠ p k₀.castSucc.succ`. -/
theorem sum_termTk1_succ_div_eq (hm0 : mVec 0 = 1) (hm_last : mVec (Fin.last (r + 1)) = 0)
    (hm_ne : ∀ j : Fin (r + 1), mVec j.castSucc ≠ 0) (k₀ : Fin r)
    (hp₀ : p k₀.castSucc.succ ≤ p k₀.castSucc.castSucc)
    (hp₁ : p k₀.succ.succ ≤ p k₀.succ.castSucc)
    (hp_ne : p k₀.castSucc.castSucc ≠ p k₀.castSucc.succ) (ht : t < 1) :
    (1 / Real.sqrt (1 - t)) * (∑ i₁ : I₁, ∑ i₂ : I₂, ∑ j : Fin m,
        termTk1 x y p q mVec β s t k₀.succ i₁ i₂ j) =
      ((p k₀.succ.castSucc - p k₀.succ.succ) /
          (p k₀.castSucc.castSucc - p k₀.castSucc.succ)) *
        ((1 / Real.sqrt (1 - t)) * ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ j : Fin m,
          termTk1 x y p q mVec β s t k₀.castSucc i₁ i₂ j) -
        s * β * (p k₀.succ.castSucc - p k₀.succ.succ) *
          (mVec k₀.succ.castSucc - mVec k₀.succ.succ) *
          expectOuter p q (fun G U ↦ ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₁ : I₁, ∑ p₂ : I₂,
            gammaPair x y p q mVec β s t k₀.succ G U i₁ p₁ i₂ p₂ *
              (‖x i₁‖ * ‖x p₁‖ * ⟪y p₂, y i₂⟫_ℝ)) := by
  have hd : p k₀.castSucc.castSucc - p k₀.castSucc.succ ≠ 0 := sub_ne_zero.mpr hp_ne
  have hrec := sum_termTk1_succ_rec x y p q mVec β s t hm0 hm_last hm_ne k₀ hp₀ hp₁ ht
  apply mul_left_cancel₀ hd
  rw [hrec]; field_simp [hd]

/-- Division-free recursive scaling identity relating level `k₀.succ` to level `k₀.castSucc` in the
$T_{k, 2}$ sequence. -/
theorem sum_termTk2_succ_rec (hm0 : mVec 0 = 1) (hm_last : mVec (Fin.last (r + 1)) = 0)
    (hm_ne : ∀ j : Fin (r + 1), mVec j.castSucc ≠ 0) (k₀ : Fin r)
    (hq₀ : q k₀.castSucc.succ ≤ q k₀.castSucc.castSucc)
    (hq₁ : q k₀.succ.succ ≤ q k₀.succ.castSucc) (ht : t < 1) :
    (q k₀.castSucc.castSucc - q k₀.castSucc.succ) *
        ((1 / Real.sqrt (1 - t)) * ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ a : Fin n,
          termTk2 x y p q mVec β s t k₀.succ i₁ i₂ a) =
      (q k₀.succ.castSucc - q k₀.succ.succ) *
        ((1 / Real.sqrt (1 - t)) * ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ a : Fin n,
          termTk2 x y p q mVec β s t k₀.castSucc i₁ i₂ a) -
        (q k₀.castSucc.castSucc - q k₀.castSucc.succ) *
          (s * β * (q k₀.succ.castSucc - q k₀.succ.succ) *
            (mVec k₀.succ.castSucc - mVec k₀.succ.succ) *
            expectOuter p q (fun G U ↦ ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₁ : I₁, ∑ p₂ : I₂,
              gammaPair x y p q mVec β s t k₀.succ G U i₁ p₁ i₂ p₂ *
                (⟪x p₁, x i₁⟫_ℝ * (‖y i₂‖ * ‖y p₂‖)))) := by
  simpa only [mul_assoc] using succ_rec_of_level_eq β s q
    (fun k ↦ (1 / Real.sqrt (1 - t)) * ∑ i₁, ∑ i₂, ∑ a, termTk2 x y p q mVec β s t k i₁ i₂ a) _ _
    k₀ (sum_termTk2_level_eq x y p q mVec β s t hm0 hm_last hm_ne k₀.castSucc hq₀ ht)
    (sum_termTk2_level_eq x y p q mVec β s t hm0 hm_last hm_ne k₀.succ hq₁ ht)

/-- Ratio recursive scaling identity for the $T_{k, 2}$ sequence when
`q k₀.castSucc.castSucc ≠ q k₀.castSucc.succ`. -/
theorem sum_termTk2_succ_div_eq (hm0 : mVec 0 = 1) (hm_last : mVec (Fin.last (r + 1)) = 0)
    (hm_ne : ∀ j : Fin (r + 1), mVec j.castSucc ≠ 0) (k₀ : Fin r)
    (hq₀ : q k₀.castSucc.succ ≤ q k₀.castSucc.castSucc)
    (hq₁ : q k₀.succ.succ ≤ q k₀.succ.castSucc)
    (hq_ne : q k₀.castSucc.castSucc ≠ q k₀.castSucc.succ) (ht : t < 1) :
    (1 / Real.sqrt (1 - t)) * (∑ i₁ : I₁, ∑ i₂ : I₂, ∑ a : Fin n,
        termTk2 x y p q mVec β s t k₀.succ i₁ i₂ a) =
      ((q k₀.succ.castSucc - q k₀.succ.succ) /
          (q k₀.castSucc.castSucc - q k₀.castSucc.succ)) *
        ((1 / Real.sqrt (1 - t)) * ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ a : Fin n,
          termTk2 x y p q mVec β s t k₀.castSucc i₁ i₂ a) -
        s * β * (q k₀.succ.castSucc - q k₀.succ.succ) *
          (mVec k₀.succ.castSucc - mVec k₀.succ.succ) *
          expectOuter p q (fun G U ↦ ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₁ : I₁, ∑ p₂ : I₂,
            gammaPair x y p q mVec β s t k₀.succ G U i₁ p₁ i₂ p₂ *
              (⟪x p₁, x i₁⟫_ℝ * (‖y i₂‖ * ‖y p₂‖))) := by
  have hd : q k₀.castSucc.castSucc - q k₀.castSucc.succ ≠ 0 := sub_ne_zero.mpr hq_ne
  have hrec := sum_termTk2_succ_rec x y p q mVec β s t hm0 hm_last hm_ne k₀ hq₀ hq₁ ht
  apply mul_left_cancel₀ hd
  rw [hrec]; field_simp [hd]

/-- Division-free recursive scaling identity relating level `k₀.succ` to level `k₀.castSucc` in the
$T_{k, 3}$ sequence. -/
theorem sum_termTk3_succ_rec (hm0 : mVec 0 = 1) (hm_last : mVec (Fin.last (r + 1)) = 0)
    (hm_ne : ∀ j : Fin (r + 1), mVec j.castSucc ≠ 0) (k₀ : Fin r)
    (hpq₀ : p k₀.castSucc.succ * q k₀.castSucc.succ ≤
      p k₀.castSucc.castSucc * q k₀.castSucc.castSucc)
    (hpq₁ : p k₀.succ.succ * q k₀.succ.succ ≤ p k₀.succ.castSucc * q k₀.succ.castSucc)
    (ht : 0 < t) :
    (p k₀.castSucc.castSucc * q k₀.castSucc.castSucc -
          p k₀.castSucc.succ * q k₀.castSucc.succ) *
        ((1 / Real.sqrt t) * ∑ i₁ : I₁, ∑ i₂ : I₂,
          termTk3 x y p q mVec β s t k₀.succ i₁ i₂) =
      (p k₀.succ.castSucc * q k₀.succ.castSucc - p k₀.succ.succ * q k₀.succ.succ) *
        ((1 / Real.sqrt t) * ∑ i₁ : I₁, ∑ i₂ : I₂,
          termTk3 x y p q mVec β s t k₀.castSucc i₁ i₂) -
        (p k₀.castSucc.castSucc * q k₀.castSucc.castSucc -
            p k₀.castSucc.succ * q k₀.castSucc.succ) *
          (s * β * (p k₀.succ.castSucc * q k₀.succ.castSucc -
              p k₀.succ.succ * q k₀.succ.succ) *
            (mVec k₀.succ.castSucc - mVec k₀.succ.succ) *
            expectOuter p q (fun G U ↦ ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₁ : I₁, ∑ p₂ : I₂,
              gammaPair x y p q mVec β s t k₀.succ G U i₁ p₁ i₂ p₂ *
                ((‖x i₁‖ * ‖x p₁‖) * (‖y i₂‖ * ‖y p₂‖)))) := by
  simpa only [mul_assoc] using succ_rec_of_level_eq β s (fun i ↦ p i * q i)
    (fun k ↦ (1 / Real.sqrt t) * ∑ i₁, ∑ i₂, termTk3 x y p q mVec β s t k i₁ i₂) _ _ k₀
    (sum_termTk3_level_eq x y p q mVec β s t hm0 hm_last hm_ne k₀.castSucc hpq₀ ht)
    (sum_termTk3_level_eq x y p q mVec β s t hm0 hm_last hm_ne k₀.succ hpq₁ ht)

/-- Ratio recursive scaling identity for the $T_{k, 3}$ sequence when
`p k₀.castSucc.castSucc * q k₀.castSucc.castSucc ≠ p k₀.castSucc.succ * q k₀.castSucc.succ`. -/
theorem sum_termTk3_succ_div_eq (hm0 : mVec 0 = 1) (hm_last : mVec (Fin.last (r + 1)) = 0)
    (hm_ne : ∀ j : Fin (r + 1), mVec j.castSucc ≠ 0) (k₀ : Fin r)
    (hpq₀ : p k₀.castSucc.succ * q k₀.castSucc.succ ≤
      p k₀.castSucc.castSucc * q k₀.castSucc.castSucc)
    (hpq₁ : p k₀.succ.succ * q k₀.succ.succ ≤ p k₀.succ.castSucc * q k₀.succ.castSucc)
    (hpq_ne : p k₀.castSucc.castSucc * q k₀.castSucc.castSucc ≠
      p k₀.castSucc.succ * q k₀.castSucc.succ)
    (ht : 0 < t) :
    (1 / Real.sqrt t) * (∑ i₁ : I₁, ∑ i₂ : I₂, termTk3 x y p q mVec β s t k₀.succ i₁ i₂) =
      ((p k₀.succ.castSucc * q k₀.succ.castSucc - p k₀.succ.succ * q k₀.succ.succ) /
          (p k₀.castSucc.castSucc * q k₀.castSucc.castSucc -
            p k₀.castSucc.succ * q k₀.castSucc.succ)) *
        ((1 / Real.sqrt t) * ∑ i₁ : I₁, ∑ i₂ : I₂,
          termTk3 x y p q mVec β s t k₀.castSucc i₁ i₂) -
        s * β * (p k₀.succ.castSucc * q k₀.succ.castSucc - p k₀.succ.succ * q k₀.succ.succ) *
          (mVec k₀.succ.castSucc - mVec k₀.succ.succ) *
          expectOuter p q (fun G U ↦ ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₁ : I₁, ∑ p₂ : I₂,
            gammaPair x y p q mVec β s t k₀.succ G U i₁ p₁ i₂ p₂ *
              ((‖x i₁‖ * ‖x p₁‖) * (‖y i₂‖ * ‖y p₂‖))) := by
  have hd := sub_ne_zero.mpr hpq_ne
  have hrec := sum_termTk3_succ_rec x y p q mVec β s t hm0 hm_last hm_ne k₀ hpq₀ hpq₁ ht
  apply mul_left_cancel₀ hd
  rw [hrec]; field_simp [hd]

private lemma sum_sub_fin : ∀ {m' : ℕ} (w : Fin (m' + 1) → ℝ),
    (∑ k : Fin m', (w k.castSucc - w k.succ)) = w 0 - w (Fin.last m')
  | 0, w => by simp
  | m' + 1, w => by
    rw [Fin.sum_univ_castSucc]
    have hcs (k : Fin m') : k.castSucc.succ = k.succ.castSucc := rfl
    simp_rw [hcs]
    have ih := sum_sub_fin (fun i : Fin (m' + 1) ↦ w i.castSucc)
    rw [ih]
    have hzero : (0 : Fin (m' + 1)).castSucc = (0 : Fin (m' + 2)) := rfl
    have hlast : (Fin.last m').succ = Fin.last (m' + 1) := rfl
    rw [hzero, hlast]; ring

private lemma sum_ite_ge_sub_fin : ∀ {m' : ℕ} (w : Fin (m' + 1) → ℝ) (c : Fin m'),
    (∑ k : Fin m', if c ≤ k then w k.castSucc - w k.succ else 0) =
      w c.castSucc - w (Fin.last m')
  | 0, _, c => Fin.elim0 c
  | m' + 1, w, c => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.le_last, ↓reduceIte]
    refine Fin.lastCases ?_ (fun c' ↦ ?_) c
    · have h0 : (∑ k : Fin m',
          if Fin.last m' ≤ k.castSucc then w k.castSucc.castSucc - w k.castSucc.succ else 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [Fin.le_def, Nat.not_le.mpr k.2]
      rw [h0, zero_add]; rfl
    · have hcs (k : Fin m') : k.castSucc.succ = k.succ.castSucc := rfl
      simp_rw [hcs]
      have hc' : (∑ k : Fin m',
          if c'.castSucc ≤ k.castSucc then w k.castSucc.castSucc - w k.succ.castSucc else 0) =
          w c'.castSucc.castSucc - w (Fin.last m').castSucc := by
        simpa only [Fin.castSucc_le_castSucc_iff] using
          sum_ite_ge_sub_fin (fun i : Fin (m' + 1) ↦ w i.castSucc) c'
      rw [hc']
      have hlast : (Fin.last m').succ = Fin.last (m' + 1) := rfl
      rw [hlast]; ring

private lemma sum_all_levels_of_level_eq (w : Fin (r + 2) → ℝ) (hw_last : w (Fin.last (r + 1)) = 0)
    (S B : Fin (r + 1) → ℝ) (A : ℝ)
    (hS : ∀ k₀ : Fin (r + 1), S k₀ = β * (w k₀.castSucc - w k₀.succ) *
      (A - s * ∑ c : Fin (r + 1), if c ≤ k₀ then B c else 0)) :
    (∑ k₀ : Fin (r + 1), S k₀) =
      β * (w 0 * A - s * ∑ c : Fin (r + 1), w c.castSucc * B c) := by
  simp_rw [hS]
  have h1 : (∑ k₀ : Fin (r + 1), β * (w k₀.castSucc - w k₀.succ) *
      (A - s * ∑ c : Fin (r + 1), if c ≤ k₀ then B c else 0)) =
      β * ((∑ k₀ : Fin (r + 1), (w k₀.castSucc - w k₀.succ)) * A -
        s * ∑ k₀ : Fin (r + 1), ∑ c : Fin (r + 1),
          (if c ≤ k₀ then w k₀.castSucc - w k₀.succ else 0) * B c) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
    have hinner : (w k₀.castSucc - w k₀.succ) * (∑ c : Fin (r + 1), if c ≤ k₀ then B c else 0) =
        ∑ c : Fin (r + 1), (if c ≤ k₀ then w k₀.castSucc - w k₀.succ else 0) * B c := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      split_ifs <;> ring
    calc β * (w k₀.castSucc - w k₀.succ) * (A - s * ∑ c, if c ≤ k₀ then B c else 0)
        = β * ((w k₀.castSucc - w k₀.succ) * A -
            s * ((w k₀.castSucc - w k₀.succ) * ∑ c, if c ≤ k₀ then B c else 0)) := by ring
      _ = β * ((w k₀.castSucc - w k₀.succ) * A -
            s * ∑ c, (if c ≤ k₀ then w k₀.castSucc - w k₀.succ else 0) * B c) := by
            rw [hinner]
  rw [h1, sum_sub_fin w, hw_last, sub_zero, Finset.sum_comm]
  congr 2; congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.sum_mul, sum_ite_ge_sub_fin w c, hw_last, sub_zero]

/-- Summation by parts of the $T_{k, 1, j}$ expectation group across all $r + 1$ levels. -/
theorem sum_all_termTk1_eq (hm0 : mVec 0 = 1) (hm_last : mVec (Fin.last (r + 1)) = 0)
    (hm_ne : ∀ j : Fin (r + 1), mVec j.castSucc ≠ 0)
    (hp_anti : Antitone p) (hp_last : p (Fin.last (r + 1)) = 0) (ht : t < 1) :
    (∑ k₀ : Fin (r + 1), (1 / Real.sqrt (1 - t)) *
        ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ j : Fin m, termTk1 x y p q mVec β s t k₀ i₁ i₂ j) =
      β * (p 0 * (expectOuter p q (fun G U ↦ ∑ i₁ : I₁, ∑ i₂ : I₂,
              gamma01 x y p q mVec β s t G U i₁ i₂ * (‖x i₁‖ ^ 2 * ‖y i₂‖ ^ 2)) +
            (s - 1) * expectOuter p q (fun G U ↦ ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₂ : I₂,
              gamma02 x y p q mVec β s t G U i₁ i₂ p₂ * (‖x i₁‖ ^ 2 * ⟪y p₂, y i₂⟫_ℝ))) -
          s * ∑ c : Fin (r + 1), p c.castSucc * (mVec c.castSucc - mVec c.succ) *
            expectOuter p q (fun G U ↦ ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₁ : I₁, ∑ p₂ : I₂,
              gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂ *
                (‖x i₁‖ * ‖x p₁‖ * ⟪y p₂, y i₂⟫_ℝ))) := by
  simpa only [mul_assoc] using sum_all_levels_of_level_eq β s p hp_last
    (fun k₀ ↦ (1 / Real.sqrt (1 - t)) * ∑ i₁, ∑ i₂, ∑ j, termTk1 x y p q mVec β s t k₀ i₁ i₂ j)
    _ _ fun k₀ ↦ sum_termTk1_level_eq x y p q mVec β s t hm0 hm_last hm_ne k₀
      (hp_anti (Fin.castSucc_le_succ k₀)) ht

/-- Summation by parts of the $T_{k, 2}$ expectation group across all $r + 1$ levels. -/
theorem sum_all_termTk2_eq (hm0 : mVec 0 = 1) (hm_last : mVec (Fin.last (r + 1)) = 0)
    (hm_ne : ∀ j : Fin (r + 1), mVec j.castSucc ≠ 0)
    (hq_anti : Antitone q) (hq_last : q (Fin.last (r + 1)) = 0) (ht : t < 1) :
    (∑ k₀ : Fin (r + 1), (1 / Real.sqrt (1 - t)) *
        ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ a : Fin n, termTk2 x y p q mVec β s t k₀ i₁ i₂ a) =
      β * (q 0 * (expectOuter p q (fun G U ↦ ∑ i₁ : I₁, ∑ i₂ : I₂,
              gamma01 x y p q mVec β s t G U i₁ i₂ * (‖x i₁‖ ^ 2 * ‖y i₂‖ ^ 2)) +
            (s - 1) * expectOuter p q (fun G U ↦ ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₂ : I₂,
              gamma02 x y p q mVec β s t G U i₁ i₂ p₂ * (‖x i₁‖ ^ 2 * (‖y i₂‖ * ‖y p₂‖)))) -
          s * ∑ c : Fin (r + 1), q c.castSucc * (mVec c.castSucc - mVec c.succ) *
            expectOuter p q (fun G U ↦ ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₁ : I₁, ∑ p₂ : I₂,
              gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂ *
                (⟪x p₁, x i₁⟫_ℝ * (‖y i₂‖ * ‖y p₂‖)))) := by
  simpa only [mul_assoc] using sum_all_levels_of_level_eq β s q hq_last
    (fun k₀ ↦ (1 / Real.sqrt (1 - t)) * ∑ i₁, ∑ i₂, ∑ a, termTk2 x y p q mVec β s t k₀ i₁ i₂ a)
    _ _ fun k₀ ↦ sum_termTk2_level_eq x y p q mVec β s t hm0 hm_last hm_ne k₀
      (hq_anti (Fin.castSucc_le_succ k₀)) ht

/-- Summation by parts of the $T_{k, 3}$ expectation group across all $r + 1$ levels. -/
theorem sum_all_termTk3_eq (hm0 : mVec 0 = 1) (hm_last : mVec (Fin.last (r + 1)) = 0)
    (hm_ne : ∀ j : Fin (r + 1), mVec j.castSucc ≠ 0)
    (hp_anti : Antitone p) (hp_last : p (Fin.last (r + 1)) = 0)
    (hq_anti : Antitone q) (hq_last : q (Fin.last (r + 1)) = 0) (ht : 0 < t) :
    (∑ k₀ : Fin (r + 1), (1 / Real.sqrt t) *
        ∑ i₁ : I₁, ∑ i₂ : I₂, termTk3 x y p q mVec β s t k₀ i₁ i₂) =
      β * ((p 0 * q 0) * (expectOuter p q (fun G U ↦ ∑ i₁ : I₁, ∑ i₂ : I₂,
              gamma01 x y p q mVec β s t G U i₁ i₂ * (‖x i₁‖ ^ 2 * ‖y i₂‖ ^ 2)) +
            (s - 1) * expectOuter p q (fun G U ↦ ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₂ : I₂,
              gamma02 x y p q mVec β s t G U i₁ i₂ p₂ * (‖x i₁‖ ^ 2 * (‖y i₂‖ * ‖y p₂‖)))) -
          s * ∑ c : Fin (r + 1), (p c.castSucc * q c.castSucc) * (mVec c.castSucc - mVec c.succ) *
            expectOuter p q (fun G U ↦ ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₁ : I₁, ∑ p₂ : I₂,
              gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂ *
                ((‖x i₁‖ * ‖x p₁‖) * (‖y i₂‖ * ‖y p₂‖)))) := by
  have hpq (k₀ : Fin (r + 1)) : p k₀.succ * q k₀.succ ≤ p k₀.castSucc * q k₀.castSucc :=
    mul_le_mul (hp_anti (Fin.castSucc_le_succ k₀)) (hq_anti (Fin.castSucc_le_succ k₀))
      (hq_last ▸ hq_anti (Fin.le_last k₀.succ)) (hp_last ▸ hp_anti (Fin.le_last k₀.castSucc))
  simpa only [mul_assoc] using sum_all_levels_of_level_eq β s (fun i ↦ p i * q i)
    (by simp [hp_last])
    (fun k₀ ↦ (1 / Real.sqrt t) * ∑ i₁, ∑ i₂, termTk3 x y p q mVec β s t k₀ i₁ i₂) _ _
    fun k₀ ↦ sum_termTk3_level_eq x y p q mVec β s t hm0 hm_last hm_ne k₀ (hpq k₀) ht

/-- Assembly of the coupling-matrix and levelwise expectation groups into `phiTerm`, `phi01Term`,
and `phi02Term` on `t ∈ Set.Ioo 0 1`. -/
theorem sum_termTG_sub_termTk_eq_phi (hm0 : mVec 0 = 1) (hm_last : mVec (Fin.last (r + 1)) = 0)
    (hm_ne : ∀ j : Fin (r + 1), mVec j.castSucc ≠ 0)
    (hp_anti : Antitone p) (hp_last : p (Fin.last (r + 1)) = 0)
    (hq_anti : Antitone q) (hq_last : q (Fin.last (r + 1)) = 0) (ht : t ∈ Set.Ioo 0 1) :
    (∑ i₁ : I₁, ∑ i₂ : I₂,
        ((1 / Real.sqrt t) * (∑ j : Fin m, ∑ a : Fin n, termTGEntry x y p q mVec β s t i₁ i₂ j a) -
          ∑ c : Fin (r + 1),
            ((1 / Real.sqrt (1 - t)) * (∑ j : Fin m, termTk1 x y p q mVec β s t c i₁ i₂ j) +
              (1 / Real.sqrt (1 - t)) * (∑ a : Fin n, termTk2 x y p q mVec β s t c i₁ i₂ a) -
              (1 / Real.sqrt t) * termTk3 x y p q mVec β s t c i₁ i₂))) =
      β * ((∑ c : Fin (r + 1), phiTerm x y p q mVec β s t c) +
        phi01Term x y p q mVec β s t + phi02Term x y p q mVec β s t) := by
  have hswap : (∑ i₁ : I₁, ∑ i₂ : I₂,
        ((1 / Real.sqrt t) * (∑ j : Fin m, ∑ a : Fin n, termTGEntry x y p q mVec β s t i₁ i₂ j a) -
          ∑ c : Fin (r + 1),
            ((1 / Real.sqrt (1 - t)) * (∑ j : Fin m, termTk1 x y p q mVec β s t c i₁ i₂ j) +
              (1 / Real.sqrt (1 - t)) * (∑ a : Fin n, termTk2 x y p q mVec β s t c i₁ i₂ a) -
              (1 / Real.sqrt t) * termTk3 x y p q mVec β s t c i₁ i₂))) =
      (1 / Real.sqrt t) * (∑ i₁, ∑ i₂, ∑ j, ∑ a, termTGEntry x y p q mVec β s t i₁ i₂ j a) -
        (∑ c, (1 / Real.sqrt (1 - t)) * ∑ i₁, ∑ i₂, ∑ j, termTk1 x y p q mVec β s t c i₁ i₂ j) -
        (∑ c, (1 / Real.sqrt (1 - t)) * ∑ i₁, ∑ i₂, ∑ a, termTk2 x y p q mVec β s t c i₁ i₂ a) +
        (∑ c, (1 / Real.sqrt t) * ∑ i₁, ∑ i₂, termTk3 x y p q mVec β s t c i₁ i₂) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (i₂ : I₂) (c : Fin (r + 1)) ↦ _)]
    simp only [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (i₁ : I₁) (c : Fin (r + 1)) ↦ _)]
    ring
  rw [hswap, sum_termTGEntry_eq x y p q mVec β s t hm0 hm_last hm_ne ht.1,
    sum_all_termTk1_eq x y p q mVec β s t hm0 hm_last hm_ne hp_anti hp_last ht.2,
    sum_all_termTk2_eq x y p q mVec β s t hm0 hm_last hm_ne hq_anti hq_last ht.2,
    sum_all_termTk3_eq x y p q mVec β s t hm0 hm_last hm_ne hp_anti hp_last hq_anti hq_last ht.1,
    phi01Term_def, phi02Term_def]
  simp_rw [phiTerm_def, ← sum_gamma02_mul_eq, ← sum_gammaPair_mul_eq]
  have h02 : (1 - p 0) * (∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₂ : I₂,
        (‖x i₁‖ ^ 2 * ⟪y p₂, y i₂⟫_ℝ) *
          expectOuter p q (fun G U ↦ gamma02 x y p q mVec β s t G U i₁ i₂ p₂)) -
      (q 0 - p 0 * q 0) * (∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₂ : I₂,
        (‖x i₁‖ ^ 2 * (‖y i₂‖ * ‖y p₂‖)) *
          expectOuter p q (fun G U ↦ gamma02 x y p q mVec β s t G U i₁ i₂ p₂)) =
      -(1 - p 0) * ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₂ : I₂,
        (‖x i₁‖ ^ 2 * (q 0 * ‖y i₂‖ * ‖y p₂‖ - ⟪y p₂, y i₂⟫_ℝ)) *
          expectOuter p q (fun G U ↦ gamma02 x y p q mVec β s t G U i₁ i₂ p₂) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum_pair : (∑ c : Fin (r + 1), -s * (mVec c.castSucc - mVec c.succ) *
        ∑ i₁, ∑ i₂, ∑ p₁, ∑ p₂,
          ((p c.castSucc * ‖x i₁‖ * ‖x p₁‖ - ⟪x p₁, x i₁⟫_ℝ) *
            (q c.castSucc * ‖y i₂‖ * ‖y p₂‖ - ⟪y p₂, y i₂⟫_ℝ)) *
            expectOuter p q (fun G U ↦ gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂)) =
      -s * ((∑ c : Fin (r + 1), (mVec c.castSucc - mVec c.succ) *
          ∑ i₁, ∑ i₂, ∑ p₁, ∑ p₂,
            (⟪x p₁, x i₁⟫_ℝ * ⟪y p₂, y i₂⟫_ℝ) *
              expectOuter p q (fun G U ↦ gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂)) -
        (∑ c : Fin (r + 1), p c.castSucc * (mVec c.castSucc - mVec c.succ) *
          ∑ i₁, ∑ i₂, ∑ p₁, ∑ p₂,
            (‖x i₁‖ * ‖x p₁‖ * ⟪y p₂, y i₂⟫_ℝ) *
              expectOuter p q (fun G U ↦ gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂)) -
        (∑ c : Fin (r + 1), q c.castSucc * (mVec c.castSucc - mVec c.succ) *
          ∑ i₁, ∑ i₂, ∑ p₁, ∑ p₂,
            (⟪x p₁, x i₁⟫_ℝ * (‖y i₂‖ * ‖y p₂‖)) *
              expectOuter p q (fun G U ↦ gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂)) +
        (∑ c : Fin (r + 1), (p c.castSucc * q c.castSucc) * (mVec c.castSucc - mVec c.succ) *
          ∑ i₁, ∑ i₂, ∑ p₁, ∑ p₂,
            ((‖x i₁‖ * ‖x p₁‖) * (‖y i₂‖ * ‖y p₂‖)) *
              expectOuter p q (fun G U ↦ gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_pair]
  linarith [congrArg (β * (s - 1) * ·) h02]

end GroupEvaluationsAndScaling

end Papers.arxiv_2311_18092
