module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhanbo Feng, Yuanjie Wang, Jie Li, Fan
   Yang, Jiong Lou, Tiebin Mi, Robert. C. Qiu, Zhenyu Liao, "Robust and Communication-Efficient
   Federated Domain Adaptation via Random Features", arXiv:2311.04686,
   https://arxiv.org/abs/2311.04686. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04686.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2311_04686.CounterexampleCoro1Moments
import Papers.arxiv_2311_04686.CounterexampleHelpers
import Papers.arxiv_2311_04686.LinearAlgebra
import Papers.arxiv_2311_04686.PerformanceGuarantee
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Counterexample to Literal Corollary 1 (`arXiv:2311.04686`)

This module proves `coro_rf_tca_concentration_literal_false`, refuting the literal statement of
Corollary 1 (`coro:RF_TCA_concentration`, `main.tex:1695`) on genuine pairwise-distinct 2D datasets
with strictly positive definite Gaussian kernels and balanced source/target splits.

Because Corollary 1 omits the regularization conditioning ratio `κ = ‖ℓ‖₂² ‖K‖₂ / γ`, for any
purported universal constant `C > 0` one can combine four points on the `x₁`-axis with a centered
`2^k`-point Thue–Morse configuration on the `x₂`-axis so that `intrinsicDim K ≤ 2`, `N = O(C k)`,
the true kernel carries a dominant high-order `x₂`-oscillation in `ℓᵀ K ℓ`, and yet the `N`
random Gaussian draws miss that oscillation with probability at least `9 / 10`, driving the
expected relative spectral error strictly above `1 / 20`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2311_04686

section CounterexampleFamily

private def coro1X (k : ℕ) (δ₁ δ₂ : ℝ) : Matrix (Fin 2) (Fin (2 ^ k + 4)) ℝ :=
  Matrix.of fun d i ↦
    if (i : ℕ) < 4 then
      if d = 0 then
        if (i : ℕ) = 0 then -δ₁
        else if (i : ℕ) = 1 then δ₁
        else if (i : ℕ) = 2 then -(2 * δ₁)
        else 2 * δ₁
      else 0
    else
      if d = 0 then 0
      else (2 * (((i : ℕ) - 4 : ℕ) : ℝ) + 1 - (2 ^ k : ℝ)) * δ₂

private def coro1IsSource (k : ℕ) : Fin (2 ^ k + 4) → Bool := fun i ↦
  if h : (i : ℕ) < 4 then decide ((i : ℕ) < 2)
  else tmSign k ⟨(i : ℕ) - 4, by have := i.isLt; omega⟩

private lemma coro1_counts (m : ℕ) :
    let k := 2 * m + 1
    sourceCount (coro1IsSource k) = 2 ^ (2 * m) + 2 ∧
      targetCount (coro1IsSource k) = 2 ^ (2 * m) + 2 := by
  dsimp only
  set k := 2 * m + 1
  have h2k : 2 ^ k = 2 * 2 ^ (2 * m) := by rw [show k = 2 * m + 1 from rfl, pow_succ]; ring
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hS : sourceCount (coro1IsSource k) = 2 ^ (2 * m) + 2 := by
    rw [sourceCount_eq_card]
    let S := Finset.univ.filter fun i : Fin (2 ^ k + 4) ↦ coro1IsSource k i = true
    let SA := S.filter fun i : Fin (2 ^ k + 4) ↦ (i : ℕ) < 4
    let SB := S.filter fun i : Fin (2 ^ k + 4) ↦ ¬((i : ℕ) < 4)
    have hsplit : S.card = SA.card + SB.card :=
      (Finset.card_filter_add_card_filter_not (s := S)
        (p := fun i : Fin (2 ^ k + 4) ↦ (i : ℕ) < 4)).symm
    have hSA : SA.card = 2 := by
      have hset : SA = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext i
        simp only [SA, S, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        constructor
        · rintro ⟨h1, h2⟩
          simp only [coro1IsSource, h2, ↓reduceDIte, decide_eq_true_eq] at h1
          omega
        · rintro (h | h)
          · have hlt : (i : ℕ) < 4 := by omega
            have hlt2 : (i : ℕ) < 2 := by omega
            exact ⟨by simp [coro1IsSource, hlt, hlt2], hlt⟩
          · have hlt : (i : ℕ) < 4 := by omega
            have hlt2 : (i : ℕ) < 2 := by omega
            exact ⟨by simp [coro1IsSource, hlt, hlt2], hlt⟩
      rw [hset, Finset.card_pair]
      intro h; simp at h
    have hSB : SB.card = 2 ^ (2 * m) := by
      rw [← card_tmSign_true (2 * m)]
      refine Finset.card_bij
        (fun i hi ↦ ⟨(i : ℕ) - 4, by
          have := (Finset.mem_filter.mp hi).2
          have hi_lt : (i : ℕ) < 2 ^ k + 4 := i.isLt
          omega⟩)
        ?_ ?_ ?_
      · intro i hi
        have h1 := (Finset.mem_filter.mp hi).1
        have h2 := (Finset.mem_filter.mp hi).2
        have h1' : coro1IsSource k i = true := (Finset.mem_filter.mp h1).2
        simp only [coro1IsSource, h2, ↓reduceDIte] at h1'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact h1'
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        simp only [Fin.mk.injEq] at heq
        exact Fin.ext (by omega)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hj_lt : (j : ℕ) < 2 ^ k := by
          have := j.isLt
          have hpow : 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := by rw [pow_succ]; ring
          omega
        refine ⟨⟨(j : ℕ) + 4, by omega⟩, ?_, Fin.ext (by simp)⟩
        have hge : ¬((j : ℕ) + 4 < 4) := by omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hge⟩
        simp only [coro1IsSource, hge, ↓reduceDIte, Nat.add_sub_cancel]
        exact hj
    change S.card = 2 ^ (2 * m) + 2
    omega
  have hT : targetCount (coro1IsSource k) = 2 ^ (2 * m) + 2 := by
    have htot := sourceCount_add_targetCount (coro1IsSource k)
    omega
  exact ⟨hS, hT⟩

private lemma coro1X_distinct_and_posDef {k : ℕ} (hk : 1 ≤ k) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁)
    (hδ₂ : 0 < δ₂) :
    (∀ i j : Fin (2 ^ k + 4), i ≠ j →
      (fun d ↦ coro1X k δ₁ δ₂ d i) ≠ (fun d ↦ coro1X k δ₁ δ₂ d j)) ∧
    (gaussianKernelMatrix 1 (coro1X k δ₁ δ₂)).PosDef := by
  let v : Fin 2 → ℝ := ![1, 3 * δ₁ / δ₂]
  have hodd_abs : ∀ j : Fin (2 ^ k + 4), ¬((j : ℕ) < 4) →
      (1 : ℝ) ≤ |2 * (((j : ℕ) - 4 : ℕ) : ℝ) + 1 - (2 ^ k : ℝ)| := fun j _ ↦ by
    have hodd_z : (2 * (((j : ℕ) - 4 : ℕ) : ℤ) + 1 - (2 ^ k : ℤ)) ≠ 0 := by
      cases k with
      | zero => omega
      | succ k' =>
        have h2k : (2 ^ (k' + 1) : ℤ) % 2 = 0 := by rw [pow_succ]; omega
        omega
    have hcast : (2 * (((j : ℕ) - 4 : ℕ) : ℝ) + 1 - (2 ^ k : ℝ)) =
        ((2 * (((j : ℕ) - 4 : ℕ) : ℤ) + 1 - (2 ^ k : ℤ) : ℤ) : ℝ) := by push_cast; rfl
    rw [hcast, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hodd_z
  have hv_inj : Function.Injective
      (fun j : Fin (2 ^ k + 4) ↦ ∑ d : Fin 2, v d * coro1X k δ₁ δ₂ d j) := by
    intro i j hij
    simp only [Fin.sum_univ_two, v, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at hij
    by_cases hi : (i : ℕ) < 4 <;> by_cases hj : (j : ℕ) < 4
    · simp only [coro1X, Matrix.of_apply, hi, hj, ↓reduceIte, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one, mul_zero, add_zero] at hij
      have hi' : (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) = 2 ∨ (i : ℕ) = 3 := by omega
      have hj' : (j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) = 2 ∨ (j : ℕ) = 3 := by omega
      rcases hi' with h | h | h | h <;> rcases hj' with h' | h' | h' | h'
      all_goals simp only [h, h', ↓reduceIte, Nat.reduceEqDiff] at hij
      all_goals first | exact Fin.ext (by omega) | linarith
    · exfalso
      simp only [coro1X, Matrix.of_apply, hi, hj, ↓reduceIte, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one, mul_zero, add_zero, zero_add] at hij
      have hfac : 3 * δ₁ / δ₂ * ((2 * (((j : ℕ) - 4 : ℕ) : ℝ) + 1 - (2 ^ k : ℝ)) * δ₂) =
          3 * δ₁ * (2 * (((j : ℕ) - 4 : ℕ) : ℝ) + 1 - (2 ^ k : ℝ)) := by
        field_simp [hδ₂.ne']
      rw [hfac] at hij
      have hlhs_le : |if (i : ℕ) = 0 then -δ₁ else if (i : ℕ) = 1 then δ₁
          else if (i : ℕ) = 2 then -(2 * δ₁) else 2 * δ₁| ≤ 2 * δ₁ := by
        split_ifs <;> simp [abs_of_pos hδ₁] <;> linarith
      have hrhs_ge : 3 * δ₁ ≤ |3 * δ₁ * (2 * (((j : ℕ) - 4 : ℕ) : ℝ) + 1 - (2 ^ k : ℝ))| := by
        rw [abs_mul, abs_of_pos (by linarith)]
        nlinarith [hodd_abs j hj]
      rw [hij] at hlhs_le
      linarith
    · exfalso
      simp only [coro1X, Matrix.of_apply, hi, hj, ↓reduceIte, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one, mul_zero, add_zero, zero_add] at hij
      have hfac : 3 * δ₁ / δ₂ * ((2 * (((i : ℕ) - 4 : ℕ) : ℝ) + 1 - (2 ^ k : ℝ)) * δ₂) =
          3 * δ₁ * (2 * (((i : ℕ) - 4 : ℕ) : ℝ) + 1 - (2 ^ k : ℝ)) := by
        field_simp [hδ₂.ne']
      rw [hfac] at hij
      have hrhs_le : |if (j : ℕ) = 0 then -δ₁ else if (j : ℕ) = 1 then δ₁
          else if (j : ℕ) = 2 then -(2 * δ₁) else 2 * δ₁| ≤ 2 * δ₁ := by
        split_ifs <;> simp [abs_of_pos hδ₁] <;> linarith
      have hlhs_ge : 3 * δ₁ ≤ |3 * δ₁ * (2 * (((i : ℕ) - 4 : ℕ) : ℝ) + 1 - (2 ^ k : ℝ))| := by
        rw [abs_mul, abs_of_pos (by linarith)]
        nlinarith [hodd_abs i hi]
      rw [← hij] at hrhs_le
      linarith
    · simp only [coro1X, Matrix.of_apply, hi, hj, ↓reduceIte, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one, zero_add] at hij
      have hfac1 : 3 * δ₁ / δ₂ * ((2 * (((i : ℕ) - 4 : ℕ) : ℝ) + 1 - (2 ^ k : ℝ)) * δ₂) =
          3 * δ₁ * (2 * (((i : ℕ) - 4 : ℕ) : ℝ) + 1 - (2 ^ k : ℝ)) := by field_simp [hδ₂.ne']
      have hfac2 : 3 * δ₁ / δ₂ * ((2 * (((j : ℕ) - 4 : ℕ) : ℝ) + 1 - (2 ^ k : ℝ)) * δ₂) =
          3 * δ₁ * (2 * (((j : ℕ) - 4 : ℕ) : ℝ) + 1 - (2 ^ k : ℝ)) := by field_simp [hδ₂.ne']
      rw [hfac1, hfac2] at hij
      have hsub : (((i : ℕ) - 4 : ℕ) : ℝ) = (((j : ℕ) - 4 : ℕ) : ℝ) := by
        have h1 := mul_left_cancel₀ (by linarith : (3 * δ₁) ≠ 0) hij
        linarith
      have hnat : (i : ℕ) - 4 = (j : ℕ) - 4 := by exact_mod_cast hsub
      exact Fin.ext (by omega)
  refine ⟨fun i j hij hcol ↦ hij (hv_inj ?_),
    gaussianKernelMatrix_posDef_of_exists_sep one_ne_zero _ ⟨v, hv_inj⟩⟩
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [congrFun hcol d]

private lemma sum_fin_add_four (m : ℕ) (f : Fin (m + 4) → ℝ) :
    ∑ i : Fin (m + 4), f i =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ +
        ∑ j : Fin m, f ⟨(j : ℕ) + 4, by omega⟩ := by
  let S1 := Finset.univ.filter fun i : Fin (m + 4) ↦ (i : ℕ) < 4
  let S2 := Finset.univ.filter fun i : Fin (m + 4) ↦ ¬((i : ℕ) < 4)
  have hsplit : ∑ i : Fin (m + 4), f i = (∑ i ∈ S1, f i) + ∑ i ∈ S2, f i :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (m + 4) ↦ (i : ℕ) < 4) f).symm
  rw [hsplit]
  congr 1
  · have hS1 : S1 = {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} := by
      ext i
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hS1]
    simp [add_assoc]
  · refine Finset.sum_bij (fun i hi ↦ ⟨(i : ℕ) - 4, by
        have := (Finset.mem_filter.mp hi).2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      simp only [Fin.mk.injEq] at heq
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨(j : ℕ) + 4, by omega⟩, ?_, Fin.ext (by simp)⟩
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro i hi
      have h1 := (Finset.mem_filter.mp hi).2
      congr 1; exact Fin.ext (by dsimp only; omega)

private lemma coro1_atom_forms (m : ℕ) (δ₁ δ₂ : ℝ) (ω : Fin 2 → ℝ) :
    let k := 2 * m + 1
    let X := coro1X k δ₁ δ₂
    let ℓ := tcaLabelVec (coro1IsSource k)
    let u := onesVec (2 ^ k + 4)
    let nS : ℝ := ((2 ^ (2 * m) + 2 : ℕ) : ℝ)
    let c : Fin (2 ^ k + 4) → ℝ := fun i ↦ Real.cos (∑ d : Fin 2, ω d * X d i)
    u ⬝ᵥ (rffAtomMatrix ω X *ᵥ u) = (c ⬝ᵥ u) ^ 2 ∧
      u ⬝ᵥ (rffAtomMatrix ω X *ᵥ ℓ) = (c ⬝ᵥ u) * ((2 / nS) * cosDiff δ₁ (ω 0)) ∧
      ℓ ⬝ᵥ (rffAtomMatrix ω X *ᵥ ℓ) =
        ((2 / nS) * cosDiff δ₁ (ω 0)) ^ 2 + (nS⁻¹ * tmSinSum k (δ₂ * ω 1)) ^ 2 := by
  dsimp only
  set k := 2 * m + 1
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  set X := coro1X k δ₁ δ₂
  set ℓ := tcaLabelVec (coro1IsSource k)
  set u := onesVec (2 ^ k + 4)
  set nS : ℝ := ((2 ^ (2 * m) + 2 : ℕ) : ℝ)
  set c : Fin (2 ^ k + 4) → ℝ := fun i ↦ Real.cos (∑ d : Fin 2, ω d * X d i)
  set s : Fin (2 ^ k + 4) → ℝ := fun i ↦ Real.sin (∑ d : Fin 2, ω d * X d i)
  obtain ⟨hS, hT⟩ := coro1_counts m
  have hℓ_eq : ∀ i : Fin (2 ^ k + 4),
      ℓ i = nS⁻¹ * signVal (coro1IsSource k i) := fun i ↦ by
    dsimp only [ℓ, nS]
    rw [tcaLabelVec_apply, hS, hT]
    cases coro1IsSource k i <;> simp
  have hX0 : ∑ d : Fin 2, ω d * X d ⟨0, by omega⟩ = -(δ₁ * ω 0) := by
    simp [X, coro1X]; ring
  have hX1 : ∑ d : Fin 2, ω d * X d ⟨1, by omega⟩ = δ₁ * ω 0 := by
    simp [X, coro1X]; ring
  have hX2 : ∑ d : Fin 2, ω d * X d ⟨2, by omega⟩ = -(2 * δ₁ * ω 0) := by
    simp [X, coro1X]; ring
  have hX3 : ∑ d : Fin 2, ω d * X d ⟨3, by omega⟩ = 2 * δ₁ * ω 0 := by
    simp [X, coro1X]; ring
  have hXB : ∀ j : Fin (2 ^ k),
      ∑ d : Fin 2, ω d * X d ⟨(j : ℕ) + 4, by omega⟩ =
        (2 * (j : ℝ) + 1 - (2 ^ k : ℝ)) * (δ₂ * ω 1) := fun j ↦ by
    have hge : ¬((j : ℕ) + 4 < 4) := by omega
    simp only [Fin.sum_univ_two, X, coro1X, Matrix.of_apply, hge, ↓reduceIte, mul_zero,
      zero_add, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, Nat.add_sub_cancel]
    ring
  have hsu : s ⬝ᵥ u = 0 := by
    simp only [dotProduct, u, onesVec_apply, mul_one, s]
    rw [sum_fin_add_four, hX0, hX1, hX2, hX3]
    simp_rw [hXB]
    rw [sum_sin_centered_eq_zero, Real.sin_neg, Real.sin_neg]
    ring
  have hs0 : signVal (coro1IsSource k ⟨0, by omega⟩) = 1 := by simp [coro1IsSource]
  have hs1 : signVal (coro1IsSource k ⟨1, by omega⟩) = 1 := by simp [coro1IsSource]
  have hs2 : signVal (coro1IsSource k ⟨2, by omega⟩) = -1 := by simp [coro1IsSource]
  have hs3 : signVal (coro1IsSource k ⟨3, by omega⟩) = -1 := by simp [coro1IsSource]
  have hcℓ : c ⬝ᵥ ℓ = (2 / nS) * cosDiff δ₁ (ω 0) := by
    simp only [dotProduct, hℓ_eq, c]
    rw [sum_fin_add_four, hX0, hX1, hX2, hX3]
    have hB : ∑ j : Fin (2 ^ k),
        Real.cos (∑ d : Fin 2, ω d * X d ⟨(j : ℕ) + 4, by omega⟩) *
          (nS⁻¹ * signVal (coro1IsSource k ⟨(j : ℕ) + 4, by omega⟩)) = 0 := by
      have hterm : ∀ j : Fin (2 ^ k),
          Real.cos (∑ d : Fin 2, ω d * X d ⟨(j : ℕ) + 4, by omega⟩) *
            (nS⁻¹ * signVal (coro1IsSource k ⟨(j : ℕ) + 4, by omega⟩)) =
          nS⁻¹ * (signVal (tmSign k j) *
            Real.cos ((2 * (j : ℝ) + 1 - (2 ^ k : ℝ)) * (δ₂ * ω 1))) := fun j ↦ by
        have hge : ¬((j : ℕ) + 4 < 4) := by omega
        rw [hXB j]
        simp only [coro1IsSource, hge, ↓reduceDIte, Nat.add_sub_cancel]
        ring
      simp_rw [hterm, ← Finset.mul_sum, ← tmCosSum_eq_sum]
      rw [((tm_trig_prod k _).2 ⟨m, rfl⟩).1, mul_zero]
    rw [hs0, hs1, hs2, hs3, hB, Real.cos_neg, Real.cos_neg, cosDiff_eq, div_eq_mul_inv]
    ring
  have hsℓ : s ⬝ᵥ ℓ = nS⁻¹ * tmSinSum k (δ₂ * ω 1) := by
    simp only [dotProduct, hℓ_eq, s]
    rw [sum_fin_add_four, hX0, hX1, hX2, hX3]
    have hB : ∑ j : Fin (2 ^ k),
        Real.sin (∑ d : Fin 2, ω d * X d ⟨(j : ℕ) + 4, by omega⟩) *
          (nS⁻¹ * signVal (coro1IsSource k ⟨(j : ℕ) + 4, by omega⟩)) =
        nS⁻¹ * tmSinSum k (δ₂ * ω 1) := by
      rw [tmSinSum_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hge : ¬((j : ℕ) + 4 < 4) := by omega
      rw [hXB j]
      simp only [coro1IsSource, hge, ↓reduceDIte, Nat.add_sub_cancel]
      ring
    rw [hs0, hs1, hs2, hs3, hB, Real.sin_neg, Real.sin_neg]
    ring
  have hquad : ∀ a b : Fin (2 ^ k + 4) → ℝ,
      a ⬝ᵥ (rffAtomMatrix ω X *ᵥ b) = (c ⬝ᵥ a) * (c ⬝ᵥ b) + (s ⬝ᵥ a) * (s ⬝ᵥ b) := fun a b ↦ by
    rw [rffAtomMatrix_eq_vecMulVec_add, Matrix.add_mulVec, dotProduct_add,
      Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec, dotProduct_smul, dotProduct_smul,
      op_smul_eq_mul, op_smul_eq_mul]
    simp only [c, s, dotProduct_comm a]
  refine ⟨?_, ?_, ?_⟩
  · rw [hquad u u, hsu]; ring
  · rw [hquad u ℓ, hsu, hcℓ]; ring
  · rw [hquad ℓ ℓ, hcℓ, hsℓ]; ring

/-- Pointwise lower bound on the good event `G` for the Corollary 1 counterexample. -/
private lemma coro1_good_event_pointwise {m N : ℕ} {δ₁ δ₂ R : ℝ}
    (ω : Fin N → Fin 2 → ℝ)
    (hN_pos : 0 < N)
    (hδ₁_pos : 0 < δ₁) (hδ₁R : δ₁ * R ≤ 1 / 40)
    (hδ₂_pos : 0 < δ₂) (h2kδ₂R : (2 : ℝ) ^ (2 * m + 1) * δ₂ * R ≤ 1 / 40)
    (hR_ge5 : 5 ≤ R)
    (hK_entry_ge : ∀ i j : Fin (2 ^ (2 * m + 1) + 4),
      1 - 1 / 400 ≤ gaussianKernelMatrix 1 (coro1X (2 * m + 1) δ₁ δ₂) i j)
    (hK_entry_le : ∀ i j : Fin (2 ^ (2 * m + 1) + 4),
      gaussianKernelMatrix 1 (coro1X (2 * m + 1) δ₁ δ₂) i j ≤ 1)
    (hK_norm_le : ‖gaussianKernelMatrix 1 (coro1X (2 * m + 1) δ₁ δ₂)‖ ≤
      ((2 ^ (2 * m + 1) + 4 : ℕ) : ℝ))
    (hℓKℓ : tcaLabelVec (coro1IsSource (2 * m + 1)) ⬝ᵥ
      (gaussianKernelMatrix 1 (coro1X (2 * m + 1) δ₁ δ₂) *ᵥ
        tcaLabelVec (coro1IsSource (2 * m + 1))) =
      (4 / (((2 ^ (2 * m) + 2 : ℕ) : ℝ)) ^ 2) *
          (∫ x : ℝ, (cosDiff δ₁ x) ^ 2 ∂(gaussianReal 0 1)) +
        ((((2 ^ (2 * m) + 2 : ℕ) : ℝ))⁻¹) ^ 2 *
          (∫ y : ℝ, (tmSinSum (2 * m + 1) (δ₂ * y)) ^ 2 ∂(gaussianReal 0 1)))
    (huKℓ_abs : |onesVec (2 ^ (2 * m + 1) + 4) ⬝ᵥ
      (gaussianKernelMatrix 1 (coro1X (2 * m + 1) δ₁ δ₂) *ᵥ
        tcaLabelVec (coro1IsSource (2 * m + 1)))| ≤ 6 * δ₁ ^ 2)
    (hE1_lb : (149 / 100 : ℝ) * δ₁ ^ 2 ≤ ∫ x : ℝ, cosDiff δ₁ x ∂(gaussianReal 0 1))
    (hEA_lb : (67 / 10 : ℝ) * δ₁ ^ 4 ≤ ∫ x : ℝ, (cosDiff δ₁ x) ^ 2 ∂(gaussianReal 0 1))
    (hEA_ub : ∫ x : ℝ, (cosDiff δ₁ x) ^ 2 ∂(gaussianReal 0 1) ≤ (27 / 4 : ℝ) * δ₁ ^ 4)
    (hEA_eq_EB : 4 * (∫ x : ℝ, (cosDiff δ₁ x) ^ 2 ∂(gaussianReal 0 1)) =
      (∫ y : ℝ, (tmSinSum (2 * m + 1) (δ₂ * y)) ^ 2 ∂(gaussianReal 0 1)) / 50)
    (hEB_tail : ∀ y : ℝ, |y| ≤ R →
      (tmSinSum (2 * m + 1) (δ₂ * y)) ^ 2 ≤
        (1 / 500 : ℝ) * ∫ z : ℝ, (tmSinSum (2 * m + 1) (δ₂ * z)) ^ 2 ∂(gaussianReal 0 1))
    (hω0_le : ∀ r : Fin N, |ω r 0| ≤ R)
    (hω1_le : ∀ r : Fin N, |ω r 1| ≤ R)
    (hZ1_lb : (85 / 100 : ℝ) * (∫ x : ℝ, cosDiff δ₁ x ∂(gaussianReal 0 1)) ≤
      (N : ℝ)⁻¹ * ∑ r : Fin N, cosDiff δ₁ (ω r 0))
    (hZ2_ub : (N : ℝ)⁻¹ * ∑ r : Fin N, (cosDiff δ₁ (ω r 0)) ^ 2 ≤
      (115 / 100 : ℝ) * ∫ x : ℝ, (cosDiff δ₁ x) ^ 2 ∂(gaussianReal 0 1)) :
    let k := 2 * m + 1
    let X := coro1X k δ₁ δ₂
    let ℓ := tcaLabelVec (coro1IsSource k)
    let K := gaussianKernelMatrix 1 X
    let nS : ℝ := ((2 ^ (2 * m) + 2 : ℕ) : ℝ)
    let γ : ℝ := (4 / nS ^ 2) * (∫ x : ℝ, (cosDiff δ₁ x) ^ 2 ∂(gaussianReal 0 1)) / 20
    (1 / 10 : ℝ) ≤
      ‖schurTcaKernel (rffGramMatrix (Matrix.of ω) X) ℓ γ - schurTcaKernel K ℓ γ‖ / ‖K‖ := by
  dsimp only
  set k := 2 * m + 1
  set n := 2 ^ k + 4
  have hn_pos : 0 < n := Nat.add_pos_right _ (by norm_num)
  set X := coro1X k δ₁ δ₂
  set ℓ := tcaLabelVec (coro1IsSource k)
  set K := gaussianKernelMatrix 1 X
  set nS : ℝ := ((2 ^ (2 * m) + 2 : ℕ) : ℝ)
  have hnS_pos : 0 < nS := by positivity
  have hn_eq_2nS : (n : ℝ) = 2 * nS := by
    have hnat : n = 2 * (2 ^ (2 * m) + 2) := by
      dsimp only [n, k]; rw [pow_succ]; ring
    dsimp only [nS]; exact_mod_cast hnat
  set EA_raw := ∫ x : ℝ, (cosDiff δ₁ x) ^ 2 ∂(gaussianReal 0 1)
  set EB_raw := ∫ y : ℝ, (tmSinSum k (δ₂ * y)) ^ 2 ∂(gaussianReal 0 1)
  have hEA_raw_pos : 0 < EA_raw := lt_of_lt_of_le (by positivity) hEA_lb
  set EA : ℝ := (4 / nS ^ 2) * EA_raw
  set EB : ℝ := nS⁻¹ ^ 2 * EB_raw
  have hEA_pos : 0 < EA := by positivity
  have hEB_eq_50 : EB = 50 * EA := by
    dsimp only [EA, EB]
    have : 4 * EA_raw = EB_raw / 50 := hEA_eq_EB
    field_simp [hnS_pos.ne']
    linarith
  set γ : ℝ := EA / 20
  have hγ_pos : 0 < γ := by positivity
  let u := onesVec n
  have huu : u ⬝ᵥ u = (n : ℝ) := by simp [dotProduct, u, onesVec_apply]
  set Khat := rffGramMatrix (Matrix.of ω) X
  have hgram_quad : ∀ a b : Fin n → ℝ,
      a ⬝ᵥ (Khat *ᵥ b) = (N : ℝ)⁻¹ * ∑ r : Fin N, a ⬝ᵥ (rffAtomMatrix (ω r) X *ᵥ b) :=
    fun a b ↦ by
      dsimp only [Khat]
      rw [rffGramMatrix_eq_avg_atoms, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        Matrix.sum_mulVec, dotProduct_sum]
      rfl
  have hcos_ge : ∀ (r : Fin N) (i : Fin n),
      1 - 1 / 800 ≤ Real.cos (∑ d : Fin 2, ω r d * X d i) := fun r i ↦ by
    have harg : |∑ d : Fin 2, ω r d * X d i| ≤ 1 / 20 := by
      rw [Fin.sum_univ_two]
      dsimp only [X, coro1X]
      by_cases hi : (i : ℕ) < 4
      · simp only [Matrix.of_apply, hi, ↓reduceIte, Fin.one_eq_zero_iff,
          OfNat.ofNat_ne_one, mul_zero, add_zero]
        have hxi : |if (i : ℕ) = 0 then -δ₁ else if (i : ℕ) = 1 then δ₁
            else if (i : ℕ) = 2 then -(2 * δ₁) else 2 * δ₁| ≤ 2 * δ₁ := by
          split_ifs <;> simp [abs_of_pos hδ₁_pos] <;> linarith
        rw [abs_mul]
        calc
          |ω r 0| * |if (i : ℕ) = 0 then -δ₁ else if (i : ℕ) = 1 then δ₁
              else if (i : ℕ) = 2 then -(2 * δ₁) else 2 * δ₁|
              ≤ R * (2 * δ₁) := mul_le_mul (hω0_le r) hxi (abs_nonneg _) (by linarith)
          _ = 2 * (δ₁ * R) := by ring
          _ ≤ 1 / 20 := by linarith
      · simp only [Matrix.of_apply, hi, ↓reduceIte, mul_zero, zero_add,
          Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, abs_mul, abs_of_pos hδ₂_pos]
        have hbound : |2 * (((i : ℕ) - 4 : ℕ) : ℝ) + 1 - (2 ^ k : ℝ)| ≤ (2 : ℝ) ^ k := by
          have hi_lt : (i : ℕ) - 4 < 2 ^ k := by have := i.isLt; omega
          have h1 : (((i : ℕ) - 4 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast hi_lt
          rw [abs_le]
          constructor <;> linarith [show (0 : ℝ) ≤ (((i : ℕ) - 4 : ℕ) : ℝ) by positivity]
        calc
          |ω r 1| * (|2 * (((i : ℕ) - 4 : ℕ) : ℝ) + 1 - (2 ^ k : ℝ)| * δ₂)
              ≤ R * ((2 : ℝ) ^ k * δ₂) :=
                mul_le_mul (hω1_le r) (mul_le_mul_of_nonneg_right hbound hδ₂_pos.le)
                  (by positivity) (by linarith)
          _ = (2 : ℝ) ^ k * δ₂ * R := by ring
          _ ≤ 1 / 20 := by linarith
    have hcos_lb := Real.one_sub_sq_div_two_le_cos (x := ∑ d : Fin 2, ω r d * X d i)
    have hsq : (∑ d : Fin 2, ω r d * X d i) ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (∑ d : Fin 2, ω r d * X d i)]) harg
    linarith
  have hcu_ge : ∀ r : Fin N,
      (n : ℝ) * (1 - 1 / 800) ≤ ∑ i : Fin n, Real.cos (∑ d : Fin 2, ω r d * X d i) := fun r ↦ by
    calc
      (n : ℝ) * (1 - 1 / 800) = ∑ _i : Fin n, (1 - 1 / 800 : ℝ) := by simp; ring
      _ ≤ ∑ i : Fin n, Real.cos (∑ d : Fin 2, ω r d * X d i) :=
        Finset.sum_le_sum fun i _ ↦ hcos_ge r i
  have hcu_le : ∀ r : Fin N,
      ∑ i : Fin n, Real.cos (∑ d : Fin 2, ω r d * X d i) ≤ (n : ℝ) := fun r ↦ by
    calc
      ∑ i : Fin n, Real.cos (∑ d : Fin 2, ω r d * X d i) ≤ ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ Real.cos_le_one _
      _ = (n : ℝ) := by simp
  have hα_diff : |u ⬝ᵥ (Khat *ᵥ u) - u ⬝ᵥ (K *ᵥ u)| ≤ (n : ℝ) ^ 2 / 200 := by
    have hαK_ge : (n : ℝ) ^ 2 * (1 - 1 / 400) ≤ u ⬝ᵥ (K *ᵥ u) := by
      simp only [dotProduct, Matrix.mulVec, u, onesVec_apply, one_mul, mul_one]
      calc
        (n : ℝ) ^ 2 * (1 - 1 / 400) = ∑ _i : Fin n, ∑ _j : Fin n, (1 - 1 / 400 : ℝ) := by
          simp [sq]; ring
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, K i j :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hK_entry_ge i j
    have hαK_le : u ⬝ᵥ (K *ᵥ u) ≤ (n : ℝ) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, u, onesVec_apply, one_mul, mul_one]
      calc
        ∑ i : Fin n, ∑ j : Fin n, K i j ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hK_entry_le i j
        _ = (n : ℝ) ^ 2 := by simp [sq]
    have hαH_ge : (n : ℝ) ^ 2 * (1 - 1 / 400) ≤ u ⬝ᵥ (Khat *ᵥ u) := by
      rw [hgram_quad u u]
      have hterm : ∀ r : Fin N,
          (n : ℝ) ^ 2 * (1 - 1 / 400) ≤ u ⬝ᵥ (rffAtomMatrix (ω r) X *ᵥ u) := fun r ↦ by
        have h := (coro1_atom_forms m δ₁ δ₂ (ω r)).1
        have hcu : (fun i : Fin n ↦ Real.cos (∑ d : Fin 2, ω r d * X d i)) ⬝ᵥ u =
            ∑ i : Fin n, Real.cos (∑ d : Fin 2, ω r d * X d i) := by
          simp [dotProduct, u, onesVec_apply]
        have hu' : u ⬝ᵥ (rffAtomMatrix (ω r) X *ᵥ u) =
            (∑ i : Fin n, Real.cos (∑ d : Fin 2, ω r d * X d i)) ^ 2 := by
          dsimp only [u, X] at hcu ⊢; rwa [hcu] at h
        rw [hu']
        have hsq : ((n : ℝ) * (1 - 1 / 800)) ^ 2 ≤
            (∑ i : Fin n, Real.cos (∑ d : Fin 2, ω r d * X d i)) ^ 2 :=
          sq_le_sq' (by linarith [hcu_ge r, show (0 : ℝ) ≤ n by positivity]) (hcu_ge r)
        linarith [show ((n : ℝ) * (1 - 1 / 800)) ^ 2 = (n : ℝ) ^ 2 * (1 - 1 / 800) ^ 2 by ring,
          show (0 : ℝ) ≤ (n : ℝ) ^ 2 by positivity]
      calc
        (n : ℝ) ^ 2 * (1 - 1 / 400)
            = (N : ℝ)⁻¹ * ∑ _r : Fin N, ((n : ℝ) ^ 2 * (1 - 1 / 400)) := by
              simp; field_simp [show (N : ℝ) ≠ 0 by positivity]
        _ ≤ (N : ℝ)⁻¹ * ∑ r : Fin N, u ⬝ᵥ (rffAtomMatrix (ω r) X *ᵥ u) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hterm r) (by positivity)
    have hαH_le : u ⬝ᵥ (Khat *ᵥ u) ≤ (n : ℝ) ^ 2 := by
      rw [hgram_quad u u]
      have hterm : ∀ r : Fin N, u ⬝ᵥ (rffAtomMatrix (ω r) X *ᵥ u) ≤ (n : ℝ) ^ 2 := fun r ↦ by
        have h := (coro1_atom_forms m δ₁ δ₂ (ω r)).1
        have hcu : (fun i : Fin n ↦ Real.cos (∑ d : Fin 2, ω r d * X d i)) ⬝ᵥ u =
            ∑ i : Fin n, Real.cos (∑ d : Fin 2, ω r d * X d i) := by
          simp [dotProduct, u, onesVec_apply]
        have hu' : u ⬝ᵥ (rffAtomMatrix (ω r) X *ᵥ u) =
            (∑ i : Fin n, Real.cos (∑ d : Fin 2, ω r d * X d i)) ^ 2 := by
          dsimp only [u, X] at hcu ⊢; rwa [hcu] at h
        rw [hu']
        exact sq_le_sq' (by linarith [hcu_ge r, show (0 : ℝ) ≤ n by positivity]) (hcu_le r)
      calc
        (N : ℝ)⁻¹ * ∑ r : Fin N, u ⬝ᵥ (rffAtomMatrix (ω r) X *ᵥ u)
            ≤ (N : ℝ)⁻¹ * ∑ _r : Fin N, (n : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hterm r) (by positivity)
        _ = (n : ℝ) ^ 2 := by simp; field_simp [show (N : ℝ) ≠ 0 by positivity]
    rw [abs_le]
    constructor <;> linarith [show (0 : ℝ) ≤ (n : ℝ) ^ 2 by positivity]
  have hβH_ge : 5 * δ₁ ^ 2 ≤ u ⬝ᵥ (Khat *ᵥ ℓ) := by
    rw [hgram_quad u ℓ]
    have hterm : ∀ r : Fin N,
        ((n : ℝ) * (1 - 1 / 800)) * ((2 / nS) * cosDiff δ₁ (ω r 0)) ≤
          u ⬝ᵥ (rffAtomMatrix (ω r) X *ᵥ ℓ) := fun r ↦ by
      have h := (coro1_atom_forms m δ₁ δ₂ (ω r)).2.1
      have hcu : (fun i : Fin n ↦ Real.cos (∑ d : Fin 2, ω r d * X d i)) ⬝ᵥ u =
          ∑ i : Fin n, Real.cos (∑ d : Fin 2, ω r d * X d i) := by
        simp [dotProduct, u, onesVec_apply]
      have hu' : u ⬝ᵥ (rffAtomMatrix (ω r) X *ᵥ ℓ) =
          (∑ i : Fin n, Real.cos (∑ d : Fin 2, ω r d * X d i)) *
            ((2 / nS) * cosDiff δ₁ (ω r 0)) := by
        dsimp only [u, X, ℓ, nS] at hcu ⊢; rwa [hcu] at h
      rw [hu']
      have hcd_nn : 0 ≤ cosDiff δ₁ (ω r 0) := cosDiff_nonneg_of_abs_le (by
        rw [abs_mul, abs_of_pos hδ₁_pos]
        have := mul_le_mul_of_nonneg_left (hω0_le r) hδ₁_pos.le
        linarith)
      exact mul_le_mul_of_nonneg_right (hcu_ge r) (by positivity)
    have hsum : ((n : ℝ) * (1 - 1 / 800)) * (2 / nS) *
        ((N : ℝ)⁻¹ * ∑ r : Fin N, cosDiff δ₁ (ω r 0)) ≤
        (N : ℝ)⁻¹ * ∑ r : Fin N, u ⬝ᵥ (rffAtomMatrix (ω r) X *ᵥ ℓ) := by
      have h1 : ∑ r : Fin N, ((n : ℝ) * (1 - 1 / 800)) * ((2 / nS) * cosDiff δ₁ (ω r 0)) =
          ((n : ℝ) * (1 - 1 / 800)) * (2 / nS) * ∑ r : Fin N, cosDiff δ₁ (ω r 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      calc
        ((n : ℝ) * (1 - 1 / 800)) * (2 / nS) *
            ((N : ℝ)⁻¹ * ∑ r : Fin N, cosDiff δ₁ (ω r 0))
            = (N : ℝ)⁻¹ * (((n : ℝ) * (1 - 1 / 800)) * (2 / nS) *
                ∑ r : Fin N, cosDiff δ₁ (ω r 0)) := by ring
        _ = (N : ℝ)⁻¹ * ∑ r : Fin N,
              ((n : ℝ) * (1 - 1 / 800)) * ((2 / nS) * cosDiff δ₁ (ω r 0)) := by rw [← h1]
        _ ≤ (N : ℝ)⁻¹ * ∑ r : Fin N, u ⬝ᵥ (rffAtomMatrix (ω r) X *ᵥ ℓ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hterm r) (by positivity)
    have hsimp : ((n : ℝ) * (1 - 1 / 800)) * (2 / nS) = 4 * (1 - 1 / 800) := by
      rw [hn_eq_2nS]; field_simp [hnS_pos.ne']; ring
    rw [hsimp] at hsum
    have hval : 5 * δ₁ ^ 2 ≤
        4 * (1 - 1 / 800) * ((85 / 100 : ℝ) * ((149 / 100 : ℝ) * δ₁ ^ 2)) := by
      linarith [show (0 : ℝ) ≤ δ₁ ^ 2 by positivity]
    have hm1_ge : (85 / 100 : ℝ) * ((149 / 100 : ℝ) * δ₁ ^ 2) ≤
        (N : ℝ)⁻¹ * ∑ r : Fin N, cosDiff δ₁ (ω r 0) :=
      le_trans (mul_le_mul_of_nonneg_left hE1_lb (by norm_num)) hZ1_lb
    have hmul := mul_le_mul_of_nonneg_left hm1_ge (by norm_num : (0 : ℝ) ≤ 4 * (1 - 1 / 800))
    exact le_trans (le_trans hval hmul) hsum
  have hdH_le : γ + ℓ ⬝ᵥ (Khat *ᵥ ℓ) ≤ (13 / 10 : ℝ) * EA := by
    rw [hgram_quad ℓ ℓ]
    have hrew : ∀ r : Fin N,
        ℓ ⬝ᵥ (rffAtomMatrix (ω r) X *ᵥ ℓ) =
          (4 / nS ^ 2) * (cosDiff δ₁ (ω r 0)) ^ 2 +
            nS⁻¹ ^ 2 * (tmSinSum k (δ₂ * ω r 1)) ^ 2 := fun r ↦ by
      have h := (coro1_atom_forms m δ₁ δ₂ (ω r)).2.2
      rw [h]; ring
    have hrew_sum : ∑ r : Fin N, ℓ ⬝ᵥ (rffAtomMatrix (ω r) X *ᵥ ℓ) =
        (4 / nS ^ 2) * (∑ r : Fin N, (cosDiff δ₁ (ω r 0)) ^ 2) +
          nS⁻¹ ^ 2 * (∑ r : Fin N, (tmSinSum k (δ₂ * ω r 1)) ^ 2) := by
      rw [Finset.sum_congr rfl fun r _ ↦ hrew r, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
    rw [hrew_sum, mul_add]
    have hpart1 : (N : ℝ)⁻¹ * ((4 / nS ^ 2) * ∑ r : Fin N, (cosDiff δ₁ (ω r 0)) ^ 2) ≤
        (115 / 100 : ℝ) * EA := by
      have : (N : ℝ)⁻¹ * ((4 / nS ^ 2) * ∑ r : Fin N, (cosDiff δ₁ (ω r 0)) ^ 2) =
          (4 / nS ^ 2) * ((N : ℝ)⁻¹ * ∑ r : Fin N, (cosDiff δ₁ (ω r 0)) ^ 2) := by ring
      rw [this]
      dsimp only [EA]
      have hmul := mul_le_mul_of_nonneg_left hZ2_ub (by positivity : (0 : ℝ) ≤ 4 / nS ^ 2)
      linarith
    have hpart2 : (N : ℝ)⁻¹ * (nS⁻¹ ^ 2 * ∑ r : Fin N, (tmSinSum k (δ₂ * ω r 1)) ^ 2) ≤
        (1 / 10 : ℝ) * EA := by
      have hsum_le : ∑ r : Fin N, (tmSinSum k (δ₂ * ω r 1)) ^ 2 ≤
          (N : ℝ) * ((1 / 500 : ℝ) * EB_raw) := by
        calc
          ∑ r : Fin N, (tmSinSum k (δ₂ * ω r 1)) ^ 2
              ≤ ∑ _r : Fin N, ((1 / 500 : ℝ) * EB_raw) :=
                Finset.sum_le_sum fun r _ ↦ hEB_tail (ω r 1) (hω1_le r)
          _ = (N : ℝ) * ((1 / 500 : ℝ) * EB_raw) := by simp
      calc
        (N : ℝ)⁻¹ * (nS⁻¹ ^ 2 * ∑ r : Fin N, (tmSinSum k (δ₂ * ω r 1)) ^ 2)
            ≤ (N : ℝ)⁻¹ * (nS⁻¹ ^ 2 * ((N : ℝ) * ((1 / 500 : ℝ) * EB_raw))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsum_le (by positivity)) (by positivity)
        _ = (1 / 500 : ℝ) * EB := by
              dsimp only [EB]; field_simp [show (N : ℝ) ≠ 0 by positivity]
        _ = (1 / 10 : ℝ) * EA := by rw [hEB_eq_50]; ring
    dsimp only [γ]
    linarith
  have htermH_ge : (17 / 100 : ℝ) * (n : ℝ) ^ 2 ≤
      (u ⬝ᵥ (Khat *ᵥ ℓ)) ^ 2 / (γ + ℓ ⬝ᵥ (Khat *ᵥ ℓ)) := by
    have hden_pos : 0 < γ + ℓ ⬝ᵥ (Khat *ᵥ ℓ) := by
      have hnn : 0 ≤ ℓ ⬝ᵥ (Khat *ᵥ ℓ) :=
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp (rffGramMatrix_posSemidef _ _)).2 ℓ
      linarith
    rw [le_div_iff₀ hden_pos]
    have hEA_le_num : EA ≤ (27 / nS ^ 2) * δ₁ ^ 4 := by
      dsimp only [EA]
      have := mul_le_mul_of_nonneg_left hEA_ub (by positivity : (0 : ℝ) ≤ 4 / nS ^ 2)
      linarith [show (4 / nS ^ 2) * ((27 / 4 : ℝ) * δ₁ ^ 4) = (27 / nS ^ 2) * δ₁ ^ 4 by ring]
    have hnum_ge : 25 * δ₁ ^ 4 ≤ (u ⬝ᵥ (Khat *ᵥ ℓ)) ^ 2 := by
      have := sq_le_sq' (by linarith [show (0 : ℝ) ≤ 5 * δ₁ ^ 2 by positivity]) hβH_ge
      linarith [show (5 * δ₁ ^ 2) ^ 2 = 25 * δ₁ ^ 4 by ring]
    have hrhs_le : (17 / 100 : ℝ) * (n : ℝ) ^ 2 * (γ + ℓ ⬝ᵥ (Khat *ᵥ ℓ)) ≤ 25 * δ₁ ^ 4 := by
      have h1 : (17 / 100 : ℝ) * (n : ℝ) ^ 2 * (γ + ℓ ⬝ᵥ (Khat *ᵥ ℓ)) ≤
          (17 / 100 : ℝ) * (2 * nS) ^ 2 * ((13 / 10 : ℝ) * ((27 / nS ^ 2) * δ₁ ^ 4)) := by
        rw [hn_eq_2nS]
        exact mul_le_mul_of_nonneg_left (le_trans hdH_le (by linarith)) (by positivity)
      have h2 : (17 / 100 : ℝ) * (2 * nS) ^ 2 * ((13 / 10 : ℝ) * ((27 / nS ^ 2) * δ₁ ^ 4)) =
          (17 / 100 * 4 * (13 / 10) * 27 : ℝ) * δ₁ ^ 4 := by
        field_simp [hnS_pos.ne']; ring
      rw [h2] at h1
      linarith [show (0 : ℝ) ≤ δ₁ ^ 4 by positivity]
    exact le_trans hrhs_le hnum_ge
  have htermK_le : (u ⬝ᵥ (K *ᵥ ℓ)) ^ 2 / (γ + ℓ ⬝ᵥ (K *ᵥ ℓ)) ≤ (1 / 100 : ℝ) * (n : ℝ) ^ 2 := by
    have hℓKℓ' : ℓ ⬝ᵥ (K *ᵥ ℓ) = EA + EB := hℓKℓ
    have hden_pos : 0 < γ + ℓ ⬝ᵥ (K *ᵥ ℓ) := by rw [hℓKℓ', hEB_eq_50]; dsimp only [γ]; linarith
    rw [div_le_iff₀ hden_pos]
    have hnum_le : (u ⬝ᵥ (K *ᵥ ℓ)) ^ 2 ≤ 36 * δ₁ ^ 4 := by
      rw [← sq_abs]
      have := sq_le_sq' (by linarith [abs_nonneg (u ⬝ᵥ (K *ᵥ ℓ))]) huKℓ_abs
      linarith [show (6 * δ₁ ^ 2) ^ 2 = 36 * δ₁ ^ 4 by ring]
    have hEA_ge_num : (268 / 10 : ℝ) / nS ^ 2 * δ₁ ^ 4 ≤ EA := by
      dsimp only [EA]
      have := mul_le_mul_of_nonneg_left hEA_lb (by positivity : (0 : ℝ) ≤ 4 / nS ^ 2)
      linarith [show (4 / nS ^ 2) * ((67 / 10 : ℝ) * δ₁ ^ 4) =
        (268 / 10 : ℝ) / nS ^ 2 * δ₁ ^ 4 by ring]
    have hden_ge : 51 * ((268 / 10 : ℝ) / nS ^ 2 * δ₁ ^ 4) ≤ γ + ℓ ⬝ᵥ (K *ᵥ ℓ) := by
      rw [hℓKℓ', hEB_eq_50]; dsimp only [γ]; linarith
    have hrhs_ge : 36 * δ₁ ^ 4 ≤ (1 / 100 : ℝ) * (n : ℝ) ^ 2 * (γ + ℓ ⬝ᵥ (K *ᵥ ℓ)) := by
      have h1 : (1 / 100 : ℝ) * (2 * nS) ^ 2 * (51 * ((268 / 10 : ℝ) / nS ^ 2 * δ₁ ^ 4)) ≤
          (1 / 100 : ℝ) * (n : ℝ) ^ 2 * (γ + ℓ ⬝ᵥ (K *ᵥ ℓ)) := by
        rw [hn_eq_2nS]
        exact mul_le_mul_of_nonneg_left hden_ge (by positivity)
      have h2 : (1 / 100 : ℝ) * (2 * nS) ^ 2 * (51 * ((268 / 10 : ℝ) / nS ^ 2 * δ₁ ^ 4)) =
          (1 / 100 * 4 * 51 * (268 / 10) : ℝ) * δ₁ ^ 4 := by
        field_simp [hnS_pos.ne']; ring
      rw [h2] at h1
      linarith [show (0 : ℝ) ≤ δ₁ ^ 4 by positivity]
    exact le_trans hnum_le hrhs_ge
  have hschur_quad : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      u ⬝ᵥ (schurTcaKernel M ℓ γ *ᵥ u) =
        u ⬝ᵥ (M *ᵥ u) - (u ⬝ᵥ (M *ᵥ ℓ)) * ((M *ᵥ ℓ) ⬝ᵥ u) / (γ + ℓ ⬝ᵥ (M *ᵥ ℓ)) := fun M ↦ by
    rw [schurTcaKernel_eq_sub, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, Matrix.vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, op_smul_eq_mul,
      div_eq_inv_mul]
  have hdiff_quad : (1 / 10 : ℝ) * (n : ℝ) ^ 2 ≤
      |u ⬝ᵥ ((schurTcaKernel Khat ℓ γ - schurTcaKernel K ℓ γ) *ᵥ u)| := by
    rw [Matrix.sub_mulVec, dotProduct_sub, hschur_quad Khat, hschur_quad K]
    have hsymH : (Khat *ᵥ ℓ) ⬝ᵥ u = u ⬝ᵥ (Khat *ᵥ ℓ) := dotProduct_comm _ _
    have hsymK : (K *ᵥ ℓ) ⬝ᵥ u = u ⬝ᵥ (K *ᵥ ℓ) := dotProduct_comm _ _
    rw [hsymH, hsymK, ← sq, ← sq]
    have h1 : (1 / 10 : ℝ) * (n : ℝ) ^ 2 ≤
        (u ⬝ᵥ (Khat *ᵥ ℓ)) ^ 2 / (γ + ℓ ⬝ᵥ (Khat *ᵥ ℓ)) -
          (u ⬝ᵥ (K *ᵥ ℓ)) ^ 2 / (γ + ℓ ⬝ᵥ (K *ᵥ ℓ)) -
          (u ⬝ᵥ (Khat *ᵥ u) - u ⬝ᵥ (K *ᵥ u)) := by
      linarith [(abs_le.mp hα_diff).2, sq_nonneg (n : ℝ)]
    have hneg := neg_le_abs
      (u ⬝ᵥ (Khat *ᵥ u) - (u ⬝ᵥ (Khat *ᵥ ℓ)) ^ 2 / (γ + ℓ ⬝ᵥ (Khat *ᵥ ℓ)) -
        (u ⬝ᵥ (K *ᵥ u) - (u ⬝ᵥ (K *ᵥ ℓ)) ^ 2 / (γ + ℓ ⬝ᵥ (K *ᵥ ℓ))))
    linarith
  have hop := abs_dotProduct_mulVec_le_norm (schurTcaKernel Khat ℓ γ - schurTcaKernel K ℓ γ) u
  rw [huu] at hop
  have hKpos := norm_gaussianKernelMatrix_pos hn_pos 1 X
  rw [le_div_iff₀ hKpos]
  have h1 : (1 / 10 : ℝ) * (n : ℝ) ^ 2 ≤
      ‖schurTcaKernel Khat ℓ γ - schurTcaKernel K ℓ γ‖ * (n : ℝ) := le_trans hdiff_quad hop
  have h2 : (1 / 10 : ℝ) * (n : ℝ) ≤ ‖schurTcaKernel Khat ℓ γ - schurTcaKernel K ℓ γ‖ :=
    le_of_mul_le_mul_right (by linarith [show (1 / 10 : ℝ) * (n : ℝ) ^ 2 =
      (1 / 10 : ℝ) * (n : ℝ) * (n : ℝ) by ring]) (by positivity : (0 : ℝ) < n)
  linarith

/-- Core fixed-parameter lower bound for the Corollary 1 counterexample, keeping `m`, `N`, `δ₁`,
`δ₂`, and `R` abstract so Lean does not unfold large concrete exponents in `Fin` types. -/
private lemma coro1_fixed_params_counterexample {m N : ℕ} {δ₁ δ₂ R : ℝ}
    (hN_ge30k : 30000 ≤ N)
    (hδ₁_pos : 0 < δ₁) (hδ₁_le : δ₁ ≤ 1 / 40) (hδ₁_tiny : 4 * δ₁ ≤ 1 / 50)
    (hδ₁R : δ₁ * R ≤ 1 / 40)
    (hδ₂_pos : 0 < δ₂) (h2kδ₂ : (2 : ℝ) ^ (2 * m + 1) * δ₂ ≤ 1 / 40)
    (h2kδ₂R : (2 : ℝ) ^ (2 * m + 1) * δ₂ * R ≤ 1 / 40)
    (hR_ge5 : 5 ≤ R) (hR_sq : R ^ 2 = 2 * Real.log (40 * (N : ℝ)))
    (hEA_eq_EB : 4 * (∫ x : ℝ, (cosDiff δ₁ x) ^ 2 ∂(gaussianReal 0 1)) =
      (∫ y : ℝ, (tmSinSum (2 * m + 1) (δ₂ * y)) ^ 2 ∂(gaussianReal 0 1)) / 50)
    (hEB_pos : 0 < ∫ y : ℝ, (tmSinSum (2 * m + 1) (δ₂ * y)) ^ 2 ∂(gaussianReal 0 1))
    (hEB_tail : ∀ y : ℝ, |y| ≤ R →
      (tmSinSum (2 * m + 1) (δ₂ * y)) ^ 2 ≤
        (1 / 500 : ℝ) * ∫ z : ℝ, (tmSinSum (2 * m + 1) (δ₂ * z)) ^ 2 ∂(gaussianReal 0 1)) :
    let k := 2 * m + 1
    let X := coro1X k δ₁ δ₂
    let isSource := coro1IsSource k
    let K := gaussianKernelMatrix 1 X
    let nS : ℝ := ((2 ^ (2 * m) + 2 : ℕ) : ℝ)
    let γ : ℝ := (4 / nS ^ 2) * (∫ x : ℝ, (cosDiff δ₁ x) ^ 2 ∂(gaussianReal 0 1)) / 20
    0 < γ ∧
      intrinsicDim K ≤ 2 ∧
      (1 / 20 : ℝ) <
        (∫ Ω, ‖schurTcaKernel (rffGramMatrix Ω X) (tcaLabelVec isSource) γ -
            schurTcaKernel K (tcaLabelVec isSource) γ‖
          ∂(rffMeasure N 2 1)) / ‖K‖ := by
  dsimp only
  set k := 2 * m + 1
  set n := 2 ^ k + 4
  have hk_odd : Odd k := ⟨m, rfl⟩
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hn_pos : 0 < n := by omega
  have hN_pos : 0 < N := by omega
  set X := coro1X k δ₁ δ₂
  set isSource := coro1IsSource k
  set ℓ := tcaLabelVec isSource
  set K := gaussianKernelMatrix 1 X
  set nS : ℝ := ((2 ^ (2 * m) + 2 : ℕ) : ℝ)
  have hnS_pos : 0 < nS := by positivity
  have hn_eq_2nS : (n : ℝ) = 2 * nS := by
    have hnat : n = 2 * (2 ^ (2 * m) + 2) := by
      dsimp only [n, k]; rw [pow_succ]; ring
    dsimp only [nS]; exact_mod_cast hnat
  set EA_raw := ∫ x : ℝ, (cosDiff δ₁ x) ^ 2 ∂(gaussianReal 0 1)
  set EB_raw := ∫ y : ℝ, (tmSinSum k (δ₂ * y)) ^ 2 ∂(gaussianReal 0 1)
  have hEA_raw_pos : 0 < EA_raw := by linarith
  set EA : ℝ := (4 / nS ^ 2) * EA_raw
  set EB : ℝ := nS⁻¹ ^ 2 * EB_raw
  have hEA_pos : 0 < EA := by positivity
  have hEB_eq_50 : EB = 50 * EA := by
    dsimp only [EA, EB]
    have : 4 * EA_raw = EB_raw / 50 := hEA_eq_EB
    field_simp [hnS_pos.ne']
    linarith
  set γ : ℝ := EA / 20
  have hγ_pos : 0 < γ := by positivity
  have hK_entry_ge : ∀ i j : Fin n, 1 - 1 / 400 ≤ K i j := fun i j ↦ by
    dsimp only [K]
    rw [gaussianKernelMatrix_apply]
    have hx0 : ∀ a : Fin n, |X 0 a| ≤ 2 * δ₁ := fun a ↦ by
      dsimp only [X, coro1X]
      by_cases ha : (a : ℕ) < 4
      · simp only [Matrix.of_apply, ha, ↓reduceIte]
        split_ifs <;> simp [abs_of_pos hδ₁_pos] <;> linarith
      · simp only [Fin.isValue, Fin.val_eq_zero_iff, Matrix.of_apply, ha, ↓reduceIte, abs_zero]
        positivity
    have hx1 : ∀ a : Fin n, |X 1 a| ≤ 1 / 40 := fun a ↦ by
      dsimp only [X, coro1X]
      by_cases ha : (a : ℕ) < 4
      · simp [Matrix.of_apply, ha]
      · simp only [Matrix.of_apply, ha, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
          abs_mul, abs_of_pos hδ₂_pos]
        have hbound : |2 * (((a : ℕ) - 4 : ℕ) : ℝ) + 1 - (2 ^ k : ℝ)| ≤ (2 : ℝ) ^ k := by
          have ha_lt : (a : ℕ) - 4 < 2 ^ k := by have := a.isLt; omega
          have h1 : (((a : ℕ) - 4 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast ha_lt
          rw [abs_le]
          constructor <;> linarith [show (0 : ℝ) ≤ (((a : ℕ) - 4 : ℕ) : ℝ) by positivity]
        calc
          |2 * (((a : ℕ) - 4 : ℕ) : ℝ) + 1 - (2 ^ k : ℝ)| * δ₂
              ≤ (2 : ℝ) ^ k * δ₂ := mul_le_mul_of_nonneg_right hbound hδ₂_pos.le
          _ ≤ 1 / 40 := h2kδ₂
    have hd0 : |X 0 i - X 0 j| ≤ 1 / 50 := by
      linarith [abs_sub (X 0 i) (X 0 j), hx0 i, hx0 j]
    have hd1 : |X 1 i - X 1 j| ≤ 1 / 20 := by
      linarith [abs_sub (X 1 i) (X 1 j), hx1 i, hx1 j]
    have hsq : (∑ d : Fin 2, (X d i - X d j) ^ 2) / (2 * (1 : ℝ) ^ 2) ≤ 1 / 400 := by
      rw [Fin.sum_univ_two]
      have h0 : (X 0 i - X 0 j) ^ 2 ≤ (1 / 50 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (X 0 i - X 0 j)]) hd0
      have h1 : (X 1 i - X 1 j) ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (X 1 i - X 1 j)]) hd1
      linarith
    calc
      (1 : ℝ) - 1 / 400 ≤ 1 - (∑ d : Fin 2, (X d i - X d j) ^ 2) / (2 * (1 : ℝ) ^ 2) := by
        linarith
      _ ≤ Real.exp (-((∑ d : Fin 2, (X d i - X d j) ^ 2) / (2 * (1 : ℝ) ^ 2))) := by
          linarith [Real.add_one_le_exp
            (-((∑ d : Fin 2, (X d i - X d j) ^ 2) / (2 * (1 : ℝ) ^ 2)))]
      _ = Real.exp (-(∑ d : Fin 2, (X d i - X d j) ^ 2) / (2 * (1 : ℝ) ^ 2)) := by
          congr 1; ring
  have hK_entry_le : ∀ i j : Fin n, K i j ≤ 1 := fun i j ↦ by
    dsimp only [K]
    rw [gaussianKernelMatrix_apply, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Finset.sum_nonneg fun d _ ↦ sq_nonneg _)) (by positivity)
  let u := onesVec n
  have huu : u ⬝ᵥ u = (n : ℝ) := by simp [dotProduct, u, onesVec_apply]
  have hK_norm_ge : (n : ℝ) / 2 ≤ ‖K‖ := by
    have huKu : (n : ℝ) ^ 2 * (1 - 1 / 400) ≤ u ⬝ᵥ (K *ᵥ u) := by
      simp only [dotProduct, Matrix.mulVec, u, onesVec_apply, one_mul, mul_one]
      calc
        (n : ℝ) ^ 2 * (1 - 1 / 400) = ∑ _i : Fin n, ∑ _j : Fin n, (1 - 1 / 400 : ℝ) := by
          simp [sq]; ring
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, K i j :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hK_entry_ge i j
    have habs := abs_dotProduct_mulVec_le_norm K u
    rw [huu] at habs
    have h1 : (n : ℝ) ^ 2 * (1 - 1 / 400) ≤ ‖K‖ * (n : ℝ) := le_trans huKu
      (le_trans (le_abs_self _) habs)
    have h2 : (n : ℝ) * (1 - 1 / 400) ≤ ‖K‖ :=
      le_of_mul_le_mul_right (by linarith [show (n : ℝ) ^ 2 * (1 - 1 / 400) =
        (n : ℝ) * (1 - 1 / 400) * (n : ℝ) by ring]) (by positivity : (0 : ℝ) < n)
    linarith [show (0 : ℝ) < n by positivity]
  have hK_norm_le : ‖K‖ ≤ (n : ℝ) :=
    (one_le_div (norm_gaussianKernelMatrix_pos hn_pos 1 X)).mp
      (by simpa [intrinsicDim_gaussianKernelMatrix] using
        one_le_intrinsicDim_gaussianKernelMatrix hn_pos 1 X)
  have hdim_le2 : intrinsicDim K ≤ 2 := by
    rw [intrinsicDim_gaussianKernelMatrix, div_le_iff₀ (norm_gaussianKernelMatrix_pos hn_pos 1 X)]
    linarith
  refine ⟨hγ_pos, hdim_le2, ?_⟩
  let μRow := rffRowMeasure 2 1
  let μN := Measure.pi fun _ : Fin N ↦ μRow
  have _ : IsProbabilityMeasure μRow := isProbabilityMeasure_rffRowMeasure 2 1
  have _ : IsProbabilityMeasure μN := Measure.pi.instIsProbabilityMeasure _
  have hrow_eq : μRow = Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1 := by
    dsimp only [μRow]
    rw [rffRowMeasure_eq_pi]; simp
  have hmp_row : ∀ d : Fin 2,
      MeasurePreserving (fun row : Fin 2 → ℝ ↦ row d) μRow (gaussianReal 0 1) := fun d ↦ by
    rw [hrow_eq]; exact MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) d
  have hmp_coord : ∀ (r : Fin N) (d : Fin 2),
      MeasurePreserving (fun ω : Fin N → Fin 2 → ℝ ↦ ω r d) μN (gaussianReal 0 1) := fun r d ↦
    (hmp_row d).comp (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ μRow) r)
  have hK_quad : ∀ a b : Fin n → ℝ,
      a ⬝ᵥ (K *ᵥ b) = ∫ ω : Fin 2 → ℝ, a ⬝ᵥ (rffAtomMatrix ω X *ᵥ b) ∂μRow := fun a b ↦ by
    have hlin : a ⬝ᵥ (K *ᵥ b) = ∑ i : Fin n, ∑ j : Fin n, a i * (K i j * b j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rfl
    have hlin_atom : ∀ ω : Fin 2 → ℝ,
        a ⬝ᵥ (rffAtomMatrix ω X *ᵥ b) =
          ∑ i : Fin n, ∑ j : Fin n, a i * (rffAtomMatrix ω X i j * b j) := fun ω ↦ by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hlin]
    simp_rw [hlin_atom]
    have hent : ∀ i j : Fin n,
        Integrable (fun ω : Fin 2 → ℝ ↦ a i * (rffAtomMatrix ω X i j * b j)) μRow := fun i j ↦ by
      simp_rw [rffAtomMatrix_apply]
      refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
        (|a i| * |b j|) (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hc := Real.abs_cos_le_one (∑ d : Fin 2, ω d * (X d i - X d j))
      calc
        |a i| * (|Real.cos (∑ d : Fin 2, ω d * (X d i - X d j))| * |b j|)
            ≤ |a i| * (1 * |b j|) := by gcongr
        _ = |a i| * |b j| := by ring
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun j _ ↦ hent i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hent i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_mul_const]
    congr 2
    simpa [K, gaussianKernelMatrix_apply, rffAtomMatrix_apply] using
      (integral_cos_rffRowMeasure one_ne_zero (fun d ↦ X d i - X d j)).symm
  have hℓKℓ : ℓ ⬝ᵥ (K *ᵥ ℓ) = EA + EB := by
    rw [hK_quad ℓ ℓ]
    have hrew : ∀ ω : Fin 2 → ℝ,
        ℓ ⬝ᵥ (rffAtomMatrix ω X *ᵥ ℓ) =
          (4 / nS ^ 2) * (cosDiff δ₁ (ω 0)) ^ 2 + nS⁻¹ ^ 2 * (tmSinSum k (δ₂ * ω 1)) ^ 2 :=
      fun ω ↦ by
        have h := (coro1_atom_forms m δ₁ δ₂ ω).2.2
        rw [h]; ring
    simp_rw [hrew]
    have hi1 : Integrable (fun ω : Fin 2 → ℝ ↦ (4 / nS ^ 2) * (cosDiff δ₁ (ω 0)) ^ 2) μRow :=
      Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
        (4 / nS ^ 2 * 4) (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have h2 := abs_cosDiff_le_two δ₁ (ω 0)
          have hsq : (cosDiff δ₁ (ω 0)) ^ 2 ≤ 4 := by
            rw [← sq_abs]
            have hle := sq_le_sq' (by linarith [abs_nonneg (cosDiff δ₁ (ω 0))]) h2
            linarith
          gcongr)
    have hi2 : Integrable (fun ω : Fin 2 → ℝ ↦ nS⁻¹ ^ 2 * (tmSinSum k (δ₂ * ω 1)) ^ 2) μRow :=
      Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
        (nS⁻¹ ^ 2 * (2 : ℝ) ^ (2 * k)) (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hprod : ∏ r : Fin k, |Real.sin ((2 : ℝ) ^ (r : ℕ) * (δ₂ * ω 1))| ≤ 1 :=
            Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ Real.abs_sin_le_one _)
          have hle : |tmSinSum k (δ₂ * ω 1)| ≤ (2 : ℝ) ^ k := by
            rw [(tm_trig_prod k _).2 hk_odd |>.2]
            exact mul_le_of_le_one_right (by positivity) hprod
          have hsq : (tmSinSum k (δ₂ * ω 1)) ^ 2 ≤ (2 : ℝ) ^ (2 * k) := by
            rw [← sq_abs, show (2 : ℝ) ^ (2 * k) = ((2 : ℝ) ^ k) ^ 2 by rw [← pow_mul, mul_comm]]
            exact sq_le_sq' (by linarith [abs_nonneg (tmSinSum k (δ₂ * ω 1))]) hle
          gcongr)
    rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
    have hcomp0 : ∫ ω : Fin 2 → ℝ, (cosDiff δ₁ (ω 0)) ^ 2 ∂μRow = EA_raw := by
      dsimp only [EA_raw]
      rw [← (hmp_row 0).map_eq, integral_map (hmp_row 0).measurable.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]
    have hcomp1 : ∫ ω : Fin 2 → ℝ, (tmSinSum k (δ₂ * ω 1)) ^ 2 ∂μRow = EB_raw := by
      dsimp only [EB_raw]
      rw [← (hmp_row 1).map_eq, integral_map (hmp_row 1).measurable.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]
    rw [hcomp0, hcomp1]
  have huKℓ_abs : |u ⬝ᵥ (K *ᵥ ℓ)| ≤ 6 * δ₁ ^ 2 := by
    rw [hK_quad u ℓ]
    have hrew : ∀ ω : Fin 2 → ℝ,
        u ⬝ᵥ (rffAtomMatrix ω X *ᵥ ℓ) =
          (∑ i : Fin n, Real.cos (∑ d : Fin 2, ω d * X d i)) * ((2 / nS) * cosDiff δ₁ (ω 0)) :=
      fun ω ↦ by
        have h := (coro1_atom_forms m δ₁ δ₂ ω).2.1
        have hcu : (fun i : Fin n ↦ Real.cos (∑ d : Fin 2, ω d * X d i)) ⬝ᵥ u =
            ∑ i : Fin n, Real.cos (∑ d : Fin 2, ω d * X d i) := by
          simp [dotProduct, u, onesVec_apply]
        dsimp only [u, X, ℓ, nS] at hcu ⊢
        rwa [hcu] at h
    simp_rw [hrew]
    have hpt : ∀ ω : Fin 2 → ℝ,
        |(∑ i : Fin n, Real.cos (∑ d : Fin 2, ω d * X d i)) * ((2 / nS) * cosDiff δ₁ (ω 0))| ≤
          6 * δ₁ ^ 2 * (ω 0) ^ 2 := fun ω ↦ by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / nS)]
      have hc_le : |∑ i : Fin n, Real.cos (∑ d : Fin 2, ω d * X d i)| ≤ (n : ℝ) := by
        calc
          |∑ i : Fin n, Real.cos (∑ d : Fin 2, ω d * X d i)|
              ≤ ∑ i : Fin n, |Real.cos (∑ d : Fin 2, ω d * X d i)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ Real.abs_cos_le_one _
          _ = (n : ℝ) := by simp
      have hcd := cosDiff_abs_le δ₁ (ω 0)
      calc
        |∑ i : Fin n, Real.cos (∑ d : Fin 2, ω d * X d i)| *
            (2 / nS * |cosDiff δ₁ (ω 0)|)
            ≤ (n : ℝ) * (2 / nS * ((3 / 2 : ℝ) * δ₁ ^ 2 * (ω 0) ^ 2)) :=
              mul_le_mul hc_le (mul_le_mul_of_nonneg_left hcd (by positivity))
                (by positivity) (by positivity)
        _ = 6 * δ₁ ^ 2 * (ω 0) ^ 2 := by
              rw [hn_eq_2nS]; field_simp [hnS_pos.ne']; ring
    have hint_sq : Integrable (fun ω : Fin 2 → ℝ ↦ 6 * δ₁ ^ 2 * (ω 0) ^ 2) μRow := by
      have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
        have h := (ProbabilityTheory.memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal))
          (2 : NNReal)).integrable_norm_rpow (by norm_num) (by norm_num)
        simpa [Real.norm_eq_abs, show ((2 : NNReal) : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, sq_abs] using h
      exact ((hmp_row 0).integrable_comp_of_integrable hsq).const_mul (6 * δ₁ ^ 2)
    have hint_lhs : Integrable
        (fun ω : Fin 2 → ℝ ↦ (∑ i : Fin n, Real.cos (∑ d : Fin 2, ω d * X d i)) *
          ((2 / nS) * cosDiff δ₁ (ω 0))) μRow :=
      Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
        ((n : ℝ) * (2 / nS * 2)) (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / nS)]
          have hc_le : |∑ i : Fin n, Real.cos (∑ d : Fin 2, ω d * X d i)| ≤ (n : ℝ) := by
            calc
              |∑ i : Fin n, Real.cos (∑ d : Fin 2, ω d * X d i)|
                  ≤ ∑ i : Fin n, |Real.cos (∑ d : Fin 2, ω d * X d i)| :=
                    Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ Real.abs_cos_le_one _
              _ = (n : ℝ) := by simp
          have hcd := abs_cosDiff_le_two δ₁ (ω 0)
          exact mul_le_mul hc_le (mul_le_mul_of_nonneg_left hcd (by positivity))
            (by positivity) (by positivity))
    have hcomp_sq : ∫ ω : Fin 2 → ℝ, (ω 0) ^ 2 ∂μRow = ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) := by
      rw [← (hmp_row 0).map_eq, integral_map (hmp_row 0).measurable.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]
    calc
      |∫ ω : Fin 2 → ℝ, (∑ i : Fin n, Real.cos (∑ d : Fin 2, ω d * X d i)) *
          ((2 / nS) * cosDiff δ₁ (ω 0)) ∂μRow|
          ≤ ∫ ω : Fin 2 → ℝ, |(∑ i : Fin n, Real.cos (∑ d : Fin 2, ω d * X d i)) *
              ((2 / nS) * cosDiff δ₁ (ω 0))| ∂μRow :=
            MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ ω : Fin 2 → ℝ, 6 * δ₁ ^ 2 * (ω 0) ^ 2 ∂μRow :=
            integral_mono hint_lhs.abs hint_sq hpt
      _ = 6 * δ₁ ^ 2 * ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) := by
            rw [integral_const_mul, hcomp_sq]
      _ = 6 * δ₁ ^ 2 := by
            rw [TauCeti.Probability.integral_sq_gaussianReal]; simp
  obtain ⟨hE1_lb, hEA_lb, hEA_ub, hEA4_ub⟩ := integral_cosDiff_bounds hδ₁_pos.le hδ₁_le
  set m1 : ℝ := ∫ x : ℝ, cosDiff δ₁ x ∂(gaussianReal 0 1)
  let B0 : Set (Fin N → Fin 2 → ℝ) := ⋃ r : Fin N, {ω | R ≤ |ω r 0|}
  let B1 : Set (Fin N → Fin 2 → ℝ) := ⋃ r : Fin N, {ω | R ≤ |ω r 1|}
  let B2 : Set (Fin N → Fin 2 → ℝ) :=
    {ω | (15 / 100 : ℝ) * m1 ≤ |(N : ℝ)⁻¹ * (∑ r : Fin N, cosDiff δ₁ (ω r 0)) - m1|}
  let B3 : Set (Fin N → Fin 2 → ℝ) :=
    {ω | (15 / 100 : ℝ) * EA_raw ≤
      |(N : ℝ)⁻¹ * (∑ r : Fin N, (cosDiff δ₁ (ω r 0)) ^ 2) - EA_raw|}
  have hμB_coord : ∀ d : Fin 2, μN.real (⋃ r : Fin N, {ω | R ≤ |ω r d|}) ≤ 1 / 40 := fun d ↦ by
    have h1 : μN (⋃ r : Fin N, {ω | R ≤ |ω r d|}) ≤ ∑ r : Fin N, μN {ω | R ≤ |ω r d|} :=
      measure_iUnion_fintype_le μN _
    have h2 : ∀ r : Fin N, μN {ω | R ≤ |ω r d|} ≤ ENNReal.ofReal (1 / (40 * (N : ℝ))) := fun r ↦ by
      have hpre : {ω : Fin N → Fin 2 → ℝ | R ≤ |ω r d|} =
          (fun ω : Fin N → Fin 2 → ℝ ↦ ω r d) ⁻¹' {x : ℝ | R ≤ |x|} := rfl
      have hmeas : MeasurableSet {x : ℝ | R ≤ |x|} :=
        measurableSet_le measurable_const continuous_abs.measurable
      rw [hpre, (hmp_coord r d).measure_preimage hmeas.nullMeasurableSet]
      have ht := gaussianReal_tail_le (by linarith : 1 ≤ R)
      have hexp : Real.exp (-R ^ 2 / 2) = 1 / (40 * (N : ℝ)) := by
        rw [hR_sq, show -(2 * Real.log (40 * (N : ℝ))) / 2 = -Real.log (40 * (N : ℝ)) by ring,
          Real.exp_neg, Real.exp_log (by positivity), one_div]
      rwa [hexp] at ht
    have h3 : μN (⋃ r : Fin N, {ω | R ≤ |ω r d|}) ≤ ENNReal.ofReal (1 / 40) := by
      calc
        μN (⋃ r : Fin N, {ω | R ≤ |ω r d|}) ≤ ∑ _r : Fin N, ENNReal.ofReal (1 / (40 * (N : ℝ))) :=
          le_trans h1 (Finset.sum_le_sum fun r _ ↦ h2 r)
        _ = (N : ENNReal) * ENNReal.ofReal (1 / (40 * (N : ℝ))) := by simp
        _ = ENNReal.ofReal ((N : ℝ) * (1 / (40 * (N : ℝ)))) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
        _ = ENNReal.ofReal (1 / 40) := by
          congr 1; field_simp [show (N : ℝ) ≠ 0 by positivity]
    rw [Measure.real_def]
    exact le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top h3)
      (by rw [ENNReal.toReal_ofReal (by norm_num)])
  have hμB0 : μN.real B0 ≤ 1 / 40 := hμB_coord 0
  have hμB1 : μN.real B1 ≤ 1 / 40 := hμB_coord 1
  have hμB2 : μN.real B2 ≤ 1 / 40 := by
    have hm1_pos : 0 < m1 := lt_of_lt_of_le (by positivity) hE1_lb
    have hch := rffMeasure_avg_chebyshev hN_pos (cosDiff δ₁) (by fun_prop) 2
      (fun x ↦ abs_cosDiff_le_two δ₁ x) (c := (15 / 100 : ℝ) * m1) (by positivity)
    refine le_trans hch ?_
    rw [div_le_iff₀ (by positivity)]
    have hN30 : (30000 : ℝ) ≤ N := by exact_mod_cast hN_ge30k
    have hden : (4 / 100 : ℝ) * δ₁ ^ 4 ≤ ((15 / 100 : ℝ) * m1) ^ 2 := by
      have h1 : (2 / 10 : ℝ) * δ₁ ^ 2 ≤ (15 / 100 : ℝ) * m1 := by
        linarith [show (0 : ℝ) ≤ δ₁ ^ 2 by positivity]
      have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (2 / 10 : ℝ) * δ₁ ^ 2) h1 2
      linarith [show ((2 / 10 : ℝ) * δ₁ ^ 2) ^ 2 = (4 / 100 : ℝ) * δ₁ ^ 4 by ring]
    have h1 : (27 / 4 : ℝ) * δ₁ ^ 4 ≤ (1 / 40 : ℝ) * (30000 * ((4 / 100 : ℝ) * δ₁ ^ 4)) := by
      linarith [show (0 : ℝ) ≤ δ₁ ^ 4 by positivity]
    have h2 : 30000 * ((4 / 100 : ℝ) * δ₁ ^ 4) ≤ (N : ℝ) * ((15 / 100 : ℝ) * m1) ^ 2 :=
      mul_le_mul hN30 hden (by positivity) (by positivity)
    linarith
  have hμB3 : μN.real B3 ≤ 1 / 40 := by
    have hch := rffMeasure_avg_chebyshev hN_pos (fun x ↦ (cosDiff δ₁ x) ^ 2) (by fun_prop) 4
      (fun x ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        have h2 := abs_cosDiff_le_two δ₁ x
        have hsq := sq_le_sq' (by linarith [abs_nonneg (cosDiff δ₁ x)]) h2
        linarith)
      (c := (15 / 100 : ℝ) * EA_raw) (by positivity)
    have hpow4 : (fun x : ℝ ↦ ((cosDiff δ₁ x) ^ 2) ^ 2) = fun x ↦ (cosDiff δ₁ x) ^ 4 := by
      ext x; ring
    rw [hpow4] at hch
    refine le_trans hch ?_
    rw [div_le_iff₀ (by positivity)]
    have hN30 : (30000 : ℝ) ≤ N := by exact_mod_cast hN_ge30k
    have hden : δ₁ ^ 8 ≤ ((15 / 100 : ℝ) * EA_raw) ^ 2 := by
      have h1 : δ₁ ^ 4 ≤ (15 / 100 : ℝ) * EA_raw := by
        linarith [show (0 : ℝ) ≤ δ₁ ^ 4 by positivity]
      have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ δ₁ ^ 4) h1 2
      linarith [show (δ₁ ^ 4) ^ 2 = δ₁ ^ 8 by ring]
    have h1 : 600 * δ₁ ^ 8 ≤ (1 / 40 : ℝ) * (30000 * δ₁ ^ 8) := by
      linarith [show (0 : ℝ) ≤ δ₁ ^ 8 by positivity]
    have h2 : 30000 * δ₁ ^ 8 ≤ (N : ℝ) * ((15 / 100 : ℝ) * EA_raw) ^ 2 :=
      mul_le_mul hN30 hden (by positivity) (by positivity)
    linarith
  let G : Set (Fin N → Fin 2 → ℝ) := (B0 ∪ B1 ∪ B2 ∪ B3)ᶜ
  have hG_meas : MeasurableSet G := by
    refine MeasurableSet.compl
      (MeasurableSet.union (MeasurableSet.union (MeasurableSet.union ?_ ?_) ?_) ?_)
    · exact MeasurableSet.iUnion fun r ↦ measurableSet_le measurable_const
        (by fun_prop : Continuous fun ω : Fin N → Fin 2 → ℝ ↦ |ω r 0|).measurable
    · exact MeasurableSet.iUnion fun r ↦ measurableSet_le measurable_const
        (by fun_prop : Continuous fun ω : Fin N → Fin 2 → ℝ ↦ |ω r 1|).measurable
    · exact measurableSet_le measurable_const (by fun_prop : Continuous fun
        ω : Fin N → Fin 2 → ℝ ↦ |(N : ℝ)⁻¹ * (∑ r : Fin N, cosDiff δ₁ (ω r 0)) - m1|).measurable
    · exact measurableSet_le measurable_const (by fun_prop : Continuous fun
        ω : Fin N → Fin 2 → ℝ ↦
          |(N : ℝ)⁻¹ * (∑ r : Fin N, (cosDiff δ₁ (ω r 0)) ^ 2) - EA_raw|).measurable
  have hμG : (9 / 10 : ℝ) ≤ μN.real G := by
    have hbad : μN.real (B0 ∪ B1 ∪ B2 ∪ B3) ≤ 1 / 10 := by
      have h1 := measureReal_union_le (μ := μN) (B0 ∪ B1 ∪ B2) B3
      have h2 := measureReal_union_le (μ := μN) (B0 ∪ B1) B2
      have h3 := measureReal_union_le (μ := μN) B0 B1
      linarith
    have hcompl : μN.real G = 1 - μN.real (B0 ∪ B1 ∪ B2 ∪ B3) := by
      rw [MeasureTheory.probReal_compl_eq_one_sub]
      exact MeasurableSet.of_compl hG_meas
    linarith
  have hG_pt : ∀ ω ∈ G,
      (1 / 10 : ℝ) ≤ ‖schurTcaKernel (rffGramMatrix (Matrix.of ω) X) ℓ γ -
        schurTcaKernel K ℓ γ‖ / ‖K‖ := fun ω hω ↦ by
    have hnot0 : ω ∉ B0 := fun h ↦ hω (Or.inl (Or.inl (Or.inl h)))
    have hnot1 : ω ∉ B1 := fun h ↦ hω (Or.inl (Or.inl (Or.inr h)))
    have hnot2 : ω ∉ B2 := fun h ↦ hω (Or.inl (Or.inr h))
    have hnot3 : ω ∉ B3 := fun h ↦ hω (Or.inr h)
    have hω0_le : ∀ r : Fin N, |ω r 0| ≤ R := fun r ↦
      le_of_not_ge fun h ↦ hnot0 (Set.mem_iUnion.mpr ⟨r, h⟩)
    have hω1_le : ∀ r : Fin N, |ω r 1| ≤ R := fun r ↦
      le_of_not_ge fun h ↦ hnot1 (Set.mem_iUnion.mpr ⟨r, h⟩)
    have hZ1_lb : (85 / 100 : ℝ) * m1 ≤ (N : ℝ)⁻¹ * ∑ r : Fin N, cosDiff δ₁ (ω r 0) := by
      have h := lt_of_not_ge (show ¬((15 / 100 : ℝ) * m1 ≤
        |(N : ℝ)⁻¹ * (∑ r : Fin N, cosDiff δ₁ (ω r 0)) - m1|) from hnot2)
      linarith [(abs_lt.mp h).1]
    have hZ2_ub : (N : ℝ)⁻¹ * ∑ r : Fin N, (cosDiff δ₁ (ω r 0)) ^ 2 ≤ (115 / 100 : ℝ) * EA_raw := by
      have h := lt_of_not_ge (show ¬((15 / 100 : ℝ) * EA_raw ≤
        |(N : ℝ)⁻¹ * (∑ r : Fin N, (cosDiff δ₁ (ω r 0)) ^ 2) - EA_raw|) from hnot3)
      linarith [(abs_lt.mp h).2]
    exact coro1_good_event_pointwise ω hN_pos hδ₁_pos hδ₁R hδ₂_pos h2kδ₂R hR_ge5
      hK_entry_ge hK_entry_le hK_norm_le hℓKℓ huKℓ_abs hE1_lb hEA_lb hEA_ub hEA_eq_EB hEB_tail
      hω0_le hω1_le hZ1_lb hZ2_ub
  have hint_err := integrable_norm_schurTcaKernel_sub hN_pos (p := 2) 1 X
    (gaussianKernelMatrix_posSemidef_of_ne_zero one_ne_zero X) ℓ hγ_pos
  have hbridge := integral_rffMeasure N 2 1 (f := fun Ω ↦
      ‖schurTcaKernel (rffGramMatrix Ω X) ℓ γ - schurTcaKernel K ℓ γ‖) hint_err.aestronglyMeasurable
  rw [hbridge]
  have hint_pi : Integrable (fun ω : Fin N → Fin 2 → ℝ ↦
      ‖schurTcaKernel (rffGramMatrix (Matrix.of ω) X) ℓ γ - schurTcaKernel K ℓ γ‖) μN :=
    (measurePreserving_of_rffMeasure N 2 1).integrable_comp_of_integrable hint_err
  have hKpos := norm_gaussianKernelMatrix_pos hn_pos 1 X
  have hlb_int : (1 / 10 : ℝ) * ‖K‖ * μN.real G ≤
      ∫ ω, ‖schurTcaKernel (rffGramMatrix (Matrix.of ω) X) ℓ γ - schurTcaKernel K ℓ γ‖ ∂μN := by
    have h1 := setIntegral_le_integral (s := G) hint_pi
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    have h2 : (1 / 10 : ℝ) * ‖K‖ * μN.real G ≤
        ∫ ω in G, ‖schurTcaKernel (rffGramMatrix (Matrix.of ω) X) ℓ γ -
          schurTcaKernel K ℓ γ‖ ∂μN := by
      calc
        (1 / 10 : ℝ) * ‖K‖ * μN.real G
            = ∫ _ω in G, ((1 / 10 : ℝ) * ‖K‖) ∂μN := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω in G, ‖schurTcaKernel (rffGramMatrix (Matrix.of ω) X) ℓ γ -
              schurTcaKernel K ℓ γ‖ ∂μN :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μN G))
              hint_pi.integrableOn hG_meas fun ω hω ↦ (le_div_iff₀ hKpos).mp (hG_pt ω hω)
    exact le_trans h2 h1
  rw [lt_div_iff₀ hKpos]
  have hmu_scaled : (1 / 10 : ℝ) * ‖K‖ * (9 / 10 : ℝ) ≤ (1 / 10 : ℝ) * ‖K‖ * μN.real G :=
    mul_le_mul_of_nonneg_left hμG (by positivity)
  linarith

/-- **Counterexample to Literal Corollary 1 (`coro:RF_TCA_concentration`, `main.tex:1695`)**:
For every purported universal constant `C > 0`, there exist `n ≥ 2`, `N ≥ 1`, a pairwise-distinct
2D dataset `X ∈ ℝ^{2 × n}`, a balanced source/target indicator `isSource : Fin n → Bool` with
`n_S = n_T > 0`, and `γ > 0` such that `K = gaussianKernelMatrix 1 X` is strictly positive
definite, `N ≥ C * intrinsicDim K * Real.log n / (1 / 20) ^ 2`, and yet the expected relative
spectral-norm error of `schurTcaKernel` exceeds `1 / 20`. -/
theorem coro_rf_tca_concentration_literal_false (C : ℝ) (hC : 0 < C) :
    ∃ (n N : ℕ) (_ : 2 ≤ n) (_ : 0 < N)
      (X : Matrix (Fin 2) (Fin n) ℝ) (isSource : Fin n → Bool) (γ : ℝ),
      0 < γ ∧
      (∀ i j : Fin n, i ≠ j → (fun d ↦ X d i) ≠ (fun d ↦ X d j)) ∧
      0 < sourceCount isSource ∧ sourceCount isSource = targetCount isSource ∧
      (gaussianKernelMatrix 1 X).PosDef ∧
      C * intrinsicDim (gaussianKernelMatrix 1 X) * Real.log n / (1 / 20 : ℝ) ^ 2 ≤ N ∧
      (1 / 20 : ℝ) <
        (∫ Ω, ‖schurTcaKernel (rffGramMatrix Ω X) (tcaLabelVec isSource) γ -
            schurTcaKernel (gaussianKernelMatrix 1 X) (tcaLabelVec isSource) γ‖
          ∂(rffMeasure N 2 1)) /
          ‖gaussianKernelMatrix 1 X‖ := by
  let D : ℝ := 40 * (30002 + 1600 * C)
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  obtain ⟨m, hm_ge500, hm_large⟩ :
      ∃ m : ℕ, 500 ≤ m ∧ 2 * (1600 : ℝ) ^ 2 * D ≤ (2 * m + 1 : ℕ) := by
    refine ⟨Nat.ceil (2 * (1600 : ℝ) ^ 2 * D) + 500, by omega, ?_⟩
    have hc := Nat.le_ceil (2 * (1600 : ℝ) ^ 2 * D)
    have hnat : Nat.ceil (2 * (1600 : ℝ) ^ 2 * D) ≤
        2 * (Nat.ceil (2 * (1600 : ℝ) ^ 2 * D) + 500) + 1 := by
      omega
    have hcast : (Nat.ceil (2 * (1600 : ℝ) ^ 2 * D) : ℝ) ≤
        ((2 * (Nat.ceil (2 * (1600 : ℝ) ^ 2 * D) + 500) + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  set k : ℕ := 2 * m + 1
  have hk_odd : Odd k := ⟨m, rfl⟩
  have hk_ge : 1001 ≤ k := by omega
  have hk_ge9 : 9 ≤ k := by omega
  have hk_large : 2 * (1600 : ℝ) ^ 2 * D ≤ (k : ℝ) := hm_large
  set n : ℕ := 2 ^ k + 4
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hn2 : 2 ≤ n := by omega
  obtain ⟨N, hN_ge30k, hN_geC, hN_ub_raw⟩ :
      ∃ N : ℕ, 30000 ≤ N ∧
        2 * C * Real.log (n : ℝ) / (1 / 20 : ℝ) ^ 2 ≤ (N : ℝ) ∧
        (N : ℝ) ≤ 30000 + (2 * C * Real.log (n : ℝ) / (1 / 20 : ℝ) ^ 2 + 2) := by
    let N0 : ℕ := max 30000 (Nat.ceil (2 * C * Real.log (n : ℝ) / (1 / 20 : ℝ) ^ 2) + 1)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    refine ⟨N0, le_max_left _ _, ?_, ?_⟩
    · have hc := Nat.le_ceil (2 * C * Real.log (n : ℝ) / (1 / 20 : ℝ) ^ 2)
      have hmax : Nat.ceil (2 * C * Real.log (n : ℝ) / (1 / 20 : ℝ) ^ 2) ≤ N0 :=
        le_trans (Nat.le_succ _) (le_max_right _ _)
      exact le_trans hc (by exact_mod_cast hmax)
    · have hceil : (Nat.ceil (2 * C * Real.log (n : ℝ) / (1 / 20 : ℝ) ^ 2) : ℝ) ≤
          2 * C * Real.log (n : ℝ) / (1 / 20 : ℝ) ^ 2 + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hmax : (N0 : ℝ) = max (30000 : ℝ)
          ((Nat.ceil (2 * C * Real.log (n : ℝ) / (1 / 20 : ℝ) ^ 2) : ℝ) + 1) := by
        dsimp only [N0]; push_cast; rfl
      rw [hmax]
      refine max_le (by
        have : 0 ≤ 2 * C * Real.log (n : ℝ) / (1 / 20 : ℝ) ^ 2 := by positivity
        linarith) (by linarith)
  have hN_pos : 0 < N := by omega
  set M : ℝ := Real.sqrt (2 * (k : ℝ))
  have hM_sq : M ^ 2 = 2 * (k : ℝ) := Real.sq_sqrt (by positivity)
  have hM_ge40 : 40 ≤ M := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : (1001 : ℝ) ≤ k := by exact_mod_cast hk_ge
    linarith
  set δ₂ : ℝ := 1 / ((2 : ℝ) ^ k * (M + 1))
  have hδ₂_pos : 0 < δ₂ := by positivity
  set R : ℝ := Real.sqrt (2 * Real.log (40 * (N : ℝ)))
  have h40N_gt : Real.exp 13 < 40 * (N : ℝ) := by
    have hN30 : (30000 : ℝ) ≤ N := by exact_mod_cast hN_ge30k
    have he13 : Real.exp 13 < 1200000 := by
      have he_lt : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [show (13 : ℝ) = (13 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      calc
        (Real.exp 1) ^ 13 < (272 / 100 : ℝ) ^ 13 :=
          pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by norm_num)
        _ < 1200000 := by norm_num
    linarith
  have hlog_ge13 : 13 ≤ Real.log (40 * (N : ℝ)) := by
    have := Real.log_lt_log (Real.exp_pos 13) h40N_gt
    rw [Real.log_exp] at this
    exact this.le
  have hR_ge5 : 5 ≤ R := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hR_sq : R ^ 2 = 2 * Real.log (40 * (N : ℝ)) := Real.sq_sqrt (by linarith)
  have hN_ub : 40 * (N : ℝ) ≤ D * (k : ℝ) := by
    have hlog_n : Real.log (n : ℝ) ≤ (k : ℝ) + 1 := by
      have hn_le : (n : ℝ) ≤ Real.exp ((k : ℝ) + 1) := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h1 : (n : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
          have : 2 ^ k + 4 ≤ 2 ^ (k + 1) := by
            have h4 : 4 ≤ 2 ^ k := le_trans (by norm_num : 4 ≤ 2 ^ 9)
              (Nat.pow_le_pow_right (by norm_num) hk_ge9)
            have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
            omega
          exact_mod_cast this
        calc
          (n : ℝ) ≤ (2 : ℝ) ^ (k + 1) := h1
          _ ≤ (Real.exp 1) ^ (k + 1) := pow_le_pow_left₀ (by norm_num) h2e (k + 1)
          _ = Real.exp ((k : ℝ) + 1) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
      have hlog := Real.log_le_log (by positivity) hn_le
      rwa [Real.log_exp] at hlog
    have hdiv : 2 * C * Real.log (n : ℝ) / (1 / 20 : ℝ) ^ 2 = 800 * C * Real.log (n : ℝ) := by ring
    rw [hdiv] at hN_ub_raw
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hlog_2k : Real.log (n : ℝ) ≤ 2 * (k : ℝ) := by linarith
    have hN_le2 : (N : ℝ) ≤ (30002 + 1600 * C) * (k : ℝ) := by
      have h1 : 800 * C * Real.log (n : ℝ) ≤ 800 * C * (2 * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_2k (by positivity)
      have h2 : (30002 : ℝ) ≤ 30002 * (k : ℝ) := by linarith
      linarith
    dsimp only [D]
    linarith
  have hR_sq_ub : R ^ 2 ≤ (k : ℝ) / 800 := by
    have hexp_ge : 40 * (N : ℝ) ≤ Real.exp ((k : ℝ) / 1600) := by
      have h2 := Real.sum_le_exp_of_nonneg (x := (k : ℝ) / 1600) (by positivity) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at h2
      have hquad : ((k : ℝ) / 1600) ^ 2 / 2 ≤ Real.exp ((k : ℝ) / 1600) := by
        linarith [show (0 : ℝ) ≤ (k : ℝ) / 1600 by positivity]
      have hDk : D * (k : ℝ) ≤ ((k : ℝ) / 1600) ^ 2 / 2 := by
        have h1 : D * (k : ℝ) * (2 * 1600 ^ 2) ≤ (k : ℝ) * (k : ℝ) := by
          have := mul_le_mul_of_nonneg_right hk_large (by positivity : (0 : ℝ) ≤ k)
          linarith
        linarith
      exact le_trans hN_ub (le_trans hDk hquad)
    have hlog := Real.log_le_log (by positivity) hexp_ge
    rw [Real.log_exp] at hlog
    linarith
  have h36R : 36 * R ^ 2 ≤ (k : ℝ) / 2 := by linarith
  have hR_div_M : R / (M + 1) ≤ 1 / 40 := by
    rw [div_le_iff₀ (by linarith)]
    have hR_le : R ≤ M / 40 := by
      have hsq : R ^ 2 ≤ (M / 40) ^ 2 := by
        rw [div_pow, hM_sq]; linarith
      exact le_of_sq_le_sq hsq (by linarith)
    linarith
  obtain ⟨hEB_pos, hEB_ub, hEB_tail⟩ := tmSinSum_moment_bounds hk_odd hk_ge9 h36R
  set EB_raw := ∫ y : ℝ, (tmSinSum k (δ₂ * y)) ^ 2 ∂(gaussianReal 0 1)
  let δmax : ℝ := 1 / (40 * R)
  have hδmax_pos : 0 < δmax := by positivity
  have hδmax_le : δmax ≤ 1 / 40 := by
    dsimp only [δmax]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hδmax_large : EB_raw / 50 ≤ 4 * ∫ x : ℝ, (cosDiff δmax x) ^ 2 ∂(gaussianReal 0 1) := by
    obtain ⟨_, hlb, _, _⟩ := integral_cosDiff_bounds hδmax_pos.le hδmax_le
    have hR4_le : (40 * R) ^ 4 ≤ (2 : ℝ) ^ (k * (k - 1)) := by
      have h1 : (40 * R) ^ 4 = 2560000 * (R ^ 2) ^ 2 := by ring
      rw [h1]
      have h2 : (R ^ 2) ^ 2 ≤ ((k : ℝ) / 800) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg R) hR_sq_ub 2
      have h3 : 2560000 * ((k : ℝ) / 800) ^ 2 = 4 * (k : ℝ) ^ 2 := by ring
      have h4 : 4 * (k : ℝ) ^ 2 ≤ (2 : ℝ) ^ (k * (k - 1)) := by
        have hk_lt_pow : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
        have hkk : 2 * k + 2 ≤ k * (k - 1) := by
          have : k * 4 ≤ k * (k - 1) := Nat.mul_le_mul_left k (by omega)
          omega
        have hnat : 4 * k ^ 2 ≤ 2 ^ (k * (k - 1)) := by
          calc
            4 * k ^ 2 ≤ 4 * (2 ^ k) ^ 2 :=
              Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hk_lt_pow 2)
            _ = 2 ^ (2 * k + 2) := by
              rw [← pow_mul, show 4 = 2 ^ 2 by norm_num, ← pow_add]; ring_nf
            _ ≤ 2 ^ (k * (k - 1)) := Nat.pow_le_pow_right (by norm_num) hkk
        exact_mod_cast hnat
      linarith
    have hcast_kk : ((k * (k - 1) : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; rfl
    have hinv : (2 : ℝ) ^ (-(k * (k - 1) : ℤ)) ≤ δmax ^ 4 := by
      rw [← hcast_kk, zpow_neg, zpow_natCast]
      dsimp only [δmax]
      rw [one_div, inv_pow]
      exact inv_anti₀ (by positivity) hR4_le
    linarith
  let gA : ℝ → ℝ := fun d ↦ 4 * ∫ x : ℝ, (cosDiff d x) ^ 2 ∂(gaussianReal 0 1)
  have hgA_cont : Continuous gA := by
    have heq : gA = fun d ↦ 4 * (1 + (1 / 2 : ℝ) * Real.exp (-2 * d ^ 2) +
        (1 / 2 : ℝ) * Real.exp (-8 * d ^ 2) - Real.exp (-d ^ 2 / 2) -
        Real.exp (-9 * d ^ 2 / 2)) := by
      ext d; exact congrArg (4 * ·) (integral_cosDiff_sq_eq d)
    rw [heq]; fun_prop
  have hgA0 : gA 0 = 0 := by
    dsimp only [gA]; rw [integral_cosDiff_sq_eq]; norm_num
  have hmem : EB_raw / 50 ∈ Set.Icc (gA 0) (gA δmax) :=
    ⟨by rw [hgA0]; positivity, hδmax_large⟩
  obtain ⟨δ₁, hδ₁_mem, hδ₁_eq⟩ := intermediate_value_Icc hδmax_pos.le hgA_cont.continuousOn hmem
  have hδ₁_pos : 0 < δ₁ := by
    rcases lt_or_eq_of_le hδ₁_mem.1 with hlt | heq
    · exact hlt
    · exfalso; rw [← heq, hgA0] at hδ₁_eq; linarith
  have hδ₁_le_max : δ₁ ≤ δmax := hδ₁_mem.2
  have hδ₁_le : δ₁ ≤ 1 / 40 := le_trans hδ₁_le_max hδmax_le
  have hδ₁_tiny : 4 * δ₁ ≤ 1 / 50 := by
    have : δmax ≤ 1 / (40 * 5) := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hδ₁R : δ₁ * R ≤ 1 / 40 := by
    have h1 := mul_le_mul_of_nonneg_right hδ₁_le_max (by linarith : 0 ≤ R)
    have h2 : δmax * R = 1 / 40 := by
      dsimp only [δmax]; field_simp [show R ≠ 0 by linarith]
    linarith
  have h2kδ₂ : (2 : ℝ) ^ k * δ₂ ≤ 1 / 40 := by
    have heq : (2 : ℝ) ^ k * δ₂ = 1 / (M + 1) := by
      dsimp only [δ₂]; field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
    rw [heq]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h2kδ₂R : (2 : ℝ) ^ k * δ₂ * R ≤ 1 / 40 := by
    have heq : (2 : ℝ) ^ k * δ₂ * R = R / (M + 1) := by
      dsimp only [δ₂]; field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
    rw [heq]; exact hR_div_M
  obtain ⟨hγ_pos, hdim_le2, herr_gt⟩ := coro1_fixed_params_counterexample hN_ge30k hδ₁_pos hδ₁_le
    hδ₁_tiny hδ₁R hδ₂_pos h2kδ₂ h2kδ₂R hR_ge5 hR_sq hδ₁_eq hEB_pos hEB_tail
  obtain ⟨hS_cnt, hT_cnt⟩ := coro1_counts m
  obtain ⟨hX_dist, hK_pd⟩ := coro1X_distinct_and_posDef (by omega : 1 ≤ k) hδ₁_pos hδ₂_pos
  have hN_req : C * intrinsicDim (gaussianKernelMatrix 1 (coro1X k δ₁ δ₂)) *
      Real.log (n : ℝ) / (1 / 20 : ℝ) ^ 2 ≤ (N : ℝ) := by
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have h1 : C * intrinsicDim (gaussianKernelMatrix 1 (coro1X k δ₁ δ₂)) *
        Real.log (n : ℝ) / (1 / 20 : ℝ) ^ 2 ≤
        2 * C * Real.log (n : ℝ) / (1 / 20 : ℝ) ^ 2 := by
      have hmul : C * intrinsicDim (gaussianKernelMatrix 1 (coro1X k δ₁ δ₂)) ≤ 2 * C := by
        have := mul_le_mul_of_nonneg_left hdim_le2 hC.le
        linarith
      have hmul2 := mul_le_mul_of_nonneg_right hmul hlog_nn
      exact div_le_div_of_nonneg_right hmul2 (by positivity)
    exact le_trans h1 hN_geC
  refine ⟨n, N, hn2, hN_pos, coro1X k δ₁ δ₂, coro1IsSource k, _, hγ_pos, hX_dist,
    by change 0 < sourceCount (coro1IsSource (2 * m + 1)); rw [hS_cnt]; positivity,
    by change sourceCount (coro1IsSource (2 * m + 1)) =
      targetCount (coro1IsSource (2 * m + 1)); rw [hS_cnt, hT_cnt],
    hK_pd, hN_req, herr_gt⟩

end CounterexampleFamily

end Papers.arxiv_2311_04686
