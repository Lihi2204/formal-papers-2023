/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Béhani, "Linear dynamics of an
   operator associated to the Collatz map", arXiv:2303.03203, https://arxiv.org/abs/2303.03203v1,
   DOI: https://doi.org/10.1090/proc/16627. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03203.CollatzOperator

import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Neklyudov Eigenvectors of the Collatz Operator $\mathcal{T}$

Defines the Neklyudov eigenvector families $h_m(\mu, \cdot)$ ($m \ge 0$, $\mu \in \mathbb{C}$),
verifies their holomorphy on $\mathbf{D}$ and realization as `evalDisk` / `bergmanToDiskBergman`
images of `neklyudovVec`, characterizes their membership in $\mathcal{X}_\omega$, verifies the
eigenvalue equation $\mathcal{T} h_m(\mu, \cdot) = \mu h_m(\mu, \cdot)$ and non-vanishing, proves
membership criteria for weights bounded below, geometrically growing weights, and the classical
Bergman weight $\omega_0$, and computes inner products $\langle h_m(\mu, \cdot), f \rangle$.

## Main declarations

All declarations lie in `namespace Papers.arxiv_2303_03203`:

* `neklyudovCoeff`, `neklyudovCoeff_zero_pow`, `neklyudovCoeff_zero_eq_zero`,
  `neklyudovCoeff_pos_left`, `neklyudovCoeff_pos_right`, `neklyudovCoeff_pos_eq_zero`,
  `neklyudovCoeff_lt_three`, `neklyudovFun`, `neklyudovFun_def`,
  `differentiableOn_neklyudovFun`.
* `neklyudovMem_iff_zero`, `neklyudovMem_iff`, `neklyudovVec`, `neklyudovVec_def`,
  `quotCoeff_neklyudovVec`, `evalDisk_neklyudovVec`, `bergmanToDiskBergman_neklyudovVec`,
  `neklyudovVec_ne_zero`, `collatzOp_neklyudovVec`.
* `neklyudovMem_of_bddBelow`, `neklyudovMem_of_bddAbove_pow_div`, `neklyudovMem_bergmanWeight`,
  `quot_inner_neklyudovVec`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.03203`):
* Section 2, Definition (lines 585--601) and Proposition
  (lines 605--691): `neklyudovCoeff`, `neklyudovFun`, `differentiableOn_neklyudovFun`,
  `neklyudovMem_iff`, `neklyudovVec`, `evalDisk_neklyudovVec`, `bergmanToDiskBergman_neklyudovVec`,
  `collatzOp_neklyudovVec`, `neklyudovMem_of_bddBelow`, `neklyudovMem_bergmanWeight`.
* Section 2 inner-product identities (lines 943--974) and Section 3 annulus membership
  (lines 1756--1767): `quot_inner_neklyudovVec`, `neklyudovMem_of_bddAbove_pow_div`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal Real ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2303_03203

/-! ### Section 2: Neklyudov Eigenvectors -/

section Neklyudov

/-- Raw Taylor coefficient sequence of the Neklyudov function $h_m(\mu, \cdot)$ at index `k`. -/
def neklyudovCoeff (m : ℕ) (μ : ℂ) (k : ℕ) : ℂ := by
  classical
  exact if m = 0 then
      if h : ∃ n : ℕ, k = 2 ^ (n + 2) then μ ^ (Classical.choose h) else 0
    else
      if h₁ : ∃ n : ℕ, k = (6 * m + 4) * 2 ^ n then μ ^ (Classical.choose h₁)
      else if h₂ : ∃ n : ℕ, k = (2 * m + 1) * 2 ^ n then -(μ ^ (Classical.choose h₂))
      else 0

@[simp, grind =]
theorem neklyudovCoeff_zero_pow (μ : ℂ) (n : ℕ) :
    neklyudovCoeff 0 μ (2 ^ (n + 2)) = μ ^ n := by
  classical
  rw [neklyudovCoeff, ite_eq_left rfl, dite_eq_left ⟨n, rfl⟩]
  have hinj := Nat.pow_right_injective (by norm_num : 2 ≤ 2)
    (Classical.choose_spec (⟨n, rfl⟩ : ∃ r : ℕ, 2 ^ (n + 2) = 2 ^ (r + 2)))
  rw [show Classical.choose (⟨n, rfl⟩ : ∃ r : ℕ, 2 ^ (n + 2) = 2 ^ (r + 2)) = n by omega]

/-- `neklyudovCoeff 0 μ k = 0` off the powers `2 ^ (n + 2)`. -/
theorem neklyudovCoeff_zero_eq_zero (μ : ℂ) {k : ℕ} (hk : ∀ n : ℕ, k ≠ 2 ^ (n + 2)) :
    neklyudovCoeff 0 μ k = 0 := by
  classical
  rw [neklyudovCoeff, ite_eq_left rfl, dite_eq_right (by push Not; exact hk)]

@[simp, grind =]
theorem neklyudovCoeff_pos_left {m : ℕ} (hm : 1 ≤ m) (μ : ℂ) (n : ℕ) :
    neklyudovCoeff m μ ((6 * m + 4) * 2 ^ n) = μ ^ n := by
  classical
  rw [neklyudovCoeff, ite_eq_right (by omega), dite_eq_left ⟨n, rfl⟩]
  have hspec := Classical.choose_spec
    (⟨n, rfl⟩ : ∃ r : ℕ, (6 * m + 4) * 2 ^ n = (6 * m + 4) * 2 ^ r)
  rw [← (strictMono_mul_two_pow (by omega : 1 ≤ 6 * m + 4)).injective hspec]

@[simp, grind =]
theorem neklyudovCoeff_pos_right {m : ℕ} (hm : 1 ≤ m) (μ : ℂ) (n : ℕ) :
    neklyudovCoeff m μ ((2 * m + 1) * 2 ^ n) = -(μ ^ n) := by
  classical
  have hdisj : ¬ ∃ r : ℕ, (2 * m + 1) * 2 ^ n = (6 * m + 4) * 2 ^ r := by
    rintro ⟨r, hr⟩; exact neklyudov_exponents_disjoint hm r n hr.symm
  rw [neklyudovCoeff, ite_eq_right (by omega), dite_eq_right hdisj, dite_eq_left ⟨n, rfl⟩]
  have hspec := Classical.choose_spec
    (⟨n, rfl⟩ : ∃ r : ℕ, (2 * m + 1) * 2 ^ n = (2 * m + 1) * 2 ^ r)
  rw [← (strictMono_mul_two_pow (by omega : 1 ≤ 2 * m + 1)).injective hspec]

/-- `neklyudovCoeff m μ k = 0` for `m ≥ 1` off both Neklyudov exponent families. -/
theorem neklyudovCoeff_pos_eq_zero {m : ℕ} (hm : 1 ≤ m) (μ : ℂ) {k : ℕ}
    (hk₁ : ∀ n : ℕ, k ≠ (6 * m + 4) * 2 ^ n) (hk₂ : ∀ n : ℕ, k ≠ (2 * m + 1) * 2 ^ n) :
    neklyudovCoeff m μ k = 0 := by
  classical
  rw [neklyudovCoeff, ite_eq_right (by omega), dite_eq_right (by push Not; exact hk₁),
    dite_eq_right (by push Not; exact hk₂)]

/-- `neklyudovCoeff m μ k = 0` whenever `k < 3`. -/
theorem neklyudovCoeff_lt_three (m : ℕ) (μ : ℂ) {k : ℕ} (hk : k < 3) :
    neklyudovCoeff m μ k = 0 := by
  by_cases hm0 : m = 0
  · subst hm0; refine neklyudovCoeff_zero_eq_zero μ fun n ↦ ?_
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 2 ≤ n + 2); omega
  · have hm : 1 ≤ m := by omega
    refine neklyudovCoeff_pos_eq_zero hm μ (fun n ↦ ?_) (fun n ↦ ?_)
    · have := Nat.one_le_two_pow (n := n); nlinarith
    · have := Nat.one_le_two_pow (n := n); nlinarith

/-- The analytic Neklyudov function $h_m(\mu, z)$ on $\mathbb{C}$. -/
def neklyudovFun (m : ℕ) (μ z : ℂ) : ℂ :=
  if m = 0 then ∑' n : ℕ, μ ^ n * z ^ (2 ^ (n + 2))
  else ∑' n : ℕ, μ ^ n * (z ^ ((6 * m + 4) * 2 ^ n) - z ^ ((2 * m + 1) * 2 ^ n))

/-- Definitional expansion of `neklyudovFun`. -/
theorem neklyudovFun_def (m : ℕ) (μ z : ℂ) :
    neklyudovFun m μ z =
      if m = 0 then ∑' n : ℕ, μ ^ n * z ^ (2 ^ (n + 2))
      else ∑' n : ℕ, μ ^ n * (z ^ ((6 * m + 4) * 2 ^ n) - z ^ ((2 * m + 1) * 2 ^ n)) := by rfl

private lemma summable_comp_pow_two_shift {ω : ℕ → ℝ} (μ : ℂ) :
    Summable (fun n : ℕ ↦ ‖μ‖ ^ (2 * n) / ω (2 ^ n)) ↔
      Summable (fun n : ℕ ↦ ‖μ‖ ^ (2 * n) / ω (2 ^ (n + 2))) := by
  by_cases hμ : μ = 0
  · subst hμ
    have h0 : ∀ g : ℕ → ℝ, Summable (fun n : ℕ ↦ (0 : ℝ) ^ (2 * n) / g n) := fun g ↦
      summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        have hn0 : n ≠ 0 := Finset.notMem_singleton.mp hn
        simp [zero_pow (show 2 * n ≠ 0 by omega)]
    simpa only [norm_zero] using iff_of_true (h0 _) (h0 _)
  · rw [← summable_nat_add_iff 2]
    have hfun : (fun n : ℕ ↦ ‖μ‖ ^ (2 * (n + 2)) / ω (2 ^ (n + 2))) =
        fun n : ℕ ↦ ‖μ‖ ^ 4 * (‖μ‖ ^ (2 * n) / ω (2 ^ (n + 2))) := by
      funext n; rw [mul_add, pow_add, mul_div_assoc', mul_comm (‖μ‖ ^ 4)]
    rw [hfun, summable_mul_left_iff (pow_ne_zero 4 (norm_ne_zero_iff.mpr hμ))]

/-- Membership criterion for `neklyudovCoeff 0 μ` in $\mathcal{X}_\omega$ (single-series form). -/
theorem neklyudovMem_iff_zero (ω : ℕ → ℝ) (μ : ℂ) :
    Summable (fun k : ℕ ↦ ‖neklyudovCoeff 0 μ k‖ ^ 2 / ω k) ↔
      Summable (fun n : ℕ ↦ ‖μ‖ ^ (2 * n) / ω (2 ^ (n + 2))) := by
  have hinj : Function.Injective (fun n : ℕ ↦ 2 ^ (n + 2)) := fun a b hab ↦ by
    have := Nat.pow_right_injective (by norm_num : 2 ≤ 2) hab; omega
  have hzero : ∀ k ∉ Set.range (fun n : ℕ ↦ 2 ^ (n + 2)),
      ‖neklyudovCoeff 0 μ k‖ ^ 2 / ω k = 0 := fun k hk ↦ by
    rw [neklyudovCoeff_zero_eq_zero μ (fun n heq ↦ hk ⟨n, heq.symm⟩)]; simp
  rw [← hinj.summable_iff hzero]
  exact summable_congr fun n ↦ by
    rw [Function.comp_apply, neklyudovCoeff_zero_pow, norm_pow, ← pow_mul, mul_comm n 2]

/-- Unified membership criterion for `neklyudovCoeff m μ` in $\mathcal{X}_\omega$. -/
theorem neklyudovMem_iff (ω : ℕ → ℝ) (hω : ∀ n, 0 < ω n) (m : ℕ) (μ : ℂ) :
    Summable (fun k : ℕ ↦ ‖neklyudovCoeff m μ k‖ ^ 2 / ω k) ↔
      Summable (fun n : ℕ ↦ ‖μ‖ ^ (2 * n) / ω ((2 * m + 1) * 2 ^ n)) ∧
        Summable (fun n : ℕ ↦ ‖μ‖ ^ (2 * n) / ω ((6 * m + 4) * 2 ^ n)) := by
  by_cases hm0 : m = 0
  · subst hm0; rw [neklyudovMem_iff_zero ω μ]
    have h1 : (fun n : ℕ ↦ ‖μ‖ ^ (2 * n) / ω ((2 * 0 + 1) * 2 ^ n)) =
        fun n : ℕ ↦ ‖μ‖ ^ (2 * n) / ω (2 ^ n) := by funext n; simp
    have h2 : (fun n : ℕ ↦ ‖μ‖ ^ (2 * n) / ω ((6 * 0 + 4) * 2 ^ n)) =
        fun n : ℕ ↦ ‖μ‖ ^ (2 * n) / ω (2 ^ (n + 2)) := by
      funext n; rw [show (6 * 0 + 4) * 2 ^ n = 2 ^ (n + 2) by ring]
    rw [h1, h2, summable_comp_pow_two_shift (ω := ω) μ, and_self]
  · have hm : 1 ≤ m := by omega
    let f : ℕ → ℝ := fun k ↦ ‖neklyudovCoeff m μ k‖ ^ 2 / ω k
    let φ₁ : ℕ → ℕ := fun n ↦ (6 * m + 4) * 2 ^ n
    let φ₂ : ℕ → ℕ := fun n ↦ (2 * m + 1) * 2 ^ n
    have hinj₁ : Function.Injective φ₁ := (strictMono_mul_two_pow (by omega)).injective
    have hinj₂ : Function.Injective φ₂ := (strictMono_mul_two_pow (by omega)).injective
    have hf_nonneg : ∀ k, 0 ≤ f k := fun k ↦ div_nonneg (sq_nonneg _) (hω k).le
    have hcomp₁ : (f ∘ φ₁) = fun n : ℕ ↦ ‖μ‖ ^ (2 * n) / ω ((6 * m + 4) * 2 ^ n) := by
      funext n; simp [f, φ₁, neklyudovCoeff_pos_left hm, norm_pow, ← pow_mul, mul_comm n 2]
    have hcomp₂ : (f ∘ φ₂) = fun n : ℕ ↦ ‖μ‖ ^ (2 * n) / ω ((2 * m + 1) * 2 ^ n) := by
      funext n; simp [f, φ₂, neklyudovCoeff_pos_right hm, norm_pow, ← pow_mul, mul_comm n 2]
    constructor
    · intro hf; exact ⟨hcomp₂ ▸ hf.comp_injective hinj₂, hcomp₁ ▸ hf.comp_injective hinj₁⟩
    · rintro ⟨hs₂, hs₁⟩; classical
      let f₁ : ℕ → ℝ := fun k ↦ if k ∈ Set.range φ₁ then f k else 0
      let f₂ : ℕ → ℝ := fun k ↦ if k ∈ Set.range φ₂ then f k else 0
      have hsf₁ : Summable f₁ := by
        rw [← hinj₁.summable_iff (f := f₁) (fun k hk ↦ ite_eq_right hk)]
        exact hs₁.congr fun n ↦ by
          change _ = if φ₁ n ∈ Set.range φ₁ then f (φ₁ n) else 0
          rw [ite_eq_left ⟨n, rfl⟩, ← Function.comp_apply (f := f) (g := φ₁), hcomp₁]
      have hsf₂ : Summable f₂ := by
        rw [← hinj₂.summable_iff (f := f₂) (fun k hk ↦ ite_eq_right hk)]
        exact hs₂.congr fun n ↦ by
          change _ = if φ₂ n ∈ Set.range φ₂ then f (φ₂ n) else 0
          rw [ite_eq_left ⟨n, rfl⟩, ← Function.comp_apply (f := f) (g := φ₂), hcomp₂]
      refine (hsf₁.add hsf₂).of_nonneg_of_le hf_nonneg fun k ↦ ?_; change f k ≤ f₁ k + f₂ k
      by_cases h1 : k ∈ Set.range φ₁
      · rw [show f₁ k = f k from ite_eq_left h1]
        refine le_add_of_nonneg_right ?_; dsimp only [f₂]; split_ifs
        · exact hf_nonneg k
        · exact le_rfl
      · by_cases h2 : k ∈ Set.range φ₂
        · rw [show f₁ k = 0 from ite_eq_right h1, show f₂ k = f k from ite_eq_left h2, zero_add]
        · have h0 := neklyudovCoeff_pos_eq_zero hm μ (fun n heq ↦ h1 ⟨n, heq.symm⟩)
            (fun n heq ↦ h2 ⟨n, heq.symm⟩)
          rw [show f₁ k = 0 from ite_eq_right h1, show f₂ k = 0 from ite_eq_right h2, add_zero]
          simp [f, h0]

/-- The Neklyudov eigenvector $h_m(\mu, \cdot)$ as an element of `WeightedBergmanQuotient ω hω`. -/
def neklyudovVec (ω : ℕ → ℝ) (hω : ∀ n, 0 < ω n) (m : ℕ) (μ : ℂ)
    (hmem : Summable (fun n ↦ ‖μ‖ ^ (2 * n) / ω ((2 * m + 1) * 2 ^ n)) ∧
      Summable (fun n ↦ ‖μ‖ ^ (2 * n) / ω ((6 * m + 4) * 2 ^ n))) :
    WeightedBergmanQuotient ω hω :=
  quotOfSeq ω hω (neklyudovCoeff m μ) ((neklyudovMem_iff ω hω m μ).mpr hmem)

/-- Definitional expansion of `neklyudovVec`. -/
theorem neklyudovVec_def (ω : ℕ → ℝ) (hω : ∀ n, 0 < ω n) (m : ℕ) (μ : ℂ)
    (hmem : Summable (fun n ↦ ‖μ‖ ^ (2 * n) / ω ((2 * m + 1) * 2 ^ n)) ∧
      Summable (fun n ↦ ‖μ‖ ^ (2 * n) / ω ((6 * m + 4) * 2 ^ n))) :
    neklyudovVec ω hω m μ hmem =
      quotOfSeq ω hω (neklyudovCoeff m μ) ((neklyudovMem_iff ω hω m μ).mpr hmem) := by rfl

@[simp, grind =]
theorem quotCoeff_neklyudovVec (ω : ℕ → ℝ) (hω : ∀ n, 0 < ω n) (m : ℕ) (μ : ℂ)
    (hmem : Summable (fun n ↦ ‖μ‖ ^ (2 * n) / ω ((2 * m + 1) * 2 ^ n)) ∧
      Summable (fun n ↦ ‖μ‖ ^ (2 * n) / ω ((6 * m + 4) * 2 ^ n))) (k : ℕ) :
    quotCoeff ω hω (neklyudovVec ω hω m μ hmem) k = neklyudovCoeff m μ k := by
  rw [neklyudovVec_def, quotCoeff_quotOfSeq]
  split_ifs with hk
  · rfl
  · exact (neklyudovCoeff_lt_three m μ (Nat.lt_of_not_ge hk)).symm

/-- Every Neklyudov vector `neklyudovVec ω hω m μ hmem` is nonzero. -/
theorem neklyudovVec_ne_zero {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n) (m : ℕ) (μ : ℂ)
    (hmem : Summable (fun n ↦ ‖μ‖ ^ (2 * n) / ω ((2 * m + 1) * 2 ^ n)) ∧
      Summable (fun n ↦ ‖μ‖ ^ (2 * n) / ω ((6 * m + 4) * 2 ^ n))) :
    neklyudovVec ω hω m μ hmem ≠ 0 := by
  intro heq
  by_cases hm0 : m = 0
  · subst hm0; have h4 := congrArg (fun x ↦ quotCoeff ω hω x 4) heq
    rw [quotCoeff_neklyudovVec, quotCoeff_zero, show (4 : ℕ) = 2 ^ (0 + 2) by norm_num,
      neklyudovCoeff_zero_pow, pow_zero] at h4; exact one_ne_zero h4
  · have hm : 1 ≤ m := by omega
    have hk := congrArg (fun x ↦ quotCoeff ω hω x (6 * m + 4)) heq
    rw [quotCoeff_neklyudovVec, quotCoeff_zero,
      show 6 * m + 4 = (6 * m + 4) * 2 ^ 0 by ring, neklyudovCoeff_pos_left hm, pow_zero] at hk
    exact one_ne_zero hk

/-- Every `neklyudovVec ω hω m μ hmem` is an eigenvector of `collatzOp ω hω hbdd` for `μ`. -/
theorem collatzOp_neklyudovVec {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n) (hbdd : IsCollatzBoundedWeight ω)
    (m : ℕ) (μ : ℂ)
    (hmem : Summable (fun n ↦ ‖μ‖ ^ (2 * n) / ω ((2 * m + 1) * 2 ^ n)) ∧
      Summable (fun n ↦ ‖μ‖ ^ (2 * n) / ω ((6 * m + 4) * 2 ^ n))) :
    collatzOp ω hω hbdd (neklyudovVec ω hω m μ hmem) = μ • neklyudovVec ω hω m μ hmem := by
  refine quot_ext_coeff ω hω fun k hk ↦ ?_
  rw [quotCoeff_collatzOp hω hbdd _ hk, quotCoeff_smul, quotCoeff_neklyudovVec]
  simp_rw [quotCoeff_neklyudovVec]
  by_cases hm0 : m = 0
  · subst hm0; by_cases hpow : ∃ n : ℕ, k = 2 ^ (n + 2)
    · rcases hpow with ⟨n, rfl⟩
      rw [neklyudovCoeff_zero_pow, collatzPreimageOne_def]
      have h2k : 2 * 2 ^ (n + 2) = 2 ^ (n + 1 + 2) := by ring
      split_ifs with h3
      · rw [Finset.sum_pair (by omega)]
        have hodd : ∀ r : ℕ, (2 * 2 ^ (n + 2) - 1) / 3 ≠ 2 ^ (r + 2) := fun r hr ↦ by
          have := Nat.one_le_two_pow (n := n + 2)
          have h4 : 2 * (3 * 2 ^ (r + 1)) = 2 * 2 ^ (n + 2) - 1 := by
            rw [show 2 * (3 * 2 ^ (r + 1)) = 3 * 2 ^ (r + 2) by ring]; omega
          omega
        rw [neklyudovCoeff_zero_eq_zero μ hodd, add_zero, h2k, neklyudovCoeff_zero_pow, pow_succ']
      · rw [Finset.sum_singleton, h2k, neklyudovCoeff_zero_pow, pow_succ']
    · push Not at hpow; rw [neklyudovCoeff_zero_eq_zero μ hpow, mul_zero]
      refine Finset.sum_eq_zero fun j hj ↦ neklyudovCoeff_zero_eq_zero μ fun r hr ↦ ?_
      have hcj : collatz j = k := (mem_collatzPreimageOne_iff hk).mp hj
      rw [hr, show r + 2 = (r + 1) + 1 by omega, collatz_pow_two_succ] at hcj
      cases r with
      | zero => norm_num at hcj; omega
      | succ r => exact hpow r hcj.symm
  · have hm : 1 ≤ m := by omega
    by_cases hk_special : k = 3 * m + 2
    · subst hk_special
      rw [sum_collatzPreimageOne_three_mul_add_two,
        show 6 * m + 4 = (6 * m + 4) * 2 ^ 0 by ring, show 2 * m + 1 = (2 * m + 1) * 2 ^ 0 by ring,
        neklyudovCoeff_pos_left hm, neklyudovCoeff_pos_right hm, add_neg_cancel]
      have hne1 : ∀ r : ℕ, 3 * m + 2 ≠ (6 * m + 4) * 2 ^ r := fun r ↦ by
        have := Nat.one_le_two_pow (n := r); nlinarith
      have hne2 : ∀ r : ℕ, 3 * m + 2 ≠ (2 * m + 1) * 2 ^ r := fun r heq ↦
        neklyudov_exponents_disjoint hm 0 (r + 1) (by
          calc (6 * m + 4) * 2 ^ 0 = 2 * (3 * m + 2) := by ring
            _ = 2 * ((2 * m + 1) * 2 ^ r) := by rw [heq]
            _ = (2 * m + 1) * 2 ^ (r + 1) := by ring)
      rw [neklyudovCoeff_pos_eq_zero hm μ hne1 hne2, mul_zero]
    · have hodd_zero : ∀ j ∈ collatzPreimageOne k, Odd j → neklyudovCoeff m μ j = 0 := by
        intro j hj hodd; have hcj : collatz j = k := (mem_collatzPreimageOne_iff hk).mp hj
        refine neklyudovCoeff_pos_eq_zero hm μ (fun r hr ↦ ?_) (fun r hr ↦ ?_)
        · exact (Nat.not_even_iff_odd.mpr hodd) (hr ▸ Even.mul_right ⟨3 * m + 2, by ring⟩ _)
        · cases r with
          | zero => rw [pow_zero, mul_one] at hr; rw [hr, collatz_two_mul_add_one] at hcj
                    exact hk_special hcj.symm
          | succ r => exact (Nat.not_even_iff_odd.mpr hodd) (hr ▸ ⟨(2 * m + 1) * 2 ^ r, by ring⟩)
      have hsum_eq : ∑ j ∈ collatzPreimageOne k, neklyudovCoeff m μ j =
          neklyudovCoeff m μ (2 * k) := by
        rw [collatzPreimageOne_def]; split_ifs with hmod
        · rw [Finset.sum_pair (by omega)]
          have hjmem : (2 * k - 1) / 3 ∈ collatzPreimageOne k := by
            rw [collatzPreimageOne_def, ite_eq_left hmod]; simp
          rw [hodd_zero _ hjmem ⟨(k - 2) / 3, by omega⟩, add_zero]
        · exact Finset.sum_singleton _ _
      rw [hsum_eq]
      by_cases h1 : ∃ n : ℕ, k = (6 * m + 4) * 2 ^ n
      · rcases h1 with ⟨n, rfl⟩
        rw [show 2 * ((6 * m + 4) * 2 ^ n) = (6 * m + 4) * 2 ^ (n + 1) by ring,
          neklyudovCoeff_pos_left hm, neklyudovCoeff_pos_left hm, pow_succ']
      · by_cases h2 : ∃ n : ℕ, k = (2 * m + 1) * 2 ^ n
        · rcases h2 with ⟨n, rfl⟩
          rw [show 2 * ((2 * m + 1) * 2 ^ n) = (2 * m + 1) * 2 ^ (n + 1) by ring,
            neklyudovCoeff_pos_right hm, neklyudovCoeff_pos_right hm, pow_succ', mul_neg]
        · push Not at h1 h2; rw [neklyudovCoeff_pos_eq_zero hm μ h1 h2, mul_zero]
          refine neklyudovCoeff_pos_eq_zero hm μ (fun r hr ↦ ?_) (fun r hr ↦ ?_)
          · cases r with
            | zero => rw [pow_zero, mul_one] at hr; exact hk_special (by omega)
            | succ r => exact h1 r (by
                have : 2 * k = 2 * ((6 * m + 4) * 2 ^ r) := by rw [hr]; ring
                omega)
          · cases r with
            | zero => rw [pow_zero, mul_one] at hr; omega
            | succ r => exact h2 r (by
                have : 2 * k = 2 * ((2 * m + 1) * 2 ^ r) := by rw [hr]; ring
                omega)

/-- If `ω` is bounded below by a positive constant and `‖μ‖ < 1`, then `neklyudovVec` exists. -/
theorem neklyudovMem_of_bddBelow {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n)
    (hlow : ∃ c > 0, ∀ n, c ≤ ω n) (m : ℕ) {μ : ℂ} (hμ : ‖μ‖ < 1) :
    Summable (fun n ↦ ‖μ‖ ^ (2 * n) / ω ((2 * m + 1) * 2 ^ n)) ∧
      Summable (fun n ↦ ‖μ‖ ^ (2 * n) / ω ((6 * m + 4) * 2 ^ n)) := by
  rcases hlow with ⟨c, hc, hle⟩
  have hgeom := (summable_geometric_of_lt_one (sq_nonneg ‖μ‖)
    (by nlinarith [norm_nonneg μ])).div_const c
  have haux : ∀ a : ℕ, Summable fun n : ℕ ↦ ‖μ‖ ^ (2 * n) / ω (a * 2 ^ n) := fun a ↦
    hgeom.of_nonneg_of_le (fun n ↦ div_nonneg (pow_nonneg (norm_nonneg _) _) (hω _).le) fun n ↦ by
      rw [← pow_mul]; exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg _) _) hc (hle _)
  exact ⟨haux (2 * m + 1), haux (6 * m + 4)⟩

/-- If `1 < ρ` and `n ↦ ρ ^ n / ω (k * 2 ^ n)` is bounded above for every `k ≥ 3`, then
`neklyudovVec` exists for every `‖μ‖ < Real.sqrt ρ`. -/
theorem neklyudovMem_of_bddAbove_pow_div {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n)
    {ρ : ℝ} (hρ : 1 < ρ)
    (hbdd : ∀ k ≥ 3, BddAbove (Set.range fun n : ℕ ↦ ρ ^ n / ω (k * 2 ^ n)))
    (m : ℕ) {μ : ℂ} (hμ : ‖μ‖ < Real.sqrt ρ) :
    Summable (fun n ↦ ‖μ‖ ^ (2 * n) / ω ((2 * m + 1) * 2 ^ n)) ∧
      Summable (fun n ↦ ‖μ‖ ^ (2 * n) / ω ((6 * m + 4) * 2 ^ n)) := by
  have hρ0 : 0 < ρ := by linarith
  have hratio_lt : ‖μ‖ ^ 2 / ρ < 1 :=
    (div_lt_one hρ0).mpr ((pow_lt_pow_left₀ hμ (norm_nonneg _) (by norm_num)).trans_eq
      (Real.sq_sqrt hρ0.le))
  have haux : ∀ k ≥ 3, Summable fun n : ℕ ↦ ‖μ‖ ^ (2 * n) / ω (k * 2 ^ n) := fun k hk ↦ by
    rcases hbdd k hk with ⟨C, hC⟩
    refine ((summable_geometric_of_lt_one (div_nonneg (sq_nonneg _) hρ0.le) hratio_lt).mul_left C
      ).of_nonneg_of_le (fun n ↦ div_nonneg (pow_nonneg (norm_nonneg _) _) (hω _).le) fun n ↦ ?_
    have hmul : ‖μ‖ ^ (2 * n) / ω (k * 2 ^ n) = (ρ ^ n / ω (k * 2 ^ n)) * (‖μ‖ ^ 2 / ρ) ^ n := by
      rw [div_pow, ← pow_mul]; field_simp [pow_ne_zero n hρ0.ne']
    rw [hmul]; exact mul_le_mul_of_nonneg_right (hC ⟨n, rfl⟩)
      (pow_nonneg (div_nonneg (sq_nonneg _) hρ0.le) n)
  by_cases hm0 : m = 0
  · subst hm0; have h4 := haux 4 (by norm_num)
    have h4' := h4.congr fun n ↦ by rw [show 4 * 2 ^ n = 2 ^ (n + 2) by ring]
    exact ⟨by simpa [one_mul] using (summable_comp_pow_two_shift (ω := ω) μ).mpr h4',
      by simpa using h4⟩
  · exact ⟨haux (2 * m + 1) (by omega), haux (6 * m + 4) (by omega)⟩

/-- For the classical Bergman weight, `neklyudovVec` exists for every `m` and `‖μ‖ < √2`. -/
theorem neklyudovMem_bergmanWeight (m : ℕ) {μ : ℂ} (hμ : ‖μ‖ < Real.sqrt 2) :
    Summable (fun n ↦ ‖μ‖ ^ (2 * n) / bergmanWeight ((2 * m + 1) * 2 ^ n)) ∧
      Summable (fun n ↦ ‖μ‖ ^ (2 * n) / bergmanWeight ((6 * m + 4) * 2 ^ n)) := by
  refine neklyudovMem_of_bddAbove_pow_div bergmanWeight_pos (ρ := 2) (by norm_num)
    (fun k hk ↦ ⟨Real.pi / (k : ℝ), ?_⟩) m hμ
  rintro _ ⟨n, rfl⟩; dsimp only
  rw [bergmanWeight_def, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast; nlinarith [Real.pi_pos]

private lemma tsum_eq_tsum_comp_of_support {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {g : ℕ → α} {φ : ℕ → ℕ} (hφ : Function.Injective φ)
    (hzero : ∀ k ∉ Set.range φ, g k = 0) :
    ∑' k : ℕ, g k = ∑' n : ℕ, g (φ n) :=
  (hφ.tsum_eq fun k hk ↦ by by_contra hnot; exact hk (hzero k hnot)).symm

private lemma tsum_disjoint_ranges_eq_add {g : ℕ → ℂ} {φ₁ φ₂ : ℕ → ℕ}
    (hφ₁ : Function.Injective φ₁) (hφ₂ : Function.Injective φ₂)
    (hdisj : ∀ n₁ n₂, φ₁ n₁ ≠ φ₂ n₂)
    (hzero : ∀ k, k ∉ Set.range φ₁ → k ∉ Set.range φ₂ → g k = 0)
    (hgn : Summable fun k ↦ ‖g k‖) :
    ∑' k : ℕ, g k = ∑' n : ℕ, (g (φ₁ n) + g (φ₂ n)) := by
  classical
  let g₁ : ℕ → ℂ := fun k ↦ if k ∈ Set.range φ₁ then g k else 0
  let g₂ : ℕ → ℂ := fun k ↦ if k ∈ Set.range φ₂ then g k else 0
  have hsg : ∀ (φ : ℕ → ℕ), Summable (fun k ↦ if k ∈ Set.range φ then g k else 0) := fun φ ↦
    (hgn.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      by_cases hk : k ∈ Set.range φ
      · rw [ite_eq_left hk]
      · rw [ite_eq_right hk, norm_zero]; exact norm_nonneg _).of_norm
  have hts : ∀ (φ : ℕ → ℕ), Function.Injective φ →
      ∑' k : ℕ, (if k ∈ Set.range φ then g k else 0) = ∑' n : ℕ, g (φ n) := fun φ hφ ↦ by
    rw [tsum_eq_tsum_comp_of_support hφ (fun k hk ↦ ite_eq_right hk)]
    exact tsum_congr fun n ↦ ite_eq_left ⟨n, rfl⟩
  have hg_eq : ∀ k : ℕ, g k = g₁ k + g₂ k := fun k ↦ by
    by_cases h1 : k ∈ Set.range φ₁
    · have h2 : k ∉ Set.range φ₂ := by
        rintro ⟨n₂, hn₂⟩; rcases h1 with ⟨n₁, hn₁⟩; exact hdisj n₁ n₂ (hn₁.trans hn₂.symm)
      rw [show g₁ k = g k from ite_eq_left h1, show g₂ k = 0 from ite_eq_right h2, add_zero]
    · by_cases h2 : k ∈ Set.range φ₂
      · rw [show g₁ k = 0 from ite_eq_right h1, show g₂ k = g k from ite_eq_left h2, zero_add]
      · rw [show g₁ k = 0 from ite_eq_right h1, show g₂ k = 0 from ite_eq_right h2, add_zero]
        exact hzero k h1 h2
  calc ∑' k : ℕ, g k = ∑' k : ℕ, (g₁ k + g₂ k) := tsum_congr hg_eq
    _ = ∑' k : ℕ, g₁ k + ∑' k : ℕ, g₂ k := (hsg φ₁).tsum_add (hsg φ₂)
    _ = ∑' n : ℕ, g (φ₁ n) + ∑' n : ℕ, g (φ₂ n) := by rw [hts φ₁ hφ₁, hts φ₂ hφ₂]
    _ = ∑' n : ℕ, (g (φ₁ n) + g (φ₂ n)) :=
      (((hgn.comp_injective hφ₁).of_norm).tsum_add ((hgn.comp_injective hφ₂).of_norm)).symm

/-- Exact inner product formula `inner ℂ (neklyudovVec ω hω m μ hmem) f`. -/
theorem quot_inner_neklyudovVec {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n) (m : ℕ) (μ : ℂ)
    (hmem : Summable (fun n ↦ ‖μ‖ ^ (2 * n) / ω ((2 * m + 1) * 2 ^ n)) ∧
      Summable (fun n ↦ ‖μ‖ ^ (2 * n) / ω ((6 * m + 4) * 2 ^ n)))
    (f : WeightedBergmanQuotient ω hω) :
    inner ℂ (neklyudovVec ω hω m μ hmem) f =
      if m = 0 then
        ∑' n : ℕ, (quotCoeff ω hω f (2 ^ (n + 2)) / (ω (2 ^ (n + 2)) : ℂ)) * (star μ) ^ n
      else
        ∑' n : ℕ, (quotCoeff ω hω f ((6 * m + 4) * 2 ^ n) / (ω ((6 * m + 4) * 2 ^ n) : ℂ) -
          quotCoeff ω hω f ((2 * m + 1) * 2 ^ n) / (ω ((2 * m + 1) * 2 ^ n) : ℂ)) *
            (star μ) ^ n := by
  rw [quot_inner_eq_tsum ω hω]; simp_rw [quotCoeff_neklyudovVec]; split_ifs with hm0
  · subst hm0
    have hinj : Function.Injective (fun n : ℕ ↦ 2 ^ (n + 2)) := fun a b hab ↦ by
      have := Nat.pow_right_injective (by norm_num : 2 ≤ 2) hab; omega
    rw [tsum_eq_tsum_comp_of_support hinj fun k hk ↦ by
      rw [neklyudovCoeff_zero_eq_zero μ (fun n heq ↦ hk ⟨n, heq.symm⟩)]; simp]
    exact tsum_congr fun n ↦ by rw [neklyudovCoeff_zero_pow, star_pow]; ring
  · have hm : 1 ≤ m := by omega
    have hgn : Summable fun k ↦
        ‖star (neklyudovCoeff m μ k) * quotCoeff ω hω f k / (ω k : ℂ)‖ := by
      refine (((quot_summable_norm_sq_div ω hω (neklyudovVec ω hω m μ hmem)).add
        (quot_summable_norm_sq_div ω hω f)).div_const 2).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      simp only [quotCoeff_neklyudovVec, norm_div, norm_mul, norm_star,
        Complex.norm_of_nonneg (hω k).le]
      have hωpos := hω k
      have h2ab : 2 * (‖neklyudovCoeff m μ k‖ * ‖quotCoeff ω hω f k‖) ≤
          ‖neklyudovCoeff m μ k‖ ^ 2 + ‖quotCoeff ω hω f k‖ ^ 2 := by
        nlinarith [sq_nonneg (‖neklyudovCoeff m μ k‖ - ‖quotCoeff ω hω f k‖)]
      calc ‖neklyudovCoeff m μ k‖ * ‖quotCoeff ω hω f k‖ / ω k
          = 2 * (‖neklyudovCoeff m μ k‖ * ‖quotCoeff ω hω f k‖) / (2 * ω k) := by
            field_simp [hωpos.ne']
        _ ≤ (‖neklyudovCoeff m μ k‖ ^ 2 + ‖quotCoeff ω hω f k‖ ^ 2) / (2 * ω k) :=
            div_le_div_of_nonneg_right h2ab (by positivity)
        _ = (‖neklyudovCoeff m μ k‖ ^ 2 / ω k + ‖quotCoeff ω hω f k‖ ^ 2 / ω k) / 2 := by
            field_simp [hωpos.ne']
    rw [tsum_disjoint_ranges_eq_add
      (strictMono_mul_two_pow (by omega : 1 ≤ 6 * m + 4)).injective
      (strictMono_mul_two_pow (by omega : 1 ≤ 2 * m + 1)).injective
      (neklyudov_exponents_disjoint hm) (fun k h1 h2 ↦ by
        rw [neklyudovCoeff_pos_eq_zero hm μ (fun n heq ↦ h1 ⟨n, heq.symm⟩)
          (fun n heq ↦ h2 ⟨n, heq.symm⟩)]; simp) hgn]
    exact tsum_congr fun n ↦ by
      simp only [neklyudovCoeff_pos_left hm, neklyudovCoeff_pos_right hm, star_neg, star_pow]; ring

private lemma two_mul_sq_le_two_pow_two_mul (M : ℕ) : 2 * M ^ 2 ≤ 2 ^ (2 * M) := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · norm_num
    · calc 2 * (M + 1) ^ 2 ≤ 4 * (2 * M ^ 2) := by nlinarith
        _ ≤ 4 * 2 ^ (2 * M) := Nat.mul_le_mul_left 4 ih
        _ = 2 ^ (2 * (M + 1)) := by ring

private lemma mul_le_two_pow (M n : ℕ) (hn : 2 * M ≤ n) : M * n ≤ 2 ^ n := by
  induction n with
  | zero =>
    have hM0 : M = 0 := by omega
    subst hM0; simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp
    · by_cases hbase : n + 1 = 2 * M
      · rw [hbase, show M * (2 * M) = 2 * M ^ 2 by ring]
        exact two_mul_sq_le_two_pow_two_mul M
      · have ih' := ih (by omega)
        calc M * (n + 1) = M * n + M := by ring
          _ ≤ M * n + M * n := Nat.add_le_add_left (Nat.le_mul_of_pos_right M (by omega)) _
          _ = 2 * (M * n) := by ring
          _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih'
          _ = 2 ^ (n + 1) := by ring

private lemma summable_norm_mul_pow_two_pow (μ : ℂ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {a : ℕ} (ha : 1 ≤ a) :
    Summable fun n : ℕ ↦ ‖μ‖ ^ n * r ^ (a * 2 ^ n) := by
  let c : ℝ := ‖μ‖ + 1
  have hc_pos : 0 < c := by positivity
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1) (2 * c)⁻¹
      (by positivity))
  have hMrM : r ^ M ≤ (2 * c)⁻¹ := by
    have hdist := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr0 M)] at hdist
    exact hdist.le
  rw [← summable_nat_add_iff (2 * M)]
  refine (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).of_nonneg_of_le
    (fun n ↦ mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg hr0 _)) fun n ↦ ?_
  have hle : M * (n + 2 * M) ≤ a * 2 ^ (n + 2 * M) :=
    (mul_le_two_pow M (n + 2 * M) (by omega)).trans (Nat.le_mul_of_pos_left _ ha)
  have hr_pow : r ^ (a * 2 ^ (n + 2 * M)) ≤ ((2 * c)⁻¹) ^ (n + 2 * M) := by
    calc r ^ (a * 2 ^ (n + 2 * M))
        ≤ r ^ (M * (n + 2 * M)) := pow_le_pow_of_le_one hr0 hr1.le hle
      _ = (r ^ M) ^ (n + 2 * M) := pow_mul r M (n + 2 * M)
      _ ≤ ((2 * c)⁻¹) ^ (n + 2 * M) := pow_le_pow_left₀ (pow_nonneg hr0 M) hMrM (n + 2 * M)
  have hμ_pow : ‖μ‖ ^ (n + 2 * M) ≤ c ^ (n + 2 * M) :=
    pow_le_pow_left₀ (norm_nonneg μ) (by dsimp [c]; linarith) (n + 2 * M)
  calc ‖μ‖ ^ (n + 2 * M) * r ^ (a * 2 ^ (n + 2 * M))
      ≤ c ^ (n + 2 * M) * ((2 * c)⁻¹) ^ (n + 2 * M) :=
        mul_le_mul hμ_pow hr_pow (pow_nonneg hr0 _) (pow_nonneg hc_pos.le _)
    _ = (1 / 2 : ℝ) ^ (n + 2 * M) := by
        rw [← mul_pow]; congr 1; field_simp [hc_pos.ne']
    _ ≤ (1 / 2 : ℝ) ^ n :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

private lemma summable_mul_pow_two_pow_of_lt (μ : ℂ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {a : ℕ} (ha : 1 ≤ a) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) r) :
    Summable fun n : ℕ ↦ μ ^ n * w ^ (a * 2 ^ n) :=
  ((summable_norm_mul_pow_two_pow μ hr0 hr1 ha).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ by
      simp only [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw).le _)
        (pow_nonneg (norm_nonneg μ) n)).of_norm

private lemma differentiableOn_tsum_mul_pow_two_pow (μ : ℂ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {a : ℕ} (ha : 1 ≤ a) :
    DifferentiableOn ℂ (fun w : ℂ ↦ ∑' n : ℕ, μ ^ n * w ^ (a * 2 ^ n))
      (Metric.ball (0 : ℂ) r) :=
  Complex.differentiableOn_tsum_of_summable_norm (summable_norm_mul_pow_two_pow μ hr0 hr1 ha)
    (fun n ↦ ((differentiable_const (μ ^ n)).mul (differentiable_pow (a * 2 ^ n))).differentiableOn)
    isOpen_ball fun n w hw ↦ by
      simp only [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw).le _)
        (pow_nonneg (norm_nonneg μ) n)

/-- For every `m : ℕ` and `μ : ℂ`, the Neklyudov function `neklyudovFun m μ` is holomorphic on
the open unit disk `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_neklyudovFun (m : ℕ) (μ : ℂ) :
    DifferentiableOn ℂ (neklyudovFun m μ) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  obtain ⟨r, hr0, hr1, hzr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ z ∈ Metric.ball (0 : ℂ) r :=
    ⟨(‖z‖ + 1) / 2, by positivity, by rw [mem_ball_zero_iff] at hz; linarith,
      by rw [mem_ball_zero_iff] at hz ⊢; linarith⟩
  have hdiff_r : DifferentiableOn ℂ (neklyudovFun m μ) (Metric.ball (0 : ℂ) r) := by
    by_cases hm0 : m = 0
    · subst hm0
      refine (differentiableOn_tsum_mul_pow_two_pow μ hr0 hr1 (a := 4) (by norm_num)).congr
        fun w _ ↦ ?_
      rw [neklyudovFun_def, ite_eq_left rfl]
      exact tsum_congr fun n ↦ by rw [show 2 ^ (n + 2) = 4 * 2 ^ n by ring]
    · have h1 := differentiableOn_tsum_mul_pow_two_pow μ hr0 hr1 (a := 6 * m + 4) (by omega)
      have h2 := differentiableOn_tsum_mul_pow_two_pow μ hr0 hr1 (a := 2 * m + 1) (by omega)
      refine (h1.sub h2).congr fun w hw ↦ ?_
      rw [neklyudovFun_def, ite_eq_right hm0]
      have hs1 := summable_mul_pow_two_pow_of_lt μ hr0 hr1 (a := 6 * m + 4) (by omega) hw
      have hs2 := summable_mul_pow_two_pow_of_lt μ hr0 hr1 (a := 2 * m + 1) (by omega) hw
      rw [Pi.sub_apply, ← hs1.tsum_sub hs2]
      exact tsum_congr fun n ↦ mul_sub _ _ _
  exact (hdiff_r.differentiableAt (isOpen_ball.mem_nhds hzr)).differentiableWithinAt

/-- For a disk-analytic weight `ω > 0`, the disk realization `evalDisk` of the orthogonal
representative of `neklyudovVec ω hω m μ hmem` agrees with `neklyudovFun m μ` on `ball 0 1`. -/
theorem evalDisk_neklyudovVec {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n) (hA : IsDiskAnalyticWeight ω)
    (m : ℕ) (μ : ℂ)
    (hmem : Summable (fun n ↦ ‖μ‖ ^ (2 * n) / ω ((2 * m + 1) * 2 ^ n)) ∧
      Summable (fun n ↦ ‖μ‖ ^ (2 * n) / ω ((6 * m + 4) * 2 ^ n)))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    WeightedBergmanSpace.evalDisk ω
      (quotientEquivOrthogonal ω hω (neklyudovVec ω hω m μ hmem) : WeightedBergmanSpace ω) z =
      neklyudovFun m μ z := by
  have hgn : Summable fun k : ℕ ↦ ‖neklyudovCoeff m μ k * z ^ k‖ := by
    have hsum := WeightedBergmanSpace.summable_norm_evalDisk hω hA
      (quotientEquivOrthogonal ω hω (neklyudovVec ω hω m μ hmem) : WeightedBergmanSpace ω) hz
    simpa only [← quotCoeff_def, quotCoeff_neklyudovVec] using hsum
  rw [WeightedBergmanSpace.evalDisk_def]
  simp_rw [← quotCoeff_def, quotCoeff_neklyudovVec]
  by_cases hm0 : m = 0
  · subst hm0
    rw [neklyudovFun_def, ite_eq_left rfl]
    have hinj : Function.Injective (fun n : ℕ ↦ 2 ^ (n + 2)) := fun a b hab ↦ by
      have := Nat.pow_right_injective (by norm_num : 2 ≤ 2) hab; omega
    rw [tsum_eq_tsum_comp_of_support hinj fun k hk ↦ by
      rw [neklyudovCoeff_zero_eq_zero μ (fun n heq ↦ hk ⟨n, heq.symm⟩), zero_mul]]
    exact tsum_congr fun n ↦ by rw [neklyudovCoeff_zero_pow]
  · have hm : 1 ≤ m := by omega
    rw [neklyudovFun_def, ite_eq_right hm0]
    rw [tsum_disjoint_ranges_eq_add
      (strictMono_mul_two_pow (by omega : 1 ≤ 6 * m + 4)).injective
      (strictMono_mul_two_pow (by omega : 1 ≤ 2 * m + 1)).injective
      (neklyudov_exponents_disjoint hm)
      (fun k h1 h2 ↦ by
        rw [neklyudovCoeff_pos_eq_zero hm μ (fun n heq ↦ h1 ⟨n, heq.symm⟩)
          (fun n heq ↦ h2 ⟨n, heq.symm⟩), zero_mul])
      hgn]
    exact tsum_congr fun n ↦ by
      rw [neklyudovCoeff_pos_left hm, neklyudovCoeff_pos_right hm]; ring

/-- For the classical Bergman weight, the `bergmanToDiskBergman` image of the orthogonal
representative of `neklyudovVec` agrees with `neklyudovFun m μ` on `ball 0 1`. -/
theorem bergmanToDiskBergman_neklyudovVec (m : ℕ) {μ : ℂ} (hμ : ‖μ‖ < Real.sqrt 2)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (bergmanToDiskBergman
      (quotientEquivOrthogonal bergmanWeight bergmanWeight_pos
        (neklyudovVec bergmanWeight bergmanWeight_pos m μ
          (neklyudovMem_bergmanWeight m hμ)) : WeightedBergmanSpace bergmanWeight)) z =
      neklyudovFun m μ z := by
  rw [bergmanToDiskBergman_apply_of_mem hz]
  exact evalDisk_neklyudovVec bergmanWeight_pos isDiskAnalyticWeight_bergmanWeight m μ
    (neklyudovMem_bergmanWeight m hμ) hz

end Neklyudov

end Papers.arxiv_2303_03203
