module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Jafar, Omar Ajebbar, Elhoucien
   Elqorachi, "A Kannappan-sine addition law on semigroups", arXiv:2304.14146 (v1),
   https://arxiv.org/abs/2304.14146v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2304_14146.Defs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Preparatory Lemmas and Semigroup Functional Equation Prerequisites

This module formalizes the preparatory lemmas of Section 3 and the cited semigroup functional
equation prerequisites from Section 1 and Section 4 of Ahmed Jafar, Omar Ajebbar, and Elhoucien
Elqorachi, *A Kannappan-sine addition law on semigroups* (`arXiv:2304.14146v1`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2304_14146.exists_complex_sq_eq`: existence of complex square roots.
- `Papers.arxiv_2304_14146.linearIndependent_isExponential`: Dedekind's linear independence
  over `ℂ` of distinct exponential functions on an arbitrary semigroup.
- `Papers.arxiv_2304_14146.linearIndependent_fin_isExponential`: finite tuple specialization for
  `n` distinct exponential functions `χ₁, ..., χₙ : S → ℂ`.
- `Papers.arxiv_2304_14146.linearIndependent_mul_additive_pair`: linear independence over `ℂ` of
  `{χ * A, χ}` on `S \ I_χ` for an exponential function `χ` and non-zero additive `A`.
- `Papers.arxiv_2304_14146.isKannappanAddLaw_iff`: classification of solutions of
  `f (x * y * z₀) = f x + f y` as `f x = A x + A z₀` with `A` additive.
- `Papers.arxiv_2304_14146.isKannappanMulLaw_iff_of_ne_zero`: Stetkær's classification of
  non-zero solutions of `f (x * y * z₀) = f x * f y` as `f = χ z₀ • χ` with `χ` exponential and
  `χ z₀ ≠ 0`.
- `Papers.arxiv_2304_14146.isSineAddLaw_of_linearIndependent`: Ebanks' classification of
  linearly independent solutions of the sine addition law `u (x * y) = u x * v y + v x * u y`.

## Source correspondence

- **Section 1, Eq. (1.3)** (`\label{7}`, `\cite[Proposition 16]{i}`, lines 98–106):
  `isKannappanMulLaw_iff_of_ne_zero`.
- **Section 3, Lemma 3.1(a)** (`\label{ui}`, lines 173–177):
  `linearIndependent_isExponential`, `linearIndependent_fin_isExponential`.
- **Section 3, Lemma 3.1(b)** (`\label{ui}`, line 178):
  `linearIndependent_mul_additive_pair`.
- **Section 3, Lemma 3.2** (`\label{hh}`, lines 190–220):
  `isKannappanAddLaw_iff`.
- **Section 4, Proof of Theorem 4.4** (`\cite[Theorem 4.1(b)]{g}`, lines 580–589, 630–637):
  `isSineAddLaw_of_linearIndependent`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_14146

section ComplexSquareRoot

/-- Every complex number `w : ℂ` admits a complex square root `c : ℂ` satisfying `c ^ 2 = w`. -/
theorem exists_complex_sq_eq (w : ℂ) : ∃ c : ℂ, c ^ 2 = w := by
  let r : ℝ := √(w.re ^ 2 + w.im ^ 2)
  have hnonneg : 0 ≤ w.re ^ 2 + w.im ^ 2 := by positivity
  have hr2 : r ^ 2 = w.re ^ 2 + w.im ^ 2 := Real.sq_sqrt hnonneg
  have hre_sq : w.re ^ 2 ≤ w.re ^ 2 + w.im ^ 2 := le_add_of_nonneg_right (sq_nonneg w.im)
  have hle : -r ≤ w.re ∧ w.re ≤ r := abs_le.1 (Real.abs_le_sqrt hre_sq)
  have ha_nonneg : 0 ≤ (r + w.re) / 2 := by linarith
  have hb_nonneg : 0 ≤ (r - w.re) / 2 := by linarith
  let a : ℝ := √((r + w.re) / 2)
  let b : ℝ := √((r - w.re) / 2)
  have ha2 : a ^ 2 = (r + w.re) / 2 := Real.sq_sqrt ha_nonneg
  have hb2 : b ^ 2 = (r - w.re) / 2 := Real.sq_sqrt hb_nonneg
  have h2ab_nonneg : 0 ≤ 2 * a * b :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have h2ab_sq : (2 * a * b) ^ 2 = w.im ^ 2 := by
    calc
      (2 * a * b) ^ 2 = 4 * a ^ 2 * b ^ 2 := by ring
      _ = 4 * ((r + w.re) / 2) * ((r - w.re) / 2) := by rw [ha2, hb2]
      _ = r ^ 2 - w.re ^ 2 := by ring
      _ = w.im ^ 2 := by rw [hr2]; ring
  have h2ab_abs : 2 * a * b = |w.im| := by
    calc
      2 * a * b = √((2 * a * b) ^ 2) := (Real.sqrt_sq h2ab_nonneg).symm
      _ = √(w.im ^ 2) := by rw [h2ab_sq]
      _ = |w.im| := Real.sqrt_sq_eq_abs w.im
  by_cases hw : 0 ≤ w.im
  · refine ⟨⟨a, b⟩, Complex.ext ?_ ?_⟩
    · simp only [sq, Complex.mul_re]
      calc
        a * a - b * b = a ^ 2 - b ^ 2 := by ring
        _ = (r + w.re) / 2 - (r - w.re) / 2 := by rw [ha2, hb2]
        _ = w.re := by ring
    · simp only [sq, Complex.mul_im]
      calc
        a * b + b * a = 2 * a * b := by ring
        _ = |w.im| := h2ab_abs
        _ = w.im := abs_of_nonneg hw
  · refine ⟨⟨a, -b⟩, Complex.ext ?_ ?_⟩
    · simp only [sq, Complex.mul_re]
      calc
        a * a - -b * -b = a ^ 2 - b ^ 2 := by ring
        _ = (r + w.re) / 2 - (r - w.re) / 2 := by rw [ha2, hb2]
        _ = w.re := by ring
    · simp only [sq, Complex.mul_im]
      calc
        a * -b + -b * a = -(2 * a * b) := by ring
        _ = -|w.im| := by rw [h2ab_abs]
        _ = w.im := by rw [abs_of_neg (not_le.1 hw), neg_neg]

end ComplexSquareRoot

section LinearIndependence

variable {S : Type*} [Semigroup S]

private lemma exists_ne_zero_of_ne_zero {α : Type*} {f : α → ℂ} (hf : f ≠ 0) :
    ∃ x : α, f x ≠ 0 := by
  simpa [funext_iff] using hf

private lemma linearIndependent_finset_isExponential {ι : Type*}
    {χ : ι → S → ℂ} (hχ : ∀ i, IsExponential (χ i)) (hinj : Function.Injective χ) :
    ∀ s : Finset ι, LinearIndependent ℂ (fun i : s ↦ χ i.1) := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Fintype.linearIndependent_iff]
    intro g _ i
    exact False.elim (Finset.notMem_empty i.1 i.2)
  | @insert a s ha ih =>
    rw [Fintype.linearIndependent_iff] at ih ⊢
    intro g hsum i
    have hmul_sum : ∀ x y : S, ∑ j : ↥(insert a s), g j * χ j.1 (x * y) = 0 := fun x y ↦ by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hsum (x * y)
    have hsplit : ∀ (f : ↥(insert a s) → ℂ),
        ∑ j : ↥(insert a s), f j =
          f ⟨a, Finset.mem_insert_self a s⟩ +
            ∑ j : s, f ⟨j.1, Finset.mem_insert_of_mem j.2⟩ := by
      intro f
      let f₀ : ι → ℂ := fun k ↦ if hk : k ∈ insert a s then f ⟨k, hk⟩ else 0
      have h1 : ∑ j : ↥(insert a s), f j = ∑ k ∈ insert a s, f₀ k := by
        refine Eq.trans ?_ (Finset.sum_coe_sort (insert a s) f₀)
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [f₀]
        simp [j.2]
      have h2 : ∑ j : s, f ⟨j.1, Finset.mem_insert_of_mem j.2⟩ = ∑ k ∈ s, f₀ k := by
        refine Eq.trans ?_ (Finset.sum_coe_sort s f₀)
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [f₀]
        simp [Finset.mem_insert_of_mem j.2]
      rw [h1, h2, Finset.sum_insert ha]
      dsimp only [f₀]
      simp [Finset.mem_insert_self a s]
    have hga : g ⟨a, Finset.mem_insert_self a s⟩ = 0 := by
      by_contra hga0
      have hdiff : ∀ y : S,
          ∑ j : s,
            (g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ * (χ j.1 y - χ a y)) • χ j.1 = 0 := by
        intro y
        ext x
        have h1 := hmul_sum x y
        have h2 := congrFun hsum x
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2 ⊢
        rw [hsplit] at h1 h2
        have hrel :
            ∑ j : s, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ *
              (χ j.1 (x * y) - χ a y * χ j.1 x) = 0 := by
          calc
            ∑ j : s, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ *
                (χ j.1 (x * y) - χ a y * χ j.1 x) =
                (g ⟨a, Finset.mem_insert_self a s⟩ * χ a (x * y) +
                  ∑ j : s, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ * χ j.1 (x * y)) -
                χ a y * (g ⟨a, Finset.mem_insert_self a s⟩ * χ a x +
                  ∑ j : s, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ * χ j.1 x) := by
              rw [(hχ a).1 x y, mul_add, Finset.mul_sum]
              have hsub :
                  ∑ j : s, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ *
                      (χ j.1 (x * y) - χ a y * χ j.1 x) =
                    (∑ j : s, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ * χ j.1 (x * y)) -
                      ∑ j : s, χ a y * (g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ * χ j.1 x) := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
              rw [hsub]
              ring
            _ = 0 - χ a y * 0 := by rw [h1, h2]
            _ = 0 := by ring
        calc
          ∑ j : s, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ * (χ j.1 y - χ a y) * χ j.1 x =
              ∑ j : s, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ *
                (χ j.1 (x * y) - χ a y * χ j.1 x) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [(hχ j.1).1 x y]
            ring
          _ = 0 := hrel
      have hsub_zero : ∀ j : s, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ = 0 := by
        intro j
        have hne : χ j.1 ≠ χ a := fun heq ↦ ha (hinj heq ▸ j.2)
        obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 hne
        have hj0 := ih (fun k : s ↦ g ⟨k.1, Finset.mem_insert_of_mem k.2⟩ * (χ k.1 y₀ - χ a y₀))
          (hdiff y₀) j
        exact (mul_eq_zero.1 hj0).resolve_right (sub_ne_zero.2 hy₀)
      have ha_term : g ⟨a, Finset.mem_insert_self a s⟩ • χ a = 0 := by
        ext x
        have h2 := congrFun hsum x
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2 ⊢
        rw [hsplit] at h2
        have hrest : ∑ j : s, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ * χ j.1 x = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [hsub_zero j, zero_mul]
        rw [hrest, add_zero] at h2
        exact h2
      obtain ⟨x₀, hx₀⟩ := exists_ne_zero_of_ne_zero (hχ a).2
      have hx₀' := congrFun ha_term x₀
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx₀'
      exact hga0 ((mul_eq_zero.1 hx₀').resolve_right hx₀)
    rcases Finset.mem_insert.1 i.2 with hia | his
    · have hi_eq : i = ⟨a, Finset.mem_insert_self a s⟩ := Subtype.ext hia
      rwa [hi_eq]
    · have hsum_s : ∑ j : s, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • χ j.1 = 0 := by
        ext x
        have h2 := congrFun hsum x
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2 ⊢
        rw [hsplit, hga, zero_mul, zero_add] at h2
        exact h2
      have hi_eq : i = ⟨i.1, Finset.mem_insert_of_mem his⟩ := Subtype.ext rfl
      rw [hi_eq]
      exact ih (fun j : s ↦ g ⟨j.1, Finset.mem_insert_of_mem j.2⟩) hsum_s ⟨i.1, his⟩

/-- Distinct exponential functions on an arbitrary semigroup `S` are linearly independent over `ℂ`
(Dedekind's lemma). -/
theorem linearIndependent_isExponential {ι : Type*} {χ : ι → S → ℂ}
    (hχ : ∀ i, IsExponential (χ i)) (hinj : Function.Injective χ) :
    LinearIndependent ℂ χ := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum i hi
  let g' : ↥s → ℂ := fun j ↦ g j.1
  have hsum' : ∑ j : ↥s, g' j • χ j.1 = 0 := by
    rw [← Finset.sum_coe_sort s (fun k ↦ g k • χ k)] at hsum
    exact hsum
  exact Fintype.linearIndependent_iff.1
    (linearIndependent_finset_isExponential hχ hinj s) g' hsum' ⟨i, hi⟩

/-- Any `n` distinct exponential functions `χ : Fin n → S → ℂ` on a semigroup `S` are linearly
independent over `ℂ`. -/
theorem linearIndependent_fin_isExponential {n : ℕ} {χ : Fin n → S → ℂ}
    (hχ : ∀ i, IsExponential (χ i)) (hinj : Function.Injective χ) :
    LinearIndependent ℂ χ :=
  linearIndependent_isExponential hχ hinj

/-- Two distinct exponential functions `χ₁, χ₂ : S → ℂ` are linearly independent over `ℂ`. -/
theorem linearIndependent_pair_isExponential {χ₁ χ₂ : S → ℂ}
    (hχ₁ : IsExponential χ₁) (hχ₂ : IsExponential χ₂) (hne : χ₁ ≠ χ₂) :
    LinearIndependent ℂ ![χ₁, χ₂] := by
  refine linearIndependent_fin_isExponential (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · fin_cases i <;> assumption
  · fin_cases i <;> fin_cases j <;> simp_all

/-- Pairwise linear independence over `ℂ` characterized by vanishing of linear combinations. -/
theorem linearIndependent_pair_iff_comb {α : Type*} {u v : α → ℂ} :
    LinearIndependent ℂ ![u, v] ↔ ∀ a b : ℂ, a • u + b • v = 0 → a = 0 ∧ b = 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h a b hab
    have hsum : ∑ i : Fin 2, (![a, b] i) • (![u, v] i) = 0 := by
      simpa [Fin.sum_univ_two] using hab
    have h0 := h ![a, b] hsum 0
    have h1 := h ![a, b] hsum 1
    exact ⟨h0, h1⟩
  · intro h g hsum i
    have hab : g 0 • u + g 1 • v = 0 := by
      simpa [Fin.sum_univ_two] using hsum
    fin_cases i
    · exact (h (g 0) (g 1) hab).1
    · exact (h (g 0) (g 1) hab).2

/-- If `χ : S → ℂ` is exponential and `A : S \ I_χ → ℂ` is a non-zero additive function on the
non-zero subsemigroup `S \ I_χ`, then `{χ * A, χ}` is linearly independent over `ℂ` on
`S \ I_χ`. -/
theorem linearIndependent_mul_additive_pair {χ : S → ℂ} (hχ : IsExponential χ)
    {A : ↥(nonZeroSubsemigroup χ hχ.1) → ℂ} (hA : IsAdditive A) (hA0 : A ≠ 0) :
    LinearIndependent ℂ ![fun u : ↥(nonZeroSubsemigroup χ hχ.1) ↦ χ u.1 * A u,
      fun u : ↥(nonZeroSubsemigroup χ hχ.1) ↦ χ u.1] := by
  rw [linearIndependent_pair_iff_comb]
  intro c₁ c₂ hcomb
  obtain ⟨u₀, hu₀⟩ := exists_ne_zero_of_ne_zero hA0
  have hval : ∀ u : ↥(nonZeroSubsemigroup χ hχ.1), c₁ * A u + c₂ = 0 := by
    intro u
    have hu : χ u.1 ≠ 0 := notMem_zeroIdeal_iff.1 ((mem_nonZeroSubsemigroup_iff hχ.1).1 u.2)
    have h0 := congrFun hcomb u
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    have hfac : χ u.1 * (c₁ * A u + c₂) = 0 := by
      calc
        χ u.1 * (c₁ * A u + c₂) = c₁ * (χ u.1 * A u) + c₂ * χ u.1 := by ring
        _ = 0 := h0
    exact (mul_eq_zero.1 hfac).resolve_left hu
  have h1 := hval u₀
  have h2 := hval (u₀ * u₀)
  have hA2 : A (u₀ * u₀) = 2 * A u₀ := by
    rw [isAdditive_iff.1 hA u₀ u₀]
    ring
  rw [hA2] at h2
  have hc1A : c₁ * A u₀ = 0 := by
    calc
      c₁ * A u₀ = (c₁ * (2 * A u₀) + c₂) - (c₁ * A u₀ + c₂) := by ring
      _ = 0 - 0 := by rw [h2, h1]
      _ = 0 := sub_self 0
  have hc1 : c₁ = 0 := (mul_eq_zero.1 hc1A).resolve_right hu₀
  have hc2 : c₂ = 0 := by
    rw [hc1, zero_mul, zero_add] at h1
    exact h1
  exact ⟨hc1, hc2⟩

end LinearIndependence

section KannappanAdditiveAndMultiplicative

variable {S : Type*} [Semigroup S]

/-- A complex-valued function `f : S → ℂ` satisfies `f (x * y * z₀) = f x + f y` for all
`x, y : S` if and only if there exists an additive function `A : S → ℂ` such that
`f x = A x + A z₀` for all `x : S`. -/
theorem isKannappanAddLaw_iff_exists_isAdditive {z₀ : S} {f : S → ℂ} :
    IsKannappanAddLaw z₀ f ↔ ∃ A : S → ℂ, IsAdditive A ∧ ∀ x : S, f x = A x + A z₀ := by
  constructor
  · intro hf
    rw [isKannappanAddLaw_iff] at hf
    have hadd_shift : ∀ x y : S, f (x * y) = f x + f y + (f z₀ - f (z₀ * z₀)) := by
      intro x y
      have h1 : f ((x * y) * (z₀ * z₀) * z₀) = f (x * y) + f (z₀ * z₀) := hf (x * y) (z₀ * z₀)
      have h2 : f ((x * y * z₀) * z₀ * z₀) = f x + f y + f z₀ := by
        rw [hf (x * y * z₀) z₀, hf x y]
      have hassoc : (x * y) * (z₀ * z₀) * z₀ = (x * y * z₀) * z₀ * z₀ := by
        simp only [mul_assoc]
      rw [hassoc, h2] at h1
      calc
        f (x * y) = (f (x * y) + f (z₀ * z₀)) - f (z₀ * z₀) := by ring
        _ = (f x + f y + f z₀) - f (z₀ * z₀) := by rw [h1]
        _ = f x + f y + (f z₀ - f (z₀ * z₀)) := by ring
    let A : S → ℂ := fun x ↦ f x + (f z₀ - f (z₀ * z₀))
    have hA : IsAdditive A := by
      rw [isAdditive_iff]
      intro x y
      dsimp only [A]
      rw [hadd_shift x y]
      ring
    have hAz₀ : A z₀ = -(f z₀ - f (z₀ * z₀)) := by
      have h0 : 0 = f (z₀ * z₀ * z₀) - f z₀ - f z₀ := by
        rw [hf z₀ z₀]
        ring
      have hA_expand : f (z₀ * z₀ * z₀) - f z₀ - f z₀ = A z₀ + (f z₀ - f (z₀ * z₀)) := by
        have hstep1 := isAdditive_iff.1 hA (z₀ * z₀) z₀
        have hstep2 := isAdditive_iff.1 hA z₀ z₀
        dsimp only [A] at hstep1 hstep2 ⊢
        calc
          f (z₀ * z₀ * z₀) - f z₀ - f z₀ =
              (f (z₀ * z₀ * z₀) + (f z₀ - f (z₀ * z₀))) - (f z₀ + (f z₀ - f (z₀ * z₀))) -
                (f z₀ + (f z₀ - f (z₀ * z₀))) + (f z₀ - f (z₀ * z₀)) := by ring
          _ = ((f (z₀ * z₀) + (f z₀ - f (z₀ * z₀))) + (f z₀ + (f z₀ - f (z₀ * z₀)))) -
                (f z₀ + (f z₀ - f (z₀ * z₀))) - (f z₀ + (f z₀ - f (z₀ * z₀))) +
                (f z₀ - f (z₀ * z₀)) := by rw [hstep1]
          _ = ((f z₀ + (f z₀ - f (z₀ * z₀))) + (f z₀ + (f z₀ - f (z₀ * z₀))) +
                (f z₀ + (f z₀ - f (z₀ * z₀)))) -
                (f z₀ + (f z₀ - f (z₀ * z₀))) - (f z₀ + (f z₀ - f (z₀ * z₀))) +
                (f z₀ - f (z₀ * z₀)) := by rw [hstep2]
          _ = (f z₀ + (f z₀ - f (z₀ * z₀))) + (f z₀ - f (z₀ * z₀)) := by ring
      rw [hA_expand] at h0
      calc
        A z₀ = (A z₀ + (f z₀ - f (z₀ * z₀))) - (f z₀ - f (z₀ * z₀)) := by ring
        _ = 0 - (f z₀ - f (z₀ * z₀)) := by rw [← h0]
        _ = -(f z₀ - f (z₀ * z₀)) := zero_sub _
    refine ⟨A, hA, fun x ↦ ?_⟩
    rw [hAz₀]
    dsimp only [A]
    ring
  · rintro ⟨A, hA, hf⟩
    rw [isKannappanAddLaw_iff]
    intro x y
    rw [hf (x * y * z₀), hf x, hf y, isAdditive_iff.1 hA (x * y) z₀, isAdditive_iff.1 hA x y]
    ring

/-- Stetkær's classification of non-zero solutions of `f (x * y * z₀) = f x * f y`: a non-zero
function `f : S → ℂ` satisfies `IsKannappanMulLaw z₀ f` if and only if `f = χ z₀ • χ` for some
exponential function `χ : S → ℂ` with `χ z₀ ≠ 0`. -/
theorem isKannappanMulLaw_iff_of_ne_zero {z₀ : S} {f : S → ℂ} (hf0 : f ≠ 0) :
    IsKannappanMulLaw z₀ f ↔
      ∃ χ : S → ℂ, IsExponential χ ∧ χ z₀ ≠ 0 ∧ f = (χ z₀) • χ := by
  constructor
  · intro hf
    rw [isKannappanMulLaw_iff] at hf
    obtain ⟨x₀, hx₀⟩ := exists_ne_zero_of_ne_zero hf0
    have hfz₀ : f z₀ ≠ 0 := by
      intro hz0
      have h1 : f (x₀ * x₀ * (z₀ * z₀)) = 0 := by
        have hassoc : x₀ * x₀ * (z₀ * z₀) = (x₀ * x₀ * z₀) * z₀ := by simp only [mul_assoc]
        rw [hassoc, show (x₀ * x₀ * z₀) * z₀ = (x₀ * x₀) * z₀ * z₀ by simp only [mul_assoc],
          hf (x₀ * x₀) z₀, hz0, mul_zero]
      have h2 : f (z₀ * x₀) = 0 := by
        have hassoc : (x₀ * x₀ * (z₀ * z₀)) * x₀ * z₀ = (x₀ * x₀ * z₀) * (z₀ * x₀) * z₀ := by
          simp only [mul_assoc]
        have heq := hf (x₀ * x₀ * (z₀ * z₀)) x₀
        rw [h1, zero_mul, hassoc, hf (x₀ * x₀ * z₀) (z₀ * x₀), hf x₀ x₀] at heq
        exact (mul_eq_zero.1 heq).resolve_left (mul_ne_zero hx₀ hx₀)
      have h3 : f ((x₀ * x₀ * z₀) * (x₀ * x₀ * z₀) * z₀) = 0 := by
        have hassoc : (x₀ * x₀ * z₀) * (x₀ * x₀ * z₀) * z₀ =
            (x₀ * x₀) * ((z₀ * x₀) * x₀ * z₀) * z₀ := by
          simp only [mul_assoc]
        rw [hassoc, hf (x₀ * x₀) ((z₀ * x₀) * x₀ * z₀), hf (z₀ * x₀) x₀, h2, zero_mul, mul_zero]
      rw [hf (x₀ * x₀ * z₀) (x₀ * x₀ * z₀), hf x₀ x₀] at h3
      exact mul_ne_zero (mul_ne_zero hx₀ hx₀) (mul_ne_zero hx₀ hx₀) h3
    have hmul_rel : ∀ x y : S, f (x * y) * f (z₀ * z₀) = f x * f y * f z₀ := by
      intro x y
      have h1 : f ((x * y) * (z₀ * z₀) * z₀) = f (x * y) * f (z₀ * z₀) := hf (x * y) (z₀ * z₀)
      have h2 : f ((x * y * z₀) * z₀ * z₀) = f x * f y * f z₀ := by
        rw [hf (x * y * z₀) z₀, hf x y]
      have hassoc : (x * y) * (z₀ * z₀) * z₀ = (x * y * z₀) * z₀ * z₀ := by
        simp only [mul_assoc]
      rw [hassoc, h2] at h1
      exact h1.symm
    have hsq_rel : f (z₀ * z₀) ^ 2 = f z₀ ^ 3 := by
      have h1 : f ((z₀ * z₀) * (z₀ * z₀) * z₀) = f (z₀ * z₀) ^ 2 := by
        rw [hf (z₀ * z₀) (z₀ * z₀), sq]
      have h2 : f (z₀ * (z₀ * z₀ * z₀) * z₀) = f z₀ ^ 3 := by
        rw [hf z₀ (z₀ * z₀ * z₀), hf z₀ z₀]
        ring
      have hassoc : (z₀ * z₀) * (z₀ * z₀) * z₀ = z₀ * (z₀ * z₀ * z₀) * z₀ := by
        simp only [mul_assoc]
      rw [hassoc, h2] at h1
      exact h1.symm
    have hfz₀2 : f (z₀ * z₀) ≠ 0 := by
      intro h0
      rw [h0, sq, zero_mul] at hsq_rel
      exact pow_ne_zero 3 hfz₀ hsq_rel.symm
    let c : ℂ := f (z₀ * z₀) / f z₀ ^ 2
    have hc : c ≠ 0 := div_ne_zero hfz₀2 (pow_ne_zero 2 hfz₀)
    let χ : S → ℂ := fun x ↦ c * f x
    have hχmul : IsMultiplicative χ := by
      rw [isMultiplicative_iff]
      intro x y
      dsimp only [χ, c]
      calc
        f (z₀ * z₀) / f z₀ ^ 2 * f (x * y) =
            (f (x * y) * f (z₀ * z₀)) / f z₀ ^ 2 := by ring
        _ = (f x * f y * f z₀) / f z₀ ^ 2 := by rw [hmul_rel x y]
        _ = (f x * f y * f z₀) * f z₀ ^ 3 / f z₀ ^ 5 := by field_simp [hfz₀]
        _ = (f x * f y * f z₀) * f (z₀ * z₀) ^ 2 / f z₀ ^ 5 := by rw [hsq_rel]
        _ = (f (z₀ * z₀) / f z₀ ^ 2 * f x) * (f (z₀ * z₀) / f z₀ ^ 2 * f y) := by
          field_simp [hfz₀]
    have hχ0 : χ ≠ 0 := by
      intro h0
      apply hf0
      ext x
      have hx := congrFun h0 x
      simp only [χ, Pi.zero_apply] at hx
      exact (mul_eq_zero.1 hx).resolve_left hc
    have hχz₀ : χ z₀ ≠ 0 := mul_ne_zero hc hfz₀
    have hf_eq : f = (χ z₀) • χ := by
      ext x
      simp only [χ, c, Pi.smul_apply, smul_eq_mul]
      calc
        f x = (f z₀ ^ 3 / f z₀ ^ 3) * f x := by field_simp [hfz₀]
        _ = (f (z₀ * z₀) ^ 2 / f z₀ ^ 3) * f x := by rw [hsq_rel]
        _ = f (z₀ * z₀) / f z₀ ^ 2 * f z₀ * (f (z₀ * z₀) / f z₀ ^ 2 * f x) := by
          field_simp [hfz₀]
    exact ⟨χ, ⟨hχmul, hχ0⟩, hχz₀, hf_eq⟩
  · rintro ⟨χ, hχ, _, rfl⟩
    rw [isKannappanMulLaw_iff]
    intro x y
    simp only [Pi.smul_apply, smul_eq_mul, isMultiplicative_iff.1 hχ.1 (x * y) z₀,
      isMultiplicative_iff.1 hχ.1 x y]
    ring

end KannappanAdditiveAndMultiplicative

section SineAdditionLaw

variable {S : Type*} [Semigroup S]

private lemma vincze_sine_coeff {u v : S → ℂ}
    (hu0 : u ≠ 0) (heq : ∀ x y : S, u (x * y) = u x * v y + v x * u y) :
    ∃ k : ℂ, ∀ x y : S, v (x * y) - v x * v y = k * u x * u y := by
  have hcross : ∀ x y z : S,
      u x * (v (y * z) - v y * v z) = u z * (v (x * y) - v x * v y) := by
    intro x y z
    have hassoc : u ((x * y) * z) = u (x * (y * z)) := by rw [mul_assoc]
    rw [heq (x * y) z, heq x y, heq x (y * z), heq y z] at hassoc
    calc
      u x * (v (y * z) - v y * v z) =
          (u x * v (y * z) + v x * (u y * v z + v y * u z)) -
            ((u x * v y + v x * u y) * v z + v (x * y) * u z) +
              u z * (v (x * y) - v x * v y) := by ring
      _ = u z * (v (x * y) - v x * v y) := by rw [hassoc]; ring
  obtain ⟨z₀, hz₀⟩ := exists_ne_zero_of_ne_zero hu0
  let ψ : S → ℂ := fun y ↦ (v (y * z₀) - v y * v z₀) / u z₀
  have hψ : ∀ x y : S, v (x * y) - v x * v y = u x * ψ y := by
    intro x y
    have h0 := hcross x y z₀
    dsimp only [ψ]
    calc
      v (x * y) - v x * v y = (u z₀ * (v (x * y) - v x * v y)) / u z₀ := by
        field_simp [hz₀]
      _ = (u x * (v (y * z₀) - v y * v z₀)) / u z₀ := by rw [← h0]
      _ = u x * ((v (y * z₀) - v y * v z₀) / u z₀) := by ring
  have hsym : ∀ y z : S, u y * ψ z = u z * ψ y := by
    intro y z
    have h0 := hcross z₀ y z
    rw [hψ y z, hψ z₀ y] at h0
    have h1 : u z₀ * (u y * ψ z) = u z₀ * (u z * ψ y) := by
      calc
        u z₀ * (u y * ψ z) = u z * (u z₀ * ψ y) := h0
        _ = u z₀ * (u z * ψ y) := by ring
    exact mul_left_cancel₀ hz₀ h1
  refine ⟨ψ z₀ / u z₀, fun x y ↦ ?_⟩
  rw [hψ x y]
  have hy := hsym y z₀
  calc
    u x * ψ y = (u x * (u z₀ * ψ y)) / u z₀ := by field_simp [hz₀]
    _ = (u x * (u y * ψ z₀)) / u z₀ := by rw [← hy]
    _ = (ψ z₀ / u z₀) * u x * u y := by ring

/-- Classification of linearly independent solutions `(u, v)` of the sine addition law
`u (x * y) = u x * v y + v x * u y` on an arbitrary semigroup `S`: either `u = c • (χ₁ - χ₂)` and
`v = (2 : ℂ)⁻¹ • (χ₁ + χ₂)` for two distinct exponential functions `χ₁ ≠ χ₂`, or `v = χ` is
exponential and `u (x * y) = u x * χ y + u y * χ x`. -/
theorem isSineAddLaw_of_linearIndependent {u v : S → ℂ}
    (hsol : IsSineAddLaw u v) (hlin : LinearIndependent ℂ ![u, v]) :
    (∃ (c : ℂ) (χ₁ χ₂ : S → ℂ), c ≠ 0 ∧ IsExponential χ₁ ∧ IsExponential χ₂ ∧ χ₁ ≠ χ₂ ∧
      u = c • (χ₁ - χ₂) ∧ v = ((2 : ℂ)⁻¹) • (χ₁ + χ₂)) ∨
    (∃ χ : S → ℂ, IsExponential χ ∧ v = χ ∧
      ∀ x y : S, u (x * y) = u x * χ y + u y * χ x) := by
  have hlin' := linearIndependent_pair_iff_comb.1 hlin
  have hu0 : u ≠ 0 := fun hu ↦ one_ne_zero (hlin' 1 0 (by simp [hu])).1
  have hv0 : v ≠ 0 := fun hv ↦ one_ne_zero (hlin' 0 1 (by simp [hv])).2
  have heq : ∀ x y : S, u (x * y) = u x * v y + v x * u y := fun x y ↦ by
    rw [isSineAddLaw_iff.1 hsol x y]
    ring
  obtain ⟨k, hk⟩ := vincze_sine_coeff hu0 heq
  by_cases hk0 : k = 0
  · have hvmul : IsMultiplicative v := by
      rw [isMultiplicative_iff]
      intro x y
      have h0 := hk x y
      rw [hk0, zero_mul, zero_mul, sub_eq_zero] at h0
      exact h0
    exact Or.inr ⟨v, ⟨hvmul, hv0⟩, rfl, fun x y ↦ by rw [heq x y]; ring⟩
  · obtain ⟨r, hr2⟩ := exists_complex_sq_eq k
    have hr0 : r ≠ 0 := fun hr ↦ hk0 (by rw [← hr2, hr]; ring)
    let χ₁ : S → ℂ := v + r • u
    let χ₂ : S → ℂ := v - r • u
    have hχ₁m : IsMultiplicative χ₁ := by
      rw [isMultiplicative_iff]
      intro x y
      simp only [χ₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc
        v (x * y) + r * u (x * y) =
            (v (x * y) - v x * v y) + v x * v y + r * (u x * v y + v x * u y) := by
          rw [heq x y]; ring
        _ = k * u x * u y + v x * v y + r * (u x * v y + v x * u y) := by rw [hk x y]
        _ = r ^ 2 * u x * u y + v x * v y + r * (u x * v y + v x * u y) := by rw [← hr2]
        _ = (v x + r * u x) * (v y + r * u y) := by ring
    have hχ₂m : IsMultiplicative χ₂ := by
      rw [isMultiplicative_iff]
      intro x y
      simp only [χ₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      calc
        v (x * y) - r * u (x * y) =
            (v (x * y) - v x * v y) + v x * v y - r * (u x * v y + v x * u y) := by
          rw [heq x y]; ring
        _ = k * u x * u y + v x * v y - r * (u x * v y + v x * u y) := by rw [hk x y]
        _ = r ^ 2 * u x * u y + v x * v y - r * (u x * v y + v x * u y) := by rw [← hr2]
        _ = (v x - r * u x) * (v y - r * u y) := by ring
    have hχ₁0 : χ₁ ≠ 0 := by
      intro h0
      have hcomb : r • u + (1 : ℂ) • v = 0 := by
        ext x
        have hx := congrFun h0 x
        simp only [χ₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
        calc
          r * u x + 1 * v x = v x + r * u x := by ring
          _ = 0 := hx
      exact one_ne_zero (hlin' r 1 hcomb).2
    have hχ₂0 : χ₂ ≠ 0 := by
      intro h0
      have hcomb : (-r) • u + (1 : ℂ) • v = 0 := by
        ext x
        have hx := congrFun h0 x
        simp only [χ₂, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply] at hx ⊢
        calc
          -r * u x + 1 * v x = v x - r * u x := by ring
          _ = 0 := hx
      exact one_ne_zero (hlin' (-r) 1 hcomb).2
    have hne : χ₁ ≠ χ₂ := by
      intro heq'
      have hcomb : (2 * r) • u + (0 : ℂ) • v = 0 := by
        ext x
        have hx := congrFun heq' x
        simp only [χ₁, χ₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply] at hx ⊢
        calc
          2 * r * u x + 0 * v x = (v x + r * u x) - (v x - r * u x) := by ring
          _ = 0 := sub_eq_zero.2 hx
      exact mul_ne_zero two_ne_zero hr0 (hlin' (2 * r) 0 hcomb).1
    refine Or.inl ⟨(2 * r)⁻¹, χ₁, χ₂, inv_ne_zero (mul_ne_zero two_ne_zero hr0),
      ⟨hχ₁m, hχ₁0⟩, ⟨hχ₂m, hχ₂0⟩, hne, ?_, ?_⟩
    · ext x
      simp only [χ₁, χ₂, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
      field_simp [hr0]
      ring
    · ext x
      simp only [χ₁, χ₂, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      ring

end SineAdditionLaw

end Papers.arxiv_2304_14146
