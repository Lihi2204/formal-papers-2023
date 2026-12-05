module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wágner Badilla-Céspedes, Abel Castorena,
   Daniel Duarte, "Higher Jacobian matrix of weighted homogeneous polynomials and derivation
   algebras", arXiv:2312.04677, https://arxiv.org/abs/2312.04677. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2312_04677.GradedDerivations
public import Papers.arxiv_2312_04677.HigherJacobian
public import Papers.arxiv_2312_04677.WeightedBounds

import Mathlib.Algebra.MvPolynomial.Derivation

/-!
# Non-existence of negative weight derivations on bivariate higher Nash algebras

This module proves the second main theorem of the paper: for a bivariate weighted homogeneous
polynomial `f ∈ ℂ[x_1, x_2]` of weight `(w_1, w_2)` and degree `d` defining an isolated
hypersurface singularity with `d ≥ 2 w_1 ≥ 2 w_2 > 0`, and for every `n ≥ 3`, the derivation
algebra `Der(ℂ[x_1, x_2] / ⟨f, 𝒥_n(f)⟩)` has no nonzero negative-weight derivations and is
therefore non-negatively graded.

## Main declarations

- `bivariate_isolated_singularity_exists_small_y_deg`, `bivariate_isolated_singularity_normal_form`,
  `pderiv_zero_ne_zero_of_isolated_singularity`: normal form and non-vanishing of `∂f/∂x_1` for
  bivariate isolated weighted homogeneous singularities.
- `higherNashDerivations_neg_eq_bot`, `higherNashDerivations_nonnegGraded`: main theorem on the
  non-existence of negative-weight derivations and non-negative grading of
  `Der(ℂ[x_1, x_2] / ⟨f, 𝒥_n(f)⟩)` for `n ≥ 3`.
- `degree_ge_two_weight_of_mem_cube`: automatic weight-degree bound `d ≥ 2 w_1` when
  `f ∈ ⟨x_1, x_2⟩^3`.
- `example_E6_nonnegGraded`: concrete non-vacuity instantiation on the weighted homogeneous
  isolated singularity `x_1^3 + x_2^4` with weight `(4, 3)` and degree `12`.

## Source correspondence

Corresponds to `arXiv:2312.04677`, Introduction (`theorem-main-2`) and Section 2
(`theorem-derivation` / Theorem 2.6, Remark 2.7, and the cited bivariate normal form Lemma 2.1 of
Chen–Xu–Yau 1995).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_04677

open MvPolynomial

/-! ### Bivariate isolated singularity normal form (Chen–Xu–Yau 1995, Lemma 2.1) -/

private theorem monomial_fin2_eq (α : Fin 2 →₀ ℕ) (c : ℂ) :
    MvPolynomial.monomial α c = C c * X 0 ^ α 0 * X 1 ^ α 1 := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fin.prod_univ_two,
    mul_assoc]

private theorem eval_monomial_e0_eq_zero_of_pos {α : Fin 2 →₀ ℕ} (h1 : 1 ≤ α 1) (c : ℂ) :
    MvPolynomial.eval ![1, 0] (MvPolynomial.monomial α c) = 0 := by
  rw [MvPolynomial.eval_monomial]
  have hprod : (α.prod fun i e ↦ (![(1 : ℂ), 0] i) ^ e) = 0 := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow, one_mul]
    exact zero_pow (by omega)
  rw [hprod, mul_zero]

/-- If `f ∈ ℂ[x_1, x_2]` defines an isolated hypersurface singularity at the origin, then `f` cannot
be divisible by `x_2^2`; equivalently, `f` contains a nonzero monomial with `x_2`-exponent at most
`1`. -/
theorem bivariate_isolated_singularity_exists_small_y_deg {f : MvPolynomial (Fin 2) ℂ}
    (hiso : DefinesIsolatedSingularity f) :
    ∃ α ∈ f.support, α 1 ≤ 1 := by
  by_contra hall
  push Not at hall
  have hge2 : ∀ α ∈ f.support, 2 ≤ α 1 := fun α hα ↦ hall α hα
  have heval_f : MvPolynomial.eval ![1, 0] f = 0 := by
    rw [MvPolynomial.as_sum f, map_sum]
    refine Finset.sum_eq_zero fun α hα ↦
      eval_monomial_e0_eq_zero_of_pos (by have := hge2 α hα; omega) _
  have heval_p0 : MvPolynomial.eval ![1, 0] (MvPolynomial.pderiv 0 f) = 0 := by
    rw [MvPolynomial.as_sum f, map_sum, map_sum]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    rw [MvPolynomial.pderiv_monomial]
    have h1 : 1 ≤ (α - Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 := by
      have := hge2 α hα
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Nat.sub_zero]
      omega
    exact eval_monomial_e0_eq_zero_of_pos h1 _
  have heval_p1 : MvPolynomial.eval ![1, 0] (MvPolynomial.pderiv 1 f) = 0 := by
    rw [MvPolynomial.as_sum f, map_sum, map_sum]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    rw [MvPolynomial.pderiv_monomial]
    have h1 : 1 ≤ (α - Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 := by
      have := hge2 α hα
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    exact eval_monomial_e0_eq_zero_of_pos h1 _
  have hmem : (![(1 : ℂ), 0]) ∈ MvPolynomial.zeroLocus ℂ (MvPolynomial.tjurinaIdeal f) := by
    intro g hg
    have hle : MvPolynomial.tjurinaIdeal f ≤ RingHom.ker (MvPolynomial.aeval ![(1 : ℂ), 0]) := by
      rw [RingTheory.tjurinaIdeal_le_iff]
      refine ⟨RingHom.mem_ker.mpr (by simpa [MvPolynomial.aeval_def] using heval_f), fun i ↦ ?_⟩
      fin_cases i
      · exact RingHom.mem_ker.mpr (by simpa [MvPolynomial.aeval_def] using heval_p0)
      · exact RingHom.mem_ker.mpr (by simpa [MvPolynomial.aeval_def] using heval_p1)
    exact hle hg
  rw [definesIsolatedSingularity_iff.mp hiso, Set.mem_singleton_iff] at hmem
  have h0 := congrFun hmem 0
  simp at h0

/-- Bivariate weighted homogeneous isolated singularity normal form (Chen–Xu–Yau 1995, Lemma 2.1):
if `f ∈ ℂ[x_1, x_2]` is weighted homogeneous of weight `(w_1, w_2)` and degree `d` defining an
isolated singularity with `d ≥ 2 w_1 ≥ 2 w_2 > 0`, then `f` has leading `x_1`-term either
`c x_1^m` (`m ≥ 2`) or `c x_1^m x_2` (`m ≥ 1`) with `c ≠ 0`. -/
theorem bivariate_isolated_singularity_normal_form {w : Fin 2 → ℕ} {d : ℕ}
    {f : MvPolynomial (Fin 2) ℂ} (hf : f.IsWeightedHomogeneous w d)
    (hiso : DefinesIsolatedSingularity f) (hd : 2 * w 0 ≤ d) (hw : w 1 ≤ w 0) (hw1 : 0 < w 1) :
    ∃ (c : ℂ) (m : ℕ) (a : Fin m → Polynomial ℂ), c ≠ 0 ∧ 1 ≤ m ∧
      ((2 ≤ m ∧ f = C c * X 0 ^ m +
          ∑ k : Fin m, Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ) (a k) *
            X 0 ^ (m - 1 - k.1)) ∨
        (f = C c * X 0 ^ m * X 1 +
          ∑ k : Fin m, Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ) (a k) *
            X 0 ^ (m - 1 - k.1))) := by
  classical
  have hwt_eq : ∀ α ∈ f.support, α 0 * w 0 + α 1 * w 1 = d := by
    intro α hα
    have h := hf (MvPolynomial.mem_support_iff.mp hα)
    rw [pairIdx_ext (γ := α), weight_pairIdx] at h
    exact h
  have hmon_decomp : ∀ (m : ℕ) (S : Finset (Fin 2 →₀ ℕ)), (∀ α ∈ S, α 0 < m) →
      ∃ a : Fin m → Polynomial ℂ,
        ∑ α ∈ S, MvPolynomial.monomial α (f.coeff α) =
          ∑ k : Fin m, Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ) (a k) *
            X 0 ^ (m - 1 - k.1) := by
    intro m S hS
    let a : Fin m → Polynomial ℂ := fun k ↦
      ∑ α ∈ S.filter (fun α ↦ α 0 = m - 1 - k.1), Polynomial.monomial (α 1) (f.coeff α)
    refine ⟨a, ?_⟩
    have hterm : ∀ k : Fin m,
        Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ) (a k) * X 0 ^ (m - 1 - k.1) =
          ∑ α ∈ S.filter (fun α ↦ α 0 = m - 1 - k.1), MvPolynomial.monomial α (f.coeff α) := by
      intro k
      simp only [a, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hα0 : α 0 = m - 1 - k.1 := (Finset.mem_filter.mp hα).2
      rw [Polynomial.aeval_monomial, algebraMap_eq, ← hα0, monomial_fin2_eq]
      ring
    simp_rw [hterm]
    rw [← Finset.sum_biUnion]
    · congr 1
      ext α
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      constructor
      · intro hα
        have hlt := hS α hα
        refine ⟨⟨m - 1 - α 0, by omega⟩, hα, by dsimp; omega⟩
      · rintro ⟨_, hα, _⟩; exact hα
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro α h₁ h₂
      have h1 := (Finset.mem_filter.mp h₁).2
      have h2 := (Finset.mem_filter.mp h₂).2
      exact hne (Fin.ext (by omega))
  by_cases h0 : ∃ α ∈ f.support, α 1 = 0
  · rcases h0 with ⟨α₀, hα₀, hα₀1⟩
    set m : ℕ := α₀ 0
    have hdm : m * w 0 = d := by
      have h := hwt_eq α₀ hα₀
      rw [hα₀1, zero_mul, add_zero] at h
      exact h
    have hm2 : 2 ≤ m := by nlinarith
    have hα₀_eq : α₀ = pairIdx m 0 := by rw [pairIdx_ext (γ := α₀), hα₀1]
    have hlt : ∀ α ∈ f.support.erase α₀, α 0 < m := by
      intro α hα
      have hne : α ≠ α₀ := (Finset.mem_erase.mp hα).1
      have hmem : α ∈ f.support := (Finset.mem_erase.mp hα).2
      have hwα := hwt_eq α hmem
      by_contra hge
      have hle : m ≤ α 0 := Nat.le_of_not_lt hge
      have hα10 : α 1 = 0 := by nlinarith
      have hα0m : α 0 = m := by nlinarith
      apply hne
      rw [pairIdx_ext (γ := α), hα0m, hα10, hα₀_eq]
    rcases hmon_decomp m (f.support.erase α₀) hlt with ⟨a, ha⟩
    refine ⟨f.coeff α₀, m, a, MvPolynomial.mem_support_iff.mp hα₀, by omega, Or.inl ⟨hm2, ?_⟩⟩
    conv_lhs => rw [MvPolynomial.as_sum f, ← Finset.add_sum_erase _ _ hα₀, ha,
      monomial_fin2_eq, hα₀1, pow_zero, mul_one]
  · push Not at h0
    rcases bivariate_isolated_singularity_exists_small_y_deg hiso with ⟨α₀, hα₀, hα₀_le⟩
    have hα₀1 : α₀ 1 = 1 := by have := h0 α₀ hα₀; omega
    set m : ℕ := α₀ 0
    have hdm : m * w 0 + w 1 = d := by
      have h := hwt_eq α₀ hα₀
      rw [hα₀1, one_mul] at h
      exact h
    have hm1 : 1 ≤ m := by nlinarith
    have hα₀_eq : α₀ = pairIdx m 1 := by rw [pairIdx_ext (γ := α₀), hα₀1]
    have hlt : ∀ α ∈ f.support.erase α₀, α 0 < m := by
      intro α hα
      have hne : α ≠ α₀ := (Finset.mem_erase.mp hα).1
      have hmem : α ∈ f.support := (Finset.mem_erase.mp hα).2
      have hwα := hwt_eq α hmem
      have hα1_pos : 1 ≤ α 1 := Nat.one_le_iff_ne_zero.mpr (h0 α hmem)
      by_contra hge
      have hle : m ≤ α 0 := Nat.le_of_not_lt hge
      have hα11 : α 1 = 1 := by nlinarith
      have hα0m : α 0 = m := by nlinarith
      apply hne
      rw [pairIdx_ext (γ := α), hα0m, hα11, hα₀_eq]
    rcases hmon_decomp m (f.support.erase α₀) hlt with ⟨a, ha⟩
    refine ⟨f.coeff α₀, m, a, MvPolynomial.mem_support_iff.mp hα₀, hm1, Or.inr ?_⟩
    conv_lhs => rw [MvPolynomial.as_sum f, ← Finset.add_sum_erase _ _ hα₀, ha,
      monomial_fin2_eq, hα₀1, pow_one]

/-- Under the standing hypotheses of the main derivation theorem, `∂f/∂x_1 ≠ 0`. -/
theorem pderiv_zero_ne_zero_of_isolated_singularity {w : Fin 2 → ℕ} {d : ℕ}
    {f : MvPolynomial (Fin 2) ℂ} (hf : f.IsWeightedHomogeneous w d)
    (hiso : DefinesIsolatedSingularity f) (hd : 2 * w 0 ≤ d) (hw : w 1 ≤ w 0) (hw1 : 0 < w 1) :
    MvPolynomial.pderiv 0 f ≠ 0 := by
  rcases bivariate_isolated_singularity_exists_small_y_deg hiso with ⟨α, hα, hα1⟩
  have hwt : α 0 * w 0 + α 1 * w 1 = d := by
    have h := hf (MvPolynomial.mem_support_iff.mp hα)
    rw [pairIdx_ext (γ := α), weight_pairIdx] at h
    exact h
  have hα0_pos : 1 ≤ α 0 := by nlinarith
  intro hzero
  set β : Fin 2 →₀ ℕ := α - Finsupp.single 0 1 with hβ
  have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) ℂ ↦ p.coeff β) hzero
  rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  have hadd : β + Finsupp.single 0 1 = α := by
    ext i
    fin_cases i
    · rw [hβ, Finsupp.add_apply, Finsupp.tsub_apply]
      have h1 : (Finsupp.single (0 : Fin 2) (1 : ℕ)) (0 : Fin 2) = 1 := Finsupp.single_eq_same
      change α 0 - (Finsupp.single (0 : Fin 2) (1 : ℕ)) 0 +
          (Finsupp.single (0 : Fin 2) (1 : ℕ)) 0 = α 0
      rw [h1]; omega
    · rw [hβ, Finsupp.add_apply, Finsupp.tsub_apply]
      change α 1 - (Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 +
          (Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 = α 1
      rw [Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      omega
  rw [hadd] at hcoeff
  have hne_coeff : f.coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
  have hne_nat : ((β 0 : ℕ) + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (β 0)
  exact mul_ne_zero hne_coeff hne_nat hcoeff

/-! ### Theorem B and Theorem 2.6: Non-negative grading of `Der(ℂ[x_1, x_2] / ⟨f, 𝒥_n(f)⟩)` -/

private theorem mem_higherTjurinaIdeal_component_eq_zero {w : Fin 2 → ℕ} {d n : ℕ}
    {f : MvPolynomial (Fin 2) ℂ} (hf : f.IsWeightedHomogeneous w d)
    (hd : 2 * w 0 ≤ d) (hw : w 1 ≤ w 0) (hn : 3 ≤ n)
    {p : MvPolynomial (Fin 2) ℂ} (hp : p ∈ higherTjurinaIdeal n f) {j : ℕ} (hj : j < d) :
    MvPolynomial.weightedHomogeneousComponent w j p = 0 := by
  have hspan : higherTjurinaIdeal n f =
      Ideal.span ({f} ∪ Set.range (higherJacMinor n f)) := by
    rw [higherTjurinaIdeal_def, higherJacIdeal_def, Ideal.span_union]
  rw [hspan] at hp
  refine ideal_span_weightedHomogeneous_ge_component_eq_zero ?_ hp hj
  intro g hg
  rcases hg with hgf | ⟨cols, rfl⟩
  · exact ⟨d, le_rfl, (Set.mem_singleton_iff.mp hgf) ▸ hf⟩
  · exact (weighted_maximalMinor_degree_ge hn hd hw hf cols).1

private theorem eq_zero_of_isWeightedHomogeneous_lt_min_weight {w : Fin 2 → ℕ} {m : ℕ}
    {g : MvPolynomial (Fin 2) ℂ} (hg : g.IsWeightedHomogeneous w m)
    (hw : w 1 ≤ w 0) (hm : m < w 1) (hg0 : g.coeff 0 = 0) : g = 0 := by
  ext α
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hα : α = 0
  · subst hα; exact hg0
  · apply hg.coeff_eq_zero α
    have hwt : Finsupp.weight w α = α 0 * w 0 + α 1 * w 1 := by
      simpa [weight_pairIdx] using congrArg (Finsupp.weight w) (pairIdx_ext (γ := α))
    have hpos : 1 ≤ α 0 ∨ 1 ≤ α 1 := by
      by_contra h
      push Not at h
      apply hα
      ext i; fin_cases i <;> simp <;> omega
    rcases hpos with h0 | h1 <;> nlinarith

private theorem eq_C_mul_X1_pow_of_isWeightedHomogeneous_lt_w0 {w : Fin 2 → ℕ} {m : ℕ}
    {g : MvPolynomial (Fin 2) ℂ} (hg : g.IsWeightedHomogeneous w m)
    (hw1 : 0 < w 1) (hm : m < w 0) (hg0 : g.coeff 0 = 0) :
    ∃ (c : ℂ) (b : ℕ), 1 ≤ b ∧ g = C c * X 1 ^ b := by
  by_cases hdiv : w 1 ∣ m
  · rcases hdiv with ⟨b, hb⟩
    by_cases hb0 : b = 0
    · refine ⟨0, 1, le_rfl, ?_⟩
      simp only [map_zero, zero_mul]
      ext α
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_cases hα : α = 0
      · subst hα; exact hg0
      · apply hg.coeff_eq_zero α
        have hwt : Finsupp.weight w α = α 0 * w 0 + α 1 * w 1 := by
          simpa [weight_pairIdx] using congrArg (Finsupp.weight w) (pairIdx_ext (γ := α))
        have hpos : 1 ≤ α 0 ∨ 1 ≤ α 1 := by
          by_contra h; push Not at h; apply hα; ext i; fin_cases i <;> simp <;> omega
        rcases hpos with h0 | h1 <;> nlinarith
    · refine ⟨g.coeff (pairIdx 0 b), b, Nat.one_le_iff_ne_zero.mpr hb0, ?_⟩
      have huniq : ∀ α : Fin 2 →₀ ℕ, Finsupp.weight w α = m → α = pairIdx 0 b := by
        intro α hα
        rw [pairIdx_ext (γ := α), weight_pairIdx] at hα
        have hα0 : α 0 = 0 := by nlinarith
        have hα1 : α 1 = b := by nlinarith
        rw [pairIdx_ext (γ := α), hα0, hα1]
      conv_lhs => rw [hg.eq_monomial_of_unique_weight huniq, monomial_fin2_eq,
        pairIdx_zero_apply, pairIdx_one_apply, pow_zero, mul_one]
  · refine ⟨0, 1, le_rfl, ?_⟩
    simp only [map_zero, zero_mul]
    apply hg.eq_zero_of_no_monomials
    intro α hα
    rw [pairIdx_ext (γ := α), weight_pairIdx] at hα
    have hα0 : α 0 = 0 := by nlinarith
    rw [hα0, zero_mul, zero_add] at hα
    exact hdiv ⟨α 1, by linarith⟩

/-- Theorem B (`theorem-main-2`) and Theorem 2.6 (`theorem-derivation`):
Let `f ∈ ℂ[x_1, x_2]` be a weighted homogeneous polynomial of weight `w = (w_1, w_2)` and degree
`d` defining an isolated hypersurface singularity, with `d ≥ 2 w_1 ≥ 2 w_2 > 0`, and let `n ≥ 3`.
Then every negative-weight homogeneous derivation on `ℂ[x_1, x_2] / ⟨f, 𝒥_n(f)⟩` is zero. -/
theorem higherNashDerivations_neg_eq_bot {w : Fin 2 → ℕ} {d n : ℕ}
    {f : MvPolynomial (Fin 2) ℂ} (hf : f.IsWeightedHomogeneous w d)
    (hiso : DefinesIsolatedSingularity f) (hd : 2 * w 0 ≤ d) (hw : w 1 ≤ w 0)
    (hw1 : 0 < w 1) (hn : 3 ≤ n) {k : ℤ} (hk : k < 0) :
    gradedDerivationSubmodule (weightedQuotientGrading w (higherTjurinaIdeal n f)) k = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro Dbar hDbar
  rcases exists_homogeneous_lift_derivation Dbar hDbar with ⟨h, hh, hcomm, hinv, hDhom⟩
  set D := MvPolynomial.mkDerivation ℂ h
  have hn1 : 1 ≤ n := by omega
  have _ : IsArtinianRing (HigherNashAlgebra n f) :=
    isArtinianRing_higherNashAlgebra hn1 (by omega) hiso
  have _ : IsLocalRing (HigherNashAlgebra n f) :=
    isLocalRing_higherNashAlgebra hn1 (by omega) hiso
  have hmax := maximalIdeal_higherNashAlgebra hn1 (by omega) hiso
  have hle_vars := higherTjurinaIdeal_le_idealOfVars hn1 (by omega) hiso
  have hcoeff0 : ∀ i : Fin 2, (h i).coeff 0 = 0 := by
    intro i
    have hXi_mem : Ideal.Quotient.mk (higherTjurinaIdeal n f) (X i) ∈
        IsLocalRing.maximalIdeal (HigherNashAlgebra n f) := by
      rw [hmax]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)
    have hDXi_mem : Dbar (Ideal.Quotient.mk (higherTjurinaIdeal n f) (X i)) ∈
        IsLocalRing.maximalIdeal (HigherNashAlgebra n f) :=
      derivation_maps_maximalIdeal_of_isArtinianRing Dbar hXi_mem
    have hhi_mk : Ideal.Quotient.mk (higherTjurinaIdeal n f) (h i) ∈
        Ideal.map (Ideal.Quotient.mk (higherTjurinaIdeal n f))
          (Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) ℂ))) := by
      rw [← MvPolynomial.mkDerivation_X ℂ h i, hcomm (X i), ← hmax]
      exact hDXi_mem
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hhi_mk
    rcases hhi_mk with ⟨q, hq_vars, hq_eq⟩
    have hsub : h i - q ∈ higherTjurinaIdeal n f :=
      Ideal.Quotient.eq.mp hq_eq.symm
    have hhi_vars : h i ∈ Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) ℂ)) := by
      have := Ideal.add_mem _ (hle_vars hsub) hq_vars
      rwa [sub_add_cancel] at this
    have heval0 : MvPolynomial.eval (0 : Fin 2 → ℂ) (h i) = 0 := by
      have hker : Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) ℂ)) ≤
          RingHom.ker (MvPolynomial.eval (0 : Fin 2 → ℂ)) := by
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        simp [RingHom.mem_ker]
      exact hker hhi_vars
    rwa [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] at heval0
  have hh1 : h 1 = 0 := by
    by_cases hneg : (w 1 : ℤ) + k < 0
    · exact (hh 1).1 hneg
    · have hnonneg : 0 ≤ (w 1 : ℤ) + k := not_lt.mp hneg
      have hwh := (hh 1).2 hnonneg
      exact eq_zero_of_isWeightedHomogeneous_lt_min_weight hwh hw (by omega) (hcoeff0 1)
  have hh0_form : ∃ (c : ℂ) (b : ℕ), 1 ≤ b ∧ h 0 = C c * X 1 ^ b := by
    by_cases hneg : (w 0 : ℤ) + k < 0
    · exact ⟨0, 1, le_rfl, by rw [(hh 0).1 hneg]; simp⟩
    · have hnonneg : 0 ≤ (w 0 : ℤ) + k := not_lt.mp hneg
      have hwh := (hh 0).2 hnonneg
      exact eq_C_mul_X1_pow_of_isWeightedHomogeneous_lt_w0 hwh hw1 (by omega) (hcoeff0 0)
  rcases hh0_form with ⟨c, b, _, hh0⟩
  have hD_eq : ∀ p : MvPolynomial (Fin 2) ℂ, D p = C c * X 1 ^ b * MvPolynomial.pderiv 0 p := by
    intro p
    have hEq : D = (C c * X 1 ^ b : MvPolynomial (Fin 2) ℂ) •
        MvPolynomial.pderiv (R := ℂ) 0 := by
      apply MvPolynomial.derivation_ext
      intro i
      fin_cases i
      · simp [D, hh0]
      · simp [D, hh1]
    rw [hEq]
    simp [smul_eq_mul]
  have hDf_mem : D f ∈ higherTjurinaIdeal n f := hinv f (self_mem_higherTjurinaIdeal n f)
  have hDf_zero : D f = 0 := by
    have hDf_hom := (mem_gradedDerivationSubmodule_iff_nat (R := ℂ)).mp hDhom d f hf
    by_cases hdk : (d : ℤ) + k < 0
    · rw [gradedPieceInt_of_neg _ hdk, Submodule.mem_bot] at hDf_hom
      exact hDf_hom
    · set m : ℕ := ((d : ℤ) + k).toNat
      have hm_eq : (m : ℤ) = (d : ℤ) + k := Int.toNat_of_nonneg (not_lt.mp hdk)
      have hDf_wh : (D f).IsWeightedHomogeneous w m := by
        rw [← hm_eq, gradedPieceInt_natCast] at hDf_hom
        exact hDf_hom
      have hcomp := mem_higherTjurinaIdeal_component_eq_zero hf hd hw hn hDf_mem (j := m) (by omega)
      rwa [MvPolynomial.weightedHomogeneousComponent_eq_self hDf_wh] at hcomp
  rw [hD_eq f] at hDf_zero
  have hp0_ne : MvPolynomial.pderiv 0 f ≠ 0 :=
    pderiv_zero_ne_zero_of_isolated_singularity hf hiso hd hw hw1
  have hX1_ne : (X 1 : MvPolynomial (Fin 2) ℂ) ^ b ≠ 0 := pow_ne_zero b (MvPolynomial.X_ne_zero 1)
  have hCc0 : C c = (0 : MvPolynomial (Fin 2) ℂ) := by
    have h1 := mul_eq_zero.mp hDf_zero
    rcases h1 with h2 | h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · exact h3
      · exact absurd h3 hX1_ne
    · exact absurd h2 hp0_ne
  have hD_zero : ∀ p : MvPolynomial (Fin 2) ℂ, D p = 0 := fun p ↦ by
    rw [hD_eq p, hCc0, zero_mul, zero_mul]
  refine Derivation.ext fun x ↦ ?_
  rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
  rw [← hcomm p, hD_zero p, map_zero, zero_apply]

/-- Theorem B (`theorem-main-2`) and Theorem 2.6 (`theorem-derivation`), direct-sum form:
Under the hypotheses of `higherNashDerivations_neg_eq_bot`, the derivation algebra
`Der(ℂ[x_1, x_2] / ⟨f, 𝒥_n(f)⟩)` is internally graded by `ℕ` (non-negatively graded). -/
theorem higherNashDerivations_nonnegGraded {w : Fin 2 → ℕ} {d n : ℕ}
    {f : MvPolynomial (Fin 2) ℂ} (hf : f.IsWeightedHomogeneous w d)
    (hiso : DefinesIsolatedSingularity f) (hd : 2 * w 0 ≤ d) (hw : w 1 ≤ w 0)
    (hw1 : 0 < w 1) (hn : 3 ≤ n) :
    DirectSum.IsInternal
      (fun k : ℕ ↦
        gradedDerivationSubmodule
          (weightedQuotientGrading w (higherTjurinaIdeal n f)) (k : ℤ)) := by
  let _ := gradedAlgebra_weightedQuotientGrading (higherTjurinaIdeal_isWeightedHomogeneous hf n)
  rcases exists_topDegree_higherNashAlgebra (by omega : 1 ≤ n) (by omega : 1 ≤ 2) hiso w with
    ⟨t, ht⟩
  have hint := isInternal_gradedDerivationSubmodule
    (weightedQuotientGrading w (higherTjurinaIdeal n f)) ht
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hint ⊢
  refine ⟨hint.1.comp Nat.cast_injective, ?_⟩
  rw [eq_top_iff]
  intro D _
  have hmem : D ∈ ⨆ k : ℤ,
      gradedDerivationSubmodule (weightedQuotientGrading w (higherTjurinaIdeal n f)) k := by
    rw [hint.2]; trivial
  rw [Submodule.mem_iSup_iff_exists_finsupp] at hmem
  rcases hmem with ⟨g, hg_mem, hg_sum⟩
  rw [← hg_sum, Finsupp.sum]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  by_cases hk : k < 0
  · have hgk := hg_mem k
    rw [higherNashDerivations_neg_eq_bot hf hiso hd hw hw1 hn hk, Submodule.mem_bot] at hgk
    rw [hgk]
    exact Submodule.zero_mem _
  · have hkn : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (not_lt.mp hk)
    exact Submodule.mem_iSup_of_mem k.toNat (hkn.symm ▸ hg_mem k)

/-! ### Remark 2.7: Automatic weight-degree bound for `f ∈ ⟨x_1, x_2⟩^3` -/

private def degGeIdeal (k : ℕ) : Ideal (MvPolynomial (Fin 2) ℂ) where
  carrier := { p | ∀ α ∈ p.support, k ≤ Finsupp.degree α }
  add_mem' := fun {p q} hp hq α hα ↦ by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hα) with h | h
    · exact hp α h
    · exact hq α h
  zero_mem' := fun α hα ↦ by simp at hα
  smul_mem' := fun r {p} hp α hα ↦ by
    rw [smul_eq_mul, MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hα
    obtain ⟨uv, huv, huv_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
    have hadd : uv.1 + uv.2 = α := Finset.mem_antidiagonal.mp huv
    have hv : uv.2 ∈ p.support :=
      MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul huv_ne)
    have hk := hp uv.2 hv
    rw [← hadd, map_add]
    omega

/-- Remark 2.7: If `f ∈ ℂ[x_1, x_2]` lies in `⟨x_1, x_2⟩^3`, is weighted homogeneous of weight
`w`, and defines an isolated singularity at the origin, then `d ≥ 2 w_1`. -/
theorem degree_ge_two_weight_of_mem_cube {w : Fin 2 → ℕ} {d : ℕ}
    {f : MvPolynomial (Fin 2) ℂ} (hf : f.IsWeightedHomogeneous w d)
    (hiso : DefinesIsolatedSingularity f)
    (hcube : f ∈ (Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) ℂ))) ^ 3) :
    2 * w 0 ≤ d := by
  have h1 : Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) ℂ)) ≤ degGeIdeal 1 := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩ β hβ
    have hβeq : β = Finsupp.single i 1 := by
      rw [MvPolynomial.X, MvPolynomial.support_monomial] at hβ
      simpa using hβ
    subst hβeq
    simp [Finsupp.degree_apply]
  have hpow : ∀ k : ℕ,
      (Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) ℂ))) ^ k ≤ degGeIdeal k := by
    intro k
    induction k with
    | zero => intro p _ α _; exact Nat.zero_le _
    | succ k ih =>
      rw [pow_succ, Ideal.mul_le]
      intro p hp q hq α hα
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hα
      obtain ⟨uv, huv, huv_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
      have hadd : uv.1 + uv.2 = α := Finset.mem_antidiagonal.mp huv
      have hu : uv.1 ∈ p.support :=
        MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul huv_ne)
      have hv : uv.2 ∈ q.support :=
        MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul huv_ne)
      have hku := ih hp uv.1 hu
      have h1v := h1 hq uv.2 hv
      rw [← hadd, map_add]
      omega
  have hdeg3 : ∀ α ∈ f.support, 3 ≤ Finsupp.degree α := hpow 3 hcube
  rcases bivariate_isolated_singularity_exists_small_y_deg hiso with ⟨α, hα, hα1⟩
  have h3 := hdeg3 α hα
  rw [pairIdx_ext (γ := α), degree_pairIdx] at h3
  have hwt := hf (MvPolynomial.mem_support_iff.mp hα)
  rw [pairIdx_ext (γ := α), weight_pairIdx] at hwt
  have hα0 : 2 ≤ α 0 := by omega
  nlinarith

/-! ### Intended-domain non-vacuity check on `E_6 : x_1^3 + x_2^4` -/

/-- Non-vacuity check on the weighted homogeneous isolated plane curve singularity
`f = x_1^3 + x_2^4` of weight `(4, 3)` and degree `12`, confirming all hypotheses of
`higherNashDerivations_neg_eq_bot` and `higherNashDerivations_nonnegGraded` hold jointly. -/
theorem example_E6_nonnegGraded :
    let w : Fin 2 → ℕ := ![4, 3]
    let f : MvPolynomial (Fin 2) ℂ := X 0 ^ 3 + X 1 ^ 4
    f.IsWeightedHomogeneous w 12 ∧ DefinesIsolatedSingularity f ∧
      (∀ k : ℤ, k < 0 →
        gradedDerivationSubmodule (weightedQuotientGrading w (higherTjurinaIdeal 3 f)) k = ⊥) := by
  intro w f
  have hf : f.IsWeightedHomogeneous w 12 := by
    have h0 : (X 0 ^ 3 : MvPolynomial (Fin 2) ℂ).IsWeightedHomogeneous w 12 := by
      simpa [w] using (MvPolynomial.isWeightedHomogeneous_X ℂ w 0).pow 3
    have h1 : (X 1 ^ 4 : MvPolynomial (Fin 2) ℂ).IsWeightedHomogeneous w 12 := by
      simpa [w] using (MvPolynomial.isWeightedHomogeneous_X ℂ w 1).pow 4
    exact h0.add h1
  have hiso : DefinesIsolatedSingularity f := by
    rw [definesIsolatedSingularity_iff]
    ext z
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hz
      have hp0 : MvPolynomial.aeval z (MvPolynomial.pderiv 0 f) = 0 :=
        hz (MvPolynomial.pderiv 0 f) (RingTheory.derivation_mem_tjurinaIdeal _ f 0)
      have hp1 : MvPolynomial.aeval z (MvPolynomial.pderiv 1 f) = 0 :=
        hz (MvPolynomial.pderiv 1 f) (RingTheory.derivation_mem_tjurinaIdeal _ f 1)
      have h0eq : MvPolynomial.pderiv (0 : Fin 2) f = 3 * X 0 ^ 2 := by
        simp [f]
      have h1eq : MvPolynomial.pderiv (1 : Fin 2) f = 4 * X 1 ^ 3 := by
        simp [f]
      rw [h0eq] at hp0
      rw [h1eq] at hp1
      simp only [map_mul, map_ofNat, map_pow, MvPolynomial.aeval_X] at hp0 hp1
      have hz0 : z 0 = 0 := by
        rcases mul_eq_zero.mp hp0 with h3 | hpow
        · norm_num at h3
        · exact eq_zero_of_pow_eq_zero hpow
      have hz1 : z 1 = 0 := by
        rcases mul_eq_zero.mp hp1 with h4 | hpow
        · norm_num at h4
        · exact eq_zero_of_pow_eq_zero hpow
      ext i
      fin_cases i <;> simp [hz0, hz1]
    · rintro rfl
      intro g hg
      have hle : MvPolynomial.tjurinaIdeal f ≤
          RingHom.ker (MvPolynomial.aeval (0 : Fin 2 → ℂ)) := by
        rw [RingTheory.tjurinaIdeal_le_iff]
        refine ⟨RingHom.mem_ker.mpr (by simp [f]), fun i ↦ ?_⟩
        fin_cases i <;> exact RingHom.mem_ker.mpr (by simp [f])
      exact hle hg
  refine ⟨hf, hiso, fun k hk ↦ ?_⟩
  exact higherNashDerivations_neg_eq_bot hf hiso (by decide) (by decide) (by decide) le_rfl hk

end Papers.arxiv_2312_04677
