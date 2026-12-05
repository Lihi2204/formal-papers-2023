module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Universal minima of
   potentials of certain spherical designs contained in the fewest parallel hyperplanes",
   arXiv:2301.06623, https://arxiv.org/abs/2301.06623. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06623.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Hermite Interpolation and Rolle Multiplicity Engine

Real-analysis and Hermite interpolation engine for `Theorem \ref{2m-1}` and
`Theorem \ref{generalth}` (`main.tex` lines 223–246), proved
under standard Lean axioms.

## Main declarations

* `hermitePoly`, `hermitePoly_def`, `natDegree_hermitePoly_le`, `degree_hermitePoly_lt`,
  `eval_hermitePoly`, `eval_derivative_hermitePoly`,
  `eq_of_degree_lt_of_eval_eq_of_eval_derivative_eq`: Hermite interpolant and uniqueness.
* `hermite_le_of_convex_deriv`, `hermite_lt_of_strictConvex_deriv`: `Theorem \ref{2m-1}`.
* `coeff_two_mul_sub_one_hermite_nonneg`, `coeff_two_mul_sub_two_hermite_nonneg`,
  `hermite_add_sq_prod_le_of_nonneg_deriv`, `hermite_add_sq_prod_lt_of_pos_deriv`:
  coefficient non-negativity and modified Hermite bounds (`Theorem \ref{generalth}`).

## Source correspondence & errata
* `main.tex` lines 223–246. Source discrepancies: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_06623

open Finset Filter Polynomial Set
open scoped Topology

/-! ### 1. Explicit Hermite Interpolating Polynomial -/

/-- Explicit Hermite interpolating polynomial `q ∈ ℝ[X]` of degree `≤ 2 * m - 1` satisfying
`q(t_j) = y₀ j` and `q'(t_j) = y₁ j` at distinct nodes `t : Fin m → ℝ`. -/
def hermitePoly {m : ℕ} (t y₀ y₁ : Fin m → ℝ) : ℝ[X] :=
  ∑ j : Fin m,
    let φ := Lagrange.basis Finset.univ t j
    let H₀ := (1 - C (2 * φ.derivative.eval (t j)) * (X - C (t j))) * φ ^ 2
    let H₁ := (X - C (t j)) * φ ^ 2
    C (y₀ j) * H₀ + C (y₁ j) * H₁

/-- Definitional unfolding of `hermitePoly`. -/
theorem hermitePoly_def {m : ℕ} (t y₀ y₁ : Fin m → ℝ) :
    hermitePoly t y₀ y₁ =
      ∑ j : Fin m,
        (C (y₀ j) *
            ((1 - C (2 * (Lagrange.basis Finset.univ t j).derivative.eval (t j)) *
              (X - C (t j))) * (Lagrange.basis Finset.univ t j) ^ 2) +
          C (y₁ j) * ((X - C (t j)) * (Lagrange.basis Finset.univ t j) ^ 2)) := by rfl

private def hermiteTerm {m : ℕ} (t y₀ y₁ : Fin m → ℝ) (i : Fin m) : ℝ[X] :=
  let φ := Lagrange.basis Finset.univ t i
  C (y₀ i) * ((1 - C (2 * φ.derivative.eval (t i)) * (X - C (t i))) * φ ^ 2) +
    C (y₁ i) * ((X - C (t i)) * φ ^ 2)

private lemma natDegree_lagrangeBasis_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → ℝ)
    {i : ι} (hi : i ∈ s) : (Lagrange.basis s v i).natDegree ≤ #s - 1 := by
  rw [Lagrange.basis]; refine (natDegree_prod_le (s.erase i) _).trans ?_
  calc ∑ j ∈ s.erase i, (Lagrange.basisDivisor (v i) (v j)).natDegree
      ≤ ∑ _j ∈ s.erase i, 1 := Finset.sum_le_sum fun j _ ↦ by
        by_cases h : v i = v j
        · rw [h, Lagrange.natDegree_basisDivisor_self]; exact zero_le_one
        · rw [Lagrange.natDegree_basisDivisor_of_ne h]
    _ = #s - 1 := by simp [Finset.card_erase_of_mem hi]

/-- Degree bound `(hermitePoly t y₀ y₁).natDegree ≤ 2 * m - 1`. -/
theorem natDegree_hermitePoly_le {m : ℕ} (t y₀ y₁ : Fin m → ℝ) :
    (hermitePoly t y₀ y₁).natDegree ≤ 2 * m - 1 := by
  rw [hermitePoly_def]; refine natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (Fin.pos j).ne'
  set φ := Lagrange.basis Finset.univ t j
  have hφ : φ.natDegree ≤ m - 1 := by
    simpa [Fintype.card_fin] using natDegree_lagrangeBasis_le Finset.univ t (Finset.mem_univ j)
  have hφ2 : (φ ^ 2).natDegree ≤ 2 * (m - 1) := natDegree_pow_le.trans (by omega)
  have hlin : (1 - C (2 * φ.derivative.eval (t j)) * (X - C (t j))).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans
      (natDegree_X_sub_C _).le))
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans
    (natDegree_mul_le.trans (by omega))) ((natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans
      (by have := (natDegree_X_sub_C (t j)).le; omega))))

/-- Strict degree bound `(hermitePoly t y₀ y₁).degree < (2 * m : ℕ)` for `1 ≤ m`. -/
theorem degree_hermitePoly_lt {m : ℕ} (hm : 1 ≤ m) (t y₀ y₁ : Fin m → ℝ) :
    (hermitePoly t y₀ y₁).degree < (2 * m : ℕ) := by
  have hnat : (hermitePoly t y₀ y₁).natDegree < 2 * m :=
    (natDegree_hermitePoly_le t y₀ y₁).trans_lt (by omega)
  simpa [Nat.cast_withBot] using lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hnat)

private lemma hermite_eval_poly_at_t {m : ℕ} {t : Fin m → ℝ} (ht : Function.Injective t)
    (y₀ y₁ : Fin m → ℝ) (j : Fin m) :
    (hermitePoly t y₀ y₁).eval (t j) = y₀ j ∧
      (hermitePoly t y₀ y₁).derivative.eval (t j) = y₁ j := by
  have hj := Lagrange.eval_basis_self ht.injOn (Finset.mem_univ j)
  have hsq : ∀ φ : ℝ[X], (φ ^ 2).derivative = 2 * φ * φ.derivative := fun φ ↦ by
    rw [pow_two, derivative_mul]; ring
  have hi0 : ∀ i ∈ Finset.univ.erase j, (Lagrange.basis Finset.univ t i).eval (t j) = 0 :=
    fun i hi ↦ Lagrange.eval_basis_of_ne (Finset.mem_erase.mp hi).1 (Finset.mem_univ j)
  rw [hermitePoly_def]
  change (∑ i : Fin m, hermiteTerm t y₀ y₁ i).eval (t j) = y₀ j ∧
    (∑ i : Fin m, hermiteTerm t y₀ y₁ i).derivative.eval (t j) = y₁ j
  refine ⟨?_, ?_⟩
  · rw [eval_finsetSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.sum_eq_zero
      fun i hi ↦ by simp [hermiteTerm, hi0 i hi], add_zero]; simp [hermiteTerm, hj]
  · rw [derivative_sum, eval_finsetSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      Finset.sum_eq_zero fun i hi ↦ by simp [hermiteTerm, hsq, hi0 i hi], add_zero]
    simp [hermiteTerm, hsq, hj]

/-- Evaluation of `hermitePoly` at node `t j` equals `y₀ j`. -/
@[simp]
theorem eval_hermitePoly {m : ℕ} {t : Fin m → ℝ} (ht : Function.Injective t)
    (y₀ y₁ : Fin m → ℝ) (j : Fin m) : (hermitePoly t y₀ y₁).eval (t j) = y₀ j :=
  (hermite_eval_poly_at_t ht y₀ y₁ j).1

/-- Evaluation of the derivative of `hermitePoly` at node `t j` equals `y₁ j`. -/
@[simp]
theorem eval_derivative_hermitePoly {m : ℕ} {t : Fin m → ℝ} (ht : Function.Injective t)
    (y₀ y₁ : Fin m → ℝ) (j : Fin m) : (hermitePoly t y₀ y₁).derivative.eval (t j) = y₁ j :=
  (hermite_eval_poly_at_t ht y₀ y₁ j).2

private lemma prod_sq_props {m : ℕ} (t : Fin m → ℝ) :
    (∏ j : Fin m, (X - C (t j)) ^ 2).Monic ∧ (∏ j : Fin m, (X - C (t j)) ^ 2).natDegree = 2 * m
    ∧ (∀ j, (∏ i : Fin m, (X - C (t i)) ^ 2).eval (t j) = 0) ∧
    (∀ j, (∏ i : Fin m, (X - C (t i)) ^ 2).derivative.eval (t j) = 0) := by
  refine ⟨monic_prod_of_monic _ _ fun j _ ↦ (monic_X_sub_C _).pow 2, ?_, ?_, ?_⟩
  · rw [natDegree_prod _ _ fun j _ ↦ pow_ne_zero 2 (X_sub_C_ne_zero _)]
    simp [natDegree_pow, mul_comm]
  · intro j; rw [eval_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]; simp
  · intro j
    have hsq : ((X - C (t j)) ^ 2).derivative = 2 * (X - C (t j)) := by
      rw [pow_two, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero]; ring
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), derivative_mul, eval_add,
      eval_mul, eval_mul, hsq]; simp

private lemma prod_sq_sub_dvd_of_eval_eq_zero {m : ℕ} {t : Fin m → ℝ} (ht : Function.Injective t)
    {f : ℝ[X]} (h0 : ∀ j, f.eval (t j) = 0) (h1 : ∀ j, f.derivative.eval (t j) = 0) :
    (∏ j : Fin m, (X - C (t j)) ^ 2) ∣ f := by
  classical
  have hsq : ∀ a : ℝ, f.eval a = 0 → f.derivative.eval a = 0 → (X - C a) ^ 2 ∣ f := by
    intro a ha0 ha1; rcases dvd_iff_isRoot.mpr ha0 with ⟨q, rfl⟩
    have hq0 : q.eval a = 0 := by
      have hd := congrArg (eval a) (derivative_mul (f := X - C a) (g := q))
      simp only [derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add,
        eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hd; linarith
    rcases dvd_iff_isRoot.mpr hq0 with ⟨r, rfl⟩; exact ⟨r, by ring⟩
  have hsub : ∀ s : Finset (Fin m), (∏ j ∈ s, (X - C (t j)) ^ 2) ∣ f := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.prod_insert has]
      refine IsCoprime.mul_dvd (IsCoprime.prod_right fun b hb ↦ ?_) (hsq (t a) (h0 a) (h1 a)) ih
      have hab : t b - t a ≠ 0 := sub_ne_zero.mpr (ht.ne fun h ↦ by subst h; exact has hb)
      refine (IsCoprime.pow_left ⟨C (t b - t a)⁻¹, -C (t b - t a)⁻¹, ?_⟩).pow_right
      calc C (t b - t a)⁻¹ * (X - C (t a)) + -C (t b - t a)⁻¹ * (X - C (t b))
          = C ((t b - t a)⁻¹ * (t b - t a)) := by simp only [map_mul, map_sub]; ring
        _ = 1 := by rw [inv_mul_cancel₀ hab, map_one]
  exact hsub Finset.univ

/-- Uniqueness of Hermite interpolation: two polynomials of degree `< 2 * m` agreeing in value
and derivative at `m` distinct nodes are equal. -/
theorem eq_of_degree_lt_of_eval_eq_of_eval_derivative_eq {m : ℕ} {t : Fin m → ℝ}
    (ht : Function.Injective t) {p₁ p₂ : ℝ[X]} (hp₁ : p₁.degree < (2 * m : ℕ))
    (hp₂ : p₂.degree < (2 * m : ℕ)) (heval : ∀ j, p₁.eval (t j) = p₂.eval (t j))
    (hderiv : ∀ j, p₁.derivative.eval (t j) = p₂.derivative.eval (t j)) : p₁ = p₂ := by
  have hdvd := prod_sq_sub_dvd_of_eval_eq_zero ht (f := p₁ - p₂) (fun j ↦ by simp [heval j])
    (fun j ↦ by simp [hderiv j])
  have hdeg_diff := lt_of_le_of_lt (degree_sub_le p₁ p₂) (max_lt hp₁ hp₂)
  obtain ⟨hmon, hdeg, _, _⟩ := prod_sq_props t
  have hdeg_prod : (∏ j : Fin m, (X - C (t j)) ^ 2).degree = ((2 * m : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hmon.ne_zero, hdeg]
  by_contra hne
  exact lt_irrefl _ ((hdeg_prod ▸ degree_le_of_dvd hdvd (sub_ne_zero.mpr hne)).trans_lt hdeg_diff)

/-! ### 2. Polynomial Derivatives, Convexity Helpers, and EReal Helpers -/

private lemma polynomial_differentiableOn_iteratedDeriv (p : ℝ[X]) (k : ℕ) (s : Set ℝ) :
    DifferentiableOn ℝ (iteratedDeriv k (fun x ↦ p.eval x)) s := by
  rw [Polynomial.iteratedDeriv]; exact (derivative^[k] p).differentiable.differentiableOn

private lemma coeff_iterate_derivative (p : ℝ[X]) (n k : ℕ) :
    (derivative^[n] p).coeff k = ((n + k).descFactorial n : ℝ) * p.coeff (n + k) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', coeff_derivative, ih (k + 1),
      show n + (k + 1) = n + 1 + k by omega, Nat.descFactorial_succ,
      show n + 1 + k - n = k + 1 by omega]; push_cast; ring

private lemma natDegree_iterate_derivative_le (p : ℝ[X]) (n : ℕ) :
    (derivative^[n] p).natDegree ≤ p.natDegree - n := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]; exact (ih (derivative p)).trans
      ((Nat.sub_le_sub_right (natDegree_derivative_le (p := p)) n).trans (by omega))

private lemma polynomial_iteratedDeriv_eq_factorial_mul_coeff {p : ℝ[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) (x : ℝ) :
    iteratedDeriv n (fun t ↦ p.eval t) x = (n.factorial : ℝ) * p.coeff n := by
  rw [Polynomial.iteratedDeriv,
    eq_C_of_natDegree_le_zero ((natDegree_iterate_derivative_le p n).trans (by omega))]
  simp [coeff_iterate_derivative, Nat.descFactorial_self]

private lemma iteratedDeriv_sub_of_differentiableOn {k : ℕ} {s : Set ℝ} (hs : IsOpen s)
    {f g : ℝ → ℝ} (hf : ∀ j < k, DifferentiableOn ℝ (iteratedDeriv j f) s)
    (hg : ∀ j < k, DifferentiableOn ℝ (iteratedDeriv j g) s) :
    ∀ j ≤ k, Set.EqOn (iteratedDeriv j (fun x ↦ f x - g x))
      (fun x ↦ iteratedDeriv j f x - iteratedDeriv j g x) s := by
  intro j hj; induction j with
  | zero => intro x _; simp
  | succ j ih =>
    intro x hx
    have heq : iteratedDeriv j (fun y ↦ f y - g y) =ᶠ[𝓝 x]
        fun y ↦ iteratedDeriv j f y - iteratedDeriv j g y :=
      Filter.eventuallyEq_of_mem (hs.mem_nhds hx) (fun y hy ↦ ih (by omega) hy)
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, heq.deriv_eq]
    exact deriv_fun_sub ((hf j (by omega)).differentiableAt (hs.mem_nhds hx))
      ((hg j (by omega)).differentiableAt (hs.mem_nhds hx))

private lemma differentiableOn_iteratedDeriv_deriv_sub {k : ℕ} {f g : ℝ → ℝ}
    (hf : ∀ j < k + 1, DifferentiableOn ℝ (iteratedDeriv j f) (Set.Ioo (-1 : ℝ) 1))
    (hg : ∀ j < k + 1, DifferentiableOn ℝ (iteratedDeriv j g) (Set.Ioo (-1 : ℝ) 1)) :
    ∀ j < k, DifferentiableOn ℝ (iteratedDeriv j (deriv fun x ↦ f x - g x))
      (Set.Ioo (-1 : ℝ) 1) := fun j hj ↦ by
  rw [← iteratedDeriv_succ']; exact ((hf (j + 1) (by omega)).sub (hg (j + 1) (by omega))).congr
    (iteratedDeriv_sub_of_differentiableOn isOpen_Ioo hf hg (j + 1) (by omega))

private lemma strictConvexOn_iteratedDeriv_sub_poly {P : ℝ[X]} {g : ℝ → EReal} {n : ℕ}
    (hP : P.natDegree ≤ n + 2)
    (hreg : ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k (fun s ↦ (g s).toReal))
      (Set.Ioo (-1 : ℝ) 1))
    (hconv : ConvexOn ℝ (Set.Ioo (-1 : ℝ) 1) (iteratedDeriv n (fun s ↦ (g s).toReal)))
    (hstrict : P.coeff (n + 2) < 0 ∨
      StrictConvexOn ℝ (Set.Ioo (-1 : ℝ) 1) (iteratedDeriv n (fun s ↦ (g s).toReal)))
    (hnonpos : P.coeff (n + 2) ≤ 0) :
    StrictConvexOn ℝ (Set.Ioo (-1 : ℝ) 1)
      (iteratedDeriv n (fun x ↦ (g x).toReal - P.eval x)) := by
  set R := derivative^[n] P
  have hR_nat : R.natDegree ≤ 2 := (natDegree_iterate_derivative_le P n).trans (by omega)
  have hR_eq : R = C (R.coeff 2) * X ^ 2 + C (R.coeff 1) * X + C (R.coeff 0) := by
    ext k; rcases k with _ | _ | _ | k
    · simp
    · simp
    · simp [coeff_X_pow]
    · simp [coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < k + 3)]
  have hc2 := coeff_iterate_derivative P n 2
  have hfac : (0 : ℝ) < ((n + 2).descFactorial n : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have heq := iteratedDeriv_sub_of_differentiableOn isOpen_Ioo hreg
    (fun i _ ↦ polynomial_differentiableOn_iteratedDeriv P i _) n le_rfl
  have hP_eval : ∀ x : ℝ, iteratedDeriv n (fun y ↦ P.eval y) x =
      R.coeff 2 * x ^ 2 + R.coeff 1 * x + R.coeff 0 := fun x ↦ by
    rw [Polynomial.iteratedDeriv]; conv_lhs => change R.eval x; rw [hR_eq]; simp
  refine ⟨convex_Ioo (-1) 1, fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
  have hz : u • x + v • y ∈ Set.Ioo (-1 : ℝ) 1 := convex_Ioo (-1) 1 hx hy hu.le hv.le huv
  have hx' := heq hx; have hy' := heq hy; have hz' := heq hz; dsimp only at hx' hy' hz'
  rw [hx', hy', hz', hP_eval x, hP_eval y, hP_eval (u • x + v • y)]
  have hid : u * (R.coeff 2 * x ^ 2 + R.coeff 1 * x + R.coeff 0) +
      v * (R.coeff 2 * y ^ 2 + R.coeff 1 * y + R.coeff 0) + (-R.coeff 2) * u * v * (x - y) ^ 2 =
      R.coeff 2 * (u * x + v * y) ^ 2 + R.coeff 1 * (u * x + v * y) + R.coeff 0 := by
    rw [show u = 1 - v by linarith]; ring
  simp only [smul_eq_mul] at hid ⊢
  rcases hstrict with hlt | hsc
  · have hgap : 0 < (-R.coeff 2) * u * v * (x - y) ^ 2 := mul_pos (mul_pos (mul_pos
      (neg_pos.mpr (hc2 ▸ mul_neg_of_pos_of_neg hfac hlt)) hu) hv)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    have hfg := hconv.2 hx hy hu.le hv.le huv; simp only [smul_eq_mul] at hfg; linarith
  · have hgap : 0 ≤ (-R.coeff 2) * u * v * (x - y) ^ 2 := mul_nonneg (mul_nonneg (mul_nonneg
      (neg_nonneg.mpr (hc2 ▸ mul_nonpos_of_nonneg_of_nonpos hfac.le hnonpos)) hu.le) hv.le)
      (sq_nonneg _)
    have hfg := hsc.2 hx hy hxy hu hv huv; simp only [smul_eq_mul] at hfg; linarith

private lemma continuousOn_toReal_Icc_of_lt_top_right {g : ℝ → EReal}
    (hg : IsAdmissiblePotential g) {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1)
    (hb1 : b < 1 ∨ g 1 < (⊤ : EReal)) : ContinuousOn (fun x ↦ (g x).toReal) (Set.Icc a b) :=
  hb1.elim (fun h ↦ hg.continuousOn_toReal.mono fun _ hx ↦ ⟨ha.trans hx.1, hx.2.trans_lt h⟩)
    fun h ↦ (hg.continuousOn_toReal_Icc_of_lt_top h).mono
      fun _ hx ↦ ⟨ha.trans hx.1, hx.2.trans hb⟩

private lemma tendsto_toReal_insert_Ioo {g : ℝ → EReal} (hg : IsAdmissiblePotential g)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) (hs_fin : s < 1 ∨ g 1 < (⊤ : EReal))
    {b : ℝ} (hb : b ∈ Set.Ioo (-1 : ℝ) 1) :
    (∀ᶠ u in 𝓝[>] (0 : ℝ), (1 - u) * s + u * b ∈ Set.Ioo (-1 : ℝ) 1) ∧
    Tendsto (fun u ↦ (g ((1 - u) * s + u * b)).toReal) (𝓝[>] (0 : ℝ)) (𝓝 (g s).toReal) := by
  let xt : ℝ → ℝ := fun u ↦ (1 - u) * s + u * b
  have hmem : ∀ u ∈ Set.Ioo (0 : ℝ) 1, xt u ∈ Set.Ioo (-1 : ℝ) 1 := fun u hu ↦
    ⟨by dsimp [xt]; nlinarith [hu.1, hu.2, hs.1, hb.1],
      by dsimp [xt]; nlinarith [hu.1, hu.2, hs.2, hb.2]⟩
  have hc : ContinuousOn (fun x ↦ (g x).toReal) (insert s (Set.Ioo (-1 : ℝ) 1)) := hs_fin.elim
    (fun hlt ↦ hg.continuousOn_toReal.mono fun _ hx ↦ hx.elim (fun h ↦ h ▸ ⟨hs.1, hlt⟩)
      fun h ↦ ⟨h.1.le, h.2⟩) fun hg1 ↦ (hg.continuousOn_toReal_Icc_of_lt_top hg1).mono fun _ hx ↦
        hx.elim (fun h ↦ h ▸ hs) fun h ↦ Set.Ioo_subset_Icc_self h
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
  refine ⟨Filter.eventually_of_mem hIoo hmem, (hc s (Set.mem_insert _ _)).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ((by fun_prop : Continuous xt)
      |>.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.mono_right (by simp [xt]))
      (by filter_upwards [hIoo] with u hu; exact Set.mem_insert_of_mem _ (hmem u hu)))⟩

private lemma ereal_coe_eq_of_Icc {g : ℝ → EReal} (hg : IsAdmissiblePotential g)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) (hs_fin : s < 1 ∨ g 1 < (⊤ : EReal)) :
    ((g s).toReal : EReal) = g s :=
  hs_fin.elim (fun hlt ↦ hg.coe_toReal_eq ⟨hs.1, hlt⟩) fun hg1 ↦ (eq_or_lt_of_le hs.2).elim
    (fun h1 ↦ h1 ▸ EReal.coe_toReal hg1.ne (hg.bot_lt (h1 ▸ hs)).ne')
    fun hlt ↦ hg.coe_toReal_eq ⟨hs.1, hlt⟩

private lemma ereal_coe_le_iff_of_Icc {g : ℝ → EReal} (hg : IsAdmissiblePotential g)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) {y : ℝ}
    (h : (s < 1 ∨ g 1 < (⊤ : EReal)) → y ≤ (g s).toReal) : (y : EReal) ≤ g s := by
  by_cases hs1 : s = 1 ∧ g 1 = (⊤ : EReal)
  · rw [hs1.1, hs1.2]; exact le_top
  · have hf := (eq_or_lt_of_le hs.2).elim (fun h1 ↦
      Or.inr (lt_top_iff_ne_top.mpr fun ht ↦ hs1 ⟨h1, ht⟩)) Or.inl
    rw [← ereal_coe_eq_of_Icc hg hs hf, EReal.coe_le_coe_iff]; exact h hf

private lemma ereal_coe_lt_iff_of_Icc {g : ℝ → EReal} (hg : IsAdmissiblePotential g)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) {y : ℝ}
    (h : (s < 1 ∨ g 1 < (⊤ : EReal)) → y < (g s).toReal) : (y : EReal) < g s := by
  by_cases hs1 : s = 1 ∧ g 1 = (⊤ : EReal)
  · rw [hs1.1, hs1.2]; exact EReal.coe_lt_top _
  · have hf := (eq_or_lt_of_le hs.2).elim (fun h1 ↦
      Or.inr (lt_top_iff_ne_top.mpr fun ht ↦ hs1 ⟨h1, ht⟩)) Or.inl
    rw [← ereal_coe_eq_of_Icc hg hs hf, EReal.coe_lt_coe_iff]; exact h hf

/-! ### 3. Rolle Multiplicity Counting Lemmas -/

private lemma rolle_zeros_step {r : ℕ} {h : ℝ → ℝ} {z : Fin (r + 1) → ℝ}
    (hz : StrictMono z) (hcont : ContinuousOn h (Set.Icc (z 0) (z (Fin.last r))))
    (hh : ∀ i, h (z i) = 0) :
    ∃ w : Fin r → ℝ, StrictMono w ∧ (∀ i : Fin r, z i.castSucc < w i ∧ w i < z i.succ) ∧
      ∀ i, deriv h (w i) = 0 := by
  have hex : ∀ i : Fin r, ∃ c ∈ Set.Ioo (z i.castSucc) (z i.succ), deriv h c = 0 := fun i ↦
    exists_deriv_eq_zero (hz Fin.castSucc_lt_succ) (hcont.mono fun _ hx ↦ ⟨(hz.monotone
      (Fin.zero_le _)).trans hx.1, hx.2.trans (hz.monotone (Fin.le_last _))⟩) (by rw [hh, hh])
  choose w hw_mem hw_deriv using hex; exact ⟨w, fun i j hij ↦ (hw_mem i).2.trans_le
    ((hz.monotone (hij : i.succ ≤ j.castSucc)).trans_lt (hw_mem j).1 |>.le), hw_mem, hw_deriv⟩

private lemma rolle_iterated_zeros {n r : ℕ} {h : ℝ → ℝ} {z : Fin (r + n) → ℝ}
    (hz : StrictMono z) (hzI : ∀ i, z i ∈ Set.Ioo (-1 : ℝ) 1) (hh : ∀ i, h (z i) = 0)
    (hdiff : ∀ j < n, DifferentiableOn ℝ (iteratedDeriv j h) (Set.Ioo (-1 : ℝ) 1)) :
    ∃ w : Fin r → ℝ, StrictMono w ∧ (∀ i, w i ∈ Set.Ioo (-1 : ℝ) 1) ∧
      ∀ i, iteratedDeriv n h (w i) = 0 := by
  induction n generalizing r h with
  | zero => exact ⟨z, hz, hzI, hh⟩
  | succ n ih =>
    have hcont : ContinuousOn h (Set.Icc (z 0) (z (Fin.last (r + n)))) :=
      (hdiff 0 (Nat.zero_lt_succ n)).continuousOn.mono
        (fun _ hx ↦ ⟨(hzI 0).1.trans_le hx.1, hx.2.trans_lt (hzI _).2⟩)
    obtain ⟨w₁, hw₁_mono, hw₁_btw, hw₁_deriv⟩ :=
      rolle_zeros_step (by simpa [Nat.add_assoc] using hz) hcont hh
    obtain ⟨w, hw_mono, hwI, hw_deriv⟩ := ih hw₁_mono
      (fun i ↦ ⟨(hzI i.castSucc).1.trans (hw₁_btw i).1, (hw₁_btw i).2.trans (hzI i.succ).2⟩)
      hw₁_deriv (fun j hj ↦ by rw [← iteratedDeriv_succ']; exact hdiff (j + 1) (by omega))
    exact ⟨w, hw_mono, hwI, fun i ↦ by rw [iteratedDeriv_succ']; exact hw_deriv i⟩

private lemma rolle_zeros_union_nodes {k q : ℕ} {t : Fin k → ℝ} (ht : StrictMono t)
    (htI : ∀ j, t j ∈ Set.Ioo (-1 : ℝ) 1) {z : Fin (q + 1) → ℝ} (hz : StrictMono z)
    (hzI : ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1) (htz : ∀ j, t j ∈ Set.range z) {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Set.Icc (z 0) (z (Fin.last q)))) (hz0 : ∀ i, h (z i) = 0)
    (ht1 : ∀ j, deriv h (t j) = 0) :
    ∃ w : Fin (q + k) → ℝ, StrictMono w ∧ (∀ i, w i ∈ Set.Ioo (-1 : ℝ) 1) ∧
      ∀ i, deriv h (w i) = 0 := by
  classical
  obtain ⟨r, hr_mono, hr_btw, hr_deriv⟩ := rolle_zeros_step hz hcont hz0
  let R : Finset ℝ := Finset.image r Finset.univ; let T : Finset ℝ := Finset.image t Finset.univ
  have hdisj : Disjoint R T := Finset.disjoint_left.mpr fun _ hxR hxT ↦ by
    rcases Finset.mem_image.mp hxR with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hxT with ⟨j, _, hj⟩; rcases htz j with ⟨l, hl⟩
    have hlt := hz.lt_iff_lt.mp (hl ▸ hj ▸ (hr_btw i).1)
    have hgt := hz.lt_iff_lt.mp (hl ▸ hj ▸ (hr_btw i).2)
    change i.1 < l.1 at hlt; change l.1 < i.1 + 1 at hgt; omega
  have hcard : #(R ∪ T) = q + k := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hr_mono.injective,
      Finset.card_image_of_injective _ ht.injective, Finset.card_fin, Finset.card_fin]
  have hmem : ∀ i, (∃ a, (R ∪ T).orderEmbOfFin hcard i = r a) ∨
      (∃ j, (R ∪ T).orderEmbOfFin hcard i = t j) := fun i ↦
    (Finset.mem_union.mp (Finset.orderEmbOfFin_mem (R ∪ T) hcard i)).elim
      (fun hR ↦ let ⟨a, _, ha⟩ := Finset.mem_image.mp hR; Or.inl ⟨a, ha.symm⟩)
      fun hT ↦ let ⟨j, _, hj⟩ := Finset.mem_image.mp hT; Or.inr ⟨j, hj.symm⟩
  refine ⟨(R ∪ T).orderEmbOfFin hcard, ((R ∪ T).orderEmbOfFin hcard).strictMono,
    fun i ↦ (hmem i).elim (fun ⟨a, ha⟩ ↦ ha ▸ ⟨(hzI a.castSucc).1.trans_lt (hr_btw a).1,
      (hr_btw a).2.trans_le (hzI a.succ).2⟩) fun ⟨j, hj⟩ ↦ hj ▸ htI j,
    fun i ↦ (hmem i).elim (fun ⟨a, ha⟩ ↦ ha ▸ hr_deriv a) fun ⟨j, hj⟩ ↦ hj ▸ ht1 j⟩

private lemma poly_add_sq_iterated_zeros {k r n : ℕ} (hr : r + n = 2 * k)
    {t : Fin k → ℝ} (ht : StrictMono t) (htI : ∀ j, t j ∈ Set.Ioo (-1 : ℝ) 1)
    {g : ℝ → EReal} (hg : IsAdmissiblePotential g)
    (hreg : ∀ j < n + 1,
      DifferentiableOn ℝ (iteratedDeriv j (fun s ↦ (g s).toReal)) (Set.Ioo (-1 : ℝ) 1))
    {α u : ℝ} (huI : u ∈ Set.Icc (-1 : ℝ) 1) (hu_not : u ∉ Set.range t)
    (hu_fin : u < 1 ∨ g 1 < (⊤ : EReal))
    (hFu : (g u).toReal - (hermitePoly t (fun j ↦ (g (t j)).toReal)
      (fun j ↦ deriv (fun s ↦ (g s).toReal) (t j)) +
      C α * ∏ j : Fin k, (X - C (t j)) ^ 2).eval u = 0) :
    ∃ a : Fin r → ℝ, StrictMono a ∧ (∀ i, a i ∈ Set.Ioo (-1 : ℝ) 1) ∧
      ∀ i, iteratedDeriv (n + 1) (fun x ↦ (g x).toReal -
        (hermitePoly t (fun j ↦ (g (t j)).toReal)
          (fun j ↦ deriv (fun s ↦ (g s).toReal) (t j)) +
          C α * ∏ j : Fin k, (X - C (t j)) ^ 2).eval x) (a i) = 0 := by
  classical
  let f : ℝ → ℝ := fun x ↦ (g x).toReal
  let p := hermitePoly t (fun j ↦ f (t j)) (fun j ↦ deriv f (t j))
  set Q : ℝ[X] := ∏ j : Fin k, (X - C (t j)) ^ 2
  let P : ℝ[X] := p + C α * Q; let F : ℝ → ℝ := fun x ↦ f x - P.eval x
  let T : Finset ℝ := Finset.image t Finset.univ; let S : Finset ℝ := insert u T
  have hu_nmem : u ∉ T := fun hx ↦ let ⟨j, _, hj⟩ := Finset.mem_image.mp hx; hu_not ⟨j, hj⟩
  have hcardS : #S = k + 1 := by rw [Finset.card_insert_of_notMem hu_nmem,
    Finset.card_image_of_injective _ ht.injective, Finset.card_fin]
  let z := S.orderEmbOfFin hcardS
  have hz_cases : ∀ i, z i = u ∨ ∃ j, z i = t j := fun i ↦
    (Finset.mem_insert.mp (Finset.orderEmbOfFin_mem S hcardS i)).elim Or.inl
      fun hT ↦ let ⟨j, _, hj⟩ := Finset.mem_image.mp hT; Or.inr ⟨j, hj.symm⟩
  have hzI : ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦
    (hz_cases i).elim (fun h ↦ h ▸ huI) fun ⟨j, hj⟩ ↦ hj ▸ Set.Ioo_subset_Icc_self (htI j)
  have htz : ∀ j, t j ∈ Set.range z := fun j ↦ by
    have hmem : t j ∈ (S : Set ℝ) := Finset.mem_coe.mpr (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
    rwa [← Finset.range_orderEmbOfFin S hcardS] at hmem
  have hF_cont : ContinuousOn F (Set.Icc (z 0) (z (Fin.last k))) :=
    (continuousOn_toReal_Icc_of_lt_top_right hg (hzI 0).1 (hzI _).2 ((hz_cases (Fin.last k)).elim
      (fun h ↦ h ▸ hu_fin) fun ⟨j, hj⟩ ↦ Or.inl (hj ▸ (htI j).2))).sub P.continuous.continuousOn
  have hQ0 : ∀ j, Q.eval (t j) = 0 := (prod_sq_props t).2.2.1
  have hQ1 : ∀ j, Q.derivative.eval (t j) = 0 := (prod_sq_props t).2.2.2
  obtain ⟨w, hw_mono, hwI, hw0⟩ := rolle_zeros_union_nodes ht htI z.strictMono hzI htz hF_cont
    (fun i ↦ (hz_cases i).elim (fun h ↦ h ▸ hFu) fun ⟨j, hj⟩ ↦ hj ▸ by
      simp [F, P, p, eval_hermitePoly ht.injective, hQ0])
    fun j ↦ by
      dsimp [F]; rw [deriv_fun_sub (hg.differentiableOn.differentiableAt
        (isOpen_Ioo.mem_nhds (htI j))) P.differentiableAt, P.deriv]
      simp only [P, p, f, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
        eval_add, eval_mul, eval_C, eval_derivative_hermitePoly ht.injective, hQ1, mul_zero,
        add_zero, sub_self]
  obtain ⟨a, ha_mono, haI, ha0⟩ := rolle_iterated_zeros (n := n) (r := r)
    (z := fun i : Fin (r + n) ↦ w ⟨i.1, by omega⟩) (fun _ _ hab ↦ hw_mono hab)
    (fun i ↦ hwI _) (fun i ↦ hw0 _) (differentiableOn_iteratedDeriv_deriv_sub hreg
      (fun i _ ↦ polynomial_differentiableOn_iteratedDeriv P i _))
  exact ⟨a, ha_mono, haI, fun i ↦ by rw [iteratedDeriv_succ']; exact ha0 i⟩

/-! ### 4. Hermite Lower Bound and Strict Inequality (`Theorem \ref{2m-1}`) -/

private lemma hermite_m_one_eval_eq {t : Fin 1 → ℝ} {g : ℝ → EReal} (s : ℝ) :
    (hermitePoly t (fun j ↦ (g (t j)).toReal)
      (fun j ↦ deriv (fun x ↦ (g x).toReal) (t j))).eval s =
    (g (t 0)).toReal + deriv (fun x ↦ (g x).toReal) (t 0) * (s - t 0) := by
  let f : ℝ → ℝ := fun x ↦ (g x).toReal
  let p := hermitePoly t (fun j ↦ f (t j)) (fun j ↦ deriv f (t j))
  have hpeq : p = C (p.coeff 1) * X + C (p.coeff 0) :=
    eq_X_add_C_of_natDegree_le_one ((natDegree_hermitePoly_le t _ _).trans (by omega))
  have hc1 : p.coeff 1 = deriv f (t 0) := by
    have hd := eval_derivative_hermitePoly (Function.injective_of_subsingleton t)
      (fun j ↦ f (t j)) (fun j ↦ deriv f (t j)) 0
    have hpd : p.derivative = C (p.coeff 1) := by conv_lhs => rw [hpeq]; simp
    change p.derivative.eval (t 0) = deriv f (t 0) at hd; rwa [hpd, eval_C] at hd
  have hp0 := eval_hermitePoly (Function.injective_of_subsingleton t)
    (fun j ↦ f (t j)) (fun j ↦ deriv f (t j)) 0
  have hes : p.eval s = p.coeff 1 * s + p.coeff 0 := by conv_lhs => rw [hpeq]; simp
  have het : p.eval (t 0) = p.coeff 1 * t 0 + p.coeff 0 := by conv_lhs => rw [hpeq]; simp
  change p.eval s = f (t 0) + deriv f (t 0) * (s - t 0); rw [hes, ← hp0, het, hc1]; ring

private lemma hermite_m_one_Ioo_le {t : Fin 1 → ℝ} (htI : t 0 ∈ Set.Ioo (-1 : ℝ) 1)
    {g : ℝ → EReal} (hg : IsAdmissiblePotential g)
    (hconv : ConvexOn ℝ (Set.Ioo (-1 : ℝ) 1) (fun s ↦ (g s).toReal))
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (hermitePoly t (fun j ↦ (g (t j)).toReal)
      (fun j ↦ deriv (fun s ↦ (g s).toReal) (t j))).eval x ≤ (g x).toReal := by
  rw [hermite_m_one_eval_eq]
  have hd := hg.differentiableOn.differentiableAt (isOpen_Ioo.mem_nhds htI)
  rcases lt_trichotomy x (t 0) with hlt | rfl | hgt
  · have := hconv.slope_le_deriv hx htI hlt hd; rw [slope_def_field, div_le_iff₀ (sub_pos.mpr
      hlt)] at this; linarith
  · simp
  · have := hconv.deriv_le_slope htI hx hgt hd; rw [slope_def_field, le_div_iff₀ (sub_pos.mpr
      hgt)] at this; linarith

private lemma hermite_m_two_absurd {m : ℕ} (hm : 2 ≤ m) {t : Fin m → ℝ} (ht : StrictMono t)
    (htI : ∀ j, t j ∈ Set.Ioo (-1 : ℝ) 1) {g : ℝ → EReal} (hg : IsAdmissiblePotential g)
    (hreg : ∀ k < 2 * m - 2,
      DifferentiableOn ℝ (iteratedDeriv k (fun s ↦ (g s).toReal)) (Set.Ioo (-1 : ℝ) 1))
    (hconv : ConvexOn ℝ (Set.Ioo (-1 : ℝ) 1)
      (iteratedDeriv (2 * m - 2) (fun s ↦ (g s).toReal)))
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) (hs_not : s ∉ Set.range t)
    (hs_fin : s < 1 ∨ g 1 < (⊤ : EReal))
    (hle : (g s).toReal ≤ (hermitePoly t (fun j ↦ (g (t j)).toReal)
      (fun j ↦ deriv (fun x ↦ (g x).toReal) (t j))).eval s)
    (hlt_or : (g s).toReal < (hermitePoly t (fun j ↦ (g (t j)).toReal)
      (fun j ↦ deriv (fun x ↦ (g x).toReal) (t j))).eval s ∨
      StrictConvexOn ℝ (Set.Ioo (-1 : ℝ) 1)
        (iteratedDeriv (2 * m - 2) (fun s ↦ (g s).toReal))) : False := by
  let f : ℝ → ℝ := fun x ↦ (g x).toReal
  let p := hermitePoly t (fun j ↦ f (t j)) (fun j ↦ deriv f (t j))
  set Q : ℝ[X] := ∏ j : Fin m, (X - C (t j)) ^ 2
  obtain ⟨hQ_mon, hQ_deg, _, _⟩ := prod_sq_props t
  have hQs : 0 < Q.eval s := by
    dsimp [Q]; rw [eval_prod]; exact Finset.prod_pos fun j _ ↦ by
      simp only [eval_pow, eval_sub, eval_X, eval_C]
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr fun h ↦ hs_not ⟨j, h.symm⟩)
  let c : ℝ := (p.eval s - f s) / Q.eval s; let P : ℝ[X] := p + C (-c) * Q
  have hFs : f s - P.eval s = 0 := by
    simp only [P, eval_add, eval_mul, eval_C, c]; field_simp [hQs.ne']; ring
  obtain ⟨a₃, ha₃_mono, ha₃I, ha₃_0⟩ := poly_add_sq_iterated_zeros (k := m) (r := 3)
    (n := 2 * m - 3) (by omega) ht htI hg (fun j hj ↦ hreg j (by omega)) hs hs_not
    hs_fin hFs
  have hP_deg : P.natDegree ≤ (2 * m - 2) + 2 := (natDegree_add_le _ _).trans (max_le
    ((natDegree_hermitePoly_le t _ _).trans (by omega))
    ((natDegree_C_mul_le _ _).trans (by rw [hQ_deg]; omega)))
  have hP_coeff : P.coeff ((2 * m - 2) + 2) = -c := by
    rw [show (2 * m - 2) + 2 = 2 * m by omega, coeff_add, coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt ((natDegree_hermitePoly_le t _ _).trans_lt (by omega)),
      zero_add, ← hQ_deg, coeff_natDegree, hQ_mon.leadingCoeff, mul_one]
  have hF_sc := strictConvexOn_iteratedDeriv_sub_poly (n := 2 * m - 2) hP_deg hreg hconv
    (hlt_or.elim (fun hlt ↦ Or.inl (by
      rw [hP_coeff]; exact neg_lt_zero.mpr (div_pos (sub_pos.mpr hlt) hQs))) Or.inr)
    (by rw [hP_coeff]; exact neg_nonpos.mpr (div_nonneg (sub_nonneg.mpr hle) hQs.le))
  have h01 := ha₃_mono (by decide : (0 : Fin 3) < 1)
  have h12 := ha₃_mono (by decide : (1 : Fin 3) < 2)
  have hca : 0 < a₃ 2 - a₃ 0 := sub_pos.mpr (h01.trans h12)
  have hsc := hF_sc.2 (ha₃I 0) (ha₃I 2) (h01.trans h12).ne (div_pos (sub_pos.mpr h12) hca)
    (div_pos (sub_pos.mpr h01) hca) (by field_simp; ring); simp only [smul_eq_mul] at hsc
  have hz_k : ∀ i : Fin 3, iteratedDeriv (2 * m - 2) (fun x ↦ f x - P.eval x) (a₃ i) = 0 :=
    fun i ↦ by simpa only [show (2 * m - 3) + 1 = 2 * m - 2 by omega] using ha₃_0 i
  rw [hz_k 0, hz_k 2, mul_zero, mul_zero, add_zero,
    show (a₃ 2 - a₃ 1) / (a₃ 2 - a₃ 0) * a₃ 0 + (a₃ 1 - a₃ 0) / (a₃ 2 - a₃ 0) * a₃ 2 = a₃ 1 by
      field_simp; ring, hz_k 1] at hsc; exact lt_irrefl 0 hsc

/-- For `m ≥ 1`, if `g^{(2m - 2)}` is convex on `(-1, 1)`, the Hermite interpolant `q` of `g` at
`t_0 < ... < t_{m-1}` in `(-1, 1)` satisfies `q(s) ≤ g(s)` for every `s ∈ [-1, 1]`
(`Theorem \ref{2m-1}`). -/
theorem hermite_le_of_convex_deriv {m : ℕ} (hm : 1 ≤ m) {t : Fin m → ℝ} (ht : StrictMono t)
    (htI : ∀ j, t j ∈ Set.Ioo (-1 : ℝ) 1) {g : ℝ → EReal} (hg : IsAdmissiblePotential g)
    (hreg : ∀ k < 2 * m - 2,
      DifferentiableOn ℝ (iteratedDeriv k (fun s ↦ (g s).toReal)) (Set.Ioo (-1 : ℝ) 1))
    (hconv : ConvexOn ℝ (Set.Ioo (-1 : ℝ) 1)
      (iteratedDeriv (2 * m - 2) (fun s ↦ (g s).toReal))) :
    ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      (((hermitePoly t (fun j ↦ (g (t j)).toReal)
        (fun j ↦ deriv (fun x ↦ (g x).toReal) (t j))).eval s : ℝ) : EReal) ≤ g s := by
  let f : ℝ → ℝ := fun x ↦ (g x).toReal
  let p := hermitePoly t (fun j ↦ f (t j)) (fun j ↦ deriv f (t j))
  intro s hs; refine ereal_coe_le_iff_of_Icc hg hs fun hs_fin ↦ ?_
  by_cases hm1 : m = 1
  · subst hm1; obtain ⟨hmem, hf_t⟩ := tendsto_toReal_insert_Ioo hg hs hs_fin (htI 0)
    have hp_t : Tendsto (fun u ↦ p.eval ((1 - u) * s + u * t 0)) (𝓝[>] (0 : ℝ)) (𝓝 (p.eval s)) :=
      (p.continuous.continuousAt.tendsto.comp ((by fun_prop : Continuous fun u ↦ (1 - u) * s +
        u * t 0).continuousAt.tendsto)).mono_left nhdsWithin_le_nhds |>.mono_right (by simp)
    exact le_of_tendsto_of_tendsto hp_t hf_t
      (hmem.mono fun u hu ↦ hermite_m_one_Ioo_le (htI 0) hg (by simpa [f] using hconv) hu)
  · by_cases hs_mem : s ∈ Set.range t
    · rcases hs_mem with ⟨j, rfl⟩; exact (eval_hermitePoly ht.injective _ _ j).le
    · by_contra! hgt
      exact hermite_m_two_absurd (by omega) ht htI hg hreg hconv hs hs_mem hs_fin hgt.le
        (Or.inl hgt)

/-- For `m ≥ 1`, if `g^{(2m - 2)}` is strictly convex on `(-1, 1)`, then the Hermite interpolant
`q` satisfies strict inequality `q(s) < g(s)` at every `s ∈ [-1, 1] \ {t_0, ..., t_{m-1}}`
(`Theorem \ref{2m-1}`). -/
theorem hermite_lt_of_strictConvex_deriv {m : ℕ} (hm : 1 ≤ m) {t : Fin m → ℝ} (ht : StrictMono t)
    (htI : ∀ j, t j ∈ Set.Ioo (-1 : ℝ) 1) {g : ℝ → EReal} (hg : IsAdmissiblePotential g)
    (hreg : ∀ k < 2 * m - 2,
      DifferentiableOn ℝ (iteratedDeriv k (fun s ↦ (g s).toReal)) (Set.Ioo (-1 : ℝ) 1))
    (hstrict : StrictConvexOn ℝ (Set.Ioo (-1 : ℝ) 1)
      (iteratedDeriv (2 * m - 2) (fun s ↦ (g s).toReal))) :
    ∀ s ∈ Set.Icc (-1 : ℝ) 1, s ∉ Set.range t →
      (((hermitePoly t (fun j ↦ (g (t j)).toReal)
        (fun j ↦ deriv (fun x ↦ (g x).toReal) (t j))).eval s : ℝ) : EReal) < g s := by
  let f : ℝ → ℝ := fun x ↦ (g x).toReal
  let p := hermitePoly t (fun j ↦ f (t j)) (fun j ↦ deriv f (t j))
  intro s hs hs_not; refine ereal_coe_lt_iff_of_Icc hg hs fun hs_fin ↦ ?_
  by_cases hm1 : m = 1
  · subst hm1; have hne : s ≠ t 0 := fun h ↦ hs_not ⟨0, h.symm⟩
    have hsc0 : StrictConvexOn ℝ (Set.Ioo (-1 : ℝ) 1) f := by simpa [f] using hstrict
    have hmidI : (s + t 0) / 2 ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [hs.1, (htI 0).1], by linarith [hs.2, (htI 0).2]⟩
    have hmid_lt : p.eval ((s + t 0) / 2) < f ((s + t 0) / 2) := by
      rw [hermite_m_one_eval_eq]
      have hd := hg.differentiableOn.differentiableAt (isOpen_Ioo.mem_nhds (htI 0))
      rcases lt_or_gt_of_ne (show (s + t 0) / 2 ≠ t 0 from fun h ↦ hne (by linarith)) with h | h
      · have := hsc0.slope_lt_deriv hmidI (htI 0) h hd
        rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr h)] at this; linarith
      · have := hsc0.deriv_lt_slope (htI 0) hmidI h hd
        rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr h)] at this; linarith
    obtain ⟨hmem, hf_t⟩ := tendsto_toReal_insert_Ioo hg hs hs_fin (htI 0)
    have hmid_t : Tendsto (fun u ↦ (((1 - u) * s + u * t 0) + t 0) / 2) (𝓝[>] (0 : ℝ))
        (𝓝 ((s + t 0) / 2)) := (by fun_prop : Continuous fun u ↦ (((1 - u) * s + u * t 0) +
      t 0) / 2).continuousAt.tendsto |>.mono_left nhdsWithin_le_nhds |>.mono_right (by simp)
    have hmid_f := le_of_tendsto_of_tendsto (((hsc0.convexOn.continuousOn isOpen_Ioo).continuousAt
      (isOpen_Ioo.mem_nhds hmidI)).tendsto.comp hmid_t)
      ((hf_t.add (tendsto_const_nhds (x := f (t 0)))).div_const 2) (hmem.mono fun u hu ↦ by
        have h := hsc0.convexOn.2 hu (htI 0) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simp only [smul_eq_mul, Function.comp_apply] at h ⊢
        rw [show (((1 - u) * s + u * t 0) + t 0) / 2 =
          1 / 2 * ((1 - u) * s + u * t 0) + 1 / 2 * t 0 by ring]
        exact le_trans h (by dsimp [f]; linarith))
    have hmid_p : p.eval ((s + t 0) / 2) = (p.eval s + p.eval (t 0)) / 2 := by
      simp only [p, f, hermite_m_one_eval_eq]; ring
    have hpt0 := eval_hermitePoly (Function.injective_of_subsingleton t)
      (fun j ↦ f (t j)) (fun j ↦ deriv f (t j)) 0; linarith
  · by_contra! hge; exact hermite_m_two_absurd (by omega) ht htI hg hreg hstrict.convexOn hs
      hs_not hs_fin hge (Or.inr hstrict)

/-! ### 5. Modified Hermite Lower Bound and Coefficient Positivity (`Theorem \ref{generalth}`) -/

/-- Non-negativity of the `(2m - 1)`-th coefficient of the Hermite interpolant when
`0 ≤ g^{(2m - 1)}` on `(-1, 1)`. -/
theorem coeff_two_mul_sub_one_hermite_nonneg {m : ℕ} (hm : 2 ≤ m) {t : Fin m → ℝ}
    (ht : StrictMono t) (htI : ∀ j, t j ∈ Set.Ioo (-1 : ℝ) 1) {g : ℝ → EReal}
    (hg : IsAdmissiblePotential g)
    (hreg : ∀ k < 2 * m,
      DifferentiableOn ℝ (iteratedDeriv k (fun s ↦ (g s).toReal)) (Set.Ioo (-1 : ℝ) 1))
    (hnonneg : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
      0 ≤ iteratedDeriv (2 * m - 1) (fun s ↦ (g s).toReal) s) :
    0 ≤ (hermitePoly t (fun j ↦ (g (t j)).toReal)
      (fun j ↦ deriv (fun s ↦ (g s).toReal) (t j))).coeff (2 * m - 1) := by
  let f : ℝ → ℝ := fun x ↦ (g x).toReal
  let p := hermitePoly t (fun j ↦ f (t j)) (fun j ↦ deriv f (t j))
  let t₁ : Fin ((m - 1) + 1) → ℝ := fun i ↦ t ⟨i.1, by omega⟩
  have hh_cont : ContinuousOn (fun x ↦ f x - p.eval x) (Set.Icc (t₁ 0) (t₁ (Fin.last (m - 1)))) :=
    (continuousOn_toReal_Icc_of_lt_top_right hg (htI _).1.le (htI _).2.le
      (Or.inl (htI _).2)).sub p.continuous.continuousOn
  obtain ⟨z, hz_mono, hzI, hz0⟩ := rolle_zeros_union_nodes ht htI (z := t₁)
    (fun _ _ hij ↦ ht hij) (fun i ↦ Set.Ioo_subset_Icc_self (htI _))
    (fun j ↦ ⟨⟨j.1, by omega⟩, rfl⟩) hh_cont
    (fun i ↦ by simp [p, t₁, eval_hermitePoly ht.injective]) fun j ↦ by
      rw [deriv_fun_sub (hg.differentiableOn.differentiableAt (isOpen_Ioo.mem_nhds (htI j)))
        p.differentiableAt, p.deriv, eval_derivative_hermitePoly ht.injective, sub_self]
  obtain ⟨η, _, hηI, hη0⟩ := rolle_iterated_zeros (n := 2 * m - 2) (r := 1)
    (z := fun i : Fin (1 + (2 * m - 2)) ↦ z ⟨i.1, by omega⟩) (fun _ _ hab ↦ hz_mono hab)
    (fun i ↦ hzI _) (fun i ↦ hz0 _) (differentiableOn_iteratedDeriv_deriv_sub
      (fun j hj ↦ hreg j (by omega)) (fun i _ ↦ polynomial_differentiableOn_iteratedDeriv p i _))
  have h0 := hη0 0
  rw [← iteratedDeriv_succ', show (2 * m - 2) + 1 = 2 * m - 1 by omega,
    iteratedDeriv_sub_of_differentiableOn isOpen_Ioo hreg (fun i _ ↦
      polynomial_differentiableOn_iteratedDeriv p i _) (2 * m - 1) (by omega) (hηI 0)] at h0
  dsimp only at h0
  rw [polynomial_iteratedDeriv_eq_factorial_mul_coeff (p := p) (natDegree_hermitePoly_le t _ _)]
    at h0
  have hfac : (0 : ℝ) < ((2 * m - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  nlinarith [hnonneg (η 0) (hηI 0)]

private lemma hermite_remainder_eq_iteratedDeriv {k : ℕ} (hk : 1 ≤ k) {t : Fin k → ℝ}
    (ht : StrictMono t) (htI : ∀ j, t j ∈ Set.Ioo (-1 : ℝ) 1) {g : ℝ → EReal}
    (hg : IsAdmissiblePotential g)
    (hreg : ∀ j < 2 * k,
      DifferentiableOn ℝ (iteratedDeriv j (fun s ↦ (g s).toReal)) (Set.Ioo (-1 : ℝ) 1))
    {u : ℝ} (huI : u ∈ Set.Icc (-1 : ℝ) 1) (hu_not : u ∉ Set.range t)
    (hu_fin : u < 1 ∨ g 1 < (⊤ : EReal)) :
    ∃ ξ ∈ Set.Ioo (-1 : ℝ) 1,
      (g u).toReal - (hermitePoly t (fun j ↦ (g (t j)).toReal)
        (fun j ↦ deriv (fun s ↦ (g s).toReal) (t j))).eval u =
      iteratedDeriv (2 * k) (fun s ↦ (g s).toReal) ξ / ((2 * k).factorial : ℝ) *
        ∏ j : Fin k, (u - t j) ^ 2 := by
  let f : ℝ → ℝ := fun x ↦ (g x).toReal
  let p := hermitePoly t (fun j ↦ f (t j)) (fun j ↦ deriv f (t j))
  set Q : ℝ[X] := ∏ j : Fin k, (X - C (t j)) ^ 2
  obtain ⟨hQ_mon, hQ_deg, _, _⟩ := prod_sq_props t
  have hQu : Q.eval u ≠ 0 := by
    dsimp [Q]; rw [eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
      simp [sub_ne_zero.mpr fun h ↦ hu_not ⟨j, h.symm⟩]
  let c : ℝ := (f u - p.eval u) / Q.eval u; let P : ℝ[X] := p + C c * Q
  have hFu : f u - P.eval u = 0 := by
    simp only [P, eval_add, eval_mul, eval_C, c, div_mul_cancel₀ _ hQu]; ring
  obtain ⟨ξ, _, hξI, hξ0⟩ := poly_add_sq_iterated_zeros (k := k) (r := 1) (n := 2 * k - 1)
    (by omega) ht htI hg (fun j hj ↦ hreg j (by omega)) (α := c) huI hu_not hu_fin hFu
  have hP_deg : P.natDegree ≤ 2 * k := (natDegree_add_le _ _).trans
    (max_le ((natDegree_hermitePoly_le t _ _).trans (by omega))
      ((natDegree_C_mul_le _ _).trans hQ_deg.le))
  have hP_coeff : P.coeff (2 * k) = c := by rw [coeff_add, coeff_eq_zero_of_natDegree_lt
    ((natDegree_hermitePoly_le t _ _).trans_lt (by omega)), zero_add, coeff_C_mul, ← hQ_deg,
    coeff_natDegree, hQ_mon.leadingCoeff, mul_one]
  have h0 := hξ0 0
  rw [show (2 * k - 1) + 1 = 2 * k by omega, iteratedDeriv_sub_of_differentiableOn isOpen_Ioo
    hreg (fun i _ ↦ polynomial_differentiableOn_iteratedDeriv P i _) (2 * k) le_rfl (hξI 0)] at h0
  dsimp only at h0
  rw [polynomial_iteratedDeriv_eq_factorial_mul_coeff (p := P) hP_deg, hP_coeff] at h0
  have hc_eq : c = iteratedDeriv (2 * k) f (ξ 0) / ((2 * k).factorial : ℝ) :=
    eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne') (by linarith)
  refine ⟨ξ 0, hξI 0, ?_⟩
  rw [show f u - p.eval u = c * Q.eval u by simp [c, div_mul_cancel₀ _ hQu], hc_eq]
  simp only [Q, eval_prod, eval_pow, eval_sub, eval_X, eval_C]; rfl

private lemma prod_sq_coeff_two_mul_sub_one {k : ℕ} (hk : 1 ≤ k) (v : Fin k → ℝ) :
    (∏ j : Fin k, (X - C (v j)) ^ 2).natDegree = 2 * k ∧
      (∏ j : Fin k, (X - C (v j)) ^ 2).coeff (2 * k) = 1 ∧
      (∏ j : Fin k, (X - C (v j)) ^ 2).coeff (2 * k - 1) = -2 * ∑ j : Fin k, v j := by
  classical
  have hgen : ∀ s : Finset (Fin k),
      (∏ j ∈ s, (X - C (v j)) ^ 2).natDegree ≤ 2 * #s ∧
      (∏ j ∈ s, (X - C (v j)) ^ 2).coeff (2 * #s) = 1 ∧
      (s.Nonempty → (∏ j ∈ s, (X - C (v j)) ^ 2).coeff (2 * #s - 1) = -2 * ∑ j ∈ s, v j) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hdeg_le : (∏ j ∈ insert a s, (X - C (v j)) ^ 2).natDegree ≤ 2 * #(insert a s) :=
        (natDegree_prod_le _ _).trans (by simp [natDegree_pow, mul_comm])
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha] at hdeg_le ⊢
      obtain ⟨hd, hc0, hc1⟩ := ih; set Q := ∏ j ∈ s, (X - C (v j)) ^ 2
      have hsq : (X - C (v a)) ^ 2 = X ^ 2 - C (2 * v a) * X + C (v a ^ 2) := by
        simp only [map_mul, map_ofNat, map_pow]; ring
      have hQ1 : Q.coeff (2 * #s + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have hQ2 : Q.coeff (2 * #s + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have hX2 : ∀ n, (X ^ 2 * Q).coeff (n + 2) = Q.coeff n := fun n ↦ by
        rw [pow_two, mul_assoc, coeff_X_mul, coeff_X_mul]
      refine ⟨hdeg_le, ?_, fun _ ↦ ?_⟩
      · rw [show 2 * (#s + 1) = 2 * #s + 2 by omega, hsq, add_mul, sub_mul, coeff_add, coeff_sub,
          mul_assoc, coeff_C_mul, coeff_C_mul, hX2,
          show 2 * #s + 2 = (2 * #s + 1) + 1 by omega, coeff_X_mul, hc0, hQ1, hQ2]; ring
      · rw [show 2 * (#s + 1) - 1 = 2 * #s + 1 by omega, hsq, add_mul, sub_mul, coeff_add,
          coeff_sub, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_mul, hQ1, hc0,
          Finset.sum_insert ha]
        by_cases hs_ne : s.Nonempty
        · have hs_pos := Finset.card_pos.mpr hs_ne
          rw [show 2 * #s + 1 = (2 * #s - 1) + 2 by omega, hX2, hc1 hs_ne]; ring
        · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hs_ne; simp [Q, pow_two]
  have h := hgen Finset.univ
  exact ⟨(prod_sq_props v).2.1, by simpa [Fintype.card_fin] using h.2.1,
    by simpa [Fintype.card_fin] using h.2.2 ⟨⟨0, hk⟩, Finset.mem_univ _⟩⟩

/-- Non-negativity of the `(2m - 2)`-th coefficient of the Hermite interpolant when
`0 ≤ g^{(2m - 2)}, g^{(2m - 1)}` on `(-1, 1)` and `∑ t_j < t_{m - 1} / 2`. -/
theorem coeff_two_mul_sub_two_hermite_nonneg {m : ℕ} (hm : 2 ≤ m) {t : Fin m → ℝ}
    (ht : StrictMono t) (htI : ∀ j, t j ∈ Set.Ioo (-1 : ℝ) 1)
    (hsum : ∑ j : Fin m, t j < t ⟨m - 1, by omega⟩ / 2)
    {g : ℝ → EReal} (hg : IsAdmissiblePotential g)
    (hreg : ∀ k < 2 * m,
      DifferentiableOn ℝ (iteratedDeriv k (fun s ↦ (g s).toReal)) (Set.Ioo (-1 : ℝ) 1))
    (hnonneg2 : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
      0 ≤ iteratedDeriv (2 * m - 2) (fun s ↦ (g s).toReal) s)
    (hnonneg1 : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
      0 ≤ iteratedDeriv (2 * m - 1) (fun s ↦ (g s).toReal) s) :
    0 ≤ (hermitePoly t (fun j ↦ (g (t j)).toReal)
      (fun j ↦ deriv (fun s ↦ (g s).toReal) (t j))).coeff (2 * m - 2) := by
  let f : ℝ → ℝ := fun x ↦ (g x).toReal
  let p := hermitePoly t (fun j ↦ f (t j)) (fun j ↦ deriv f (t j))
  let k := m - 1; have hk : 1 ≤ k := by omega
  let t' : Fin k → ℝ := fun j ↦ t ⟨j.1, by omega⟩; have ht' : StrictMono t' := fun _ _ h ↦ ht h
  let r := hermitePoly t' (fun j ↦ f (t' j)) (fun j ↦ deriv f (t' j))
  let P₀ : ℝ[X] := ∏ j : Fin k, (X - C (t' j)) ^ 2
  obtain ⟨L, hL⟩ : P₀ ∣ p - r := prod_sq_sub_dvd_of_eval_eq_zero ht'.injective
    (fun j ↦ by simp [p, r, t', eval_hermitePoly ht.injective, eval_hermitePoly ht'.injective])
    (fun j ↦ by simp [p, r, t', eval_derivative_hermitePoly ht.injective,
      eval_derivative_hermitePoly ht'.injective])
  obtain ⟨hP₀_deg, hP₀_c0, hP₀_c1⟩ := prod_sq_coeff_two_mul_sub_one hk t'
  have hL_deg : L.natDegree ≤ 1 := by
    by_cases hL0 : L = 0
    · simp [hL0]
    · have hp_r : (p - r).natDegree ≤ 2 * k + 1 := (natDegree_sub_le _ _).trans (max_le
        ((natDegree_hermitePoly_le t _ _).trans (by omega))
        ((natDegree_hermitePoly_le t' _ _).trans (by omega)))
      have hm₀ := natDegree_mul (prod_sq_props t').1.ne_zero hL0; rw [← hL, hP₀_deg] at hm₀; omega
  let B : ℝ := L.coeff 1; let A : ℝ := L.eval (t ⟨m - 1, by omega⟩)
  have hL_eq : P₀ * L = (P₀ * X) * C B + P₀ * C (A - B * t ⟨m - 1, by omega⟩) := by
    have h1 := eq_X_add_C_of_natDegree_le_one hL_deg
    have hA : A = B * t ⟨m - 1, by omega⟩ + L.coeff 0 := by
      dsimp [A, B]; conv_lhs => rw [h1]; simp
    rw [show L = C B * X + C (A - B * t ⟨m - 1, by omega⟩) by
      conv_lhs => rw [h1]; rw [show L.coeff 0 = A - B * t ⟨m - 1, by omega⟩ by linarith]]; ring
  have hB_nonneg : 0 ≤ B := by
    have hcoeff := congrArg (fun q : ℝ[X] ↦ q.coeff (2 * k + 1)) hL
    have hP₀_hi : P₀.coeff (2 * k + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [hP₀_deg]; omega)
    rw [coeff_sub, coeff_eq_zero_of_natDegree_lt ((natDegree_hermitePoly_le t' _ _).trans_lt
        (by omega)), sub_zero, hL_eq, coeff_add, coeff_mul_C, coeff_mul_C, coeff_mul_X, hP₀_c0,
      hP₀_hi, zero_mul, add_zero, one_mul, show 2 * k + 1 = 2 * m - 1 by omega] at hcoeff
    exact hcoeff ▸ coeff_two_mul_sub_one_hermite_nonneg hm ht htI hg hreg hnonneg1
  obtain ⟨ξ, hξI, hrem⟩ := hermite_remainder_eq_iteratedDeriv hk ht'
    (fun j ↦ htI _) hg (fun j hj ↦ hreg j (by omega)) (u := t ⟨m - 1, by omega⟩)
    ⟨(htI _).1.le, (htI _).2.le⟩ (fun ⟨j, hj⟩ ↦ by have := Fin.mk.inj (ht.injective hj); omega)
    (Or.inl (htI _).2)
  have hA_nonneg : 0 ≤ A := by
    have hP₀_pos : 0 < P₀.eval (t ⟨m - 1, by omega⟩) := by
      rw [eval_prod]; exact Finset.prod_pos fun j _ ↦ by
        simp only [eval_pow, eval_sub, eval_X, eval_C]
        exact sq_pos_of_ne_zero (sub_ne_zero.mpr (ht.injective.ne
          (show (⟨m - 1, by omega⟩ : Fin m) ≠ ⟨j.1, by omega⟩ by simp [Fin.ext_iff]; omega)))
    have hev := congrArg (eval (t ⟨m - 1, by omega⟩)) hL
    rw [eval_sub, eval_mul, show p.eval (t ⟨m - 1, by omega⟩) = f (t ⟨m - 1, by omega⟩) from
      eval_hermitePoly ht.injective _ _ ⟨m - 1, by omega⟩, hrem,
      ← (show P₀.eval (t ⟨m - 1, by omega⟩) = ∏ j : Fin k, (t ⟨m - 1, by omega⟩ - t' j) ^ 2 by
        simp [P₀, eval_prod])] at hev
    have hA_eq : iteratedDeriv (2 * k) f ξ / ((2 * k).factorial : ℝ) = A :=
      mul_left_cancel₀ hP₀_pos.ne' (by simpa [A, mul_comm] using hev)
    exact hA_eq ▸ div_nonneg (by simpa [show 2 * k = 2 * m - 2 by omega] using hnonneg2 ξ hξI)
      (Nat.cast_pos.mpr (Nat.factorial_pos _)).le
  have hcoeff := congrArg (fun q : ℝ[X] ↦ q.coeff (2 * k)) hL
  have hmulX : (P₀ * X).coeff (2 * k) = P₀.coeff (2 * k - 1) := by
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, coeff_mul_X]
  rw [coeff_sub, coeff_eq_zero_of_natDegree_lt ((natDegree_hermitePoly_le t' _ _).trans_lt
      (by omega)), sub_zero, hL_eq, coeff_add, coeff_mul_C, coeff_mul_C, hmulX, hP₀_c1, hP₀_c0,
    one_mul] at hcoeff
  have hsum_split : ∑ j : Fin m, t j = (∑ j : Fin k, t' j) + t ⟨m - 1, by omega⟩ := by
    have h1 : ∑ j : Fin m, t j = ∑ j : Fin (k + 1), t ⟨j.1, by omega⟩ :=
      Fintype.sum_equiv (finCongr (by omega : m = k + 1)) _ (fun j ↦ t ⟨j.1, by omega⟩)
        fun _ ↦ rfl
    rw [h1, Fin.sum_univ_castSucc]; rfl
  rw [show 2 * m - 2 = 2 * k by omega, hcoeff,
    show (-2 * ∑ j : Fin k, t' j) * B + (A - B * t ⟨m - 1, by omega⟩) =
      A + B * (t ⟨m - 1, by omega⟩ - 2 * ∑ j : Fin m, t j) by rw [hsum_split]; ring]
  exact add_nonneg hA_nonneg (mul_nonneg hB_nonneg (by linarith))

/-- For `m ≥ 2` and `α ≤ 0`, if `0 ≤ g^{(2m)}` on `(-1, 1)`, the modified Hermite interpolant
`q(t) + α ∏ (t - t_j)^2` satisfies `≤ g(s)` for all `s ∈ [-1, 1]` (`Theorem \ref{generalth}`). -/
theorem hermite_add_sq_prod_le_of_nonneg_deriv {m : ℕ} (hm : 2 ≤ m) {t : Fin m → ℝ}
    (ht : StrictMono t) (htI : ∀ j, t j ∈ Set.Ioo (-1 : ℝ) 1) {α : ℝ} (hα : α ≤ 0)
    {g : ℝ → EReal} (hg : IsAdmissiblePotential g)
    (hreg : ∀ k < 2 * m,
      DifferentiableOn ℝ (iteratedDeriv k (fun s ↦ (g s).toReal)) (Set.Ioo (-1 : ℝ) 1))
    (hnonneg : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
      0 ≤ iteratedDeriv (2 * m) (fun s ↦ (g s).toReal) s) :
    ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      (((hermitePoly t (fun j ↦ (g (t j)).toReal) (fun j ↦ deriv (fun x ↦ (g x).toReal) (t j)) +
        C α * ∏ j : Fin m, (X - C (t j)) ^ 2).eval s : ℝ) : EReal) ≤ g s := by
  intro s hs; refine ereal_coe_le_iff_of_Icc hg hs fun hs_fin ↦ ?_
  by_cases hs_mem : s ∈ Set.range t
  · rcases hs_mem with ⟨j, rfl⟩
    simp only [eval_add, eval_mul, eval_C, (prod_sq_props t).2.2.1 j, mul_zero, add_zero]
    exact (eval_hermitePoly ht.injective _ _ j).le
  obtain ⟨ξ, hξI, hrem⟩ :=
    hermite_remainder_eq_iteratedDeriv (by omega : 1 ≤ m) ht htI hg hreg hs hs_mem hs_fin
  have hprod : 0 ≤ ∏ j : Fin m, (s - t j) ^ 2 := Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  have hα_nonpos : α * ∏ j : Fin m, (s - t j) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hα hprod
  have hterm : 0 ≤ iteratedDeriv (2 * m) (fun s ↦ (g s).toReal) ξ /
      ((2 * m).factorial : ℝ) * ∏ j : Fin m, (s - t j) ^ 2 :=
    mul_nonneg (div_nonneg (hnonneg ξ hξI) (Nat.cast_pos.mpr (Nat.factorial_pos _)).le) hprod
  simp only [eval_add, eval_mul, eval_C, eval_prod, eval_pow, eval_sub, eval_X]; linarith

/-- For `m ≥ 2` and `α ≤ 0`, if `0 < g^{(2m)}` on `(-1, 1)`, the modified Hermite interpolant
`q(t) + α ∏ (t - t_j)^2` satisfies strict inequality `< g(s)` off the node set
(`Theorem \ref{generalth}`). -/
theorem hermite_add_sq_prod_lt_of_pos_deriv {m : ℕ} (hm : 2 ≤ m) {t : Fin m → ℝ}
    (ht : StrictMono t) (htI : ∀ j, t j ∈ Set.Ioo (-1 : ℝ) 1) {α : ℝ} (hα : α ≤ 0)
    {g : ℝ → EReal} (hg : IsAdmissiblePotential g)
    (hreg : ∀ k < 2 * m,
      DifferentiableOn ℝ (iteratedDeriv k (fun s ↦ (g s).toReal)) (Set.Ioo (-1 : ℝ) 1))
    (hpos : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, 0 < iteratedDeriv (2 * m) (fun s ↦ (g s).toReal) s) :
    ∀ s ∈ Set.Icc (-1 : ℝ) 1, s ∉ Set.range t →
      (((hermitePoly t (fun j ↦ (g (t j)).toReal) (fun j ↦ deriv (fun x ↦ (g x).toReal) (t j)) +
        C α * ∏ j : Fin m, (X - C (t j)) ^ 2).eval s : ℝ) : EReal) < g s := by
  intro s hs hs_mem; refine ereal_coe_lt_iff_of_Icc hg hs fun hs_fin ↦ ?_
  obtain ⟨ξ, hξI, hrem⟩ :=
    hermite_remainder_eq_iteratedDeriv (by omega : 1 ≤ m) ht htI hg hreg hs hs_mem hs_fin
  have hprod : 0 < ∏ j : Fin m, (s - t j) ^ 2 :=
    Finset.prod_pos fun j _ ↦ sq_pos_of_ne_zero (sub_ne_zero.mpr fun h ↦ hs_mem ⟨j, h.symm⟩)
  have hα_nonpos := mul_nonpos_of_nonpos_of_nonneg hα hprod.le
  have hterm : 0 < iteratedDeriv (2 * m) (fun s ↦ (g s).toReal) ξ /
      ((2 * m).factorial : ℝ) * ∏ j : Fin m, (s - t j) ^ 2 :=
    mul_pos (div_pos (hpos ξ hξI) (Nat.cast_pos.mpr (Nat.factorial_pos _))) hprod
  simp only [eval_add, eval_mul, eval_C, eval_prod, eval_pow, eval_sub, eval_X]; linarith

end Papers.arxiv_2301_06623

end
