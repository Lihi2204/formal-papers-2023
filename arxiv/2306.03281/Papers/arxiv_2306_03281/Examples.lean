module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Alves, Jean Lelis, Diego Marques,
   Pavel Trojovský, "On the Exceptional Set of Transcendental Entire Functions in Several
   Variables", arXiv:2306.03281 (v1), https://arxiv.org/abs/2306.03281v1, DOI:
   https://doi.org/10.1017/S0004972723001041. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03281.Defs

import PaperLib.NumberTheory.SiegelShidlovsky.Defs
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.RingTheory.Algebraic.Integral
import Papers.arxiv_2306_03281.AlgebraicEntire

/-!
# Exponential Examples and Exceptional Sets (`arXiv:2306.03281v1`)

Transcendence of compositions of `Complex.exp` with nonconstant multivariate polynomials and
explicit exceptional sets of $\exp(w + z)$, $\exp(wz)$, and $\exp(\prod_{k=1}^n P_k(w, z))$
with algebraic-coefficient polynomials via Hermite--Lindemann (`arXiv:2306.03281v1`, Section 1).

## Main declarations

* `Papers.arxiv_2306_03281.isTranscendentalEntire_exp_mvPolynomial`:
  `z ↦ Complex.exp (Q.eval z)` is transcendental entire for every nonconstant multivariate
  polynomial `Q : MvPolynomial (Fin m) ℂ`.
* `Papers.arxiv_2306_03281.isTranscendentalEntire_exp_add`: `z ↦ Complex.exp (z 0 + z 1)` is
  transcendental entire.
* `Papers.arxiv_2306_03281.isTranscendentalEntire_exp_mul`: `z ↦ Complex.exp (z 0 * z 1)` is
  transcendental entire.
* `Papers.arxiv_2306_03281.exceptionalSet_exp_add`: the exceptional set of
  `z ↦ Complex.exp (z 0 + z 1)` is `{![α, -α] | α ∈ Q̄}`.
* `Papers.arxiv_2306_03281.exceptionalSet_exp_mul`: the exceptional set of
  `z ↦ Complex.exp (z 0 * z 1)` is `(Q̄ × {0}) ∪ ({0} × Q̄)`.
* `Papers.arxiv_2306_03281.exceptionalSet_exp_fin_prod`: the exceptional set of
  `z ↦ Complex.exp (∏ k, P_k.eval z)` for algebraic-coefficient polynomials `P_k` is the union of
  their algebraic zero loci `⋃ k, {u ∈ Q̄^2 | P_k.eval u = 0}`.
* `Papers.arxiv_2306_03281.isTranscendentalEntire_exp_fin_prod`:
  `z ↦ Complex.exp (∏ k, P_k.eval z)` is transcendental entire whenever `∏ k, P_k` is
  nonconstant.

## Source correspondence

In `main.tex` (lines 175--190):

* Lines 175--182: `Papers.arxiv_2306_03281.isTranscendentalEntire_exp_mvPolynomial`,
  `Papers.arxiv_2306_03281.isTranscendentalEntire_exp_add`,
  `Papers.arxiv_2306_03281.isTranscendentalEntire_exp_mul`,
  `Papers.arxiv_2306_03281.exceptionalSet_exp_add`,
  `Papers.arxiv_2306_03281.exceptionalSet_exp_mul`.
* Lines 183--190: `Papers.arxiv_2306_03281.exceptionalSet_exp_fin_prod`,
  `Papers.arxiv_2306_03281.isTranscendentalEntire_exp_fin_prod`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2306_03281

open scoped Polynomial

private lemma exists_norm_eval_mul_le_pow (p : ℂ[X]) (w₀ : ℂ) {n : ℕ} (hn : p.natDegree ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → ‖p.eval ((x : ℂ) * w₀)‖ ≤ C * x ^ n := by
  let M : ℝ := max 1 ‖w₀‖
  have hM1 : 1 ≤ M := le_max_left 1 ‖w₀‖
  have hwM : ‖w₀‖ ≤ M := le_max_right 1 ‖w₀‖
  refine ⟨∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖ * M ^ n,
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (by positivity) n),
    fun x hx ↦ ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkn : k ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hn
  calc
    ‖p.coeff k * ((x : ℂ) * w₀) ^ k‖
        = ‖p.coeff k‖ * (x ^ k * ‖w₀‖ ^ k) := by
          rw [norm_mul, norm_pow, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), mul_pow]
    _ ≤ ‖p.coeff k‖ * (x ^ n * M ^ n) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          refine mul_le_mul (pow_le_pow_right₀ hx hkn) ?_ (by positivity) (by positivity)
          exact (pow_le_pow_left₀ (norm_nonneg _) hwM k).trans (pow_le_pow_right₀ hM1 hkn)
    _ = ‖p.coeff k‖ * M ^ n * x ^ n := by ring

private lemma isAlgebraic_mvPolynomial_eval {m : ℕ} {u : Fin m → ℂ}
    (hu : ∀ i, IsAlgebraic ℚ (u i)) {p : MvPolynomial (Fin m) ℂ}
    (hp : ∀ α, IsAlgebraic ℚ (p.coeff α)) :
    IsAlgebraic ℚ (MvPolynomial.eval u p) := by
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_induction _ (fun x ↦ IsAlgebraic ℚ x) (fun _ _ ha hb ↦ ha.add hb)
    isAlgebraic_zero fun α _ ↦ ?_
  refine (hp α).mul ?_
  exact Finset.prod_induction _ (fun x ↦ IsAlgebraic ℚ x) (fun _ _ ha hb ↦ ha.mul hb)
    isAlgebraic_one fun i _ ↦ (hu i).pow (α i)

/-- For every nonconstant multivariate polynomial `Q : MvPolynomial (Fin m) ℂ`, the entire
exponential composition `z ↦ Complex.exp (MvPolynomial.eval z Q)` is transcendental entire. -/
theorem isTranscendentalEntire_exp_mvPolynomial {m : ℕ} (Q : MvPolynomial (Fin m) ℂ)
    (hQ : Q ≠ MvPolynomial.C (MvPolynomial.eval 0 Q)) :
    IsTranscendentalEntire (fun z : Fin m → ℂ ↦ Complex.exp (MvPolynomial.eval z Q)) := by
  refine isTranscendentalEntire_iff_differentiable_and_not_mvPolynomial.mpr
    ⟨Complex.differentiable_exp.comp (differentiable_mvPolynomial_eval Q), fun P hP ↦ ?_⟩
  have hz₁_ex : ∃ z₁ : Fin m → ℂ, MvPolynomial.eval z₁ Q ≠ MvPolynomial.eval 0 Q := by
    by_contra hcon
    push Not at hcon
    apply hQ
    exact MvPolynomial.funext fun z ↦ by simp [hcon z]
  obtain ⟨z₁, hz₁⟩ := hz₁_ex
  let ψ : Fin m → ℂ[X] := fun i ↦ Polynomial.C (z₁ i) * Polynomial.X
  let r : ℂ[X] := MvPolynomial.eval₂ Polynomial.C ψ Q
  let s : ℂ[X] := MvPolynomial.eval₂ Polynomial.C ψ P
  have heval_smul (q : MvPolynomial (Fin m) ℂ) (t : ℂ) :
      (MvPolynomial.eval₂ Polynomial.C ψ q).eval t = MvPolynomial.eval (t • z₁) q := by
    simp only [MvPolynomial.polynomial_eval_eval₂]
    have hhom : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ := by ext; simp
    have harg : (fun i : Fin m ↦ Polynomial.eval t (ψ i)) = t • z₁ := by
      ext i
      simp only [ψ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Pi.smul_apply, smul_eq_mul]
      ring
    rw [hhom, harg, MvPolynomial.eval₂_id]
  have hexp_rs : ∀ t : ℂ, Complex.exp (r.eval t) = s.eval t := fun t ↦ by
    rw [heval_smul Q t, heval_smul P t]
    exact congrFun hP (t • z₁)
  have hr_ne_const : r.eval 0 ≠ r.eval 1 := by
    rw [heval_smul Q 0, zero_smul, heval_smul Q 1, one_smul]
    exact hz₁.symm
  have hr_deg_pos : 1 ≤ r.natDegree := by
    refine Nat.one_le_iff_ne_zero.mpr fun hdeg ↦ hr_ne_const ?_
    have hrC := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    rw [hrC, Polynomial.eval_C, Polynomial.eval_C]
  have hr0 : r ≠ 0 := fun h0 ↦ by simp [h0] at hr_deg_pos
  let d : ℕ := r.natDegree
  let a : ℂ := r.leadingCoeff
  have ha0 : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hr0
  let w₀ : ℂ := Complex.exp (Complex.log a⁻¹ / (d : ℂ))
  have hw₀_pow : a * w₀ ^ d = 1 := by
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow : w₀ ^ d = a⁻¹ := by
      dsimp [w₀]
      rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hd0, Complex.exp_log (inv_ne_zero ha0)]
    rw [hpow, mul_inv_cancel₀ ha0]
  obtain ⟨C₁, -, hC₁⟩ :=
    exists_norm_eval_mul_le_pow r.eraseLead w₀ (Polynomial.eraseLead_natDegree_le r)
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_eval_mul_le_pow s w₀ le_rfl
  have hexp_bound : ∀ y : ℝ, max 1 C₁ ≤ y → Real.exp y ≤ C₂ * (2 * y) ^ s.natDegree := by
    intro y hy
    let x : ℝ := 2 * y
    have hy1 : 1 ≤ y := (le_max_left 1 C₁).trans hy
    have hyC₁ : C₁ ≤ y := (le_max_right 1 C₁).trans hy
    have hx1 : 1 ≤ x := by linarith
    have hx_2C₁ : 2 * C₁ ≤ x := by linarith
    have hr_split : r.eval ((x : ℂ) * w₀) = r.eraseLead.eval ((x : ℂ) * w₀) + (x : ℂ) ^ d := by
      conv_lhs => rw [← Polynomial.eraseLead_add_C_mul_X_pow r]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, mul_pow]
      change r.eraseLead.eval ((x : ℂ) * w₀) + a * ((x : ℂ) ^ d * w₀ ^ d) =
        r.eraseLead.eval ((x : ℂ) * w₀) + (x : ℂ) ^ d
      rw [mul_left_comm, hw₀_pow, mul_one]
    have hr_re : (r.eval ((x : ℂ) * w₀)).re = (r.eraseLead.eval ((x : ℂ) * w₀)).re + x ^ d := by
      rw [hr_split, Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re]
    have herase_bound : -(x ^ d / 2) ≤ (r.eraseLead.eval ((x : ℂ) * w₀)).re := by
      have hre_neg : -(C₁ * x ^ (d - 1)) ≤ (r.eraseLead.eval ((x : ℂ) * w₀)).re :=
        (abs_le.mp ((Complex.abs_re_le_norm _).trans (hC₁ x hx1))).1
      have hpow_d : x * x ^ (d - 1) = x ^ d := by
        have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel hr_deg_pos).symm
        conv_rhs => rw [hd_eq, pow_succ']
      have hC₁_half : C₁ * x ^ (d - 1) ≤ x ^ d / 2 := by
        calc
          C₁ * x ^ (d - 1) ≤ (x / 2) * x ^ (d - 1) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = x * x ^ (d - 1) / 2 := by ring
          _ = x ^ d / 2 := by rw [hpow_d]
      linarith
    have hy_re : y ≤ (r.eval ((x : ℂ) * w₀)).re := by
      have hx_pow : x ≤ x ^ d := le_self_pow₀ hx1 (by omega)
      have hhalf : y ≤ x ^ d / 2 := by
        dsimp [x]
        linarith
      linarith
    calc
      Real.exp y ≤ Real.exp (r.eval ((x : ℂ) * w₀)).re := Real.exp_le_exp.mpr hy_re
      _ = ‖Complex.exp (r.eval ((x : ℂ) * w₀))‖ := (Complex.norm_exp _).symm
      _ = ‖s.eval ((x : ℂ) * w₀)‖ := by rw [hexp_rs]
      _ ≤ C₂ * x ^ s.natDegree := hC₂ x hx1
  let M : ℝ := C₂ * 2 ^ s.natDegree + 1
  have hM_pos : 0 < M := by positivity
  have h_ev : ∀ᶠ y : ℝ in Filter.atTop, ‖y ^ s.natDegree‖ ≤ (2 * M)⁻¹ * ‖Real.exp y‖ :=
    (Real.isLittleO_pow_exp_atTop (n := s.natDegree)).bound (by positivity)
  obtain ⟨y, hy_o, hy_ge⟩ := (h_ev.and (Filter.eventually_ge_atTop (max 1 C₁))).exists
  have hy1 : 1 ≤ y := (le_max_left 1 C₁).trans hy_ge
  have hy_norm : y ^ s.natDegree ≤ (2 * M)⁻¹ * Real.exp y := by
    simpa [Real.norm_of_nonneg (by positivity : 0 ≤ y ^ s.natDegree),
      Real.norm_of_nonneg (Real.exp_pos y).le] using hy_o
  have hcontra : Real.exp y ≤ Real.exp y / 2 := by
    calc
      Real.exp y ≤ C₂ * (2 * y) ^ s.natDegree := hexp_bound y hy_ge
      _ = (C₂ * 2 ^ s.natDegree) * y ^ s.natDegree := by rw [mul_pow]; ring
      _ ≤ M * y ^ s.natDegree := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (by positivity)
      _ ≤ M * ((2 * M)⁻¹ * Real.exp y) := mul_le_mul_of_nonneg_left hy_norm hM_pos.le
      _ = Real.exp y / 2 := by field_simp
  linarith [Real.exp_pos y]

/-- The entire function `z ↦ Complex.exp (z 0 + z 1)` on `Fin 2 → ℂ` is transcendental entire. -/
theorem isTranscendentalEntire_exp_add :
    IsTranscendentalEntire (fun z : Fin 2 → ℂ ↦ Complex.exp (z 0 + z 1)) := by
  let Q : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 + MvPolynomial.X 1
  have hQ : Q ≠ MvPolynomial.C (MvPolynomial.eval 0 Q) := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : ℂ))) h0
    simp [Q] at hev
  simpa [Q] using isTranscendentalEntire_exp_mvPolynomial Q hQ

/-- The entire function `z ↦ Complex.exp (z 0 * z 1)` on `Fin 2 → ℂ` is transcendental entire. -/
theorem isTranscendentalEntire_exp_mul :
    IsTranscendentalEntire (fun z : Fin 2 → ℂ ↦ Complex.exp (z 0 * z 1)) := by
  let Q : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 * MvPolynomial.X 1
  have hQ : Q ≠ MvPolynomial.C (MvPolynomial.eval 0 Q) := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : ℂ))) h0
    simp [Q] at hev
  simpa [Q] using isTranscendentalEntire_exp_mvPolynomial Q hQ

/-- The exceptional set of `z ↦ Complex.exp (z 0 + z 1)` is `{![α, -α] | IsAlgebraic ℚ α}`. -/
theorem exceptionalSet_exp_add :
    exceptionalSet (fun z : Fin 2 → ℂ ↦ Complex.exp (z 0 + z 1)) =
      {u : Fin 2 → ℂ | ∃ α : ℂ, IsAlgebraic ℚ α ∧ u = ![α, -α]} := by
  ext u
  rw [mem_exceptionalSet_iff]
  constructor
  · rintro ⟨hu, hexp⟩
    have hsum_alg : IsAlgebraic ℚ (u 0 + u 1) := (hu 0).add (hu 1)
    have hsum_zero : u 0 + u 1 = 0 := by
      by_contra hne
      exact Complex.transcendental_rat_exp_of_isAlgebraic hne hsum_alg hexp
    refine ⟨u 0, hu 0, ?_⟩
    ext i
    fin_cases i
    · rfl
    · simp [eq_neg_of_add_eq_zero_right hsum_zero]
  · rintro ⟨α, hα, rfl⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact hα
      · exact hα.neg
    · simp [isAlgebraic_one]

/-- The exceptional set of `z ↦ Complex.exp (z 0 * z 1)` is
`{u | (IsAlgebraic ℚ (u 0) ∧ u 1 = 0) ∨ (u 0 = 0 ∧ IsAlgebraic ℚ (u 1))}`. -/
theorem exceptionalSet_exp_mul :
    exceptionalSet (fun z : Fin 2 → ℂ ↦ Complex.exp (z 0 * z 1)) =
      {u : Fin 2 → ℂ | (IsAlgebraic ℚ (u 0) ∧ u 1 = 0) ∨ (u 0 = 0 ∧ IsAlgebraic ℚ (u 1))} := by
  ext u
  rw [mem_exceptionalSet_iff]
  constructor
  · rintro ⟨hu, hexp⟩
    have hmul_alg : IsAlgebraic ℚ (u 0 * u 1) := (hu 0).mul (hu 1)
    have hmul_zero : u 0 * u 1 = 0 := by
      by_contra hne
      exact Complex.transcendental_rat_exp_of_isAlgebraic hne hmul_alg hexp
    rcases mul_eq_zero.mp hmul_zero with h0 | h1
    · exact Or.inr ⟨h0, hu 1⟩
    · exact Or.inl ⟨hu 0, h1⟩
  · rintro (⟨hu0, hu1⟩ | ⟨hu0, hu1⟩)
    · refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i
        · exact hu0
        · simpa [hu1] using isAlgebraic_zero
      · simp [hu1, isAlgebraic_one]
    · refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i
        · simpa [hu0] using isAlgebraic_zero
        · exact hu1
      · simp [hu0, isAlgebraic_one]

/-- The exceptional set of `z ↦ Complex.exp (∏ k, MvPolynomial.eval z (P k))` for polynomials
`P : Fin n → MvPolynomial (Fin 2) ℂ` with algebraic coefficients is the union of the algebraic
zero loci `{u | (∀ i, IsAlgebraic ℚ (u i)) ∧ MvPolynomial.eval u (P k) = 0}`. -/
theorem exceptionalSet_exp_fin_prod {n : ℕ} (P : Fin n → MvPolynomial (Fin 2) ℂ)
    (hP : ∀ k α, IsAlgebraic ℚ ((P k).coeff α)) :
    exceptionalSet (fun z : Fin 2 → ℂ ↦ Complex.exp (∏ k, MvPolynomial.eval z (P k))) =
      ⋃ k : Fin n,
        {u : Fin 2 → ℂ | (∀ i, IsAlgebraic ℚ (u i)) ∧ MvPolynomial.eval u (P k) = 0} := by
  ext u
  rw [mem_exceptionalSet_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨hu, hexp⟩
    have hprod_alg : IsAlgebraic ℚ (∏ k, MvPolynomial.eval u (P k)) :=
      Finset.prod_induction _ (fun x ↦ IsAlgebraic ℚ x) (fun _ _ ha hb ↦ ha.mul hb)
        isAlgebraic_one fun k _ ↦ isAlgebraic_mvPolynomial_eval hu (hP k)
    have hprod_zero : ∏ k, MvPolynomial.eval u (P k) = 0 := by
      by_contra hne
      exact Complex.transcendental_rat_exp_of_isAlgebraic hne hprod_alg hexp
    obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hprod_zero
    exact ⟨k, hu, hk⟩
  · rintro ⟨k, hu, hk⟩
    refine ⟨hu, ?_⟩
    have hprod_zero : ∏ j, MvPolynomial.eval u (P j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) hk
    simp [hprod_zero, isAlgebraic_one]

/-- For every family `P : Fin n → MvPolynomial (Fin 2) ℂ` whose product `∏ k, P k` is nonconstant,
the entire function `z ↦ Complex.exp (∏ k, MvPolynomial.eval z (P k))` is transcendental entire. -/
theorem isTranscendentalEntire_exp_fin_prod {n : ℕ} (P : Fin n → MvPolynomial (Fin 2) ℂ)
    (hnc : ∏ k, P k ≠ MvPolynomial.C (MvPolynomial.eval 0 (∏ k, P k))) :
    IsTranscendentalEntire (fun z : Fin 2 → ℂ ↦ Complex.exp (∏ k, MvPolynomial.eval z (P k))) := by
  have hfun : (fun z : Fin 2 → ℂ ↦ Complex.exp (∏ k, MvPolynomial.eval z (P k))) =
      fun z : Fin 2 → ℂ ↦ Complex.exp (MvPolynomial.eval z (∏ k, P k)) := by
    ext z
    rw [map_prod]
  rw [hfun]
  exact isTranscendentalEntire_exp_mvPolynomial (∏ k, P k) hnc

end Papers.arxiv_2306_03281
