module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Laneve, "Quantum Signal Processing,
   Phase Extraction, and Proportional Sampling", arXiv:2303.11077,
   https://arxiv.org/abs/2303.11077. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11077.Defs
import Papers.arxiv_2303_11077.Fourier
import TauCeti.Algebra.Quaternion.ComplexMatrix

/-!
# Haah Algebra and Low Sub-Algebra Foundations (Appendix A)

Algebraic closure, Laurent coefficient matrix expansion, `SU(2)` quaternionic symmetry, and
primitive factor representations for the Haah algebra `H` and Low sub-algebra `L`
(`main.tex:584-622`) of Lorenzo Laneve, *"Quantum Signal Processing, Phase Extraction, and
Proportional Sampling"* (`arXiv:2303.11077`).
-/

open scoped Matrix ComplexOrder Quaternion
open LaurentPolynomial

namespace Papers.arxiv_2303_11077

public section

/-! ## Section 1: Laurent Polynomial Support, Orthogonality, and Haah Algebra Closure -/

/-- A complex Laurent polynomial that vanishes everywhere on `Circle` is identically zero. -/
theorem laurentEvalCircle_eq_zero_iff (P : LaurentPolynomial ℂ) :
    (∀ w : Circle, laurentEvalCircle P w = 0) ↔ P = 0 := by
  constructor
  · intro h
    ext k
    have hzero : ∫ t in (-Real.pi)..Real.pi,
        laurentEvalCircle P (Circle.exp t) * Complex.exp (-(k : ℂ) * Complex.I * (t : ℂ)) = 0 := by
      have hc : Set.EqOn
          (fun t : ℝ ↦ laurentEvalCircle P (Circle.exp t) *
            Complex.exp (-(k : ℂ) * Complex.I * (t : ℂ)))
          (fun _ ↦ (0 : ℂ)) (Set.uIcc (-Real.pi) Real.pi) := by
        intro t _; simp [h (Circle.exp t)]
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
    have hsum : ∀ t : ℝ, laurentEvalCircle P (Circle.exp t) *
        Complex.exp (-(k : ℂ) * Complex.I * (t : ℂ)) =
        ∑ j ∈ P.coeff.support,
          P.coeff j * Complex.exp (((j - k : ℤ) : ℂ) * Complex.I * (t : ℂ)) := by
      intro t
      have hP : laurentEvalCircle P (Circle.exp t) =
          ∑ j ∈ P.coeff.support, P.coeff j * ((Circle.exp t : ℂ) ^ j) := by
        conv_lhs => rw [show P = ∑ j ∈ P.coeff.support, C (P.coeff j) * T j from by
          ext m
          rw [coeff_finset_sum]
          have hterm : ∀ j ∈ P.coeff.support,
              (C (P.coeff j) * T j).coeff m = if j = m then P.coeff j else 0 := by
            intro j _; simp [coeff_C_mul_T_eq]
          rw [Finset.sum_congr rfl hterm]
          by_cases hm : m ∈ P.coeff.support
          · simp [hm]
          · simp [hm, Finsupp.notMem_support_iff.mp hm]]
        simp only [laurentEvalCircle_sum, laurentEvalCircle_mul, laurentEvalCircle_C,
          laurentEvalCircle_T]
      rw [hP, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_assoc, Circle.coe_exp, ← Complex.exp_int_mul, ← Complex.exp_add]
      congr 2
      push_cast; ring
    have hint : ∫ t in (-Real.pi)..Real.pi,
        laurentEvalCircle P (Circle.exp t) * Complex.exp (-(k : ℂ) * Complex.I * (t : ℂ)) =
        ∑ j ∈ P.coeff.support, P.coeff j *
          ∫ t in (-Real.pi)..Real.pi,
            Complex.exp (((j - k : ℤ) : ℂ) * Complex.I * (t : ℂ)) := by
      rw [intervalIntegral.integral_congr fun t _ ↦ hsum t,
        intervalIntegral_finset_sum (s := P.coeff.support)
          (f := fun j t ↦ P.coeff j * Complex.exp (((j - k : ℤ) : ℂ) * Complex.I * (t : ℂ)))
          fun j _ ↦ (Continuous.intervalIntegrable (by fun_prop) _ _)]
      refine Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _
    rw [hzero] at hint
    have heval : ∑ j ∈ P.coeff.support, P.coeff j *
        ∫ t in (-Real.pi)..Real.pi,
          Complex.exp (((j - k : ℤ) : ℂ) * Complex.I * (t : ℂ)) =
        P.coeff k * ((2 * Real.pi : ℝ) : ℂ) := by
      have hterm : ∀ j ∈ P.coeff.support,
          P.coeff j * ∫ t in (-Real.pi)..Real.pi,
            Complex.exp (((j - k : ℤ) : ℂ) * Complex.I * (t : ℂ)) =
          if j = k then P.coeff j * ((2 * Real.pi : ℝ) : ℂ) else 0 := by
        intro j _
        have hint_jk := integral_exp_int_mul_I (j - k)
        have hrew : (∫ t in (-Real.pi)..Real.pi,
            Complex.exp (((j - k : ℤ) : ℂ) * Complex.I * (t : ℂ))) =
            if j - k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
          simpa using hint_jk
        rw [hrew]
        by_cases hjk : j = k
        · subst hjk; simp
        · have hne : j - k ≠ 0 := sub_ne_zero.mpr hjk
          simp [hjk, hne]
      rw [Finset.sum_congr rfl hterm]
      by_cases hk : k ∈ P.coeff.support
      · simp [hk]
      · simp [hk, Finsupp.notMem_support_iff.mp hk]
    rw [heval] at hint
    have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
    have hmul0 : P.coeff k * ((2 * Real.pi : ℝ) : ℂ) = 0 := hint.symm
    exact (mul_eq_zero.mp hmul0).resolve_right h2pi
  · rintro rfl w; simp

/-- A real Laurent polynomial that vanishes on `Circle` is identically zero. -/
theorem realLaurentEvalCircle_eq_zero_iff (p : LaurentPolynomial ℝ) :
    (∀ w : Circle, realLaurentEvalCircle p w = 0) ↔ p = 0 := by
  constructor
  · intro h
    have hC : mapRealToComplexLaurent p = 0 := by
      rw [← laurentEvalCircle_eq_zero_iff]
      intro w
      rw [laurentEvalCircle_mapReal]
      exact h w
    ext k
    have hk : (mapRealToComplexLaurent p).coeff k = 0 := by rw [hC]; simp
    have hcast : ((p.coeff k : ℝ) : ℂ) = 0 := by
      simpa [mapRealToComplexLaurent_coeff] using hk
    exact Complex.ofReal_eq_zero.mp hcast
  · rintro rfl w; simp

theorem realLaurentEvalCircle_invert (p : LaurentPolynomial ℝ) (w : Circle) :
    realLaurentEvalCircle (LaurentPolynomial.invert p) w = realLaurentEvalCircle p w⁻¹ := by
  rw [← laurentEvalCircle_mapReal, ← laurentEvalCircle_mapReal]
  have hcomm : mapRealToComplexLaurent (LaurentPolynomial.invert p) =
      LaurentPolynomial.invert (mapRealToComplexLaurent p) := by
    ext k
    simp [mapRealToComplexLaurent_coeff, LaurentPolynomial.invert_apply]
  rw [hcomm, laurentEvalCircle_invert]

theorem laurentDegree_le_iff_gt_zero {R : Type*} [Semiring R] (P : LaurentPolynomial R) (n : ℕ) :
    laurentDegree P ≤ n ↔ ∀ k : ℤ, n < k.natAbs → P.coeff k = 0 := by
  rw [laurentDegree_le_iff]
  constructor
  · intro h k hk
    by_contra hne
    exact absurd (h k hne) (not_le.mpr hk)
  · intro h k hne
    by_contra hlt
    exact hne (h k (not_le.mp hlt))

theorem laurentDegree_invert {R : Type*} [CommSemiring R] (P : LaurentPolynomial R) :
    laurentDegree (LaurentPolynomial.invert P) = laurentDegree P := by
  apply le_antisymm <;> rw [laurentDegree_le_iff_gt_zero] <;> intro k hk
  · rw [LaurentPolynomial.invert_apply]
    exact (laurentDegree_le_iff_gt_zero P _).mp le_rfl (-k) (by simpa using hk)
  · have h := (laurentDegree_le_iff_gt_zero (LaurentPolynomial.invert P) _).mp le_rfl
      (-k) (by simpa using hk)
    simpa [LaurentPolynomial.invert_apply] using h

theorem laurentDegree_neg {R : Type*} [Ring R] (P : LaurentPolynomial R) :
    laurentDegree (-P) = laurentDegree P := by
  apply le_antisymm <;> rw [laurentDegree_le_iff_gt_zero] <;> intro k hk
  · rw [laurentCoeff_neg, (laurentDegree_le_iff_gt_zero P _).mp le_rfl k hk, neg_zero]
  · have h := (laurentDegree_le_iff_gt_zero (-P) _).mp le_rfl k hk
    rw [laurentCoeff_neg] at h
    exact neg_eq_zero.mp h

theorem laurentDegree_add_le {R : Type*} [Semiring R] (P Q : LaurentPolynomial R) :
    laurentDegree (P + Q) ≤ max (laurentDegree P) (laurentDegree Q) := by
  rw [laurentDegree_le_iff_gt_zero]
  intro k hk
  rw [laurentCoeff_add,
    (laurentDegree_le_iff_gt_zero P _).mp (le_max_left _ _) k hk,
    (laurentDegree_le_iff_gt_zero Q _).mp (le_max_right _ _) k hk, add_zero]

theorem laurentDegree_sub_le {R : Type*} [Ring R] (P Q : LaurentPolynomial R) :
    laurentDegree (P - Q) ≤ max (laurentDegree P) (laurentDegree Q) := by
  rw [sub_eq_add_neg]
  simpa [laurentDegree_neg] using laurentDegree_add_le P (-Q)

theorem laurentCoeff_mul {R : Type*} [CommSemiring R] (p q : LaurentPolynomial R) (k : ℤ) :
    (p * q).coeff k = ∑ x ∈ p.coeff.support, p.coeff x * q.coeff (k - x) := by
  have hp : p = ∑ x ∈ p.coeff.support, C (p.coeff x) * T x := by
    ext m
    rw [coeff_finset_sum]
    have hterm : ∀ x ∈ p.coeff.support,
        (C (p.coeff x) * T x).coeff m = if x = m then p.coeff x else 0 := by
      intro x _; simp [coeff_C_mul_T_eq]
    rw [Finset.sum_congr rfl hterm]
    by_cases hm : m ∈ p.coeff.support
    · simp [hm]
    · simp [hm, Finsupp.notMem_support_iff.mp hm]
  conv_lhs => rw [hp]
  rw [Finset.sum_mul, coeff_finset_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_assoc, laurentCoeff_C_mul, laurentCoeff_T_mul]

theorem laurentDegree_mul_le {R : Type*} [CommSemiring R] (P Q : LaurentPolynomial R) :
    laurentDegree (P * Q) ≤ laurentDegree P + laurentDegree Q := by
  rw [laurentDegree_le_iff_gt_zero]
  intro k hk
  rw [laurentCoeff_mul]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases h1 : laurentDegree P < x.natAbs
  · rw [(laurentDegree_le_iff_gt_zero P _).mp le_rfl x h1, zero_mul]
  · have h2 : laurentDegree Q < (k - x).natAbs := by omega
    rw [(laurentDegree_le_iff_gt_zero Q _).mp le_rfl (k - x) h2, mul_zero]

theorem laurentDegree_C {R : Type*} [Semiring R] (a : R) :
    laurentDegree (C a) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [laurentDegree_le_iff_gt_zero]
  intro k hk
  have hne : k ≠ 0 := by omega
  simp [hne]

theorem laurentDegree_C_mul_le {R : Type*} [CommSemiring R] (a : R) (P : LaurentPolynomial R) :
    laurentDegree (C a * P) ≤ laurentDegree P := by
  have h := laurentDegree_mul_le (C a) P
  rwa [laurentDegree_C, zero_add] at h

theorem laurentDegree_T_mul_le {R : Type*} [CommSemiring R] (m : ℤ) (P : LaurentPolynomial R) :
    laurentDegree (T m * P) ≤ m.natAbs + laurentDegree P := by
  rw [laurentDegree_le_iff_gt_zero]
  intro k hk
  rw [laurentCoeff_T_mul]
  exact (laurentDegree_le_iff_gt_zero P _).mp le_rfl (k - m) (by omega)

theorem isEvenLaurent_iff_odd_zero {R : Type*} [Semiring R] (p : LaurentPolynomial R) :
    IsEvenLaurent p ↔ ∀ k : ℤ, Odd k → p.coeff k = 0 := by
  constructor
  · intro h k hk
    by_contra hne
    exact Int.not_even_iff_odd.mpr hk (h k hne)
  · intro h k hne
    by_contra hnev
    exact hne (h k (Int.not_even_iff_odd.mp hnev))

theorem isOddLaurent_iff_even_zero {R : Type*} [Semiring R] (p : LaurentPolynomial R) :
    IsOddLaurent p ↔ ∀ k : ℤ, Even k → p.coeff k = 0 := by
  constructor
  · intro h k hk
    by_contra hne
    exact Int.not_odd_iff_even.mpr hk (h k hne)
  · intro h k hne
    by_contra hnodd
    exact hne (h k (Int.not_odd_iff_even.mp hnodd))

theorem isEvenLaurent_invert {R : Type*} [CommSemiring R] {p : LaurentPolynomial R}
    (hp : IsEvenLaurent p) : IsEvenLaurent (LaurentPolynomial.invert p) := by
  rw [isEvenLaurent_iff_odd_zero] at hp ⊢
  intro k hk
  rw [LaurentPolynomial.invert_apply]
  exact hp (-k) (by simpa using hk)

theorem isOddLaurent_invert {R : Type*} [CommSemiring R] {p : LaurentPolynomial R}
    (hp : IsOddLaurent p) : IsOddLaurent (LaurentPolynomial.invert p) := by
  rw [isOddLaurent_iff_even_zero] at hp ⊢
  intro k hk
  rw [LaurentPolynomial.invert_apply]
  exact hp (-k) (by simpa using hk)

theorem isEvenLaurent_add {R : Type*} [Semiring R] {p q : LaurentPolynomial R}
    (hp : IsEvenLaurent p) (hq : IsEvenLaurent q) : IsEvenLaurent (p + q) := by
  rw [isEvenLaurent_iff_odd_zero] at hp hq ⊢
  intro k hk; rw [laurentCoeff_add, hp k hk, hq k hk, add_zero]

theorem isOddLaurent_add {R : Type*} [Semiring R] {p q : LaurentPolynomial R}
    (hp : IsOddLaurent p) (hq : IsOddLaurent q) : IsOddLaurent (p + q) := by
  rw [isOddLaurent_iff_even_zero] at hp hq ⊢
  intro k hk; rw [laurentCoeff_add, hp k hk, hq k hk, add_zero]

theorem isEvenLaurent_neg {R : Type*} [Ring R] {p : LaurentPolynomial R}
    (hp : IsEvenLaurent p) : IsEvenLaurent (-p) := by
  rw [isEvenLaurent_iff_odd_zero] at hp ⊢
  intro k hk; rw [laurentCoeff_neg, hp k hk, neg_zero]

theorem isOddLaurent_neg {R : Type*} [Ring R] {p : LaurentPolynomial R}
    (hp : IsOddLaurent p) : IsOddLaurent (-p) := by
  rw [isOddLaurent_iff_even_zero] at hp ⊢
  intro k hk; rw [laurentCoeff_neg, hp k hk, neg_zero]

theorem isEvenLaurent_sub {R : Type*} [Ring R] {p q : LaurentPolynomial R}
    (hp : IsEvenLaurent p) (hq : IsEvenLaurent q) : IsEvenLaurent (p - q) := by
  rw [sub_eq_add_neg]; exact isEvenLaurent_add hp (isEvenLaurent_neg hq)

theorem isOddLaurent_sub {R : Type*} [Ring R] {p q : LaurentPolynomial R}
    (hp : IsOddLaurent p) (hq : IsOddLaurent q) : IsOddLaurent (p - q) := by
  rw [sub_eq_add_neg]; exact isOddLaurent_add hp (isOddLaurent_neg hq)

private lemma laurentCoeff_mul_zero_of_split {R : Type*} [CommSemiring R]
    {p q : LaurentPolynomial R} {k : ℤ}
    (hsplit : ∀ x : ℤ, p.coeff x = 0 ∨ q.coeff (k - x) = 0) :
    (p * q).coeff k = 0 := by
  rw [laurentCoeff_mul]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rcases hsplit x with hp | hq
  · rw [hp, zero_mul]
  · rw [hq, mul_zero]

theorem isEvenLaurent_mul_even {R : Type*} [CommSemiring R] {p q : LaurentPolynomial R}
    (hp : IsEvenLaurent p) (hq : IsEvenLaurent q) : IsEvenLaurent (p * q) := by
  rw [isEvenLaurent_iff_odd_zero] at hp hq ⊢
  intro k hk
  refine laurentCoeff_mul_zero_of_split fun x ↦ ?_
  rcases Int.even_or_odd x with ⟨a, ha⟩ | hx
  · rcases hk with ⟨b, hb⟩
    exact Or.inr (hq (k - x) ⟨b - a, by omega⟩)
  · exact Or.inl (hp x hx)

theorem isEvenLaurent_mul_odd {R : Type*} [CommSemiring R] {p q : LaurentPolynomial R}
    (hp : IsOddLaurent p) (hq : IsOddLaurent q) : IsEvenLaurent (p * q) := by
  rw [isOddLaurent_iff_even_zero] at hp hq
  rw [isEvenLaurent_iff_odd_zero]
  intro k hk
  refine laurentCoeff_mul_zero_of_split fun x ↦ ?_
  rcases Int.even_or_odd x with hx | ⟨a, ha⟩
  · exact Or.inl (hp x hx)
  · rcases hk with ⟨b, hb⟩
    exact Or.inr (hq (k - x) ⟨b - a, by omega⟩)

theorem isOddLaurent_mul_even_odd {R : Type*} [CommSemiring R] {p q : LaurentPolynomial R}
    (hp : IsEvenLaurent p) (hq : IsOddLaurent q) : IsOddLaurent (p * q) := by
  rw [isEvenLaurent_iff_odd_zero] at hp
  rw [isOddLaurent_iff_even_zero] at hq ⊢
  intro k hk
  refine laurentCoeff_mul_zero_of_split fun x ↦ ?_
  rcases Int.even_or_odd x with ⟨a, ha⟩ | hx
  · rcases hk with ⟨b, hb⟩
    exact Or.inr (hq (k - x) ⟨b - a, by omega⟩)
  · exact Or.inl (hp x hx)

theorem isOddLaurent_mul_odd_even {R : Type*} [CommSemiring R] {p q : LaurentPolynomial R}
    (hp : IsOddLaurent p) (hq : IsEvenLaurent q) : IsOddLaurent (p * q) := by
  rw [mul_comm]; exact isOddLaurent_mul_even_odd hq hp

/-- Multiplicative identity `1` in the Haah algebra `H`. -/
@[expose] noncomputable def HaahElem.one : HaahElem := ⟨1, 0, 0, 0⟩

/-- Addition in the Haah algebra `H`. -/
@[expose] noncomputable def HaahElem.add (u v : HaahElem) : HaahElem :=
  ⟨u.a + v.a, u.b + v.b, u.c + v.c, u.d + v.d⟩

/-- Negation in the Haah algebra `H`. -/
@[expose] noncomputable def HaahElem.neg (u : HaahElem) : HaahElem :=
  ⟨-u.a, -u.b, -u.c, -u.d⟩

/-- Real scalar multiplication in the Haah algebra `H`. -/
@[expose] noncomputable def HaahElem.smul (r : ℝ) (u : HaahElem) : HaahElem :=
  ⟨C r * u.a, C r * u.b, C r * u.c, C r * u.d⟩

/-- Noncommutative multiplication in the Haah algebra `H` (`main.tex:606-613`), derived from
`w̃ · iX = iX · w̃⁻¹`, `w̃ · iY = iY · w̃⁻¹`, and `w̃ · iZ = iZ · w̃`. -/
@[expose] noncomputable def HaahElem.mul (u v : HaahElem) : HaahElem :=
  ⟨u.a * v.a - u.d * v.d - u.c * LaurentPolynomial.invert v.c - u.b * LaurentPolynomial.invert v.b,
   u.a * v.b + u.d * v.c + u.b * LaurentPolynomial.invert v.a - u.c * LaurentPolynomial.invert v.d,
   u.a * v.c - u.d * v.b + u.c * LaurentPolynomial.invert v.a + u.b * LaurentPolynomial.invert v.d,
   u.a * v.d + u.d * v.a + u.c * LaurentPolynomial.invert v.b - u.b * LaurentPolynomial.invert v.c⟩

/-- Adjoint (conjugate transpose on `Circle`) in the Haah algebra `H`. -/
@[expose] noncomputable def HaahElem.adjoint (u : HaahElem) : HaahElem :=
  ⟨LaurentPolynomial.invert u.a, -u.b, -u.c, -LaurentPolynomial.invert u.d⟩

/-- Component projections of `u.adjoint`. -/
theorem HaahElem.adjoint_components (u : HaahElem) :
    u.adjoint.a = LaurentPolynomial.invert u.a ∧
    u.adjoint.b = -u.b ∧
    u.adjoint.c = -u.c ∧
    u.adjoint.d = -LaurentPolynomial.invert u.d :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem haahElem_eval_one (w : Circle) : HaahElem.one.eval w = 1 := by
  rw [haahElem_eval_entries]
  ext i j; fin_cases i <;> fin_cases j <;> simp [HaahElem.one]

theorem haahElem_eval_add (u v : HaahElem) (w : Circle) :
    (u.add v).eval w = u.eval w + v.eval w := by
  rw [haahElem_eval_entries, haahElem_eval_entries, haahElem_eval_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [HaahElem.add] <;> ring

theorem haahElem_eval_smul (r : ℝ) (u : HaahElem) (w : Circle) :
    (u.smul r).eval w = (r : ℂ) • u.eval w := by
  rw [haahElem_eval_entries, haahElem_eval_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [HaahElem.smul] <;> ring

theorem haahElem_eval_mul (u v : HaahElem) (w : Circle) :
    (u.mul v).eval w = u.eval w * v.eval w := by
  rw [haahElem_eval_entries, haahElem_eval_entries, haahElem_eval_entries]
  ext i j
  simp only [HaahElem.mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    realLaurentEvalCircle_add, realLaurentEvalCircle_sub, realLaurentEvalCircle_mul,
    realLaurentEvalCircle_invert, inv_inv]
  fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem haahElem_eval_adjoint (u : HaahElem) (w : Circle) :
    u.adjoint.eval w = star (u.eval w) := by
  rw [haahElem_eval_entries, haahElem_eval_entries]
  ext i j
  simp only [HaahElem.adjoint, Matrix.star_apply, RCLike.star_def, Matrix.of_apply,
    realLaurentEvalCircle_invert, realLaurentEvalCircle_neg, inv_inv]
  fin_cases i <;> fin_cases j <;>
    simp [map_add, map_sub, map_neg, map_mul, Complex.conj_I, conj_realLaurentEvalCircle]

theorem haahElem_mul_inLowAlgebra {u v : HaahElem}
    (hu : u.InLowAlgebra) (hv : v.InLowAlgebra) : (u.mul v).InLowAlgebra := by
  rcases hu with ⟨huc, hud⟩; rcases hv with ⟨hvc, hvd⟩
  rw [HaahElem.inLowAlgebra_iff]
  simp [HaahElem.mul, huc, hud, hvc, hvd]

theorem haahElem_adjoint_inLowAlgebra {u : HaahElem}
    (hu : u.InLowAlgebra) : u.adjoint.InLowAlgebra := by
  rcases hu with ⟨huc, hud⟩
  rw [HaahElem.inLowAlgebra_iff]
  simp [HaahElem.adjoint, huc, hud]

theorem haahElem_degree_mul_le (u v : HaahElem) :
    (u.mul v).degree ≤ u.degree + v.degree := by
  have hua : laurentDegree u.a ≤ u.degree := by
    rw [haahElem_degree_eq]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hub : laurentDegree u.b ≤ u.degree := by
    rw [haahElem_degree_eq]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have huc : laurentDegree u.c ≤ u.degree := by
    rw [haahElem_degree_eq]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hud : laurentDegree u.d ≤ u.degree := by
    rw [haahElem_degree_eq]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hva : laurentDegree v.a ≤ v.degree := by
    rw [haahElem_degree_eq]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hvb : laurentDegree v.b ≤ v.degree := by
    rw [haahElem_degree_eq]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hvc : laurentDegree v.c ≤ v.degree := by
    rw [haahElem_degree_eq]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hvd : laurentDegree v.d ≤ v.degree := by
    rw [haahElem_degree_eq]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hbd : ∀ p q : LaurentPolynomial ℝ,
      laurentDegree p ≤ u.degree → laurentDegree q ≤ v.degree →
      laurentDegree (p * q) ≤ u.degree + v.degree :=
    fun p q hp hq ↦ le_trans (laurentDegree_mul_le p q) (add_le_add hp hq)
  have hbi : ∀ p q : LaurentPolynomial ℝ,
      laurentDegree p ≤ u.degree → laurentDegree q ≤ v.degree →
      laurentDegree (p * LaurentPolynomial.invert q) ≤ u.degree + v.degree :=
    fun p q hp hq ↦ hbd p _ hp (by rwa [laurentDegree_invert])
  rw [haahElem_degree_eq]
  simp only [HaahElem.mul, max_le_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact le_trans (laurentDegree_sub_le _ _) (max_le (le_trans (laurentDegree_sub_le _ _)
      (max_le (le_trans (laurentDegree_sub_le _ _)
        (max_le (hbd _ _ hua hva) (hbd _ _ hud hvd))) (hbi _ _ huc hvc))) (hbi _ _ hub hvb))
  · exact le_trans (laurentDegree_sub_le _ _) (max_le (le_trans (laurentDegree_add_le _ _)
      (max_le (le_trans (laurentDegree_add_le _ _)
        (max_le (hbd _ _ hua hvb) (hbd _ _ hud hvc))) (hbi _ _ hub hva))) (hbi _ _ huc hvd))
  · exact le_trans (laurentDegree_add_le _ _) (max_le (le_trans (laurentDegree_add_le _ _)
      (max_le (le_trans (laurentDegree_sub_le _ _)
        (max_le (hbd _ _ hua hvc) (hbd _ _ hud hvb))) (hbi _ _ huc hva))) (hbi _ _ hub hvd))
  · exact le_trans (laurentDegree_sub_le _ _) (max_le (le_trans (laurentDegree_add_le _ _)
      (max_le (le_trans (laurentDegree_add_le _ _)
        (max_le (hbd _ _ hua hvd) (hbd _ _ hud hva))) (hbi _ _ huc hvb))) (hbi _ _ hub hvc))

theorem haahElem_mul_hasDefiniteParity {u v : HaahElem}
    (hu : u.HasDefiniteParity) (hv : v.HasDefiniteParity) :
    (u.mul v).HasDefiniteParity := by
  rcases hu with ⟨ua, ub, uc, ud⟩ | ⟨ua, ub, uc, ud⟩ <;>
  rcases hv with ⟨va, vb, vc, vd⟩ | ⟨va, vb, vc, vd⟩
  · left
    refine ⟨isEvenLaurent_sub (isEvenLaurent_sub (isEvenLaurent_sub
        (isEvenLaurent_mul_even ua va) (isEvenLaurent_mul_even ud vd))
        (isEvenLaurent_mul_even uc (isEvenLaurent_invert vc)))
        (isEvenLaurent_mul_even ub (isEvenLaurent_invert vb)),
      isEvenLaurent_sub (isEvenLaurent_add (isEvenLaurent_add
        (isEvenLaurent_mul_even ua vb) (isEvenLaurent_mul_even ud vc))
        (isEvenLaurent_mul_even ub (isEvenLaurent_invert va)))
        (isEvenLaurent_mul_even uc (isEvenLaurent_invert vd)),
      isEvenLaurent_add (isEvenLaurent_add (isEvenLaurent_sub
        (isEvenLaurent_mul_even ua vc) (isEvenLaurent_mul_even ud vb))
        (isEvenLaurent_mul_even uc (isEvenLaurent_invert va)))
        (isEvenLaurent_mul_even ub (isEvenLaurent_invert vd)),
      isEvenLaurent_sub (isEvenLaurent_add (isEvenLaurent_add
        (isEvenLaurent_mul_even ua vd) (isEvenLaurent_mul_even ud va))
        (isEvenLaurent_mul_even uc (isEvenLaurent_invert vb)))
        (isEvenLaurent_mul_even ub (isEvenLaurent_invert vc))⟩
  · right
    refine ⟨isOddLaurent_sub (isOddLaurent_sub (isOddLaurent_sub
        (isOddLaurent_mul_even_odd ua va) (isOddLaurent_mul_even_odd ud vd))
        (isOddLaurent_mul_even_odd uc (isOddLaurent_invert vc)))
        (isOddLaurent_mul_even_odd ub (isOddLaurent_invert vb)),
      isOddLaurent_sub (isOddLaurent_add (isOddLaurent_add
        (isOddLaurent_mul_even_odd ua vb) (isOddLaurent_mul_even_odd ud vc))
        (isOddLaurent_mul_even_odd ub (isOddLaurent_invert va)))
        (isOddLaurent_mul_even_odd uc (isOddLaurent_invert vd)),
      isOddLaurent_add (isOddLaurent_add (isOddLaurent_sub
        (isOddLaurent_mul_even_odd ua vc) (isOddLaurent_mul_even_odd ud vb))
        (isOddLaurent_mul_even_odd uc (isOddLaurent_invert va)))
        (isOddLaurent_mul_even_odd ub (isOddLaurent_invert vd)),
      isOddLaurent_sub (isOddLaurent_add (isOddLaurent_add
        (isOddLaurent_mul_even_odd ua vd) (isOddLaurent_mul_even_odd ud va))
        (isOddLaurent_mul_even_odd uc (isOddLaurent_invert vb)))
        (isOddLaurent_mul_even_odd ub (isOddLaurent_invert vc))⟩
  · right
    refine ⟨isOddLaurent_sub (isOddLaurent_sub (isOddLaurent_sub
        (isOddLaurent_mul_odd_even ua va) (isOddLaurent_mul_odd_even ud vd))
        (isOddLaurent_mul_odd_even uc (isEvenLaurent_invert vc)))
        (isOddLaurent_mul_odd_even ub (isEvenLaurent_invert vb)),
      isOddLaurent_sub (isOddLaurent_add (isOddLaurent_add
        (isOddLaurent_mul_odd_even ua vb) (isOddLaurent_mul_odd_even ud vc))
        (isOddLaurent_mul_odd_even ub (isEvenLaurent_invert va)))
        (isOddLaurent_mul_odd_even uc (isEvenLaurent_invert vd)),
      isOddLaurent_add (isOddLaurent_add (isOddLaurent_sub
        (isOddLaurent_mul_odd_even ua vc) (isOddLaurent_mul_odd_even ud vb))
        (isOddLaurent_mul_odd_even uc (isEvenLaurent_invert va)))
        (isOddLaurent_mul_odd_even ub (isEvenLaurent_invert vd)),
      isOddLaurent_sub (isOddLaurent_add (isOddLaurent_add
        (isOddLaurent_mul_odd_even ua vd) (isOddLaurent_mul_odd_even ud va))
        (isOddLaurent_mul_odd_even uc (isEvenLaurent_invert vb)))
        (isOddLaurent_mul_odd_even ub (isEvenLaurent_invert vc))⟩
  · left
    refine ⟨isEvenLaurent_sub (isEvenLaurent_sub (isEvenLaurent_sub
        (isEvenLaurent_mul_odd ua va) (isEvenLaurent_mul_odd ud vd))
        (isEvenLaurent_mul_odd uc (isOddLaurent_invert vc)))
        (isEvenLaurent_mul_odd ub (isOddLaurent_invert vb)),
      isEvenLaurent_sub (isEvenLaurent_add (isEvenLaurent_add
        (isEvenLaurent_mul_odd ua vb) (isEvenLaurent_mul_odd ud vc))
        (isEvenLaurent_mul_odd ub (isOddLaurent_invert va)))
        (isEvenLaurent_mul_odd uc (isOddLaurent_invert vd)),
      isEvenLaurent_add (isEvenLaurent_add (isEvenLaurent_sub
        (isEvenLaurent_mul_odd ua vc) (isEvenLaurent_mul_odd ud vb))
        (isEvenLaurent_mul_odd uc (isOddLaurent_invert va)))
        (isEvenLaurent_mul_odd ub (isOddLaurent_invert vd)),
      isEvenLaurent_sub (isEvenLaurent_add (isEvenLaurent_add
        (isEvenLaurent_mul_odd ua vd) (isEvenLaurent_mul_odd ud va))
        (isEvenLaurent_mul_odd uc (isOddLaurent_invert vb)))
        (isEvenLaurent_mul_odd ub (isOddLaurent_invert vc))⟩

/-- Every evaluation `u.eval w` of a Haah element has the quaternionic `SU(2)` symmetry
`M 1 1 = conj (M 0 0)` and `M 1 0 = -conj (M 0 1)`, so unitarity implies `u.eval w ∈ SU(2)`. -/
theorem haahElem_eval_mem_specialUnitaryGroup {u : HaahElem} {w : Circle}
    (hu : u.eval w ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    u.eval w ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨hu, ?_⟩
  have hsym : (u.eval w) 1 1 = star ((u.eval w) 0 0) ∧
      (u.eval w) 1 0 = -star ((u.eval w) 0 1) := by
    rw [haahElem_eval_entries]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.star_def, map_add, map_mul, Complex.conj_I, conj_realLaurentEvalCircle]
    constructor <;> ring
  have hmul : (u.eval w * star (u.eval w)) 0 0 = 1 := by
    have h1 := Matrix.mem_unitaryGroup_iff.mp hu
    simpa using congrFun (congrFun h1 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] at hmul
  rw [Matrix.det_fin_two, hsym.1, hsym.2]
  linear_combination hmul

/-- Two `HaahElem`s whose evaluations agree everywhere on `Circle` are equal. -/
theorem haahElem_eq_of_eval_eq {u v : HaahElem} (h : ∀ w : Circle, u.eval w = v.eval w) :
    u = v := by
  have h00 : ∀ w : Circle,
      laurentEvalCircle (mapRealToComplexLaurent u.a + C Complex.I * mapRealToComplexLaurent u.d -
        (mapRealToComplexLaurent v.a + C Complex.I * mapRealToComplexLaurent v.d)) w = 0 := by
    intro w
    have hw := congrFun (congrFun (h w) 0) 0
    rw [haahElem_eval_entries, haahElem_eval_entries] at hw
    simp only [Matrix.of_apply, Matrix.cons_val_zero] at hw
    simp only [laurentEvalCircle_sub, laurentEvalCircle_add, laurentEvalCircle_mul,
      laurentEvalCircle_C, laurentEvalCircle_mapReal]
    exact sub_eq_zero.mpr hw
  have h01 : ∀ w : Circle,
      laurentEvalCircle (mapRealToComplexLaurent u.c + C Complex.I * mapRealToComplexLaurent u.b -
        (mapRealToComplexLaurent v.c + C Complex.I * mapRealToComplexLaurent v.b)) w = 0 := by
    intro w
    have hw := congrFun (congrFun (h w) 0) 1
    rw [haahElem_eval_entries, haahElem_eval_entries] at hw
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hw
    simp only [laurentEvalCircle_sub, laurentEvalCircle_add, laurentEvalCircle_mul,
      laurentEvalCircle_C, laurentEvalCircle_mapReal]
    exact sub_eq_zero.mpr hw
  have hz00 := (laurentEvalCircle_eq_zero_iff _).mp h00
  have hz01 := (laurentEvalCircle_eq_zero_iff _).mp h01
  ext m
  · have hm := congrArg (fun p : LaurentPolynomial ℂ ↦ (p.coeff m).re) hz00
    simp only [laurentCoeff_sub, laurentCoeff_add, laurentCoeff_C_mul,
      mapRealToComplexLaurent_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, Complex.zero_re] at hm
    linarith
  · have hm := congrArg (fun p : LaurentPolynomial ℂ ↦ (p.coeff m).im) hz01
    simp only [laurentCoeff_sub, laurentCoeff_add, laurentCoeff_C_mul,
      mapRealToComplexLaurent_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      Complex.sub_im, Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, Complex.zero_im] at hm
    linarith
  · have hm := congrArg (fun p : LaurentPolynomial ℂ ↦ (p.coeff m).re) hz01
    simp only [laurentCoeff_sub, laurentCoeff_add, laurentCoeff_C_mul,
      mapRealToComplexLaurent_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, Complex.zero_re] at hm
    linarith
  · have hm := congrArg (fun p : LaurentPolynomial ℂ ↦ (p.coeff m).im) hz00
    simp only [laurentCoeff_sub, laurentCoeff_add, laurentCoeff_C_mul,
      mapRealToComplexLaurent_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      Complex.sub_im, Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, Complex.zero_im] at hm
    linarith

/-- Matrix Laurent coefficient `C_k` of a `HaahElem`, so that
`u.eval w = ∑_{k=-d}^d w^k • u.coeffMat k`. -/
@[expose] noncomputable def HaahElem.coeffMat (u : HaahElem) (k : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of
    ![![(u.a.coeff k : ℂ) + Complex.I * (u.d.coeff k : ℂ),
        (u.c.coeff k : ℂ) + Complex.I * (u.b.coeff k : ℂ)],
      ![-(u.c.coeff (-k) : ℂ) + Complex.I * (u.b.coeff (-k) : ℂ),
        (u.a.coeff (-k) : ℂ) - Complex.I * (u.d.coeff (-k) : ℂ)]]

/-- Explicit `2 × 2` matrix entries of `u.coeffMat k`. -/
theorem HaahElem.coeffMat_entries (u : HaahElem) (k : ℤ) :
    u.coeffMat k = Matrix.of
      ![![(u.a.coeff k : ℂ) + Complex.I * (u.d.coeff k : ℂ),
          (u.c.coeff k : ℂ) + Complex.I * (u.b.coeff k : ℂ)],
        ![-(u.c.coeff (-k) : ℂ) + Complex.I * (u.b.coeff (-k) : ℂ),
          (u.a.coeff (-k) : ℂ) - Complex.I * (u.d.coeff (-k) : ℂ)]] :=
  rfl

private lemma realLaurentEvalCircle_eq_sum_Icc (p : LaurentPolynomial ℝ) {n : ℕ}
    (hn : laurentDegree p ≤ n) (w : Circle) :
    realLaurentEvalCircle p w =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (p.coeff k : ℂ) * (w : ℂ) ^ k := by
  have hp : p = ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), C (p.coeff k) * T k := by
    ext m
    rw [coeff_finset_sum]
    have hterm : ∀ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (C (p.coeff k) * T k).coeff m = if k = m then p.coeff k else 0 := by
      intro k _; simp [coeff_C_mul_T_eq]
    rw [Finset.sum_congr rfl hterm]
    by_cases hm : m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ)
    · simp [hm]
    · simp only [Finset.sum_ite_eq', hm, ↓reduceIte]
      have hgt : n < m.natAbs := by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hm
        omega
      exact (laurentDegree_le_iff_gt_zero p n).mp hn m hgt
  conv_lhs => rw [hp]
  simp only [realLaurentEvalCircle_sum, realLaurentEvalCircle_mul, realLaurentEvalCircle_C,
    realLaurentEvalCircle_T]

private lemma realLaurentEvalCircle_inv_eq_sum_Icc (p : LaurentPolynomial ℝ) {n : ℕ}
    (hn : laurentDegree p ≤ n) (w : Circle) :
    realLaurentEvalCircle p w⁻¹ =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (p.coeff (-k) : ℂ) * (w : ℂ) ^ k := by
  rw [← realLaurentEvalCircle_invert]
  rw [realLaurentEvalCircle_eq_sum_Icc (LaurentPolynomial.invert p) (n := n)
    (by rw [laurentDegree_invert]; exact hn) w]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [LaurentPolynomial.invert_apply]

theorem haahElem_eval_eq_sum_coeffMat (u : HaahElem) {n : ℕ} (hn : u.degree ≤ n) (w : Circle) :
    u.eval w = ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (w : ℂ) ^ k • u.coeffMat k := by
  rw [haahElem_degree_eq] at hn
  have ha : laurentDegree u.a ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hb : laurentDegree u.b ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hc : laurentDegree u.c ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hd : laurentDegree u.d ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  rw [haahElem_eval_entries]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, HaahElem.coeffMat, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [realLaurentEvalCircle_eq_sum_Icc u.a ha w, realLaurentEvalCircle_eq_sum_Icc u.d hd w,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  · rw [realLaurentEvalCircle_eq_sum_Icc u.c hc w, realLaurentEvalCircle_eq_sum_Icc u.b hb w,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  · rw [realLaurentEvalCircle_inv_eq_sum_Icc u.c hc w,
      realLaurentEvalCircle_inv_eq_sum_Icc u.b hb w,
      ← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  · rw [realLaurentEvalCircle_inv_eq_sum_Icc u.a ha w,
      realLaurentEvalCircle_inv_eq_sum_Icc u.d hd w,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring

theorem haahElem_coeffMat_eq_zero_of_gt (u : HaahElem) {k : ℤ} (hk : u.degree < k.natAbs) :
    u.coeffMat k = 0 := by
  rw [haahElem_degree_eq] at hk
  have ha : laurentDegree u.a < k.natAbs :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hb : laurentDegree u.b < k.natAbs :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hc : laurentDegree u.c < k.natAbs :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hd : laurentDegree u.d < k.natAbs :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  have h1 := (laurentDegree_le_iff_gt_zero u.a _).mp le_rfl
  have h2 := (laurentDegree_le_iff_gt_zero u.b _).mp le_rfl
  have h3 := (laurentDegree_le_iff_gt_zero u.c _).mp le_rfl
  have h4 := (laurentDegree_le_iff_gt_zero u.d _).mp le_rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [HaahElem.coeffMat, h1 k ha, h1 (-k) (by simpa using ha),
      h2 k hb, h2 (-k) (by simpa using hb),
      h3 k hc, h3 (-k) (by simpa using hc),
      h4 k hd, h4 (-k) (by simpa using hd)]

theorem haahElem_degree_le_of_coeffMat_eq_zero (u : HaahElem) (n : ℕ)
    (h : ∀ k : ℤ, n < k.natAbs → u.coeffMat k = 0) : u.degree ≤ n := by
  rw [haahElem_degree_eq]
  simp only [max_le_iff]
  have hzero : ∀ k : ℤ, n < k.natAbs →
      u.a.coeff k = 0 ∧ u.b.coeff k = 0 ∧ u.c.coeff k = 0 ∧ u.d.coeff k = 0 := by
    intro k hk
    have hm := h k hk
    have h00 : (u.a.coeff k : ℂ) + Complex.I * (u.d.coeff k : ℂ) = 0 := by
      simpa [HaahElem.coeffMat] using congrFun (congrFun hm 0) 0
    have h01 : (u.c.coeff k : ℂ) + Complex.I * (u.b.coeff k : ℂ) = 0 := by
      simpa [HaahElem.coeffMat] using congrFun (congrFun hm 0) 1
    have ha0 : u.a.coeff k = 0 := by
      have := congrArg Complex.re h00; simpa using this
    have hd0 : u.d.coeff k = 0 := by
      have := congrArg Complex.im h00; simpa using this
    have hc0 : u.c.coeff k = 0 := by
      have := congrArg Complex.re h01; simpa using this
    have hb0 : u.b.coeff k = 0 := by
      have := congrArg Complex.im h01; simpa using this
    exact ⟨ha0, hb0, hc0, hd0⟩
  refine ⟨⟨(laurentDegree_le_iff_gt_zero _ _).mpr fun k hk ↦ (hzero k hk).1,
           (laurentDegree_le_iff_gt_zero _ _).mpr fun k hk ↦ (hzero k hk).2.1⟩,
          ⟨(laurentDegree_le_iff_gt_zero _ _).mpr fun k hk ↦ (hzero k hk).2.2.1,
           (laurentDegree_le_iff_gt_zero _ _).mpr fun k hk ↦ (hzero k hk).2.2.2⟩⟩

private lemma haahElem_coeffMat_neg_symm (u : HaahElem) (k : ℤ) :
    u.coeffMat (-k) = pauliIY * (u.coeffMat k).map (starRingEnd ℂ) * (-pauliIY) := by
  ext i j
  simp only [HaahElem.coeffMat, pauliIY_apply, Matrix.mul_apply, Matrix.neg_apply,
    Matrix.map_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, neg_neg]
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem haahElem_coeffMat_top_ne_zero {u : HaahElem} {n : ℕ}
    (hdeg : u.degree = n) (hn : 1 ≤ n) :
    u.coeffMat (n : ℤ) ≠ 0 ∧ u.coeffMat (-(n : ℤ)) ≠ 0 := by
  have heq : u.coeffMat (n : ℤ) = 0 ↔ u.coeffMat (-(n : ℤ)) = 0 := by
    constructor
    · intro h; rw [haahElem_coeffMat_neg_symm, h]; ext i j; simp
    · intro h
      have h1 := haahElem_coeffMat_neg_symm u (-(n : ℤ))
      rw [neg_neg, h] at h1
      rw [h1]; ext i j; simp
  have hne : u.coeffMat (n : ℤ) ≠ 0 := by
    intro h0
    have h0neg : u.coeffMat (-(n : ℤ)) = 0 := heq.mp h0
    have hle : u.degree ≤ n - 1 := by
      refine haahElem_degree_le_of_coeffMat_eq_zero u (n - 1) fun k hk ↦ ?_
      by_cases hk_eq : k.natAbs = n
      · rcases Int.natAbs_eq k with hpos | hneg
        · rw [hpos, hk_eq]; exact h0
        · rw [hneg, hk_eq]; exact h0neg
      · exact haahElem_coeffMat_eq_zero_of_gt u (by omega)
    omega
  exact ⟨hne, fun h ↦ hne (heq.mpr h)⟩

/-- Extract a single Laurent matrix coefficient from a finite matrix Laurent polynomial that
vanishes on `Circle`. -/
theorem matrix_laurent_coeff_eq_zero {n : ℕ} (M : ℤ → Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ w : Circle, ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (w : ℂ) ^ k • M k = 0)
    {k : ℤ} (hk : k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ)) : M k = 0 := by
  ext i j
  let P : LaurentPolynomial ℂ :=
    ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), C (M m i j) * T m
  have hP0 : ∀ w : Circle, laurentEvalCircle P w = 0 := by
    intro w
    have hw := congrFun (congrFun (h w) i) j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hw
    simp only [P, laurentEvalCircle_sum, laurentEvalCircle_mul, laurentEvalCircle_C,
      laurentEvalCircle_T]
    simpa [mul_comm] using hw
  have hPzero : P = 0 := (laurentEvalCircle_eq_zero_iff P).mp hP0
  have hc : P.coeff k = 0 := by rw [hPzero]; simp
  simp only [P, coeff_finset_sum] at hc
  have hterm : ∀ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      (C (M m i j) * T m).coeff k = if m = k then M m i j else 0 := by
    intro m _; simp [coeff_C_mul_T_eq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hc
  simpa [hk] using hc

/-! ## Section 2: `SU(2)` Quaternionic Symmetry and Primitive Factors -/

theorem xRotation_mem_specialUnitaryGroup (θ : ℝ) :
    xRotationMatrix θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    simp only [xRotationMatrix_eq_add, pauliIX_apply, Matrix.mul_apply, Matrix.star_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      Fin.sum_univ_two, smul_eq_mul, RCLike.star_def, map_add, map_mul, Complex.conj_ofReal]
    fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [Complex.I_sq]
  · rw [Matrix.det_fin_two]
    simp only [xRotationMatrix_eq_add, pauliIX_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul]
    simp only [Fin.isValue, ↓reduceIte, mul_one, mul_zero, add_zero, Fin.zero_ne_one, zero_add,
      show (1 : Fin 2) ≠ 0 by decide]
    ring_nf; simp [Complex.I_sq]

/-- Entry symmetry of any `SU(2)` matrix: `Q 1 1 = conj (Q 0 0)` and `Q 1 0 = -conj (Q 0 1)`. -/
theorem su2_entries (Q : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    let M : Matrix (Fin 2) (Fin 2) ℂ := Q
    M 1 1 = starRingEnd ℂ (M 0 0) ∧ M 1 0 = -starRingEnd ℂ (M 0 1) ∧
    Complex.normSq (M 0 0) + Complex.normSq (M 0 1) = 1 := by
  rcases Quaternion.exists_eq_toComplexMatrix_of_mem_specialUnitaryGroup Q.2 with ⟨q, _hq, hMq⟩
  have hnorm : Quaternion.normSq q = 1 := by
    have hdet : (Q : Matrix (Fin 2) (Fin 2) ℂ).det = 1 :=
      (Matrix.mem_specialUnitaryGroup_iff.mp Q.2).2
    rw [← hMq, Quaternion.det_toComplexMatrix] at hdet
    exact_mod_cast hdet
  have hM : (Q : Matrix (Fin 2) (Fin 2) ℂ) = Quaternion.toComplexMatrix q := hMq.symm
  rw [hM, Quaternion.toComplexMatrix_apply]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  refine ⟨by ring, by ring, ?_⟩
  have h00 : Complex.normSq ((q.re : ℂ) + (q.imI : ℂ) * Complex.I) = q.re ^ 2 + q.imI ^ 2 := by
    rw [Complex.normSq_apply]; simp [sq]
  have h01 : Complex.normSq ((q.imJ : ℂ) + (q.imK : ℂ) * Complex.I) = q.imJ ^ 2 + q.imK ^ 2 := by
    rw [Complex.normSq_apply]; simp [sq]
  rw [h00, h01]
  have hqdef : Quaternion.normSq q = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
    simp [Quaternion.normSq_def']
  linarith

theorem haahPrimitiveFactor_mem_unitaryGroup (Q : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (w : Circle) : haahPrimitiveFactor Q w ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hQ_u := Matrix.specialUnitaryGroup_le_unitaryGroup Q.2
  have hw_u : tildeW w ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, tildeW_eq, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hQ_u hw_u) (Unitary.star_mem hQ_u)

/-- Representation of a primitive Haah factor `Q w̃ Q†` as a degree-`≤ 1` odd `HaahElem`. -/
noncomputable def haahPrimitiveElem (Q : Matrix.specialUnitaryGroup (Fin 2) ℂ) : HaahElem :=
  let α : ℂ := (Q : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  let β : ℂ := (Q : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  let z : ℂ := -(α * β)
  ⟨C (Complex.normSq α) * T 1 + C (Complex.normSq β) * T (-1),
   C z.im * (T 1 - T (-1)),
   C z.re * (T 1 - T (-1)),
   0⟩

theorem haahPrimitiveElem_eval (Q : Matrix.specialUnitaryGroup (Fin 2) ℂ) (w : Circle) :
    (haahPrimitiveElem Q).eval w = haahPrimitiveFactor Q w := by
  rcases su2_entries Q with ⟨h11, h10, _⟩
  set M : Matrix (Fin 2) (Fin 2) ℂ := (Q : Matrix (Fin 2) (Fin 2) ℂ)
  set α : ℂ := M 0 0
  set β : ℂ := M 0 1
  have hα : α * starRingEnd ℂ α = (Complex.normSq α : ℂ) := Complex.mul_conj α
  have hβ : β * starRingEnd ℂ β = (Complex.normSq β : ℂ) := Complex.mul_conj β
  have hz : (((-(α * β)).re : ℂ) + Complex.I * ((-(α * β)).im : ℂ)) = -(α * β) := by
    have := Complex.re_add_im (-(α * β)); linear_combination this
  have hzc : (-((-(α * β)).re : ℂ) + Complex.I * ((-(α * β)).im : ℂ)) =
      starRingEnd ℂ α * starRingEnd ℂ β := by
    have := Complex.re_add_im (-(α * β))
    have hconj := congrArg (starRingEnd ℂ) this
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_neg] at hconj
    linear_combination -hconj
  have hwi : (w : ℂ)⁻¹ = starRingEnd ℂ (w : ℂ) := by
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
  have hwi2 : (starRingEnd ℂ (w : ℂ))⁻¹ = (w : ℂ) := by
    rw [← hwi, inv_inv]
  rw [haahElem_eval_entries]
  ext i j
  simp only [haahPrimitiveElem, haahPrimitiveFactor_apply, tildeW_eq, Matrix.mul_apply,
    Matrix.star_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def, realLaurentEvalCircle_add,
    realLaurentEvalCircle_sub, realLaurentEvalCircle_mul, realLaurentEvalCircle_C,
    realLaurentEvalCircle_T, realLaurentEvalCircle_zero, zpow_one, zpow_neg_one,
    Circle.coe_inv_eq_conj, hwi, hwi2, mul_zero, add_zero, sub_zero]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.zero_ne_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, mul_zero,
      add_zero, zero_add]
  · change (Complex.normSq α : ℂ) * (w : ℂ) + (Complex.normSq β : ℂ) * (starRingEnd ℂ (w : ℂ)) =
      M 0 0 * (w : ℂ) * starRingEnd ℂ (M 0 0) +
        M 0 1 * starRingEnd ℂ (w : ℂ) * starRingEnd ℂ (M 0 1)
    rw [← hα, ← hβ]; ring
  · change (((-(α * β)).re : ℂ) * ((w : ℂ) - starRingEnd ℂ (w : ℂ)) +
      Complex.I * (((-(α * β)).im : ℂ) * ((w : ℂ) - starRingEnd ℂ (w : ℂ)))) =
      M 0 0 * (w : ℂ) * starRingEnd ℂ (M 1 0) +
        M 0 1 * starRingEnd ℂ (w : ℂ) * starRingEnd ℂ (M 1 1)
    rw [h10, h11, map_neg, RingHomCompTriple.comp_apply, starRingEnd_self_apply]
    linear_combination ((w : ℂ) - starRingEnd ℂ (w : ℂ)) * hz
  · change (-(((-(α * β)).re : ℂ) * (starRingEnd ℂ (w : ℂ) - (w : ℂ))) +
      Complex.I * (((-(α * β)).im : ℂ) * (starRingEnd ℂ (w : ℂ) - (w : ℂ)))) =
      M 1 0 * (w : ℂ) * starRingEnd ℂ (M 0 0) +
        M 1 1 * starRingEnd ℂ (w : ℂ) * starRingEnd ℂ (M 0 1)
    rw [h10, h11]
    linear_combination (starRingEnd ℂ (w : ℂ) - (w : ℂ)) * hzc
  · change (Complex.normSq α : ℂ) * starRingEnd ℂ (w : ℂ) + (Complex.normSq β : ℂ) * (w : ℂ) =
      M 1 0 * (w : ℂ) * starRingEnd ℂ (M 1 0) +
        M 1 1 * starRingEnd ℂ (w : ℂ) * starRingEnd ℂ (M 1 1)
    rw [h10, h11, map_neg, RingHomCompTriple.comp_apply, starRingEnd_self_apply, RingHom.id_apply]
    rw [← hα, ← hβ]; ring

theorem haahPrimitiveElem_degree_le (Q : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (haahPrimitiveElem Q).degree ≤ 1 := by
  have hT1 : ∀ r : ℝ, laurentDegree (C r * T (1 : ℤ)) ≤ 1 := fun r ↦ by
    rw [laurentDegree_le_iff_gt_zero]; intro m hm; rw [coeff_C_mul_T_eq]
    have : (1 : ℤ) ≠ m := by omega
    simp [this]
  have hTm1 : ∀ r : ℝ, laurentDegree (C r * T (-1 : ℤ)) ≤ 1 := fun r ↦ by
    rw [laurentDegree_le_iff_gt_zero]; intro m hm; rw [coeff_C_mul_T_eq]
    have : (-1 : ℤ) ≠ m := by omega
    simp [this]
  have hdiff : ∀ r : ℝ, laurentDegree (C r * (T (1 : ℤ) - T (-1 : ℤ))) ≤ 1 := fun r ↦ by
    rw [mul_sub]; exact le_trans (laurentDegree_sub_le _ _) (max_le (hT1 r) (hTm1 r))
  rw [haahElem_degree_eq]
  simp only [haahPrimitiveElem, max_le_iff]
  exact ⟨⟨le_trans (laurentDegree_add_le _ _) (max_le (hT1 _) (hTm1 _)), hdiff _⟩,
         ⟨hdiff _, by rw [laurentDegree_le_iff_gt_zero]; intro m _; simp⟩⟩

theorem haahPrimitiveElem_odd (Q : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    IsOddLaurent (haahPrimitiveElem Q).a ∧ IsOddLaurent (haahPrimitiveElem Q).b ∧
    IsOddLaurent (haahPrimitiveElem Q).c ∧ IsOddLaurent (haahPrimitiveElem Q).d := by
  have hT1 : ∀ r : ℝ, IsOddLaurent (C r * T (1 : ℤ)) := by
    intro r
    rw [isOddLaurent_iff_even_zero]
    intro k hk
    rw [coeff_C_mul_T_eq]
    have hne : (1 : ℤ) ≠ k := by rcases hk with ⟨m, rfl⟩; omega
    simp [hne]
  have hTm1 : ∀ r : ℝ, IsOddLaurent (C r * T (-1 : ℤ)) := by
    intro r
    rw [isOddLaurent_iff_even_zero]
    intro k hk
    rw [coeff_C_mul_T_eq]
    have hne : (-1 : ℤ) ≠ k := by rcases hk with ⟨m, rfl⟩; omega
    simp [hne]
  have hdiff : ∀ r : ℝ, IsOddLaurent (C r * (T (1 : ℤ) - T (-1 : ℤ))) := by
    intro r; rw [mul_sub]; exact isOddLaurent_sub (hT1 r) (hTm1 r)
  refine ⟨isOddLaurent_add (hT1 _) (hTm1 _), hdiff _, hdiff _, ?_⟩
  rw [isOddLaurent_iff_even_zero]; intro _ _; simp [haahPrimitiveElem]

theorem haahPrimitiveElem_inLowAlgebra {Q : Matrix.specialUnitaryGroup (Fin 2) ℂ}
    (hQ : IsXRotation Q) : (haahPrimitiveElem Q).InLowAlgebra := by
  rcases hQ with ⟨θ, hθ⟩
  refine ⟨?_, rfl⟩
  have h00 : (Q : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (Real.cos θ : ℂ) := by
    rw [hθ, xRotationMatrix_eq_add, pauliIX_apply]; simp
  have h01 : (Q : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = (Real.sin θ : ℂ) * Complex.I := by
    rw [hθ, xRotationMatrix_eq_add, pauliIX_apply]; simp
  have hre :
      (-((Q : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (Q : Matrix (Fin 2) (Fin 2) ℂ) 0 1)).re = 0 := by
    rw [h00, h01]
    have : -((Real.cos θ : ℂ) * ((Real.sin θ : ℂ) * Complex.I)) =
        ((-(Real.cos θ * Real.sin θ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this]; simp
  unfold haahPrimitiveElem; simp [hre]

end

end Papers.arxiv_2303_11077
