module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Cifuentes, Nicolás Ciancaglini,
   Guido Bellomo, Santiago Figueira, Ariel Bendersky, "Towards exact algorithmic proofs of
   maximal mutually unbiased bases sets in arbitrary integer dimension", arXiv:2309.12399,
   https://arxiv.org/abs/2309.12399. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import TauCeti.Data.List.PermanencesMinusVariations
public import TauCeti.Geometry.RealAlgebraic.SignDetermination.Roots
public import TauCeti.RingTheory.Polynomial.Subresultant.Signed
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Eval.Infinity
import TauCeti.Data.Finset.Jumps
import TauCeti.Data.List.Range
import TauCeti.Data.SignType.Basic
import TauCeti.FieldTheory.RealClosure.AbstractRolle
import TauCeti.FieldTheory.RealClosure.IVT
import TauCeti.RingTheory.Polynomial.Subresultant.Euclidean

/-!
# Whole-Line Cauchy Index, Signed Subresultants, and Real Closed Sampling

This internal support module proves the univariate sign-constancy, whole-line Cauchy index,
signed-subresultant evaluation of Tarski queries, and whole-line sample-point existence lemmas
over an arbitrary real closed field `R`, using root-multiplicity factorizations and
`TauCeti.FieldTheory.RealClosure.{IVT,AbstractRolle}` directly without importing
`TauCeti.Algebra.Polynomial.Thom.Basic` (avoiding the upstream `Polynomial.derivativeSign`
name clash with `CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.ThomSign`).
-/

public section

namespace Papers.arxiv_2309_12399

open Polynomial Set SignType Finset TauCeti

section SignConst

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- A polynomial over a real closed field has constant sign on any root-free closed interval. -/
theorem signEvalConst (p : R[X]) {a b : R} (hab : a ≤ b)
    (hz : ∀ x ∈ Set.Icc a b, p.eval x ≠ 0) :
    SignType.sign (p.eval a) = SignType.sign (p.eval b) := by
  rcases mul_pos_iff.mp (p.eval_mul_pos_of_no_roots hab hz) with h | h
  · rw [sign_pos h.1, sign_pos h.2]
  · rw [sign_neg h.1, sign_neg h.2]

end SignConst

section LocalCauchyIndex

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Quotient of `p` by `(X - C a) ^ p.rootMultiplicity a`. -/
private noncomputable def rootCofactor (p : R[X]) (a : R) : R[X] :=
  p / (X - C a) ^ p.rootMultiplicity a

private theorem pow_mul_rootCofactor {p : R[X]} (a : R) :
    (X - C a) ^ p.rootMultiplicity a * rootCofactor p a = p :=
  EuclideanDomain.mul_div_cancel' (pow_ne_zero _ (X_sub_C_ne_zero a)) (pow_rootMultiplicity_dvd p a)

private theorem rootCofactor_eval_ne_zero {p : R[X]} (hp : p ≠ 0) (a : R) :
    (rootCofactor p a).eval a ≠ 0 := by
  intro h0
  have hdvd1 : (X - C a) ∣ rootCofactor p a := dvd_iff_isRoot.mpr h0
  have hdvd : (X - C a) ^ (p.rootMultiplicity a + 1) ∣ p := by
    conv_rhs => rw [← pow_mul_rootCofactor (p := p) a]
    rw [pow_succ]
    exact mul_dvd_mul_left _ hdvd1
  have hle := (le_rootMultiplicity_iff hp).mpr hdvd
  omega

private theorem rootMultiplicity_eq_of_eq_pow_mul {p u : R[X]} {a : R} {k : ℕ}
    (heq : p = (X - C a) ^ k * u) (hu : u.eval a ≠ 0) :
    p.rootMultiplicity a = k ∧ rootCofactor p a = u := by
  have hu0 : u ≠ 0 := fun h => hu (by simp [h])
  have hp : p ≠ 0 := by
    rw [heq]
    exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero a)) hu0
  have hge : k ≤ p.rootMultiplicity a := (le_rootMultiplicity_iff hp).mpr ⟨u, heq⟩
  have hle : p.rootMultiplicity a ≤ k := by
    by_contra hgt
    have hsucc : (X - C a) ^ (k + 1) ∣ p :=
      (le_rootMultiplicity_iff hp).mp (by omega)
    rw [heq, pow_succ] at hsucc
    have hdu : (X - C a) ∣ u := (mul_dvd_mul_iff_left (pow_ne_zero _ (X_sub_C_ne_zero a))).mp hsucc
    exact hu (dvd_iff_isRoot.mp hdu)
  have hm : p.rootMultiplicity a = k := le_antisymm hle hge
  refine ⟨hm, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero k (X_sub_C_ne_zero a))
  rw [← hm, pow_mul_rootCofactor a, hm, heq]

private theorem rootCofactor_mul {p q : R[X]} (hp : p ≠ 0) (hq : q ≠ 0) (a : R) :
    rootCofactor (p * q) a = rootCofactor p a * rootCofactor q a := by
  have heq : p * q = (X - C a) ^ (p.rootMultiplicity a + q.rootMultiplicity a) *
      (rootCofactor p a * rootCofactor q a) := by
    rw [pow_add]
    calc
      p * q = ((X - C a) ^ p.rootMultiplicity a * rootCofactor p a) *
          ((X - C a) ^ q.rootMultiplicity a * rootCofactor q a) := by
        rw [pow_mul_rootCofactor, pow_mul_rootCofactor]
      _ = ((X - C a) ^ p.rootMultiplicity a * (X - C a) ^ q.rootMultiplicity a) *
          (rootCofactor p a * rootCofactor q a) := by ring
  have hu : (rootCofactor p a * rootCofactor q a).eval a ≠ 0 := by
    rw [eval_mul]
    exact mul_ne_zero (rootCofactor_eval_ne_zero hp a) (rootCofactor_eval_ne_zero hq a)
  exact (rootMultiplicity_eq_of_eq_pow_mul heq hu).2

private theorem rootCofactor_C_mul {c : R} (hc : c ≠ 0) {q : R[X]} (hq : q ≠ 0) (a : R) :
    (C c * q).rootMultiplicity a = q.rootMultiplicity a ∧
      rootCofactor (C c * q) a = C c * rootCofactor q a := by
  have heq : C c * q = (X - C a) ^ q.rootMultiplicity a * (C c * rootCofactor q a) := by
    calc
      C c * q = C c * ((X - C a) ^ q.rootMultiplicity a * rootCofactor q a) := by
        rw [pow_mul_rootCofactor]
      _ = (X - C a) ^ q.rootMultiplicity a * (C c * rootCofactor q a) := by ring
  have hu : (C c * rootCofactor q a).eval a ≠ 0 := by
    rw [eval_mul, eval_C]
    exact mul_ne_zero hc (rootCofactor_eval_ne_zero hq a)
  exact rootMultiplicity_eq_of_eq_pow_mul heq hu

private theorem sign_eval_right_of_no_roots [IsRealClosed R] {p : R[X]} (hp : p ≠ 0)
    {a b : R} (hab : a < b) (hz : ∀ x ∈ Set.Ioc a b, p.eval x ≠ 0) :
    SignType.sign (p.eval b) = SignType.sign ((rootCofactor p a).eval a) := by
  classical
  set u := rootCofactor p a
  have hu0 : u.eval a ≠ 0 := rootCofactor_eval_ne_zero hp a
  have hu_ne : u ≠ 0 := fun h => hu0 (by simp [h])
  obtain ⟨c, hac, hcb, hgap⟩ := Finset.exists_right_gap u.roots.toFinset hab
  have hu_const : ∀ x ∈ Set.Icc a c, u.eval x ≠ 0 := by
    intro x hx hx0
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · exact hu0 hx0
    · have hmem : x ∈ u.roots.toFinset := by simp [mem_roots hu_ne, hx0]
      exact not_lt_of_ge hx.2 (hgap x hmem hax)
  have hsu : SignType.sign (u.eval c) = SignType.sign (u.eval a) :=
    (signEvalConst u hac.le hu_const).symm
  have hpc : SignType.sign (p.eval c) = SignType.sign (u.eval a) := by
    conv_lhs => rw [← pow_mul_rootCofactor (p := p) a]
    rw [eval_mul, eval_pow, eval_sub, eval_X, eval_C,
      sign_mul, sign_pos (pow_pos (sub_pos.mpr hac) _), one_mul]
    exact hsu
  have hp_const : ∀ x ∈ Set.Icc c b, p.eval x ≠ 0 :=
    fun x hx => hz x ⟨hac.trans_le hx.1, hx.2⟩
  exact (signEvalConst p hcb.le hp_const).symm.trans hpc

private theorem sign_eval_left_of_no_roots [IsRealClosed R] {p : R[X]} (hp : p ≠ 0)
    {l a : R} (hla : l < a) (hz : ∀ x ∈ Set.Ico l a, p.eval x ≠ 0) :
    SignType.sign (p.eval l) =
      (-1 : SignType) ^ p.rootMultiplicity a * SignType.sign ((rootCofactor p a).eval a) := by
  classical
  set u := rootCofactor p a
  have hu0 : u.eval a ≠ 0 := rootCofactor_eval_ne_zero hp a
  have hu_ne : u ≠ 0 := fun h => hu0 (by simp [h])
  obtain ⟨c, hlc, hca, hgap⟩ := Finset.exists_left_gap u.roots.toFinset hla
  have hu_const : ∀ x ∈ Set.Icc c a, u.eval x ≠ 0 := by
    intro x hx hx0
    rcases eq_or_lt_of_le hx.2 with rfl | hxa
    · exact hu0 hx0
    · have hmem : x ∈ u.roots.toFinset := by simp [mem_roots hu_ne, hx0]
      exact not_lt_of_ge hx.1 (hgap x hmem hxa)
  have hsu : SignType.sign (u.eval c) = SignType.sign (u.eval a) :=
    signEvalConst u hca.le hu_const
  have hpc : SignType.sign (p.eval c) =
      (-1 : SignType) ^ p.rootMultiplicity a * SignType.sign (u.eval a) := by
    conv_lhs => rw [← pow_mul_rootCofactor (p := p) a]
    rw [eval_mul, eval_pow, eval_sub, eval_X, eval_C,
      sign_mul, sign_pow, sign_neg (sub_neg.mpr hca), hsu]
  have hp_const : ∀ x ∈ Set.Icc l c, p.eval x ≠ 0 :=
    fun x hx => hz x ⟨hx.1, hx.2.trans_lt hca⟩
  exact (signEvalConst p hlc.le hp_const).trans hpc

/-- Local Cauchy jump of `q / p` at `a : R`. -/
private noncomputable def localJump (p q : R[X]) (a : R) : ℤ :=
  if p = 0 ∨ q = 0 then 0
  else if p.rootMultiplicity a ≤ q.rootMultiplicity a then 0
  else if Odd (p.rootMultiplicity a - q.rootMultiplicity a) then
    (SignType.sign ((rootCofactor p a).eval a * (rootCofactor q a).eval a) : ℤ)
  else 0

/-- Whole-line Cauchy index of `q / p` over an ordered field `R`, defined directly via
root-multiplicity cofactors. -/
noncomputable def localCauchyIndex (p q : R[X]) : ℤ :=
  ∑ a ∈ p.roots.toFinset, localJump p q a

omit [IsStrictOrderedRing R] in
@[simp]
theorem localCauchyIndex_zero_right (p : R[X]) : localCauchyIndex p 0 = 0 := by
  simp [localCauchyIndex, localJump]

omit [IsStrictOrderedRing R] in
@[simp]
theorem localCauchyIndex_C (c : R) (q : R[X]) : localCauchyIndex (C c) q = 0 := by
  simp [localCauchyIndex]

theorem localCauchyIndex_C_mul_right (c : R) (p q : R[X]) :
    localCauchyIndex p (C c * q) = (SignType.sign c : ℤ) * localCauchyIndex p q := by
  by_cases hc : c = 0
  · subst hc; simp
  by_cases hp : p = 0
  · subst hp; simp [localCauchyIndex]
  by_cases hq : q = 0
  · subst hq; simp
  have hcq : C c * q ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc) hq
  rw [localCauchyIndex, localCauchyIndex, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨hm, hcf⟩ := rootCofactor_C_mul hc hq a
  simp only [localJump, hp, hq, hcq, or_self, ↓reduceIte, hm, hcf, eval_mul, eval_C]
  split_ifs
  · simp
  · rw [show (rootCofactor p a).eval a * (c * (rootCofactor q a).eval a) =
      c * ((rootCofactor p a).eval a * (rootCofactor q a).eval a) by ring, sign_mul,
      SignType.coe_mul]
  · simp

private theorem localCauchyIndex_neg_right (p q : R[X]) :
    localCauchyIndex p (-q) = -localCauchyIndex p q := by
  have h := localCauchyIndex_C_mul_right (-1 : R) p q
  simpa using h

theorem localCauchyIndex_mod (p q : R[X]) :
    localCauchyIndex p (q % p) = localCauchyIndex p q := by
  by_cases hp : p = 0
  · subst hp; simp [localCauchyIndex]
  have hdiv : q = p * (q / p) + q % p := (EuclideanDomain.div_add_mod q p).symm
  -- Compare `localJump p (q % p) a` and `localJump p q a` at every root `a` of `p`.
  suffices h : ∀ a ∈ p.roots.toFinset, localJump p (q % p) a = localJump p q a from
    Finset.sum_congr rfl h
  intro a ha
  have hpa : 1 ≤ p.rootMultiplicity a := by
    have hr : p.IsRoot a := (mem_roots hp).mp (Multiset.mem_toFinset.mp ha)
    exact (rootMultiplicity_pos hp).mpr hr
  -- Write `r := q % p`, `u := q / p`, so `q = p * u + r`.
  set r := q % p
  set u := q / p
  have hq_eq : q = p * u + r := hdiv
  by_cases hr0 : r = 0
  · -- Then `p ∣ q`, so `p.rootMultiplicity a ≤ q.rootMultiplicity a` (or `q = 0`).
    simp only [localJump, hp, hr0, or_true, ↓reduceIte]
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hdvd : (X - C a) ^ p.rootMultiplicity a ∣ q := by
        rw [hq_eq, hr0, add_zero]
        exact dvd_mul_of_dvd_left (pow_rootMultiplicity_dvd p a) u
      have hle : p.rootMultiplicity a ≤ q.rootMultiplicity a :=
        (le_rootMultiplicity_iff hq0).mpr hdvd
      simp [hq0, hle]
  · by_cases hq0 : q = 0
    · -- `q = 0` implies `r = 0 % p = 0`, contradicting `hr0`.
      exact absurd (by simp [r, hq0]) hr0
    · by_cases hle : p.rootMultiplicity a ≤ r.rootMultiplicity a
      · -- Both `p` and `r` are divisible by `(X - a)^mp`, so `q` is too.
        have hdvd_q : (X - C a) ^ p.rootMultiplicity a ∣ q := by
          rw [hq_eq]
          exact dvd_add (dvd_mul_of_dvd_left (pow_rootMultiplicity_dvd p a) u)
            ((pow_dvd_pow _ hle).trans (pow_rootMultiplicity_dvd r a))
        have hle_q : p.rootMultiplicity a ≤ q.rootMultiplicity a :=
          (le_rootMultiplicity_iff hq0).mpr hdvd_q
        simp [localJump, hp, hr0, hq0, hle, hle_q]
      · -- `r.rootMultiplicity a < p.rootMultiplicity a`, so `q` has the exact same multiplicity
        -- and cofactor value at `a` as `r`!
        have hlt : r.rootMultiplicity a < p.rootMultiplicity a := Nat.lt_of_not_ge hle
        set w : R[X] := (X - C a) ^ (p.rootMultiplicity a - r.rootMultiplicity a) *
          (rootCofactor p a * u) + rootCofactor r a
        have hq_fac : q = (X - C a) ^ r.rootMultiplicity a * w := by
          rw [hq_eq]
          have hp_pow : (X - C a) ^ p.rootMultiplicity a =
              (X - C a) ^ r.rootMultiplicity a *
                (X - C a) ^ (p.rootMultiplicity a - r.rootMultiplicity a) := by
            rw [← pow_add, Nat.add_sub_of_le hlt.le]
          calc
            p * u + r = ((X - C a) ^ p.rootMultiplicity a * rootCofactor p a) * u +
                (X - C a) ^ r.rootMultiplicity a * rootCofactor r a := by
              rw [pow_mul_rootCofactor, pow_mul_rootCofactor]
            _ = (X - C a) ^ r.rootMultiplicity a * w := by
              rw [hp_pow]
              dsimp only [w]
              ring
        have hw_eval : w.eval a = (rootCofactor r a).eval a := by
          have hpos : 0 < p.rootMultiplicity a - r.rootMultiplicity a := by omega
          simp [w, zero_pow hpos.ne']
        have hw_ne : w.eval a ≠ 0 := by
          rw [hw_eval]
          exact rootCofactor_eval_ne_zero hr0 a
        obtain ⟨hm_q, hcf_q⟩ := rootMultiplicity_eq_of_eq_pow_mul hq_fac hw_ne
        simp only [localJump, hp, hr0, hq0, or_self, ↓reduceIte, hm_q, hle, hcf_q, hw_eval]

theorem localCauchyIndex_derivative_mul (p q : R[X]) :
    localCauchyIndex p (derivative p * q) = tarskiQuery p q := by
  classical
  by_cases hp : p = 0
  · subst hp
    rw [tarskiQuery_zero_left]
    simp [localCauchyIndex]
  rw [localCauchyIndex, tarskiQuery_eq_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hr : p.IsRoot a := (mem_roots hp).mp (Multiset.mem_toFinset.mp ha)
  have hmp_pos : 1 ≤ p.rootMultiplicity a := (rootMultiplicity_pos hp).mpr hr
  set m := p.rootMultiplicity a
  set p1 := rootCofactor p a
  have hp1_ne : p1.eval a ≠ 0 := rootCofactor_eval_ne_zero hp a
  have hder : derivative p = (X - C a) ^ (m - 1) *
      (C (m : R) * p1 + (X - C a) * derivative p1) := by
    have hfac : p = (X - C a) ^ m * p1 := (pow_mul_rootCofactor a).symm
    have hder' := congrArg derivative hfac
    rw [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
      mul_one] at hder'
    have hm_split : (X - C a) ^ m = (X - C a) ^ (m - 1) * (X - C a) := by
      rw [← pow_succ, Nat.sub_add_cancel hmp_pos]
    rw [hm_split] at hder'
    rw [hder']
    ring
  by_cases hqa : q.eval a = 0
  · -- `(X - C a) ∣ q`, hence `(X - C a)^m ∣ p' * q`, so `localJump = 0 = sign (q.eval a)`.
    rw [hqa, sign_zero, SignType.coe_zero]
    by_cases hdpq : derivative p * q = 0
    · simp [localJump, hdpq]
    · have hdvd_q : (X - C a) ∣ q := dvd_iff_isRoot.mpr hqa
      have hdvd : (X - C a) ^ m ∣ derivative p * q := by
        rw [hder, show (X - C a) ^ m = (X - C a) ^ (m - 1) * (X - C a) by
          rw [← pow_succ, Nat.sub_add_cancel hmp_pos]]
        calc
          (X - C a) ^ (m - 1) * (X - C a) ∣ (X - C a) ^ (m - 1) * q :=
            mul_dvd_mul_left _ hdvd_q
          _ ∣ (X - C a) ^ (m - 1) * (C (m : R) * p1 + (X - C a) * derivative p1) * q := by
            rw [mul_assoc]
            exact mul_dvd_mul_left _ (dvd_mul_left q _)
      have hle : m ≤ (derivative p * q).rootMultiplicity a :=
        (le_rootMultiplicity_iff hdpq).mpr hdvd
      simp [localJump, hp, hdpq, hle, m]
  · -- `q.eval a ≠ 0`, so `rootMultiplicity a (p' * q) = m - 1` and cofactor is `m * p1(a) * q(a)`.
    set w := (C (m : R) * p1 + (X - C a) * derivative p1) * q
    have hfac_pq : derivative p * q = (X - C a) ^ (m - 1) * w := by
      rw [hder]
      dsimp only [w]
      ring
    have hm_cast_pos : (0 : R) < (m : R) := Nat.cast_pos.mpr hmp_pos
    have hw_eval : w.eval a = (m : R) * p1.eval a * q.eval a := by
      simp [w]
    have hw_ne : w.eval a ≠ 0 := by
      rw [hw_eval]
      exact mul_ne_zero (mul_ne_zero hm_cast_pos.ne' hp1_ne) hqa
    obtain ⟨hm_pq, hcf_pq⟩ := rootMultiplicity_eq_of_eq_pow_mul hfac_pq hw_ne
    have hdpq : derivative p * q ≠ 0 := by
      rw [hfac_pq]
      exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero a)) (fun h => hw_ne (by simp [h]))
    have hnotle : ¬ m ≤ m - 1 := by omega
    have hodd : Odd (m - (m - 1)) := by
      rw [show m - (m - 1) = 1 by omega]
      exact odd_one
    simp only [localJump, hp, hdpq, or_self, ↓reduceIte, hm_pq, hnotle, hodd, hcf_pq, hw_eval, m,
      p1]
    have hpos_fac : 0 < (m : R) * (rootCofactor p a).eval a ^ 2 := by
      have hsq : 0 < (rootCofactor p a).eval a ^ 2 := sq_pos_of_ne_zero hp1_ne
      exact mul_pos hm_cast_pos hsq
    rw [show (rootCofactor p a).eval a * ((m : R) * (rootCofactor p a).eval a * q.eval a) =
        ((m : R) * (rootCofactor p a).eval a ^ 2) * q.eval a by ring,
      sign_mul, sign_pos hpos_fac, one_mul]

/-- Whole-line reciprocity for `localCauchyIndex`:
`localCauchyIndex p q + localCauchyIndex q p` equals the half-difference of signs of `p * q`
between `+∞` and `-∞`. -/
theorem localCauchyIndex_add_comm [IsRealClosed R] {p q : R[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    localCauchyIndex p q + localCauchyIndex q p =
      if Odd (p.natDegree + q.natDegree) then
        (SignType.sign p.leadingCoeff : ℤ) * SignType.sign q.leadingCoeff
      else 0 := by
  classical
  have hpq : p * q ≠ 0 := mul_ne_zero hp hq
  -- Extend both sums to `S := (p * q).roots.toFinset`.
  set S := (p * q).roots.toFinset
  have hsum_p : localCauchyIndex p q = ∑ a ∈ S, localJump p q a := by
    rw [localCauchyIndex]
    refine Finset.sum_subset (fun a ha => ?_) (fun a _ ha => ?_)
    · rw [Multiset.mem_toFinset, mem_roots hpq]
      rw [Multiset.mem_toFinset, mem_roots hp] at ha
      simp only [IsRoot, eval_mul, mul_eq_zero]
      exact Or.inl ha
    · have hnotr : ¬ p.IsRoot a := by
        intro hr
        exact ha (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hr))
      have hm0 : p.rootMultiplicity a = 0 := rootMultiplicity_eq_zero hnotr
      simp [localJump, hp, hq, hm0]
  have hsum_q : localCauchyIndex q p = ∑ a ∈ S, localJump q p a := by
    rw [localCauchyIndex]
    refine Finset.sum_subset (fun a ha => ?_) (fun a _ ha => ?_)
    · rw [Multiset.mem_toFinset, mem_roots hpq]
      rw [Multiset.mem_toFinset, mem_roots hq] at ha
      simp only [IsRoot, eval_mul, mul_eq_zero]
      exact Or.inr ha
    · have hnotr : ¬ q.IsRoot a := by
        intro hr
        exact ha (Multiset.mem_toFinset.mpr ((mem_roots hq).mpr hr))
      have hm0 : q.rootMultiplicity a = 0 := rootMultiplicity_eq_zero hnotr
      simp [localJump, hp, hq, hm0]
  -- Pick outer points `a₀ < b₀` beyond all roots and infinity thresholds of `p * q`.
  obtain ⟨Btop, hBtop⟩ := (p * q).exists_sign_atTop
  obtain ⟨Bbot, hBbot⟩ := (p * q).exists_sign_atBot
  let M : R := (∑ r ∈ S, |r|) + |Btop| + |Bbot| + 1
  have hM_pos : 0 < M := by
    have h1 : 0 ≤ ∑ r ∈ S, |r| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : 0 ≤ |Btop| := abs_nonneg _
    have h3 : 0 ≤ |Bbot| := abs_nonneg _
    dsimp only [M]
    linarith
  have hroot_lt : ∀ r ∈ S, -M < r ∧ r < M := by
    intro r hr
    have hle : |r| ≤ ∑ x ∈ S, |x| :=
      Finset.single_le_sum (fun x _ => abs_nonneg x) hr
    have hlt : |r| < M := by
      have h2 : 0 ≤ |Btop| := abs_nonneg _
      have h3 : 0 ≤ |Bbot| := abs_nonneg _
      dsimp only [M]
      linarith
    exact abs_lt.mp hlt
  have hM_gt_top : Btop < M := by
    have h1 : 0 ≤ ∑ r ∈ S, |r| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : Btop ≤ |Btop| := le_abs_self Btop
    have h3 : 0 ≤ |Bbot| := abs_nonneg _
    dsimp only [M]
    linarith
  have hM_lt_bot : -M < Bbot := by
    have h1 : 0 ≤ ∑ r ∈ S, |r| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : 0 ≤ |Btop| := abs_nonneg _
    have h3 : -Bbot ≤ |Bbot| := neg_le_abs Bbot
    dsimp only [M]
    linarith
  have hfilter : S.filter (fun x => -M < x ∧ x < M) = S := by
    ext r
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    exact hroot_lt r
  have ha0 : -M ∉ S := fun h => (lt_irrefl (-M)) (hroot_lt (-M) h).1
  have hb0 : M ∉ S := fun h => (lt_irrefl M) (hroot_lt M h).2
  -- Telescope `-sign ((p * q).eval x)` across `S` using `Finset.sum_jumps`.
  have htel := Finset.sum_jumps S (fun x => -(SignType.sign ((p * q).eval x) : ℤ))
    (fun a => 2 * (localJump p q a + localJump q p a))
    (fun c d _ _ hcd hn => by
      have hno : ∀ x ∈ Set.Icc c d, (p * q).eval x ≠ 0 := fun x hx hx0 =>
        hn x (Multiset.mem_toFinset.mpr ((mem_roots hpq).mpr hx0)) hx
      rw [signEvalConst (p * q) hcd.le hno])
    (fun c r d _ _ hcr hrd _ hn => by
      have hnoL : ∀ x ∈ Set.Ico c r, (p * q).eval x ≠ 0 := fun x hx hx0 =>
        hx.2.ne (hn x (Multiset.mem_toFinset.mpr ((mem_roots hpq).mpr hx0))
          ⟨hx.1, hx.2.le.trans hrd.le⟩)
      have hnoR : ∀ x ∈ Set.Ioc r d, (p * q).eval x ≠ 0 := fun x hx hx0 =>
        hx.1.ne' (hn x (Multiset.mem_toFinset.mpr ((mem_roots hpq).mpr hx0))
          ⟨hcr.le.trans hx.1.le, hx.2⟩)
      have hcL := sign_eval_left_of_no_roots hpq hcr hnoL
      have hdR := sign_eval_right_of_no_roots hpq hrd hnoR
      rw [hcL, hdR, rootMultiplicity_mul hpq, rootCofactor_mul hp hq r, eval_mul]
      set mp := p.rootMultiplicity r
      set mq := q.rootMultiplicity r
      set sR : ℤ := (SignType.sign ((rootCofactor p r).eval r * (rootCofactor q r).eval r) : ℤ)
      have hsign_eq : (SignType.sign ((rootCofactor q r).eval r * (rootCofactor p r).eval r) : ℤ) =
          sR := by
        rw [mul_comm]
      -- Case split on `Odd (mp + mq)` and comparison of `mp, mq`.
      rcases Nat.even_or_odd (mp + mq) with hev | hodd
      · have hpow : (-1 : SignType) ^ (mp + mq) = 1 := hev.neg_one_pow
        have h1 : ¬ (mq < mp ∧ Odd (mp - mq)) := fun ⟨hlt, ho⟩ => by
          have : Odd (mp + mq) := by
            rw [show mp + mq = (mp - mq) + 2 * mq by omega]
            exact ho.add_even (even_two_mul mq)
          exact (Nat.not_odd_iff_even.mpr hev) this
        have h2 : ¬ (mp < mq ∧ Odd (mq - mp)) := fun ⟨hlt, ho⟩ => by
          have : Odd (mp + mq) := by
            rw [show mp + mq = (mq - mp) + 2 * mp by omega]
            exact ho.add_even (even_two_mul mp)
          exact (Nat.not_odd_iff_even.mpr hev) this
        have hj1 : localJump p q r = 0 := by
          simp only [localJump, hp, hq, or_self, ↓reduceIte]
          split_ifs with hle ho
          · rfl
          · exact absurd ⟨Nat.lt_of_not_ge hle, ho⟩ h1
          · rfl
        have hj2 : localJump q p r = 0 := by
          simp only [localJump, hp, hq, or_self, ↓reduceIte]
          split_ifs with hle ho
          · rfl
          · exact absurd ⟨Nat.lt_of_not_ge hle, ho⟩ h2
          · rfl
        rw [hpow, one_mul, hj1, hj2]
        ring
      · have hpow : (-1 : SignType) ^ (mp + mq) = -1 := hodd.neg_one_pow
        rcases lt_trichotomy mp mq with hlt | heq | hgt
        · have hodd_sub : Odd (mq - mp) := by
            rcases hodd with ⟨t, ht⟩
            exact ⟨t - mp, by omega⟩
          have hj1 : localJump p q r = 0 := by
            simp [localJump, hp, hq, hlt.le, mp, mq]
          have hj2 : localJump q p r = sR := by
            have hnotle : ¬ q.rootMultiplicity r ≤ p.rootMultiplicity r := by omega
            have hodd' : Odd (q.rootMultiplicity r - p.rootMultiplicity r) := hodd_sub
            simp only [localJump, hp, hq, or_self, ↓reduceIte, hnotle, hodd', hsign_eq]
          rw [hpow, neg_one_mul, SignType.coe_neg, hj1, hj2]
          ring
        · exfalso
          rw [heq, ← two_mul] at hodd
          exact (Nat.not_odd_iff_even.mpr (even_two_mul mq)) hodd
        · have hodd_sub : Odd (mp - mq) := by
            rcases hodd with ⟨t, ht⟩
            exact ⟨t - mq, by omega⟩
          have hj1 : localJump p q r = sR := by
            have hnotle : ¬ p.rootMultiplicity r ≤ q.rootMultiplicity r := by omega
            have hodd' : Odd (p.rootMultiplicity r - q.rootMultiplicity r) := hodd_sub
            simp only [localJump, hp, hq, or_self, ↓reduceIte, hnotle, hodd']
            rfl
          have hj2 : localJump q p r = 0 := by
            simp [localJump, hp, hq, hgt.le, mp, mq]
          rw [hpow, neg_one_mul, SignType.coe_neg, hj1, hj2]
          ring)
    (by linarith) ha0 hb0
  rw [hfilter, ← Finset.mul_sum, Finset.sum_add_distrib, ← hsum_p, ← hsum_q,
    hBtop M hM_gt_top, hBbot (-M) hM_lt_bot,
    leadingCoeff_mul, natDegree_mul hp hq] at htel
  have h2 : 2 * (localCauchyIndex p q + localCauchyIndex q p) =
      (SignType.sign (p.leadingCoeff * q.leadingCoeff) : ℤ) -
        (SignType.sign (p.leadingCoeff * q.leadingCoeff *
          (-1) ^ (p.natDegree + q.natDegree)) : ℤ) := by
    linarith
  simp only [sign_mul, sign_pow, Left.sign_neg, sign_one] at h2
  rcases Nat.even_or_odd (p.natDegree + q.natDegree) with hev | hodd
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr hev)]
    rw [hev.neg_one_pow, mul_one] at h2
    linarith
  · rw [ite_eq_left hodd]
    rw [hodd.neg_one_pow, mul_neg_one, SignType.coe_neg, SignType.coe_mul] at h2
    linarith

private theorem localCauchyIndex_eq_add_neg_mod [IsRealClosed R] {p q : R[X]} (hp : p ≠ 0)
    (hq : q ≠ 0) :
    localCauchyIndex p q =
      (if Odd (p.natDegree + q.natDegree) then
        (SignType.sign p.leadingCoeff : ℤ) * SignType.sign q.leadingCoeff else 0) +
      localCauchyIndex q (-(p % q)) := by
  have hrec := localCauchyIndex_add_comm hp hq
  rw [localCauchyIndex_neg_right, localCauchyIndex_mod]
  linarith

/-- Leading pair `[s_m, 0, …, 0, s_n]` contributes the infinity sign when
`p.natDegree + q.natDegree` is odd. -/
private theorem pmv_signedPsc_eq_add {p q : R[X]} (hq : q ≠ 0)
    (h : q.natDegree < p.natDegree) :
    ((List.range (p.natDegree + 1)).reverse.map
        (signedPsc p q p.natDegree q.natDegree)).permanencesMinusVariations =
      (if Odd (p.natDegree + q.natDegree) then
        (SignType.sign p.leadingCoeff : ℤ) * SignType.sign q.leadingCoeff else 0) +
      ((List.range (q.natDegree + 1)).reverse.map
        (signedPsc p q p.natDegree q.natDegree)).permanencesMinusVariations := by
  set m := p.natDegree with hm
  set n := q.natDegree with hn
  set s := signedPsc p q m n
  have hq' : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have hpn : ¬ p.natDegree ≤ n := by omega
  have hqm : q.natDegree ≤ m := by omega
  have hsm : s m = p.leadingCoeff := by simp [s, hm, hpn]
  have hsn : s n = (-1) ^ (m - n).choose 2 * q.leadingCoeff ^ (m - n) := by simp [s, hn, hqm]
  have hsn0 : s n ≠ 0 := by simp [hsn, hq']
  rw [List.map_reverse_range_succ,
    List.map_reverse_range_eq_replicate_append s 0 (a := n + 1) (b := m) h fun j hj hjm => by
      have hmin : min m n < j := by omega
      have hjn : j ≠ n := by omega
      simp [s, signedPsc_of_lt p q hmin, hjm.ne, hjn],
    List.map_reverse_range_succ, List.permanencesMinusVariations_cons_replicate_zero_append hsn0]
  congr 1
  obtain ⟨k, hk⟩ : ∃ k, m - n = k + 1 := ⟨m - n - 1, by omega⟩
  have hk' : m - (n + 1) = k := by omega
  have hodd : Odd (m + n) ↔ Even k := by
    simp only [Nat.odd_iff, Nat.even_iff]
    omega
  rw [hk']
  by_cases hke : Even k
  · simp only [hke, hodd.2 hke, ↓reduceIte, hsm, hsn, hk]
    have hc : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
    simp only [sign_mul, sign_pow, Left.sign_neg, sign_one,
      SignType.pow_even _ hke (sign_ne_zero.mpr hq'),
      hc, pow_add, SignType.coe_mul, SignType.coe_pow, SignType.coe_neg, SignType.coe_one]
    rw [hke.neg_one_pow]
    have h2 : ((-1 : ℤ) ^ k.choose 2) * (-1) ^ k.choose 2 = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    linear_combination (SignType.sign p.leadingCoeff * SignType.sign q.leadingCoeff : ℤ) * h2
  · simp only [hke, mt hodd.1 hke, ↓reduceIte]

private theorem pmv_signedPsc_neg_mod {p q : R[X]}
    (h : q.natDegree < p.natDegree) :
    ((List.range (q.natDegree + 1)).reverse.map
        (signedPsc p q p.natDegree q.natDegree)).permanencesMinusVariations =
      ((List.range (q.natDegree + 1)).reverse.map (signedPsc q (-(p % q)) q.natDegree
        (-(p % q)).natDegree)).permanencesMinusVariations := by
  rcases eq_or_ne q.natDegree 0 with hn | hn
  · simp [hn]
  set m := p.natDegree
  set n := q.natDegree with hn'
  set ρ := (-(p % q)).natDegree with hρ'
  have hq : q ≠ 0 := by rintro rfl; simp [n] at hn
  have hq' : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have hρr : (p % q).natDegree = ρ := (natDegree_neg _).symm
  have hρ : ρ < n := hρr ▸ natDegree_mod_lt p hn
  set s := signedPsc p q m n
  set t := signedPsc q (-(p % q)) n ρ
  set c : R := (-1) ^ (m - n).choose 2 * q.leadingCoeff ^ (m - ρ) with hcdef
  have hc : c ≠ 0 := by simp [c, hq']
  have hst : (List.range (ρ + 1)).reverse.map s =
      ((List.range (ρ + 1)).reverse.map t).map (c * ·) := by
    simp only [List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have hj : j ≤ ρ := by
      rw [List.mem_reverse, List.mem_range] at hj
      omega
    exact signedPsc_eq_mul_signedPsc_neg_mod le_rfl h.le hρr.le (by omega) hj (by omega)
  have hqm : q.natDegree ≤ m := by omega
  have hqρ : ¬ q.natDegree ≤ ρ := by omega
  have hsn : s n = (-1) ^ (m - n).choose 2 * q.leadingCoeff ^ (m - n) := by simp [s, hn', hqm]
  have htn : t n = q.leadingCoeff := by simp [t, hn', hqρ]
  have htρ : t ρ = (-1) ^ (n - ρ).choose 2 * (-(p % q)).coeff ρ ^ (n - ρ) := by
    simp [t, hρ.le]
  rw [List.map_reverse_range_succ s n,
    List.map_reverse_range_eq_replicate_append s 0 (a := ρ + 1) (b := n) hρ fun j hj hjn =>
      signedPsc_eq_zero_of_natDegree_mod_lt le_rfl (by omega) hjn, hst,
    List.map_reverse_range_succ t n,
    List.map_reverse_range_eq_replicate_append t 0 (a := ρ + 1) (b := n) hρ fun j hj hjn => by
      have hmin : min n ρ < j := by omega
      have hjρ : j ≠ ρ := by omega
      simp [t, signedPsc_of_lt q _ hmin, hjn.ne, hjρ],
    htn, List.map_reverse_range_succ t ρ]
  by_cases hr : p % q = 0
  · have hρ0 : ρ = 0 := by simp [ρ, hr]
    have hnρ : n - ρ ≠ 0 := by omega
    have ht0 : t ρ = 0 := by simp [htρ, hr, hnρ]
    rw [hρ0] at ht0
    simp [ht0, hρ0, ← List.replicate_succ']
  · have hlc : (-(p % q)).coeff ρ ≠ 0 := by
      rw [hρ', coeff_natDegree]
      simpa using hr
    have htρ0 : t ρ ≠ 0 := by
      rw [htρ]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ hlc)
    exact List.permanencesMinusVariations_cons_replicate_zero_append_map_mul_left hc htρ0 _ _
      fun hk => by
        rw [hsn, hcdef]
        refine sign_mul_pow_mul_sign_mul_pow_of_ne_zero
          (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) q.leadingCoeff ?_
        obtain ⟨i, hi⟩ := hk
        exact ⟨m - n + i, by omega⟩

/-- Whole-line Cauchy index via signed principal subresultant coefficients for
`q.natDegree < p.natDegree`. -/
theorem localCauchyIndex_eq_pmv_signedPsc [IsRealClosed R] {p q : R[X]}
    (h : q.natDegree < p.natDegree) :
    localCauchyIndex p q =
      ((List.range (p.natDegree + 1)).reverse.map
        (signedPsc p q p.natDegree q.natDegree)).permanencesMinusVariations := by
  induction hn : q.natDegree using Nat.strong_induction_on generalizing p q with
  | _ n ih =>
  subst hn
  by_cases hq : q = 0
  · subst hq
    rw [localCauchyIndex_zero_right, List.map_reverse_range_succ,
      List.map_reverse_range_eq_replicate_append _ 0 (Nat.zero_le _) fun j _ hj => ?_]
    · simp
    · rcases eq_or_ne j 0 with rfl | hj0
      · exact signedPsc_zero_right p (by simpa using h)
      · rw [signedPsc_of_lt _ _ (by simp only [natDegree_zero]; omega)]
        simp [hj.ne, hj0]
  have hp : p ≠ 0 := by rintro rfl; simp at h
  rw [localCauchyIndex_eq_add_neg_mod hp hq, pmv_signedPsc_eq_add hq h]
  congr 1
  by_cases hn : q.natDegree = 0
  · have hq0 : localCauchyIndex q (-(p % q)) = 0 := by
      rw [eq_C_of_natDegree_eq_zero hn, localCauchyIndex_C]
    rw [hq0, hn]
    simp
  rw [pmv_signedPsc_neg_mod h]
  have hr : (-(p % q)).natDegree < q.natDegree := by
    rw [natDegree_neg]
    exact natDegree_mod_lt p hn
  exact ih _ hr hr rfl

/-- Whole-line Cauchy index via signed principal subresultant coefficients after reduction
modulo `p`. -/
theorem localCauchyIndex_eq_pmv_signedPsc_mod [IsRealClosed R] (p q : R[X]) :
    localCauchyIndex p q =
      ((List.range (p.natDegree + 1)).reverse.map
        (signedPsc p (q % p) p.natDegree (q % p).natDegree)).permanencesMinusVariations := by
  rcases eq_or_ne p.natDegree 0 with hp | hp
  · rw [eq_C_of_natDegree_eq_zero hp, localCauchyIndex_C, natDegree_C]
    simp
  rw [← localCauchyIndex_mod]
  exact localCauchyIndex_eq_pmv_signedPsc (natDegree_mod_lt q hp)

end LocalCauchyIndex

section WholeLineSampling

variable {R J : Type*} [Field R] [Fintype J]

/-- Product of all nonzero polynomials in a finite family `Q : J → R[X]`. -/
@[expose] noncomputable def localSampleProduct (Q : J → R[X]) : R[X] :=
  let _ := Classical.decPred fun j : J => Q j ≠ 0
  ∏ j ∈ Finset.univ.filter (fun j => Q j ≠ 0), Q j

/-- Explicit characterization of `localSampleProduct` for any decidable nonvanishing predicate. -/
theorem localSampleProduct_def (Q : J → R[X]) [DecidablePred fun j : J => Q j ≠ 0] :
    localSampleProduct Q = ∏ j ∈ Finset.univ.filter (fun j => Q j ≠ 0), Q j := by
  dsimp only [localSampleProduct]
  congr 1
  ext j
  simp

theorem dvd_localSampleProduct (Q : J → R[X]) {j : J} (hj : Q j ≠ 0) :
    Q j ∣ localSampleProduct Q := by
  classical
  rw [localSampleProduct_def]
  exact Finset.dvd_prod_of_mem Q (by simp [hj])

theorem localSampleProduct_ne_zero (Q : J → R[X]) : localSampleProduct Q ≠ 0 := by
  classical
  rw [localSampleProduct_def]
  exact Finset.prod_ne_zero_iff.mpr fun j hj => (Finset.mem_filter.mp hj).2

/-- Every point `t : R` shares the exact same sign vector on `Q : J → R[X]` with either a root
of `P = localSampleProduct Q`, a root of `P.derivative`, `-B`, or `+B`, where
`B = (∑ r ∈ P.roots.toFinset, |r|) + 1`. -/
theorem exists_sample_sign_eq [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (Q : J → R[X]) (t : R) :
    let P := localSampleProduct Q
    let B : R := (∑ r ∈ P.roots.toFinset, |r|) + 1
    ∃ y : R,
      (y ∈ P.roots.toFinset ∨ y ∈ P.derivative.roots.toFinset ∨ y = -B ∨ y = B) ∧
      ∀ j, SignType.sign ((Q j).eval y) = SignType.sign ((Q j).eval t) := by
  classical
  intro P B
  have hPne : P ≠ 0 := localSampleProduct_ne_zero Q
  have hsame_of_no_roots : ∀ y : R, (∀ z ∈ Set.uIcc t y, P.eval z ≠ 0) →
      ∀ j, SignType.sign ((Q j).eval y) = SignType.sign ((Q j).eval t) := by
    intro y hfree j
    by_cases hj : Q j = 0
    · simp [hj]
    have hne : ∀ z ∈ Set.uIcc t y, (Q j).eval z ≠ 0 := fun z hz hz0 =>
      hfree z hz (eval_eq_zero_of_dvd_of_eval_eq_zero (dvd_localSampleProduct Q hj) hz0)
    rcases le_total t y with hty | hyt
    · exact (signEvalConst (Q j) hty fun z hz => hne z (Set.Icc_subset_uIcc hz)).symm
    · exact signEvalConst (Q j) hyt fun z hz => hne z (Set.Icc_subset_uIcc' hz)
  have hbound : ∀ r ∈ P.roots.toFinset, -B < r ∧ r < B := by
    intro r hr
    have hle : |r| ≤ ∑ x ∈ P.roots.toFinset, |x| :=
      Finset.single_le_sum (fun x _ => abs_nonneg x) hr
    have hlt : |r| < B := by dsimp only [B]; linarith
    exact abs_lt.mp hlt
  by_cases ht0 : P.eval t = 0
  · exact ⟨t, Or.inl (Multiset.mem_toFinset.mpr ((mem_roots hPne).mpr ht0)), fun _ => rfl⟩
  let L := P.roots.toFinset.filter (· < t)
  let U := P.roots.toFinset.filter (t < ·)
  by_cases hU : U.Nonempty
  · by_cases hL : L.Nonempty
    · -- `t` lies strictly between consecutive roots `a = max' L` and `b = min' U`.
      let a := L.max' hL
      let b := U.min' hU
      have haL : a ∈ L := Finset.max'_mem L hL
      have hbU : b ∈ U := Finset.min'_mem U hU
      have ha_root : P.eval a = 0 :=
        (mem_roots hPne).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp haL).1)
      have hb_root : P.eval b = 0 :=
        (mem_roots hPne).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hbU).1)
      have hat : a < t := (Finset.mem_filter.mp haL).2
      have htb : t < b := (Finset.mem_filter.mp hbU).2
      obtain ⟨y, hyIoo, hyder⟩ := P.exists_derivative_root_of_isRoot (hat.trans htb) ha_root hb_root
      have hPder_ne : P.derivative ≠ 0 := by
        intro h0
        have hdeg0 : P.natDegree = 0 := Polynomial.derivative_eq_zero.mp h0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at ha_root hPne
        exact hPne (by simpa using ha_root)
      have hfree : ∀ z ∈ Set.uIcc t y, P.eval z ≠ 0 := by
        intro z hz hz0
        have hz_mem : z ∈ P.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hPne).mpr hz0)
        have hza : a < z := lt_of_lt_of_le (lt_min hat hyIoo.1) hz.1
        have hzb : z < b := lt_of_le_of_lt hz.2 (max_lt htb hyIoo.2)
        rcases lt_trichotomy z t with hzt | rfl | htz
        · exact not_lt_of_ge (Finset.le_max' L z (Finset.mem_filter.mpr ⟨hz_mem, hzt⟩)) hza
        · exact ht0 hz0
        · exact not_lt_of_ge (Finset.min'_le U z (Finset.mem_filter.mpr ⟨hz_mem, htz⟩)) hzb
      exact ⟨y, Or.inr (Or.inl (Multiset.mem_toFinset.mpr ((mem_roots hPder_ne).mpr hyder))),
        hsame_of_no_roots y hfree⟩
    · -- No root of `P` is `< t`, so `t` and `-B` lie in the left unbounded interval.
      have hfree : ∀ z ∈ Set.uIcc t (-B), P.eval z ≠ 0 := by
        intro z hz hz0
        have hz_mem : z ∈ P.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hPne).mpr hz0)
        rcases lt_trichotomy z t with hzt | rfl | htz
        · exact hL ⟨z, Finset.mem_filter.mpr ⟨hz_mem, hzt⟩⟩
        · exact ht0 hz0
        · have hz_le : z ≤ max t (-B) := hz.2
          rcases le_total t (-B) with htB | hBt
          · rw [max_eq_right htB] at hz_le
            linarith [(hbound z hz_mem).1]
          · rw [max_eq_left hBt] at hz_le
            linarith
      exact ⟨-B, Or.inr (Or.inr (Or.inl rfl)), hsame_of_no_roots (-B) hfree⟩
  · -- No root of `P` is `> t`, so `t` and `B` lie in the right unbounded interval.
    have hfree : ∀ z ∈ Set.uIcc t B, P.eval z ≠ 0 := by
      intro z hz hz0
      have hz_mem : z ∈ P.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hPne).mpr hz0)
      rcases lt_trichotomy z t with hzt | rfl | htz
      · have hle_z : min t B ≤ z := hz.1
        rcases le_total t B with htB | hBt
        · rw [min_eq_left htB] at hle_z
          linarith
        · rw [min_eq_right hBt] at hle_z
          linarith [(hbound z hz_mem).2]
      · exact ht0 hz0
      · exact hU ⟨z, Finset.mem_filter.mpr ⟨hz_mem, htz⟩⟩
    exact ⟨B, Or.inr (Or.inr (Or.inr rfl)), hsame_of_no_roots B hfree⟩

end WholeLineSampling

end Papers.arxiv_2309_12399
