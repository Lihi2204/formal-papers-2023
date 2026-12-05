module

/- Source paper attribution (adapted work):
   Katie Anders, Madeline Locus Dawsey, Bruce Reznick, and Simone Sisneros-Thiry,
   "Representations of integers as quotients of sums of distinct powers of three",
   arXiv:2308.07252v1 (2023-08-14), https://arxiv.org/abs/2308.07252v1.
   Copyright © 2023 Katie Anders, Madeline Locus Dawsey, Bruce Reznick, Simone Sisneros-Thiry.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode) without warranties (Section 5).
   This Lean 4 formalization is an AI-generated adapted work derived from the source preprint.
   The authors and licensors do not endorse this formalization (no endorsement is implied). -/

public import Papers.arxiv_2308_07252.NewmanCompat

/-!
# Arbitrary Digital Bases and Local Families

Formalization of Section 5.2 (*Extending to different bases*) of Katie Anders,
Madeline Locus Dawsey, Bruce Reznick, and Simone Sisneros-Thiry,
*Representations of integers as quotients of sums of distinct powers of three*
(`arXiv:2308.07252v1`, https://arxiv.org/abs/2308.07252v1), built on the theory of Newman
polynomials (`Polynomial.IsNewmanPoly` in
`PaperLib.NumberTheory.NewmanPolynomial.Basic`).

In an arbitrary integer base $b$, a quotient representation of $m \in \mathbb{Z}$ as a ratio
of sums of distinct powers of $b$ (normalized to constant term $1$) is a pair of Newman
polynomials $p, q \in \mathbb{Z}[X]$ with $m q(b) = p(b)$; it is **universal** when
$q \mid p$ in $\mathbb{Z}[X]$ and **local** when $q \nmid p$.

## Main declarations

- **Representation predicates**:
  - `Papers.arxiv_2308_07252.IsBaseQuotientRep`,
    `Papers.arxiv_2308_07252.isBaseQuotientRep_def`,
    `Papers.arxiv_2308_07252.isBaseQuotientRep_iff`,
    `Papers.arxiv_2308_07252.IsBaseQuotientRep.modEq_one`,
    `Papers.arxiv_2308_07252.IsBaseQuotientRep.pos`,
    `Papers.arxiv_2308_07252.exists_isBaseQuotientRep_iff_digits`.
  - `Papers.arxiv_2308_07252.IsBaseUniversalRep`,
    `Papers.arxiv_2308_07252.isBaseUniversalRep_def`,
    `Papers.arxiv_2308_07252.isBaseUniversalRep_iff`,
    `Papers.arxiv_2308_07252.isBaseUniversalRep_eval_of_eq_mul`,
    `Papers.arxiv_2308_07252.IsBaseUniversalRep.exists_poly_forall_base`.
  - `Papers.arxiv_2308_07252.IsBaseLocalRep`, `Papers.arxiv_2308_07252.isBaseLocalRep_def`,
    `Papers.arxiv_2308_07252.isBaseLocalRep_iff`,
    `Papers.arxiv_2308_07252.IsBaseLocalRep.not_isBaseUniversalRep`,
    `Papers.arxiv_2308_07252.IsBaseQuotientRep.universal_or_local`.
- **Base-$2$ representations and parity**:
  - `Papers.arxiv_2308_07252.baseTwo_odd_iff`,
    `Papers.arxiv_2308_07252.baseTwo_pos_eq_two_pow_mul`,
    `Papers.arxiv_2308_07252.exists_isBaseQuotientRep_two_iff`,
    `Papers.arxiv_2308_07252.errata_four_not_baseTwo_newman_eval`,
    `Papers.arxiv_2308_07252.errata_four_not_baseTwo_quotient`.
- **Universal and local families for arbitrary bases**:
  - `Papers.arxiv_2308_07252.baseUniversalRep_X_pow_three_add_one`: universal representation
    $b^2 - b + 1 = (b^3 + 1)/(b + 1)$ for all $b \in \mathbb{Z}$.
  - `Papers.arxiv_2308_07252.evenPowGeomPoly`, `Papers.arxiv_2308_07252.evenPowGeomPoly_def`,
    `Papers.arxiv_2308_07252.evenPowGeomPoly_zero`,
    `Papers.arxiv_2308_07252.evenPowGeomPoly_succ`,
    `Papers.arxiv_2308_07252.natDegree_evenPowGeomPoly`,
    `Papers.arxiv_2308_07252.eval_evenPowGeomPoly`,
    `Papers.arxiv_2308_07252.isNewmanPoly_evenPowGeomPoly`,
    `Papers.arxiv_2308_07252.eval_evenPowGeomPoly_neg_one`,
    `Papers.arxiv_2308_07252.X_add_one_eval_dvd_evenPowGeomPoly_eval`,
    `Papers.arxiv_2308_07252.not_X_add_one_dvd_evenPowGeomPoly`,
    `Papers.arxiv_2308_07252.isBaseLocalRep_evenPowGeomPoly`,
    `Papers.arxiv_2308_07252.exists_isBaseLocalRep`,
    `Papers.arxiv_2308_07252.eval_evenPowGeomPoly_three`,
    `Papers.arxiv_2308_07252.local_205_of_evenPowGeomPoly_three`.

## Source correspondence

- Section 5.2 of `arXiv:2308.07252v1` (*Extending to different bases*):
  - Binary expansion at $b = 2$: `Papers.arxiv_2308_07252.baseTwo_odd_iff`,
    `Papers.arxiv_2308_07252.baseTwo_pos_eq_two_pow_mul`,
    `Papers.arxiv_2308_07252.exists_isBaseQuotientRep_two_iff`.
  - Universal example $b^2 - b + 1 = (b^3 + 1)/(b + 1)$:
    `Papers.arxiv_2308_07252.isBaseUniversalRep_eval_of_eq_mul`,
    `Papers.arxiv_2308_07252.baseUniversalRep_X_pow_three_add_one`.
  - Infinite local family $\frac{b^{2b} + \cdots + b^2 + 1}{b + 1}$ (Eq. (5.1)):
    `Papers.arxiv_2308_07252.evenPowGeomPoly`,
    `Papers.arxiv_2308_07252.X_add_one_eval_dvd_evenPowGeomPoly_eval`,
    `Papers.arxiv_2308_07252.not_X_add_one_dvd_evenPowGeomPoly`,
    `Papers.arxiv_2308_07252.isBaseLocalRep_evenPowGeomPoly`,
    `Papers.arxiv_2308_07252.exists_isBaseLocalRep`.
  - Base-$3$ specialization $205 = 820 / 4$: `Papers.arxiv_2308_07252.eval_evenPowGeomPoly_three`,
    `Papers.arxiv_2308_07252.local_205_of_evenPowGeomPoly_three`.
  - Base-$b$ restricted digit `{0, 1}` formulation:
    `Papers.arxiv_2308_07252.exists_isBaseQuotientRep_iff_digits`.

## Formalization Notes

- **Base-$2$ parity condition (Section 5.2)**: The preprint remarks that for $b = 2$, the
  standard binary expansion $n = \sum_i a_i 2^i$ gives $n = p(2)$ with $p \in \mathcal{P}$.
  Because polynomials in $\mathcal{P}$ (Newman polynomials) have constant term $1$, $p(2)$ is
  always odd; thus $n = p(2)$ holds if and only if $n$ is odd
  (`Papers.arxiv_2308_07252.baseTwo_odd_iff`),
  while an arbitrary positive natural number $n$ satisfies $n = 2^k p(2)$ for some $k \ge 0$ and
  $p \in \mathcal{P}$ (`Papers.arxiv_2308_07252.baseTwo_pos_eq_two_pow_mul`). In particular, $m =
  4$
  satisfies $0 < 4$ and $4 \equiv 1 \pmod 3$, yet admits neither a Newman evaluation at $2$
  (`Papers.arxiv_2308_07252.errata_four_not_baseTwo_newman_eval`) nor a base-$2$ quotient
  representation
  (`Papers.arxiv_2308_07252.errata_four_not_baseTwo_quotient`).
- **Universal vs. local terminology (Section 5.2)**: The sentence introducing $p(x) = q(x) t(x)$
  and the example $b^2 - b + 1 = (b^3 + 1)/(b + 1)$ refers to "local representations", whereas
  by the paper's own definition $q(x) \mid p(x)$ gives a *universal* representation
  (`Papers.arxiv_2308_07252.baseUniversalRep_X_pow_three_add_one`); the subsequent construction in
  Eq. (5.1)
  supplies the genuine *local* family (`Papers.arxiv_2308_07252.isBaseLocalRep_evenPowGeomPoly`).
-/

public section

namespace Papers.arxiv_2308_07252

open Polynomial

/-! ### Arbitrary-Base Quotient, Universal, and Local Representations -/

section Representations

/-- A base-$b$ **quotient representation** of an integer $m$ via $p, q \in \mathbb{Z}[X]$
consists of Newman polynomials $p, q$ satisfying $m q(b) = p(b)$. -/
def IsBaseQuotientRep (b m : ℤ) (p q : ℤ[X]) : Prop :=
  p.IsNewmanPoly ∧ q.IsNewmanPoly ∧ m * q.eval b = p.eval b

/-- Unfolding equation for `Papers.arxiv_2308_07252.IsBaseQuotientRep`. -/
theorem isBaseQuotientRep_def (b m : ℤ) (p q : ℤ[X]) :
    IsBaseQuotientRep b m p q ↔
      p.IsNewmanPoly ∧ q.IsNewmanPoly ∧ m * q.eval b = p.eval b := Iff.rfl

/-- Characterization of `Papers.arxiv_2308_07252.IsBaseQuotientRep`. -/
@[simp, grind =]
theorem isBaseQuotientRep_iff (b m : ℤ) (p q : ℤ[X]) :
    IsBaseQuotientRep b m p q ↔
      p.IsNewmanPoly ∧ q.IsNewmanPoly ∧ m * q.eval b = p.eval b := Iff.rfl

/-- The numerator polynomial of a base-$b$ quotient representation is a Newman polynomial. -/
theorem IsBaseQuotientRep.left_isNewmanPoly {b m : ℤ} {p q : ℤ[X]}
    (h : IsBaseQuotientRep b m p q) : p.IsNewmanPoly := h.1

/-- The denominator polynomial of a base-$b$ quotient representation is a Newman polynomial. -/
theorem IsBaseQuotientRep.right_isNewmanPoly {b m : ℤ} {p q : ℤ[X]}
    (h : IsBaseQuotientRep b m p q) : q.IsNewmanPoly := h.2.1

/-- The defining evaluation identity $m q(b) = p(b)$ of a base-$b$ quotient representation. -/
theorem IsBaseQuotientRep.mul_eval_eq {b m : ℤ} {p q : ℤ[X]}
    (h : IsBaseQuotientRep b m p q) : m * q.eval b = p.eval b := h.2.2

/-- Every integer admitting a base-$b$ quotient representation satisfies $m \equiv 1 \pmod{b}$. -/
theorem IsBaseQuotientRep.modEq_one {b m : ℤ} {p q : ℤ[X]}
    (h : IsBaseQuotientRep b m p q) : m ≡ 1 [ZMOD b] := by
  have hp : p.eval b ≡ 1 [ZMOD b] := h.left_isNewmanPoly.eval_modEq_one b
  have hq : q.eval b ≡ 1 [ZMOD b] := h.right_isNewmanPoly.eval_modEq_one b
  have hmq : m * q.eval b ≡ m * 1 [ZMOD b] := hq.mul_left m
  rw [mul_one] at hmq
  rw [h.mul_eval_eq] at hmq
  exact hmq.symm.trans hp

/-- Every integer admitting a base-$b$ quotient representation with $b \ge 0$ is positive. -/
theorem IsBaseQuotientRep.pos {b m : ℤ} {p q : ℤ[X]}
    (h : IsBaseQuotientRep b m p q) (hb : 0 ≤ b) : 0 < m := by
  have hp : 0 < p.eval b := h.left_isNewmanPoly.eval_pos hb
  have hq : 0 < q.eval b := h.right_isNewmanPoly.eval_pos hb
  have hmul : m * q.eval b = p.eval b := h.mul_eval_eq
  nlinarith

/-- For an integer base $b \ge 2$ and $m \in \mathbb{Z}$, $m$ admits a base-$b$ quotient
representation if and only if $m v = u$ for positive natural numbers $u, v$ satisfying
$u \equiv v \equiv 1 \pmod{b}$ whose base-$b$ digits all belong to $\{0, 1\}$. -/
theorem exists_isBaseQuotientRep_iff_digits {b : ℕ} (hb : 2 ≤ b) (m : ℤ) :
    (∃ p q : ℤ[X], IsBaseQuotientRep (b : ℤ) m p q) ↔
      ∃ u v : ℕ,
        (0 < u ∧ u % b = 1 ∧ ∀ d ∈ Nat.digits b u, d = 0 ∨ d = 1) ∧
        (0 < v ∧ v % b = 1 ∧ ∀ d ∈ Nat.digits b v, d = 0 ∨ d = 1) ∧
        m * (v : ℤ) = (u : ℤ) := by
  constructor
  · rintro ⟨p, q, hp, hq, hmul⟩
    have hp_pos : 0 < p.eval (b : ℤ) := hp.eval_pos (by positivity)
    have hq_pos : 0 < q.eval (b : ℤ) := hq.eval_pos (by positivity)
    obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le hp_pos.le
    obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le hq_pos.le
    refine ⟨u, v, ?_, ?_, ?_⟩
    · exact (exists_isNewmanPoly_eval_eq_iff hb u).mp ⟨p, hp, hu⟩
    · exact (exists_isNewmanPoly_eval_eq_iff hb v).mp ⟨q, hq, hv⟩
    · rw [← hu, ← hv, hmul]
  · rintro ⟨u, v, hu, hv, hmul⟩
    obtain ⟨p, hp, hpeval⟩ := (exists_isNewmanPoly_eval_eq_iff hb u).mpr hu
    obtain ⟨q, hq, hqeval⟩ := (exists_isNewmanPoly_eval_eq_iff hb v).mpr hv
    refine ⟨p, q, hp, hq, ?_⟩
    rw [hpeval, hqeval, hmul]

/-- A base-$b$ quotient representation of $m$ as $p(b)/q(b)$ is **universal** if $q \mid p$ in
$\mathbb{Z}[X]$. -/
def IsBaseUniversalRep (b m : ℤ) (p q : ℤ[X]) : Prop :=
  IsBaseQuotientRep b m p q ∧ q ∣ p

/-- Unfolding equation for `Papers.arxiv_2308_07252.IsBaseUniversalRep`. -/
theorem isBaseUniversalRep_def (b m : ℤ) (p q : ℤ[X]) :
    IsBaseUniversalRep b m p q ↔ IsBaseQuotientRep b m p q ∧ q ∣ p := Iff.rfl

/-- Characterization of `Papers.arxiv_2308_07252.IsBaseUniversalRep`. -/
@[simp, grind =]
theorem isBaseUniversalRep_iff (b m : ℤ) (p q : ℤ[X]) :
    IsBaseUniversalRep b m p q ↔
      p.IsNewmanPoly ∧ q.IsNewmanPoly ∧ m * q.eval b = p.eval b ∧ q ∣ p := by
  simp only [isBaseUniversalRep_def, isBaseQuotientRep_def, and_assoc]

/-- Every universal base-$b$ representation is a base-$b$ quotient representation. -/
theorem IsBaseUniversalRep.isBaseQuotientRep {b m : ℤ} {p q : ℤ[X]}
    (h : IsBaseUniversalRep b m p q) : IsBaseQuotientRep b m p q := h.1

/-- In a universal base-$b$ representation, the denominator polynomial divides the numerator
polynomial in $\mathbb{Z}[X]$. -/
theorem IsBaseUniversalRep.dvd {b m : ℤ} {p q : ℤ[X]}
    (h : IsBaseUniversalRep b m p q) : q ∣ p := h.2

/-- If $p, q \in \mathbb{Z}[X]$ are Newman polynomials with $p = q t$ for $t \in \mathbb{Z}[X]$,
then for every integer base $b$, $t(b)$ admits the universal representation $p(b)/q(b)$. -/
theorem isBaseUniversalRep_eval_of_eq_mul {p q t : ℤ[X]} (hp : p.IsNewmanPoly)
    (hq : q.IsNewmanPoly) (hpq : p = q * t) (b : ℤ) :
    IsBaseUniversalRep b (t.eval b) p q := by
  refine ⟨⟨hp, hq, ?_⟩, ⟨t, hpq⟩⟩
  rw [hpq, eval_mul, mul_comm]

/-- Every universal representation at a nonnegative base $b \ge 0$ arises from a polynomial
quotient $p = q t$ with $t(b) = m$, yielding a universal representation of $t(b')$ at every
integer base $b'$. -/
theorem IsBaseUniversalRep.exists_poly_forall_base {b m : ℤ} (hb : 0 ≤ b) {p q : ℤ[X]}
    (h : IsBaseUniversalRep b m p q) :
    ∃ t : ℤ[X], p = q * t ∧ t.eval b = m ∧ ∀ b' : ℤ, IsBaseUniversalRep b' (t.eval b') p q := by
  obtain ⟨⟨hp, hq, hmul⟩, t, hpq⟩ := h
  have hq_pos : 0 < q.eval b := hq.eval_pos hb
  have htb : t.eval b = m := by
    have heq : m * q.eval b = t.eval b * q.eval b := by
      rw [hmul, hpq, eval_mul, mul_comm]
    exact (mul_right_cancel₀ hq_pos.ne' heq).symm
  exact ⟨t, hpq, htb, fun b' ↦ isBaseUniversalRep_eval_of_eq_mul hp hq hpq b'⟩

/-- A base-$b$ quotient representation of $m$ as $p(b)/q(b)$ is **local** if $q \nmid p$ in
$\mathbb{Z}[X]$. -/
def IsBaseLocalRep (b m : ℤ) (p q : ℤ[X]) : Prop :=
  IsBaseQuotientRep b m p q ∧ ¬ q ∣ p

/-- Unfolding equation for `Papers.arxiv_2308_07252.IsBaseLocalRep`. -/
theorem isBaseLocalRep_def (b m : ℤ) (p q : ℤ[X]) :
    IsBaseLocalRep b m p q ↔ IsBaseQuotientRep b m p q ∧ ¬ q ∣ p := Iff.rfl

/-- Characterization of `Papers.arxiv_2308_07252.IsBaseLocalRep`. -/
@[simp, grind =]
theorem isBaseLocalRep_iff (b m : ℤ) (p q : ℤ[X]) :
    IsBaseLocalRep b m p q ↔
      p.IsNewmanPoly ∧ q.IsNewmanPoly ∧ m * q.eval b = p.eval b ∧ ¬ q ∣ p := by
  simp only [isBaseLocalRep_def, isBaseQuotientRep_def, and_assoc]

/-- Every local base-$b$ representation is a base-$b$ quotient representation. -/
theorem IsBaseLocalRep.isBaseQuotientRep {b m : ℤ} {p q : ℤ[X]}
    (h : IsBaseLocalRep b m p q) : IsBaseQuotientRep b m p q := h.1

/-- In a local base-$b$ representation, the denominator polynomial does not divide the numerator
polynomial in $\mathbb{Z}[X]$. -/
theorem IsBaseLocalRep.not_dvd {b m : ℤ} {p q : ℤ[X]}
    (h : IsBaseLocalRep b m p q) : ¬ q ∣ p := h.2

/-- No base-$b$ local representation is universal. -/
theorem IsBaseLocalRep.not_isBaseUniversalRep {b m : ℤ} {p q : ℤ[X]}
    (h : IsBaseLocalRep b m p q) : ¬ IsBaseUniversalRep b m p q :=
  fun hu ↦ h.not_dvd hu.dvd

/-- Every base-$b$ quotient representation is either universal or local. -/
theorem IsBaseQuotientRep.universal_or_local {b m : ℤ} {p q : ℤ[X]}
    (h : IsBaseQuotientRep b m p q) :
    IsBaseUniversalRep b m p q ∨ IsBaseLocalRep b m p q := by
  by_cases hdvd : q ∣ p
  · exact Or.inl ⟨h, hdvd⟩
  · exact Or.inr ⟨h, hdvd⟩

end Representations

/-! ### Base-2 Representations and Parity Obstruction -/

section BaseTwo

/-- A natural number $n$ is of the form $p(2)$ for a Newman polynomial $p \in \mathbb{Z}[X]$ if
and only if $n$ is odd. -/
theorem baseTwo_odd_iff (n : ℕ) :
    (∃ p : ℤ[X], p.IsNewmanPoly ∧ p.eval 2 = n) ↔ Odd n := by
  constructor
  · intro h
    rw [← Nat.not_even_iff_odd]
    intro hev
    exact not_exists_isNewmanPoly_eval_two_of_even hev h
  · exact exists_isNewmanPoly_eval_two_of_odd

/-- Every positive natural number $n$ has the form $2^k p(2)$ for some $k \in \mathbb{N}$ and
Newman polynomial $p \in \mathbb{Z}[X]$. -/
theorem baseTwo_pos_eq_two_pow_mul {n : ℕ} (hn : 0 < n) :
    ∃ k : ℕ, ∃ p : ℤ[X], p.IsNewmanPoly ∧ (n : ℤ) = 2 ^ k * p.eval 2 :=
  exists_pow_mul_isNewmanPoly_eval_two hn

/-- A natural number $n$ admits a base-$2$ quotient representation if and only if $n$ is odd. -/
theorem exists_isBaseQuotientRep_two_iff (n : ℕ) :
    (∃ p q : ℤ[X], IsBaseQuotientRep 2 (n : ℤ) p q) ↔ Odd n := by
  constructor
  · rintro ⟨p, q, h⟩
    have hmod : (n : ℤ) ≡ 1 [ZMOD 2] := h.modEq_one
    have hodd : n % 2 = 1 := by
      have hm : ((n : ℤ) % 2) = 1 % 2 := hmod
      omega
    exact Nat.odd_iff.mpr hodd
  · intro hn
    obtain ⟨p, hp, hpeval⟩ := (baseTwo_odd_iff n).mpr hn
    exact ⟨p, 1, hp, isNewmanPoly_one, by simp [hpeval]⟩

/-- No even integer admits a base-$2$ quotient representation. -/
theorem not_exists_isBaseQuotientRep_two_of_even {m : ℤ} (hm : Even m) :
    ¬ ∃ p q : ℤ[X], IsBaseQuotientRep 2 m p q := by
  rintro ⟨p, q, h⟩
  have hmod : m ≡ 1 [ZMOD 2] := h.modEq_one
  obtain ⟨k, rfl⟩ := hm
  have h0 : (k + k) % 2 = 0 := by omega
  have h1 : (k + k) % 2 = 1 % 2 := hmod
  omega

/-- Parity counterexample in base $2$: $4 \equiv 1 \pmod 3$ and $0 < 4$, yet $4$ is not of the
form $p(2)$ for any Newman polynomial $p \in \mathbb{Z}[X]$. -/
theorem errata_four_not_baseTwo_newman_eval :
    ((4 : ℤ) ≡ 1 [ZMOD 3]) ∧ (0 < (4 : ℤ)) ∧
      ¬ ∃ p : ℤ[X], p.IsNewmanPoly ∧ p.eval 2 = 4 := by
  refine ⟨by decide, by decide, ?_⟩
  exact not_exists_isNewmanPoly_eval_two_of_even_int (by decide : Even (4 : ℤ))

/-- Parity counterexample in base $2$: $4 \equiv 1 \pmod 3$ and $0 < 4$, yet $4$ admits no
base-$2$ quotient representation $p(2)/q(2)$ with Newman polynomials $p, q \in \mathbb{Z}[X]$. -/
theorem errata_four_not_baseTwo_quotient :
    ((4 : ℤ) ≡ 1 [ZMOD 3]) ∧ (0 < (4 : ℤ)) ∧
      ¬ ∃ p q : ℤ[X], IsBaseQuotientRep 2 4 p q :=
  ⟨by decide, by decide, not_exists_isBaseQuotientRep_two_of_even (by decide : Even (4 : ℤ))⟩

end BaseTwo

/-! ### Universal Example and Infinite Local Family in Arbitrary Bases -/

section Families

/-- For every integer base $b \in \mathbb{Z}$, $b^2 - b + 1 = (b^3 + 1)/(b + 1)$ is a universal
base-$b$ representation via $X^3 + 1$ and $X + 1$. -/
theorem baseUniversalRep_X_pow_three_add_one (b : ℤ) :
    IsBaseUniversalRep b (b ^ 2 - b + 1) (X ^ 3 + 1) (X + 1) := by
  have hp : (X ^ 3 + 1 : ℤ[X]).IsNewmanPoly := isNewmanPoly_X_pow_add_one (by decide : 1 ≤ 3)
  have hq : (X + 1 : ℤ[X]).IsNewmanPoly := isNewmanPoly_X_add_one
  have hfac : (X ^ 3 + 1 : ℤ[X]) = (X + 1) * (X ^ 2 - X + 1) := by ring
  simpa [eval_add, eval_sub, eval_pow, eval_X, eval_one] using
    isBaseUniversalRep_eval_of_eq_mul hp hq hfac b

/-- The sparse even-exponent geometric polynomial $\sum_{j=0}^{b} X^{2j} =
X^{2b} + \cdots + X^2 + 1 \in \mathbb{Z}[X]$. -/
noncomputable def evenPowGeomPoly (b : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range (b + 1), (X : ℤ[X]) ^ (2 * j)

/-- Unfolding equation for `Papers.arxiv_2308_07252.evenPowGeomPoly`. -/
theorem evenPowGeomPoly_def (b : ℕ) :
    evenPowGeomPoly b = ∑ j ∈ Finset.range (b + 1), (X : ℤ[X]) ^ (2 * j) := by
  unfold evenPowGeomPoly
  rfl

/-- At $b = 0$, $\mathrm{evenPowGeomPoly}(0) = 1$. -/
@[simp]
theorem evenPowGeomPoly_zero : evenPowGeomPoly 0 = 1 := by
  simp [evenPowGeomPoly_def]

/-- Recurrence relation for `Papers.arxiv_2308_07252.evenPowGeomPoly`. -/
theorem evenPowGeomPoly_succ (b : ℕ) :
    evenPowGeomPoly (b + 1) = evenPowGeomPoly b + X ^ (2 * (b + 1)) := by
  rw [evenPowGeomPoly_def, evenPowGeomPoly_def, Finset.sum_range_succ]

/-- Evaluation formula for `Papers.arxiv_2308_07252.evenPowGeomPoly`. -/
theorem eval_evenPowGeomPoly (b : ℕ) (x : ℤ) :
    (evenPowGeomPoly b).eval x = ∑ j ∈ Finset.range (b + 1), x ^ (2 * j) := by
  rw [evenPowGeomPoly_def, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval_pow, eval_X]

/-- For every $b \in \mathbb{N}$, $\mathrm{evenPowGeomPoly}(b)$ is a Newman polynomial. -/
@[simp]
theorem isNewmanPoly_evenPowGeomPoly (b : ℕ) : (evenPowGeomPoly b).IsNewmanPoly := by
  have heq : evenPowGeomPoly b = ∑ j ∈ Finset.range (b + 1), (X : ℤ[X]) ^ (j * 2) := by
    rw [evenPowGeomPoly_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.mul_comm]
  rw [heq]
  exact isNewmanPoly_geomSum b (by decide : 1 ≤ 2)

/-- Natural degree of `Papers.arxiv_2308_07252.evenPowGeomPoly`. -/
@[simp]
theorem natDegree_evenPowGeomPoly (b : ℕ) : (evenPowGeomPoly b).natDegree = 2 * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [evenPowGeomPoly_succ]
    have hne : evenPowGeomPoly b ≠ 0 := (isNewmanPoly_evenPowGeomPoly b).ne_zero
    have hdegX : (X ^ (2 * (b + 1)) : ℤ[X]).natDegree = 2 * (b + 1) := by simp
    have hlt : (evenPowGeomPoly b).natDegree < (X ^ (2 * (b + 1)) : ℤ[X]).natDegree := by
      rw [ih, hdegX]
      omega
    rw [natDegree_add_eq_right_of_natDegree_lt hlt, hdegX]

/-- Evaluating $\mathrm{evenPowGeomPoly}(b)$ at $x = -1$ yields $b + 1$. -/
@[simp]
theorem eval_evenPowGeomPoly_neg_one (b : ℕ) :
    (evenPowGeomPoly b).eval (-1) = (b : ℤ) + 1 := by
  rw [eval_evenPowGeomPoly]
  have hterm : ∀ j ∈ Finset.range (b + 1), ((-1 : ℤ) ^ (2 * j)) = 1 := by
    intro j _
    rw [pow_mul]
    norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast
  ring

/-- For every $b \in \mathbb{N}$, $(X + 1)(b) = b + 1$ divides
$\mathrm{evenPowGeomPoly}(b)(b) = \sum_{j=0}^{b} b^{2j}$ in $\mathbb{Z}$. -/
theorem X_add_one_eval_dvd_evenPowGeomPoly_eval (b : ℕ) :
    (X + 1 : ℤ[X]).eval (b : ℤ) ∣ (evenPowGeomPoly b).eval (b : ℤ) := by
  have heval_X : (X + 1 : ℤ[X]).eval (b : ℤ) = (b : ℤ) + 1 := by simp
  rw [heval_X]
  have hsq : ((b : ℤ) + 1) ∣ (b : ℤ) ^ 2 - 1 := by
    refine ⟨(b : ℤ) - 1, ?_⟩
    ring
  have hsum_dvd :
      ((b : ℤ) + 1) ∣ ∑ j ∈ Finset.range (b + 1), (((b : ℤ) ^ 2) ^ j - 1 ^ j) := by
    refine Finset.dvd_sum fun j _ ↦ ?_
    exact dvd_trans hsq (sub_dvd_pow_sub_pow ((b : ℤ) ^ 2) 1 j)
  have hdiff :
      (evenPowGeomPoly b).eval (b : ℤ) - ((b : ℤ) + 1) =
        ∑ j ∈ Finset.range (b + 1), (((b : ℤ) ^ 2) ^ j - 1 ^ j) := by
    rw [eval_evenPowGeomPoly, Finset.sum_sub_distrib]
    have hlhs :
        ∑ j ∈ Finset.range (b + 1), (b : ℤ) ^ (2 * j) =
          ∑ j ∈ Finset.range (b + 1), ((b : ℤ) ^ 2) ^ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_mul]
    have hrhs : ∑ _j ∈ Finset.range (b + 1), (1 : ℤ) ^ _j = (b : ℤ) + 1 := by
      simp
    rw [hlhs, hrhs]
  have heq :
      (evenPowGeomPoly b).eval (b : ℤ) =
        ((b : ℤ) + 1) + ∑ j ∈ Finset.range (b + 1), (((b : ℤ) ^ 2) ^ j - 1 ^ j) := by
    linarith [hdiff]
  rw [heq]
  exact dvd_add dvd_rfl hsum_dvd

/-- For every $b \in \mathbb{N}$, $X + 1$ does not divide $\mathrm{evenPowGeomPoly}(b)$ in
$\mathbb{Z}[X]$, since $-1$ is not a root of $\mathrm{evenPowGeomPoly}(b)$. -/
theorem not_X_add_one_dvd_evenPowGeomPoly (b : ℕ) :
    ¬ (X + 1 : ℤ[X]) ∣ evenPowGeomPoly b := by
  rintro ⟨t, ht⟩
  have hev := congrArg (eval (-1)) ht
  rw [eval_evenPowGeomPoly_neg_one, eval_mul] at hev
  have hx : (X + 1 : ℤ[X]).eval (-1) = 0 := by norm_num
  rw [hx, zero_mul] at hev
  omega

/-- For every $b \in \mathbb{N}$, $(b + 1) \mid \mathrm{evenPowGeomPoly}(b)(b)$ in $\mathbb{Z}$,
and setting $m = \mathrm{evenPowGeomPoly}(b)(b) / (b + 1)$ gives a local base-$b$ representation
of $m$ via $\mathrm{evenPowGeomPoly}(b)$ and $X + 1$. -/
theorem isBaseLocalRep_evenPowGeomPoly (b : ℕ) :
    ((b : ℤ) + 1) ∣ (evenPowGeomPoly b).eval (b : ℤ) ∧
      IsBaseLocalRep (b : ℤ) ((evenPowGeomPoly b).eval (b : ℤ) / ((b : ℤ) + 1))
        (evenPowGeomPoly b) (X + 1) := by
  have hdvd : ((b : ℤ) + 1) ∣ (evenPowGeomPoly b).eval (b : ℤ) := by
    simpa using X_add_one_eval_dvd_evenPowGeomPoly_eval b
  refine ⟨hdvd, ?_⟩
  rw [isBaseLocalRep_iff]
  refine ⟨isNewmanPoly_evenPowGeomPoly b, isNewmanPoly_X_add_one, ?_,
    not_X_add_one_dvd_evenPowGeomPoly b⟩
  have hx : (X + 1 : ℤ[X]).eval (b : ℤ) = (b : ℤ) + 1 := by simp
  rw [hx]
  exact Int.ediv_mul_cancel hdvd

/-- For every $b \in \mathbb{N}$, there exists a positive integer $m$ admitting a local base-$b$
quotient representation. -/
theorem exists_isBaseLocalRep (b : ℕ) :
    ∃ m : ℤ, ∃ p q : ℤ[X], 0 < m ∧ IsBaseLocalRep (b : ℤ) m p q := by
  obtain ⟨_, hloc⟩ := isBaseLocalRep_evenPowGeomPoly b
  exact ⟨_, evenPowGeomPoly b, X + 1, hloc.isBaseQuotientRep.pos (by positivity), hloc⟩

/-- Evaluation of $\mathrm{evenPowGeomPoly}(3)$ at $3$: $3^6 + 3^4 + 3^2 + 1 = 820$. -/
theorem eval_evenPowGeomPoly_three : (evenPowGeomPoly 3).eval 3 = 820 := by
  rw [eval_evenPowGeomPoly]
  norm_num [Finset.sum_range_succ]

/-- Specialization at $b = 3$: $205 = 820 / 4 = \frac{3^6 + 3^4 + 3^2 + 1}{3 + 1}$ admits a local
base-$3$ representation via $\mathrm{evenPowGeomPoly}(3)$ and $X + 1$. -/
theorem local_205_of_evenPowGeomPoly_three :
    IsBaseLocalRep 3 205 (evenPowGeomPoly 3) (X + 1) := by
  have hloc := (isBaseLocalRep_evenPowGeomPoly 3).2
  have hev : (evenPowGeomPoly 3).eval ((3 : ℕ) : ℤ) = 820 := eval_evenPowGeomPoly_three
  have hdiv : (820 : ℤ) / (((3 : ℕ) : ℤ) + 1) = 205 := by norm_num
  rw [hev, hdiv] at hloc
  exact hloc

end Families

end Papers.arxiv_2308_07252
