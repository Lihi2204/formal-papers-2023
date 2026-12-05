module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shikui Shang, "Value sets of
   non-permutation polynomials over the residue class rings of integers", arXiv:2310.20226,
   https://arxiv.org/abs/2310.20226. Original paper copyright (c) 2023 Shikui Shang, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.PermutationPolynomial

/-!
# Value Sets of Polynomials over Residue Class Rings

This module formalizes the foundational definitions and basic cardinality properties of polynomial
value sets over semirings and integer residue class rings $\mathbb{Z}/m\mathbb{Z}$, together with
the extremal value-set size `ZMod.maxNonPermValueSetCard` of non-permutation polynomials and its
exact evaluation at primes.

## Main declarations

- `Polynomial.valueSet`, `Polynomial.valueSet_def`, `Polynomial.mem_valueSet_iff`,
  `Polynomial.valueSet_eq_univ_iff_surjective`, `Polynomial.isPermutation_iff_valueSet_eq_univ`:
  value set $V(f) = \mathrm{Im}(x \mapsto f(x))$ over a semiring and its characterization of
  surjectivity and permutation polynomials on finite carriers.
- `Polynomial.valueSetMod`, `Polynomial.valueSetMod_def`, `Polynomial.mem_valueSetMod_iff`,
  `Polynomial.coe_valueSetMod_eq_valueSet`, `Polynomial.valueSetMod_eq_of_map_eq`,
  `Polynomial.eval_map_intCastRingHom`: finite value set
  $V(f \bmod m) \subseteq \mathbb{Z}/m\mathbb{Z}$ of an integral polynomial $f \in \mathbb{Z}[X]$
  and modular evaluation compatibility.
- `Polynomial.valueSetCard`, `Polynomial.valueSetCard_def`,
  `Polynomial.valueSetCard_eq_card_valueSetMod`, `Polynomial.valueSetCard_le`,
  `Polynomial.valueSetCard_pos`, `Polynomial.isPermutation_map_zmod_iff_valueSetCard_eq`,
  `Polynomial.valueSetCard_lt_of_not_isPermutation`, `Polynomial.valueSetCard_eq_of_map_eq`:
  cardinality $N(f, m) = \# V(f \bmod m)$ and permutation/non-permutation cardinality bounds.
- `ZMod.maxNonPermValueSetCard`, `ZMod.maxNonPermValueSetCard_def`,
  `ZMod.nonPermValueSetCards_nonempty`, `ZMod.nonPermValueSetCards_bddAbove`,
  `ZMod.maxNonPermValueSetCard_mem`, `ZMod.valueSetCard_le_maxNonPermValueSetCard`,
  `ZMod.le_maxNonPermValueSetCard`, `ZMod.maxNonPermValueSetCard_le_of_forall`,
  `ZMod.maxNonPermValueSetCard_lt`: the maximum value-set cardinality $M(m)$ among non-permutation
  polynomials modulo $m$.
- `ZMod.exists_poly_map_eval_eq`, `ZMod.maxNonPermValueSetCard_prime`: realization of arbitrary
  self-maps of $\mathbb{Z}/p\mathbb{Z}$ by integral polynomials and exact formula $M(p) = p - 1$
  for every prime $p$.

## Source correspondence

Covers Section 1 (`lines 51–86`) and the $r = 1$ case of `\label{thm:1.1}` (`lines 79–81`, proof
on `lines 278–279`) of `main.tex`:
- Value sets over a ring (`lines 53–56`): `Polynomial.valueSet`,
  `Polynomial.valueSet_eq_univ_iff_surjective`, `Polynomial.isPermutation_iff_valueSet_eq_univ`.
- Modular value sets $V(f \bmod m)$ and sizes $N(f, m)$ (`lines 68–73`): `Polynomial.valueSetMod`,
  `Polynomial.valueSetCard`, `Polynomial.isPermutation_map_zmod_iff_valueSetCard_eq`,
  `Polynomial.valueSetCard_lt_of_not_isPermutation`.
- Maximal non-permutation value-set size $M(m)$ (`lines 73–76`): `ZMod.maxNonPermValueSetCard`,
  `ZMod.maxNonPermValueSetCard_mem`, `ZMod.maxNonPermValueSetCard_lt`.
- Prime case $M(p) = p - 1$ of `\label{thm:1.1}` (`lines 79–81`, `lines 278–279`):
  `ZMod.exists_poly_map_eval_eq`, `ZMod.maxNonPermValueSetCard_prime`.
-/

@[expose] public section

open _root_.Polynomial

namespace Papers.arxiv_2310_20226

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R]

/-- The value set $V(f) \subseteq R$ of a polynomial $f \in R[X]$, defined as the image of its
evaluation map $x \mapsto f(x)$. -/
def valueSet (f : R[X]) : Set R :=
  Set.range fun x : R ↦ f.eval x

/-- Definitional unfolding of `Polynomial.valueSet`. -/
theorem valueSet_def (f : R[X]) : valueSet f = Set.range (fun x : R ↦ f.eval x) :=
  rfl

/-- Membership characterization for `Polynomial.valueSet`. -/
@[simp, grind =]
theorem mem_valueSet_iff {f : R[X]} {y : R} : y ∈ valueSet f ↔ ∃ x : R, f.eval x = y :=
  Iff.rfl

/-- A polynomial $f \in R[X]$ induces a surjective evaluation map on $R$ if and only if its value
set equals `Set.univ`. -/
theorem valueSet_eq_univ_iff_surjective {f : R[X]} :
    valueSet f = Set.univ ↔ Function.Surjective (fun x : R ↦ f.eval x) := by
  rw [valueSet_def, Set.range_eq_univ]

/-- Over a finite semiring $R$, a polynomial $f \in R[X]$ is a permutation polynomial if and only
if its value set equals `Set.univ`. -/
theorem isPermutation_iff_valueSet_eq_univ [Finite R] {f : R[X]} :
    f.IsPermutation ↔ valueSet f = Set.univ :=
  isPermutation_iff_surjective.trans valueSet_eq_univ_iff_surjective.symm

end Semiring

section ZMod

/-- The finite value set $V(f \bmod m)$ of an integral polynomial $f \in \mathbb{Z}[X]$ reduced
modulo a positive natural number $m$. -/
noncomputable def valueSetMod (f : ℤ[X]) (m : ℕ) [NeZero m] : Finset (ZMod m) :=
  Finset.univ.image fun x : ZMod m ↦ (f.map (Int.castRingHom (ZMod m))).eval x

/-- Definitional unfolding of `Polynomial.valueSetMod`. -/
theorem valueSetMod_def (f : ℤ[X]) (m : ℕ) [NeZero m] :
    valueSetMod f m =
      Finset.univ.image (fun x : ZMod m ↦ (f.map (Int.castRingHom (ZMod m))).eval x) :=
  rfl

/-- Membership characterization for `Polynomial.valueSetMod`. -/
@[simp, grind =]
theorem mem_valueSetMod_iff {f : ℤ[X]} {m : ℕ} [NeZero m] {y : ZMod m} :
    y ∈ valueSetMod f m ↔ ∃ x : ZMod m, (f.map (Int.castRingHom (ZMod m))).eval x = y := by
  simp [valueSetMod_def]

/-- Coercing `f.valueSetMod m` to `Set (ZMod m)` recovers the value set of the reduced polynomial
$f \bmod m \in (\mathbb{Z}/m\mathbb{Z})[X]$. -/
theorem coe_valueSetMod_eq_valueSet (f : ℤ[X]) (m : ℕ) [NeZero m] :
    ((valueSetMod f m : Finset (ZMod m)) : Set (ZMod m)) =
      valueSet (f.map (Int.castRingHom (ZMod m))) := by
  ext y
  simp

/-- Two integral polynomials with the same reduction modulo $m$ have equal modular value sets. -/
theorem valueSetMod_eq_of_map_eq {f g : ℤ[X]} {m : ℕ} [NeZero m]
    (h : f.map (Int.castRingHom (ZMod m)) = g.map (Int.castRingHom (ZMod m))) :
    valueSetMod f m = valueSetMod g m := by
  simp [valueSetMod_def, h]

/-- Evaluating the reduction of $f \in \mathbb{Z}[X]$ modulo $m$ at the residue class of $k$
equals the residue class of $f(k)$. -/
theorem eval_map_intCastRingHom (f : ℤ[X]) (m : ℕ) (k : ℤ) :
    (f.map (Int.castRingHom (ZMod m))).eval (k : ZMod m) = ((f.eval k : ℤ) : ZMod m) :=
  eval_map_apply (Int.castRingHom (ZMod m)) k

/-- The cardinality $N(f, m)$ of the value set of $f \bmod m$ on $\mathbb{Z}/m\mathbb{Z}$. -/
noncomputable def valueSetCard (f : ℤ[X]) (m : ℕ) : ℕ :=
  Nat.card (valueSet (f.map (Int.castRingHom (ZMod m))))

/-- Definitional unfolding of `Polynomial.valueSetCard`. -/
theorem valueSetCard_def (f : ℤ[X]) (m : ℕ) :
    valueSetCard f m = Nat.card (valueSet (f.map (Int.castRingHom (ZMod m)))) :=
  rfl

/-- For positive $m$, `f.valueSetCard m` equals the cardinality of the finset
`f.valueSetMod m`. -/
theorem valueSetCard_eq_card_valueSetMod (f : ℤ[X]) (m : ℕ) [NeZero m] :
    valueSetCard f m = (valueSetMod f m).card := by
  rw [valueSetCard_def, ← coe_valueSetMod_eq_valueSet, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- For positive $m$, the value-set cardinality of $f \bmod m$ is at most $m$. -/
theorem valueSetCard_le (f : ℤ[X]) (m : ℕ) [NeZero m] : valueSetCard f m ≤ m := by
  rw [valueSetCard_eq_card_valueSetMod]
  exact (Finset.card_le_univ _).trans_eq (ZMod.card m)

/-- For positive $m$, every polynomial $f \in \mathbb{Z}[X]$ has a nonempty value set modulo $m$,
so `0 < f.valueSetCard m`. -/
theorem valueSetCard_pos (f : ℤ[X]) (m : ℕ) [NeZero m] : 0 < valueSetCard f m := by
  rw [valueSetCard_eq_card_valueSetMod, Finset.card_pos]
  exact ⟨_, mem_valueSetMod_iff.mpr ⟨0, rfl⟩⟩

/-- For positive $m$, $f \bmod m$ is a permutation polynomial on $\mathbb{Z}/m\mathbb{Z}$ if and
only if `f.valueSetCard m = m`. -/
theorem isPermutation_map_zmod_iff_valueSetCard_eq (f : ℤ[X]) (m : ℕ) [NeZero m] :
    (f.map (Int.castRingHom (ZMod m))).IsPermutation ↔ valueSetCard f m = m := by
  rw [isPermutation_iff_valueSet_eq_univ, ← coe_valueSetMod_eq_valueSet, Finset.coe_eq_univ,
    ← Finset.card_eq_iff_eq_univ, ZMod.card m, valueSetCard_eq_card_valueSetMod]

/-- If $f \bmod m$ ($m > 0$) is not a permutation polynomial on $\mathbb{Z}/m\mathbb{Z}$, then its
value-set cardinality is strictly less than $m$. -/
theorem valueSetCard_lt_of_not_isPermutation {f : ℤ[X]} {m : ℕ} [NeZero m]
    (hf : ¬ (f.map (Int.castRingHom (ZMod m))).IsPermutation) : valueSetCard f m < m :=
  lt_of_le_of_ne (valueSetCard_le f m) (mt (isPermutation_map_zmod_iff_valueSetCard_eq f m).mpr hf)

/-- Two integral polynomials with the same reduction modulo $m$ have the same value-set
cardinality modulo $m$. -/
theorem valueSetCard_eq_of_map_eq {f g : ℤ[X]} {m : ℕ}
    (h : f.map (Int.castRingHom (ZMod m)) = g.map (Int.castRingHom (ZMod m))) :
    valueSetCard f m = valueSetCard g m := by
  simp [valueSetCard_def, h]

end ZMod

end Polynomial

namespace ZMod

/-- The maximum cardinality $M(m)$ of the value set of a non-permutation integral polynomial
modulo $m$. -/
noncomputable def maxNonPermValueSetCard (m : ℕ) : ℕ :=
  sSup { k : ℕ | ∃ f : ℤ[X],
    ¬ (f.map (Int.castRingHom (ZMod m))).IsPermutation ∧ Polynomial.valueSetCard f m = k }

/-- Definitional unfolding of `ZMod.maxNonPermValueSetCard`. -/
theorem maxNonPermValueSetCard_def (m : ℕ) :
    maxNonPermValueSetCard m =
      sSup { k : ℕ | ∃ f : ℤ[X],
        ¬ (f.map (Int.castRingHom (ZMod m))).IsPermutation ∧ Polynomial.valueSetCard f m = k } :=
  rfl

/-- For every modulus $m \ge 2$, there exists a non-permutation polynomial modulo $m$, so the set
of non-permutation value-set cardinalities is nonempty. -/
theorem nonPermValueSetCards_nonempty {m : ℕ} (hm : 2 ≤ m) :
    { k : ℕ | ∃ f : ℤ[X],
      ¬ (f.map (Int.castRingHom (ZMod m))).IsPermutation ∧
        Polynomial.valueSetCard f m = k }.Nonempty := by
  have h1 : Fact (1 < m) := ⟨hm⟩
  refine ⟨Polynomial.valueSetCard (0 : ℤ[X]) m, 0, ?_, rfl⟩
  simpa using Polynomial.not_isPermutation_C (0 : ZMod m)

/-- For every positive modulus $m$, the set of non-permutation value-set cardinalities modulo $m$
is bounded above by $m$. -/
theorem nonPermValueSetCards_bddAbove {m : ℕ} [NeZero m] :
    BddAbove { k : ℕ | ∃ f : ℤ[X],
      ¬ (f.map (Int.castRingHom (ZMod m))).IsPermutation ∧ Polynomial.valueSetCard f m = k } :=
  ⟨m, fun _ ⟨f, _, hk⟩ ↦ hk ▸ Polynomial.valueSetCard_le f m⟩

/-- For every modulus $m \ge 2$, the supremum `ZMod.maxNonPermValueSetCard m` is attained by some
non-permutation polynomial $f \in \mathbb{Z}[X]$ modulo $m$. -/
theorem maxNonPermValueSetCard_mem {m : ℕ} (hm : 2 ≤ m) :
    ∃ f : ℤ[X], ¬ (f.map (Int.castRingHom (ZMod m))).IsPermutation ∧
      Polynomial.valueSetCard f m = maxNonPermValueSetCard m := by
  have hm0 : NeZero m := ⟨by omega⟩
  rw [maxNonPermValueSetCard_def]
  exact Nat.sSup_mem (nonPermValueSetCards_nonempty hm) nonPermValueSetCards_bddAbove

/-- Every non-permutation polynomial modulo a positive integer $m$ has value-set cardinality at
most `ZMod.maxNonPermValueSetCard m`. -/
theorem valueSetCard_le_maxNonPermValueSetCard {m : ℕ} [NeZero m] {f : ℤ[X]}
    (hf : ¬ (f.map (Int.castRingHom (ZMod m))).IsPermutation) :
    Polynomial.valueSetCard f m ≤ maxNonPermValueSetCard m := by
  rw [maxNonPermValueSetCard_def]
  exact le_csSup nonPermValueSetCards_bddAbove ⟨f, hf, rfl⟩

/-- Any lower bound `k ≤ f.valueSetCard m` from a non-permutation polynomial $f$ modulo $m > 0$
yields `k ≤ ZMod.maxNonPermValueSetCard m`. -/
theorem le_maxNonPermValueSetCard {m : ℕ} [NeZero m] {f : ℤ[X]}
    (hf : ¬ (f.map (Int.castRingHom (ZMod m))).IsPermutation)
    {k : ℕ} (hk : k ≤ Polynomial.valueSetCard f m) :
    k ≤ maxNonPermValueSetCard m :=
  hk.trans (valueSetCard_le_maxNonPermValueSetCard hf)

/-- If every non-permutation polynomial modulo $m \ge 2$ has value-set cardinality at most $B$,
then `ZMod.maxNonPermValueSetCard m ≤ B`. -/
theorem maxNonPermValueSetCard_le_of_forall {m : ℕ} (hm : 2 ≤ m) {B : ℕ}
    (hB : ∀ f : ℤ[X], ¬ (f.map (Int.castRingHom (ZMod m))).IsPermutation →
      Polynomial.valueSetCard f m ≤ B) :
    maxNonPermValueSetCard m ≤ B := by
  rw [maxNonPermValueSetCard_def]
  exact csSup_le (nonPermValueSetCards_nonempty hm) fun _ ⟨f, hf, hk⟩ ↦ hk ▸ hB f hf

/-- For every modulus $m \ge 2$, `ZMod.maxNonPermValueSetCard m < m`. -/
theorem maxNonPermValueSetCard_lt {m : ℕ} (hm : 2 ≤ m) : maxNonPermValueSetCard m < m := by
  have hm0 : NeZero m := ⟨by omega⟩
  obtain ⟨f, hf, hcard⟩ := maxNonPermValueSetCard_mem hm
  rw [← hcard]
  exact Polynomial.valueSetCard_lt_of_not_isPermutation hf

/-- Every function $\mathbb{Z}/p\mathbb{Z} \to \mathbb{Z}/p\mathbb{Z}$ for a prime $p$ is
represented by the reduction modulo $p$ of an integral polynomial $f \in \mathbb{Z}[X]$. -/
theorem exists_poly_map_eval_eq {p : ℕ} [Fact p.Prime] (g : ZMod p → ZMod p) :
    ∃ f : ℤ[X], ∀ x : ZMod p, (f.map (Int.castRingHom (ZMod p))).eval x = g x := by
  obtain ⟨h, hh⟩ := Ideal.Quotient.mk_surjective
    ((FiniteField.quotientXPowCardSubXAlgEquiv (ZMod p)).symm g)
  obtain ⟨f, hf⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective h
  refine ⟨f, fun x ↦ ?_⟩
  rw [hf, ← FiniteField.quotientXPowCardSubXAlgEquiv_apply_mk h x, hh, AlgEquiv.apply_symm_apply]

/-- For every prime $p$, the maximum value-set cardinality of a non-permutation polynomial modulo
$p$ equals $p - 1$. -/
theorem maxNonPermValueSetCard_prime {p : ℕ} (hp : p.Prime) :
    maxNonPermValueSetCard p = p - 1 := by
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have hp0 : NeZero p := ⟨hp.ne_zero⟩
  have hlt : maxNonPermValueSetCard p < p := maxNonPermValueSetCard_lt hp.two_le
  let g : ZMod p → ZMod p := fun x ↦ if x = 0 then 1 else x
  obtain ⟨f, hf_eval⟩ := exists_poly_map_eval_eq g
  have hval : Polynomial.valueSetMod f p = Finset.univ.erase (0 : ZMod p) := by
    ext y
    simp only [Polynomial.mem_valueSetMod_iff, hf_eval, Finset.mem_erase, Finset.mem_univ,
      and_true]
    refine ⟨?_, fun hy0 ↦ ⟨y, ite_eq_right hy0⟩⟩
    rintro ⟨x, rfl⟩
    by_cases hx : x = 0 <;> simp [g, hx]
  have hcard : Polynomial.valueSetCard f p = p - 1 := by
    rw [Polynomial.valueSetCard_eq_card_valueSetMod, hval, Finset.card_erase_of_mem
      (Finset.mem_univ 0), Finset.card_univ, ZMod.card p]
  have hf_not : ¬ (f.map (Int.castRingHom (ZMod p))).IsPermutation := by
    rw [Polynomial.isPermutation_map_zmod_iff_valueSetCard_eq f p, hcard]
    have hpos : 0 < p := hp.pos
    omega
  have hle : p - 1 ≤ maxNonPermValueSetCard p :=
    le_maxNonPermValueSetCard hf_not hcard.ge
  omega

end ZMod

end Papers.arxiv_2310_20226
