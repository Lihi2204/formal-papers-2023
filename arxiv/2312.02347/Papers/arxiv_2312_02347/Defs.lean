module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Cui, Peter Danchev, Yuedi Zeng, "Some
   New Results on Pseudo n-Strong Drazin Inverses in Rings", arXiv:2312.02347,
   https://arxiv.org/abs/2312.02347, DOI: https://doi.org/10.1142/s0219498826502725. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Artinian.PeriodicRing
public import PaperLib.RingTheory.GeneralizedInverse.PseudoDrazin
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Algebra.Star.StarRingHom
public import Mathlib.RingTheory.LocalRing.Defs

/-!
# Core Definitions and API for Pseudo $n$-Strong Drazin Inverses

This module provides the foundational definitions and equational/functorial API for Jian Cui,
Peter Danchev, and Yuedi Zeng's *Some New Results on Pseudo $n$-Strong Drazin Inverses in
Rings* (`arXiv:2312.02347v1`, *J. Algebra Appl.*, 2025), strictly inside
`namespace Papers.arxiv_2312_02347` and proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_02347.IsPnsDrazinInverseOf`, `IsPnsDrazinInvertible`, `pnsDrazinInverse`,
  `pnsSpectralIdem`: elementwise $pns$-Drazin inverse predicate, invertibility, chosen unique
  inverse, and spectral idempotent $a^\Pi = a a^{\textcircled{D}}$, together with opposite-ring and
  `RingEquiv` transport and reductions to `Ring.IsPseudoDrazinInverseOf`,
  `Ring.sqrtJacobson`, and `IsIdempotentElem`.
* `Papers.arxiv_2312_02347.IsStarPnsDrazinInverseOf`, `IsStarPnsDrazinInvertible`,
  `starPnsDrazinInverse`: involutive $pns$-$*$-Drazin inverse predicate, invertibility, and chosen
  unique inverse $a^\diamond$, together with the Remark 3.2 equivalence
  `isStarPnsDrazinInvertible_iff_isPnsDrazinInvertible_and_star_pnsSpectralIdem` and opposite-ring
  and `StarRingEquiv` transport.
* `Papers.arxiv_2312_02347.IsPseudoPiPolarRing`, `IsSpecialLocalRing`,
  `PseudoPiPolarPiUUConjecture`: pseudo $\pi$-polar rings, special local rings, and the open
  pseudo $\pi$-polar $\pi$-UU conjecture.

## Source correspondence

* `main.tex` (`arXiv:2312.02347v1`):
  - Section 1 (lines 212–219) and Section 2 notation (lines 292–295): `IsPnsDrazinInverseOf`,
    `IsPnsDrazinInvertible`, `pnsDrazinInverse`, `pnsSpectralIdem`, and spectral-idempotent API.
  - Section 3 Definition 3.1 (lines 620–628) and Remark 3.2 (lines 636–643):
    `IsStarPnsDrazinInverseOf`,
    `IsStarPnsDrazinInvertible`, `starPnsDrazinInverse`, and
    `isStarPnsDrazinInvertible_iff_isPnsDrazinInvertible_and_star_pnsSpectralIdem`.
  - Section 4 definitions (lines 999–1001, 1053–1054, 1072–1073): `IsPseudoPiPolarRing`,
    `IsSpecialLocalRing`, `PseudoPiPolarPiUUConjecture`.
-/

public section

namespace Papers.arxiv_2312_02347

/-! ### Bicommutant and Idempotent Helpers -/

section Helpers

private lemma self_mem_bicommutant {R : Type*} [Mul R] (a : R) :
    a ∈ Set.centralizer (Set.centralizer ({a} : Set R)) :=
  Set.subset_centralizer_centralizer (Set.mem_singleton a)

/-- Every natural-number power $a^k$ belongs to the double commutant $\mathrm{comm}^2(a)$. -/
theorem pow_mem_bicommutant {R : Type*} [Monoid R] (a : R) (k : ℕ) :
    a ^ k ∈ Set.centralizer (Set.centralizer ({a} : Set R)) := by
  induction k with
  | zero => rw [pow_zero]; exact Set.one_mem_centralizer
  | succ k ih => rw [pow_succ]; exact Set.mul_mem_centralizer ih (self_mem_bicommutant a)

/-- The double commutant $\mathrm{comm}^2(a)$ is closed under subtraction. -/
theorem sub_mem_bicommutant {R : Type*} [Ring R] {a x y : R}
    (hx : x ∈ Set.centralizer (Set.centralizer ({a} : Set R)))
    (hy : y ∈ Set.centralizer (Set.centralizer ({a} : Set R))) :
    x - y ∈ Set.centralizer (Set.centralizer ({a} : Set R)) := by
  rw [sub_eq_add_neg]
  exact Set.add_mem_centralizer hx (Set.neg_mem_centralizer hy)

/-- If $u \in R^\times$ commutes with $x$, then `Ring.inverse u` also commutes with $x$. -/
theorem commute_ringInverse_of_isUnit {R : Type*} [MonoidWithZero R] {u x : R} (hu : IsUnit u)
    (hc : Commute u x) : Commute (Ring.inverse u) x := by
  obtain ⟨v, rfl⟩ := hu
  rw [Ring.inverse_unit]
  exact hc.units_inv_left

/-- For an idempotent $e \in R$ and $1 \le n$, $e^n = e$. -/
theorem isIdempotentElem_pow_of_one_le {R : Type*} [Monoid R] {e : R} (he : IsIdempotentElem e)
    {n : ℕ} (hn : 1 ≤ n) : e ^ n = e := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  exact he.pow_succ_eq m

/-- If $p^2 = p$ and $a$ commutes with $p$, then $(a + p)^k (1 - p) = a^k (1 - p)$ for $1 \le k$. -/
theorem add_pow_mul_one_sub_idem {R : Type*} [Ring R] {a p : R} (hp : IsIdempotentElem p)
    (hap : Commute a p) {k : ℕ} (hk : 1 ≤ k) : (a + p) ^ k * (1 - p) = a ^ k * (1 - p) := by
  have ha1p : Commute a (1 - p) := (Commute.one_right a).sub_right hap
  have hup1p : Commute (a + p) (1 - p) :=
    ha1p.add_left ((Commute.one_right p).sub_right (Commute.refl p))
  have hue : (a + p) * (1 - p) = a * (1 - p) := by rw [add_mul, hp.mul_one_sub_self, add_zero]
  calc (a + p) ^ k * (1 - p)
    _ = ((a + p) * (1 - p)) ^ k := by
        rw [hup1p.mul_pow, isIdempotentElem_pow_of_one_le hp.one_sub hk]
    _ = (a * (1 - p)) ^ k := by rw [hue]
    _ = a ^ k * (1 - p) := by
        rw [ha1p.mul_pow, isIdempotentElem_pow_of_one_le hp.one_sub hk]

/-- If $e$ is idempotent, $x$ commutes with $e$, and $y$ commutes with $1 - e$, then $x e$ and
$y (1 - e)$ commute (having zero product in both orders). -/
theorem commute_mul_idem_mul_one_sub {R : Type*} [Ring R] {x y e : R} (he : IsIdempotentElem e)
    (hxe : Commute x e) (hy1e : Commute y (1 - e)) : Commute (x * e) (y * (1 - e)) := by
  change x * e * (y * (1 - e)) = y * (1 - e) * (x * e)
  have h1 : x * e * (y * (1 - e)) = 0 := by
    rw [hy1e.eq, mul_assoc x e, ← mul_assoc e (1 - e), he.mul_one_sub_self, zero_mul, mul_zero]
  have h2 : y * (1 - e) * (x * e) = 0 := by
    rw [hxe.eq, mul_assoc y (1 - e), ← mul_assoc (1 - e) e, he.one_sub_mul_self, zero_mul,
      mul_zero]
  rw [h1, h2]

end Helpers

/-! ### Pseudo $n$-Strong Drazin Inverses and Spectral Idempotents -/

section PnsDrazinDefs
variable {R : Type*} [Ring R]

/-- An element $x \in R$ is a *pseudo $n$-strong Drazin inverse* ($pns$-Drazin inverse) of $a \in R$
if $x \in \mathrm{comm}^2(a)$, $x a x = x$, and $a^n - a x \in \sqrt{J(R)}$. -/
def IsPnsDrazinInverseOf (n : ℕ) (a x : R) : Prop :=
  x ∈ Set.centralizer (Set.centralizer ({a} : Set R)) ∧
    x * a * x = x ∧ a ^ n - a * x ∈ Ring.sqrtJacobson R

/-- Definitional unfolding of `IsPnsDrazinInverseOf`. -/
theorem isPnsDrazinInverseOf_def (n : ℕ) (a x : R) :
    IsPnsDrazinInverseOf n a x =
      (x ∈ Set.centralizer (Set.centralizer ({a} : Set R)) ∧
        x * a * x = x ∧ a ^ n - a * x ∈ Ring.sqrtJacobson R) := by
  rfl

/-- Characterization of `IsPnsDrazinInverseOf`. -/
@[grind =] theorem isPnsDrazinInverseOf_iff {n : ℕ} {a x : R} :
    IsPnsDrazinInverseOf n a x ↔
      x ∈ Set.centralizer (Set.centralizer ({a} : Set R)) ∧
        x * a * x = x ∧ a ^ n - a * x ∈ Ring.sqrtJacobson R := by
  rfl

/-- Any $pns$-Drazin inverse $x$ of $a$ lies in the double commutant $\mathrm{comm}^2(a)$. -/
theorem IsPnsDrazinInverseOf.mem_bicommutant {n : ℕ} {a x : R} (h : IsPnsDrazinInverseOf n a x) :
    x ∈ Set.centralizer (Set.centralizer ({a} : Set R)) :=
  h.1

/-- Any $pns$-Drazin inverse $x$ of $a$ commutes with $a$. -/
theorem IsPnsDrazinInverseOf.commute {n : ℕ} {a x : R} (h : IsPnsDrazinInverseOf n a x) :
    Commute a x :=
  Ring.commute_of_mem_bicommutant h.1

/-- Any $pns$-Drazin inverse $x$ of $a$ satisfies $x a x = x$. -/
theorem IsPnsDrazinInverseOf.mul_self {n : ℕ} {a x : R} (h : IsPnsDrazinInverseOf n a x) :
    x * a * x = x :=
  h.2.1

/-- Any $pns$-Drazin inverse $x$ of $a$ satisfies $a^n - a x \in \sqrt{J(R)}$. -/
theorem IsPnsDrazinInverseOf.pow_sub_mul_mem_sqrtJacobson {n : ℕ} {a x : R}
    (h : IsPnsDrazinInverseOf n a x) : a ^ n - a * x ∈ Ring.sqrtJacobson R :=
  h.2.2

/-- An element $a \in R$ is *pseudo $n$-strong Drazin invertible* ($pns$-Drazin invertible) if it
admits a pseudo $n$-strong Drazin inverse in $R$. -/
def IsPnsDrazinInvertible (n : ℕ) (a : R) : Prop :=
  ∃ x : R, IsPnsDrazinInverseOf n a x

/-- Definitional unfolding of `IsPnsDrazinInvertible`. -/
theorem isPnsDrazinInvertible_def (n : ℕ) (a : R) :
    IsPnsDrazinInvertible n a = (∃ x : R, IsPnsDrazinInverseOf n a x) := by
  rfl

/-- Characterization of `IsPnsDrazinInvertible`. -/
@[grind =] theorem isPnsDrazinInvertible_iff {n : ℕ} {a : R} :
    IsPnsDrazinInvertible n a ↔ ∃ x : R, IsPnsDrazinInverseOf n a x := by
  rfl

/-- Every pseudo $n$-strong Drazin inverse of $a \in R$ is a pseudo Drazin inverse of $a$. -/
theorem IsPnsDrazinInverseOf.isPseudoDrazinInverseOf {n : ℕ} {a x : R}
    (h : IsPnsDrazinInverseOf n a x) : Ring.IsPseudoDrazinInverseOf a x := by
  refine Ring.isPseudoDrazinInverseOf_iff.mpr ⟨h.1, h.2.1, ?_⟩
  have he : IsIdempotentElem (a * x) := isIdempotentElem_mul_of_mul_self h.2.1
  rw [show a - a ^ 2 * x = a * (1 - a * x) by rw [mul_sub, mul_one, sq, mul_assoc]]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [he.one_sub.eq_zero_of_mem_sqrtJacobson (by simpa using h.2.2), mul_zero]
    exact Ring.zero_mem_sqrtJacobson
  · have hc_ae : Commute a (1 - a * x) :=
      (Commute.one_right a).sub_right ((Commute.refl a).mul_right h.commute)
    have hc_sub : Commute (a ^ n - a * x) (1 - a * x) :=
      (hc_ae.pow_left n).sub_left ((Commute.one_right _).sub_right (Commute.refl _))
    have hpow : (a * (1 - a * x)) ^ n = (a ^ n - a * x) * (1 - a * x) := by
      rw [hc_ae.mul_pow, isIdempotentElem_pow_of_one_le he.one_sub hn, sub_mul,
        he.mul_one_sub_self, sub_zero]
    exact (Ring.mem_sqrtJacobson_pow_iff hn).mpr
      (hpow ▸ hc_sub.mul_mem_sqrtJacobson_left h.2.2)

/-- Every $pns$-Drazin invertible element of $R$ is pseudo Drazin invertible. -/
theorem IsPnsDrazinInvertible.isPseudoDrazinInvertible {n : ℕ} {a : R}
    (ha : IsPnsDrazinInvertible n a) : Ring.IsPseudoDrazinInvertible a :=
  let ⟨x, hx⟩ := ha; Ring.isPseudoDrazinInvertible_iff.mpr ⟨x, hx.isPseudoDrazinInverseOf⟩

/-- **Uniqueness of the pseudo $n$-strong Drazin inverse**: any two $pns$-Drazin inverses of
$a \in R$ are equal. -/
theorem IsPnsDrazinInverseOf.unique {n : ℕ} {a x y : R} (hx : IsPnsDrazinInverseOf n a x)
    (hy : IsPnsDrazinInverseOf n a y) : x = y :=
  hx.isPseudoDrazinInverseOf.unique hy.isPseudoDrazinInverseOf

/-- The canonical *pseudo $n$-strong Drazin inverse* $a^{\textcircled{D}}$ of $a \in R$: the
unique $pns$-Drazin inverse when $a$ is $pns$-Drazin invertible, and $0$ otherwise. -/
noncomputable def pnsDrazinInverse (n : ℕ) (a : R) : R := by
  classical exact if h : IsPnsDrazinInvertible n a then
    Classical.choose (isPnsDrazinInvertible_iff.mp h) else 0

/-- Definitional unfolding of `pnsDrazinInverse`. -/
theorem pnsDrazinInverse_def (n : ℕ) (a : R) :
    pnsDrazinInverse n a =
      (by classical exact if h : IsPnsDrazinInvertible n a then
        Classical.choose (isPnsDrazinInvertible_iff.mp h) else 0) := by
  rfl

/-- When $a \in R$ is $pns$-Drazin invertible, `pnsDrazinInverse n a` is a $pns$-Drazin inverse of
$a$. -/
theorem IsPnsDrazinInvertible.isPnsDrazinInverseOf_pnsDrazinInverse {n : ℕ} {a : R}
    (ha : IsPnsDrazinInvertible n a) : IsPnsDrazinInverseOf n a (pnsDrazinInverse n a) := by
  classical
  simp only [pnsDrazinInverse_def, ha, ↓reduceDIte]
  exact Classical.choose_spec (isPnsDrazinInvertible_iff.mp ha)

/-- Any $pns$-Drazin inverse $x$ of $a \in R$ equals `pnsDrazinInverse n a`. -/
theorem IsPnsDrazinInverseOf.eq_pnsDrazinInverse {n : ℕ} {a x : R}
    (h : IsPnsDrazinInverseOf n a x) : x = pnsDrazinInverse n a :=
  h.unique (IsPnsDrazinInvertible.isPnsDrazinInverseOf_pnsDrazinInverse ⟨x, h⟩)

/-- When $a \in R$ is not $pns$-Drazin invertible, `pnsDrazinInverse n a = 0`. -/
theorem pnsDrazinInverse_eq_zero_of_not_isPnsDrazinInvertible {n : ℕ} {a : R}
    (ha : ¬ IsPnsDrazinInvertible n a) : pnsDrazinInverse n a = 0 := by
  classical simp only [pnsDrazinInverse_def, ha, ↓reduceDIte]

/-- When $a \in R$ is $pns$-Drazin invertible, its $pns$-Drazin inverse agrees with
`Ring.pseudoDrazinInverse a`. -/
theorem IsPnsDrazinInvertible.pnsDrazinInverse_eq_pseudoDrazinInverse {n : ℕ} {a : R}
    (ha : IsPnsDrazinInvertible n a) : pnsDrazinInverse n a = Ring.pseudoDrazinInverse a :=
  ha.isPnsDrazinInverseOf_pnsDrazinInverse.isPseudoDrazinInverseOf.eq_pseudoDrazinInverse

/-- For all $n \in \mathbb{N}$ and $a \in R$, `pnsDrazinInverse n a` lies in
$\mathrm{comm}^2(a)$. -/
theorem mem_bicommutant_pnsDrazinInverse (n : ℕ) (a : R) :
    pnsDrazinInverse n a ∈ Set.centralizer (Set.centralizer ({a} : Set R)) := by
  by_cases ha : IsPnsDrazinInvertible n a
  · exact ha.isPnsDrazinInverseOf_pnsDrazinInverse.mem_bicommutant
  · rw [pnsDrazinInverse_eq_zero_of_not_isPnsDrazinInvertible ha]; exact Set.zero_mem_centralizer

/-- Unconditional commutation $a \cdot a^{\textcircled{D}} = a^{\textcircled{D}} \cdot a$ in any
ring $R$. -/
theorem commute_pnsDrazinInverse (n : ℕ) (a : R) : Commute a (pnsDrazinInverse n a) :=
  Ring.commute_of_mem_bicommutant (mem_bicommutant_pnsDrazinInverse n a)

/-- Unconditional outer-inverse absorption
$a^{\textcircled{D}} a a^{\textcircled{D}} = a^{\textcircled{D}}$ in any ring $R$. -/
@[simp, grind =] theorem pnsDrazinInverse_mul_self (n : ℕ) (a : R) :
    pnsDrazinInverse n a * a * pnsDrazinInverse n a = pnsDrazinInverse n a := by
  by_cases ha : IsPnsDrazinInvertible n a
  · exact ha.isPnsDrazinInverseOf_pnsDrazinInverse.mul_self
  · simp only [pnsDrazinInverse_eq_zero_of_not_isPnsDrazinInvertible ha, zero_mul]

/-- The *$pns$-spectral idempotent* $a^\Pi = a a^{\textcircled{D}}$ associated to $a \in R$ at
exponent $n \in \mathbb{N}$. -/
noncomputable def pnsSpectralIdem (n : ℕ) (a : R) : R :=
  a * pnsDrazinInverse n a

/-- Definitional unfolding of `pnsSpectralIdem`. -/
theorem pnsSpectralIdem_def (n : ℕ) (a : R) :
    pnsSpectralIdem n a = a * pnsDrazinInverse n a := by
  rfl

/-- If $x$ is a $pns$-Drazin inverse of $a \in R$, then `pnsSpectralIdem n a = a * x`. -/
theorem pnsSpectralIdem_eq_mul_of_isPnsDrazinInverseOf {n : ℕ} {a x : R}
    (h : IsPnsDrazinInverseOf n a x) : pnsSpectralIdem n a = a * x := by
  rw [pnsSpectralIdem_def, ← h.eq_pnsDrazinInverse]

/-- When $a \in R$ is not $pns$-Drazin invertible, `pnsSpectralIdem n a = 0`. -/
theorem pnsSpectralIdem_eq_zero_of_not_isPnsDrazinInvertible {n : ℕ} {a : R}
    (ha : ¬ IsPnsDrazinInvertible n a) : pnsSpectralIdem n a = 0 := by
  rw [pnsSpectralIdem_def, pnsDrazinInverse_eq_zero_of_not_isPnsDrazinInvertible ha, mul_zero]

/-- For every $n \in \mathbb{N}$ and $a \in R$, `pnsSpectralIdem n a` is idempotent. -/
theorem isIdempotentElem_pnsSpectralIdem (n : ℕ) (a : R) :
    IsIdempotentElem (pnsSpectralIdem n a) := by
  rw [pnsSpectralIdem_def]
  exact isIdempotentElem_mul_of_mul_self (pnsDrazinInverse_mul_self n a)

/-- For all $n \in \mathbb{N}$ and $a \in R$, `pnsSpectralIdem n a` lies in $\mathrm{comm}^2(a)$. -/
theorem mem_bicommutant_pnsSpectralIdem (n : ℕ) (a : R) :
    pnsSpectralIdem n a ∈ Set.centralizer (Set.centralizer ({a} : Set R)) := by
  rw [pnsSpectralIdem_def]
  exact Set.mul_mem_centralizer (self_mem_bicommutant a) (mem_bicommutant_pnsDrazinInverse n a)

/-- Unconditional commutation $a \cdot a^\Pi = a^\Pi \cdot a$ in any ring $R$. -/
theorem commute_pnsSpectralIdem (n : ℕ) (a : R) : Commute a (pnsSpectralIdem n a) :=
  Ring.commute_of_mem_bicommutant (mem_bicommutant_pnsSpectralIdem n a)

/-- Absorption identity $a^{\textcircled{D}} a^\Pi = a^{\textcircled{D}}$. -/
@[simp, grind =] theorem pnsDrazinInverse_mul_pnsSpectralIdem (n : ℕ) (a : R) :
    pnsDrazinInverse n a * pnsSpectralIdem n a = pnsDrazinInverse n a := by
  rw [pnsSpectralIdem_def, ← mul_assoc, pnsDrazinInverse_mul_self]

/-- Absorption identity $a^\Pi a^{\textcircled{D}} = a^{\textcircled{D}}$. -/
@[simp, grind =] theorem pnsSpectralIdem_mul_pnsDrazinInverse (n : ℕ) (a : R) :
    pnsSpectralIdem n a * pnsDrazinInverse n a = pnsDrazinInverse n a := by
  rw [pnsSpectralIdem_def, (commute_pnsDrazinInverse n a).eq, pnsDrazinInverse_mul_self]

/-- Left--right symmetry of `IsPnsDrazinInverseOf`. -/
@[grind =] theorem isPnsDrazinInverseOf_op_iff {n : ℕ} {a x : R} :
    IsPnsDrazinInverseOf n (MulOpposite.op a) (MulOpposite.op x) ↔
      IsPnsDrazinInverseOf n a x := by
  have hbic : MulOpposite.op x ∈
        Set.centralizer (Set.centralizer ({MulOpposite.op a} : Set Rᵐᵒᵖ)) ↔
      x ∈ Set.centralizer (Set.centralizer ({a} : Set R)) := by
    refine ⟨fun h c hc ↦ MulOpposite.op_injective ?_, fun h c hc ↦ ?_⟩
    · rw [MulOpposite.op_mul, MulOpposite.op_mul]
      exact (h (MulOpposite.op c) fun m hm ↦ by
        rw [Set.mem_singleton_iff.mp hm, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
          (hc a (Set.mem_singleton a)).symm]).symm
    · induction c using MulOpposite.rec' with | _ c =>
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul]
      exact congrArg MulOpposite.op (h c fun m hm ↦ MulOpposite.op_injective <| by
        rw [Set.mem_singleton_iff.mp hm, MulOpposite.op_mul, MulOpposite.op_mul]
        exact (hc (MulOpposite.op a) (Set.mem_singleton _)).symm).symm
  simp only [isPnsDrazinInverseOf_iff, hbic]
  refine and_congr_right fun hbic' ↦ and_congr ?_ ?_
  · rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, MulOpposite.op_injective.eq_iff, mul_assoc]
  · rw [← MulOpposite.op_pow, ← MulOpposite.op_mul, ← MulOpposite.op_sub,
      Ring.mem_sqrtJacobson_op_iff, (Ring.commute_of_mem_bicommutant hbic').symm.eq]

/-- Forward direction of opposite-ring symmetry for `IsPnsDrazinInverseOf`. -/
theorem IsPnsDrazinInverseOf.op {n : ℕ} {a x : R} (h : IsPnsDrazinInverseOf n a x) :
    IsPnsDrazinInverseOf n (MulOpposite.op a) (MulOpposite.op x) :=
  isPnsDrazinInverseOf_op_iff.mpr h

/-- Left--right symmetry of `IsPnsDrazinInvertible`. -/
@[simp, grind =] theorem isPnsDrazinInvertible_op_iff {n : ℕ} {a : R} :
    IsPnsDrazinInvertible n (MulOpposite.op a) ↔ IsPnsDrazinInvertible n a := by
  simp only [isPnsDrazinInvertible_iff]
  exact ⟨fun ⟨y, hy⟩ ↦
      ⟨MulOpposite.unop y, isPnsDrazinInverseOf_op_iff.mp (by rwa [MulOpposite.op_unop])⟩,
    fun ⟨x, hx⟩ ↦ ⟨MulOpposite.op x, hx.op⟩⟩

/-- `MulOpposite.op` commutes with `pnsDrazinInverse`. -/
@[simp, grind =] theorem pnsDrazinInverse_op (n : ℕ) (a : R) :
    pnsDrazinInverse n (MulOpposite.op a) = MulOpposite.op (pnsDrazinInverse n a) := by
  by_cases ha : IsPnsDrazinInvertible n a
  · exact ha.isPnsDrazinInverseOf_pnsDrazinInverse.op.eq_pnsDrazinInverse.symm
  · rw [pnsDrazinInverse_eq_zero_of_not_isPnsDrazinInvertible ha,
      pnsDrazinInverse_eq_zero_of_not_isPnsDrazinInvertible (mt isPnsDrazinInvertible_op_iff.mp ha),
      MulOpposite.op_zero]

/-- `MulOpposite.op` commutes with `pnsSpectralIdem`. -/
@[simp, grind =] theorem pnsSpectralIdem_op (n : ℕ) (a : R) :
    pnsSpectralIdem n (MulOpposite.op a) = MulOpposite.op (pnsSpectralIdem n a) := by
  rw [pnsSpectralIdem_def, pnsDrazinInverse_op, ← MulOpposite.op_mul,
    (commute_pnsDrazinInverse n a).symm.eq, ← pnsSpectralIdem_def]

/-- For $1 \le n$, every element of `Ring.sqrtJacobson R` has $pns$-Drazin inverse $0$. -/
theorem isPnsDrazinInverseOf_zero_of_mem_sqrtJacobson {n : ℕ} {a : R} (hn : 1 ≤ n)
    (ha : a ∈ Ring.sqrtJacobson R) : IsPnsDrazinInverseOf n a 0 :=
  isPnsDrazinInverseOf_iff.mpr
    ⟨Set.zero_mem_centralizer, by simp,
      by simpa only [mul_zero, sub_zero] using (Ring.mem_sqrtJacobson_pow_iff hn).mp ha⟩

/-- For $1 \le n$, every element of `Ring.sqrtJacobson R` is $pns$-Drazin invertible. -/
theorem isPnsDrazinInvertible_of_mem_sqrtJacobson {n : ℕ} {a : R} (hn : 1 ≤ n)
    (ha : a ∈ Ring.sqrtJacobson R) : IsPnsDrazinInvertible n a :=
  ⟨0, isPnsDrazinInverseOf_zero_of_mem_sqrtJacobson hn ha⟩

/-- For $1 \le n$ and $a \in \sqrt{J(R)}$, `pnsDrazinInverse n a = 0`. -/
theorem pnsDrazinInverse_of_mem_sqrtJacobson {n : ℕ} {a : R} (hn : 1 ≤ n)
    (ha : a ∈ Ring.sqrtJacobson R) : pnsDrazinInverse n a = 0 :=
  (isPnsDrazinInverseOf_zero_of_mem_sqrtJacobson hn ha).eq_pnsDrazinInverse.symm

/-- For $1 \le n$ and $a \in \sqrt{J(R)}$, `pnsSpectralIdem n a = 0`. -/
theorem pnsSpectralIdem_of_mem_sqrtJacobson {n : ℕ} {a : R} (hn : 1 ≤ n)
    (ha : a ∈ Ring.sqrtJacobson R) : pnsSpectralIdem n a = 0 := by
  rw [pnsSpectralIdem_def, pnsDrazinInverse_of_mem_sqrtJacobson hn ha, mul_zero]

/-- For $1 \le n$, every idempotent $e \in R$ is its own $pns$-Drazin inverse. -/
theorem isPnsDrazinInverseOf_idem_self {n : ℕ} {e : R} (he : IsIdempotentElem e) (hn : 1 ≤ n) :
    IsPnsDrazinInverseOf n e e :=
  isPnsDrazinInverseOf_iff.mpr
    ⟨self_mem_bicommutant e, by rw [he.eq, he.eq], by
      rw [isIdempotentElem_pow_of_one_le he hn, he.eq, sub_self]
      exact Ring.zero_mem_sqrtJacobson⟩

/-- For $1 \le n$, every idempotent $e \in R$ is $pns$-Drazin invertible. -/
theorem isPnsDrazinInvertible_of_isIdempotentElem {n : ℕ} {e : R} (he : IsIdempotentElem e)
    (hn : 1 ≤ n) : IsPnsDrazinInvertible n e :=
  ⟨e, isPnsDrazinInverseOf_idem_self he hn⟩

/-- For $1 \le n$, the $pns$-Drazin inverse of an idempotent $e \in R$ is $e$. -/
theorem pnsDrazinInverse_of_isIdempotentElem {n : ℕ} {e : R} (he : IsIdempotentElem e)
    (hn : 1 ≤ n) : pnsDrazinInverse n e = e :=
  (isPnsDrazinInverseOf_idem_self he hn).eq_pnsDrazinInverse.symm

/-- For $1 \le n$, the $pns$-spectral idempotent of an idempotent $e \in R$ is $e$. -/
theorem pnsSpectralIdem_of_isIdempotentElem {n : ℕ} {e : R} (he : IsIdempotentElem e)
    (hn : 1 ≤ n) : pnsSpectralIdem n e = e := by
  rw [pnsSpectralIdem_def, pnsDrazinInverse_of_isIdempotentElem he hn, he.eq]

end PnsDrazinDefs

section PnsEquivBridges
variable {R S : Type*} [Ring R] [Ring S]

/-- Ring isomorphisms preserve and reflect `IsPnsDrazinInverseOf`. -/
@[grind =] theorem ringEquiv_isPnsDrazinInverseOf_iff (e : R ≃+* S) {n : ℕ} {a x : R} :
    IsPnsDrazinInverseOf n (e a) (e x) ↔ IsPnsDrazinInverseOf n a x := by
  have hbic : e x ∈ Set.centralizer (Set.centralizer ({e a} : Set S)) ↔
      x ∈ Set.centralizer (Set.centralizer ({a} : Set R)) := by
    refine ⟨fun h c hc ↦ e.injective ?_, fun h c hc ↦ ?_⟩
    · rw [map_mul, map_mul]
      exact h (e c) fun m hm ↦ by
        rw [Set.mem_singleton_iff.mp hm, ← map_mul, ← map_mul, hc a (Set.mem_singleton a)]
    · obtain ⟨c', rfl⟩ := e.surjective c
      rw [← map_mul, ← map_mul]
      exact congrArg e (h c' fun m hm ↦ e.injective <| by
        rw [Set.mem_singleton_iff.mp hm, map_mul, map_mul]
        exact hc (e a) (Set.mem_singleton (e a)))
  simp only [isPnsDrazinInverseOf_iff, hbic]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · rw [← map_mul, ← map_mul, e.injective.eq_iff]
  · rw [← map_pow, ← map_mul, ← map_sub, e.mem_sqrtJacobson_iff]

/-- Ring isomorphisms preserve and reflect `IsPnsDrazinInvertible`. -/
@[simp, grind =] theorem ringEquiv_isPnsDrazinInvertible_iff (e : R ≃+* S) {n : ℕ} {a : R} :
    IsPnsDrazinInvertible n (e a) ↔ IsPnsDrazinInvertible n a := by
  simp only [isPnsDrazinInvertible_iff]
  exact ⟨fun ⟨y, hy⟩ ↦
      let ⟨x, hx⟩ := e.surjective y
      ⟨x, (ringEquiv_isPnsDrazinInverseOf_iff e).mp (hx ▸ hy)⟩,
    fun ⟨x, hx⟩ ↦ ⟨e x, (ringEquiv_isPnsDrazinInverseOf_iff e).mpr hx⟩⟩

/-- Ring isomorphisms commute with `pnsDrazinInverse`. -/
@[simp, grind =] theorem ringEquiv_map_pnsDrazinInverse (e : R ≃+* S) (n : ℕ) (a : R) :
    e (pnsDrazinInverse n a) = pnsDrazinInverse n (e a) := by
  by_cases ha : IsPnsDrazinInvertible n a
  · exact ((ringEquiv_isPnsDrazinInverseOf_iff e).mpr
      ha.isPnsDrazinInverseOf_pnsDrazinInverse).eq_pnsDrazinInverse
  · rw [pnsDrazinInverse_eq_zero_of_not_isPnsDrazinInvertible ha, map_zero,
      pnsDrazinInverse_eq_zero_of_not_isPnsDrazinInvertible
        (mt (ringEquiv_isPnsDrazinInvertible_iff e).mp ha)]

/-- Ring isomorphisms commute with `pnsSpectralIdem`. -/
@[simp, grind =] theorem ringEquiv_map_pnsSpectralIdem (e : R ≃+* S) (n : ℕ) (a : R) :
    e (pnsSpectralIdem n a) = pnsSpectralIdem n (e a) := by
  rw [pnsSpectralIdem_def, map_mul, ringEquiv_map_pnsDrazinInverse, ← pnsSpectralIdem_def]

end PnsEquivBridges

/-! ### $pns$-$*$-Drazin Inverses in Rings with Involution -/

section StarPnsDrazinDefs
variable {R : Type*} [Ring R] [StarRing R]

/-- An element $x \in R$ of a $*$-ring is a *pseudo $n$-strong $*$-Drazin inverse*
($pns$-$*$-Drazin inverse) of $a \in R$ if $x \in \mathrm{comm}^2(a)$, $x a x = x$,
$(a x)^* = a x$, and $a^n - a x \in \sqrt{J(R)}$. -/
def IsStarPnsDrazinInverseOf (n : ℕ) (a x : R) : Prop :=
  x ∈ Set.centralizer (Set.centralizer ({a} : Set R)) ∧
    x * a * x = x ∧ star (a * x) = a * x ∧ a ^ n - a * x ∈ Ring.sqrtJacobson R

/-- Definitional unfolding of `IsStarPnsDrazinInverseOf`. -/
theorem isStarPnsDrazinInverseOf_def (n : ℕ) (a x : R) :
    IsStarPnsDrazinInverseOf n a x =
      (x ∈ Set.centralizer (Set.centralizer ({a} : Set R)) ∧
        x * a * x = x ∧ star (a * x) = a * x ∧ a ^ n - a * x ∈ Ring.sqrtJacobson R) := by
  rfl

/-- Characterization of `IsStarPnsDrazinInverseOf`. -/
@[grind =] theorem isStarPnsDrazinInverseOf_iff {n : ℕ} {a x : R} :
    IsStarPnsDrazinInverseOf n a x ↔
      x ∈ Set.centralizer (Set.centralizer ({a} : Set R)) ∧
        x * a * x = x ∧ star (a * x) = a * x ∧ a ^ n - a * x ∈ Ring.sqrtJacobson R := by
  rfl

/-- Equivalence relating `IsStarPnsDrazinInverseOf` to `IsPnsDrazinInverseOf` together with
self-adjointness of $a x$. -/
theorem isStarPnsDrazinInverseOf_iff_isPnsDrazinInverseOf_and_star_mul {n : ℕ} {a x : R} :
    IsStarPnsDrazinInverseOf n a x ↔ IsPnsDrazinInverseOf n a x ∧ star (a * x) = a * x := by
  simp only [isStarPnsDrazinInverseOf_iff, isPnsDrazinInverseOf_iff]
  tauto

/-- Every $pns$-$*$-Drazin inverse of $a$ is a $pns$-Drazin inverse of $a$. -/
theorem IsStarPnsDrazinInverseOf.isPnsDrazinInverseOf {n : ℕ} {a x : R}
    (h : IsStarPnsDrazinInverseOf n a x) : IsPnsDrazinInverseOf n a x :=
  (isStarPnsDrazinInverseOf_iff_isPnsDrazinInverseOf_and_star_mul.mp h).1

/-- Any $pns$-$*$-Drazin inverse $x$ of $a$ lies in $\mathrm{comm}^2(a)$. -/
theorem IsStarPnsDrazinInverseOf.mem_bicommutant {n : ℕ} {a x : R}
    (h : IsStarPnsDrazinInverseOf n a x) :
    x ∈ Set.centralizer (Set.centralizer ({a} : Set R)) :=
  (isStarPnsDrazinInverseOf_iff.mp h).1

/-- Any $pns$-$*$-Drazin inverse $x$ of $a$ commutes with $a$. -/
theorem IsStarPnsDrazinInverseOf.commute {n : ℕ} {a x : R}
    (h : IsStarPnsDrazinInverseOf n a x) : Commute a x :=
  h.isPnsDrazinInverseOf.commute

/-- Any $pns$-$*$-Drazin inverse $x$ of $a$ satisfies $x a x = x$. -/
theorem IsStarPnsDrazinInverseOf.mul_self {n : ℕ} {a x : R}
    (h : IsStarPnsDrazinInverseOf n a x) : x * a * x = x :=
  (isStarPnsDrazinInverseOf_iff.mp h).2.1

/-- Any $pns$-$*$-Drazin inverse $x$ of $a$ satisfies $(a x)^* = a x$. -/
theorem IsStarPnsDrazinInverseOf.star_mul {n : ℕ} {a x : R}
    (h : IsStarPnsDrazinInverseOf n a x) : star (a * x) = a * x :=
  (isStarPnsDrazinInverseOf_iff.mp h).2.2.1

/-- For any $pns$-$*$-Drazin inverse $x$ of $a$, $a x$ is a star projection. -/
theorem IsStarPnsDrazinInverseOf.isStarProjection_mul {n : ℕ} {a x : R}
    (h : IsStarPnsDrazinInverseOf n a x) : IsStarProjection (a * x) :=
  isStarProjection_iff'.mpr ⟨(isIdempotentElem_mul_of_mul_self h.mul_self).eq, h.star_mul⟩

/-- Any $pns$-$*$-Drazin inverse $x$ of $a$ satisfies $a^n - a x \in \sqrt{J(R)}$. -/
theorem IsStarPnsDrazinInverseOf.pow_sub_mul_mem_sqrtJacobson {n : ℕ} {a x : R}
    (h : IsStarPnsDrazinInverseOf n a x) : a ^ n - a * x ∈ Ring.sqrtJacobson R :=
  (isStarPnsDrazinInverseOf_iff.mp h).2.2.2

/-- **Uniqueness of the $pns$-$*$-Drazin inverse**: any two $pns$-$*$-Drazin inverses of $a \in R$
coincide. -/
theorem IsStarPnsDrazinInverseOf.unique {n : ℕ} {a x y : R}
    (hx : IsStarPnsDrazinInverseOf n a x) (hy : IsStarPnsDrazinInverseOf n a y) : x = y :=
  hx.isPnsDrazinInverseOf.unique hy.isPnsDrazinInverseOf

/-- An element $a \in R$ of a $*$-ring is *$pns$-$*$-Drazin invertible* if it admits a
$pns$-$*$-Drazin inverse in $R$. -/
def IsStarPnsDrazinInvertible (n : ℕ) (a : R) : Prop :=
  ∃ x : R, IsStarPnsDrazinInverseOf n a x

/-- Definitional unfolding of `IsStarPnsDrazinInvertible`. -/
theorem isStarPnsDrazinInvertible_def (n : ℕ) (a : R) :
    IsStarPnsDrazinInvertible n a = (∃ x : R, IsStarPnsDrazinInverseOf n a x) := by
  rfl

/-- Characterization of `IsStarPnsDrazinInvertible`. -/
@[grind =] theorem isStarPnsDrazinInvertible_iff {n : ℕ} {a : R} :
    IsStarPnsDrazinInvertible n a ↔ ∃ x : R, IsStarPnsDrazinInverseOf n a x := by
  rfl

/-- Every $pns$-$*$-Drazin invertible element of $R$ is $pns$-Drazin invertible. -/
theorem IsStarPnsDrazinInvertible.isPnsDrazinInvertible {n : ℕ} {a : R}
    (ha : IsStarPnsDrazinInvertible n a) : IsPnsDrazinInvertible n a :=
  let ⟨x, hx⟩ := isStarPnsDrazinInvertible_iff.mp ha
  isPnsDrazinInvertible_iff.mpr ⟨x, hx.isPnsDrazinInverseOf⟩

/-- The canonical *$pns$-$*$-Drazin inverse* $a^\diamond$ of $a \in R$: the unique
$pns$-$*$-Drazin inverse when $a$ is $pns$-$*$-Drazin invertible, and $0$ otherwise. -/
noncomputable def starPnsDrazinInverse (n : ℕ) (a : R) : R := by
  classical exact if h : IsStarPnsDrazinInvertible n a then
    Classical.choose (isStarPnsDrazinInvertible_iff.mp h) else 0

/-- Definitional unfolding of `starPnsDrazinInverse`. -/
theorem starPnsDrazinInverse_def (n : ℕ) (a : R) :
    starPnsDrazinInverse n a =
      (by classical exact if h : IsStarPnsDrazinInvertible n a then
        Classical.choose (isStarPnsDrazinInvertible_iff.mp h) else 0) := by
  rfl

/-- When $a \in R$ is $pns$-$*$-Drazin invertible, `starPnsDrazinInverse n a` is a $pns$-$*$-Drazin
inverse of $a$. -/
theorem IsStarPnsDrazinInvertible.isStarPnsDrazinInverseOf_starPnsDrazinInverse {n : ℕ} {a : R}
    (ha : IsStarPnsDrazinInvertible n a) :
    IsStarPnsDrazinInverseOf n a (starPnsDrazinInverse n a) := by
  classical
  simp only [starPnsDrazinInverse_def, ha, ↓reduceDIte]
  exact Classical.choose_spec (isStarPnsDrazinInvertible_iff.mp ha)

/-- Any $pns$-$*$-Drazin inverse $x$ of $a \in R$ equals `starPnsDrazinInverse n a`. -/
theorem IsStarPnsDrazinInverseOf.eq_starPnsDrazinInverse {n : ℕ} {a x : R}
    (h : IsStarPnsDrazinInverseOf n a x) : x = starPnsDrazinInverse n a :=
  h.unique (IsStarPnsDrazinInvertible.isStarPnsDrazinInverseOf_starPnsDrazinInverse
    (isStarPnsDrazinInvertible_iff.mpr ⟨x, h⟩))

/-- When $a \in R$ is not $pns$-$*$-Drazin invertible, `starPnsDrazinInverse n a = 0`. -/
theorem starPnsDrazinInverse_eq_zero_of_not_isStarPnsDrazinInvertible {n : ℕ} {a : R}
    (ha : ¬ IsStarPnsDrazinInvertible n a) : starPnsDrazinInverse n a = 0 := by
  classical simp only [starPnsDrazinInverse_def, ha, ↓reduceDIte]

/-- When $a \in R$ is $pns$-$*$-Drazin invertible, `starPnsDrazinInverse n a` agrees with
`pnsDrazinInverse n a`. -/
theorem IsStarPnsDrazinInvertible.starPnsDrazinInverse_eq_pnsDrazinInverse {n : ℕ} {a : R}
    (ha : IsStarPnsDrazinInvertible n a) :
    starPnsDrazinInverse n a = pnsDrazinInverse n a :=
  ha.isStarPnsDrazinInverseOf_starPnsDrazinInverse.isPnsDrazinInverseOf.eq_pnsDrazinInverse

/-- Section 3 Remark: $a$ is $pns$-$*$-Drazin invertible if and only if $a$ is $pns$-Drazin
invertible and $(a a^{\textcircled{D}})^* = a a^{\textcircled{D}}$ (equivalently,
`pnsSpectralIdem n a` is a star projection). -/
theorem isStarPnsDrazinInvertible_iff_isPnsDrazinInvertible_and_star_pnsSpectralIdem
    {n : ℕ} {a : R} :
    IsStarPnsDrazinInvertible n a ↔
      IsPnsDrazinInvertible n a ∧ star (pnsSpectralIdem n a) = pnsSpectralIdem n a := by
  refine ⟨fun ha ↦ ⟨ha.isPnsDrazinInvertible, ?_⟩, fun ⟨ha, hstar⟩ ↦ ?_⟩
  · have hx := ha.isStarPnsDrazinInverseOf_starPnsDrazinInverse
    rw [pnsSpectralIdem_eq_mul_of_isPnsDrazinInverseOf hx.isPnsDrazinInverseOf]
    exact hx.star_mul
  · refine isStarPnsDrazinInvertible_iff.mpr ⟨pnsDrazinInverse n a,
      isStarPnsDrazinInverseOf_iff_isPnsDrazinInverseOf_and_star_mul.mpr
        ⟨ha.isPnsDrazinInverseOf_pnsDrazinInverse, ?_⟩⟩
    rwa [← pnsSpectralIdem_def]

/-- Equivalent form of the Section 3 Remark via `IsStarProjection (pnsSpectralIdem n a)`. -/
theorem isStarPnsDrazinInvertible_iff_isPnsDrazinInvertible_and_isStarProjection
    {n : ℕ} {a : R} :
    IsStarPnsDrazinInvertible n a ↔
      IsPnsDrazinInvertible n a ∧ IsStarProjection (pnsSpectralIdem n a) := by
  rw [isStarPnsDrazinInvertible_iff_isPnsDrazinInvertible_and_star_pnsSpectralIdem,
    isStarProjection_iff']
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ ⟨(isIdempotentElem_pnsSpectralIdem n a).eq, h⟩, fun h ↦ h.2⟩

/-- Left--right symmetry of `IsStarPnsDrazinInverseOf`. -/
@[grind =] theorem isStarPnsDrazinInverseOf_op_iff {n : ℕ} {a x : R} :
    IsStarPnsDrazinInverseOf n (MulOpposite.op a) (MulOpposite.op x) ↔
      IsStarPnsDrazinInverseOf n a x := by
  rw [isStarPnsDrazinInverseOf_iff_isPnsDrazinInverseOf_and_star_mul,
    isStarPnsDrazinInverseOf_iff_isPnsDrazinInverseOf_and_star_mul, isPnsDrazinInverseOf_op_iff]
  refine and_congr_right fun h ↦ ?_
  have hcomm : a * x = x * a := h.commute.eq
  rw [← MulOpposite.op_mul, hcomm, ← MulOpposite.op_star, MulOpposite.op_injective.eq_iff]

/-- Forward direction of opposite-ring symmetry for `IsStarPnsDrazinInverseOf`. -/
theorem IsStarPnsDrazinInverseOf.op {n : ℕ} {a x : R} (h : IsStarPnsDrazinInverseOf n a x) :
    IsStarPnsDrazinInverseOf n (MulOpposite.op a) (MulOpposite.op x) :=
  isStarPnsDrazinInverseOf_op_iff.mpr h

/-- Left--right symmetry of `IsStarPnsDrazinInvertible`. -/
@[simp, grind =] theorem isStarPnsDrazinInvertible_op_iff {n : ℕ} {a : R} :
    IsStarPnsDrazinInvertible n (MulOpposite.op a) ↔ IsStarPnsDrazinInvertible n a := by
  simp only [isStarPnsDrazinInvertible_iff]
  exact ⟨fun ⟨y, hy⟩ ↦
      ⟨MulOpposite.unop y, isStarPnsDrazinInverseOf_op_iff.mp (by rwa [MulOpposite.op_unop])⟩,
    fun ⟨x, hx⟩ ↦ ⟨MulOpposite.op x, hx.op⟩⟩

/-- `MulOpposite.op` commutes with `starPnsDrazinInverse`. -/
@[simp, grind =] theorem starPnsDrazinInverse_op (n : ℕ) (a : R) :
    starPnsDrazinInverse n (MulOpposite.op a) = MulOpposite.op (starPnsDrazinInverse n a) := by
  by_cases ha : IsStarPnsDrazinInvertible n a
  · exact ha.isStarPnsDrazinInverseOf_starPnsDrazinInverse.op.eq_starPnsDrazinInverse.symm
  · rw [starPnsDrazinInverse_eq_zero_of_not_isStarPnsDrazinInvertible ha,
      starPnsDrazinInverse_eq_zero_of_not_isStarPnsDrazinInvertible
        (mt isStarPnsDrazinInvertible_op_iff.mp ha),
      MulOpposite.op_zero]

end StarPnsDrazinDefs

section StarPnsEquivBridges
variable {R S : Type*} [Ring R] [StarRing R] [Ring S] [StarRing S]

/-- Star ring isomorphisms preserve and reflect `IsStarPnsDrazinInverseOf`. -/
@[grind =] theorem starRingEquiv_isStarPnsDrazinInverseOf_iff (e : R ≃⋆+* S) {n : ℕ} {a x : R} :
    IsStarPnsDrazinInverseOf n (e a) (e x) ↔ IsStarPnsDrazinInverseOf n a x := by
  rw [isStarPnsDrazinInverseOf_iff_isPnsDrazinInverseOf_and_star_mul,
    isStarPnsDrazinInverseOf_iff_isPnsDrazinInverseOf_and_star_mul]
  refine and_congr ?_ ?_
  · have ha : e a = e.toRingEquiv a := rfl
    have hx : e x = e.toRingEquiv x := rfl
    rw [ha, hx, ringEquiv_isPnsDrazinInverseOf_iff e.toRingEquiv]
  · rw [← map_mul, ← map_star]
    exact ⟨fun h ↦ e.injective h, fun h ↦ congrArg e h⟩

/-- Star ring isomorphisms preserve and reflect `IsStarPnsDrazinInvertible`. -/
@[simp, grind =] theorem starRingEquiv_isStarPnsDrazinInvertible_iff (e : R ≃⋆+* S) {n : ℕ}
    {a : R} : IsStarPnsDrazinInvertible n (e a) ↔ IsStarPnsDrazinInvertible n a := by
  simp only [isStarPnsDrazinInvertible_iff]
  exact ⟨fun ⟨y, hy⟩ ↦
      let ⟨x, hx⟩ := e.surjective y
      ⟨x, (starRingEquiv_isStarPnsDrazinInverseOf_iff e).mp (hx ▸ hy)⟩,
    fun ⟨x, hx⟩ ↦ ⟨e x, (starRingEquiv_isStarPnsDrazinInverseOf_iff e).mpr hx⟩⟩

/-- Star ring isomorphisms commute with `starPnsDrazinInverse`. -/
@[simp, grind =] theorem starRingEquiv_map_starPnsDrazinInverse (e : R ≃⋆+* S) (n : ℕ) (a : R) :
    e (starPnsDrazinInverse n a) = starPnsDrazinInverse n (e a) := by
  by_cases ha : IsStarPnsDrazinInvertible n a
  · exact ((starRingEquiv_isStarPnsDrazinInverseOf_iff e).mpr
      ha.isStarPnsDrazinInverseOf_starPnsDrazinInverse).eq_starPnsDrazinInverse
  · rw [starPnsDrazinInverse_eq_zero_of_not_isStarPnsDrazinInvertible ha, map_zero,
      starPnsDrazinInverse_eq_zero_of_not_isStarPnsDrazinInvertible
        (mt (starRingEquiv_isStarPnsDrazinInvertible_iff e).mp ha)]

end StarPnsEquivBridges

/-! ### Pseudo $\pi$-Polar Rings, Special Local Rings, and Conjecture 4.3 -/

section RingLevelDefs

/-- A ring $R$ is *pseudo $\pi$-polar* if every element $a \in R$ is pseudo $n$-strong Drazin
invertible for some natural number $n \ge 1$. -/
class IsPseudoPiPolarRing (R : Type*) [Ring R] : Prop where
  /-- Every element of $R$ admits a $pns$-Drazin inverse for some positive exponent $n \ge 1$. -/
  exists_isPnsDrazinInvertible : ∀ a : R, ∃ n : ℕ, 1 ≤ n ∧ IsPnsDrazinInvertible n a

/-- Characterization of `IsPseudoPiPolarRing`. -/
@[grind =] theorem isPseudoPiPolarRing_iff {R : Type*} [Ring R] :
    IsPseudoPiPolarRing R ↔ ∀ a : R, ∃ n : ℕ, 1 ≤ n ∧ IsPnsDrazinInvertible n a :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- A (possibly noncommutative) local ring $R$ is *special* if every unit $u \in R^\times$ has a
positive power $u^n$ ($n \ge 1$) such that $u^n - 1 \in J(R)$. -/
class IsSpecialLocalRing (R : Type*) [Ring R] [IsLocalRing R] : Prop where
  /-- Every unit of $R$ has a positive power congruent to $1$ modulo `Ring.jacobson R`. -/
  exists_pow_sub_one_mem_jacobson :
    ∀ u : R, IsUnit u → ∃ n : ℕ, 1 ≤ n ∧ u ^ n - 1 ∈ Ring.jacobson R

/-- Characterization of `IsSpecialLocalRing`. -/
@[grind =] theorem isSpecialLocalRing_iff {R : Type*} [Ring R] [IsLocalRing R] :
    IsSpecialLocalRing R ↔
      ∀ u : R, IsUnit u → ∃ n : ℕ, 1 ≤ n ∧ u ^ n - 1 ∈ Ring.jacobson R :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

universe u

/-- **Open conjecture** (Cui--Danchev--Zeng, `arXiv:2312.02347v1`): every pseudo $\pi$-polar
$\pi$-UU ring is strongly $\pi$-regular, and hence periodic. -/
def PseudoPiPolarPiUUConjecture : Prop :=
  ∀ (R : Type u) [Ring R], IsPseudoPiPolarRing R → Ring.IsPiUURing R →
    IsStronglyPiRegular R ∧ Ring.IsPeriodicRing R

/-- Definitional unfolding of `PseudoPiPolarPiUUConjecture`. -/
theorem pseudoPiPolarPiUUConjecture_def :
    PseudoPiPolarPiUUConjecture.{u} =
      (∀ (R : Type u) [Ring R], IsPseudoPiPolarRing R → Ring.IsPiUURing R →
        IsStronglyPiRegular R ∧ Ring.IsPeriodicRing R) := by
  rfl

end RingLevelDefs

end Papers.arxiv_2312_02347
