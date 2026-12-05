module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatemeh Zamiri, Ali Ghaffari, Marjan
   Sheibani, "New additive results on *-DMP elements in Banach algebras", arXiv:2307.09849 (v1),
   https://arxiv.org/abs/2307.09849. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.CoreInverse.StarDMP

/-!
# Five-Way `⋆`-DMP Equivalence, Orthogonal Sums, and Peirce Corner Bridges

This module formalizes Section 1 (Theorem 1.1) and Section 2 (Lemma 2.1) of Fatemeh Zamiri, Ali
Ghaffari, and Marjan Sheibani, *New additive results on \*-DMP elements in Banach algebras*
(`arXiv:2307.09849v1`), together with `StarRing` and Drazin/`⋆`-DMP/EP bridges for star-projection
Peirce corners `p A p`.

## Main declarations

- `Papers.arxiv_2307_09849.isStarDMP_paper_tfae`,
  `Papers.arxiv_2307_09849.isStarDMP_add_of_orth`: five-way `⋆`-DMP `List.TFAE` equivalence and
  orthogonal-sum closure.
- `Papers.arxiv_2307_09849.isStarProjection_one_sub`, `Papers.arxiv_2307_09849.instStarCorner`,
  `Papers.arxiv_2307_09849.instStarRingCorner`, `Papers.arxiv_2307_09849.val_star_corner`,
  `Papers.arxiv_2307_09849.isDrazinInvertible_corner_iff`,
  `Papers.arxiv_2307_09849.val_drazinInverse_corner`,
  `Papers.arxiv_2307_09849.posDrazinIndex_corner`,
  `Papers.arxiv_2307_09849.val_drazinSpectralIdempotent_corner`,
  `Papers.arxiv_2307_09849.isStarDMP_corner_iff`, `Papers.arxiv_2307_09849.isEP_corner_iff`:
  `StarRing` and Drazin/`⋆`-DMP/EP transfer between `p A p` and `A`.

## Formalization Notes

1. **Section 1, item (4) (`main.tex`, line 69)**: prints `a^{\circled{D}} = (a^*)^{\circled{D}}`
   instead of `(a^{\circled{D}})^* = (a^*)^{\circled{D}}` (Gao–Chen–Ke); repaired in
   `isStarDMP_paper_tfae`.
2. **Section 2, orthogonal sum lemma (`main.tex`, line 87)**: `a^* b = 0` is redundant given
   `a b = b a = 0` and `⋆`-DMP, omitted in `isStarDMP_add_of_orth`.
-/

@[expose] public section

namespace Papers.arxiv_2307_09849

section PaperSection1AndLemma21

variable {A : Type*} [Ring A] [StarRing A]

/-- Five-way `List.TFAE` characterization of `⋆`-DMP elements in a unital `StarRing`, repairing the
missing `star` on `pseudoCoreInverse a` in item (4). -/
theorem isStarDMP_paper_tfae (a : A) : List.TFAE
    [StarRing.IsStarDMP a,
     IsDrazinInvertible a ∧ IsStarProjection (drazinSpectralIdempotent a),
     StarRing.IsPseudoCoreInvertible a ∧ StarRing.pseudoCoreInverse a = drazinInverse a,
     StarRing.IsPseudoCoreInvertible a ∧ StarRing.IsPseudoCoreInvertible (star a) ∧
       star (StarRing.pseudoCoreInverse a) = StarRing.pseudoCoreInverse (star a),
     ∃ e : A, IsStarProjection e ∧ Commute a e ∧ IsUnit (a + e) ∧ IsNilpotent (a * e)] :=
  StarRing.isStarDMP_tfae a

/-- If `a` and `b` are `⋆`-DMP elements of a unital `StarRing` with `a * b = 0` and `b * a = 0`,
then `a + b` is `⋆`-DMP. -/
theorem isStarDMP_add_of_orth {a b : A} (ha : StarRing.IsStarDMP a) (hb : StarRing.IsStarDMP b)
    (hab : a * b = 0) (hba : b * a = 0) : StarRing.IsStarDMP (a + b) :=
  ha.add_of_mul_eq_zero hb hab hba

end PaperSection1AndLemma21

section StarCornerBridge

variable {A : Type*} [Ring A]

private lemma val_pow_corner_of_one_le {p : A} (he : IsIdempotentElem p)
    (x : he.Corner) {k : ℕ} (hk : 1 ≤ k) : (x ^ k : he.Corner).1 = x.1 ^ k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  induction n with
  | zero => rw [pow_one, pow_one]
  | succ n ih =>
    rw [pow_succ x (n + 1), IsIdempotentElem.Corner.val_mul, ih (Nat.succ_pos n),
      pow_succ x.1 (n + 1)]

private lemma mem_corner_of_commute_of_mul_self {p : A} (he : IsIdempotentElem p)
    {x y : A} (hpx : p * x = x) (hxp : x * p = x) (hc : Commute x y) (hyxy : y * x * y = y) :
    y ∈ Subsemigroup.corner p := by
  have hy1 : y = x * (y * y) := by rw [← mul_assoc x y y, hc.eq, hyxy]
  have hy2 : y = (y * y) * x := by rw [mul_assoc y y x, ← hc.eq, ← mul_assoc, hyxy]
  exact (Subsemigroup.mem_corner_iff he).mpr
    ⟨by conv_lhs => rw [hy1]; rw [← mul_assoc, hpx, ← hy1],
     by conv_lhs => rw [hy2]; rw [mul_assoc, hxp, ← hy2]⟩

private lemma isDrazinInverseOf_corner_val_imp {p : A} (he : IsIdempotentElem p)
    {x y : he.Corner} {k : ℕ} (hk : 1 ≤ k) (h : IsDrazinInverseOf x y k) :
    IsDrazinInverseOf x.1 y.1 k :=
  ⟨congrArg Subtype.val h.1,
    by simpa only [IsIdempotentElem.Corner.val_mul] using congrArg Subtype.val h.2.1,
    by simpa only [IsIdempotentElem.Corner.val_mul, val_pow_corner_of_one_le he x hk] using
        congrArg Subtype.val h.2.2⟩

private lemma isDrazinInverseOf_ambient_to_corner {p : A} (he : IsIdempotentElem p)
    {x : he.Corner} {y : A} {k : ℕ} (hk : 1 ≤ k) (h : IsDrazinInverseOf x.1 y k) :
    ∃ yc : he.Corner, yc.1 = y ∧ IsDrazinInverseOf x yc k := by
  let yc : he.Corner := ⟨y, mem_corner_of_commute_of_mul_self he
    (he.mul_corner_val x) (he.corner_val_mul x) h.1 h.2.1⟩
  refine ⟨yc, rfl, Subtype.ext h.1, Subtype.ext h.2.1, Subtype.ext ?_⟩
  simpa only [IsIdempotentElem.Corner.val_mul, val_pow_corner_of_one_le he x hk] using h.2.2

/-- Involution `x ↦ p * star x * p` on `he.Corner`, agreeing with `star x` when `p` is a star
projection. -/
scoped instance instStarCorner [Star A] {p : A} {he : IsIdempotentElem p} : Star he.Corner where
  star x := he.compress (star x.1)

variable [StarRing A]

/-- If `p` is a star projection in a unital `StarRing`, then `1 - p` is also a star projection. -/
theorem isStarProjection_one_sub {p : A} (hp : IsStarProjection p) : IsStarProjection (1 - p) :=
  hp.one_sub

@[simp, grind =]
theorem val_star_corner {p : A} (hp : IsStarProjection p) (x : hp.isIdempotentElem.Corner) :
    (star x : hp.isIdempotentElem.Corner).1 = star x.1 := by
  change (hp.isIdempotentElem.compress (star x.1)).1 = star x.1
  have h1 := congrArg star (hp.isIdempotentElem.corner_val_mul x)
  have h2 := congrArg star (hp.isIdempotentElem.mul_corner_val x)
  rw [star_mul, hp.isSelfAdjoint.star_eq] at h1 h2; rw [IsIdempotentElem.val_compress, h1, h2]

/-- `StarRing` structure on the Peirce corner ring `p A p` of a star projection `p`. -/
scoped instance instStarRingCorner {p : A} (hp : IsStarProjection p) :
    StarRing hp.isIdempotentElem.Corner where
  star_involutive x := Subtype.ext <| by rw [val_star_corner hp, val_star_corner hp, star_star]
  star_mul x y := Subtype.ext <| by
    rw [val_star_corner hp, IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_mul,
      val_star_corner hp, val_star_corner hp, star_mul]
  star_add x y := Subtype.ext <| by
    rw [val_star_corner hp, IsIdempotentElem.Corner.val_add, IsIdempotentElem.Corner.val_add,
      val_star_corner hp, val_star_corner hp, star_add]

/-- `x ∈ p A p` is Drazin invertible in `p A p` iff `x.1` is Drazin invertible in `A`. -/
theorem isDrazinInvertible_corner_iff {p : A} (hp : IsStarProjection p)
    (x : hp.isIdempotentElem.Corner) : IsDrazinInvertible x ↔ IsDrazinInvertible x.1 :=
  ⟨fun hx ↦ by obtain ⟨hk, y, hy⟩ := hx.one_le_and_exists_posDrazinIndex
               exact ⟨y.1, _, isDrazinInverseOf_corner_val_imp hp.isIdempotentElem hk hy⟩,
   fun hx ↦ by obtain ⟨hk, y, hy⟩ := hx.one_le_and_exists_posDrazinIndex
               obtain ⟨yc, _, hyc⟩ := isDrazinInverseOf_ambient_to_corner hp.isIdempotentElem hk hy
               exact ⟨yc, _, hyc⟩⟩

/-- The ambient value of the corner Drazin inverse equals the ambient Drazin inverse. -/
@[simp, grind =]
theorem val_drazinInverse_corner {p : A} (hp : IsStarProjection p)
    (x : hp.isIdempotentElem.Corner) :
    (drazinInverse x : hp.isIdempotentElem.Corner).1 = drazinInverse x.1 := by
  by_cases hx : IsDrazinInvertible x
  · exact (isDrazinInverseOf_corner_val_imp hp.isIdempotentElem
      hx.one_le_posDrazinIndex hx.isDrazinInverseOf_posDrazinIndex).eq_drazinInverse
  · rw [drazinInverse_eq_zero_of_not_isDrazinInvertible hx,
      drazinInverse_eq_zero_of_not_isDrazinInvertible
        (mt (isDrazinInvertible_corner_iff hp x).mpr hx), IsIdempotentElem.Corner.val_zero]

/-- The positive Drazin index of `x` in `p A p` coincides with its positive Drazin index in `A`. -/
@[simp, grind =]
theorem posDrazinIndex_corner {p : A} (hp : IsStarProjection p)
    (x : hp.isIdempotentElem.Corner) : posDrazinIndex x = posDrazinIndex x.1 := by
  by_cases hx : IsDrazinInvertible x
  · have hxc := (isDrazinInvertible_corner_iff hp x).mp hx
    obtain ⟨yc, _, hyc⟩ := isDrazinInverseOf_ambient_to_corner hp.isIdempotentElem
      hxc.one_le_posDrazinIndex hxc.isDrazinInverseOf_posDrazinIndex
    exact le_antisymm (hyc.posDrazinIndex_le hxc.one_le_posDrazinIndex)
      ((isDrazinInverseOf_corner_val_imp hp.isIdempotentElem hx.one_le_posDrazinIndex
        hx.isDrazinInverseOf_posDrazinIndex).posDrazinIndex_le hx.one_le_posDrazinIndex)
  · have hxc := mt (isDrazinInvertible_corner_iff hp x).mpr hx
    simp only [posDrazinIndex_def, show ¬ ∃ k, 1 ≤ k ∧ ∃ y, IsDrazinInverseOf x y k from
        fun ⟨_, _, y, hy⟩ ↦ hx ⟨y, _, hy⟩,
      show ¬ ∃ k, 1 ≤ k ∧ ∃ y, IsDrazinInverseOf x.1 y k from fun ⟨_, _, y, hy⟩ ↦ hxc ⟨y, _, hy⟩,
      ↓reduceDIte]

/-- The corner Drazin spectral idempotent evaluates in `A` to `p * drazinSpectralIdempotent x.1`. -/
@[simp, grind =]
theorem val_drazinSpectralIdempotent_corner {p : A} (hp : IsStarProjection p)
    (x : hp.isIdempotentElem.Corner) :
    (drazinSpectralIdempotent x : hp.isIdempotentElem.Corner).1 =
      p * drazinSpectralIdempotent x.1 := by
  rw [drazinSpectralIdempotent_def, drazinSpectralIdempotent_def, IsIdempotentElem.Corner.val_sub,
    IsIdempotentElem.Corner.val_one, IsIdempotentElem.Corner.val_mul, val_drazinInverse_corner hp x,
    mul_sub, mul_one, ← mul_assoc p x.1, hp.isIdempotentElem.mul_corner_val]

/-- `x ∈ p A p` is `⋆`-DMP in the corner `StarRing` iff `x.1` is `⋆`-DMP in `A`. -/
theorem isStarDMP_corner_iff {p : A} (hp : IsStarProjection p)
    (x : hp.isIdempotentElem.Corner) : StarRing.IsStarDMP x ↔ StarRing.IsStarDMP x.1 := by
  let _ : StarRing hp.isIdempotentElem.Corner := instStarRingCorner hp
  rw [StarRing.isStarDMP_iff_isDrazinInvertible_and_isSelfAdjoint,
    StarRing.isStarDMP_iff_isDrazinInvertible_and_isSelfAdjoint, isDrazinInvertible_corner_iff hp x]
  refine and_congr_right' ⟨fun hsa ↦ ?_, fun hsa ↦ ?_⟩ <;> rw [isSelfAdjoint_iff] at hsa ⊢
  · simpa only [val_star_corner hp, IsIdempotentElem.Corner.val_mul,
      val_drazinInverse_corner hp] using congrArg Subtype.val hsa
  · exact Subtype.ext (by simpa only [val_star_corner hp, IsIdempotentElem.Corner.val_mul,
      val_drazinInverse_corner hp] using hsa)

/-- `x ∈ p A p` is EP in the corner `StarRing` iff `x.1` is EP in `A`. -/
theorem isEP_corner_iff {p : A} (hp : IsStarProjection p)
    (x : hp.isIdempotentElem.Corner) : StarRing.IsEP x ↔ StarRing.IsEP x.1 := by
  let _ : StarRing hp.isIdempotentElem.Corner := instStarRingCorner hp
  rw [StarRing.isEP_iff_isStarDMP_and_isGroupInvertible,
    StarRing.isEP_iff_isStarDMP_and_isGroupInvertible,
    isGroupInvertible_iff_isDrazinInvertible_and_posDrazinIndex_eq_one,
    isGroupInvertible_iff_isDrazinInvertible_and_posDrazinIndex_eq_one,
    isStarDMP_corner_iff hp x, isDrazinInvertible_corner_iff hp x, posDrazinIndex_corner hp x]

end StarCornerBridge

end Papers.arxiv_2307_09849
