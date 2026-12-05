module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farhodjon Arzikulov, Utkirbek Khakimov,
   "On some counterparts of Rickart $*$-algebras", arXiv:2310.11519v1,
   https://arxiv.org/abs/2310.11519. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_11519/README.md.
-/

public import Papers.arxiv_2310_11519.Defs

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Nilpotent Theory for Almost Inner Rickart Algebras (`arXiv:2310.11519v1`)

Formalization of the nilpotent-algebra and nilradical results for almost inner Rickart algebras
over `Papers.arxiv_2310_11519.Defs`, proved completely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2310_11519.lemma_1_0`: existence of an idempotent acting as a two-sided unit
  on all squares of elements from `S ∪ N`.
- `Papers.arxiv_2310_11519.eq_zero_of_no_nonzero_elem_sq_root`,
  `Papers.arxiv_2310_11519.theorem_1_2_of_sq_eq_zero`,
  `Papers.arxiv_2310_11519.theorem_1_2`, `Papers.arxiv_2310_11519.theorem_1_3`:
  characterization of nilpotent almost inner Rickart algebras as algebras where every square
  vanishes.
- `Papers.arxiv_2310_11519.lemma_2_71_of_existentialConditionB`,
  `Papers.arxiv_2310_11519.lemma_2_71`: inheritance of the almost inner Rickart property and
  Condition (B) by the semisimple subalgebra `S`.
- `Papers.arxiv_2310_11519.cube_eq_zero_of_ppow_four_eq_zero`,
  `Papers.arxiv_2310_11519.lemma_1_1_of_existentialConditionB`,
  `Papers.arxiv_2310_11519.lemma_1_1`,
  `Papers.arxiv_2310_11519.cube_eq_zero_of_isNilpotentSubalg`:
  vanishing of cubes of nilpotent elements in `S ∪ N` under Condition (B).
- `Papers.arxiv_2310_11519.triple_mul_eq_zero_of_cube_eq_zero`,
  `Papers.arxiv_2310_11519.comm_nilradical_sq_eq_zero`:
  polarization of vanishing cubes to vanishing triple products in commutative subalgebras and
  square-vanishing collapse for commutative two-sided ideals.

## Source correspondence

- `main.tex` (L169–236): `lemma_1_0`,
  `eq_zero_of_no_nonzero_elem_sq_root`, `theorem_1_2_of_sq_eq_zero`, `theorem_1_2`,
  `theorem_1_3`.
- `main.tex` (L250–276): `triple_mul_eq_zero_of_cube_eq_zero`.
- `main.tex` (L493–551): `lemma_2_71_of_existentialConditionB`,
  `lemma_2_71`, `cube_eq_zero_of_ppow_four_eq_zero`, `lemma_1_1_of_existentialConditionB`,
  `lemma_1_1`, `cube_eq_zero_of_isNilpotentSubalg`.
-/

public section

namespace Papers.arxiv_2310_11519

/-! ### 1. Positive-Power Monotonicity Helpers -/

private theorem ppow_eq_zero_of_le {A : Type*} [NonUnitalRing A] {a : A} {i j : ℕ+}
    (hij : i ≤ j) (hi : Semigroup.ppow a i = 0) : Semigroup.ppow a j = 0 := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact hi
  · have hlt_nat : (i : ℕ) < (j : ℕ) := hlt
    let d : ℕ+ := ⟨(j : ℕ) - (i : ℕ), Nat.sub_pos_of_lt hlt_nat⟩
    have hjd : i + d = j := PNat.eq (by rw [PNat.add_coe, PNat.mk_coe]; omega)
    rw [← hjd, Semigroup.ppow_add, hi, zero_mul]

private theorem ppow_ne_zero_of_le {A : Type*} [NonUnitalRing A] {a : A} {i j : ℕ+}
    (hij : i ≤ j) (hj : Semigroup.ppow a j ≠ 0) : Semigroup.ppow a i ≠ 0 :=
  fun hi ↦ hj (ppow_eq_zero_of_le hij hi)

private theorem ppow_two {A : Type*} [Semigroup A] (a : A) :
    Semigroup.ppow a 2 = a * a := by
  have h2 : (2 : ℕ+) = 1 + 1 := PNat.eq rfl
  rw [h2, Semigroup.ppow_succ, Semigroup.ppow_one]

private theorem ppow_four {A : Type*} [Semigroup A] (a : A) :
    Semigroup.ppow a 4 = a * (a * a) * a := by
  have h4 : (4 : ℕ+) = 2 + 1 + 1 := PNat.eq rfl
  rw [h4, Semigroup.ppow_succ, Semigroup.ppow_succ, ppow_two, mul_assoc a a a]

/-! ### 2. Unit Action on Squares and Nilpotent Almost Inner Rickart Algebras -/

/-- In any almost inner Rickart algebra decomposed as `S ⊕ N`, there exists an idempotent element
`e` acting as a two-sided identity on `a * a` for every `a ∈ S ∪ N`. -/
theorem lemma_1_0 {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    {S N : NonUnitalSubalgebra F A} (hA : IsAlmostInnerRickart S N) :
    ∃ e : A, IsIdempotentElem e ∧
      ∀ a ∈ (S : Set A) ∪ (N : Set A), e * (a * a) = a * a ∧ (a * a) * e = a * a := by
  obtain ⟨e, he, heq⟩ := isAlmostInnerRickart_iff.mp hA 0
  refine ⟨e, he, fun a ha ↦ ?_⟩
  have ha2_sq : a * a ∈ sqSet (S : Set A) ∪ sqSet (N : Set A) := by
    rcases ha with haS | haN
    · exact Set.mem_union_left _ (mul_self_mem_sqSet haS)
    · exact Set.mem_union_right _ (mul_self_mem_sqSet haN)
  have ha2_ann : a * a ∈ innerQuadAnn ({(0 : A)} : Set A) := by
    rw [innerQuadAnn_singleton_zero]
    exact Set.mem_univ _
  have ha2_peirce : a * a ∈ peirceCorner e := by
    have hmem : a * a ∈ peirceCorner e ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) := by
      rw [← heq]
      exact ⟨ha2_ann, ha2_sq⟩
    exact hmem.1
  exact (mem_peirceCorner_iff_mul_eq he).mp ha2_peirce

/-- If a nilpotent associative algebra has no nonzero nilpotent element admitting a square root,
then every element of the algebra squares to zero. -/
theorem eq_zero_of_no_nonzero_elem_sq_root {A : Type*} [NonUnitalRing A]
    (hAnil : IsNilpotentAlg A)
    (hno : ∀ b : A, IsElemNilpotent (b * b) → b * b = 0) :
    ∀ a : A, a * a = 0 :=
  fun a ↦ hno a (hAnil.isElemNilpotent (a * a))

/-- If every square vanishes in a non-unital associative algebra, then any two elements
anticommute: `a * b + b * a = 0`. -/
theorem mul_add_mul_comm_eq_zero_of_sq_eq_zero {A : Type*} [NonUnitalRing A]
    (hsq : ∀ a : A, a * a = 0) (a b : A) : a * b + b * a = 0 := by
  have h := hsq (a + b)
  rw [add_mul, mul_add, mul_add, hsq a, hsq b, zero_add, add_zero] at h
  exact h

/-- If every square vanishes in a non-unital associative algebra, then `a * b * a = 0` for all
elements `a` and `b`. -/
theorem mul_sandwich_eq_zero_of_sq_eq_zero {A : Type*} [NonUnitalRing A]
    (hsq : ∀ a : A, a * a = 0) (a b : A) : a * b * a = 0 := by
  have hcomm := mul_add_mul_comm_eq_zero_of_sq_eq_zero hsq a b
  have hmul : (a * b + b * a) * a = 0 := by rw [hcomm, zero_mul]
  rwa [add_mul, mul_assoc b a a, hsq a, mul_zero, add_zero] at hmul

/-- Any associative algebra in which every element squares to zero satisfies Condition (A)
with respect to the decomposition `⊥ ⊕ ⊤`. -/
theorem theorem_1_2_of_sq_eq_zero {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (hsq : ∀ a : A, a * a = 0) :
    IsAlmostInnerRickart (⊥ : NonUnitalSubalgebra F A) ⊤ := by
  rw [isAlmostInnerRickart_iff]
  have hsq_union :
      sqSet ((⊥ : NonUnitalSubalgebra F A) : Set A) ∪
        sqSet ((⊤ : NonUnitalSubalgebra F A) : Set A) = {(0 : A)} := by
    ext y
    simp only [Set.mem_union, mem_sqSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨a, _, rfl⟩ | ⟨a, _, rfl⟩)
      · exact hsq a
      · exact hsq a
    · rintro rfl
      exact Or.inr ⟨0, trivial, zero_mul 0⟩
  intro x
  refine ⟨0, isIdempotentElem_iff.mpr (zero_mul 0), ?_⟩
  rw [hsq_union]
  ext y
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff, mem_innerQuadAnn_singleton_iff,
    mem_peirceCorner_iff]
  constructor
  · rintro ⟨_, rfl⟩
    exact ⟨⟨0, by simp⟩, rfl⟩
  · rintro ⟨_, rfl⟩
    exact ⟨by simp, rfl⟩

/-- Every nilpotent associative algebra having no nonzero nilpotent element with a square root
is an almost inner Rickart algebra with respect to `⊥ ⊕ ⊤`. -/
theorem theorem_1_2 {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (hAnil : IsNilpotentAlg A)
    (hno : ∀ b : A, IsElemNilpotent (b * b) → b * b = 0) :
    IsAlmostInnerRickart (⊥ : NonUnitalSubalgebra F A) ⊤ :=
  theorem_1_2_of_sq_eq_zero (eq_zero_of_no_nonzero_elem_sq_root hAnil hno)

/-- A nilpotent associative algebra satisfies Condition (A) with respect to `⊥ ⊕ ⊤` if and
only if every element squares to zero. -/
theorem theorem_1_3 {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (hAnil : IsNilpotentAlg A) :
    IsAlmostInnerRickart (⊥ : NonUnitalSubalgebra F A) ⊤ ↔ ∀ a : A, a * a = 0 := by
  constructor
  · intro hA
    by_contra hnot
    push Not at hnot
    obtain ⟨a, ha2⟩ := hnot
    classical
    obtain ⟨m, hm⟩ := isElemNilpotent_iff.mp (hAnil.isElemNilpotent a)
    have hex : ∃ n : ℕ, ∃ hn : 0 < n, Semigroup.ppow a ⟨n, hn⟩ = 0 := ⟨(m : ℕ), m.pos, hm⟩
    let n : ℕ := Nat.find hex
    obtain ⟨hn_pos, hpn⟩ := Nat.find_spec hex
    have hn_ge3 : 3 ≤ n := by
      by_contra hlt
      push Not at hlt
      have hn_cases : n = 1 ∨ n = 2 := by omega
      rcases hn_cases with h1 | h2
      · have hp1 : (⟨n, hn_pos⟩ : ℕ+) = (1 : ℕ+) := PNat.eq h1
        rw [hp1, Semigroup.ppow_one] at hpn
        exact ha2 (by rw [hpn, zero_mul])
      · have hp2 : (⟨n, hn_pos⟩ : ℕ+) = (2 : ℕ+) := PNat.eq h2
        rw [hp2, ppow_two] at hpn
        exact ha2 hpn
    let k : ℕ+ := ⟨n - 1, by omega⟩
    have hk_ne : Semigroup.ppow a k ≠ 0 := by
      intro hk0
      exact Nat.find_min hex (m := n - 1) (by omega) ⟨by omega, hk0⟩
    have hk_succ : Semigroup.ppow a (k + 1) = 0 := by
      have hk1 : k + 1 = ⟨n, hn_pos⟩ := PNat.eq (by
        rw [PNat.add_coe, PNat.one_coe]; change (n - 1) + 1 = n; omega)
      rw [hk1]
      exact hpn
    let q : ℕ+ := ⟨(k : ℕ) / 2, by rw [PNat.mk_coe]; omega⟩
    let b : A := Semigroup.ppow a q
    have hqq_le : q + q ≤ k := (PNat.coe_le_coe _ _).mp (by
      rw [PNat.add_coe]; change (k : ℕ) / 2 + (k : ℕ) / 2 ≤ (k : ℕ); omega)
    have hb2_ne : b * b ≠ 0 := by
      have hbb : b * b = Semigroup.ppow a (q + q) := (Semigroup.ppow_add a q q).symm
      rw [hbb]
      exact ppow_ne_zero_of_le hqq_le hk_ne
    have hk1_le : k + 1 ≤ 1 + (q + q) + 1 := (PNat.coe_le_coe _ _).mp (by
      simp only [PNat.add_coe, PNat.one_coe]
      change (k : ℕ) + 1 ≤ 1 + ((k : ℕ) / 2 + (k : ℕ) / 2) + 1
      omega)
    have h_aba0 : a * (b * b) * a = 0 := by
      have hprod : a * (b * b) * a = Semigroup.ppow a (1 + (q + q) + 1) := by
        rw [Semigroup.ppow_add, Semigroup.ppow_add, Semigroup.ppow_one, ← Semigroup.ppow_add]
      rw [hprod]
      exact ppow_eq_zero_of_le hk1_le hk_succ
    have hmem_ann : b * b ∈ innerQuadAnn ({a} : Set A) :=
      mem_innerQuadAnn_singleton_iff.mpr h_aba0
    have hmem_sq :
        b * b ∈ sqSet ((⊥ : NonUnitalSubalgebra F A) : Set A) ∪
          sqSet ((⊤ : NonUnitalSubalgebra F A) : Set A) :=
      Set.mem_union_right _ (mul_self_mem_sqSet trivial)
    obtain ⟨e, he_id, heq⟩ := isAlmostInnerRickart_iff.mp hA a
    have hmem_peirce : b * b ∈ peirceCorner e := by
      have hmem : b * b ∈ peirceCorner e ∩
          (sqSet ((⊥ : NonUnitalSubalgebra F A) : Set A) ∪
            sqSet ((⊤ : NonUnitalSubalgebra F A) : Set A)) := by
        rw [← heq]
        exact ⟨hmem_ann, hmem_sq⟩
      exact hmem.1
    have he_mul := ((mem_peirceCorner_iff_mul_eq he_id).mp hmem_peirce).1
    have he0 : e = 0 := hAnil.eq_zero_of_isIdempotentElem he_id
    rw [he0, zero_mul] at he_mul
    exact hb2_ne he_mul.symm
  · exact theorem_1_2_of_sq_eq_zero

/-! ### 3. Inheritance on `S` and Vanishing of Cubes Under Condition (B) -/

/-- Under existential Condition (B), the subalgebra `S` itself satisfies the inner quadratic
annihilator equals Peirce corner identity on its own square set. -/
theorem innerQuadAnn_inter_sqSet_subalg_of_existentialConditionB
    {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    {S N : NonUnitalSubalgebra F A} (hEB : SatisfiesExistentialConditionB S N) (a : ↥S) :
    ∃ e : ↥S, IsIdempotentElem e ∧
      innerQuadAnn ({a} : Set ↥S) ∩ sqSet (Set.univ : Set ↥S) =
        peirceCorner e ∩ sqSet (Set.univ : Set ↥S) := by
  obtain ⟨e, heS, he_id, heq⟩ := satisfiesExistentialConditionB_iff.mp hEB (a : A)
  let eS : ↥S := ⟨e, heS⟩
  have heS_id : IsIdempotentElem eS := Subtype.ext he_id.eq
  refine ⟨eS, heS_id, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, mem_innerQuadAnn_singleton_iff]
  constructor
  · rintro ⟨haxa, hxsq⟩
    refine ⟨?_, hxsq⟩
    have hxA_ann : (x : A) ∈ innerQuadAnn ({(a : A)} : Set A) := by
      rw [mem_innerQuadAnn_singleton_iff]
      exact congrArg Subtype.val haxa
    have hxA_sq : (x : A) ∈ sqSet (S : Set A) ∪ sqSet (N : Set A) := by
      obtain ⟨y, _, hyx⟩ := mem_sqSet_iff.mp hxsq
      exact Set.mem_union_left _ (mem_sqSet_iff.mpr ⟨(y : A), y.prop, congrArg Subtype.val hyx⟩)
    have hxA_peirce : (x : A) ∈ peirceCorner e := by
      have hmem : (x : A) ∈ peirceCorner e ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) := by
        rw [← heq]
        exact ⟨hxA_ann, hxA_sq⟩
      exact hmem.1
    obtain ⟨hl, hr⟩ := (mem_peirceCorner_iff_mul_eq he_id).mp hxA_peirce
    exact (mem_peirceCorner_iff_mul_eq heS_id).mpr ⟨Subtype.ext hl, Subtype.ext hr⟩
  · rintro ⟨hx_peirce, hxsq⟩
    refine ⟨?_, hxsq⟩
    obtain ⟨s, hs⟩ := mem_peirceCorner_iff.mp hx_peirce
    have hxA_peirce : (x : A) ∈ peirceCorner e :=
      mem_peirceCorner_iff.mpr ⟨(s : A), congrArg Subtype.val hs⟩
    have hxA_sq : (x : A) ∈ sqSet (S : Set A) ∪ sqSet (N : Set A) := by
      obtain ⟨y, _, hyx⟩ := mem_sqSet_iff.mp hxsq
      exact Set.mem_union_left _ (mem_sqSet_iff.mpr ⟨(y : A), y.prop, congrArg Subtype.val hyx⟩)
    have hxA_ann : (x : A) ∈ innerQuadAnn ({(a : A)} : Set A) := by
      have hmem : (x : A) ∈ innerQuadAnn ({(a : A)} : Set A) ∩
          (sqSet (S : Set A) ∪ sqSet (N : Set A)) := by
        rw [heq]
        exact ⟨hxA_peirce, hxA_sq⟩
      exact hmem.1
    exact Subtype.ext (mem_innerQuadAnn_singleton_iff.mp hxA_ann)

/-- Under existential Condition (B) for `S ⊕ N`, the subalgebra `S` (viewed via `⊤ ⊕ ⊥`) is
an almost inner Rickart algebra and satisfies Condition (B). -/
theorem lemma_2_71_of_existentialConditionB
    {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    {S N : NonUnitalSubalgebra F A} (hEB : SatisfiesExistentialConditionB S N) :
    IsAlmostInnerRickart (⊤ : NonUnitalSubalgebra F ↥S) ⊥ ∧
      SatisfiesConditionB (⊤ : NonUnitalSubalgebra F ↥S) ⊥ := by
  have hsq_eq :
      sqSet ((⊤ : NonUnitalSubalgebra F ↥S) : Set ↥S) ∪
        sqSet ((⊥ : NonUnitalSubalgebra F ↥S) : Set ↥S) = sqSet (Set.univ : Set ↥S) := by
    ext x
    simp only [Set.mem_union, mem_sqSet_iff]
    constructor
    · rintro (⟨y, _, hy⟩ | ⟨y, _, hy⟩)
      · exact ⟨y, trivial, hy⟩
      · exact ⟨y, trivial, hy⟩
    · rintro ⟨y, _, hy⟩
      exact Or.inl ⟨y, trivial, hy⟩
  refine ⟨?_, ?_⟩
  · rw [isAlmostInnerRickart_iff]
    intro a
    obtain ⟨e, he_id, heq⟩ := innerQuadAnn_inter_sqSet_subalg_of_existentialConditionB hEB a
    refine ⟨e, he_id, ?_⟩
    rw [hsq_eq]
    exact heq
  · rw [satisfiesConditionB_iff]
    exact fun _ _ _ _ ↦ trivial

/-- If `A = S ⊕ N` is an almost inner Rickart algebra satisfying Condition (B), then the
subalgebra `S` (viewed via `⊤ ⊕ ⊥`) is also an almost inner Rickart algebra satisfying
Condition (B). -/
theorem lemma_2_71 {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] {S N : NonUnitalSubalgebra F A}
    (hA : IsAlmostInnerRickart S N) (hB : SatisfiesConditionB S N) :
    IsAlmostInnerRickart (⊤ : NonUnitalSubalgebra F ↥S) ⊥ ∧
      SatisfiesConditionB (⊤ : NonUnitalSubalgebra F ↥S) ⊥ :=
  lemma_2_71_of_existentialConditionB (hA.satisfiesExistentialConditionB hB)

/-- Under existential Condition (B), any element `a ∈ S ∪ N` satisfying `a^4 = 0` also
satisfies `a^3 = 0`. -/
theorem cube_eq_zero_of_ppow_four_eq_zero
    {F A : Type*} [CommSemiring F] [NonUnitalRing A] [Module F A]
    {S N : NonUnitalSubalgebra F A} (hEB : SatisfiesExistentialConditionB S N)
    {a : A} (ha : a ∈ (S : Set A) ∪ (N : Set A)) (h4 : Semigroup.ppow a 4 = 0) :
    a * a * a = 0 := by
  have h_aba : a * (a * a) * a = 0 := by rwa [← ppow_four]
  have ha2_ann : a * a ∈ innerQuadAnn ({a} : Set A) :=
    mem_innerQuadAnn_singleton_iff.mpr h_aba
  have ha2_sq : a * a ∈ sqSet (S : Set A) ∪ sqSet (N : Set A) := by
    rcases ha with haS | haN
    · exact Set.mem_union_left _ (mul_self_mem_sqSet haS)
    · exact Set.mem_union_right _ (mul_self_mem_sqSet haN)
  obtain ⟨e, heS, he_id, heq⟩ := satisfiesExistentialConditionB_iff.mp hEB a
  have ha2_peirce : a * a ∈ peirceCorner e := by
    have hmem : a * a ∈ peirceCorner e ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) := by
      rw [← heq]
      exact ⟨ha2_ann, ha2_sq⟩
    exact hmem.1
  have he_a2 : e * (a * a) = a * a := ((mem_peirceCorner_iff_mul_eq he_id).mp ha2_peirce).1
  have he_sq : e ∈ sqSet (S : Set A) ∪ sqSet (N : Set A) :=
    Set.mem_union_left _ (mem_sqSet_iff.mpr ⟨e, heS, he_id.eq⟩)
  have he_ann : e ∈ innerQuadAnn ({a} : Set A) := by
    have hmem : e ∈ innerQuadAnn ({a} : Set A) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) := by
      rw [heq]
      exact ⟨self_mem_peirceCorner he_id, he_sq⟩
    exact hmem.1
  have haea : a * e * a = 0 := mem_innerQuadAnn_singleton_iff.mp he_ann
  calc
    a * a * a = a * (a * a) := mul_assoc a a a
    _ = a * (e * (a * a)) := by rw [he_a2]
    _ = a * e * a * a := by rw [← mul_assoc a e (a * a), ← mul_assoc (a * e) a a]
    _ = 0 * a := by rw [haea]
    _ = 0 := zero_mul a

/-- Under existential Condition (B), every nilpotent element `a ∈ S ∪ N` satisfies
`a * a * a = 0`. -/
theorem lemma_1_1_of_existentialConditionB
    {F A : Type*} [CommSemiring F] [NonUnitalRing A] [Module F A]
    {S N : NonUnitalSubalgebra F A} (hEB : SatisfiesExistentialConditionB S N)
    {a : A} (ha : a ∈ (S : Set A) ∪ (N : Set A)) (hnil : IsElemNilpotent a) :
    a * a * a = 0 := by
  have hstrong : ∀ n : ℕ, ∀ (hn : 0 < n) (x : A),
      x ∈ (S : Set A) ∪ (N : Set A) → Semigroup.ppow x ⟨n, hn⟩ = 0 → x * x * x = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro hn x hx hpow
        by_cases hle4 : n ≤ 4
        · have hn_cases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
          rcases hn_cases with h1 | h2 | h3 | h4
          · have hp1 : (⟨n, hn⟩ : ℕ+) = (1 : ℕ+) := PNat.eq h1
            rw [hp1, Semigroup.ppow_one] at hpow
            rw [hpow, zero_mul, zero_mul]
          · have hp2 : (⟨n, hn⟩ : ℕ+) = (2 : ℕ+) := PNat.eq h2
            rw [hp2, ppow_two] at hpow
            rw [hpow, zero_mul]
          · have hp3 : (⟨n, hn⟩ : ℕ+) = (3 : ℕ+) := PNat.eq h3
            have h3p : (3 : ℕ+) = (2 : ℕ+) + (1 : ℕ+) := PNat.eq rfl
            rw [hp3, h3p, Semigroup.ppow_succ, ppow_two] at hpow
            exact hpow
          · have hp4 : (⟨n, hn⟩ : ℕ+) = (4 : ℕ+) := PNat.eq h4
            rw [hp4] at hpow
            exact cube_eq_zero_of_ppow_four_eq_zero hEB hx hpow
        · push Not at hle4
          let m : ℕ := (n + 1) / 2
          have hm_pos : 0 < m := by dsimp [m]; omega
          have hm_lt : m < n := by dsimp [m]; omega
          have hx2_mem : x * x ∈ (S : Set A) ∪ (N : Set A) := by
            rcases hx with hxS | hxN
            · exact Set.mem_union_left _ (mul_mem hxS hxS)
            · exact Set.mem_union_right _ (mul_mem hxN hxN)
          let mp : ℕ+ := ⟨m, hm_pos⟩
          have h2m_ge : ⟨n, hn⟩ ≤ (2 : ℕ+) * mp := (PNat.coe_le_coe _ _).mp (by
            rw [PNat.mul_coe]; dsimp [mp, m]; omega)
          have hx2_pow : Semigroup.ppow (x * x) mp = 0 := by
            rw [← ppow_two, ← Semigroup.ppow_mul]
            exact ppow_eq_zero_of_le h2m_ge hpow
          have hx6 : (x * x) * (x * x) * (x * x) = 0 :=
            ih m hm_lt hm_pos (x * x) hx2_mem hx2_pow
          have hx2_ann : x * x ∈ innerQuadAnn ({x * x} : Set A) :=
            mem_innerQuadAnn_singleton_iff.mpr hx6
          have hx2_sq : x * x ∈ sqSet (S : Set A) ∪ sqSet (N : Set A) := by
            rcases hx with hxS | hxN
            · exact Set.mem_union_left _ (mul_self_mem_sqSet hxS)
            · exact Set.mem_union_right _ (mul_self_mem_sqSet hxN)
          obtain ⟨f, hfS, hf_id, heq_f⟩ := satisfiesExistentialConditionB_iff.mp hEB (x * x)
          have hx2_peirce : x * x ∈ peirceCorner f := by
            have hmem : x * x ∈ peirceCorner f ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) := by
              rw [← heq_f]
              exact ⟨hx2_ann, hx2_sq⟩
            exact hmem.1
          have hf_x2 : f * (x * x) = x * x :=
            ((mem_peirceCorner_iff_mul_eq hf_id).mp hx2_peirce).1
          have hf_sq : f ∈ sqSet (S : Set A) ∪ sqSet (N : Set A) :=
            Set.mem_union_left _ (mem_sqSet_iff.mpr ⟨f, hfS, hf_id.eq⟩)
          have hf_ann : f ∈ innerQuadAnn ({x * x} : Set A) := by
            have hmem : f ∈ innerQuadAnn ({x * x} : Set A) ∩
                (sqSet (S : Set A) ∪ sqSet (N : Set A)) := by
              rw [heq_f]
              exact ⟨self_mem_peirceCorner hf_id, hf_sq⟩
            exact hmem.1
          have hx2_f_x2 : (x * x) * f * (x * x) = 0 :=
            mem_innerQuadAnn_singleton_iff.mp hf_ann
          have hx4 : Semigroup.ppow x 4 = 0 := by
            rw [ppow_four, ← mul_assoc x x x, mul_assoc (x * x) x x]
            calc
              (x * x) * (x * x) = (x * x) * (f * (x * x)) := by rw [hf_x2]
              _ = (x * x) * f * (x * x) := (mul_assoc (x * x) f (x * x)).symm
              _ = 0 := hx2_f_x2
          exact cube_eq_zero_of_ppow_four_eq_zero hEB hx hx4
  obtain ⟨k, hk⟩ := isElemNilpotent_iff.mp hnil
  have hk' : Semigroup.ppow a ⟨(k : ℕ), k.pos⟩ = 0 := by
    have hkeq : (⟨(k : ℕ), k.pos⟩ : ℕ+) = k := PNat.eq rfl
    rwa [hkeq]
  exact hstrong (k : ℕ) k.pos a ha hk'

/-- In an almost inner Rickart algebra satisfying Condition (B), every nilpotent element
`a ∈ S ∪ N` satisfies `a * a * a = 0`. -/
theorem lemma_1_1 {F A : Type*} [CommSemiring F] [NonUnitalRing A] [Module F A]
    {S N : NonUnitalSubalgebra F A} (hA : IsAlmostInnerRickart S N)
    (hB : SatisfiesConditionB S N) {a : A} (ha : a ∈ (S : Set A) ∪ (N : Set A))
    (hnil : IsElemNilpotent a) : a * a * a = 0 :=
  lemma_1_1_of_existentialConditionB (hA.satisfiesExistentialConditionB hB) ha hnil

/-- In an almost inner Rickart algebra satisfying Condition (B), every element of a nilpotent
subalgebra `N` has vanishing cube. -/
theorem cube_eq_zero_of_isNilpotentSubalg {F A : Type*} [CommRing F] [NonUnitalRing A]
    [Module F A] {S N : NonUnitalSubalgebra F A} (hA : IsAlmostInnerRickart S N)
    (hB : SatisfiesConditionB S N) (hNnil : IsNilpotentSubalg N) :
    ∀ a ∈ N, a * a * a = 0 :=
  fun _ ha ↦ lemma_1_1 hA hB (Or.inr ha) (hNnil.isElemNilpotent ha)

/-- In an almost inner Rickart algebra satisfying Condition (B), the cube set of a nilpotent
subalgebra `N` is contained in `{0}`. -/
theorem cubeSet_subset_zero_of_isNilpotentSubalg {F A : Type*} [CommRing F] [NonUnitalRing A]
    [Module F A] {S N : NonUnitalSubalgebra F A} (hA : IsAlmostInnerRickart S N)
    (hB : SatisfiesConditionB S N) (hNnil : IsNilpotentSubalg N) :
    cubeSet (N : Set A) ⊆ {(0 : A)} := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := mem_cubeSet_iff.mp hx
  exact Set.mem_singleton_iff.mpr (cube_eq_zero_of_isNilpotentSubalg hA hB hNnil a ha)

/-- In an almost inner Rickart algebra satisfying Condition (B), the cube set of a nilpotent
subalgebra `N` equals `{0}`. -/
theorem cubeSet_eq_zero_of_isNilpotentSubalg {F A : Type*} [CommRing F] [NonUnitalRing A]
    [Module F A] {S N : NonUnitalSubalgebra F A} (hA : IsAlmostInnerRickart S N)
    (hB : SatisfiesConditionB S N) (hNnil : IsNilpotentSubalg N) :
    cubeSet (N : Set A) = {(0 : A)} := by
  refine Set.Subset.antisymm (cubeSet_subset_zero_of_isNilpotentSubalg hA hB hNnil) ?_
  intro x hx
  rw [Set.mem_singleton_iff.mp hx]
  exact mem_cubeSet_iff.mpr ⟨0, zero_mem N, by simp⟩

/-! ### 4. Polarization and Commutative Two-Sided Nilradical Collapse -/

/-- Over a field of characteristic not `2` and not `3`, if every element of a commutative
non-unital subalgebra `N` cubes to zero, then every triple product `a * b * c` of elements of
`N` vanishes. -/
theorem triple_mul_eq_zero_of_cube_eq_zero {F A : Type*} [Field F] [NonUnitalRing A]
    [Module F A] [SMulCommClass F A A] [IsScalarTower F A A]
    {N : NonUnitalSubalgebra F A} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hNcomm : IsCommSubalg N) (hcube : ∀ a ∈ N, a * a * a = 0) :
    ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, a * b * c = 0 := by
  have haab : ∀ x ∈ N, ∀ y ∈ N, x * x * y = 0 := by
    intro x hx y hy
    have hxy := isCommSubalg_iff.mp hNcomm x hx y hy
    have hx3 : x * x * x = 0 := hcube x hx
    have hy3 : y * y * y = 0 := hcube y hy
    have hadd3 : (x + y) * (x + y) * (x + y) = 0 := hcube (x + y) (add_mem hx hy)
    have hsub3 : (x - y) * (x - y) * (x - y) = 0 := hcube (x - y) (sub_mem hx hy)
    have h_xyx : x * y * x = x * x * y := by rw [mul_assoc, ← hxy, ← mul_assoc]
    have h_yxx : y * x * x = x * x * y := by rw [← hxy, h_xyx]
    have h_xyy : x * y * y = y * y * x := by rw [hxy, mul_assoc, hxy, ← mul_assoc]
    have h_yxy : y * x * y = y * y * x := by rw [mul_assoc, hxy, ← mul_assoc]
    have h1 : (x + y) * (x + y) * (x + y) =
        (x * x * y + x * x * y + x * x * y) + (y * y * x + y * y * x + y * y * x) := by
      simp only [mul_add, add_mul]
      rw [hx3, hy3, h_xyx, h_yxx, h_xyy, h_yxy]
      abel
    have h2' : (x - y) * (x - y) * (x - y) =
        -(x * x * y + x * x * y + x * x * y) + (y * y * x + y * y * x + y * y * x) := by
      simp only [mul_sub, sub_mul]
      rw [hx3, hy3, h_xyx, h_yxx, h_xyy, h_yxy]
      abel
    have hdiff : (x + y) * (x + y) * (x + y) - (x - y) * (x - y) * (x - y) = 0 := by
      rw [hadd3, hsub3, sub_zero]
    rw [h1, h2'] at hdiff
    have h3eq : (3 : F) = 1 + 1 + 1 := by ring
    have h2eq : (2 : F) = 1 + 1 := by ring
    have h6 : ((2 : F) * (3 : F)) • (x * x * y) = 0 := by
      have hsum : (x * x * y + x * x * y + x * x * y) +
          (y * y * x + y * y * x + y * y * x) -
          (-(x * x * y + x * x * y + x * x * y) +
            (y * y * x + y * y * x + y * y * x)) =
          ((2 : F) * (3 : F)) • (x * x * y) := by
        rw [mul_smul, h2eq, add_smul, one_smul, h3eq, add_smul, add_smul, one_smul]
        abel
      rwa [hsum] at hdiff
    exact (smul_eq_zero.mp h6).resolve_left (mul_ne_zero h2 h3)
  intro a ha b hb c hc
  have ha_sq : ∀ y ∈ N, a * (y * y) = 0 := by
    intro y hy
    rw [isCommSubalg_iff.mp hNcomm a ha (y * y) (mul_mem hy hy)]
    exact haab y hy a ha
  have hbc_comm := isCommSubalg_iff.mp hNcomm b hb c hc
  have h2eq : (2 : F) = 1 + 1 := by ring
  have h_mid : (b + c) * (b + c) - b * b - c * c = (2 : F) • (b * c) := by
    rw [h2eq, add_smul, one_smul]
    simp only [mul_add, add_mul]
    rw [← hbc_comm]
    abel
  have h_inner : (2 : F)⁻¹ • ((b + c) * (b + c) - b * b - c * c) = b * c := by
    rw [h_mid, inv_smul_smul₀ h2]
  have h_eq : a * b * c = ((2 : F)⁻¹ • a) * ((b + c) * (b + c) - b * b - c * c) := by
    rw [smul_mul_assoc, ← mul_smul_comm, h_inner, mul_assoc]
  have h_van : ((2 : F)⁻¹ • a) * ((b + c) * (b + c) - b * b - c * c) = 0 := by
    rw [smul_mul_assoc, mul_sub, mul_sub, ha_sq (b + c) (add_mem hb hc), ha_sq b hb,
      ha_sq c hc, sub_zero, sub_zero, smul_zero]
  rw [h_eq, h_van]

/-- If `N` is a commutative two-sided ideal in an algebra over a field of characteristic not `2`,
and an element `e` satisfies `e * (a * a) = a * a` and `a * e * a = 0` for all `a ∈ N`, then
every product `x * y` of elements of `N` vanishes. -/
theorem comm_nilradical_sq_eq_zero {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [SMulCommClass F A A] [IsScalarTower F A A] {N : NonUnitalSubalgebra F A}
    (h2 : (2 : F) ≠ 0) (hN2 : IsTwoSided N) (hNcomm : IsCommSubalg N)
    {e : A} (he_left : ∀ a ∈ N, e * (a * a) = a * a)
    (he_ann : ∀ a ∈ N, a * e * a = 0) :
    ∀ x ∈ N, ∀ y ∈ N, x * y = 0 := by
  have hsq : ∀ a ∈ N, a * a = 0 := by
    intro a ha
    have hea : e * a ∈ N := hN2.mul_mem_left e ha
    calc
      a * a = e * (a * a) := (he_left a ha).symm
      _ = (e * a) * a := (mul_assoc e a a).symm
      _ = a * (e * a) := isCommSubalg_iff.mp hNcomm (e * a) hea a ha
      _ = a * e * a := (mul_assoc a e a).symm
      _ = 0 := he_ann a ha
  intro x hx y hy
  have hxy_sq : (x + y) * (x + y) = 0 := hsq (x + y) (add_mem hx hy)
  have hx2 : x * x = 0 := hsq x hx
  have hy2 : y * y = 0 := hsq y hy
  have hxy_comm := isCommSubalg_iff.mp hNcomm x hx y hy
  have h2eq : (2 : F) = 1 + 1 := by ring
  have h2xy_eq : (2 : F) • (x * y) = (x + y) * (x + y) - x * x - y * y := by
    rw [h2eq, add_smul, one_smul, add_mul, mul_add, mul_add, hx2, hy2, ← hxy_comm]
    abel
  have h_mul_smul : x * ((2 : F) • y) = 0 := by
    rw [mul_smul_comm, h2xy_eq, hxy_sq, hx2, hy2, sub_zero, sub_zero]
  calc
    x * y = ((2 : F)⁻¹ • x) * ((2 : F) • y) := by
      rw [smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ h2]
    _ = (2 : F)⁻¹ • (x * ((2 : F) • y)) := smul_mul_assoc _ _ _
    _ = 0 := by rw [h_mul_smul, smul_zero]

end Papers.arxiv_2310_11519
