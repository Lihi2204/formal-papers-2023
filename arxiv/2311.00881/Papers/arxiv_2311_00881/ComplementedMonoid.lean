module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. L. Anisimov, G. A. Kameneva, V. V.
   Vershinin, "On the generating function and growth of the positive singular braid monoid",
   arXiv:2311.00881, https://arxiv.org/abs/2311.00881, DOI:
   https://doi.org/10.1016/j.jpaa.2024.107641. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Divisibility.Lcm
public import PaperLib.RingTheory.PowerSeries.SemiringRational
public import Mathlib.Algebra.PresentedMonoid.Basic

import Mathlib.Data.Multiset.DershowitzManna

/-!
# Homogeneous Complemented Monoid Presentations and Spherical Growth Rationality

This module develops the theory of homogeneous complemented monoid presentations following
Brieskorn–Saito, Dehornoy, and Corran, together with the inclusion–exclusion formula proving that
the spherical generating series of any finitely generated homogeneous complemented monoid
satisfying the cube condition is rational over $\mathbb{Z}$.

## Main declarations

- `Papers.arxiv_2311_00881.Complemented.ComplementPresentation`: a homogeneous complemented
  monoid presentation on a generating set $S$.
- `Papers.arxiv_2311_00881.Complemented.ComplementPresentation.Presented`, `ofWord`, `gen`,
  `lift`, `wordLen`, `hasNoNontrivialUnit`: the presented monoid, canonical word evaluation,
  universal property, homogeneous word length, and unit-freeness.
- `Papers.arxiv_2311_00881.Complemented.ComplementPresentation.RevStep`, `Reverses`, `ZigZag`,
  `reverses_sound`: Dehornoy's right-reversing calculus, signed-path zigzag semantics, and
  soundness.
- `Papers.arxiv_2311_00881.Complemented.ComplementPresentation.SatisfiesCubeCondition`,
  `GenLcmBound`, `genLcmBound_of_cubeCondition`, `gen_mul_eq_gen_mul_iff`, `isLeftCancelMul`,
  `reverses_of_mul_eq`, `exists_isRightLcm_of_common_mul`, `exists_isRightLcmSet_finset`:
  the cube condition and Dehornoy's theorem yielding left cancellation, completeness of reversing,
  and existence of conditional right least common multiples.
- `Papers.arxiv_2311_00881.Complemented.ComplementPresentation.lengthSlice`, `lengthCount`,
  `growthSeries`, `HasCommonRightMultiple`, `rightLcmFinset`, `denomPoly`,
  `denomPoly_coeff_zero`, `denomPoly_mul_growthSeries`, `isSemiringRational_growthSeries`:
  the spherical generating series, inclusion–exclusion denominator polynomial, inversion identity,
  and $\mathbb{Z}$-rationality.

## Source correspondence

Foundational monoid-presentation and inclusion–exclusion rationality infrastructure supporting
`arXiv:2311.00881` (`\label{theorem1}` and `\label{theorem2}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_00881.Complemented

/-- A homogeneous complemented presentation on a generating set $S$: each pair $(a, b)$ either has
a chosen complement word `comp a b : Option (List S)` of matching length with `comp b a`, or no
relation between $a$ and $b$. -/
@[ext]
structure ComplementPresentation (S : Type*) where
  /-- The complement word assigned to an ordered pair of generators $(a, b)$. -/
  comp : S → S → Option (List S)
  /-- The complement of a generator with itself is the empty word. -/
  comp_self : ∀ a, comp a a = some []
  /-- Existence of complements is symmetric in the pair of generators. -/
  isSome_comm : ∀ a b, (comp a b).isSome ↔ (comp b a).isSome
  /-- Complementary words in a defining relation have equal length (homogeneity). -/
  length_comm : ∀ {a b u v}, comp a b = some u → comp b a = some v → u.length = v.length
  /-- Distinct generators have nonempty complement words whenever a complement exists. -/
  ne_nil_of_ne : ∀ {a b u}, a ≠ b → comp a b = some u → u ≠ []

namespace ComplementPresentation

section Basic

variable {S : Type*} (P : ComplementPresentation S)

/-- Defining binary relation on `FreeMonoid S` associated with a complemented presentation `P`:
$a u \sim b v$ whenever `P.comp a b = some u` and `P.comp b a = some v`. -/
def rel (x y : FreeMonoid S) : Prop :=
  ∃ a b u v, P.comp a b = some u ∧ P.comp b a = some v ∧
    x = FreeMonoid.ofList (a :: u) ∧ y = FreeMonoid.ofList (b :: v)

/-- Unfolding characterization of `ComplementPresentation.rel`. -/
@[simp, grind =]
lemma rel_iff (x y : FreeMonoid S) :
    P.rel x y ↔ ∃ a b u v, P.comp a b = some u ∧ P.comp b a = some v ∧
      x = FreeMonoid.ofList (a :: u) ∧ y = FreeMonoid.ofList (b :: v) := Iff.rfl

/-- Symmetry of the defining relation `P.rel`. -/
lemma rel_symm {x y : FreeMonoid S} (h : P.rel x y) : P.rel y x := by
  rcases h with ⟨a, b, u, v, hu, hv, rfl, rfl⟩
  exact ⟨b, a, v, u, hv, hu, rfl, rfl⟩

/-- The monoid presented by the homogeneous complemented presentation `P`. -/
abbrev Presented : Type _ := PresentedMonoid P.rel

/-- Evaluation of a word `w : List S` in the presented monoid `P.Presented`. -/
def ofWord (w : List S) : P.Presented :=
  PresentedMonoid.mk P.rel (FreeMonoid.ofList w)

/-- Definitional equation for `ofWord`. -/
lemma ofWord_def (w : List S) : P.ofWord w = PresentedMonoid.mk P.rel (FreeMonoid.ofList w) := rfl

/-- The canonical generator of `P.Presented` corresponding to `s : S`. -/
def gen (s : S) : P.Presented :=
  PresentedMonoid.of P.rel s

/-- Definitional equation for `gen`. -/
lemma gen_def (s : S) : P.gen s = PresentedMonoid.of P.rel s := rfl

@[simp, grind =] lemma ofWord_nil : P.ofWord [] = 1 := rfl
@[grind =] lemma ofWord_singleton (s : S) : P.ofWord [s] = P.gen s := rfl
@[simp, grind =] lemma ofWord_cons (s : S) (w : List S) :
    P.ofWord (s :: w) = P.gen s * P.ofWord w := rfl
@[simp, grind =] lemma ofWord_append (w₁ w₂ : List S) :
    P.ofWord (w₁ ++ w₂) = P.ofWord w₁ * P.ofWord w₂ := rfl

/-- Every element of `P.Presented` is represented by some word over `S`. -/
lemma ofWord_surjective : Function.Surjective P.ofWord := fun x ↦ by
  rcases PresentedMonoid.surjective_mk x with ⟨w, rfl⟩
  exact ⟨w.toList, rfl⟩

/-- Defining relation in `P.Presented`: if `P.comp a b = some u` and `P.comp b a = some v`, then
`P.gen a * P.ofWord u = P.gen b * P.ofWord v`. -/
lemma gen_mul_ofWord_comp {a b : S} {u v : List S}
    (hu : P.comp a b = some u) (hv : P.comp b a = some v) :
    P.gen a * P.ofWord u = P.gen b * P.ofWord v := by
  change P.ofWord (a :: u) = P.ofWord (b :: v)
  exact PresentedMonoid.mk_eq_mk_of_rel ⟨a, b, u, v, hu, hv, rfl, rfl⟩

/-- Universal property of `P.Presented`: any map `f : S → M` respecting the complemented relations
extends uniquely to a monoid homomorphism `P.Presented →* M`. -/
def lift {M : Type*} [_root_.Monoid M] (f : S → M)
    (hf : ∀ {a b : S} {u v : List S}, P.comp a b = some u → P.comp b a = some v →
      f a * (u.map f).prod = f b * (v.map f).prod) : P.Presented →* M :=
  PresentedMonoid.lift f fun x y hxy ↦ by
    rcases hxy with ⟨a, b, u, v, hu, hv, rfl, rfl⟩
    simpa [FreeMonoid.lift_ofList] using hf hu hv

/-- Definitional evaluation of `P.lift` on a generator. -/
@[simp, grind =]
lemma lift_gen {M : Type*} [_root_.Monoid M] (f : S → M)
    (hf : ∀ {a b : S} {u v : List S}, P.comp a b = some u → P.comp b a = some v →
      f a * (u.map f).prod = f b * (v.map f).prod) (s : S) :
    P.lift f hf (P.gen s) = f s := rfl

/-- Evaluation of `P.lift` on a word. -/
@[simp, grind =]
lemma lift_ofWord {M : Type*} [_root_.Monoid M] (f : S → M)
    (hf : ∀ {a b : S} {u v : List S}, P.comp a b = some u → P.comp b a = some v →
      f a * (u.map f).prod = f b * (v.map f).prod) (w : List S) :
    P.lift f hf (P.ofWord w) = (w.map f).prod := by
  induction w with
  | nil => simp
  | cons s w ih => simp [map_mul, ih]

/-- Two monoid homomorphisms out of `P.Presented` agree if they agree on all generators. -/
lemma hom_ext {M : Type*} [_root_.Monoid M] {φ ψ : P.Presented →* M}
    (h : ∀ s : S, φ (P.gen s) = ψ (P.gen s)) : φ = ψ :=
  PresentedMonoid.ext P.rel h

/-- The multiplicative length homomorphism `P.Presented →* Multiplicative ℕ` sending every
generator to `Multiplicative.ofAdd 1`. -/
def wordLenHom : P.Presented →* Multiplicative ℕ :=
  P.lift (fun _ ↦ Multiplicative.ofAdd 1) fun hu hv ↦ by
    have hlen : ∀ l : List S,
        (l.map fun _ ↦ Multiplicative.ofAdd (1 : ℕ)).prod = Multiplicative.ofAdd l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons _ t ih =>
        rw [List.map_cons, List.prod_cons, ih, ← ofAdd_add, List.length_cons, Nat.add_comm]
    rw [hlen, hlen, P.length_comm hu hv]

/-- The homogeneous word length of an element of `P.Presented`. -/
def wordLen (x : P.Presented) : ℕ :=
  Multiplicative.toAdd (P.wordLenHom x)

/-- Definitional equation for `wordLen`. -/
lemma wordLen_def (x : P.Presented) : P.wordLen x = Multiplicative.toAdd (P.wordLenHom x) := rfl

@[simp, grind =] lemma wordLen_one : P.wordLen 1 = 0 := by simp [wordLen_def]

@[simp, grind =] lemma wordLen_mul (x y : P.Presented) :
    P.wordLen (x * y) = P.wordLen x + P.wordLen y := by simp [wordLen_def, map_mul]

@[simp, grind =] lemma wordLen_gen (s : S) : P.wordLen (P.gen s) = 1 := by
  simp [wordLen_def, wordLenHom]

@[simp, grind =] lemma wordLen_ofWord (w : List S) : P.wordLen (P.ofWord w) = w.length := by
  induction w with
  | nil => simp
  | cons s w ih => simp [ih, Nat.add_comm]

/-- An element of `P.Presented` has word length `0` if and only if it is `1`. -/
@[simp, grind =]
lemma wordLen_eq_zero_iff (x : P.Presented) : P.wordLen x = 0 ↔ x = 1 := by
  constructor
  · intro h
    rcases P.ofWord_surjective x with ⟨w, rfl⟩
    rw [wordLen_ofWord, List.length_eq_zero_iff] at h
    rw [h, ofWord_nil]
  · rintro rfl; exact P.wordLen_one

/-- Every generator of `P.Presented` is distinct from `1`. -/
lemma gen_ne_one (s : S) : P.gen s ≠ 1 := fun h ↦ by
  have := congrArg P.wordLen h; simp at this

/-- Every homogeneous complemented monoid has no nontrivial units. -/
theorem hasNoNontrivialUnit : Monoid.HasNoNontrivialUnit P.Presented :=
  Monoid.hasNoNontrivialUnit_of_length P.wordLen P.wordLen_mul P.wordLen_eq_zero_iff

/-- Every non-identity element of `P.Presented` is left-divisible by some generator. -/
lemma exists_gen_leftDvd_of_ne_one {x : P.Presented} (hx : x ≠ 1) :
    ∃ s : S, Monoid.LeftDvd (P.gen s) x := by
  rcases P.ofWord_surjective x with ⟨w, rfl⟩
  cases w with
  | nil => exact (hx rfl).elim
  | cons s t => exact ⟨s, P.ofWord t, rfl⟩

/-- A non-identity element has strictly positive word length. -/
lemma wordLen_pos_of_ne_one {x : P.Presented} (hx : x ≠ 1) : 0 < P.wordLen x :=
  Nat.pos_of_ne_zero (mt (P.wordLen_eq_zero_iff x).mp hx)

end Basic

section RightReversing

variable {S : Type*} (P : ComplementPresentation S)

/-- A single right-reversing step replacing an adjacent negative-positive pair
`[(false, a), (true, b)]` by `u.map (true, ·) ++ v.reverse.map (false, ·)` where
`P.comp a b = some u` and `P.comp b a = some v`. -/
inductive RevStep : List (Bool × S) → List (Bool × S) → Prop
  | mk (pre suf : List (Bool × S)) (a b : S) (u v : List S)
      (hu : P.comp a b = some u) (hv : P.comp b a = some v) :
      RevStep (pre ++ [(false, a), (true, b)] ++ suf)
        (pre ++ u.map (true, ·) ++ v.reverse.map (false, ·) ++ suf)

/-- Right-reversing relation: `x⁻¹ y` reverses to `v' (u')⁻¹` in finitely many `RevStep` moves. -/
def Reverses (x y v' u' : List S) : Prop :=
  Relation.ReflTransGen P.RevStep
    (x.reverse.map (false, ·) ++ y.map (true, ·))
    (v'.map (true, ·) ++ u'.reverse.map (false, ·))

/-- Unfolding characterization of `Reverses`. -/
lemma reverses_def (x y v' u' : List S) :
    P.Reverses x y v' u' ↔
      Relation.ReflTransGen P.RevStep
        (x.reverse.map (false, ·) ++ y.map (true, ·))
        (v'.map (true, ·) ++ u'.reverse.map (false, ·)) := Iff.rfl

/-- Signed-word zigzag semantics in `P.Presented`: a signed word `w : List (Bool × S)` connects
`u` to `v` via right-multiplications (`false` moves up by a generator, `true` moves down by a
generator). -/
inductive ZigZag : List (Bool × S) → P.Presented → P.Presented → Prop
  | nil (u : P.Presented) : ZigZag [] u u
  | cons_inv (a : S) (rest : List (Bool × S)) (u v : P.Presented) :
      ZigZag rest (P.gen a * u) v → ZigZag ((false, a) :: rest) u v
  | cons_pos (b : S) (rest : List (Bool × S)) (u w v : P.Presented) :
      u = P.gen b * w → ZigZag rest w v → ZigZag ((true, b) :: rest) u v

/-- Concatenation characterization of `ZigZag`. -/
lemma zigZag_append {w₁ w₂ : List (Bool × S)} {u v : P.Presented} :
    P.ZigZag (w₁ ++ w₂) u v ↔ ∃ m : P.Presented, P.ZigZag w₁ u m ∧ P.ZigZag w₂ m v := by
  induction w₁ generalizing u with
  | nil =>
    exact ⟨fun h ↦ ⟨u, ZigZag.nil u, h⟩, fun ⟨_, h₁, h₂⟩ ↦ by cases h₁; exact h₂⟩
  | cons head tail ih =>
    rcases head with ⟨sgn, s⟩
    cases sgn with
    | false =>
      constructor
      · intro h; cases h with
        | cons_inv _ _ _ _ htail =>
          rcases ih.mp htail with ⟨m, h₁, h₂⟩
          exact ⟨m, ZigZag.cons_inv s tail u m h₁, h₂⟩
      · rintro ⟨m, h₁, h₂⟩; cases h₁ with
        | cons_inv _ _ _ _ htail =>
          exact ZigZag.cons_inv s (tail ++ w₂) u v (ih.mpr ⟨m, htail, h₂⟩)
    | true =>
      constructor
      · intro h; cases h with
        | cons_pos _ _ _ w _ hu htail =>
          rcases ih.mp htail with ⟨m, h₁, h₂⟩
          exact ⟨m, ZigZag.cons_pos s tail u w m hu h₁, h₂⟩
      · rintro ⟨m, h₁, h₂⟩; cases h₁ with
        | cons_pos _ _ _ w _ hu htail =>
          exact ZigZag.cons_pos s (tail ++ w₂) u w v hu (ih.mpr ⟨m, htail, h₂⟩)

/-- ZigZag semantics along a purely negative word `x.reverse.map (false, ·)`. -/
lemma zigZag_inv_iff (x : List S) (u v : P.Presented) :
    P.ZigZag (x.reverse.map (false, ·)) u v ↔ P.ofWord x * u = v := by
  induction x generalizing u v with
  | nil =>
    simp only [List.reverse_nil, List.map_nil, ofWord_nil, one_mul]
    exact ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ ZigZag.nil u⟩
  | cons a t ih =>
    rw [List.reverse_cons, List.map_append, List.map_singleton, P.zigZag_append]
    constructor
    · rintro ⟨m, ht, ha⟩; cases ha with
      | cons_inv _ _ _ _ hnil => cases hnil; rw [ofWord_cons, mul_assoc, (ih u m).mp ht]
    · intro h
      refine ⟨P.ofWord t * u, (ih u _).mpr rfl, ?_⟩
      apply ZigZag.cons_inv a [] (P.ofWord t * u) v
      rw [← mul_assoc, ← ofWord_cons, h]
      exact ZigZag.nil v

/-- ZigZag semantics along a purely positive word `y.map (true, ·)`. -/
lemma zigZag_pos_iff (y : List S) (u v : P.Presented) :
    P.ZigZag (y.map (true, ·)) u v ↔ u = P.ofWord y * v := by
  induction y generalizing u v with
  | nil =>
    simp only [List.map_nil, ofWord_nil, one_mul]
    exact ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ ZigZag.nil v⟩
  | cons b t ih =>
    rw [List.map_cons]
    constructor
    · intro h; cases h with
      | cons_pos _ _ _ w _ hu htail => rw [hu, (ih w v).mp htail, ofWord_cons, mul_assoc]
    · intro h
      refine ZigZag.cons_pos b (t.map (true, ·)) u (P.ofWord t * v) v ?_ ((ih _ v).mpr rfl)
      rwa [ofWord_cons, mul_assoc] at h

/-- ZigZag semantics of an inverse-then-positive word `x⁻¹ y`. -/
@[grind =]
lemma zigZag_inv_pos_iff (x y : List S) (u v : P.Presented) :
    P.ZigZag (x.reverse.map (false, ·) ++ y.map (true, ·)) u v ↔
      P.ofWord x * u = P.ofWord y * v := by
  rw [P.zigZag_append]
  constructor
  · rintro ⟨m, hx, hy⟩
    rw [P.zigZag_inv_iff] at hx; rw [P.zigZag_pos_iff] at hy; rw [hx, hy]
  · intro h
    exact ⟨P.ofWord x * u, (P.zigZag_inv_iff x u _).mpr rfl, (P.zigZag_pos_iff y _ v).mpr h⟩

/-- ZigZag semantics of a positive-then-inverse word `v' (u')⁻¹`. -/
@[grind =]
lemma zigZag_pos_inv_iff (v' u' : List S) (u v : P.Presented) :
    P.ZigZag (v'.map (true, ·) ++ u'.reverse.map (false, ·)) u v ↔
      ∃ d : P.Presented, u = P.ofWord v' * d ∧ v = P.ofWord u' * d := by
  rw [P.zigZag_append]
  constructor
  · rintro ⟨d, hv', hu'⟩
    rw [P.zigZag_pos_iff] at hv'; rw [P.zigZag_inv_iff] at hu'
    exact ⟨d, hv', hu'.symm⟩
  · rintro ⟨d, hu, hv⟩
    exact ⟨d, (P.zigZag_pos_iff v' u d).mpr hu, (P.zigZag_inv_iff u' d v).mpr hv.symm⟩

/-- A single `RevStep` preserves `ZigZag` backward (soundness direction). -/
lemma zigZag_of_revStep {w₁ w₂ : List (Bool × S)} (hstep : P.RevStep w₁ w₂)
    {u v : P.Presented} (h : P.ZigZag w₂ u v) : P.ZigZag w₁ u v := by
  cases hstep with
  | mk pre suf a b u₀ v₀ hu₀ hv₀ =>
    rw [List.append_assoc, List.append_assoc, P.zigZag_append] at h
    rcases h with ⟨m₁, hpre, hrest⟩
    rw [← List.append_assoc, P.zigZag_append] at hrest
    rcases hrest with ⟨m₂, hmid, hsuf⟩
    rcases (P.zigZag_pos_inv_iff u₀ v₀ m₁ m₂).mp hmid with ⟨d, hm₁, hm₂⟩
    rw [List.append_assoc, P.zigZag_append]
    refine ⟨m₁, hpre, P.zigZag_append.mpr ⟨m₂, ?_, hsuf⟩⟩
    have heq : P.gen a * m₁ = P.gen b * m₂ := by
      rw [hm₁, hm₂, ← mul_assoc, ← mul_assoc, P.gen_mul_ofWord_comp hu₀ hv₀]
    exact ZigZag.cons_inv a [(true, b)] m₁ m₂
      (ZigZag.cons_pos b [] (P.gen a * m₁) m₂ m₂ heq (ZigZag.nil m₂))

/-- Multi-step right-reversing preserves `ZigZag` backward. -/
lemma zigZag_of_reflTransGen_revStep {w₁ w₂ : List (Bool × S)}
    (hsteps : Relation.ReflTransGen P.RevStep w₁ w₂) {u v : P.Presented} (h : P.ZigZag w₂ u v) :
    P.ZigZag w₁ u v := by
  induction hsteps with
  | refl => exact h
  | tail _ hstep ih => exact ih (P.zigZag_of_revStep hstep h)

/-- **Soundness of right-reversing**: if `x⁻¹ y` reverses to `v' (u')⁻¹`, then
`P.ofWord x * P.ofWord v' = P.ofWord y * P.ofWord u'`. -/
theorem reverses_sound {x y v' u' : List S} (h : P.Reverses x y v' u') :
    P.ofWord x * P.ofWord v' = P.ofWord y * P.ofWord u' := by
  have hzz : P.ZigZag (v'.map (true, ·) ++ u'.reverse.map (false, ·))
      (P.ofWord v') (P.ofWord u') :=
    (P.zigZag_pos_inv_iff v' u' _ _).mpr ⟨1, (mul_one _).symm, (mul_one _).symm⟩
  exact (P.zigZag_inv_pos_iff x y _ _).mp (P.zigZag_of_reflTransGen_revStep h hzz)

/-- Right-reversing reflexivity for an empty left word. -/
lemma reverses_nil_left (y : List S) : P.Reverses [] y y [] := by
  simpa [Reverses] using Relation.ReflTransGen.refl

/-- Right-reversing reflexivity for an empty right word. -/
lemma reverses_nil_right (x : List S) : P.Reverses x [] [] x := by
  simpa [Reverses] using Relation.ReflTransGen.refl

/-- Right-reversing of two single generators `a` and `b` with complements `u, v`. -/
lemma reverses_singleton {a b : S} {u v : List S}
    (hu : P.comp a b = some u) (hv : P.comp b a = some v) :
    P.Reverses [a] [b] u v := by
  simpa [Reverses] using Relation.ReflTransGen.single (RevStep.mk [] [] a b u v hu hv)

private lemma eq_pos_append_inv_of_no_inv_pos (w : List (Bool × S))
    (h : ∀ pre suf a b, w ≠ pre ++ [(false, a), (true, b)] ++ suf) :
    ∃ v' u' : List S, w = v'.map (true, ·) ++ u'.reverse.map (false, ·) := by
  induction w with
  | nil => exact ⟨[], [], rfl⟩
  | cons hd tl ih =>
    have htl : ∀ pre suf a b, tl ≠ pre ++ [(false, a), (true, b)] ++ suf :=
      fun pre suf a b heq ↦ h (hd :: pre) suf a b (by simp [heq])
    rcases ih htl with ⟨v', u', rfl⟩
    rcases hd with ⟨sgn, s⟩
    cases sgn with
    | true => exact ⟨s :: v', u', rfl⟩
    | false =>
      cases v' with
      | nil => exact ⟨[], u' ++ [s], by simp⟩
      | cons b v'' =>
        exact (h [] (v''.map (true, ·) ++ u'.reverse.map (false, ·)) s b (by simp)).elim

private lemma exists_inv_pos_or_pos_inv (w : List (Bool × S)) :
    (∃ pre suf a b, w = pre ++ [(false, a), (true, b)] ++ suf) ∨
      (∃ v' u' : List S, w = v'.map (true, ·) ++ u'.reverse.map (false, ·)) := by
  classical
  by_cases h : ∃ pre suf a b, w = pre ++ [(false, a), (true, b)] ++ suf
  · exact Or.inl h
  · push Not at h; exact Or.inr (eq_pos_append_inv_of_no_inv_pos w h)

end RightReversing

section CubeConditionAndDehornoy

variable {S : Type*} (P : ComplementPresentation S)

/-- Dehornoy's cube condition for a homogeneous complemented presentation `P`: whenever
`(a, k)` and `(k, b)` have complements and `comp k a` reverses against `comp k b` to `(q₁, q₂)`,
`(a, b)` also admits complements `(uab, uba)` through which the two outer paths factor with a
common right multiplier `q₃`. -/
def SatisfiesCubeCondition : Prop :=
  ∀ ⦃a k b : S⦄ ⦃uak uka ukb ubk q₁ q₂ : List S⦄,
    a ≠ b → a ≠ k → b ≠ k →
    P.comp a k = some uak → P.comp k a = some uka →
    P.comp k b = some ukb → P.comp b k = some ubk →
    P.Reverses uka ukb q₁ q₂ →
    ∃ uab uba : List S, ∃ q₃ : P.Presented,
      P.comp a b = some uab ∧ P.comp b a = some uba ∧
      P.ofWord uak * P.ofWord q₁ = P.ofWord uab * q₃ ∧
      P.ofWord ubk * P.ofWord q₂ = P.ofWord uba * q₃

/-- Unfolding characterization of `SatisfiesCubeCondition`. -/
lemma satisfiesCubeCondition_def :
    P.SatisfiesCubeCondition ↔
      ∀ ⦃a k b : S⦄ ⦃uak uka ukb ubk q₁ q₂ : List S⦄,
        a ≠ b → a ≠ k → b ≠ k →
        P.comp a k = some uak → P.comp k a = some uka →
        P.comp k b = some ukb → P.comp b k = some ubk →
        P.Reverses uka ukb q₁ q₂ →
        ∃ uab uba : List S, ∃ q₃ : P.Presented,
          P.comp a b = some uab ∧ P.comp b a = some uba ∧
          P.ofWord uak * P.ofWord q₁ = P.ofWord uab * q₃ ∧
          P.ofWord ubk * P.ofWord q₂ = P.ofWord uba * q₃ := Iff.rfl

/-- Bounded generator-LCM property at length bound `l`: every equality `a * u = b * v` of word
length at most `l` factors through the defining complements of `(a, b)`. -/
def GenLcmBound (l : ℕ) : Prop :=
  ∀ (a b : S) (u v : P.Presented),
    P.wordLen (P.gen a * u) ≤ l →
    P.gen a * u = P.gen b * v →
    ∃ uab uba : List S, ∃ w : P.Presented,
      P.comp a b = some uab ∧ P.comp b a = some uba ∧
      u = P.ofWord uab * w ∧ v = P.ofWord uba * w

/-- Unfolding characterization of `GenLcmBound`. -/
lemma genLcmBound_def (l : ℕ) :
    P.GenLcmBound l ↔
      ∀ (a b : S) (u v : P.Presented),
        P.wordLen (P.gen a * u) ≤ l →
        P.gen a * u = P.gen b * v →
        ∃ uab uba : List S, ∃ w : P.Presented,
          P.comp a b = some uab ∧ P.comp b a = some uba ∧
          u = P.ofWord uab * w ∧ v = P.ofWord uba * w := Iff.rfl

private lemma gen_mul_left_cancel_of_genLcmBound {l : ℕ} (hl : P.GenLcmBound l)
    {a : S} {u v : P.Presented} (hlen : P.wordLen (P.gen a * u) ≤ l)
    (heq : P.gen a * u = P.gen a * v) : u = v := by
  rcases hl a a u v hlen heq with ⟨uaa, uaa', w, huaa, huaa', rfl, rfl⟩
  rw [P.comp_self a] at huaa huaa'; cases huaa; cases huaa'; rfl

private inductive BoundedZigZag (l : ℕ) :
    List (Bool × S) → P.Presented → P.Presented → Multiset ℕ → Prop
  | nil (u : P.Presented) (hu : P.wordLen u < l) : BoundedZigZag l [] u u {P.wordLen u}
  | cons_inv (a : S) (rest : List (Bool × S)) (u v : P.Presented) (M : Multiset ℕ)
      (hu : P.wordLen u < l) :
      BoundedZigZag l rest (P.gen a * u) v M →
      BoundedZigZag l ((false, a) :: rest) u v (P.wordLen u ::ₘ M)
  | cons_pos (b : S) (rest : List (Bool × S)) (u w v : P.Presented) (M : Multiset ℕ)
      (hu : P.wordLen u < l) :
      u = P.gen b * w → BoundedZigZag l rest w v M →
      BoundedZigZag l ((true, b) :: rest) u v (P.wordLen u ::ₘ M)

private lemma boundedZigZag_to_zigZag {l : ℕ} {w : List (Bool × S)} {u v : P.Presented}
    {M : Multiset ℕ} (h : P.BoundedZigZag l w u v M) : P.ZigZag w u v := by
  induction h with
  | nil u _ => exact ZigZag.nil u
  | cons_inv a rest u v _ _ _ ih => exact ZigZag.cons_inv a rest u v ih
  | cons_pos b rest u w v _ _ hu _ ih => exact ZigZag.cons_pos b rest u w v hu ih

private lemma boundedZigZag_start_lt {l : ℕ} {w : List (Bool × S)} {u v : P.Presented}
    {M : Multiset ℕ} (h : P.BoundedZigZag l w u v M) : P.wordLen u < l := by
  cases h with
  | nil _ hu => exact hu
  | cons_inv _ _ _ _ _ hu _ => exact hu
  | cons_pos _ _ _ _ _ _ hu _ _ => exact hu

private lemma boundedZigZag_start_mem {l : ℕ} {w : List (Bool × S)} {u v : P.Presented}
    {M : Multiset ℕ} (h : P.BoundedZigZag l w u v M) : P.wordLen u ∈ M := by
  cases h with
  | nil _ _ => exact Multiset.mem_singleton_self _
  | cons_inv _ _ _ _ _ _ _ => exact Multiset.mem_cons_self _ _
  | cons_pos _ _ _ _ _ _ _ _ _ => exact Multiset.mem_cons_self _ _

private lemma boundedZigZag_end_mem {l : ℕ} {w : List (Bool × S)} {u v : P.Presented}
    {M : Multiset ℕ} (h : P.BoundedZigZag l w u v M) : P.wordLen v ∈ M := by
  induction h with
  | nil _ _ => exact Multiset.mem_singleton_self _
  | cons_inv _ _ _ _ _ _ _ ih => exact Multiset.mem_cons_of_mem ih
  | cons_pos _ _ _ _ _ _ _ _ _ ih => exact Multiset.mem_cons_of_mem ih

private lemma boundedZigZag_append_split {l : ℕ} {w₁ w₂ : List (Bool × S)} {u v : P.Presented}
    {M : Multiset ℕ} (h : P.BoundedZigZag l (w₁ ++ w₂) u v M) :
    ∃ (m : P.Presented) (M₁ M₂ : Multiset ℕ),
      M + {P.wordLen m} = M₁ + M₂ ∧
      P.BoundedZigZag l w₁ u m M₁ ∧ P.BoundedZigZag l w₂ m v M₂ := by
  induction w₁ generalizing u M with
  | nil =>
    exact ⟨u, {P.wordLen u}, M, by rw [add_comm],
      BoundedZigZag.nil u (P.boundedZigZag_start_lt h), h⟩
  | cons hd tl ih =>
    rcases hd with ⟨sgn, s⟩
    cases sgn with
    | false =>
      cases h with
      | cons_inv _ _ _ _ M' hu htl =>
        rcases ih htl with ⟨m, M₁, M₂, hM, h₁, h₂⟩
        refine ⟨m, P.wordLen u ::ₘ M₁, M₂, ?_, BoundedZigZag.cons_inv s tl u m M₁ hu h₁, h₂⟩
        rw [Multiset.cons_add, Multiset.cons_add, hM]
    | true =>
      cases h with
      | cons_pos _ _ _ w _ M' hu heq htl =>
        rcases ih htl with ⟨m, M₁, M₂, hM, h₁, h₂⟩
        refine ⟨m, P.wordLen u ::ₘ M₁, M₂, ?_,
          BoundedZigZag.cons_pos s tl u w m M₁ hu heq h₁, h₂⟩
        rw [Multiset.cons_add, Multiset.cons_add, hM]

private lemma boundedZigZag_append_join {l : ℕ} {w₁ w₂ : List (Bool × S)} {u m v : P.Presented}
    {M₁ M₂ : Multiset ℕ}
    (h₁ : P.BoundedZigZag l w₁ u m M₁) (h₂ : P.BoundedZigZag l w₂ m v M₂) :
    ∃ M : Multiset ℕ, M + {P.wordLen m} = M₁ + M₂ ∧ P.BoundedZigZag l (w₁ ++ w₂) u v M := by
  induction h₁ with
  | nil u _ => exact ⟨M₂, by rw [add_comm], h₂⟩
  | cons_inv a rest u m _ hu _ ih =>
    rcases ih h₂ with ⟨M, hM, hjoin⟩
    refine ⟨P.wordLen u ::ₘ M, ?_, BoundedZigZag.cons_inv a (rest ++ w₂) u v M hu hjoin⟩
    rw [Multiset.cons_add, Multiset.cons_add, hM]
  | cons_pos b rest u w m _ hu heq _ ih =>
    rcases ih h₂ with ⟨M, hM, hjoin⟩
    refine ⟨P.wordLen u ::ₘ M, ?_, BoundedZigZag.cons_pos b (rest ++ w₂) u w v M hu heq hjoin⟩
    rw [Multiset.cons_add, Multiset.cons_add, hM]

private lemma boundedZigZag_of_pos_eq {l : ℕ} (y : List S) (d : P.Presented)
    (hl : P.wordLen (P.ofWord y * d) < l) :
    ∃ M : Multiset ℕ,
      P.BoundedZigZag l (y.map (true, ·)) (P.ofWord y * d) d M ∧
      ∀ n ∈ M, n ≤ P.wordLen (P.ofWord y * d) := by
  induction y with
  | nil =>
    simp only [List.map_nil, ofWord_nil, one_mul] at hl ⊢
    exact ⟨{P.wordLen d}, BoundedZigZag.nil d hl, fun n hn ↦ by
      rw [Multiset.mem_singleton] at hn; omega⟩
  | cons b t ih =>
    have hstep_len : P.wordLen (P.ofWord (b :: t) * d) = 1 + P.wordLen (P.ofWord t * d) := by
      rw [ofWord_cons, mul_assoc, P.wordLen_mul, P.wordLen_gen]
    have hlt : P.wordLen (P.ofWord t * d) < l := by omega
    rcases ih hlt with ⟨M, hM, hle⟩
    refine ⟨P.wordLen (P.ofWord (b :: t) * d) ::ₘ M,
      BoundedZigZag.cons_pos b (t.map (true, ·)) _ (P.ofWord t * d) d M hl
        (by rw [ofWord_cons, mul_assoc]) hM, fun n hn ↦ ?_⟩
    rcases Multiset.mem_cons.mp hn with rfl | hn'
    · exact le_rfl
    · have := hle n hn'; omega

private lemma boundedZigZag_of_inv_eq {l : ℕ} (x : List S) (d : P.Presented)
    (hl : P.wordLen (P.ofWord x * d) < l) :
    ∃ M : Multiset ℕ,
      P.BoundedZigZag l (x.reverse.map (false, ·)) d (P.ofWord x * d) M ∧
      ∀ n ∈ M, n ≤ P.wordLen (P.ofWord x * d) := by
  induction x generalizing d with
  | nil =>
    simp only [List.reverse_nil, List.map_nil, ofWord_nil, one_mul] at hl ⊢
    exact ⟨{P.wordLen d}, BoundedZigZag.nil d hl, fun n hn ↦ by
      rw [Multiset.mem_singleton] at hn; omega⟩
  | cons a t ih =>
    have hstep_len : P.wordLen (P.ofWord (a :: t) * d) = 1 + P.wordLen (P.ofWord t * d) := by
      rw [ofWord_cons, mul_assoc, P.wordLen_mul, P.wordLen_gen]
    have hlt_t : P.wordLen (P.ofWord t * d) < l := by omega
    rcases ih d hlt_t with ⟨M₁, hM₁, hle₁⟩
    have hstep : P.BoundedZigZag l [(false, a)] (P.ofWord t * d) (P.ofWord (a :: t) * d)
        (P.wordLen (P.ofWord t * d) ::ₘ {P.wordLen (P.ofWord (a :: t) * d)}) := by
      apply BoundedZigZag.cons_inv a [] (P.ofWord t * d) (P.ofWord (a :: t) * d)
        {P.wordLen (P.ofWord (a :: t) * d)} hlt_t
      rw [ofWord_cons, mul_assoc] at hl ⊢
      exact BoundedZigZag.nil _ hl
    rcases P.boundedZigZag_append_join hM₁ hstep with ⟨M, hM, hjoin⟩
    rw [List.reverse_cons, List.map_append, List.map_singleton]
    refine ⟨M, hjoin, fun n hn ↦ ?_⟩
    have hmem : n ∈ M + {P.wordLen (P.ofWord t * d)} := Multiset.mem_add.mpr (Or.inl hn)
    rw [hM] at hmem
    rcases Multiset.mem_add.mp hmem with hn₁ | hn₂
    · have := hle₁ n hn₁; omega
    · rcases Multiset.mem_cons.mp hn₂ with rfl | hn₃
      · omega
      · rw [Multiset.mem_singleton] at hn₃; omega

private lemma boundedZigZag_of_mul_eq {l : ℕ} (x y : List S) (u v : P.Presented)
    (heq : P.ofWord x * u = P.ofWord y * v) (hl : P.wordLen (P.ofWord x * u) < l) :
    ∃ M : Multiset ℕ, P.BoundedZigZag l (x.reverse.map (false, ·) ++ y.map (true, ·)) u v M := by
  rcases P.boundedZigZag_of_inv_eq x u hl with ⟨M₁, h₁, _⟩
  rcases P.boundedZigZag_of_pos_eq y v (heq ▸ hl) with ⟨M₂, h₂, _⟩
  rw [← heq] at h₂
  rcases P.boundedZigZag_append_join h₁ h₂ with ⟨M, _, hjoin⟩
  exact ⟨M, hjoin⟩

private lemma boundedZigZag_step {l : ℕ} (hPrev : ∀ l' < l, P.GenLcmBound l')
    {pre suf : List (Bool × S)} {a b : S} {u v : P.Presented} {M : Multiset ℕ}
    (h : P.BoundedZigZag l (pre ++ [(false, a), (true, b)] ++ suf) u v M) :
    ∃ (u₀ v₀ : List S) (M' : Multiset ℕ),
      P.comp a b = some u₀ ∧ P.comp b a = some v₀ ∧
      P.BoundedZigZag l
        (pre ++ u₀.map (true, ·) ++ v₀.reverse.map (false, ·) ++ suf) u v M' ∧
      Multiset.IsDershowitzMannaLT M' M := by
  rw [List.append_assoc] at h
  rcases P.boundedZigZag_append_split h with ⟨m₁, Mpre, Mrest, hM_split1, hpre, hrest⟩
  rcases P.boundedZigZag_append_split hrest with ⟨m₂, Mmid, Msuf, hM_split2, hmid, hsuf⟩
  cases hmid with
  | cons_inv _ _ _ _ Mmid₁ hm₁ hmid₁ =>
    cases hmid₁ with
    | cons_pos _ _ _ w _ Mmid₂ hpeak hpeakeq hmid₂ =>
      cases hmid₂ with
      | nil _ hm₂ =>
        rcases hPrev (P.wordLen (P.gen a * m₁)) hpeak a b m₁ m₂ le_rfl hpeakeq with
          ⟨u₀, v₀, d, hu₀, hv₀, hm₁_eq, hm₂_eq⟩
        rcases P.boundedZigZag_of_pos_eq u₀ d (hm₁_eq ▸ hm₁) with ⟨Mu, hMu, hMu_le⟩
        rcases P.boundedZigZag_of_inv_eq v₀ d (hm₂_eq ▸ hm₂) with ⟨Mv, hMv, hMv_le⟩
        rw [← hm₁_eq] at hMu; rw [← hm₂_eq] at hMv
        rcases P.boundedZigZag_append_join hMu hMv with ⟨Muv, hMuv_eq, hMuv⟩
        rcases P.boundedZigZag_append_join hMuv hsuf with ⟨Mrest', hMrest'_eq, hrest'⟩
        rcases P.boundedZigZag_append_join hpre hrest' with ⟨M', hM'_eq, h'⟩
        refine ⟨u₀, v₀, M', hu₀, hv₀, by simpa [List.append_assoc] using h', ?_⟩
        let p := P.wordLen (P.gen a * m₁)
        let l₁ := P.wordLen m₁
        let l₂ := P.wordLen m₂
        have hl₁_lt : l₁ < p := by dsimp only [l₁, p]; rw [P.wordLen_mul, P.wordLen_gen]; omega
        have hl₂_lt : l₂ < p := by
          dsimp only [l₂, p]; rw [hpeakeq, P.wordLen_mul, P.wordLen_gen]; omega
        have hle : ({l₁} + {l₂} : Multiset ℕ) ≤ Mpre + Msuf :=
          add_le_add (Multiset.singleton_le.mpr (P.boundedZigZag_end_mem hpre))
            (Multiset.singleton_le.mpr (P.boundedZigZag_start_mem hsuf))
        let X : Multiset ℕ := Mpre + Msuf - ({l₁} + {l₂})
        have hX_add : X + ({l₁} + {l₂}) = Mpre + Msuf := tsub_add_cancel_of_le hle
        have hM_total : M + ({l₁} + {l₂}) = Mpre + Msuf + ({l₁} + {l₂}) + {p} := by
          have h1 : M + {l₁} + {l₂} = Mpre + (Mrest + {l₂}) := by
            rw [← add_assoc, hM_split1, add_assoc]
          rw [← add_assoc, h1, hM_split2]
          change Mpre + ((l₁ ::ₘ p ::ₘ {l₂}) + Msuf) = _
          simp only [← Multiset.singleton_add]; ac_rfl
        have hM_eq : M = X + ({l₁} + {l₂} + {p}) := add_right_cancel (by
          rw [hM_total, ← hX_add]; ac_rfl)
        have hM'_total : M' + ({l₁} + {l₂}) = Mpre + Msuf + Muv := by
          have h1 : M' + {l₁} + {l₂} = Mpre + (Mrest' + {l₂}) := by
            rw [← add_assoc, hM'_eq, add_assoc]
          rw [← add_assoc, h1, hMrest'_eq]; ac_rfl
        have hM'_eq' : M' = X + Muv := add_right_cancel (by rw [hM'_total, ← hX_add]; ac_rfl)
        refine ⟨X, Muv, {l₁} + {l₂} + {p}, by simp, hM'_eq', hM_eq, fun y hy ↦ ⟨p, by simp, ?_⟩⟩
        have hy_add : y ∈ Muv + {P.wordLen d} := Multiset.mem_add.mpr (Or.inl hy)
        rw [hMuv_eq] at hy_add
        rcases Multiset.mem_add.mp hy_add with hyu | hyv
        · have := hMu_le y hyu; rw [← hm₁_eq] at this; exact lt_of_le_of_lt this hl₁_lt
        · have := hMv_le y hyv; rw [← hm₂_eq] at this; exact lt_of_le_of_lt this hl₂_lt

private lemma bounded_reverses_of_mul_eq {l : ℕ} (hPrev : ∀ l' < l, P.GenLcmBound l')
    {x y : List S} {u v : P.Presented}
    (heq : P.ofWord x * u = P.ofWord y * v) (hl : P.wordLen (P.ofWord x * u) < l) :
    ∃ (v' u' : List S) (d : P.Presented),
      P.Reverses x y v' u' ∧ u = P.ofWord v' * d ∧ v = P.ofWord u' * d := by
  let Q : Multiset ℕ → Prop := fun M ↦
    ∀ w : List (Bool × S), P.BoundedZigZag l w u v M →
      ∃ (v' u' : List S) (d : P.Presented),
        Relation.ReflTransGen P.RevStep w (v'.map (true, ·) ++ u'.reverse.map (false, ·)) ∧
        u = P.ofWord v' * d ∧ v = P.ofWord u' * d
  have hmain : ∀ M : Multiset ℕ, Q M := fun M ↦
    WellFounded.induction Multiset.wellFounded_isDershowitzMannaLT M fun M ih w hzz ↦ by
      rcases exists_inv_pos_or_pos_inv w with ⟨pre, suf, a, b, rfl⟩ | ⟨v', u', rfl⟩
      · rcases P.boundedZigZag_step hPrev hzz with ⟨u₀, v₀, M', hu₀, hv₀, hzz', hlt⟩
        rcases ih M' hlt _ hzz' with ⟨v', u', d, hsteps, hu, hv⟩
        exact ⟨v', u', d, Relation.ReflTransGen.head (RevStep.mk pre suf a b u₀ v₀ hu₀ hv₀) hsteps,
          hu, hv⟩
      · rcases (P.zigZag_pos_inv_iff v' u' u v).mp (P.boundedZigZag_to_zigZag hzz) with ⟨d, hu, hv⟩
        exact ⟨v', u', d, Relation.ReflTransGen.refl, hu, hv⟩
  rcases P.boundedZigZag_of_mul_eq x y u v heq hl with ⟨M, hM⟩
  exact hmain M _ hM

private inductive WordStep : List S → List S → Prop
  | mk (pre suf : List S) (a b : S) (u v : List S)
      (hu : P.comp a b = some u) (hv : P.comp b a = some v) :
      WordStep (pre ++ (a :: u) ++ suf) (pre ++ (b :: v) ++ suf)

private lemma wordStep_symm {w₁ w₂ : List S} (h : P.WordStep w₁ w₂) : P.WordStep w₂ w₁ := by
  cases h with
  | mk pre suf a b u v hu hv => exact WordStep.mk pre suf b a v u hv hu

private lemma reflTransGen_wordStep_append_left (pre : List S) {w₁ w₂ : List S}
    (h : Relation.ReflTransGen P.WordStep w₁ w₂) :
    Relation.ReflTransGen P.WordStep (pre ++ w₁) (pre ++ w₂) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    cases hstep with
    | mk p s a b u v hu hv =>
      exact ih.tail (by simpa [List.append_assoc] using WordStep.mk (pre ++ p) s a b u v hu hv)

private lemma reflTransGen_wordStep_append_right (suf : List S) {w₁ w₂ : List S}
    (h : Relation.ReflTransGen P.WordStep w₁ w₂) :
    Relation.ReflTransGen P.WordStep (w₁ ++ suf) (w₂ ++ suf) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    cases hstep with
    | mk p s a b u v hu hv =>
      exact ih.tail (by simpa [List.append_assoc] using WordStep.mk p (s ++ suf) a b u v hu hv)

private lemma reflTransGen_wordStep_symm {w₁ w₂ : List S}
    (h : Relation.ReflTransGen P.WordStep w₁ w₂) :
    Relation.ReflTransGen P.WordStep w₂ w₁ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (P.wordStep_symm hstep) ih

private lemma reflTransGen_wordStep_ofWord_eq {w₁ w₂ : List S}
    (h : Relation.ReflTransGen P.WordStep w₁ w₂) : P.ofWord w₁ = P.ofWord w₂ := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    cases hstep with
    | mk pre suf a b u v hu hv =>
      exact ih.trans (by simp only [ofWord_append, ofWord_cons]; rw [P.gen_mul_ofWord_comp hu hv])

private lemma ofWord_eq_iff_reflTransGen_wordStep {w₁ w₂ : List S} :
    P.ofWord w₁ = P.ofWord w₂ ↔ Relation.ReflTransGen P.WordStep w₁ w₂ := by
  constructor
  · intro h
    have hcon : conGen P.rel (FreeMonoid.ofList w₁) (FreeMonoid.ofList w₂) :=
      PresentedMonoid.mk_eq_mk_iff.mp h
    let c : Con (FreeMonoid S) :=
      { r := fun x y ↦ Relation.ReflTransGen P.WordStep x.toList y.toList
        iseqv := ⟨fun _ ↦ Relation.ReflTransGen.refl,
          fun hxy ↦ P.reflTransGen_wordStep_symm hxy,
          fun hxy hyz ↦ hxy.trans hyz⟩
        mul' := fun {x₁ x₂ y₁ y₂} hx hy ↦
          (P.reflTransGen_wordStep_append_right y₁.toList hx).trans
            (P.reflTransGen_wordStep_append_left x₂.toList hy) }
    have hle : conGen P.rel ≤ c := Con.conGen_le.mpr fun x y hxy ↦ by
      rcases hxy with ⟨a, b, u, v, hu, hv, rfl, rfl⟩
      exact Relation.ReflTransGen.single (by simpa using WordStep.mk [] [] a b u v hu hv)
    exact hle hcon
  · exact P.reflTransGen_wordStep_ofWord_eq

private lemma genLcm_step_of_cubeCondition (hCube : P.SatisfiesCubeCondition)
    {l : ℕ} (hPrev : ∀ l' < l, P.GenLcmBound l')
    {a k b : S} {u : P.Presented} {z_w v_w : List S}
    (hlen : P.wordLen (P.gen a * u) ≤ l)
    (h1 : ∃ uak uka : List S, ∃ w₁ : P.Presented,
      P.comp a k = some uak ∧ P.comp k a = some uka ∧
      u = P.ofWord uak * w₁ ∧ P.ofWord z_w = P.ofWord uka * w₁)
    (hstep : P.WordStep (k :: z_w) (b :: v_w)) :
    ∃ uab uba : List S, ∃ w : P.Presented,
      P.comp a b = some uab ∧ P.comp b a = some uba ∧
      u = P.ofWord uab * w ∧ P.ofWord v_w = P.ofWord uba * w := by
  rcases h1 with ⟨uak, uka, w₁, huak, huka, hu_eq, hz_eq⟩
  generalize hw1 : (k :: z_w) = w1 at hstep
  generalize hw2 : (b :: v_w) = w2 at hstep
  cases hstep with
  | mk pre suf c d ucd udc hucd hudc =>
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hw1 hw2
      rcases hw1 with ⟨rfl, rfl⟩; rcases hw2 with ⟨rfl, rfl⟩
      by_cases hab : a = b
      · subst hab
        by_cases hak : a = k
        · subst hak
          rw [P.comp_self a] at huak huka hucd hudc
          cases huak; cases huka; cases hucd; cases hudc
          refine ⟨[], [], P.ofWord suf, P.comp_self a, P.comp_self a, ?_, by simp⟩
          rw [ofWord_nil, one_mul] at hz_eq ⊢
          rw [hu_eq, ofWord_nil, one_mul, ← hz_eq]; simp
        · rw [huka] at hucd; cases hucd
          rw [huak] at hudc; cases hudc
          have hlen_lt : P.wordLen (P.ofWord uka * w₁) < l := by
            have h1 : P.wordLen (P.gen a * u) = P.wordLen (P.gen k * (P.ofWord uka * w₁)) := by
              rw [hu_eq, ← mul_assoc, P.gen_mul_ofWord_comp huak huka, mul_assoc]
            rw [h1, P.wordLen_mul, P.wordLen_gen] at hlen; omega
          have hcancel : w₁ = P.ofWord suf := by
            have hmul : P.ofWord uka * w₁ = P.ofWord uka * P.ofWord suf := by
              rw [← hz_eq, ofWord_append]
            clear hz_eq hu_eq huka
            induction uka with
            | nil => simpa using hmul
            | cons s t ih =>
              rw [ofWord_cons, mul_assoc] at hlen_lt
              rw [ofWord_cons, mul_assoc, mul_assoc] at hmul
              have hst : P.ofWord t * w₁ = P.ofWord t * P.ofWord suf :=
                P.gen_mul_left_cancel_of_genLcmBound (hPrev _ hlen_lt) le_rfl hmul
              apply ih (by rw [P.wordLen_mul, P.wordLen_gen] at hlen_lt; omega) hst
          refine ⟨[], [], u, P.comp_self a, P.comp_self a, by simp, ?_⟩
          rw [ofWord_nil, one_mul, ofWord_append, hu_eq, hcancel]
      · by_cases hak : a = k
        · subst hak
          rw [P.comp_self a] at huak huka; cases huak; cases huka
          rw [ofWord_nil, one_mul] at hu_eq hz_eq
          exact ⟨ucd, udc, P.ofWord suf, hucd, hudc, by rw [hu_eq, ← hz_eq, ofWord_append],
            by rw [ofWord_append]⟩
        · by_cases hbk : b = k
          · subst hbk
            rw [P.comp_self b] at hucd hudc; cases hucd; cases hudc
            exact ⟨uak, uka, w₁, huak, huka, hu_eq, by simpa using hz_eq⟩
          · have hmul_k : P.ofWord uka * w₁ = P.ofWord ucd * P.ofWord suf := by
              rw [← hz_eq, ofWord_append]
            have hlen_lt : P.wordLen (P.ofWord uka * w₁) < l := by
              have h1 : P.wordLen (P.gen a * u) = P.wordLen (P.gen k * (P.ofWord uka * w₁)) := by
                rw [hu_eq, ← mul_assoc, P.gen_mul_ofWord_comp huak huka, mul_assoc]
              rw [h1, P.wordLen_mul, P.wordLen_gen] at hlen; omega
            rcases P.bounded_reverses_of_mul_eq hPrev hmul_k hlen_lt with
              ⟨q₁, q₂, d, hrev, hw₁, hsuf⟩
            rcases hCube hab hak hbk huak huka hucd hudc hrev with
              ⟨uab, uba, q₃, huab, huba, hq1, hq2⟩
            exact ⟨uab, uba, q₃ * d, huab, huba,
              by rw [hu_eq, hw₁, ← mul_assoc, hq1, mul_assoc],
              by rw [ofWord_append, hsuf, ← mul_assoc, hq2, mul_assoc]⟩
    | cons p pre' =>
      simp only [List.cons_append, List.cons.injEq] at hw1 hw2
      rcases hw1 with ⟨rfl, rfl⟩; rcases hw2 with ⟨rfl, rfl⟩
      have hzw_eq : P.ofWord (pre' ++ c :: ucd ++ suf) = P.ofWord (pre' ++ d :: udc ++ suf) := by
        simp only [ofWord_append, ofWord_cons]; rw [P.gen_mul_ofWord_comp hucd hudc]
      exact ⟨uak, uka, w₁, huak, huka, hu_eq, hzw_eq.symm.trans hz_eq⟩

/-- **Dehornoy's Theorem (Brieskorn–Saito / Dehornoy)**: if a homogeneous complemented presentation
`P` satisfies the cube condition, then `GenLcmBound P l` holds for every length bound `l : ℕ`. -/
theorem genLcmBound_of_cubeCondition (hCube : P.SatisfiesCubeCondition) (l : ℕ) :
    P.GenLcmBound l := by
  induction l using Nat.strongRecOn with
  | ind l ih =>
    intro a b u v hlen heq
    rcases P.ofWord_surjective u with ⟨u_w, rfl⟩
    rcases P.ofWord_surjective v with ⟨v_w, rfl⟩
    have hsteps : Relation.ReflTransGen P.WordStep (a :: u_w) (b :: v_w) :=
      P.ofWord_eq_iff_reflTransGen_wordStep.mp heq
    have hinv : ∀ w : List S, Relation.ReflTransGen P.WordStep (a :: u_w) w →
        ∃ (k : S) (z_w : List S), w = k :: z_w ∧
          ∃ (uak uka : List S) (m : P.Presented),
            P.comp a k = some uak ∧ P.comp k a = some uka ∧
            P.ofWord u_w = P.ofWord uak * m ∧ P.ofWord z_w = P.ofWord uka * m := by
      intro w hw
      induction hw with
      | refl =>
        exact ⟨a, u_w, rfl, [], [], P.ofWord u_w, P.comp_self a, P.comp_self a, by simp, by simp⟩
      | tail hpre hstep ihw =>
        rcases ihw with ⟨k, z_w, rfl, hfact⟩
        rename_i w₂
        cases w₂ with
        | nil =>
          have h1 := P.reflTransGen_wordStep_ofWord_eq (hpre.tail hstep)
          have h2 := congrArg P.wordLen h1; simp at h2
        | cons b' v_w' =>
          exact ⟨b', v_w', rfl, P.genLcm_step_of_cubeCondition hCube ih hlen hfact hstep⟩
    rcases hinv (b :: v_w) hsteps with ⟨k, z_w, hcons, hfact⟩
    injection hcons with hk hz; subst hk; subst hz; exact hfact

/-- Characterization of generator-prefix equalities under the cube condition: `a * u = b * v`
holds if and only if `(a, b)` admits complements `(uab, uba)` and `(u, v)` share a common right
factor beyond `(uab, uba)`. -/
theorem gen_mul_eq_gen_mul_iff (hCube : P.SatisfiesCubeCondition) (a b : S) (u v : P.Presented) :
    P.gen a * u = P.gen b * v ↔
      ∃ uab uba : List S, ∃ w : P.Presented,
        P.comp a b = some uab ∧ P.comp b a = some uba ∧
        u = P.ofWord uab * w ∧ v = P.ofWord uba * w := by
  constructor
  · exact P.genLcmBound_of_cubeCondition hCube (P.wordLen (P.gen a * u)) a b u v le_rfl
  · rintro ⟨uab, uba, w, huab, huba, rfl, rfl⟩
    rw [← mul_assoc, ← mul_assoc, P.gen_mul_ofWord_comp huab huba]

/-- Under the cube condition, `P.Presented` is left-cancellative. -/
theorem isLeftCancelMul (hCube : P.SatisfiesCubeCondition) : IsLeftCancelMul P.Presented where
  mul_left_cancel x y z h := by
    change x * y = x * z at h
    rcases P.ofWord_surjective x with ⟨w, rfl⟩
    induction w with
    | nil => simpa using h
    | cons s t ih =>
      rw [ofWord_cons, mul_assoc, mul_assoc] at h
      exact ih (P.gen_mul_left_cancel_of_genLcmBound
        (P.genLcmBound_of_cubeCondition hCube _) le_rfl h)

/-- **Completeness of right-reversing**: under the cube condition, any common right multiple
`P.ofWord x * u = P.ofWord y * v` is witnessed by right-reversing `P.Reverses x y v' u'`. -/
theorem reverses_of_mul_eq (hCube : P.SatisfiesCubeCondition) {x y : List S} {u v : P.Presented}
    (h : P.ofWord x * u = P.ofWord y * v) :
    ∃ (v' u' : List S) (d : P.Presented),
      P.Reverses x y v' u' ∧ u = P.ofWord v' * d ∧ v = P.ofWord u' * d :=
  P.bounded_reverses_of_mul_eq (fun l' _ ↦ P.genLcmBound_of_cubeCondition hCube l') h
    (Nat.lt_succ_self _)

/-- Under the cube condition, any two elements of `P.Presented` having a common right multiple admit
a right least common multiple. -/
theorem exists_isRightLcm_of_common_mul (hCube : P.SatisfiesCubeCondition) {x y : P.Presented}
    (h : ∃ u v : P.Presented, x * u = y * v) :
    ∃ r : P.Presented, Monoid.IsRightLcm x y r := by
  rcases P.ofWord_surjective x with ⟨wx, rfl⟩
  rcases P.ofWord_surjective y with ⟨wy, rfl⟩
  rcases h with ⟨u, v, huv⟩
  rcases P.reverses_of_mul_eq hCube huv with ⟨v', u', _, hrev, _, _⟩
  refine ⟨P.ofWord wx * P.ofWord v', Monoid.leftDvd_mul_right _ _,
    ⟨P.ofWord u', P.reverses_sound hrev⟩, ?_⟩
  intro z ⟨a, ha⟩ ⟨b, hb⟩
  have hfwd : ∀ {w₁ w₂ : List (Bool × S)}, P.RevStep w₁ w₂ →
      ∀ {p q : P.Presented}, P.ZigZag w₁ p q → P.ZigZag w₂ p q := by
    intro w₁ w₂ hstep
    cases hstep with
    | mk pre suf s₁ s₂ u₀ v₀ hu₀ hv₀ =>
      intro p q hpq
      rw [List.append_assoc, P.zigZag_append] at hpq
      rcases hpq with ⟨m₁, hpre, hrest⟩
      rw [P.zigZag_append] at hrest
      rcases hrest with ⟨m₂, hmid, hsuf⟩
      cases hmid with
      | cons_inv _ _ _ _ hmid₁ =>
        cases hmid₁ with
        | cons_pos _ _ _ _ _ hpeakeq hmid₂ =>
          cases hmid₂ with
          | nil _ =>
            rcases (P.gen_mul_eq_gen_mul_iff hCube s₁ s₂ m₁ m₂).mp hpeakeq with
              ⟨u₁, v₁, d, hu₁, hv₁, hm₁, hm₂⟩
            rw [hu₀] at hu₁; cases hu₁; rw [hv₀] at hv₁; cases hv₁
            rw [List.append_assoc, List.append_assoc, P.zigZag_append]
            refine ⟨m₁, hpre, ?_⟩
            rw [← List.append_assoc, P.zigZag_append]
            exact ⟨m₂, (P.zigZag_pos_inv_iff u₀ v₀ m₁ m₂).mpr ⟨d, hm₁, hm₂⟩, hsuf⟩
  have hfwd_star : ∀ {w₁ w₂ : List (Bool × S)}, Relation.ReflTransGen P.RevStep w₁ w₂ →
      ∀ {p q : P.Presented}, P.ZigZag w₁ p q → P.ZigZag w₂ p q := by
    intro w₁ w₂ hst
    induction hst with
    | refl => exact fun hpq ↦ hpq
    | tail _ hstep ih => exact fun hpq ↦ hfwd hstep (ih hpq)
  have hzz := hfwd_star hrev ((P.zigZag_inv_pos_iff wx wy a b).mpr (ha.symm.trans hb))
  rcases (P.zigZag_pos_inv_iff v' u' a b).mp hzz with ⟨d, rfl, _⟩
  exact ⟨d, by rw [ha, mul_assoc]⟩

/-- Under the cube condition, any finite set of generators admitting a common right multiple
admits a right least common multiple. -/
theorem exists_isRightLcmSet_finset (hCube : P.SatisfiesCubeCondition) (T : Finset S)
    (h : ∃ z : P.Presented, ∀ s ∈ T, Monoid.LeftDvd (P.gen s) z) :
    ∃ r : P.Presented, Monoid.IsRightLcmSet (P.gen '' (T : Set S)) r := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, by simp, fun z _ ↦ Monoid.one_leftDvd z⟩
  | @insert s T' hs ih =>
    rcases h with ⟨z, hz⟩
    rcases ih ⟨z, fun t ht ↦ hz t (Finset.mem_insert_of_mem ht)⟩ with ⟨r', hr'⟩
    have hsr' : ∃ u v : P.Presented, P.gen s * u = r' * v := by
      rcases hz s (Finset.mem_insert_self s T') with ⟨u, hu⟩
      have hr'z : Monoid.LeftDvd r' z := hr'.2 z fun x hx ↦ by
        rcases hx with ⟨t, ht, rfl⟩
        exact hz t (Finset.mem_insert_of_mem ht)
      rcases hr'z with ⟨v, hv⟩
      exact ⟨u, v, hu.symm.trans hv⟩
    rcases P.exists_isRightLcm_of_common_mul hCube hsr' with ⟨r, hr⟩
    refine ⟨r, ?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact hr.1
      · exact Monoid.leftDvd_trans (hr'.1 (P.gen t) ⟨t, ht', rfl⟩) hr.2.1
    · intro y hy
      have hsy : Monoid.LeftDvd (P.gen s) y := hy (P.gen s) ⟨s, Finset.mem_insert_self s T', rfl⟩
      have hr'y : Monoid.LeftDvd r' y := hr'.2 y fun _ ⟨t, ht', ht_eq⟩ ↦
        ht_eq ▸ hy (P.gen t) ⟨t, Finset.mem_insert_of_mem ht', rfl⟩
      exact hr.2.2 y hsy hr'y

/-- Predicate asserting that all generators in `T : Finset S` share a common right multiple in
`P.Presented`. -/
def HasCommonRightMultiple (T : Finset S) : Prop :=
  ∃ z : P.Presented, ∀ s ∈ T, Monoid.LeftDvd (P.gen s) z

/-- Unfolding characterization of `HasCommonRightMultiple`. -/
@[simp, grind =]
lemma hasCommonRightMultiple_iff (T : Finset S) :
    P.HasCommonRightMultiple T ↔ ∃ z : P.Presented, ∀ s ∈ T, Monoid.LeftDvd (P.gen s) z := Iff.rfl

/-- The empty generator subset always has a common right multiple (`1`). -/
lemma hasCommonRightMultiple_empty : P.HasCommonRightMultiple ∅ :=
  ⟨1, fun _ hs ↦ (Finset.notMem_empty _ hs).elim⟩

/-- Chosen right least common multiple of `P.gen '' (T : Set S)` when one exists, defaulting to
`1` otherwise. -/
noncomputable def rightLcmFinset (T : Finset S) : P.Presented := by
  classical
  exact if h : ∃ r : P.Presented, Monoid.IsRightLcmSet (P.gen '' (T : Set S)) r then
    h.choose
  else 1

/-- Definitional equation for `rightLcmFinset`. -/
lemma rightLcmFinset_def (T : Finset S) :
    P.rightLcmFinset T =
      @dite P.Presented (∃ r : P.Presented, Monoid.IsRightLcmSet (P.gen '' (T : Set S)) r)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 1) := rfl

/-- Under the cube condition, whenever `T` has a common right multiple, `P.rightLcmFinset T` is a
right least common multiple of `P.gen '' (T : Set S)`. -/
lemma isRightLcmSet_rightLcmFinset (hCube : P.SatisfiesCubeCondition) {T : Finset S}
    (hT : P.HasCommonRightMultiple T) :
    Monoid.IsRightLcmSet (P.gen '' (T : Set S)) (P.rightLcmFinset T) := by
  have hex : ∃ r : P.Presented, Monoid.IsRightLcmSet (P.gen '' (T : Set S)) r :=
    P.exists_isRightLcmSet_finset hCube T hT
  rw [P.rightLcmFinset_def, dite_eq_left hex]
  exact hex.choose_spec

/-- Under the cube condition, `P.rightLcmFinset T` equals any right least common multiple of
`P.gen '' (T : Set S)`. -/
lemma rightLcmFinset_eq_of_isRightLcmSet (hCube : P.SatisfiesCubeCondition) {T : Finset S}
    {r : P.Presented} (hr : Monoid.IsRightLcmSet (P.gen '' (T : Set S)) r) :
    P.rightLcmFinset T = r := by
  have hcancel : IsLeftCancelMul P.Presented := P.isLeftCancelMul hCube
  have hex : ∃ m : P.Presented, Monoid.IsRightLcmSet (P.gen '' (T : Set S)) m := ⟨r, hr⟩
  have hspec : Monoid.IsRightLcmSet (P.gen '' (T : Set S)) (P.rightLcmFinset T) := by
    rw [P.rightLcmFinset_def, dite_eq_left hex]
    exact hex.choose_spec
  exact hspec.unique P.hasNoNontrivialUnit hr

/-- The right least common multiple of the empty set of generators is `1`. -/
lemma rightLcmFinset_empty (hCube : P.SatisfiesCubeCondition) : P.rightLcmFinset ∅ = 1 :=
  P.rightLcmFinset_eq_of_isRightLcmSet hCube ⟨by simp, fun z _ ↦ Monoid.one_leftDvd z⟩

/-- Under the cube condition, the right LCM of a nonempty set of generators with a common right
multiple has strictly positive word length. -/
lemma wordLen_rightLcmFinset_pos (hCube : P.SatisfiesCubeCondition) {T : Finset S}
    (hT : P.HasCommonRightMultiple T) (hne : T.Nonempty) :
    0 < P.wordLen (P.rightLcmFinset T) := by
  rcases hne with ⟨s, hs⟩
  rcases (P.isRightLcmSet_rightLcmFinset hCube hT).1 (P.gen s) ⟨s, hs, rfl⟩ with ⟨q, hq⟩
  rw [hq, P.wordLen_mul, P.wordLen_gen]; omega

end CubeConditionAndDehornoy

section GrowthSeriesRationality

variable {S : Type*} [Fintype S] (P : ComplementPresentation S)

/-- The finite set of elements of `P.Presented` of exact word length `k`. -/
noncomputable def lengthSlice (k : ℕ) : Finset P.Presented := by
  classical exact Finset.univ.image fun w : Fin k → S ↦ P.ofWord (List.ofFn w)

/-- Definitional equation for `lengthSlice`. -/
lemma lengthSlice_def (k : ℕ) :
    P.lengthSlice k =
      @Finset.image (Fin k → S) P.Presented (Classical.decEq P.Presented)
        (fun w ↦ P.ofWord (List.ofFn w)) Finset.univ := rfl

/-- An element belongs to `P.lengthSlice k` if and only if its word length equals `k`. -/
@[simp, grind =]
lemma mem_lengthSlice_iff (k : ℕ) (x : P.Presented) :
    x ∈ P.lengthSlice k ↔ P.wordLen x = k := by
  classical
  simp only [lengthSlice, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, rfl⟩; simp
  · intro hx
    rcases P.ofWord_surjective x with ⟨l, rfl⟩
    rw [P.wordLen_ofWord] at hx; subst hx
    exact ⟨fun i ↦ l.get i, by simp⟩

/-- The number of elements of `P.Presented` of exact word length `k`. -/
noncomputable def lengthCount (k : ℕ) : ℕ := (P.lengthSlice k).card

/-- Definitional equation for `lengthCount`. -/
lemma lengthCount_def (k : ℕ) : P.lengthCount k = (P.lengthSlice k).card := rfl

/-- The only element of word length `0` is `1`, so `P.lengthCount 0 = 1`. -/
@[simp, grind =]
lemma lengthCount_zero : P.lengthCount 0 = 1 := by
  classical
  have hslice : P.lengthSlice 0 = {1} := by ext x; simp [P.mem_lengthSlice_iff]
  rw [P.lengthCount_def, hslice, Finset.card_singleton]

/-- The spherical growth generating series `∑_{k ≥ 0} (lengthCount k : ℤ) X^k` in `ℤ⟦X⟧`. -/
noncomputable def growthSeries : PowerSeries ℤ :=
  PowerSeries.mk fun k ↦ (P.lengthCount k : ℤ)

/-- Definitional equation for `growthSeries`. -/
lemma growthSeries_def : P.growthSeries = PowerSeries.mk fun k ↦ (P.lengthCount k : ℤ) := rfl

@[simp, grind =]
lemma coeff_growthSeries (k : ℕ) : PowerSeries.coeff k P.growthSeries = (P.lengthCount k : ℤ) :=
  PowerSeries.coeff_mk k _

/-- The inclusion–exclusion denominator polynomial
`∑_{T ⊆ S, Δ_T exists} (-1)^|T| X^{wordLen (Δ_T)}` in `ℤ[X]`. -/
noncomputable def denomPoly : Polynomial ℤ := by
  classical
  exact ∑ T : Finset S,
    if P.HasCommonRightMultiple T then
      Polynomial.C ((-1 : ℤ) ^ T.card) * Polynomial.X ^ P.wordLen (P.rightLcmFinset T)
    else 0

/-- Definitional equation for `denomPoly`. -/
lemma denomPoly_def :
    P.denomPoly =
      ∑ T : Finset S,
        @ite (Polynomial ℤ) (P.HasCommonRightMultiple T) (Classical.propDecidable _)
          (Polynomial.C ((-1 : ℤ) ^ T.card) * Polynomial.X ^ P.wordLen (P.rightLcmFinset T))
          0 := rfl

/-- Under the cube condition, the constant coefficient of `P.denomPoly` equals `1`. -/
theorem denomPoly_coeff_zero (hCube : P.SatisfiesCubeCondition) : P.denomPoly.coeff 0 = 1 := by
  classical
  rw [denomPoly, ← Polynomial.coeff_coe, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum,
    map_sum, Finset.sum_eq_single (∅ : Finset S)]
  · simp [Polynomial.coeToPowerSeries.ringHom_apply, P.rightLcmFinset_empty hCube]
  · intro T _ hTne
    split_ifs with hT
    · have hpos : 0 < P.wordLen (P.rightLcmFinset T) :=
        P.wordLen_rightLcmFinset_pos hCube hT (Finset.nonempty_iff_ne_empty.mpr hTne)
      rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe,
        Polynomial.coeff_C_mul_X_pow]
      simp [hpos.ne]
    · simp
  · intro h; exact (h (Finset.mem_univ ∅)).elim

/-- Key cardinality identity for inclusion–exclusion: under the cube condition, for any subset
`T : Finset S` admitting a common right multiple with LCM length `d ≤ n`, the elements of length
`n` left-divisible by every generator in `T` are in bijection with `P.lengthSlice (n - d)`. -/
private lemma card_filter_leftDvd_eq_lengthCount (hCube : P.SatisfiesCubeCondition)
    {T : Finset S} (hT : P.HasCommonRightMultiple T) {n : ℕ}
    (hle : P.wordLen (P.rightLcmFinset T) ≤ n)
    [DecidablePred fun x : P.Presented ↦ ∀ s ∈ T, Monoid.LeftDvd (P.gen s) x] :
    ((P.lengthSlice n).filter fun x ↦ ∀ s ∈ T, Monoid.LeftDvd (P.gen s) x).card =
      P.lengthCount (n - P.wordLen (P.rightLcmFinset T)) := by
  have hcancel : IsLeftCancelMul P.Presented := P.isLeftCancelMul hCube
  have hr : Monoid.IsRightLcmSet (P.gen '' (T : Set S)) (P.rightLcmFinset T) :=
    P.isRightLcmSet_rightLcmFinset hCube hT
  rw [P.lengthCount_def]
  refine (Finset.card_bij (fun y _ ↦ P.rightLcmFinset T * y) ?_ ?_ ?_).symm
  · intro y hy
    rw [P.mem_lengthSlice_iff] at hy
    rw [Finset.mem_filter, P.mem_lengthSlice_iff]
    refine ⟨by rw [P.wordLen_mul, hy]; omega, fun s hs ↦ ?_⟩
    exact (hr.1 (P.gen s) ⟨s, hs, rfl⟩).mul_right y
  · intro y₁ _ y₂ _ h; exact mul_left_cancel h
  · intro x hx
    rw [Finset.mem_filter, P.mem_lengthSlice_iff] at hx
    have hrx : Monoid.LeftDvd (P.rightLcmFinset T) x :=
      hr.2 x fun _ ⟨s, hs, hs_eq⟩ ↦ hs_eq ▸ hx.2 s hs
    rcases hrx with ⟨y, rfl⟩
    refine ⟨y, ?_, rfl⟩
    rw [P.mem_lengthSlice_iff]
    rw [P.wordLen_mul] at hx; omega

/-- **Inclusion–exclusion identity for homogeneous complemented monoids**: under the cube
condition, multiplying the spherical growth series by the LCM denominator polynomial gives `1`. -/
theorem denomPoly_mul_growthSeries (hCube : P.SatisfiesCubeCondition) :
    (P.denomPoly : PowerSeries ℤ) * P.growthSeries = 1 := by
  classical
  ext n
  have hcoe_sum :
      (P.denomPoly : PowerSeries ℤ) =
        ∑ T : Finset S,
          if P.HasCommonRightMultiple T then
            PowerSeries.C ((-1 : ℤ) ^ T.card) *
              PowerSeries.X ^ P.wordLen (P.rightLcmFinset T)
          else 0 := by
    rw [denomPoly, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    split_ifs <;> simp [Polynomial.coeToPowerSeries.ringHom_apply]
  have hsum :
      (P.denomPoly : PowerSeries ℤ) * P.growthSeries =
        ∑ T : Finset S,
          if P.HasCommonRightMultiple T then
            PowerSeries.C ((-1 : ℤ) ^ T.card) *
              (P.growthSeries * PowerSeries.X ^ P.wordLen (P.rightLcmFinset T))
          else 0 := by
    rw [hcoe_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    split_ifs
    · rw [mul_assoc, PowerSeries.X_pow_mul]
    · simp
  rw [hsum, map_sum]
  have hterm : ∀ T : Finset S,
      PowerSeries.coeff n
        (if P.HasCommonRightMultiple T then
          PowerSeries.C ((-1 : ℤ) ^ T.card) *
            (P.growthSeries * PowerSeries.X ^ P.wordLen (P.rightLcmFinset T))
        else 0) =
      (-1 : ℤ) ^ T.card *
        (((P.lengthSlice n).filter fun x ↦ ∀ s ∈ T, Monoid.LeftDvd (P.gen s) x).card : ℤ) := by
    intro T
    by_cases hT : P.HasCommonRightMultiple T
    · simp only [hT, ↓reduceIte, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
      split_ifs with hle
      · rw [P.coeff_growthSeries, P.card_filter_leftDvd_eq_lengthCount hCube hT hle]
      · push Not at hle
        have hempty :
            ((P.lengthSlice n).filter fun x ↦ ∀ s ∈ T, Monoid.LeftDvd (P.gen s) x) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x hx hall
          rw [P.mem_lengthSlice_iff] at hx
          have hr := P.isRightLcmSet_rightLcmFinset hCube hT
          rcases hr.2 x (fun _ ⟨s, hs, hs_eq⟩ ↦ hs_eq ▸ hall s hs) with ⟨q, hq⟩
          have hlen := congrArg P.wordLen hq
          rw [hx, P.wordLen_mul] at hlen; omega
        rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]
    · simp only [hT, ↓reduceIte, map_zero]
      have hempty :
          ((P.lengthSlice n).filter fun x ↦ ∀ s ∈ T, Monoid.LeftDvd (P.gen s) x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hall; exact hT ⟨x, hall⟩
      rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]
  simp_rw [hterm]
  have hswap :
      ∑ T : Finset S, (-1 : ℤ) ^ T.card *
        (((P.lengthSlice n).filter fun x ↦ ∀ s ∈ T, Monoid.LeftDvd (P.gen s) x).card : ℤ) =
      ∑ x ∈ P.lengthSlice n,
        ∑ T ∈ (Finset.univ.filter fun s : S ↦ Monoid.LeftDvd (P.gen s) x).powerset,
          (-1 : ℤ) ^ T.card := by
    have hcard : ∀ T : Finset S,
        (((P.lengthSlice n).filter fun x ↦ ∀ s ∈ T, Monoid.LeftDvd (P.gen s) x).card : ℤ) =
        ∑ x ∈ P.lengthSlice n, if ∀ s ∈ T, Monoid.LeftDvd (P.gen s) x then (1 : ℤ) else 0 :=
      fun _ ↦ by rw [Finset.sum_boole]
    simp_rw [hcard, Finset.mul_sum, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext T; simp [Finset.mem_powerset, Finset.subset_iff]
  rw [hswap]
  have hinner : ∀ x ∈ P.lengthSlice n,
      ∑ T ∈ (Finset.univ.filter fun s : S ↦ Monoid.LeftDvd (P.gen s) x).powerset,
        (-1 : ℤ) ^ T.card = if x = 1 then (1 : ℤ) else 0 := by
    intro x _
    let D := Finset.univ.filter fun s : S ↦ Monoid.LeftDvd (P.gen s) x
    change ∑ T ∈ D.powerset, (-1 : ℤ) ^ T.card = if x = 1 then 1 else 0
    have hpow : ∑ T ∈ D.powerset, (-1 : ℤ) ^ T.card = (1 + (-1 : ℤ)) ^ D.card := by
      rw [Finset.sum_powerset_apply_card]
      have hbin := add_pow (-1 : ℤ) (1 : ℤ) D.card
      simp only [one_pow, mul_one, add_comm (-1 : ℤ) 1] at hbin
      rw [hbin]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpow, add_neg_cancel]
    by_cases hx : x = 1
    · subst hx
      have hD : D = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro s _ hdvd
        exact P.gen_ne_one s ((Monoid.leftDvd_one_iff P.hasNoNontrivialUnit (P.gen s)).mp hdvd)
      simp [hD]
    · have hDne : D.Nonempty := by
        rcases P.exists_gen_leftDvd_of_ne_one hx with ⟨s, hs⟩
        exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
      simp [hx, zero_pow (Finset.card_pos.mpr hDne).ne']
  rw [Finset.sum_congr rfl hinner]
  cases n with
  | zero =>
    have hslice : P.lengthSlice 0 = {1} := by ext x; simp [P.mem_lengthSlice_iff]
    simp [hslice]
  | succ m =>
    have h1not : (1 : P.Presented) ∉ P.lengthSlice (m + 1) := by simp [P.mem_lengthSlice_iff]
    rw [Finset.sum_eq_zero]
    · simp
    · intro x hx; have hne : x ≠ 1 := fun h ↦ h1not (h ▸ hx); simp [hne]

/-- **Rationality of the spherical generating series**: for any finitely generated homogeneous
complemented presentation satisfying the cube condition, `P.growthSeries` is `ℤ`-rational. -/
theorem isSemiringRational_growthSeries (hCube : P.SatisfiesCubeCondition) :
    PowerSeries.IsSemiringRational P.growthSeries := by
  let q : Polynomial ℤ := 1 - P.denomPoly
  have hq0 : q.coeff 0 = 0 := by simp [q, P.denomPoly_coeff_zero hCube]
  have hqprop : PowerSeries.IsProper (q : PowerSeries ℤ) := by
    rw [PowerSeries.isProper_iff_coeff_zero, Polynomial.coeff_coe, hq0]
  have hmul : (1 - (q : PowerSeries ℤ)) * P.growthSeries = 1 := by
    have h1 : (1 : PowerSeries ℤ) - (q : PowerSeries ℤ) = (P.denomPoly : PowerSeries ℤ) := by
      simp [q]
    rw [h1]; exact P.denomPoly_mul_growthSeries hCube
  have hgrowth : P.growthSeries = PowerSeries.quasiInv (q : PowerSeries ℤ) := by
    calc P.growthSeries
        = 1 * P.growthSeries := (one_mul _).symm
      _ = (PowerSeries.quasiInv (q : PowerSeries ℤ) * (1 - (q : PowerSeries ℤ))) *
            P.growthSeries := by rw [PowerSeries.quasiInv_mul_one_sub hqprop]
      _ = PowerSeries.quasiInv (q : PowerSeries ℤ) *
            ((1 - (q : PowerSeries ℤ)) * P.growthSeries) := mul_assoc _ _ _
      _ = PowerSeries.quasiInv (q : PowerSeries ℤ) := by rw [hmul, mul_one]
  rw [hgrowth]
  exact (PowerSeries.isSemiringRational_coe_polynomial q).quasiInv hqprop

end GrowthSeriesRationality

end ComplementPresentation

section CommutingTwoGenWitness

/-- The free commutative monoid presentation on two generators (`Fin 2`): `comp i j = [j]` for
`i ≠ j` and `comp i i = []`. -/
def commTwoPresentation : ComplementPresentation (Fin 2) where
  comp a b := if a = b then some [] else some [b]
  comp_self a := by simp
  isSome_comm a b := by split_ifs <;> simp
  length_comm := by
    intro a b u v hu hv
    split_ifs at hu hv
    · cases hu; cases hv; rfl
    · omega
    · omega
    · cases hu; cases hv; rfl
  ne_nil_of_ne := by
    intro a b u hne hu
    simp only [hne, ↓reduceIte, Option.some.injEq] at hu
    simp [← hu]

/-- The two-generator commuting presentation satisfies Dehornoy's cube condition vacuously because
`Fin 2` has no triple of pairwise distinct elements. -/
theorem commTwoPresentation_cubeCondition : commTwoPresentation.SatisfiesCubeCondition := by
  intro a k b _ _ _ _ _ _ hab hak hbk
  fin_cases a <;> fin_cases k <;> fin_cases b <;> contradiction

/-- The denominator polynomial of the two-generator commuting monoid is `(1 - X) ^ 2`. -/
theorem commTwoPresentation_denomPoly :
    commTwoPresentation.denomPoly = (1 - Polynomial.X) ^ 2 := by
  have hCube := commTwoPresentation_cubeCondition
  have h01 : commTwoPresentation.comp 0 1 = some [1] := rfl
  have h10 : commTwoPresentation.comp 1 0 = some [0] := rfl
  have hcomm :
      commTwoPresentation.gen 0 * commTwoPresentation.gen 1 =
      commTwoPresentation.gen 1 * commTwoPresentation.gen 0 := by
    simpa using commTwoPresentation.gen_mul_ofWord_comp h01 h10
  have hhas : ∀ T : Finset (Fin 2), commTwoPresentation.HasCommonRightMultiple T := fun _ ↦
    ⟨commTwoPresentation.gen 0 * commTwoPresentation.gen 1, fun s _ ↦ by
      fin_cases s
      · exact ⟨commTwoPresentation.gen 1, rfl⟩
      · exact ⟨commTwoPresentation.gen 0, hcomm⟩⟩
  have hlcm_single : ∀ i : Fin 2,
      commTwoPresentation.rightLcmFinset {i} = commTwoPresentation.gen i := fun i ↦
    commTwoPresentation.rightLcmFinset_eq_of_isRightLcmSet hCube
      ⟨by rintro _ ⟨s, hs, rfl⟩; rw [Finset.mem_coe, Finset.mem_singleton] at hs; subst hs
          exact Monoid.leftDvd_refl _,
       fun z hz ↦ hz (commTwoPresentation.gen i) ⟨i, by simp, rfl⟩⟩
  have hlcm_univ :
      commTwoPresentation.rightLcmFinset Finset.univ =
        commTwoPresentation.gen 0 * commTwoPresentation.gen 1 := by
    apply commTwoPresentation.rightLcmFinset_eq_of_isRightLcmSet hCube
    refine ⟨?_, ?_⟩
    · rintro _ ⟨s, _, rfl⟩
      fin_cases s
      · exact ⟨commTwoPresentation.gen 1, rfl⟩
      · exact ⟨commTwoPresentation.gen 0, hcomm⟩
    · intro z hz
      have h0z : Monoid.LeftDvd (commTwoPresentation.gen 0) z := hz _ ⟨0, by simp, rfl⟩
      have h1z : Monoid.LeftDvd (commTwoPresentation.gen 1) z := hz _ ⟨1, by simp, rfl⟩
      rcases h0z with ⟨u, rfl⟩; rcases h1z with ⟨v, hv⟩
      rcases (commTwoPresentation.gen_mul_eq_gen_mul_iff hCube 0 1 u v).mp hv with
        ⟨u01, u10, w, hu01, _, rfl, _⟩
      rw [h01] at hu01; cases hu01
      exact ⟨w, by simp [mul_assoc]⟩
  have huniv :
      (Finset.univ : Finset (Finset (Fin 2))) =
        {∅, {(0 : Fin 2)}, {(1 : Fin 2)}, (Finset.univ : Finset (Fin 2))} := by decide
  rw [ComplementPresentation.denomPoly_def]
  have hite : ∀ T : Finset (Fin 2),
      @ite (Polynomial ℤ) (commTwoPresentation.HasCommonRightMultiple T)
        (Classical.propDecidable _)
        (Polynomial.C ((-1 : ℤ) ^ T.card) * Polynomial.X ^ commTwoPresentation.wordLen
          (commTwoPresentation.rightLcmFinset T)) 0 =
      Polynomial.C ((-1 : ℤ) ^ T.card) * Polynomial.X ^ commTwoPresentation.wordLen
        (commTwoPresentation.rightLcmFinset T) :=
    fun T ↦ ite_eq_left (hhas T)
  simp_rw [hite]
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    commTwoPresentation.rightLcmFinset_empty hCube, hlcm_single 0, hlcm_single 1, hlcm_univ]
  simp only [Finset.card_empty, pow_zero, map_one, ComplementPresentation.wordLen_one, one_mul,
    Finset.card_singleton, pow_one, map_neg, ComplementPresentation.wordLen_gen, Finset.card_univ,
    Fintype.card_fin, ComplementPresentation.wordLen_mul, neg_sq, one_pow]
  ring

/-- Non-vacuous rationality witness: for the two-generator commuting monoid,
`((1 - X) ^ 2) * growthSeries = 1`. -/
theorem commTwoPresentation_growthSeries_identity :
    (((1 - Polynomial.X) ^ 2 : Polynomial ℤ) : PowerSeries ℤ) *
      commTwoPresentation.growthSeries = 1 := by
  rw [← commTwoPresentation_denomPoly]
  exact commTwoPresentation.denomPoly_mul_growthSeries commTwoPresentation_cubeCondition

end CommutingTwoGenWitness

end Papers.arxiv_2311_00881.Complemented
