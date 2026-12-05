module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sedlár, "Kleene Algebra With Tests for
   Weighted Programs", arXiv:2303.00322, https://arxiv.org/abs/2303.00322. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00322.StandardExamples

import Mathlib.Data.ENat.Lattice

/-!
# Language-Theoretic Algebra `GT` of Weighted Guarded Strings (Section 5)

This module formalizes weighted guarded strings, unambiguous / crisp / uniform / universal sets,
unambiguous union (`Cup`), coalesced product (`diamond`), Definition 10 (`GT`), Theorem 2
(`T^G ≅ GT`), and Definition 11 (canonical valuations in `GT`) of *Kleene Algebra With Tests for
Weighted Programs* (`arXiv:2303.00322` by Igor Sedlár, `main.tex:502-546, 832-882`).

## Main definitions

- `Papers.arxiv_2303_00322.WeightedGS`: weighted guarded strings `s(m)` (`GuardedString A T × ℕ`,
  `main.tex:502`).
- `Papers.arxiv_2303_00322.IsUnambiguous`, `IsCrisp`, `IsUniform`, `IsUniversal`: predicates on
  sets of weighted guarded strings (`main.tex:506`).
- `Papers.arxiv_2303_00322.unambClosure`, `unambUnion`, `unambBigUnion`, `wgsProd`: unambiguous
  closure `X^Cup`, binary/indexed unambiguous union, and coalesced product `X ⋄ Y`
  (`main.tex:508-521`).
- `Papers.arxiv_2303_00322.GT`: the `*`-continuous KAWT of unambiguous sets of weighted guarded
  strings (Definition 10, `main.tex:523-533`).
- `Papers.arxiv_2303_00322.IsCanonicalValuation`, `canonicalValuation`: canonical valuations in
  `GT` (Definition 11, `main.tex:540-546`).

## Main results

- `Papers.arxiv_2303_00322.tg_equiv_gt`: **Theorem 2** (`main.tex:536-538, 832-880`), proving
  `KAWTEquiv (TropicalGuarded A T) (GT A T)` via `τ(λ) = {s(n) | λ(s) = n ≠ ∞}`.
- `Papers.arxiv_2303_00322.gt_literal_universal_weights_not_mem_zero` and
  `gt_literal_uniform_weights_too_large`: witnesses documenting why `S^{GT}` consists of sets of
  weighted atoms that are empty or both uniform and universal (`main.tex:528, 845`).
-/

public section

namespace Papers.arxiv_2303_00322

universe u v

open scoped Computability

/-! ### Helper lemma for suprema in `TropicalENat` -/

private theorem eq_ofNat_of_val {x : TropicalENat} {n : ℕ} (h : x.val = (n : ENat)) :
    x = TropicalENat.ofNat n :=
  TropicalENat.ext (h.trans (TropicalENat.ofNat_val n).symm)

private theorem eq_zero_of_val {x : TropicalENat} (h : x.val = ⊤) : x = 0 :=
  TropicalENat.ext (h.trans TropicalENat.zero_val.symm)

/-- Exact characterization of when a supremum in `TropicalENat` takes a finite value `ofNat n`:
the minimum over `ENat` is attained at some index `i` and bounded below by `n` everywhere. -/
theorem tropicalENat_iSup_eq_ofNat_iff {ι : Sort*} (f : ι → TropicalENat) (n : ℕ) :
    (⨆ i, f i) = TropicalENat.ofNat n ↔
      (∃ i, f i = TropicalENat.ofNat n) ∧ (∀ i m, f i = TropicalENat.ofNat m → n ≤ m) := by
  constructor
  · intro h
    have hval : (⨅ i, (f i).val) = (n : ENat) := by
      have hv := congrArg TropicalENat.val h
      simpa only [TropicalENat.iSup_val, TropicalENat.ofNat_val] using hv
    have hne : Nonempty ι := by
      by_contra hempty
      have : IsEmpty ι := not_nonempty_iff.mp hempty
      rw [iInf_of_empty] at hval
      exact ENat.top_ne_natCast n hval
    obtain ⟨i, hi⟩ := ENat.exists_eq_iInf (fun j ↦ (f j).val)
    refine ⟨⟨i, eq_ofNat_of_val (hi.trans hval)⟩, fun j m hm ↦ ?_⟩
    have hle : (n : ENat) ≤ (m : ENat) := by
      rw [← hval, ← TropicalENat.ofNat_val m, ← hm]
      exact iInf_le (fun k ↦ (f k).val) j
    exact Nat.cast_le.mp hle
  · rintro ⟨⟨i, hi⟩, hmin⟩
    apply TropicalENat.ext
    rw [TropicalENat.iSup_val, TropicalENat.ofNat_val]
    apply le_antisymm
    · calc
        (⨅ j, (f j).val) ≤ (f i).val := iInf_le (fun j ↦ (f j).val) i
        _ = (n : ENat) := by rw [hi, TropicalENat.ofNat_val]
    · refine le_iInf fun j ↦ ?_
      cases hj : (f j).val with
      | top => exact le_top
      | coe m =>
        have hfj : f j = TropicalENat.ofNat m := eq_ofNat_of_val hj
        exact Nat.cast_le.mpr (hmin j m hfj)

/-! ### Weighted guarded strings and set operations (`main.tex:502-521`) -/

/-- A weighted guarded string `s(m)` over `(A, T)` (`main.tex:502`): a guarded string `s` paired
with a natural-number weight `m : ℕ` (representing `s □^m`). -/
abbrev WeightedGS (A : Type u) (T : Type v) : Type (max u v) :=
  GuardedString A T × ℕ

/-- A weighted atom is a weighted guarded string `s(m)` with `s ∈ 1_A` (`main.tex:502`). -/
def IsWeightedAtom {A : Type u} {T : Type v} (p : WeightedGS A T) : Prop :=
  p.1.IsAtom

/-- A set `X` of weighted guarded strings is *unambiguous* iff `s(m) ∈ X` and `s(n) ∈ X` implies
`m = n` (`main.tex:506`). -/
def IsUnambiguous {A : Type u} {T : Type v} (X : Set (WeightedGS A T)) : Prop :=
  ∀ s m n, (s, m) ∈ X → (s, n) ∈ X → m = n

theorem IsUnambiguous.eq {A : Type u} {T : Type v} {X : Set (WeightedGS A T)}
    (h : IsUnambiguous X) {s : GuardedString A T} {m n : ℕ}
    (hm : (s, m) ∈ X) (hn : (s, n) ∈ X) : m = n :=
  h s m n hm hn

/-- A set `X` of weighted guarded strings is *crisp* iff `s(m) ∈ X` implies `m = 0`
(`main.tex:506`). -/
def IsCrisp {A : Type u} {T : Type v} (X : Set (WeightedGS A T)) : Prop :=
  ∀ s m, (s, m) ∈ X → m = 0

/-- A set `X` of weighted guarded strings is *uniform* iff `s(m), t(n) ∈ X` implies `m = n`
(`main.tex:506`). -/
def IsUniform {A : Type u} {T : Type v} (X : Set (WeightedGS A T)) : Prop :=
  ∀ s m t n, (s, m) ∈ X → (t, n) ∈ X → m = n

/-- A set `X` of weighted guarded strings is *universal* (on atoms) iff for every atom `a : Atom A`
there exists `n : ℕ` with `a(n) ∈ X` (`main.tex:506`). -/
def IsUniversal {A : Type u} {T : Type v} (X : Set (WeightedGS A T)) : Prop :=
  ∀ a : Atom A, ∃ n : ℕ, (GuardedString.ofAtom a, n) ∈ X

/-- Remark at `main.tex:506`: every uniform set of weighted guarded strings is unambiguous. -/
theorem IsUniform.isUnambiguous {A : Type u} {T : Type v} {X : Set (WeightedGS A T)}
    (h : IsUniform X) : IsUnambiguous X :=
  fun s _ _ hm hn ↦ h s _ s _ hm hn

/-- Every crisp set of weighted guarded strings is unambiguous. -/
theorem IsCrisp.isUnambiguous {A : Type u} {T : Type v} {X : Set (WeightedGS A T)}
    (h : IsCrisp X) : IsUnambiguous X :=
  fun s _ _ hm hn ↦ (h s _ hm).trans (h s _ hn).symm

/-- The unambiguous closure `X^Cup` of a set `X` of weighted guarded strings (`main.tex:510-512`),
retaining for each guarded string `s` only its minimal weight among those occurring in `X`. -/
def unambClosure {A : Type u} {T : Type v} (X : Set (WeightedGS A T)) : Set (WeightedGS A T) :=
  {p | p ∈ X ∧ ∀ m, (p.1, m) ∈ X → p.2 ≤ m}

/-- Membership characterization for `unambClosure`. -/
theorem mem_unambClosure {A : Type u} {T : Type v} {X : Set (WeightedGS A T)}
    {s : GuardedString A T} {n : ℕ} :
    (s, n) ∈ unambClosure X ↔ (s, n) ∈ X ∧ ∀ m, (s, m) ∈ X → n ≤ m := by
  rfl

/-- `unambClosure X` is always unambiguous. -/
theorem unambClosure_isUnambiguous {A : Type u} {T : Type v} (X : Set (WeightedGS A T)) :
    IsUnambiguous (unambClosure X) :=
  fun _ _ _ hm hn ↦ le_antisymm (hm.2 _ hn.1) (hn.2 _ hm.1)

/-- Unambiguous closure is the identity on unambiguous sets. -/
theorem unambClosure_eq_self {A : Type u} {T : Type v} {X : Set (WeightedGS A T)}
    (h : IsUnambiguous X) : unambClosure X = X := by
  ext ⟨s, n⟩
  exact ⟨fun hp ↦ hp.1, fun hp ↦ ⟨hp, fun m hm ↦ (h s n m hp hm).le⟩⟩

/-- Binary unambiguous union `X Cup Y := (X ∪ Y)^Cup` (`main.tex:510`). -/
def unambUnion {A : Type u} {T : Type v} (X Y : Set (WeightedGS A T)) : Set (WeightedGS A T) :=
  unambClosure (X ∪ Y)

/-- Membership characterization for `unambUnion`. -/
theorem mem_unambUnion {A : Type u} {T : Type v} {X Y : Set (WeightedGS A T)}
    {s : GuardedString A T} {n : ℕ} :
    (s, n) ∈ unambUnion X Y ↔
      ((s, n) ∈ X ∨ (s, n) ∈ Y) ∧ ∀ m, (s, m) ∈ X ∨ (s, m) ∈ Y → n ≤ m := by
  rfl

/-- Every singleton set of weighted guarded strings is unambiguous. -/
theorem isUnambiguous_singleton {A : Type u} {T : Type v} (p : WeightedGS A T) :
    IsUnambiguous ({p} : Set (WeightedGS A T)) := by
  intro _ _ _ h1 h2
  exact (congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm

/-- Any subset of an unambiguous set is unambiguous. -/
theorem IsUnambiguous.mono {A : Type u} {T : Type v} {X Y : Set (WeightedGS A T)}
    (hY : IsUnambiguous Y) (hXY : X ⊆ Y) : IsUnambiguous X :=
  fun s m n hm hn ↦ hY s m n (hXY hm) (hXY hn)

/-- Indexed unambiguous union `Bigcup_i F i := (⋃ i, F i)^Cup` (`main.tex:530`). -/
def unambBigUnion {A : Type u} {T : Type v} {ι : Sort*} (F : ι → Set (WeightedGS A T)) :
    Set (WeightedGS A T) :=
  unambClosure (⋃ i, F i)

/-- Pointwise lifting of coalesced product `X ⋄ Y` to sets of weighted guarded strings
(`main.tex:516-521, 534`). -/
def wgsProd {A : Type u} {T : Type v} (X Y : Set (WeightedGS A T)) : Set (WeightedGS A T) :=
  {p | ∃ t k u l, (t, k) ∈ X ∧ (u, l) ∈ Y ∧
    (guardedPartialSemigroup A T).MulEq t u p.1 ∧ k + l = p.2}

/-- Membership characterization for `wgsProd`. -/
theorem mem_wgsProd {A : Type u} {T : Type v} {X Y : Set (WeightedGS A T)}
    {s : GuardedString A T} {n : ℕ} :
    (s, n) ∈ wgsProd X Y ↔
      ∃ t k u l, (t, k) ∈ X ∧ (u, l) ∈ Y ∧
        (guardedPartialSemigroup A T).MulEq t u s ∧ k + l = n := by
  rfl

/-! ### Definition 10: The language-theoretic algebra `GT` (`main.tex:523-533`) -/

/-- **Definition 10** (`main.tex:523-533`): the carrier `K^{GT}` of all unambiguous sets of weighted
guarded strings over `(A, T)`. -/
@[ext]
structure GT (A : Type u) (T : Type v) : Type (max u v) where
  /-- Underlying set of weighted guarded strings. -/
  carrier : Set (WeightedGS A T)
  /-- Unambiguity invariant (`s(m), s(n) ∈ carrier → m = n`). -/
  unambiguous : IsUnambiguous carrier

namespace GT

variable {A : Type u} {T : Type v}

instance : Zero (GT A T) :=
  ⟨⟨∅, by intro _ _ _ hm; exact absurd hm (Set.notMem_empty _)⟩⟩

instance : One (GT A T) :=
  ⟨⟨{p | p.1.IsAtom ∧ p.2 = 0}, by intro _ _ _ hm hn; exact hm.2.trans hn.2.symm⟩⟩

instance : Add (GT A T) :=
  ⟨fun X Y ↦ ⟨unambUnion X.carrier Y.carrier, by exact unambClosure_isUnambiguous _⟩⟩

instance : Mul (GT A T) :=
  ⟨fun X Y ↦ ⟨unambClosure (wgsProd X.carrier Y.carrier), by exact unambClosure_isUnambiguous _⟩⟩

@[simp] theorem zero_carrier : (0 : GT A T).carrier = ∅ := by rfl
@[simp] theorem one_carrier : (1 : GT A T).carrier = {p | p.1.IsAtom ∧ p.2 = 0} := by rfl
@[simp] theorem add_carrier (X Y : GT A T) :
    (X + Y).carrier = unambUnion X.carrier Y.carrier := by rfl
@[simp] theorem mul_carrier (X Y : GT A T) :
    (X * Y).carrier = unambClosure (wgsProd X.carrier Y.carrier) := by rfl

/-- Embed a set of atoms `S ⊆ Atom A` as a crisp test element `{a(0) | a ∈ S}` in `GT A T`. -/
def ofAtomSet (S : Set (Atom A)) : GT A T :=
  ⟨{p | ∃ a ∈ S, p = (GuardedString.ofAtom a, 0)}, by
    rintro s m n ⟨a, _, hm⟩ ⟨b, _, hn⟩
    exact (congrArg Prod.snd hm).trans (congrArg Prod.snd hn).symm⟩

/-- Embed a single natural-number weight `k : ℕ` as the uniform universal weighted-atom set
`{a(k) | a ∈ Atom A}` in `GT A T`. -/
def ofWeightNat (k : ℕ) : GT A T :=
  ⟨{p | p.1.IsAtom ∧ p.2 = k}, by intro _ _ _ hm hn; exact hm.2.trans hn.2.symm⟩

/-- Canonical interpretation of an atomic program `p : T` in `GT A T`
(`{a p b (0) | a, b ∈ Atom A}`, Definition 11, `main.tex:543`). -/
def ofProgAtom (p : T) : GT A T :=
  ⟨{q | (∃ a b : Atom A, q.1 = GuardedString.singleStep a p b) ∧ q.2 = 0},
    by intro _ _ _ hm hn; exact hm.2.trans hn.2.symm⟩

/-- Membership characterization for `GT.ofAtomSet`. -/
theorem mem_ofAtomSet (S : Set (Atom A)) (s : GuardedString A T) (n : ℕ) :
    (s, n) ∈ (ofAtomSet (T := T) S).carrier ↔ ∃ a ∈ S, s = GuardedString.ofAtom a ∧ n = 0 := by
  change (∃ a ∈ S, (s, n) = (GuardedString.ofAtom a, 0)) ↔ _
  simp [Prod.ext_iff]

/-- Membership characterization for `GT.ofWeightNat`. -/
theorem mem_ofWeightNat (k : ℕ) (s : GuardedString A T) (n : ℕ) :
    (s, n) ∈ (ofWeightNat (A := A) (T := T) k).carrier ↔ s.IsAtom ∧ n = k := by
  rfl

/-- Membership characterization for `GT.ofProgAtom`. -/
theorem mem_ofProgAtom (p : T) (s : GuardedString A T) (n : ℕ) :
    (s, n) ∈ (ofProgAtom (A := A) p).carrier ↔
      (∃ a b : Atom A, s = GuardedString.singleStep a p b) ∧ n = 0 := by
  rfl

/-! ### The explicit bijection `τ : T^G → GT` (Theorem 2, `main.tex:836-880`) -/

/-- The isomorphism map `τ : T^G → GT` defined by `τ(λ) = {s(n) | λ(s) = n ≠ ∞}`
(`main.tex:836-839`). -/
def tau (f : TropicalGuarded A T) : GT A T :=
  ⟨{p | f p.1 = TropicalENat.ofNat p.2}, by
    intro s m n hm hn
    exact TropicalENat.ofNat_inj.mp (hm.symm.trans hn)⟩

/-- Membership characterization for `tau`. -/
theorem mem_tau_iff (f : TropicalGuarded A T) (s : GuardedString A T) (n : ℕ) :
    (s, n) ∈ (tau f).carrier ↔ f s = TropicalENat.ofNat n := by
  rfl

/-- Inverse map `τ⁻¹ : GT → T^G`, sending `s` to the unique `n` with `s(n) ∈ X` or `∞` if none
exists. -/
noncomputable def tauInv (X : GT A T) : TropicalGuarded A T :=
  ⟨fun s ↦
    @dite _ (∃ n : ℕ, (s, n) ∈ X.carrier) (Classical.propDecidable _)
      (fun h ↦ TropicalENat.ofNat (Classical.choose h))
      (fun _ ↦ 0)⟩

theorem tauInv_eq_ofNat_iff (X : GT A T) (s : GuardedString A T) (n : ℕ) :
    tauInv X s = TropicalENat.ofNat n ↔ (s, n) ∈ X.carrier := by
  classical
  change (@dite _ (∃ m : ℕ, (s, m) ∈ X.carrier) (Classical.propDecidable _)
    (fun h ↦ TropicalENat.ofNat (Classical.choose h)) (fun _ ↦ 0)) = TropicalENat.ofNat n ↔
    (s, n) ∈ X.carrier
  split_ifs with h
  · constructor
    · intro heq
      have hchoose := TropicalENat.ofNat_inj.mp heq
      exact hchoose ▸ Classical.choose_spec h
    · intro hsn
      exact congrArg TropicalENat.ofNat (X.unambiguous s _ n (Classical.choose_spec h) hsn)
  · constructor
    · intro heq
      exact absurd heq.symm (TropicalENat.ofNat_ne_zero n)
    · intro hsn
      exact absurd ⟨n, hsn⟩ h

theorem tauInv_tau (f : TropicalGuarded A T) : tauInv (tau f) = f := by
  classical
  apply PartialSemigroupFun.ext
  intro s
  let t : GuardedString A T := s
  change tauInv (tau f) t = f t
  cases h : (f t).val with
  | top =>
    have hf0 : f t = 0 := eq_zero_of_val h
    have hnot : ¬ ∃ n : ℕ, (t, n) ∈ (tau f).carrier := by
      rintro ⟨n, hn⟩
      rw [mem_tau_iff, hf0] at hn
      exact TropicalENat.ofNat_ne_zero n hn.symm
    change (@dite _ (∃ n : ℕ, (t, n) ∈ (tau f).carrier) (Classical.propDecidable _)
      (fun h' ↦ TropicalENat.ofNat (Classical.choose h')) (fun _ ↦ 0)) = f t
    rw [dite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot), hf0]
  | coe n =>
    have hfn : f t = TropicalENat.ofNat n := eq_ofNat_of_val h
    rw [hfn, tauInv_eq_ofNat_iff, mem_tau_iff, hfn]

theorem tau_tauInv (X : GT A T) : tau (tauInv X) = X := by
  ext ⟨s, n⟩
  exact (mem_tau_iff _ _ _).trans (tauInv_eq_ofNat_iff X s n)

theorem tau_injective : Function.Injective (tau (A := A) (T := T)) :=
  Function.LeftInverse.injective tauInv_tau

theorem tau_surjective : Function.Surjective (tau (A := A) (T := T)) :=
  Function.RightInverse.surjective tau_tauInv

/-- Theorem 2 step (iv) (`main.tex:851`): `τ(0) = ∅ = 0^{GT}`. -/
theorem tau_zero : tau (0 : TropicalGuarded A T) = 0 := by
  ext ⟨s, n⟩
  rw [mem_tau_iff, zero_carrier, Set.mem_empty_iff_false, iff_false]
  intro h
  exact TropicalENat.ofNat_ne_zero n h.symm

/-- Theorem 2 step (iii) (`main.tex:849`): `τ(1) = {s(0) | s ∈ 1_A} = 1^{GT}`. -/
theorem tau_one : tau (1 : TropicalGuarded A T) = 1 := by
  ext ⟨s, n⟩
  rw [mem_tau_iff, one_carrier]
  change (1 : TropicalGuarded A T) s = TropicalENat.ofNat n ↔ s.IsAtom ∧ n = 0
  by_cases hs : s.IsAtom
  · have hm : (s : (guardedPartialSemigroup A T).Carrier) ∈ (guardedPartialSemigroup A T).I := hs
    rw [PartialSemigroupFun.one_apply_of_mem hm]
    constructor
    · intro h
      exact ⟨hs, (TropicalENat.ofNat_inj.mp (TropicalENat.ofNat_zero.trans h)).symm⟩
    · rintro ⟨_, rfl⟩
      exact TropicalENat.ofNat_zero.symm
  · have hm : (s : (guardedPartialSemigroup A T).Carrier) ∉ (guardedPartialSemigroup A T).I := hs
    rw [PartialSemigroupFun.one_apply_of_notMem hm]
    constructor
    · intro h
      exact absurd h.symm (TropicalENat.ofNat_ne_zero n)
    · rintro ⟨h, _⟩
      exact absurd h hs

/-- Theorem 2 step (vi) (`main.tex:862-866`): `τ(λ + λ') = τ(λ) Cup τ(λ')`. -/
theorem tau_add (f g : TropicalGuarded A T) : tau (f + g) = tau f + tau g := by
  ext ⟨s, n⟩
  rw [mem_tau_iff, add_carrier, unambUnion, mem_unambClosure, Set.mem_union,
    mem_tau_iff, mem_tau_iff]
  change f s + g s = TropicalENat.ofNat n ↔
    (f s = TropicalENat.ofNat n ∨ g s = TropicalENat.ofNat n) ∧
      ∀ m, f s = TropicalENat.ofNat m ∨ g s = TropicalENat.ofNat m → n ≤ m
  constructor
  · intro h
    have hv : min (f s).val (g s).val = (n : ENat) := by
      have := congrArg TropicalENat.val h
      simpa only [TropicalENat.add_val, TropicalENat.ofNat_val] using this
    constructor
    · rcases min_cases (f s).val (g s).val with ⟨hm, _⟩ | ⟨hm, _⟩
      · exact Or.inl (eq_ofNat_of_val (hm.symm.trans hv))
      · exact Or.inr (eq_ofNat_of_val (hm.symm.trans hv))
    · rintro m (hfm | hgm)
      · have hle : (n : ENat) ≤ (m : ENat) := by
          rw [← hv, ← TropicalENat.ofNat_val m, ← hfm]; exact min_le_left _ _
        exact Nat.cast_le.mp hle
      · have hle : (n : ENat) ≤ (m : ENat) := by
          rw [← hv, ← TropicalENat.ofNat_val m, ← hgm]; exact min_le_right _ _
        exact Nat.cast_le.mp hle
  · rintro ⟨hf | hg, hmin⟩
    · apply TropicalENat.ext
      rw [TropicalENat.add_val, hf, TropicalENat.ofNat_val]
      cases hg' : (g s).val with
      | top => exact min_top_right _
      | coe m =>
        have hle : n ≤ m := hmin m (Or.inr (eq_ofNat_of_val hg'))
        exact min_eq_left (Nat.cast_le.mpr hle)
    · apply TropicalENat.ext
      rw [TropicalENat.add_val, hg, TropicalENat.ofNat_val]
      cases hf' : (f s).val with
      | top => exact min_top_left _
      | coe m =>
        have hle : n ≤ m := hmin m (Or.inl (eq_ofNat_of_val hf'))
        exact min_eq_right (Nat.cast_le.mpr hle)

/-- Theorem 2 step (v) (`main.tex:853-860`):
`τ(λ · λ') = (τ(λ) ⋄ τ(λ'))^Cup = τ(λ) ·^{GT} τ(λ')`. -/
theorem tau_mul (f g : TropicalGuarded A T) : tau (f * g) = tau f * tau g := by
  ext ⟨s, n⟩
  rw [mem_tau_iff, mul_carrier, mem_unambClosure, mem_wgsProd, TropicalGuarded.mul_apply]
  let idx := Σ y : GuardedString A T, Σ z : GuardedString A T,
    PLift ((guardedPartialSemigroup A T).MulEq y z s)
  have hsup : (⨆ (y : GuardedString A T) (z : GuardedString A T)
      (_ : (guardedPartialSemigroup A T).MulEq y z s), f y * g z) =
      ⨆ p : idx, f p.1 * g p.2.1 := by
    apply le_antisymm
    · refine iSup_le fun y ↦ iSup_le fun z ↦ iSup_le fun hyz ↦ ?_
      exact le_iSup (fun p : idx ↦ f p.1 * g p.2.1) ⟨y, z, ⟨hyz⟩⟩
    · refine iSup_le fun ⟨y, z, ⟨hyz⟩⟩ ↦ ?_
      exact le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le hyz le_rfl))
  rw [hsup, tropicalENat_iSup_eq_ofNat_iff]
  have hprod_iff : ∀ (y z : GuardedString A T) (m : ℕ),
      f y * g z = TropicalENat.ofNat m ↔
        ∃ k l, f y = TropicalENat.ofNat k ∧ g z = TropicalENat.ofNat l ∧ k + l = m := by
    intro y z m
    constructor
    · intro hm
      have hv : (f y).val + (g z).val = (m : ENat) := by
        simpa only [TropicalENat.mul_val, TropicalENat.ofNat_val] using
          congrArg TropicalENat.val hm
      cases hfy : (f y).val with
      | top =>
        rw [hfy, top_add] at hv
        exact absurd hv (ENat.top_ne_natCast m)
      | coe k =>
        cases hgz : (g z).val with
        | top =>
          rw [hgz, add_top] at hv
          exact absurd hv (ENat.top_ne_natCast m)
        | coe l =>
          rw [hfy, hgz] at hv
          have hkl : k + l = m := Nat.cast_injective (by simpa only [Nat.cast_add] using hv)
          exact ⟨k, l, eq_ofNat_of_val hfy, eq_ofNat_of_val hgz, hkl⟩
    · rintro ⟨k, l, hk, hl, rfl⟩
      rw [hk, hl, TropicalENat.ofNat_add]
  constructor
  · rintro ⟨⟨⟨t, u, ⟨htu⟩⟩, htu_eq⟩, hmin⟩
    obtain ⟨k, l, hk, hl, hkl⟩ := (hprod_iff t u n).mp htu_eq
    refine ⟨⟨t, k, u, l, hk, hl, htu, hkl⟩, ?_⟩
    intro m hm
    rcases hm with ⟨t', k', u', l', hk', hl', htu', hkl'⟩
    exact hmin ⟨t', u', ⟨htu'⟩⟩ m ((hprod_iff t' u' m).mpr ⟨k', l', hk', hl', hkl'⟩)
  · rintro ⟨⟨t, k, u, l, hk, hl, htu, hkl⟩, hmin⟩
    refine ⟨⟨⟨t, u, ⟨htu⟩⟩, (hprod_iff t u n).mpr ⟨k, l, hk, hl, hkl⟩⟩, ?_⟩
    intro ⟨t', u', ⟨htu'⟩⟩ m hm
    obtain ⟨k', l', hk', hl', hkl'⟩ := (hprod_iff t' u' m).mp hm
    exact hmin m ⟨t', k', u', l', hk', hl', htu', hkl'⟩

/-- Complete-lattice order on `GT A T` matching `X ≤ Y ↔ X Cup Y = Y` (`main.tex:512`) and
matching `T^G` under `τ`. -/
theorem tau_le_iff (f g : TropicalGuarded A T) :
    f ≤ g ↔ ∀ s m, (s, m) ∈ (tau f).carrier → ∃ n, (s, n) ∈ (tau g).carrier ∧ n ≤ m := by
  constructor
  · intro hfg s m hm
    rw [mem_tau_iff] at hm
    have hle : (g s).val ≤ (m : ENat) := by
      have := hfg s
      rw [TropicalENat.le_iff, hm, TropicalENat.ofNat_val] at this
      exact this
    cases hg : (g s).val with
    | top =>
      rw [hg] at hle
      exact absurd (le_antisymm hle le_top) (ENat.top_ne_natCast m)
    | coe n =>
      rw [hg] at hle
      exact ⟨n, eq_ofNat_of_val hg, Nat.cast_le.mp hle⟩
  · intro h s
    let t : GuardedString A T := s
    change (g t).val ≤ (f t).val
    cases hf : (f t).val with
    | top => exact le_top
    | coe m =>
      obtain ⟨n, hn, hnm⟩ := h t m (eq_ofNat_of_val hf)
      rw [mem_tau_iff] at hn
      rw [hn, TropicalENat.ofNat_val]
      exact Nat.cast_le.mpr hnm

/-- `τ` maps arbitrary suprema in `T^G` to unambiguous indexed unions in `GT`. -/
theorem tau_sSup (S : Set (TropicalGuarded A T)) :
    (tau (sSup S)).carrier = unambClosure (⋃ f ∈ S, (tau f).carrier) := by
  ext ⟨s, n⟩
  rw [mem_tau_iff, mem_unambClosure, Set.mem_iUnion₂]
  have hsSup : (sSup S : TropicalGuarded A T) s = ⨆ f : S, f.1 s := by
    change (⨆ f ∈ S, f s : TropicalENat) = ⨆ f : S, f.1 s
    apply le_antisymm
    · exact iSup₂_le fun f hf ↦ le_iSup (fun g : S ↦ g.1 s) ⟨f, hf⟩
    · exact iSup_le fun g ↦ le_iSup₂_of_le g.1 g.2 le_rfl
  rw [hsSup, tropicalENat_iSup_eq_ofNat_iff]
  constructor
  · rintro ⟨⟨⟨f, hfS⟩, hfn⟩, hmin⟩
    refine ⟨⟨f, hfS, hfn⟩, fun m hm ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp hm with ⟨g, hgS, hgm⟩
    exact hmin ⟨g, hgS⟩ m hgm
  · rintro ⟨⟨f, hfS, hfn⟩, hmin⟩
    refine ⟨⟨⟨f, hfS⟩, hfn⟩, fun ⟨g, hgS⟩ m hgm ↦ ?_⟩
    exact hmin m (Set.mem_iUnion₂.mpr ⟨g, hgS, hgm⟩)

/-! ### Complete lattice, semiring, Kleene algebra, KAT, and KAWT instances on `GT` -/

noncomputable instance : CompleteLattice (GT A T) where
  le X Y := ∀ s m, (s, m) ∈ X.carrier → ∃ n, (s, n) ∈ Y.carrier ∧ n ≤ m
  lt X Y := (∀ s m, (s, m) ∈ X.carrier → ∃ n, (s, n) ∈ Y.carrier ∧ n ≤ m) ∧
    ¬ (∀ s m, (s, m) ∈ Y.carrier → ∃ n, (s, n) ∈ X.carrier ∧ n ≤ m)
  le_refl _ _ m hm := ⟨m, hm, le_rfl⟩
  le_trans _ _ _ hXY hYZ s m hm := by
    obtain ⟨k, hk, hkm⟩ := hXY s m hm
    obtain ⟨n, hn, hnk⟩ := hYZ s k hk
    exact ⟨n, hn, hnk.trans hkm⟩
  le_antisymm X Y hXY hYX := by
    rw [← tau_tauInv X, ← tau_tauInv Y]
    congr 1
    apply le_antisymm
    · rw [tau_le_iff, tau_tauInv, tau_tauInv]; exact hXY
    · rw [tau_le_iff, tau_tauInv, tau_tauInv]; exact hYX
  lt_iff_le_not_ge _ _ := Iff.rfl
  sup X Y := X + Y
  le_sup_left X Y := by
    rw [← tau_tauInv X, ← tau_tauInv Y, ← tau_add, ← tau_le_iff]
    rw [add_eq_sup]; exact le_sup_left
  le_sup_right X Y := by
    rw [← tau_tauInv X, ← tau_tauInv Y, ← tau_add, ← tau_le_iff]
    rw [add_eq_sup]; exact le_sup_right
  sup_le X Y Z hXZ hYZ := by
    rw [← tau_tauInv X, ← tau_tauInv Y, ← tau_tauInv Z, ← tau_add, ← tau_le_iff]
    rw [add_eq_sup]
    exact sup_le ((tau_le_iff _ _).mpr (by simpa only [tau_tauInv] using hXZ))
      ((tau_le_iff _ _).mpr (by simpa only [tau_tauInv] using hYZ))
  inf X Y := tau (tauInv X ⊓ tauInv Y)
  inf_le_left X Y := by
    have := (tau_le_iff (tauInv X ⊓ tauInv Y) (tauInv X)).mp inf_le_left
    simpa only [tau_tauInv] using this
  inf_le_right X Y := by
    have := (tau_le_iff (tauInv X ⊓ tauInv Y) (tauInv Y)).mp inf_le_right
    simpa only [tau_tauInv] using this
  le_inf X Y Z hXY hXZ := by
    rw [← tau_tauInv X, ← tau_le_iff]
    exact le_inf ((tau_le_iff _ _).mpr (by simpa only [tau_tauInv] using hXY))
      ((tau_le_iff _ _).mpr (by simpa only [tau_tauInv] using hXZ))
  sSup S := ⟨unambClosure (⋃ X ∈ S, X.carrier), by exact unambClosure_isUnambiguous _⟩
  sInf S := tau (sInf (tauInv '' S))
  isLUB_sSup S := by
    have hsEq : (⟨unambClosure (⋃ X ∈ S, X.carrier), unambClosure_isUnambiguous _⟩ : GT A T) =
        tau (sSup (tauInv '' S)) := by
      apply GT.ext
      change unambClosure (⋃ X ∈ S, X.carrier) = (tau (sSup (tauInv '' S))).carrier
      rw [tau_sSup]
      refine congrArg unambClosure ?_
      ext p
      simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
      constructor
      · rintro ⟨X, hXS, hp⟩
        exact ⟨tauInv X, ⟨X, hXS, rfl⟩, by rwa [tau_tauInv]⟩
      · rintro ⟨f, ⟨X, hXS, rfl⟩, hp⟩
        rw [tau_tauInv] at hp
        exact ⟨X, hXS, hp⟩
    rw [hsEq]
    constructor
    · intro X hXS
      have hle : tauInv X ≤ sSup (tauInv '' S) := le_sSup ⟨X, hXS, rfl⟩
      have := (tau_le_iff (tauInv X) (sSup (tauInv '' S))).mp hle
      simpa only [tau_tauInv] using this
    · intro U hU
      change ∀ s m, (s, m) ∈ (tau (sSup (tauInv '' S))).carrier →
        ∃ n, (s, n) ∈ U.carrier ∧ n ≤ m
      rw [← tau_tauInv U, ← tau_le_iff]
      refine sSup_le ?_
      rintro _ ⟨X, hXS, rfl⟩
      exact (tau_le_iff _ _).mpr (by simpa only [tau_tauInv] using hU hXS)
  isGLB_sInf S := by
    constructor
    · intro X hXS
      have hle : sInf (tauInv '' S) ≤ tauInv X := sInf_le ⟨X, hXS, rfl⟩
      have := (tau_le_iff (sInf (tauInv '' S)) (tauInv X)).mp hle
      simpa only [tau_tauInv] using this
    · intro L hL
      change ∀ s m, (s, m) ∈ L.carrier →
        ∃ n, (s, n) ∈ (tau (sInf (tauInv '' S))).carrier ∧ n ≤ m
      rw [← tau_tauInv L, ← tau_le_iff]
      refine le_sInf ?_
      rintro _ ⟨X, hXS, rfl⟩
      exact (tau_le_iff _ _).mpr (by simpa only [tau_tauInv] using hL hXS)
  bot := 0
  top := ⟨{p | p.2 = 0}, by intro _ _ _ hm hn; exact hm.trans hn.symm⟩
  le_top X s m _ := ⟨0, rfl, Nat.zero_le m⟩
  bot_le _ _ _ hm := absurd hm (Set.notMem_empty _)

theorem le_iff {X Y : GT A T} :
    X ≤ Y ↔ ∀ s m, (s, m) ∈ X.carrier → ∃ n, (s, n) ∈ Y.carrier ∧ n ≤ m := by
  rfl

theorem sSup_carrier (S : Set (GT A T)) :
    (sSup S).carrier = unambClosure (⋃ X ∈ S, X.carrier) := by rfl

theorem iSup_carrier {ι : Sort*} (F : ι → GT A T) :
    (⨆ i, F i).carrier = unambBigUnion (fun i ↦ (F i).carrier) := by
  change (sSup (Set.range F)).carrier = unambClosure (⋃ i, (F i).carrier)
  rw [sSup_carrier]
  refine congrArg unambClosure ?_
  ext p
  simp

noncomputable instance : Semiring (GT A T) where
  add_assoc X Y Z := by
    rw [← tau_tauInv X, ← tau_tauInv Y, ← tau_tauInv Z,
      ← tau_add, ← tau_add, ← tau_add, ← tau_add, add_assoc]
  zero_add X := by rw [← tau_tauInv X, ← tau_zero, ← tau_add, zero_add]
  add_zero X := by rw [← tau_tauInv X, ← tau_zero, ← tau_add, add_zero]
  add_comm X Y := by rw [← tau_tauInv X, ← tau_tauInv Y, ← tau_add, ← tau_add, add_comm]
  nsmul := nsmulRec
  mul_assoc X Y Z := by
    rw [← tau_tauInv X, ← tau_tauInv Y, ← tau_tauInv Z,
      ← tau_mul, ← tau_mul, ← tau_mul, ← tau_mul, mul_assoc]
  one_mul X := by rw [← tau_tauInv X, ← tau_one, ← tau_mul, one_mul]
  mul_one X := by rw [← tau_tauInv X, ← tau_one, ← tau_mul, mul_one]
  left_distrib X Y Z := by
    rw [← tau_tauInv X, ← tau_tauInv Y, ← tau_tauInv Z,
      ← tau_add, ← tau_mul, ← tau_mul, ← tau_mul, ← tau_add, left_distrib]
  right_distrib X Y Z := by
    rw [← tau_tauInv X, ← tau_tauInv Y, ← tau_tauInv Z,
      ← tau_add, ← tau_mul, ← tau_mul, ← tau_mul, ← tau_add, right_distrib]
  zero_mul X := by rw [← tau_tauInv X, ← tau_zero, ← tau_mul, zero_mul]
  mul_zero X := by rw [← tau_tauInv X, ← tau_zero, ← tau_mul, mul_zero]

theorem tau_pow (f : TropicalGuarded A T) (n : ℕ) : tau (f ^ n) = (tau f) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, tau_one]
  | succ n ih => rw [pow_succ, pow_succ, tau_mul, ih]

theorem tau_iSup {ι : Sort*} (F : ι → TropicalGuarded A T) :
    tau (⨆ i, F i) = ⨆ i, tau (F i) := by
  apply GT.ext
  change (tau (sSup (Set.range F))).carrier = (⨆ i, tau (F i)).carrier
  rw [tau_sSup, iSup_carrier, unambBigUnion]
  refine congrArg unambClosure ?_
  ext p
  simp

noncomputable instance : CompleteIdemSemiring (GT A T) where
  add_eq_sup _ _ := rfl
  mul_sSup_distrib X S := by
    have hS : sSup S = tau (sSup (tauInv '' S)) := by
      apply GT.ext
      rw [sSup_carrier, tau_sSup]
      refine congrArg unambClosure ?_
      ext p
      simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
      constructor
      · rintro ⟨Y, hYS, hp⟩; exact ⟨tauInv Y, ⟨Y, hYS, rfl⟩, by rwa [tau_tauInv]⟩
      · rintro ⟨f, ⟨Y, hYS, rfl⟩, hp⟩; rw [tau_tauInv] at hp; exact ⟨Y, hYS, hp⟩
    rw [← tau_tauInv X, hS, ← tau_mul, IsQuantale.mul_sSup_distrib, tau_iSup]
    apply le_antisymm
    · refine iSup_le fun f ↦ ?_
      rw [tau_iSup]
      refine iSup_le fun ⟨Y, hYS, hfY⟩ ↦ ?_
      subst hfY
      rw [tau_mul, tau_tauInv, tau_tauInv]
      exact le_iSup₂_of_le Y hYS le_rfl
    · refine iSup_le fun Y ↦ iSup_le fun hYS ↦ ?_
      refine le_iSup_of_le (tauInv Y) ?_
      rw [tau_iSup]
      refine le_iSup_of_le ⟨Y, hYS, rfl⟩ ?_
      rw [tau_mul, tau_tauInv, tau_tauInv]
  sSup_mul_distrib S Y := by
    have hS : sSup S = tau (sSup (tauInv '' S)) := by
      apply GT.ext
      rw [sSup_carrier, tau_sSup]
      refine congrArg unambClosure ?_
      ext p
      simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
      constructor
      · rintro ⟨X, hXS, hp⟩; exact ⟨tauInv X, ⟨X, hXS, rfl⟩, by rwa [tau_tauInv]⟩
      · rintro ⟨f, ⟨X, hXS, rfl⟩, hp⟩; rw [tau_tauInv] at hp; exact ⟨X, hXS, hp⟩
    rw [← tau_tauInv Y, hS, ← tau_mul, IsQuantale.sSup_mul_distrib, tau_iSup]
    apply le_antisymm
    · refine iSup_le fun f ↦ ?_
      rw [tau_iSup]
      refine iSup_le fun ⟨X, hXS, hfX⟩ ↦ ?_
      subst hfX
      rw [tau_mul, tau_tauInv, tau_tauInv]
      exact le_iSup₂_of_le X hXS le_rfl
    · refine iSup_le fun X ↦ iSup_le fun hXS ↦ ?_
      refine le_iSup_of_le (tauInv X) ?_
      rw [tau_iSup]
      refine le_iSup_of_le ⟨X, hXS, rfl⟩ ?_
      rw [tau_mul, tau_tauInv, tau_tauInv]

/-- Definition 10 (`main.tex:530`): Kleene star `X∗ = Bigcup_{n ≥ 0} X^n`. -/
noncomputable instance : KStar (GT A T) :=
  ⟨fun X ↦ ⟨unambBigUnion (fun n : ℕ ↦ (X ^ n).carrier), by exact unambClosure_isUnambiguous _⟩⟩

theorem kstar_eq_iSup_pow (X : GT A T) : X∗ = ⨆ n : ℕ, X ^ n := by
  apply GT.ext
  exact (iSup_carrier (fun n : ℕ ↦ X ^ n)).symm

/-- Theorem 2 step (vii) (`main.tex:868-875`): `τ(λ∗) = (τ(λ))∗`. -/
theorem tau_kstar (f : TropicalGuarded A T) : tau f∗ = (tau f)∗ := by
  rw [kstar_eq_iSup_pow]
  change tau (⨆ n : ℕ, f ^ n) = ⨆ n : ℕ, (tau f) ^ n
  rw [tau_iSup]
  simp_rw [tau_pow]

noncomputable instance : StarContinuousKleeneAlgebra (GT A T) :=
  starContinuousKleeneAlgebraOfComplete (GT A T) kstar_eq_iSup_pow

/-- Theorem 2 step (i) (`main.tex:843`): `λ ∈ B^{T^G}` iff `τ(λ)` is a crisp set of weighted
atoms. -/
theorem tau_mem_tests_iff (f : TropicalGuarded A T) :
    f ∈ KleeneAlgebraWithTests.tests ↔
      (∀ p ∈ (tau f).carrier, IsWeightedAtom p) ∧ IsCrisp (tau f).carrier := by
  rw [PartialSemigroupFun.mem_tests_iff_literal]
  constructor
  · rintro ⟨h01, hI⟩
    refine ⟨fun ⟨s, n⟩ hsn ↦ ?_, fun s n hsn ↦ ?_⟩
    · rw [mem_tau_iff] at hsn
      rcases h01 s with h0 | h1
      · exact absurd (h0.symm.trans hsn) (TropicalENat.ofNat_ne_zero n).symm
      · exact hI s h1
    · rw [mem_tau_iff] at hsn
      rcases h01 s with h0 | h1
      · exact absurd (h0.symm.trans hsn) (TropicalENat.ofNat_ne_zero n).symm
      · exact (TropicalENat.ofNat_inj.mp (TropicalENat.ofNat_zero.trans (h1.symm.trans hsn))).symm
  · rintro ⟨hAtom, hCrisp⟩
    refine ⟨fun s ↦ ?_, fun s hs1 ↦ ?_⟩
    · cases h : (f s).val with
      | top => exact Or.inl (eq_zero_of_val h)
      | coe n =>
        have hfn : f s = TropicalENat.ofNat n := eq_ofNat_of_val h
        have hn0 : n = 0 := hCrisp s n hfn
        exact Or.inr (hfn.trans (hn0 ▸ TropicalENat.ofNat_zero))
    · exact hAtom (s, 0) (hs1.trans TropicalENat.ofNat_zero.symm)

/-- Definition 10 (`main.tex:527, 531`): `GT` is a `*`-continuous KAT whose tests `B^{GT}` are
the crisp sets of weighted atoms with complementation on `1_A`. -/
noncomputable instance : StarContinuousKAT (GT A T) where
  tests :=
    { carrier := {X | (∀ p ∈ X.carrier, IsWeightedAtom p) ∧ IsCrisp X.carrier}
      zero_mem' := by
        exact ⟨fun _ hp ↦ absurd hp (Set.notMem_empty _),
          fun _ _ hp ↦ absurd hp (Set.notMem_empty _)⟩
      one_mem' := by
        exact ⟨fun _ hp ↦ hp.1, fun _ _ hp ↦ hp.2⟩
      add_mem' {X Y} hX hY := by
        change (∀ p ∈ (X + Y).carrier, IsWeightedAtom p) ∧ IsCrisp (X + Y).carrier
        rw [← tau_tauInv X, ← tau_tauInv Y, ← tau_add, ← tau_mem_tests_iff]
        exact KleeneAlgebraWithTests.tests.add_mem
          ((tau_mem_tests_iff _).mpr (by rw [tau_tauInv]; exact hX))
          ((tau_mem_tests_iff _).mpr (by rw [tau_tauInv]; exact hY))
      mul_mem' {X Y} hX hY := by
        change (∀ p ∈ (X * Y).carrier, IsWeightedAtom p) ∧ IsCrisp (X * Y).carrier
        rw [← tau_tauInv X, ← tau_tauInv Y, ← tau_mul, ← tau_mem_tests_iff]
        exact KleeneAlgebraWithTests.tests.mul_mem
          ((tau_mem_tests_iff _).mpr (by rw [tau_tauInv]; exact hX))
          ((tau_mem_tests_iff _).mpr (by rw [tau_tauInv]; exact hY))
      compl X :=
        ⟨⟨{p | p.1.IsAtom ∧ p.2 = 0 ∧ p ∉ X.1.carrier},
          by intro _ _ _ hm hn; exact hm.2.1.trans hn.2.1.symm⟩,
         by exact ⟨fun _ hp ↦ hp.1, fun _ _ hp ↦ hp.2.1⟩⟩
      le_one' {X} hX := by
        intro s m hsm
        exact ⟨0, ⟨hX.1 (s, m) hsm, rfl⟩, Nat.zero_le m⟩
      mul_comm' {X Y} hX hY := by
        rw [← tau_tauInv X, ← tau_tauInv Y, ← tau_mul, ← tau_mul]
        congr 1
        exact KleeneAlgebraWithTests.tests.mul_comm
          ((tau_mem_tests_iff _).mpr (by rw [tau_tauInv]; exact hX))
          ((tau_mem_tests_iff _).mpr (by rw [tau_tauInv]; exact hY))
      mul_compl' X := by
        ext ⟨s, n⟩
        rw [mul_carrier, mem_unambClosure, mem_wgsProd, zero_carrier, Set.mem_empty_iff_false,
          iff_false]
        rintro ⟨⟨t, k, u, l, htk, ⟨huI, hl0, hunot⟩, ⟨htu, _⟩, _⟩, _⟩
        have htI : t.IsAtom := X.2.1 (t, k) htk
        have hk0 : k = 0 := X.2.2 t k htk
        have heq := (guardedPartialSemigroup A T).eq_of_id_D htI huI htu
        subst heq hk0 hl0
        exact hunot htk
      add_compl' X := by
        ext ⟨s, n⟩
        rw [add_carrier, unambUnion, mem_unambClosure, Set.mem_union, one_carrier]
        constructor
        · rintro ⟨hmem, _⟩
          rcases hmem with hX | ⟨hsI, hn0, _⟩
          · exact ⟨X.2.1 (s, n) hX, X.2.2 s n hX⟩
          · exact ⟨hsI, hn0⟩
        · rintro ⟨hsI, rfl⟩
          refine ⟨?_, fun _ _ ↦ Nat.zero_le _⟩
          by_cases hX : (s, 0) ∈ X.1.carrier
          · exact Or.inl hX
          · exact Or.inr ⟨hsI, rfl, hX⟩ }

theorem mem_tests_iff (X : GT A T) :
    X ∈ KleeneAlgebraWithTests.tests ↔
      (∀ p ∈ X.carrier, IsWeightedAtom p) ∧ IsCrisp X.carrier := by
  rfl

theorem compl_mem_iff (X : KleeneAlgebraWithTests.tests (K := GT A T))
    (s : GuardedString A T) (n : ℕ) :
    (s, n) ∈ (KleeneAlgebraWithTests.tests.compl X : GT A T).carrier ↔
      s.IsAtom ∧ n = 0 ∧ (s, n) ∉ X.1.carrier := by
  rfl

/-- Theorem 2 step (viii) (`main.tex:877-878`): `τ` preserves test complementation. -/
theorem tau_compl (f : KleeneAlgebraWithTests.tests (K := TropicalGuarded A T)) :
    tau (KleeneAlgebraWithTests.tests.compl f : TropicalGuarded A T) =
      (KleeneAlgebraWithTests.tests.compl
        ⟨tau f.1, (mem_tests_iff _).mpr ((tau_mem_tests_iff f.1).mp f.2)⟩ : GT A T) := by
  ext ⟨s, n⟩
  rw [mem_tau_iff]
  change (KleeneAlgebraWithTests.tests.compl f : TropicalGuarded A T) s = TropicalENat.ofNat n ↔
    s.IsAtom ∧ n = 0 ∧ (s, n) ∉ (tau f.1).carrier
  rw [TropicalGuarded.compl_apply, mem_tau_iff]
  split_ifs with h
  · constructor
    · intro heq
      have hn0 : n = 0 := (TropicalENat.ofNat_inj.mp (TropicalENat.ofNat_zero.trans heq)).symm
      exact ⟨h.1, hn0, by subst hn0; exact fun hc ↦ h.2 (hc.trans TropicalENat.ofNat_zero)⟩
    · rintro ⟨_, rfl, _⟩
      exact TropicalENat.ofNat_zero.symm
  · constructor
    · intro heq
      exact absurd heq.symm (TropicalENat.ofNat_ne_zero n)
    · rintro ⟨hsI, rfl, hnot⟩
      exact absurd ⟨hsI, fun hc ↦ hnot (hc.trans TropicalENat.ofNat_zero.symm)⟩ h

/-- Theorem 2 step (ii) (`main.tex:528, 845`): `λ ∈ S^{T^G}` iff `τ(λ)` is a set of weighted atoms
that is either empty (corresponding to `λ = 0 = ∞`) or both uniform and universal
(corresponding to `λ|_I ≡ k ∈ ℕ`). -/
theorem tau_mem_weights_iff_spec (f : TropicalGuarded A T) :
    f ∈ KAWT.weights ↔
      (∀ p ∈ (tau f).carrier, IsWeightedAtom p) ∧
        ((tau f).carrier = ∅ ∨ (IsUniform (tau f).carrier ∧ IsUniversal (tau f).carrier)) := by
  rw [PartialSemigroupFun.mem_weights_iff]
  constructor
  · rintro ⟨hzero, hconst⟩
    refine ⟨fun ⟨s, n⟩ hsn ↦ ?_, ?_⟩
    · by_contra hnot
      have hz := hzero s hnot
      rw [mem_tau_iff, hz] at hsn
      exact TropicalENat.ofNat_ne_zero n hsn.symm
    · let a₀ : Atom A := fun _ ↦ false
      have ha₀ : (GuardedString.ofAtom a₀ : (guardedPartialSemigroup A T).Carrier) ∈
          (guardedPartialSemigroup A T).I :=
        (GuardedString.isAtom_iff _).mpr ⟨a₀, rfl⟩
      cases hval : (f (GuardedString.ofAtom a₀)).val with
      | top =>
        left
        ext ⟨s, n⟩
        rw [mem_tau_iff, Set.mem_empty_iff_false, iff_false]
        intro hsn
        by_cases hs : s.IsAtom
        · have hsI : (s : (guardedPartialSemigroup A T).Carrier) ∈
              (guardedPartialSemigroup A T).I := hs
          have heq := hconst s hsI (GuardedString.ofAtom a₀) ha₀
          rw [heq, eq_zero_of_val hval] at hsn
          exact TropicalENat.ofNat_ne_zero n hsn.symm
        · have hz := hzero s hs
          rw [hz] at hsn
          exact TropicalENat.ofNat_ne_zero n hsn.symm
      | coe k =>
        right
        have hfk : f (GuardedString.ofAtom a₀) = TropicalENat.ofNat k := eq_ofNat_of_val hval
        refine ⟨fun s m t n hsm htn ↦ ?_, fun a ↦ ?_⟩
        · have hsI : s.IsAtom := by
            by_contra hnot
            rw [mem_tau_iff, hzero s hnot] at hsm
            exact TropicalENat.ofNat_ne_zero m hsm.symm
          have htI : t.IsAtom := by
            by_contra hnot
            rw [mem_tau_iff, hzero t hnot] at htn
            exact TropicalENat.ofNat_ne_zero n htn.symm
          have heq := hconst s hsI t htI
          exact TropicalENat.ofNat_inj.mp (hsm.symm.trans (heq.trans htn))
        · have haI : (GuardedString.ofAtom a : (guardedPartialSemigroup A T).Carrier) ∈
              (guardedPartialSemigroup A T).I :=
            (GuardedString.isAtom_iff _).mpr ⟨a, rfl⟩
          exact ⟨k, (hconst _ haI _ ha₀).trans hfk⟩
  · rintro ⟨hAtom, hempty | ⟨hUnif, hUniv⟩⟩
    · refine ⟨fun s _ ↦ ?_, fun s _ t _ ↦ ?_⟩
      · cases h : (f s).val with
        | top => exact eq_zero_of_val h
        | coe n =>
          have hmem : (s, n) ∈ (tau f).carrier := eq_ofNat_of_val h
          rw [hempty] at hmem
          exact absurd hmem (Set.notMem_empty _)
      · have hfs : f s = 0 := by
          cases h : (f s).val with
          | top => exact eq_zero_of_val h
          | coe n =>
            have hmem : (s, n) ∈ (tau f).carrier := eq_ofNat_of_val h
            rw [hempty] at hmem
            exact absurd hmem (Set.notMem_empty _)
        have hft : f t = 0 := by
          cases h : (f t).val with
          | top => exact eq_zero_of_val h
          | coe n =>
            have hmem : (t, n) ∈ (tau f).carrier := eq_ofNat_of_val h
            rw [hempty] at hmem
            exact absurd hmem (Set.notMem_empty _)
        exact hfs.trans hft.symm
    · refine ⟨fun s hs ↦ ?_, fun s hs t ht ↦ ?_⟩
      · cases h : (f s).val with
        | top => exact eq_zero_of_val h
        | coe n =>
          exact absurd (hAtom (s, n) (eq_ofNat_of_val h)) hs
      · obtain ⟨a, ha⟩ := (GuardedString.isAtom_iff s).mp hs
        obtain ⟨b, hb⟩ := (GuardedString.isAtom_iff t).mp ht
        obtain ⟨m, hm⟩ := hUniv a
        obtain ⟨n, hn⟩ := hUniv b
        have hmn : m = n := hUnif _ m _ n hm hn
        rw [mem_tau_iff] at hm hn
        rw [ha, hb]
        exact hm.trans (hmn ▸ hn.symm)

/-- Definition 10 (`main.tex:528`): `GT` is a `*`-continuous KAWT whose weight subsemiring
`S^{GT}` consists of all sets of weighted atoms that are empty or both uniform and universal. -/
noncomputable instance : StarContinuousKAWT (GT A T) where
  weights :=
    { carrier := {X | (∀ p ∈ X.carrier, IsWeightedAtom p) ∧
        (X.carrier = ∅ ∨ (IsUniform X.carrier ∧ IsUniversal X.carrier))}
      zero_mem' := by exact ⟨fun _ hp ↦ absurd hp (Set.notMem_empty _), Or.inl rfl⟩
      one_mem' := by
        exact ⟨fun _ hp ↦ hp.1,
          Or.inr ⟨fun _ _ _ _ hm hn ↦ hm.2.trans hn.2.symm,
            fun a ↦ ⟨0, ⟨(GuardedString.isAtom_iff _).mpr ⟨a, rfl⟩, rfl⟩⟩⟩⟩
      add_mem' {X Y} hX hY := by
        change (∀ p ∈ (X + Y).carrier, IsWeightedAtom p) ∧
          ((X + Y).carrier = ∅ ∨ (IsUniform (X + Y).carrier ∧ IsUniversal (X + Y).carrier))
        rw [← tau_tauInv X, ← tau_tauInv Y, ← tau_add, ← tau_mem_weights_iff_spec]
        exact KAWT.weights.add_mem
          ((tau_mem_weights_iff_spec _).mpr (by rw [tau_tauInv]; exact hX))
          ((tau_mem_weights_iff_spec _).mpr (by rw [tau_tauInv]; exact hY))
      mul_mem' {X Y} hX hY := by
        change (∀ p ∈ (X * Y).carrier, IsWeightedAtom p) ∧
          ((X * Y).carrier = ∅ ∨ (IsUniform (X * Y).carrier ∧ IsUniversal (X * Y).carrier))
        rw [← tau_tauInv X, ← tau_tauInv Y, ← tau_mul, ← tau_mem_weights_iff_spec]
        exact KAWT.weights.mul_mem
          ((tau_mem_weights_iff_spec _).mpr (by rw [tau_tauInv]; exact hX))
          ((tau_mem_weights_iff_spec _).mpr (by rw [tau_tauInv]; exact hY)) }

theorem mem_weights_iff (X : GT A T) :
    X ∈ KAWT.weights ↔
      (∀ p ∈ X.carrier, IsWeightedAtom p) ∧
        (X.carrier = ∅ ∨ (IsUniform X.carrier ∧ IsUniversal X.carrier)) := by
  rfl

/-- `GT.ofAtomSet S` belongs to `KleeneAlgebraWithTests.tests`. -/
theorem ofAtomSet_mem_tests (S : Set (Atom A)) :
    ofAtomSet (T := T) S ∈ KleeneAlgebraWithTests.tests := by
  rw [mem_tests_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, _, rfl⟩
    exact (GuardedString.isAtom_iff _).mpr ⟨a, rfl⟩
  · rintro _ _ ⟨_, _, h⟩
    exact congrArg Prod.snd h

/-- `GT.ofWeightNat k` belongs to `KAWT.weights`. -/
theorem ofWeightNat_mem_weights (k : ℕ) :
    ofWeightNat (A := A) (T := T) k ∈ KAWT.weights := by
  rw [mem_weights_iff]
  exact ⟨fun _ hp ↦ hp.1,
    Or.inr ⟨fun _ _ _ _ hm hn ↦ hm.2.trans hn.2.symm,
      fun a ↦ ⟨k, ⟨(GuardedString.isAtom_iff _).mpr ⟨a, rfl⟩, rfl⟩⟩⟩⟩

/-- `1` is the top element of the weight subsemiring `S^{GT}` (`main.tex:578`). -/
theorem weights_le_one {X : GT A T} (hX : X ∈ KAWT.weights) : X ≤ 1 := by
  rw [mem_weights_iff] at hX
  rw [le_iff]
  intro s m hsm
  exact ⟨0, ⟨hX.1 (s, m) hsm, rfl⟩, Nat.zero_le m⟩

end GT

/-! ### Theorem 2: `T^G ≅ GT` (`main.tex:536-538, 832-880`) -/

/-- **Theorem 2** (`main.tex:536-538, 832-880`): for any Boolean variables `A` and program
variables `T`, the tropical guarded-string KAWT `T^G` is isomorphic to the language-theoretic
KAWT `GT` of unambiguous sets of weighted guarded strings. -/
noncomputable def tg_equiv_gt (A : Type u) (T : Type v) :
    KAWTEquiv (TropicalGuarded A T) (GT A T) where
  toFun := GT.tau
  invFun := GT.tauInv
  left_inv := GT.tauInv_tau
  right_inv := GT.tau_tauInv
  map_mul' := GT.tau_mul
  map_add' := GT.tau_add
  map_kstar' := GT.tau_kstar
  mem_tests_iff' f := (GT.tau_mem_tests_iff f).trans (GT.mem_tests_iff _).symm
  map_compl' := GT.tau_compl
  mem_weights_iff' f := (GT.tau_mem_weights_iff_spec f).trans (GT.mem_weights_iff _).symm

/-! ### Formalization-note witnesses for `S^{GT}` (`main.tex:528, 845`) -/

/-- Formalization note witness for Definition 10 (`main.tex:528`): the additive identity
`0^{GT} = ∅` is not universal on `1_A` (since `Atom A` is always nonempty), so defining `S^{GT}`
literally as "uniform universal sets of weighted atoms" excludes `0^{GT}`. -/
theorem gt_literal_universal_weights_not_mem_zero (A : Type u) (T : Type v) :
    ¬ IsUniversal (0 : GT A T).carrier := by
  intro h
  obtain ⟨n, hn⟩ := h (fun _ ↦ false)
  exact Set.notMem_empty _ hn

/-- Formalization note witness for Appendix Theorem 2(ii) (`main.tex:845`): whenever `A` is
nonempty, there exists a nonempty non-universal uniform set of weighted atoms (namely a singleton
`{a(0)}`), which is NOT in the image `τ(S^{T^G}) = KAWT.weights` because `τ⁻¹` of it is not
constant on `1_A`. -/
theorem gt_literal_uniform_weights_too_large (A : Type u) (T : Type v) [Nonempty A] :
    ∃ X : GT A T, (∀ p ∈ X.carrier, IsWeightedAtom p) ∧ IsUniform X.carrier ∧
      X ∉ KAWT.weights := by
  let aT : Atom A := fun _ ↦ true
  let aF : Atom A := fun _ ↦ false
  let X : GT A T := GT.ofAtomSet {aT}
  refine ⟨X, ?_, ?_, ?_⟩
  · rintro _ ⟨a, _, rfl⟩
    exact (GuardedString.isAtom_iff _).mpr ⟨a, rfl⟩
  · rintro _ _ _ _ ⟨_, _, hm⟩ ⟨_, _, hn⟩
    exact (congrArg Prod.snd hm).trans (congrArg Prod.snd hn).symm
  · intro hmem
    rw [GT.mem_weights_iff] at hmem
    rcases hmem.2 with hempty | ⟨_, hUniv⟩
    · have hmem' : (GuardedString.ofAtom aT, 0) ∈ X.carrier := ⟨aT, rfl, rfl⟩
      rw [hempty] at hmem'
      exact Set.notMem_empty _ hmem'
    · obtain ⟨n, ⟨a, ha, heq⟩⟩ := hUniv aF
      have ha_eq : a = aT := ha
      have hhead : aF = a := by
        have := congrArg (fun p : WeightedGS A T ↦ p.1.head) heq
        simpa only [GuardedString.ofAtom_head] using this
      obtain ⟨x⟩ := ‹Nonempty A›
      have hfalse_true : false = true := congrFun (hhead.trans ha_eq) x
      exact Bool.noConfusion hfalse_true

/-! ### Definition 11: Canonical valuations in `GT` (`main.tex:540-546`) -/

/-- **Definition 11** (`main.tex:540-546`): a valuation `v` in `GT A T` is *canonical* iff
- for every `p : T`, `v(p) = {A p B (0) | A, B ∈ 1_A}`;
- for every `b : A`, `v(b) = {A (0) | A b = true}` (i.e. `¬b` does not occur in `A`). -/
def IsCanonicalValuation {A : Type u} {T : Type v} {F : Type*}
    (v : Valuation T A F (GT A T)) : Prop :=
  (∀ p : T, v.valProg p = GT.ofProgAtom p) ∧
  (∀ b : A, (v.valBool b : GT A T) = GT.ofAtomSet {a : Atom A | a b = true})

/-- Construct the canonical valuation in `GT A T` determined by an assignment of weights
`w : F → KAWT.weights` (Definition 11, `main.tex:540-546`). -/
def canonicalValuation {A : Type u} {T : Type v} {F : Type*}
    (w : F → KAWT.weights (K := GT A T)) : Valuation T A F (GT A T) where
  valProg p := GT.ofProgAtom p
  valBool b := ⟨GT.ofAtomSet {a : Atom A | a b = true}, GT.ofAtomSet_mem_tests _⟩
  valWeight := w

/-- `canonicalValuation w` satisfies `IsCanonicalValuation`. -/
theorem canonicalValuation_isCanonical {A : Type u} {T : Type v} {F : Type*}
    (w : F → KAWT.weights (K := GT A T)) :
    IsCanonicalValuation (canonicalValuation w) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp]
theorem canonicalValuation_valProg {A : Type u} {T : Type v} {F : Type*}
    (w : F → KAWT.weights (K := GT A T)) (p : T) :
    (canonicalValuation w).valProg p = GT.ofProgAtom p := by rfl

@[simp]
theorem canonicalValuation_valBool {A : Type u} {T : Type v} {F : Type*}
    (w : F → KAWT.weights (K := GT A T)) (b : A) :
    ((canonicalValuation w).valBool b : GT A T) = GT.ofAtomSet {a : Atom A | a b = true} := by rfl

@[simp]
theorem canonicalValuation_valWeight {A : Type u} {T : Type v} {F : Type*}
    (w : F → KAWT.weights (K := GT A T)) (f : F) :
    ((canonicalValuation w).valWeight f : GT A T) = (w f : GT A T) := by rfl

end Papers.arxiv_2303_00322
