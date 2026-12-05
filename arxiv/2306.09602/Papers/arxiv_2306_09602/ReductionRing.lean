module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Kapur, Paliath Narendran, "Existence
   and Construction of a Gr\"obner Basis for a Polynomial Ideal", arXiv:2306.09602,
   https://arxiv.org/abs/2306.09602v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Finset.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Int.Basic

/-!
# Reduction Systems and Gröbner Bases over Commutative Rings

Formalizes Section 2 ("Assumptions about the Underlying Ring $R$") of Kapur and Narendran
(`arXiv:2306.09602`):

- `ReductionSystem R`: axiomatic well-founded reduction relation `redFinset S a c` ($a \to c$
  using a nonempty finite subset $S = \{b_1, \dots, b_k\}$) satisfying conditions (i)–(iii) of
  Section 2, together with single-element reduction `redOne`, set-indexed reduction `redSet`,
  reflexive-transitive closure `RedStar`, and normal forms `IsNormalForm`.
- `ReductionSystem.IsWeakGroebnerBasis`, `ReductionSystem.IsStrongGroebnerBasis`,
  `ReductionSystem.IsReducedStrongGroebnerBasis`, and
  `ReductionSystem.IsCanonicalStrongGroebnerBasis`: weak, strong, reduced, and canonical Gröbner
  bases of an ideal over $R$.
- `WeakGroebnerOracle` and `StrongGroebnerOracle`: the `Gröbner` basis computation function on
  finite subsets of $R$ satisfying $(\mathrm{Gr\ddot{o}bner}(B)) = (B)$, together with concrete
  instantiations over fields, `ℤ`, and univariate polynomial rings `Polynomial k`.

## Main declarations

- `Papers.arxiv_2306_09602.ReductionSystem`: reduction relation on a commutative ring `R`.
- `Papers.arxiv_2306_09602.ReductionSystem.IsWeakGroebnerBasis`,
  `Papers.arxiv_2306_09602.ReductionSystem.IsStrongGroebnerBasis`,
  `Papers.arxiv_2306_09602.ReductionSystem.IsReducedStrongGroebnerBasis`,
  `Papers.arxiv_2306_09602.ReductionSystem.IsCanonicalStrongGroebnerBasis`: Gröbner basis
  predicates over `R`.
- `Papers.arxiv_2306_09602.WeakGroebnerOracle`,
  `Papers.arxiv_2306_09602.StrongGroebnerOracle`: Gröbner basis operators on `Finset R`.
- `Papers.arxiv_2306_09602.divisibilityReductionSystem`,
  `Papers.arxiv_2306_09602.fieldReductionSystem`,
  `Papers.arxiv_2306_09602.intEuclideanReductionSystem`,
  `Papers.arxiv_2306_09602.polyEuclideanReductionSystem`: concrete reduction systems.
- `Papers.arxiv_2306_09602.fieldStrongGroebnerOracle`,
  `Papers.arxiv_2306_09602.intWeakGroebnerOracle`,
  `Papers.arxiv_2306_09602.polyStrongGroebnerOracle`: concrete Gröbner oracles.
- `Papers.arxiv_2306_09602.existsUnique_canonical_strongGroebnerBasis_field`,
  `Papers.arxiv_2306_09602.existsUnique_canonical_strongGroebnerBasis_poly`: unique canonical
  strong Gröbner bases over fields and univariate polynomial rings.

## Source correspondence

Corresponds to Section 2 of `main.tex` (lines 79–105).
-/

@[expose] public section

namespace Papers.arxiv_2306_09602

/-- An axiomatic well-founded reduction relation on a commutative ring `R`, formalizing Section 2
(conditions (i)–(iii)) of Kapur and Narendran (`arXiv:2306.09602`). `(S, a, c) ∈ redRel` (also
written `sys.redFinset S a c`) means that `a` reduces in one step to `c` using the finite set
`S`. -/
@[ext]
structure ReductionSystem (R : Type*) [CommRing R] where
  /-- One-step reduction triples `(S, a, c)` encoding `a → c` using a finite set `S : Finset R`. -/
  redRel : Set (Finset R × R × R)
  /-- Condition (ii), support nonemptiness: any reduction uses at least one element (`k ≥ 1`). -/
  nonempty_of_redRel : ∀ {S : Finset R} {a c : R}, (S, a, c) ∈ redRel → S.Nonempty
  /-- Condition (ii), ideal membership: if `a → c` using `S`, then `a - c ∈ (S)`. -/
  sub_mem_span_of_redRel :
    ∀ {S : Finset R} {a c : R}, (S, a, c) ∈ redRel → a - c ∈ Ideal.span (S : Set R)
  /-- Condition (i): a non-zero element `a` reduces to `0` by `b ∈ S` when `b ∣ a`. -/
  redRel_zero_of_dvd :
    ∀ {S : Finset R} {a b : R}, a ≠ 0 → b ∈ S → b ∣ a → (S, a, 0) ∈ redRel
  /-- Enlarging the reducer set preserves one-step reduction. -/
  redRel_mono :
    ∀ {S₁ S₂ : Finset R} {a c : R}, S₁ ⊆ S₂ → (S₁, a, c) ∈ redRel → (S₂, a, c) ∈ redRel
  /-- `0` is in normal form and cannot be reduced further. -/
  not_redRel_zero : ∀ (S : Finset R) (c : R), (S, 0, c) ∉ redRel
  /-- Well-foundedness of the reduction relation on `R`. -/
  wf_red : WellFounded (fun c a : R ↦ ∃ S : Finset R, (S, a, c) ∈ redRel)
  /-- Condition (iii): transitivity of reducers. If `a` reduces using `S` and every non-zero
  element of `S` is reducible using `T`, then `a` is reducible using `T`. -/
  red_trans :
    ∀ {S T : Finset R} {a d : R},
      (S, a, d) ∈ redRel → (∀ b ∈ S, b ≠ 0 → ∃ d', (T, b, d') ∈ redRel) →
        ∃ d'', (T, a, d'') ∈ redRel

namespace ReductionSystem

section Basic

variable {R : Type*} [CommRing R] (sys : ReductionSystem R)

/-- One-step reduction `a → c` using a finite set `S : Finset R`. -/
abbrev redFinset (S : Finset R) (a c : R) : Prop :=
  (S, a, c) ∈ sys.redRel

/-- Unfolding lemma for `ReductionSystem.redFinset`. -/
lemma redFinset_def (S : Finset R) (a c : R) :
    sys.redFinset S a c = ((S, a, c) ∈ sys.redRel) := rfl

/-- Characterization of `ReductionSystem.redFinset`. -/
@[simp, grind =]
lemma redFinset_iff {S : Finset R} {a c : R} :
    sys.redFinset S a c ↔ (S, a, c) ∈ sys.redRel := Iff.rfl

/-- Condition (ii), support nonemptiness: any reduction uses at least one element (`k ≥ 1`). -/
lemma nonempty_of_redFinset {S : Finset R} {a c : R} (h : sys.redFinset S a c) : S.Nonempty :=
  sys.nonempty_of_redRel h

/-- Condition (ii), ideal membership: if `a → c` using `S`, then `a - c ∈ (S)`. -/
lemma sub_mem_span_of_redFinset {S : Finset R} {a c : R} (h : sys.redFinset S a c) :
    a - c ∈ Ideal.span (S : Set R) :=
  sys.sub_mem_span_of_redRel h

/-- Condition (i): a non-zero element `a` reduces to `0` by `b ∈ S` when `b ∣ a`. -/
lemma redFinset_zero_of_dvd {S : Finset R} {a b : R} (ha : a ≠ 0) (hb : b ∈ S) (hdvd : b ∣ a) :
    sys.redFinset S a 0 :=
  sys.redRel_zero_of_dvd ha hb hdvd

/-- Enlarging the reducer set preserves one-step reduction. -/
lemma redFinset_mono {S₁ S₂ : Finset R} {a c : R} (hS : S₁ ⊆ S₂) (h : sys.redFinset S₁ a c) :
    sys.redFinset S₂ a c :=
  sys.redRel_mono hS h

/-- `0` is in normal form and cannot be reduced further. -/
lemma not_redFinset_zero (S : Finset R) (c : R) : ¬ sys.redFinset S 0 c :=
  sys.not_redRel_zero S c

/-- Single-element reduction `a → c` by `b` (`k = 1` in Section 2(ii)). -/
def redOne (b a c : R) : Prop :=
  sys.redFinset {b} a c

/-- Unfolding lemma for `ReductionSystem.redOne`. -/
lemma redOne_def (b a c : R) : sys.redOne b a c = sys.redFinset {b} a c := rfl

/-- One-step reduction `a → c` using a subset `B : Set R`. -/
def redSet (B : Set R) (a c : R) : Prop :=
  ∃ S : Finset R, (S : Set R) ⊆ B ∧ sys.redFinset S a c

/-- Unfolding lemma for `ReductionSystem.redSet`. -/
lemma redSet_def (B : Set R) (a c : R) :
    sys.redSet B a c = ∃ S : Finset R, (S : Set R) ⊆ B ∧ sys.redFinset S a c := rfl

/-- Characterization of `ReductionSystem.redSet`. -/
@[simp, grind =]
lemma redSet_iff {B : Set R} {a c : R} :
    sys.redSet B a c ↔ ∃ S : Finset R, (S : Set R) ⊆ B ∧ sys.redFinset S a c := Iff.rfl

/-- Reflexive-transitive closure `a →* c` of reduction using `B : Set R`. -/
abbrev RedStar (B : Set R) : R → R → Prop :=
  Relation.ReflTransGen (sys.redSet B)

/-- An element `a : R` is in normal form with respect to `B : Set R` if no reduction step
applies to `a` using `B`. -/
def IsNormalForm (B : Set R) (a : R) : Prop :=
  ∀ c : R, ¬ sys.redSet B a c

/-- Unfolding lemma for `ReductionSystem.IsNormalForm`. -/
lemma isNormalForm_def (B : Set R) (a : R) :
    sys.IsNormalForm B a = ∀ c : R, ¬ sys.redSet B a c := rfl

/-- Characterization of `ReductionSystem.IsNormalForm`. -/
@[simp, grind =]
lemma isNormalForm_iff {B : Set R} {a : R} :
    sys.IsNormalForm B a ↔ ∀ c : R, ¬ sys.redSet B a c := Iff.rfl

/-- `0` is always in normal form with respect to any set `B`. -/
theorem isNormalForm_zero (B : Set R) : sys.IsNormalForm B 0 := by
  rintro c ⟨S, _, hred⟩
  exact sys.not_redFinset_zero S c hred

/-- One-step reduction using `B` preserves the coset modulo `Ideal.span B`. -/
theorem sub_mem_span_of_redSet {B : Set R} {a c : R} (h : sys.redSet B a c) :
    a - c ∈ Ideal.span B := by
  obtain ⟨S, hSB, hred⟩ := h
  exact Ideal.span_mono hSB (sys.sub_mem_span_of_redFinset hred)

/-- Multi-step reduction using `B` preserves the coset modulo `Ideal.span B`. -/
theorem sub_mem_span_of_redStar {B : Set R} {a c : R} (h : sys.RedStar B a c) :
    a - c ∈ Ideal.span B := by
  induction h with
  | refl => simp
  | tail hprev hstep ih =>
    rename_i y z
    have h1 : y - z ∈ Ideal.span B := sys.sub_mem_span_of_redSet hstep
    have h2 : a - z = (a - y) + (y - z) := by ring
    rw [h2]
    exact Ideal.add_mem _ ih h1

/-- Enlarging the reducer set preserves one-step set reduction. -/
theorem redSet_mono {B₁ B₂ : Set R} (hBB : B₁ ⊆ B₂) {a c : R} (h : sys.redSet B₁ a c) :
    sys.redSet B₂ a c := by
  obtain ⟨S, hSB, hred⟩ := h
  exact ⟨S, hSB.trans hBB, hred⟩

/-- Enlarging the reducer set preserves multi-step set reduction. -/
theorem redStar_mono {B₁ B₂ : Set R} (hBB : B₁ ⊆ B₂) {a c : R} (h : sys.RedStar B₁ a c) :
    sys.RedStar B₂ a c := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (sys.redSet_mono hBB hstep)

/-- Every element `a : R` reduces to at least one normal form with respect to `B`. -/
theorem exists_redStar_isNormalForm (B : Set R) (a : R) :
    ∃ r : R, sys.RedStar B a r ∧ sys.IsNormalForm B r := by
  induction a using sys.wf_red.induction with
  | h a ih =>
    by_cases hnf : sys.IsNormalForm B a
    · exact ⟨a, .refl, hnf⟩
    · simp only [isNormalForm_iff, not_forall, not_not] at hnf
      obtain ⟨c, S, hSB, hred⟩ := hnf
      obtain ⟨r, hcr, hrnf⟩ := ih c ⟨S, hred⟩
      exact ⟨r, .head ⟨S, hSB, hred⟩ hcr, hrnf⟩

/-- A nonzero multiple of `b ∈ B` reduces in one step to `0` using `B`. -/
theorem redSet_zero_of_dvd {B : Set R} {a b : R} (ha : a ≠ 0) (hb : b ∈ B) (hdvd : b ∣ a) :
    sys.redSet B a 0 :=
  ⟨{b}, by simp [hb], sys.redFinset_zero_of_dvd ha (Finset.mem_singleton_self b) hdvd⟩

/-- Every multiple of `b ∈ B` reduces in zero or one steps to `0` using `B`. -/
theorem redStar_zero_of_dvd {B : Set R} {a b : R} (hb : b ∈ B) (hdvd : b ∣ a) :
    sys.RedStar B a 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact .refl
  · exact .single (sys.redSet_zero_of_dvd ha hb hdvd)

/-- Transitivity of one-step set reduction when every nonzero element of `S` is reducible
using `B`. -/
theorem redSet_trans {S : Finset R} {B : Set R} {a d : R} (h : sys.redFinset S a d)
    (hSB : ∀ b ∈ S, b ≠ 0 → ∃ d', sys.redSet B b d') : ∃ d'', sys.redSet B a d'' := by
  classical
  have hex : ∀ b : {b // b ∈ S ∧ b ≠ 0},
      ∃ T : Finset R, (T : Set R) ⊆ B ∧ ∃ d', sys.redFinset T b.1 d' := by
    rintro ⟨b, hbS, hb0⟩; obtain ⟨d', T, hTB, hred⟩ := hSB b hbS hb0; exact ⟨T, hTB, d', hred⟩
  choose T hTB d' hredT using hex
  let U : Finset R := S.attach.biUnion fun b ↦ if h0 : b.1 ≠ 0 then T ⟨b.1, b.2, h0⟩ else ∅
  have hUB : (U : Set R) ⊆ B := fun x hx ↦ by
    simp only [U, Finset.coe_biUnion, Finset.mem_coe, Finset.mem_attach, Set.mem_iUnion,
      exists_prop, true_and] at hx
    obtain ⟨b, hxb⟩ := hx
    split_ifs at hxb with h0
    · exact hTB ⟨b.1, b.2, h0⟩ hxb
    · simp at hxb
  obtain ⟨d'', hredU⟩ := sys.red_trans (T := U) h fun b hbS hb0 ↦
    ⟨d' ⟨b, hbS, hb0⟩, sys.redFinset_mono (fun x hx ↦ by
      simp only [U, Finset.mem_biUnion, Finset.mem_attach, true_and]
      exact ⟨⟨b, hbS⟩, by simp [hb0, hx]⟩) (hredT ⟨b, hbS, hb0⟩)⟩
  exact ⟨d'', U, hUB, hredU⟩

/-- Definition 2.1: `B` is a *weak Gröbner basis* of an ideal `I` over `R` iff `B` generates `I`
and every element in `I` reduces to `0` using `B`. -/
def IsWeakGroebnerBasis (B : Set R) (I : Ideal R) : Prop :=
  B ⊆ I ∧ Ideal.span B = I ∧ ∀ a ∈ I, sys.RedStar B a 0

/-- Unfolding lemma for `ReductionSystem.IsWeakGroebnerBasis`. -/
lemma isWeakGroebnerBasis_def (B : Set R) (I : Ideal R) :
    sys.IsWeakGroebnerBasis B I = (B ⊆ I ∧ Ideal.span B = I ∧ ∀ a ∈ I, sys.RedStar B a 0) := rfl

/-- Characterization of `ReductionSystem.IsWeakGroebnerBasis`. -/
@[simp, grind =]
lemma isWeakGroebnerBasis_iff {B : Set R} {I : Ideal R} :
    sys.IsWeakGroebnerBasis B I ↔ B ⊆ I ∧ Ideal.span B = I ∧ ∀ a ∈ I, sys.RedStar B a 0 :=
  Iff.rfl

/-- Definition 2.2: `B` is a *strong Gröbner basis* of an ideal `I` over `R` iff `B` generates `I`,
every element in `I` reduces to `0` using `B`, every element in `R` has a unique normal form using
`B`, and coset-equivalent elements modulo `I` share the same normal form. -/
def IsStrongGroebnerBasis (B : Set R) (I : Ideal R) : Prop :=
  B ⊆ I ∧ Ideal.span B = I ∧ (∀ a ∈ I, sys.RedStar B a 0) ∧
    (∀ a : R, ∃! r : R, sys.RedStar B a r ∧ sys.IsNormalForm B r) ∧
    (∀ a c : R, a - c ∈ I → ∀ r₁ r₂ : R,
      sys.RedStar B a r₁ → sys.IsNormalForm B r₁ →
      sys.RedStar B c r₂ → sys.IsNormalForm B r₂ → r₁ = r₂)

/-- Unfolding lemma for `ReductionSystem.IsStrongGroebnerBasis`. -/
lemma isStrongGroebnerBasis_def (B : Set R) (I : Ideal R) :
    sys.IsStrongGroebnerBasis B I =
      (B ⊆ I ∧ Ideal.span B = I ∧ (∀ a ∈ I, sys.RedStar B a 0) ∧
        (∀ a : R, ∃! r : R, sys.RedStar B a r ∧ sys.IsNormalForm B r) ∧
        (∀ a c : R, a - c ∈ I → ∀ r₁ r₂ : R,
          sys.RedStar B a r₁ → sys.IsNormalForm B r₁ →
          sys.RedStar B c r₂ → sys.IsNormalForm B r₂ → r₁ = r₂)) := rfl

/-- Every strong Gröbner basis is a weak Gröbner basis. -/
theorem IsStrongGroebnerBasis.isWeakGroebnerBasis {B : Set R} {I : Ideal R}
    (h : sys.IsStrongGroebnerBasis B I) : sys.IsWeakGroebnerBasis B I :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- If `B` is a weak Gröbner basis of `I` and `S ⊆ I`, then any element reducing to `0` using `S`
also reduces to `0` using `B`. -/
theorem IsWeakGroebnerBasis.redStar_zero_of_redStar_zero {B : Set R} {I : Ideal R}
    (hB : sys.IsWeakGroebnerBasis B I) {S : Set R} (hSI : S ⊆ I) {a : R}
    (ha : sys.RedStar S a 0) : sys.RedStar B a 0 :=
  hB.2.2 a <| Ideal.span_le.2 hSI (by simpa using sys.sub_mem_span_of_redStar ha)

/-- If `G` is a strong Gröbner basis of `J` and `a` is in normal form with respect to `G`, then
`a` is in normal form with respect to the entire ideal `J`. -/
theorem isNormalForm_ideal_of_isNormalForm_strongGB {G : Set R} {J : Ideal R}
    (hG : sys.IsStrongGroebnerBasis G J) {a : R} (ha : sys.IsNormalForm G a) :
    sys.IsNormalForm (J : Set R) a := by
  intro d hstep
  have had : a - d ∈ J := by simpa [Ideal.span_eq] using sys.sub_mem_span_of_redSet hstep
  obtain ⟨r, hdr, hrnf⟩ := sys.exists_redStar_isNormalForm G d
  have hdr_mem : d - r ∈ J := hG.2.1 ▸ sys.sub_mem_span_of_redStar hdr
  have har_mem : a - r ∈ J := by
    rw [show a - r = (a - d) + (d - r) by ring]; exact J.add_mem had hdr_mem
  have har_eq : a = r := hG.2.2.2.2 a r har_mem a r .refl ha .refl hrnf
  subst har_eq
  let rel : R → R → Prop := fun c x ↦ ∃ S : Finset R, sys.redFinset S x c
  have hda : rel d a := let ⟨S, _, hred⟩ := hstep; ⟨S, hred⟩
  have htr : ∀ {x y : R}, sys.RedStar G x y → x = y ∨ Relation.TransGen rel y x := by
    intro x y hxy
    induction hxy with
    | refl => exact .inl rfl
    | tail _ hst ih =>
      obtain ⟨S, _, hred⟩ := hst
      rcases ih with rfl | hprev
      · exact .inr (.single ⟨S, hred⟩)
      · exact .inr (.head ⟨S, hred⟩ hprev)
  have hcyc : Relation.TransGen rel a a := by
    rcases htr hdr with rfl | hprev
    · exact .single hda
    · exact hprev.tail hda
  have := sys.wf_red.transGen; exact irrefl _ hcyc

/-- Every element is in normal form with respect to the empty set. -/
theorem isNormalForm_empty (a : R) : sys.IsNormalForm ∅ a := by
  rintro c ⟨S, hS, hred⟩
  have hne := sys.nonempty_of_redFinset hred
  rw [Set.subset_empty_iff, Finset.coe_eq_empty] at hS
  exact Finset.not_nonempty_empty (hS ▸ hne)

/-- The empty set is always a strong Gröbner basis of the zero ideal `⊥`. -/
theorem isStrongGroebnerBasis_empty_bot : sys.IsStrongGroebnerBasis ∅ (⊥ : Ideal R) := by
  have hred_eq : ∀ {x y : R}, sys.RedStar ∅ x y → y = x := by
    intro x y hxy
    induction hxy with
    | refl => rfl
    | tail _ hstep ih => exact False.elim (sys.isNormalForm_empty _ _ (ih ▸ hstep))
  refine ⟨Set.empty_subset _, Ideal.span_empty, fun a ha ↦ by rw [Ideal.mem_bot.1 ha],
    fun a ↦ ⟨a, ⟨.refl, sys.isNormalForm_empty a⟩, fun r ⟨har, _⟩ ↦ hred_eq har⟩,
    fun a c hac r₁ r₂ har₁ _ hcr₂ _ ↦ ?_⟩
  rw [Ideal.mem_bot, sub_eq_zero] at hac; subst hac; rw [hred_eq har₁, hred_eq hcr₂]

/-- A reduced strong Gröbner basis over `R`: a strong Gröbner basis with no zero elements in
which each element is in normal form with respect to the remaining elements. -/
def IsReducedStrongGroebnerBasis (G : Set R) (J : Ideal R) : Prop :=
  sys.IsStrongGroebnerBasis G J ∧ ∀ b ∈ G, b ≠ 0 ∧ sys.IsNormalForm (G \ {b}) b

/-- Unfolding lemma for `ReductionSystem.IsReducedStrongGroebnerBasis`. -/
lemma isReducedStrongGroebnerBasis_def (G : Set R) (J : Ideal R) :
    sys.IsReducedStrongGroebnerBasis G J =
      (sys.IsStrongGroebnerBasis G J ∧ ∀ b ∈ G, b ≠ 0 ∧ sys.IsNormalForm (G \ {b}) b) := rfl

/-- A canonical strong Gröbner basis over `R` normalized by a unit-representative predicate
`unitRep : R → Prop`. -/
def IsCanonicalStrongGroebnerBasis (unitRep : R → Prop) (G : Set R) (J : Ideal R) : Prop :=
  sys.IsReducedStrongGroebnerBasis G J ∧ ∀ b ∈ G, unitRep b

/-- Unfolding lemma for `ReductionSystem.IsCanonicalStrongGroebnerBasis`. -/
lemma isCanonicalStrongGroebnerBasis_def (unitRep : R → Prop) (G : Set R) (J : Ideal R) :
    sys.IsCanonicalStrongGroebnerBasis unitRep G J =
      (sys.IsReducedStrongGroebnerBasis G J ∧ ∀ b ∈ G, unitRep b) := rfl

end Basic

end ReductionSystem

/-- A Gröbner basis computation operator `Gröbner` on finite subsets of `R` (Section 2,
line 104: `Gröbner` takes a finite basis `B` and outputs a finite weak Gröbner basis of `(B)`). -/
structure WeakGroebnerOracle {R : Type*} [CommRing R] (sys : ReductionSystem R) where
  /-- Compute a finite weak Gröbner basis from a finite basis `B`. -/
  groebner : Finset R → Finset R
  /-- `(Gröbner(B)) = (B)` and `Gröbner(B)` is a weak Gröbner basis of `(B)`. -/
  isWeakGroebnerBasis :
    ∀ B : Finset R, sys.IsWeakGroebnerBasis (groebner B : Set R) (Ideal.span (B : Set R))

/-- Refinement of `WeakGroebnerOracle` when `R` admits strong Gröbner bases (Section 2, line 103,
and Theorem 5.3). -/
structure StrongGroebnerOracle {R : Type*} [CommRing R] (sys : ReductionSystem R)
    extends WeakGroebnerOracle sys where
  /-- `Gröbner(B)` is a strong Gröbner basis of `(B)`. -/
  isStrongGroebnerBasis :
    ∀ B : Finset R, sys.IsStrongGroebnerBasis (groebner B : Set R) (Ideal.span (B : Set R))

section DivisibilityInstance

/-- Divisibility reduction system on any commutative ring `R`: a nonzero element `a` reduces to
`0` using `S` iff some `b ∈ S` divides `a`. -/
def divisibilityReductionSystem (R : Type*) [CommRing R] : ReductionSystem R where
  redRel := {x | x.1.Nonempty ∧ x.2.1 ≠ 0 ∧ x.2.2 = 0 ∧ ∃ b ∈ x.1, b ∣ x.2.1}
  nonempty_of_redRel h := h.1
  sub_mem_span_of_redRel {S a c} h := by
    rcases h with ⟨_, _, rfl, b, hbS, k, rfl⟩
    rw [sub_zero, mul_comm]
    exact Ideal.mul_mem_left _ k (Ideal.subset_span hbS)
  redRel_zero_of_dvd {S a b} ha hbS hdvd :=
    ⟨⟨b, hbS⟩, ha, rfl, b, hbS, hdvd⟩
  redRel_mono hSS' h :=
    ⟨h.1.mono hSS', h.2.1, h.2.2.1, let ⟨b, hb, hdvd⟩ := h.2.2.2; ⟨b, hSS' hb, hdvd⟩⟩
  not_redRel_zero _ _ h := h.2.1 rfl
  wf_red := ⟨fun a ↦ ⟨a, by
    rintro c ⟨_, _, _, hc0, _⟩
    subst hc0
    exact ⟨0, by rintro _ ⟨_, _, h0, _, _⟩; exact False.elim (h0 rfl)⟩⟩⟩
  red_trans {S T a d} h hST := by
    rcases h with ⟨_, ha0, _, b, hbS, hb_dvd⟩
    have hb0 : b ≠ 0 := fun hb0 ↦ ha0 (by simpa [hb0] using hb_dvd)
    obtain ⟨d', hTne, _, _, t, htT, ht_dvd⟩ := hST b hbS hb0
    exact ⟨0, hTne, ha0, rfl, t, htT, ht_dvd.trans hb_dvd⟩

end DivisibilityInstance

section FieldInstance

/-- Canonical reduction system on any field `k`: any nonzero element reduces to `0` by any
nonzero element of `S`. -/
def fieldReductionSystem (k : Type*) [Field k] : ReductionSystem k where
  redRel := {x | x.1.Nonempty ∧ x.2.1 ≠ 0 ∧ x.2.2 = 0 ∧ ∃ b ∈ x.1, b ≠ 0}
  nonempty_of_redRel h := h.1
  sub_mem_span_of_redRel {S a c} h := by
    rcases h with ⟨_, _, rfl, b, hbS, hb0⟩
    rw [sub_zero]
    have h1 : (1 : k) ∈ Ideal.span (S : Set k) := by
      have hmul : b⁻¹ * b ∈ Ideal.span (S : Set k) :=
        Ideal.mul_mem_left _ b⁻¹ (Ideal.subset_span hbS)
      rwa [inv_mul_cancel₀ hb0] at hmul
    simpa using Ideal.mul_mem_left _ a h1
  redRel_zero_of_dvd {S a b} ha hbS hdvd :=
    ⟨⟨b, hbS⟩, ha, rfl, b, hbS, fun hb0 ↦ ha (by simpa [hb0] using hdvd)⟩
  redRel_mono hSS' h :=
    ⟨h.1.mono hSS', h.2.1, h.2.2.1, let ⟨b, hb, hb0⟩ := h.2.2.2; ⟨b, hSS' hb, hb0⟩⟩
  not_redRel_zero _ _ h := h.2.1 rfl
  wf_red := ⟨fun a ↦ ⟨a, by
    rintro c ⟨_, _, _, hc0, _⟩
    subst hc0
    exact ⟨0, by rintro _ ⟨_, _, h0, _, _⟩; exact False.elim (h0 rfl)⟩⟩⟩
  red_trans {S T a d} h hST := by
    rcases h with ⟨_, ha0, _, b, hbS, hb0⟩
    obtain ⟨d', hTne, _, _, t, htT, ht0⟩ := hST b hbS hb0
    exact ⟨0, hTne, ha0, rfl, t, htT, ht0⟩

private lemma field_strong_of_nonempty {k : Type*} [Field k] {G : Set k} {b : k}
    (hb : b ∈ G) (hb0 : b ≠ 0) :
    (fieldReductionSystem k).IsStrongGroebnerBasis G (⊤ : Ideal k) := by
  have h1 : (1 : k) ∈ Ideal.span G := by
    have hmul : b⁻¹ * b ∈ Ideal.span G := Ideal.mul_mem_left _ b⁻¹ (Ideal.subset_span hb)
    rwa [inv_mul_cancel₀ hb0] at hmul
  have hspan : Ideal.span G = ⊤ := Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
  have hred0 : ∀ a : k, (fieldReductionSystem k).RedStar G a 0 := fun a ↦ by
    rcases eq_or_ne a 0 with rfl | ha0
    · exact .refl
    · exact .single ⟨{b}, by simp [hb], Finset.singleton_nonempty b, ha0, rfl, b,
        Finset.mem_singleton_self b, hb0⟩
  have hnf0 : ∀ {y : k}, (fieldReductionSystem k).IsNormalForm G y → y = 0 := by
    intro y hynf
    by_contra hy0
    exact hynf 0 ⟨{b}, by simp [hb], Finset.singleton_nonempty b, hy0, rfl, b,
      Finset.mem_singleton_self b, hb0⟩
  refine ⟨fun _ _ ↦ trivial, hspan, fun a _ ↦ hred0 a,
    fun a ↦ ⟨0, ⟨hred0 a, (fieldReductionSystem k).isNormalForm_zero G⟩, fun r ⟨_, hr⟩ ↦ hnf0 hr⟩,
    fun _ _ _ _ _ _ hr₁ _ hr₂ ↦ by rw [hnf0 hr₁, hnf0 hr₂]⟩

private lemma field_strong_of_filter {k : Type*} [Field k] (B : Finset k)
    [DecidablePred (· ≠ (0 : k))] :
    (fieldReductionSystem k).IsStrongGroebnerBasis
      ((B.filter (· ≠ 0) : Finset k) : Set k) (Ideal.span (B : Set k)) := by
  by_cases hne : (B.filter (· ≠ 0)).Nonempty
  · obtain ⟨b, hb⟩ := hne
    have hbB : b ∈ B := (Finset.mem_filter.1 hb).1
    have hb0 : b ≠ 0 := (Finset.mem_filter.1 hb).2
    have h1 : (1 : k) ∈ Ideal.span (B : Set k) := by
      have hmul : b⁻¹ * b ∈ Ideal.span (B : Set k) :=
        Ideal.mul_mem_left _ b⁻¹ (Ideal.subset_span (Finset.mem_coe.2 hbB))
      rwa [inv_mul_cancel₀ hb0] at hmul
    rw [Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one]
    exact field_strong_of_nonempty (Finset.mem_coe.2 hb) hb0
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hspan0 : Ideal.span (B : Set k) = ⊥ := by
      refine le_bot_iff.1 (Ideal.span_le.2 fun x hx ↦ ?_)
      by_contra hx0
      have : x ∈ B.filter (· ≠ 0) := Finset.mem_filter.2 ⟨Finset.mem_coe.1 hx, hx0⟩
      rw [hne] at this
      exact Finset.notMem_empty _ this
    rw [hne, Finset.coe_empty, hspan0]
    exact (fieldReductionSystem k).isStrongGroebnerBasis_empty_bot

/-- Strong Gröbner oracle on any field `k` (picking the nonzero elements of `B`). -/
noncomputable def fieldStrongGroebnerOracle (k : Type*) [Field k] :
    StrongGroebnerOracle (fieldReductionSystem k) where
  groebner B := by
    classical
    exact B.filter (· ≠ 0)
  isWeakGroebnerBasis B := by
    classical
    exact (field_strong_of_filter B).isWeakGroebnerBasis
  isStrongGroebnerBasis B := by
    classical
    exact field_strong_of_filter B

/-- Every ideal of a field `k` has a unique canonical strong Gröbner basis (normalized to `1`),
namely `∅` for `⊥` and `{1}` for `⊤`. -/
theorem existsUnique_canonical_strongGroebnerBasis_field (k : Type*) [Field k] (J : Ideal k) :
    ∃! G : Set k, (fieldReductionSystem k).IsCanonicalStrongGroebnerBasis (· = 1) G J := by
  classical
  rcases Ideal.eq_bot_or_top J with rfl | rfl
  · refine ⟨∅, ⟨⟨(fieldReductionSystem k).isStrongGroebnerBasis_empty_bot, by simp⟩, by simp⟩,
      fun G hG ↦ Set.eq_empty_iff_forall_notMem.2 fun x hxG ↦
        (hG.1.2 x hxG).1 (Ideal.mem_bot.1 (hG.1.1.1 hxG))⟩
  · refine ⟨{1}, ⟨⟨field_strong_of_nonempty (Set.mem_singleton 1) one_ne_zero, ?_⟩,
      fun b hb ↦ hb⟩, fun G hG ↦ ?_⟩
    · intro b hb
      rw [Set.mem_singleton_iff.1 hb]
      exact ⟨one_ne_zero, by simpa using (fieldReductionSystem k).isNormalForm_empty (1 : k)⟩
    · ext x
      rw [Set.mem_singleton_iff]
      refine ⟨hG.2 x, ?_⟩
      rintro rfl
      by_contra h1G
      have hGe : G = ∅ := Set.eq_empty_iff_forall_notMem.2 fun y hy ↦ h1G (hG.2 y hy ▸ hy)
      exact top_ne_bot (by rw [← hG.1.1.2.1, hGe, Ideal.span_empty])

end FieldInstance

section IntInstance

/-- Euclidean reduction system on `ℤ`: `a → c` using `S` when `a ≠ 0` and there is `b ∈ S`
with `0 < |b| ≤ |a|`, `b ∣ a - c`, and `|c| < |b|`. -/
def intEuclideanReductionSystem : ReductionSystem ℤ where
  redRel := {x |
    x.1.Nonempty ∧ x.2.1 ≠ 0 ∧ ∃ b ∈ x.1, b ≠ 0 ∧ b.natAbs ≤ x.2.1.natAbs ∧
      (∃ q : ℤ, x.2.1 - x.2.2 = q * b) ∧ x.2.2.natAbs < b.natAbs}
  nonempty_of_redRel h := h.1
  sub_mem_span_of_redRel {S a c} h := by
    rcases h with ⟨_, _, b, hbS, _, _, ⟨q, hq⟩, _⟩
    rw [hq]
    exact Ideal.mul_mem_left _ q (Ideal.subset_span hbS)
  redRel_zero_of_dvd {S a b} ha hbS hdvd := by
    obtain ⟨q, rfl⟩ := hdvd
    have hb0 : b ≠ 0 := fun h ↦ ha (by simp [h])
    have hq0 : q ≠ 0 := fun h ↦ ha (by simp [h])
    refine ⟨⟨b, hbS⟩, ha, b, hbS, hb0, ?_, ⟨q, by ring⟩, Int.natAbs_pos.2 hb0⟩
    rw [Int.natAbs_mul]; exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.2 hq0)
  redRel_mono hSS' h := by
    rcases h with ⟨hne, ha0, b, hbS, hb0, hle, hq, hlt⟩
    exact ⟨hne.mono hSS', ha0, b, hSS' hbS, hb0, hle, hq, hlt⟩
  not_redRel_zero _ _ h := h.2.1 rfl
  wf_red := Subrelation.wf (r := InvImage (· < ·) Int.natAbs)
    (by rintro c a ⟨S, _, _, b, _, _, hba, _, hcb⟩; exact lt_of_lt_of_le hcb hba)
    (InvImage.wf Int.natAbs Nat.lt_wfRel.wf)
  red_trans {S T a d} h hST := by
    rcases h with ⟨_, ha0, b, hbS, hb0, hba, _, _⟩
    obtain ⟨d', _, _, t, htT, ht0, htb, _, _⟩ := hST b hbS hb0
    have hsub : a - a % t = (a / t) * t := by
      have hdiv := Int.mul_ediv_add_emod a t
      have hcomm : t * (a / t) = (a / t) * t := mul_comm t (a / t)
      linarith
    have hrlt : (a % t).natAbs < t.natAbs := by
      have hr0 : 0 ≤ a % t := Int.emod_nonneg a ht0
      have hr_lt : a % t < ↑t.natAbs := Int.emod_lt a ht0
      omega
    exact ⟨a % t, ⟨t, htT⟩, ha0, t, htT, ht0, htb.trans hba, ⟨a / t, hsub⟩, hrlt⟩

private lemma span_finset_eq_span_gcd_int (B : Finset ℤ) :
    Ideal.span (B : Set ℤ) = Ideal.span ({B.gcd id} : Set ℤ) := by
  refine le_antisymm (Ideal.span_le.2 fun b hb ↦
    Ideal.mem_span_singleton.2 (Finset.gcd_dvd (Finset.mem_coe.1 hb))) ?_
  rw [Ideal.span_singleton_le_iff_mem, Submodule.IsPrincipal.mem_iff_generator_dvd]
  exact Finset.dvd_gcd fun b hb ↦
    (Submodule.IsPrincipal.mem_iff_generator_dvd _).1 (Ideal.subset_span (Finset.mem_coe.2 hb))

/-- Weak Gröbner oracle on `ℤ` with Euclidean reduction, sending `B` to `∅` if `gcd(B) = 0` and
`{gcd(B)}` otherwise. -/
def intWeakGroebnerOracle : WeakGroebnerOracle intEuclideanReductionSystem where
  groebner B := if B.gcd id = 0 then ∅ else {B.gcd id}
  isWeakGroebnerBasis B := by
    have hspan := span_finset_eq_span_gcd_int B
    split_ifs with hg
    · rw [Finset.coe_empty, hspan, hg, Ideal.span_singleton_zero]
      exact intEuclideanReductionSystem.isStrongGroebnerBasis_empty_bot.isWeakGroebnerBasis
    · rw [Finset.coe_singleton, hspan]
      exact ⟨Ideal.subset_span, rfl, fun a ha ↦
        intEuclideanReductionSystem.redStar_zero_of_dvd (Set.mem_singleton _)
          (Ideal.mem_span_singleton.1 ha)⟩

end IntInstance

section PolyInstance

private lemma poly_mod_spec {k : Type*} [Field k] (a : Polynomial k) {t : Polynomial k}
    (ht0 : t ≠ 0) :
    a - a % t = (a / t) * t ∧ (a % t = 0 ∨ (a % t).natDegree < t.natDegree) := by
  classical
  refine ⟨sub_eq_of_eq_add (by rw [mul_comm]; exact (EuclideanDomain.div_add_mod a t).symm), ?_⟩
  by_cases hr0 : a % t = 0
  · exact .inl hr0
  · right
    have hdeg : (a % t).degree < t.degree := Polynomial.degree_mod_lt a ht0
    rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree ht0] at hdeg
    exact WithBot.coe_lt_coe.1 hdeg

/-- Euclidean reduction system on `Polynomial k` over a field `k`: `a → c` using `S` when `a ≠ 0`
and some nonzero `b ∈ S` satisfies `deg(b) ≤ deg(a)`, `b ∣ a - c`, and `c = 0 ∨ deg(c) < deg(b)`. -/
def polyEuclideanReductionSystem (k : Type*) [Field k] : ReductionSystem (Polynomial k) where
  redRel := {x |
    x.1.Nonempty ∧ x.2.1 ≠ 0 ∧ ∃ b ∈ x.1, b ≠ 0 ∧ b.natDegree ≤ x.2.1.natDegree ∧
      (∃ q : Polynomial k, x.2.1 - x.2.2 = q * b) ∧
      (x.2.2 = 0 ∨ x.2.2.natDegree < b.natDegree)}
  nonempty_of_redRel h := h.1
  sub_mem_span_of_redRel {S a c} h := by
    rcases h with ⟨_, _, b, hbS, _, _, ⟨q, hq⟩, _⟩
    rw [hq]; exact Ideal.mul_mem_left _ q (Ideal.subset_span hbS)
  redRel_zero_of_dvd {S a b} ha hbS hdvd := by
    obtain ⟨q, rfl⟩ := hdvd
    have hb0 : b ≠ 0 := fun h ↦ ha (by simp [h])
    have hq0 : q ≠ 0 := fun h ↦ ha (by simp [h])
    refine ⟨⟨b, hbS⟩, ha, b, hbS, hb0, ?_, ⟨q, by ring⟩, .inl rfl⟩
    rw [Polynomial.natDegree_mul hb0 hq0]; exact Nat.le_add_right _ _
  redRel_mono hSS' h := by
    rcases h with ⟨hne, ha0, b, hbS, hb0, hle, hq, hlt⟩
    exact ⟨hne.mono hSS', ha0, b, hSS' hbS, hb0, hle, hq, hlt⟩
  not_redRel_zero _ _ h := h.2.1 rfl
  wf_red := by
    classical
    let μ : Polynomial k → ℕ := fun p ↦ if p = 0 then 0 else p.natDegree + 1
    refine Subrelation.wf (r := InvImage (· < ·) μ) ?_ (InvImage.wf μ Nat.lt_wfRel.wf)
    rintro c a ⟨S, _, ha0, b, _, _, hba, _, hcb⟩
    change μ c < μ a
    simp only [μ, ha0, ↓reduceIte]
    rcases hcb with rfl | hlt
    · simp
    · split_ifs
      · exact Nat.succ_pos _
      · exact Nat.succ_lt_succ (lt_of_lt_of_le hlt hba)
  red_trans {S T a d} h hST := by
    classical
    rcases h with ⟨_, ha0, b, hbS, hb0, hba, _, _⟩
    obtain ⟨d', _, _, t, htT, ht0, htb, _, _⟩ := hST b hbS hb0
    obtain ⟨hsub, hrlt⟩ := poly_mod_spec a ht0
    exact ⟨a % t, ⟨t, htT⟩, ha0, t, htT, ht0, htb.trans hba, ⟨a / t, hsub⟩, hrlt⟩

private lemma poly_strongGB_of_singleton {k : Type*} [Field k] {g : Polynomial k} (hg0 : g ≠ 0) :
    (polyEuclideanReductionSystem k).IsStrongGroebnerBasis ({g} : Set (Polynomial k))
      (Ideal.span ({g} : Set (Polynomial k))) := by
  classical
  have hnf_deg : ∀ {r : Polynomial k},
      (polyEuclideanReductionSystem k).IsNormalForm ({g} : Set (Polynomial k)) r →
      r = 0 ∨ r.natDegree < g.natDegree := by
    intro r hrnf
    by_contra hnot; push Not at hnot
    obtain ⟨hr0, hgr⟩ := hnot
    obtain ⟨hsub, hrem⟩ := poly_mod_spec r hg0
    exact hrnf (r % g) ⟨{g}, by simp, Finset.singleton_nonempty g, hr0, g,
      Finset.mem_singleton_self g, hg0, hgr, ⟨r / g, hsub⟩, hrem⟩
  have hcoset : ∀ a c : Polynomial k, a - c ∈ Ideal.span ({g} : Set (Polynomial k)) →
      ∀ r₁ r₂ : Polynomial k,
        (polyEuclideanReductionSystem k).RedStar ({g} : Set (Polynomial k)) a r₁ →
        (polyEuclideanReductionSystem k).IsNormalForm ({g} : Set (Polynomial k)) r₁ →
        (polyEuclideanReductionSystem k).RedStar ({g} : Set (Polynomial k)) c r₂ →
        (polyEuclideanReductionSystem k).IsNormalForm ({g} : Set (Polynomial k)) r₂ →
        r₁ = r₂ := by
    intro a c hac r₁ r₂ har₁ hr₁nf hcr₂ hr₂nf
    have h1 := (polyEuclideanReductionSystem k).sub_mem_span_of_redStar har₁
    have h2 := (polyEuclideanReductionSystem k).sub_mem_span_of_redStar hcr₂
    have hdvd : g ∣ r₁ - r₂ := Ideal.mem_span_singleton.1 <| by
      rw [show r₁ - r₂ = (c - r₂) - (a - r₁) + (a - c) by ring]
      exact Ideal.add_mem _ (Ideal.sub_mem _ h2 h1) hac
    by_contra hne
    have hgle := Polynomial.natDegree_le_of_dvd hdvd (sub_ne_zero.2 hne)
    have hlt_sub : (r₁ - r₂).natDegree < g.natDegree := by
      rcases hnf_deg hr₁nf with rfl | hr₁lt
      · rcases hnf_deg hr₂nf with rfl | hr₂lt
        · exact False.elim (hne rfl)
        · simpa using hr₂lt
      · rcases hnf_deg hr₂nf with rfl | hr₂lt
        · simpa using hr₁lt
        · exact lt_of_le_of_lt (Polynomial.natDegree_sub_le r₁ r₂) (max_lt hr₁lt hr₂lt)
    exact not_lt_of_ge hgle hlt_sub
  refine ⟨Ideal.subset_span, rfl, fun a ha ↦ (polyEuclideanReductionSystem k).redStar_zero_of_dvd
    (Set.mem_singleton g) (Ideal.mem_span_singleton.1 ha), fun a ↦ ?_, hcoset⟩
  obtain ⟨r, har, hrnf⟩ :=
    (polyEuclideanReductionSystem k).exists_redStar_isNormalForm ({g} : Set (Polynomial k)) a
  exact ⟨r, ⟨har, hrnf⟩, fun r' ⟨har', hr'nf⟩ ↦ hcoset a a (by simp) r' r har' hr'nf har hrnf⟩

private lemma poly_normalize_gen_span {k : Type*} [Field k] [DecidableEq k]
    (J : Ideal (Polynomial k)) :
    Ideal.span ({normalize (Submodule.IsPrincipal.generator J)} : Set (Polynomial k)) = J :=
  (Ideal.span_singleton_eq_span_singleton.2 (normalize_associated _)).trans
    (Ideal.span_singleton_generator J)

private lemma poly_strongGB_of_normalize_gen {k : Type*} [Field k] [DecidableEq k]
    (J : Ideal (Polynomial k)) :
    (polyEuclideanReductionSystem k).IsStrongGroebnerBasis
      ((if normalize (Submodule.IsPrincipal.generator J) = 0 then (∅ : Finset (Polynomial k))
        else {normalize (Submodule.IsPrincipal.generator J)} : Finset (Polynomial k)) :
        Set (Polynomial k)) J := by
  have hspan := poly_normalize_gen_span J
  split_ifs with hg
  · rw [Finset.coe_empty]
    have hbot : J = ⊥ := by rw [← hspan, hg, Ideal.span_singleton_zero]
    rw [hbot]; exact (polyEuclideanReductionSystem k).isStrongGroebnerBasis_empty_bot
  · rw [Finset.coe_singleton]
    have h := poly_strongGB_of_singleton hg
    rwa [hspan] at h

/-- Strong Gröbner oracle on `Polynomial k` over any field `k`, sending `B` to `∅` if
`Ideal.span B = ⊥` and `{g}` (the unique monic generator of `Ideal.span B`) otherwise. -/
noncomputable def polyStrongGroebnerOracle (k : Type*) [Field k] :
    StrongGroebnerOracle (polyEuclideanReductionSystem k) where
  groebner B := by
    classical
    let g := normalize (Submodule.IsPrincipal.generator (Ideal.span (B : Set (Polynomial k))))
    exact if g = 0 then ∅ else {g}
  isWeakGroebnerBasis B := by
    classical
    exact (poly_strongGB_of_normalize_gen (Ideal.span (B : Set (Polynomial k)))).isWeakGroebnerBasis
  isStrongGroebnerBasis B := by
    classical
    exact poly_strongGB_of_normalize_gen (Ideal.span (B : Set (Polynomial k)))

/-- Every ideal of `Polynomial k` over a field `k` has a unique canonical (reduced monic) strong
Gröbner basis under `polyEuclideanReductionSystem k`. -/
theorem existsUnique_canonical_strongGroebnerBasis_poly (k : Type*) [Field k]
    (J : Ideal (Polynomial k)) :
    ∃! G : Set (Polynomial k),
      (polyEuclideanReductionSystem k).IsCanonicalStrongGroebnerBasis Polynomial.Monic G J := by
  classical
  by_cases hJ : J = ⊥
  · subst hJ
    refine ⟨∅, ⟨⟨(polyEuclideanReductionSystem k).isStrongGroebnerBasis_empty_bot, by simp⟩,
      by simp⟩, fun G hG ↦ Set.eq_empty_iff_forall_notMem.2 fun x hxG ↦
        (hG.1.2 x hxG).1 (Ideal.mem_bot.1 (hG.1.1.1 hxG))⟩
  · let g : Polynomial k := normalize (Submodule.IsPrincipal.generator J)
    have hJ_eq : Ideal.span ({g} : Set (Polynomial k)) = J := poly_normalize_gen_span J
    have hg0 : g ≠ 0 := fun h ↦ hJ (by rw [← hJ_eq, h, Ideal.span_singleton_zero])
    have hg_monic : g.Monic := (Polynomial.normalize_eq_self_iff_monic hg0).1 (normalize_idem _)
    refine ⟨{g}, ⟨⟨hJ_eq ▸ poly_strongGB_of_singleton hg0, fun b hb ↦ ?_⟩,
      fun b hb ↦ by rw [Set.mem_singleton_iff.1 hb]; exact hg_monic⟩, fun G hG ↦ ?_⟩
    · rw [Set.mem_singleton_iff.1 hb]
      exact ⟨hg0, by simpa using (polyEuclideanReductionSystem k).isNormalForm_empty g⟩
    · have hg_red0 := hG.1.1.2.2.1 g (hJ_eq ▸ Ideal.subset_span (Set.mem_singleton g))
      have hex_step : ∃ d, (polyEuclideanReductionSystem k).redSet G g d :=
        (Relation.ReflTransGen.cases_head hg_red0).elim (fun h0 ↦ False.elim (hg0 h0))
          fun ⟨d, hstep, _⟩ ↦ ⟨d, hstep⟩
      obtain ⟨_, S, hSG, _, _, b₀, hb₀S, hb₀0, hb₀_deg, _, _⟩ := hex_step
      have hb₀G : b₀ ∈ G := hSG hb₀S
      have hgb₀ : g ∣ b₀ := Ideal.mem_span_singleton.1 (hJ_eq.symm ▸ hG.1.1.1 hb₀G)
      have hdeg_eq : b₀.natDegree = g.natDegree :=
        le_antisymm hb₀_deg (Polynomial.natDegree_le_of_dvd hgb₀ hb₀0)
      obtain ⟨q, hq⟩ := hgb₀
      have hq0 : q ≠ 0 := fun h ↦ hb₀0 (by simp [hq, h])
      have hq_deg : q.natDegree = 0 := by
        have hmul := Polynomial.natDegree_mul hg0 hq0; rw [← hq, hdeg_eq] at hmul; omega
      have hq_eq_C : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
      have hq_lc : q.coeff 0 = 1 := by
        have hlc := congrArg Polynomial.leadingCoeff hq
        rw [Polynomial.leadingCoeff_mul, (hG.2 b₀ hb₀G).leadingCoeff, hg_monic.leadingCoeff,
          one_mul, hq_eq_C, Polynomial.leadingCoeff_C] at hlc
        exact hlc.symm
      have hgG : g ∈ G := (show b₀ = g by rw [hq, hq_eq_C, hq_lc, map_one, mul_one]) ▸ hb₀G
      ext b; rw [Set.mem_singleton_iff]
      refine ⟨fun hbG ↦ ?_, fun h ↦ h ▸ hgG⟩
      by_contra hbg
      have hdvd : g ∣ b := Ideal.mem_span_singleton.1 (hJ_eq.symm ▸ hG.1.1.1 hbG)
      exact (hG.1.2 b hbG).2 0 <| (polyEuclideanReductionSystem k).redSet_zero_of_dvd
        (hG.1.2 b hbG).1 ⟨hgG, fun h ↦ hbg (Set.mem_singleton_iff.1 h).symm⟩ hdvd

end PolyInstance

end Papers.arxiv_2306_09602
