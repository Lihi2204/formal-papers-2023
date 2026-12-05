module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Haak, "The free Eggert-operad and an
   operadic description of groups", arXiv:2305.01854 (v1), https://arxiv.org/abs/2305.01854v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_01854/README.md.
-/

public import Mathlib.CategoryTheory.Quotient
public import TauCeti.CategoryTheory.Quotient.Monoidal
public import Papers.arxiv_2305_01854.Preliminaries

/-!
# Multiplicative Congruences and Factor Operads

This module formalizes preoperad congruences, multiplicative congruence relations, factor
preoperads, generated multiplicative congruences, factor Eggert-operads, and the universal
property of factor operads under standard Lean axioms, following Section 3 of Roman Haak,
*"The free Eggert-operad and an operadic description of groups"* (`arXiv:2305.01854v1`).

To support definitional and propositional equality of factor preoperads and factor operads across
equal congruence subsets `R₁ = R₂` of the fibered square `P ⊠_bii P`, `IsPreoperadCongruence` and
`IsMultiplicativeCongruence` are `Prop`-valued predicates and the morphism spaces of
`factorPreoperad P R hR` depend solely on `P` and `R`.

## Main declarations

- `Papers.arxiv_2305_01854.IsPreoperadCongruence`,
  `Papers.arxiv_2305_01854.IsMultiplicativeCongruence`: categorical and multiplicative
  congruence relations on a preoperad `P`, together with compatibility under `boxtimes`,
  `tensorPow`, and bridges to `CategoryTheory.Congruence` and `HomRel.IsMonoidal` via `toHomRel`.
- `Papers.arxiv_2305_01854.factorPreoperad`, `Papers.arxiv_2305_01854.factorPreoperadHom`,
  `Papers.arxiv_2305_01854.liftFactorPreoperad`,
  `Papers.arxiv_2305_01854.factorObjQuotientEquivalence`: quotient preoperad `P / R`, canonical
  factor morphism, universal preoperad factorization, and categorical equivalence with
  `CategoryTheory.Quotient (toHomRel P R)`.
- `Papers.arxiv_2305_01854.hatSet`, `Papers.arxiv_2305_01854.PreoperadCongruenceGen`,
  `Papers.arxiv_2305_01854.equivGenSet`: two-sided identity-padded symmetrization `\hat{Y}` and
  generated multiplicative congruence `(≡_Y)`, with minimality, monotonicity, and closure APIs.
- `Papers.arxiv_2305_01854.factorOperad`, `Papers.arxiv_2305_01854.factorOperadHom`,
  `Papers.arxiv_2305_01854.factorOperadBy`, `Papers.arxiv_2305_01854.factorOperadByHom`:
  quotient Eggert-operads `O / R` and `O / (≡_Y)` with canonical operad factor morphisms and
  relation-equality congruence theorems `factorOperad_congr` and `factorOperadBy_congr`.
- `Papers.arxiv_2305_01854.liftFactorOperadBy`,
  `Papers.arxiv_2305_01854.existsUnique_factorOperadBy_lift`,
  `Papers.arxiv_2305_01854.factorOperadByHomEquiv`: universal property of the factor operad.

## Source correspondence

- Section 3, Definition 3.1:
  `IsPreoperadCongruence`, `IsMultiplicativeCongruence`, `IsMultiplicativeCongruence.boxtimes`,
  `toHomRel`, `factorPreoperad`, `factorPreoperadHom`, `liftFactorPreoperad`,
  `factorObjQuotientEquivalence`.
- Section 3, Definition 3.2: `hatSet`, `PreoperadCongruenceGen`,
  `equivGenSet`, `isMultiplicativeCongruence_equivGenSet`, `subset_equivGenSet`,
  `equivGenSet_minimal`.
- Section 3, Definition 3.3: `factorOperad`,
  `factorOperadHom`, `factorOperadBy`, `factorOperadByHom`.
- Section 3, Lemma 3.4: `liftFactorOperadBy`,
  `liftFactorOperadBy_spec`, `liftFactorOperadBy_unique`, `existsUnique_factorOperadBy_lift`,
  `factorOperadByHomEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_01854

universe u v w

/-! ### Auxiliary operations on fibered squares and `biiPair` -/

/-- Two elements of `X.btimesSq.Carrier` are equal whenever both underlying components agree. -/
theorem btimesSq_carrier_ext {X : BiindexedSet.{u}} {p q : X.btimesSq.Carrier}
    (h₁ : p.1.1 = q.1.1) (h₂ : p.1.2 = q.1.2) : p = q :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- Symmetry involution `(u, v) ↦ (v, u)` on the fibered square `X.btimesSq.Carrier`. -/
def btimesSqSwap {X : BiindexedSet.{u}} (p : X.btimesSq.Carrier) : X.btimesSq.Carrier :=
  BiindexedSet.btimesMk p.1.2 p.1.1 (by exact p.2.1.symm) (by exact p.2.2.symm)

theorem btimesSqSwap_def {X : BiindexedSet.{u}} (p : X.btimesSq.Carrier) :
    btimesSqSwap p = BiindexedSet.btimesMk p.1.2 p.1.1 p.2.1.symm p.2.2.symm := rfl
@[simp] theorem btimesSqSwap_fst {X : BiindexedSet.{u}} (p : X.btimesSq.Carrier) :
    (btimesSqSwap p).1.1 = p.1.2 := rfl
@[simp] theorem btimesSqSwap_snd {X : BiindexedSet.{u}} (p : X.btimesSq.Carrier) :
    (btimesSqSwap p).1.2 = p.1.1 := rfl
@[simp] theorem btimesSqSwap_btimesSqSwap {X : BiindexedSet.{u}} (p : X.btimesSq.Carrier) :
    btimesSqSwap (btimesSqSwap p) = p := btimesSq_carrier_ext rfl rfl
@[simp] theorem btimesSqSwap_biiPair (P : Preoperad.{u}) {m n : ℕ} (a b : P.Hom m n) :
    btimesSqSwap (P.biiPair a b) = P.biiPair b a := btimesSq_carrier_ext rfl rfl

/-- Heterogeneous equality criterion for `P.biiPair` across distinct arity expressions. -/
theorem biiPair_eq_iff_heq (P : Preoperad.{u}) {m₁ n₁ m₂ n₂ : ℕ}
    {a₁ b₁ : P.Hom m₁ n₁} {a₂ b₂ : P.Hom m₂ n₂} :
    P.biiPair a₁ b₁ = P.biiPair a₂ b₂ ↔ m₁ = m₂ ∧ n₁ = n₂ ∧ HEq a₁ a₂ ∧ HEq b₁ b₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hm, hn, ha, hb⟩ ↦ by subst hm hn; cases ha; cases hb; rfl⟩
  rcases (P.biiMk_eq_iff).mp (congrArg (fun q ↦ q.1.1) h) with ⟨hm, hn, ha⟩
  rcases (P.biiMk_eq_iff).mp (congrArg (fun q ↦ q.1.2) h) with ⟨_, _, hb⟩
  exact ⟨hm, hn, ha, hb⟩

@[simp] theorem biiPair_castHom (P : Preoperad.{u}) {m m' n n' : ℕ} (hm : m = m') (hn : n = n')
    (a b : P.Hom m n) : P.biiPair (P.castHom hm hn a) (P.castHom hm hn b) = P.biiPair a b := by
  subst hm hn; rfl
private theorem src_mul_toBiindexedSet (P : Preoperad.{u}) (x y : P.toBiindexedSet.Carrier) :
    P.toBiindexedSet.src (x * y) = P.toBiindexedSet.src x + P.toBiindexedSet.src y := by
  rcases x with ⟨_, _, _⟩; rcases y with ⟨_, _, _⟩; rfl
private theorem tgt_mul_toBiindexedSet (P : Preoperad.{u}) (x y : P.toBiindexedSet.Carrier) :
    P.toBiindexedSet.tgt (x * y) = P.toBiindexedSet.tgt x + P.toBiindexedSet.tgt y := by
  rcases x with ⟨_, _, _⟩; rcases y with ⟨_, _, _⟩; rfl

/-- Two-sided identity padding `(u, v) ↦ (id_l ⊠ u ⊠ id_r, id_l ⊠ v ⊠ id_r)` on
`P.toBiindexedSet.btimesSq.Carrier`, expressed via the strict monoid structure on
`P.toBiindexedSet.Carrier`. -/
def padBiiPair (P : Preoperad.{u}) (l r : ℕ) (p : P.toBiindexedSet.btimesSq.Carrier) :
    P.toBiindexedSet.btimesSq.Carrier :=
  BiindexedSet.btimesMk
    (P.biiMk (P.id l) * p.1.1 * P.biiMk (P.id r))
    (P.biiMk (P.id l) * p.1.2 * P.biiMk (P.id r))
    (by simp [src_mul_toBiindexedSet, p.2.1]) (by simp [tgt_mul_toBiindexedSet, p.2.2])

theorem padBiiPair_def (P : Preoperad.{u}) (l r : ℕ) (p : P.toBiindexedSet.btimesSq.Carrier) :
    (padBiiPair P l r p).1.1 = P.biiMk (P.id l) * p.1.1 * P.biiMk (P.id r) ∧
      (padBiiPair P l r p).1.2 = P.biiMk (P.id l) * p.1.2 * P.biiMk (P.id r) := ⟨rfl, rfl⟩
@[simp] theorem padBiiPair_fst (P : Preoperad.{u}) (l r : ℕ)
    (p : P.toBiindexedSet.btimesSq.Carrier) :
    (padBiiPair P l r p).1.1 = P.biiMk (P.id l) * p.1.1 * P.biiMk (P.id r) := rfl
@[simp] theorem padBiiPair_snd (P : Preoperad.{u}) (l r : ℕ)
    (p : P.toBiindexedSet.btimesSq.Carrier) :
    (padBiiPair P l r p).1.2 = P.biiMk (P.id l) * p.1.2 * P.biiMk (P.id r) := rfl
@[simp] theorem padBiiPair_biiPair (P : Preoperad.{u}) (l r : ℕ) {m n : ℕ} (a b : P.Hom m n) :
    padBiiPair P l r (P.biiPair a b) =
      P.biiPair (P.boxtimes (P.boxtimes (P.id l) a) (P.id r))
        (P.boxtimes (P.boxtimes (P.id l) b) (P.id r)) := btimesSq_carrier_ext rfl rfl
@[simp] theorem padBiiPair_zero_zero (P : Preoperad.{u})
    (p : P.toBiindexedSet.btimesSq.Carrier) : padBiiPair P 0 0 p = p := by
  apply btimesSq_carrier_ext <;> simp [← Preoperad.one_toBiindexedSet_eq]

/-- Padding `P.biiPair a b` on the left by `P.id 0` and on the right by `P.id r` yields
`P.biiPair (P.boxtimes a (P.id r)) (P.boxtimes b (P.id r))`. -/
theorem biiPair_id_zero_boxtimes_pad (P : Preoperad.{u}) (r : ℕ) {m n : ℕ} (a b : P.Hom m n) :
    P.biiPair (P.boxtimes (P.boxtimes (P.id 0) a) (P.id r))
      (P.boxtimes (P.boxtimes (P.id 0) b) (P.id r)) =
      P.biiPair (P.boxtimes a (P.id r)) (P.boxtimes b (P.id r)) := by
  apply btimesSq_carrier_ext <;>
    simp [← Preoperad.mul_biiMk, ← Preoperad.one_toBiindexedSet_eq]

/-- Right-padding specialization `padBiiPair P 0 r (P.biiPair a b)`. -/
theorem padBiiPair_zero_left_biiPair (P : Preoperad.{u}) (r : ℕ) {m n : ℕ}
    (a b : P.Hom m n) : padBiiPair P 0 r (P.biiPair a b) =
      P.biiPair (P.boxtimes a (P.id r)) (P.boxtimes b (P.id r)) :=
  (padBiiPair_biiPair P 0 r a b).trans (biiPair_id_zero_boxtimes_pad P r a b)
/-- Left-padding specialization `padBiiPair P l 0 (P.biiPair a b)`. -/
theorem padBiiPair_zero_right_biiPair (P : Preoperad.{u}) (l : ℕ) {m n : ℕ}
    (a b : P.Hom m n) : padBiiPair P l 0 (P.biiPair a b) =
      P.biiPair (P.boxtimes (P.id l) a) (P.boxtimes (P.id l) b) := by
  rw [padBiiPair_biiPair, P.boxtimes_id_zero, P.boxtimes_id_zero]
@[simp] theorem padBiiPair_padBiiPair (P : Preoperad.{u}) (l' r' l r : ℕ)
    (p : P.toBiindexedSet.btimesSq.Carrier) :
    padBiiPair P l' r' (padBiiPair P l r p) = padBiiPair P (l' + l) (r + r') p := by
  apply btimesSq_carrier_ext <;>
  · simp only [padBiiPair_fst, padBiiPair_snd, mul_assoc, P.mul_biiMk, P.id_boxtimes_id]
    rw [← mul_assoc, P.mul_biiMk, P.id_boxtimes_id]
@[simp] theorem btimesSqSwap_padBiiPair (P : Preoperad.{u}) (l r : ℕ)
    (p : P.toBiindexedSet.btimesSq.Carrier) :
    btimesSqSwap (padBiiPair P l r p) = padBiiPair P l r (btimesSqSwap p) :=
  btimesSq_carrier_ext rfl rfl

/-! ### Multiplicative congruences on preoperads -/

/-- A congruence relation on a preoperad `P`, represented as a subset `R` of the fibered square
`P ⊠_bii P` that forms an equivalence relation on each morphism space `P(m, n)` and is stable
under categorical composition on the left and on the right. -/
structure IsPreoperadCongruence (P : Preoperad.{u})
    (R : Set P.toBiindexedSet.btimesSq.Carrier) : Prop where
  /-- Reflexivity on every morphism space `P(m, n)`. -/
  refl : ∀ {m n : ℕ} (x : P.Hom m n), P.biiPair x x ∈ R
  /-- Symmetry on every morphism space `P(m, n)`. -/
  symm : ∀ {m n : ℕ} {x y : P.Hom m n}, P.biiPair x y ∈ R → P.biiPair y x ∈ R
  /-- Transitivity on every morphism space `P(m, n)`. -/
  trans : ∀ {m n : ℕ} {x y z : P.Hom m n},
    P.biiPair x y ∈ R → P.biiPair y z ∈ R → P.biiPair x z ∈ R
  /-- Stability under precomposition `f · g ≡ f · g'`. -/
  comp_left : ∀ {m n o : ℕ} (f : P.Hom m n) {g g' : P.Hom n o},
    P.biiPair g g' ∈ R → P.biiPair (P.comp f g) (P.comp f g') ∈ R
  /-- Stability under postcomposition `f · g ≡ f' · g`. -/
  comp_right : ∀ {m n o : ℕ} {f f' : P.Hom m n} (g : P.Hom n o),
    P.biiPair f f' ∈ R → P.biiPair (P.comp f g) (P.comp f' g) ∈ R

theorem IsPreoperadCongruence_def (P : Preoperad.{u})
    (R : Set P.toBiindexedSet.btimesSq.Carrier) :
    IsPreoperadCongruence P R ↔
      (∀ {m n : ℕ} (x : P.Hom m n), P.biiPair x x ∈ R) ∧
      (∀ {m n : ℕ} {x y : P.Hom m n}, P.biiPair x y ∈ R → P.biiPair y x ∈ R) ∧
      (∀ {m n : ℕ} {x y z : P.Hom m n},
        P.biiPair x y ∈ R → P.biiPair y z ∈ R → P.biiPair x z ∈ R) ∧
      (∀ {m n o : ℕ} (f : P.Hom m n) {g g' : P.Hom n o},
        P.biiPair g g' ∈ R → P.biiPair (P.comp f g) (P.comp f g') ∈ R) ∧
      (∀ {m n o : ℕ} {f f' : P.Hom m n} (g : P.Hom n o),
        P.biiPair f f' ∈ R → P.biiPair (P.comp f g) (P.comp f' g) ∈ R) :=
  ⟨fun h ↦ ⟨h.refl, h.symm, h.trans, h.comp_left, h.comp_right⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

namespace IsPreoperadCongruence

section
variable {P : Preoperad.{u}} {R : Set P.toBiindexedSet.btimesSq.Carrier}

/-- Simultaneous compatibility of a preoperad congruence with composition: `f ≡ f'` and `g ≡ g'`
imply `f · g ≡ f' · g'`. -/
theorem comp (hR : IsPreoperadCongruence P R) {m n o : ℕ} {f f' : P.Hom m n} {g g' : P.Hom n o}
    (hf : P.biiPair f f' ∈ R) (hg : P.biiPair g g' ∈ R) :
    P.biiPair (P.comp f g) (P.comp f' g') ∈ R :=
  hR.trans (hR.comp_right g hf) (hR.comp_left f' hg)

/-- Equivalence relation on `P.Hom m n` induced by a preoperad congruence `R`. -/
theorem equivalence (hR : IsPreoperadCongruence P R) (m n : ℕ) :
    Equivalence (fun a b : P.Hom m n ↦ P.biiPair a b ∈ R) :=
  ⟨hR.refl, hR.symm, hR.trans⟩

/-- Symmetry of a preoperad congruence under `btimesSqSwap` on `P ⊠_bii P`. -/
theorem swap_mem (hR : IsPreoperadCongruence P R) {p : P.toBiindexedSet.btimesSq.Carrier}
    (hp : p ∈ R) : btimesSqSwap p ∈ R := by
  rcases P.exists_biiPair p with ⟨_, _, a, b, rfl⟩
  rw [btimesSqSwap_biiPair]
  exact hR.symm hp

end

end IsPreoperadCongruence

/-- A multiplicative congruence relation on a preoperad `P`: a preoperad congruence relation `R`
satisfying `id_l ⊠ a ⊠ id_r ≡ id_l ⊠ b ⊠ id_r` for all `l, r : ℕ` whenever `a ≡ b`. -/
structure IsMultiplicativeCongruence (P : Preoperad.{u})
    (R : Set P.toBiindexedSet.btimesSq.Carrier) : Prop where
  /-- Underlying categorical congruence relation on `P`. -/
  toCongruence : IsPreoperadCongruence P R
  /-- Two-sided identity padding `id_l ⊠ a ⊠ id_r ≡ id_l ⊠ b ⊠ id_r`. -/
  pad_id : ∀ (l r : ℕ) {m n : ℕ} {a b : P.Hom m n}, P.biiPair a b ∈ R →
    P.biiPair (P.boxtimes (P.boxtimes (P.id l) a) (P.id r))
      (P.boxtimes (P.boxtimes (P.id l) b) (P.id r)) ∈ R

theorem IsMultiplicativeCongruence_def (P : Preoperad.{u})
    (R : Set P.toBiindexedSet.btimesSq.Carrier) :
    IsMultiplicativeCongruence P R ↔
      IsPreoperadCongruence P R ∧
      ∀ (l r : ℕ) {m n : ℕ} {a b : P.Hom m n}, P.biiPair a b ∈ R →
        P.biiPair (P.boxtimes (P.boxtimes (P.id l) a) (P.id r))
          (P.boxtimes (P.boxtimes (P.id l) b) (P.id r)) ∈ R :=
  ⟨fun h ↦ ⟨h.toCongruence, h.pad_id⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

namespace IsMultiplicativeCongruence

section
variable {P : Preoperad.{u}} {R : Set P.toBiindexedSet.btimesSq.Carrier}

/-- Reflexivity of a multiplicative congruence on `P(m, n)`. -/
theorem refl (hR : IsMultiplicativeCongruence P R) {m n : ℕ} (x : P.Hom m n) :
    P.biiPair x x ∈ R := hR.toCongruence.refl x

/-- Symmetry of a multiplicative congruence on `P(m, n)`. -/
theorem symm (hR : IsMultiplicativeCongruence P R) {m n : ℕ} {x y : P.Hom m n}
    (h : P.biiPair x y ∈ R) : P.biiPair y x ∈ R := hR.toCongruence.symm h

/-- Transitivity of a multiplicative congruence on `P(m, n)`. -/
theorem trans (hR : IsMultiplicativeCongruence P R) {m n : ℕ} {x y z : P.Hom m n}
    (h₁ : P.biiPair x y ∈ R) (h₂ : P.biiPair y z ∈ R) : P.biiPair x z ∈ R :=
  hR.toCongruence.trans h₁ h₂

/-- Stability of a multiplicative congruence under precomposition. -/
theorem comp_left (hR : IsMultiplicativeCongruence P R) {m n o : ℕ} (f : P.Hom m n)
    {g g' : P.Hom n o} (h : P.biiPair g g' ∈ R) :
    P.biiPair (P.comp f g) (P.comp f g') ∈ R := hR.toCongruence.comp_left f h

/-- Stability of a multiplicative congruence under postcomposition. -/
theorem comp_right (hR : IsMultiplicativeCongruence P R) {m n o : ℕ} {f f' : P.Hom m n}
    (g : P.Hom n o) (h : P.biiPair f f' ∈ R) :
    P.biiPair (P.comp f g) (P.comp f' g) ∈ R := hR.toCongruence.comp_right g h

/-- Compatibility of a multiplicative congruence with categorical composition in both arguments. -/
theorem comp (hR : IsMultiplicativeCongruence P R) {m n o : ℕ} {f f' : P.Hom m n}
    {g g' : P.Hom n o} (hf : P.biiPair f f' ∈ R) (hg : P.biiPair g g' ∈ R) :
    P.biiPair (P.comp f g) (P.comp f' g') ∈ R := hR.toCongruence.comp hf hg

/-- Left whiskering compatibility `id_l ⊠ a ≡ id_l ⊠ b` for a multiplicative congruence. -/
theorem id_boxtimes (hR : IsMultiplicativeCongruence P R) (l : ℕ) {m n : ℕ} {a b : P.Hom m n}
    (hab : P.biiPair a b ∈ R) :
    P.biiPair (P.boxtimes (P.id l) a) (P.boxtimes (P.id l) b) ∈ R := by
  have h := hR.pad_id l 0 hab
  rwa [P.boxtimes_id_zero, P.boxtimes_id_zero] at h

/-- Right whiskering compatibility `a ⊠ id_r ≡ b ⊠ id_r` for a multiplicative congruence. -/
theorem boxtimes_id (hR : IsMultiplicativeCongruence P R) (r : ℕ) {m n : ℕ} {a b : P.Hom m n}
    (hab : P.biiPair a b ∈ R) :
    P.biiPair (P.boxtimes a (P.id r)) (P.boxtimes b (P.id r)) ∈ R := by
  have h := hR.pad_id 0 r hab
  rwa [biiPair_id_zero_boxtimes_pad] at h

/-- Compatibility of a multiplicative congruence with the monoidal product `⊠` in both arguments:
`x ≡ y` and `x' ≡ y'` imply `x ⊠ x' ≡ y ⊠ y'`. -/
theorem boxtimes (hR : IsMultiplicativeCongruence P R) {m n m' n' : ℕ}
    {x y : P.Hom m n} {x' y' : P.Hom m' n'}
    (hxy : P.biiPair x y ∈ R) (hx'y' : P.biiPair x' y' ∈ R) :
    P.biiPair (P.boxtimes x x') (P.boxtimes y y') ∈ R := by
  rw [← P.comp_boxtimes_id_id_boxtimes x x', ← P.comp_boxtimes_id_id_boxtimes y y']
  exact hR.comp (hR.boxtimes_id m' hxy) (hR.id_boxtimes n hx'y')

/-- Right-argument compatibility `x ⊠ x' ≡ x ⊠ y'` of a multiplicative congruence. -/
theorem boxtimes_left (hR : IsMultiplicativeCongruence P R) {m n m' n' : ℕ}
    (x : P.Hom m n) {x' y' : P.Hom m' n'} (hx'y' : P.biiPair x' y' ∈ R) :
    P.biiPair (P.boxtimes x x') (P.boxtimes x y') ∈ R :=
  hR.boxtimes (hR.refl x) hx'y'

/-- Left-argument compatibility `x ⊠ x' ≡ y ⊠ x'` of a multiplicative congruence. -/
theorem boxtimes_right (hR : IsMultiplicativeCongruence P R) {m n m' n' : ℕ}
    {x y : P.Hom m n} (hxy : P.biiPair x y ∈ R) (x' : P.Hom m' n') :
    P.biiPair (P.boxtimes x x') (P.boxtimes y x') ∈ R :=
  hR.boxtimes hxy (hR.refl x')

/-- Compatibility of a multiplicative congruence with iterated monoidal powers `tensorPow`. -/
theorem tensorPow (hR : IsMultiplicativeCongruence P R) (a : ℕ) {m n : ℕ} {x y : P.Hom m n}
    (hxy : P.biiPair x y ∈ R) : P.biiPair (P.tensorPow a x) (P.tensorPow a y) ∈ R := by
  induction a with
  | zero => exact hR.refl (P.id 0)
  | succ a ih => exact hR.boxtimes ih hxy

/-- Stability of a multiplicative congruence under `padBiiPair` on `P ⊠_bii P`. -/
theorem padBiiPair_mem (hR : IsMultiplicativeCongruence P R) (l r : ℕ)
    {p : P.toBiindexedSet.btimesSq.Carrier} (hp : p ∈ R) : padBiiPair P l r p ∈ R := by
  rcases P.exists_biiPair p with ⟨_, _, a, b, rfl⟩
  rw [padBiiPair_biiPair]
  exact hR.pad_id l r hp

/-- Construct a multiplicative congruence from a preoperad congruence closed under `boxtimes`. -/
theorem of_boxtimes (hC : IsPreoperadCongruence P R)
    (hbox : ∀ {m n m' n' : ℕ} {x y : P.Hom m n} {x' y' : P.Hom m' n'},
      P.biiPair x y ∈ R → P.biiPair x' y' ∈ R →
        P.biiPair (P.boxtimes x x') (P.boxtimes y y') ∈ R) :
    IsMultiplicativeCongruence P R :=
  ⟨hC, by intro l r _ _ _ _ hab; exact hbox (hbox (hC.refl (P.id l)) hab) (hC.refl (P.id r))⟩

end

end IsMultiplicativeCongruence

/-! ### Categorical `HomRel` and monoidal quotient bridge -/

/-- Categorical morphism relation on `P.Obj` corresponding to a subset `R` of `P ⊠_bii P`. -/
def toHomRel (P : Preoperad.{u}) (R : Set P.toBiindexedSet.btimesSq.Carrier) : HomRel P.Obj :=
  fun _ _ f g ↦ P.biiPair f g ∈ R

theorem toHomRel_def (P : Preoperad.{u}) (R : Set P.toBiindexedSet.btimesSq.Carrier) :
    toHomRel P R = fun _ _ f g ↦ P.biiPair f g ∈ R := rfl
@[simp] theorem toHomRel_iff (P : Preoperad.{u}) (R : Set P.toBiindexedSet.btimesSq.Carrier)
    {a b : P.Obj} (f g : a ⟶ b) : toHomRel P R f g ↔ P.biiPair f g ∈ R := Iff.rfl

/-- Every `IsPreoperadCongruence P R` induces `CategoryTheory.Congruence (toHomRel P R)`. -/
theorem IsPreoperadCongruence.congruence_toHomRel {P : Preoperad.{u}}
    {R : Set P.toBiindexedSet.btimesSq.Carrier} (hR : IsPreoperadCongruence P R) :
    CategoryTheory.Congruence (toHomRel P R) where
  comp_left := by intro _ _ _ f _ _ hg; exact hR.comp_left f hg
  comp_right := by intro _ _ _ _ _ g hf; exact hR.comp_right g hf
  equivalence := ⟨hR.refl, hR.symm, hR.trans⟩

/-- Equivalence between `IsPreoperadCongruence P R` and
`CategoryTheory.Congruence (toHomRel P R)`. -/
theorem isPreoperadCongruence_iff_congruence_toHomRel (P : Preoperad.{u})
    (R : Set P.toBiindexedSet.btimesSq.Carrier) :
    IsPreoperadCongruence P R ↔ CategoryTheory.Congruence (toHomRel P R) := by
  refine ⟨IsPreoperadCongruence.congruence_toHomRel, fun h ↦ ?_⟩
  exact
    { refl := by intro m n x; exact (h.equivalence (X := ⟨m⟩) (Y := ⟨n⟩)).refl x
      symm := by intro m n _ _ hxy; exact (h.equivalence (X := ⟨m⟩) (Y := ⟨n⟩)).symm hxy
      trans := by intro m n _ _ _ h₁ h₂; exact (h.equivalence (X := ⟨m⟩) (Y := ⟨n⟩)).trans h₁ h₂
      comp_left := by
        intro m n o f g g' hg
        exact @CategoryTheory.HomRel.comp_left P.Obj _ (toHomRel P R) h.toIsStableUnderPrecomp
          ⟨m⟩ ⟨n⟩ ⟨o⟩ f g g' hg
      comp_right := by
        intro m n o f f' g hf
        exact @CategoryTheory.HomRel.comp_right P.Obj _ (toHomRel P R) h.toIsStableUnderPostcomp
          ⟨m⟩ ⟨n⟩ ⟨o⟩ f f' g hf }

/-- Every `IsMultiplicativeCongruence P R` induces `CategoryTheory.Congruence (toHomRel P R)`. -/
theorem IsMultiplicativeCongruence.congruence_toHomRel {P : Preoperad.{u}}
    {R : Set P.toBiindexedSet.btimesSq.Carrier} (hR : IsMultiplicativeCongruence P R) :
    CategoryTheory.Congruence (toHomRel P R) :=
  hR.toCongruence.congruence_toHomRel

/-- Every `IsMultiplicativeCongruence P R` induces `HomRel.IsMonoidal (toHomRel P R)`. -/
theorem IsMultiplicativeCongruence.isMonoidal_toHomRel {P : Preoperad.{u}}
    {R : Set P.toBiindexedSet.btimesSq.Carrier} (hR : IsMultiplicativeCongruence P R) :
    (toHomRel P R).IsMonoidal where
  whiskerLeft X _ _ _ _ h := hR.id_boxtimes X.val h
  whiskerRight Z h := hR.boxtimes_id Z.val h

/-- Characterization of `IsMultiplicativeCongruence P R` as a monoidal categorical congruence on
`P.Obj`. -/
theorem isMultiplicativeCongruence_iff_congruence_and_isMonoidal (P : Preoperad.{u})
    (R : Set P.toBiindexedSet.btimesSq.Carrier) :
    IsMultiplicativeCongruence P R ↔
      CategoryTheory.Congruence (toHomRel P R) ∧ (toHomRel P R).IsMonoidal := by
  refine ⟨fun hR ↦ ⟨hR.congruence_toHomRel, hR.isMonoidal_toHomRel⟩, ?_⟩
  rintro ⟨hC, hM⟩
  refine ⟨(isPreoperadCongruence_iff_congruence_toHomRel P R).mpr hC, ?_⟩
  intro l r m n a b hab
  have hl := @HomRel.IsMonoidal.whiskerLeft P.Obj _ _ (toHomRel P R) hM ⟨l⟩ ⟨m⟩ ⟨n⟩ a b hab
  exact @HomRel.IsMonoidal.whiskerRight P.Obj _ _ (toHomRel P R) hM ⟨l + m⟩ ⟨l + n⟩ _ _ ⟨r⟩ hl

/-! ### Factor preoperad and universal property -/

private lemma quot_mk_heq_of_heq {P : Preoperad.{u}} {R : Set P.toBiindexedSet.btimesSq.Carrier}
    {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) {u : P.Hom m₁ n₁} {v : P.Hom m₂ n₂}
    (huv : HEq u v) :
    HEq (Quot.mk (fun a b : P.Hom m₁ n₁ ↦ P.biiPair a b ∈ R) u)
      (Quot.mk (fun a b : P.Hom m₂ n₂ ↦ P.biiPair a b ∈ R) v) := by
  subst hm hn; cases huv; rfl

/-- The factor preoperad `P / R` of a preoperad `P` modulo a multiplicative congruence `R`, with
morphism spaces `(P / R)(m, n) = Quot (fun a b : P.Hom m n ↦ P.biiPair a b ∈ R)` independent of
the proof `hR`. -/
def factorPreoperad (P : Preoperad.{u}) (R : Set P.toBiindexedSet.btimesSq.Carrier)
    (hR : IsMultiplicativeCongruence P R) : Preoperad.{u} where
  Hom m n := Quot (fun a b : P.Hom m n ↦ P.biiPair a b ∈ R)
  id m := Quot.mk _ (P.id m)
  comp x y :=
    Quot.liftOn x
      (fun u ↦ Quot.liftOn y (fun v ↦ Quot.mk _ (P.comp u v))
        (by intro _ _ hv; exact Quot.sound (hR.comp_left u hv)))
      (by intro _ _ hu; refine Quot.inductionOn y fun v ↦ Quot.sound (hR.comp_right v hu))
  boxtimes x x' :=
    Quot.liftOn x
      (fun u ↦ Quot.liftOn x' (fun u' ↦ Quot.mk _ (P.boxtimes u u'))
        (by intro _ _ hu'; exact Quot.sound (hR.boxtimes_left u hu')))
      (by intro _ _ hu; refine Quot.inductionOn x' fun u' ↦ Quot.sound (hR.boxtimes_right hu u'))
  id_comp f := by refine Quot.inductionOn f fun u ↦ congrArg (Quot.mk _) (P.id_comp u)
  comp_id f := by refine Quot.inductionOn f fun u ↦ congrArg (Quot.mk _) (P.comp_id u)
  comp_assoc f g h := by
    refine Quot.inductionOn f fun u ↦ Quot.inductionOn g fun v ↦ Quot.inductionOn h fun w ↦
      congrArg (Quot.mk _) (P.comp_assoc u v w)
  id_boxtimes_id m m' := by exact congrArg (Quot.mk _) (P.id_boxtimes_id m m')
  boxtimes_comp u v u' v' := by
    refine Quot.inductionOn u fun a ↦ Quot.inductionOn v fun b ↦
      Quot.inductionOn u' fun a' ↦ Quot.inductionOn v' fun b' ↦
        congrArg (Quot.mk _) (P.boxtimes_comp a b a' b')
  boxtimes_assoc_heq {m₁ n₁ m₂ n₂ m₃ n₃} x₁ x₂ x₃ := by
    refine Quot.inductionOn x₁ fun u₁ ↦ Quot.inductionOn x₂ fun u₂ ↦ Quot.inductionOn x₃ fun u₃ ↦
      quot_mk_heq_of_heq (Nat.add_assoc m₁ m₂ m₃) (Nat.add_assoc n₁ n₂ n₃)
        (P.boxtimes_assoc_heq u₁ u₂ u₃)
  id_zero_boxtimes_heq {m n} x := by
    refine Quot.inductionOn x fun u ↦
      quot_mk_heq_of_heq (Nat.zero_add m) (Nat.zero_add n) (P.id_zero_boxtimes_heq u)
  boxtimes_id_zero x := by
    refine Quot.inductionOn x fun u ↦ congrArg (Quot.mk _) (P.boxtimes_id_zero u)

theorem factorPreoperad_hom_def (P : Preoperad.{u}) (R : Set P.toBiindexedSet.btimesSq.Carrier)
    (hR : IsMultiplicativeCongruence P R) (m n : ℕ) :
    (factorPreoperad P R hR).Hom m n = Quot (fun a b : P.Hom m n ↦ P.biiPair a b ∈ R) := rfl

/-- Equality of congruence subsets yields literal equality of factor preoperads. -/
theorem factorPreoperad_congr {P : Preoperad.{u}} {R₁ R₂ : Set P.toBiindexedSet.btimesSq.Carrier}
    (h₁ : IsMultiplicativeCongruence P R₁) (h₂ : IsMultiplicativeCongruence P R₂)
    (hEq : R₁ = R₂) : factorPreoperad P R₁ h₁ = factorPreoperad P R₂ h₂ := by
  subst hEq; rfl

/-- The canonical factor morphism `\uprho_{P, R} : P → P / R` sending each morphism `x` to its
equivalence class `[x]`. -/
def factorPreoperadHom (P : Preoperad.{u}) (R : Set P.toBiindexedSet.btimesSq.Carrier)
    (hR : IsMultiplicativeCongruence P R) : PreoperadHom P (factorPreoperad P R hR) where
  map x := Quot.mk _ x
  map_id _ := by rfl
  map_comp _ _ := by rfl
  map_boxtimes _ _ := by rfl

theorem factorPreoperadHom_map_def (P : Preoperad.{u}) (R : Set P.toBiindexedSet.btimesSq.Carrier)
    (hR : IsMultiplicativeCongruence P R) {m n : ℕ} (x : P.Hom m n) :
    (factorPreoperadHom P R hR).map x =
      Quot.mk (fun a b : P.Hom m n ↦ P.biiPair a b ∈ R) x := rfl

/-- Two morphisms in `P(m, n)` have the same image in `factorPreoperad P R hR` if and only if
their pair belongs to the multiplicative congruence `R`. -/
@[simp] theorem factorPreoperadHom_map_eq_iff {P : Preoperad.{u}}
    {R : Set P.toBiindexedSet.btimesSq.Carrier} (hR : IsMultiplicativeCongruence P R)
    {m n : ℕ} {a b : P.Hom m n} :
    (factorPreoperadHom P R hR).map a = (factorPreoperadHom P R hR).map b ↔ P.biiPair a b ∈ R :=
  (hR.toCongruence.equivalence m n).quot_mk_eq_iff a b

/-- Related morphisms in `R` become equal under `factorPreoperadHom P R hR`. -/
theorem factorPreoperadHom_sound {P : Preoperad.{u}} {R : Set P.toBiindexedSet.btimesSq.Carrier}
    (hR : IsMultiplicativeCongruence P R) {m n : ℕ} {a b : P.Hom m n} (hab : P.biiPair a b ∈ R) :
    (factorPreoperadHom P R hR).map a = (factorPreoperadHom P R hR).map b :=
  Quot.sound hab

/-- Surjectivity of `factorPreoperadHom P R hR` on every `(m, n)`-morphism space. -/
theorem factorPreoperadHom_surjective (P : Preoperad.{u})
    (R : Set P.toBiindexedSet.btimesSq.Carrier) (hR : IsMultiplicativeCongruence P R) (m n : ℕ) :
    Function.Surjective (@PreoperadHom.map _ _ (factorPreoperadHom P R hR) m n) :=
  Quot.exists_rep

/-- Quotient induction principle for morphisms of `factorPreoperad P R hR`. -/
theorem factorPreoperad_ind {P : Preoperad.{u}} {R : Set P.toBiindexedSet.btimesSq.Carrier}
    {hR : IsMultiplicativeCongruence P R} {m n : ℕ}
    {motive : (factorPreoperad P R hR).Hom m n → Prop}
    (h : ∀ a : P.Hom m n, motive ((factorPreoperadHom P R hR).map a))
    (x : (factorPreoperad P R hR).Hom m n) : motive x :=
  Quot.inductionOn x h

/-- Universal preoperad factorization through `factorPreoperad P R hR` for a morphism `φ : P → Q`
identifying `R`-related morphisms. -/
def liftFactorPreoperad {P : Preoperad.{u}} {Q : Preoperad.{v}}
    (R : Set P.toBiindexedSet.btimesSq.Carrier) (hR : IsMultiplicativeCongruence P R)
    (φ : PreoperadHom P Q)
    (hφ : ∀ {m n : ℕ} {a b : P.Hom m n}, P.biiPair a b ∈ R → φ.map a = φ.map b) :
    PreoperadHom (factorPreoperad P R hR) Q where
  map x := Quot.liftOn x (fun a ↦ φ.map a) (by intro _ _ hab; exact hφ hab)
  map_id m := by exact φ.map_id m
  map_comp u v := by refine Quot.inductionOn u fun a ↦ Quot.inductionOn v fun b ↦ φ.map_comp a b
  map_boxtimes u u' := by
    refine Quot.inductionOn u fun a ↦ Quot.inductionOn u' fun a' ↦ φ.map_boxtimes a a'

theorem liftFactorPreoperad_def {P : Preoperad.{u}} {Q : Preoperad.{v}}
    (R : Set P.toBiindexedSet.btimesSq.Carrier) (hR : IsMultiplicativeCongruence P R)
    (φ : PreoperadHom P Q)
    (hφ : ∀ {m n : ℕ} {a b : P.Hom m n}, P.biiPair a b ∈ R → φ.map a = φ.map b)
    {m n : ℕ} (x : (factorPreoperad P R hR).Hom m n) :
    (liftFactorPreoperad R hR φ hφ).map x = Quot.liftOn x (fun a ↦ φ.map a) (fun _ _ ↦ hφ) := rfl
@[simp] theorem liftFactorPreoperad_map_mk {P : Preoperad.{u}} {Q : Preoperad.{v}}
    (R : Set P.toBiindexedSet.btimesSq.Carrier) (hR : IsMultiplicativeCongruence P R)
    (φ : PreoperadHom P Q)
    (hφ : ∀ {m n : ℕ} {a b : P.Hom m n}, P.biiPair a b ∈ R → φ.map a = φ.map b)
    {m n : ℕ} (a : P.Hom m n) :
    (liftFactorPreoperad R hR φ hφ).map ((factorPreoperadHom P R hR).map a) = φ.map a := rfl
@[simp] theorem liftFactorPreoperad_spec {P : Preoperad.{u}} {Q : Preoperad.{v}}
    (R : Set P.toBiindexedSet.btimesSq.Carrier) (hR : IsMultiplicativeCongruence P R)
    (φ : PreoperadHom P Q)
    (hφ : ∀ {m n : ℕ} {a b : P.Hom m n}, P.biiPair a b ∈ R → φ.map a = φ.map b) :
    (factorPreoperadHom P R hR).seq (liftFactorPreoperad R hR φ hφ) = φ := by ext; rfl

/-- Epimorphism property of `factorPreoperadHom P R hR` for preoperad morphisms. -/
theorem factorPreoperadHom_hom_ext {P : Preoperad.{u}} {Q : Preoperad.{v}}
    {R : Set P.toBiindexedSet.btimesSq.Carrier} {hR : IsMultiplicativeCongruence P R}
    {ψ₁ ψ₂ : PreoperadHom (factorPreoperad P R hR) Q}
    (h : (factorPreoperadHom P R hR).seq ψ₁ = (factorPreoperadHom P R hR).seq ψ₂) : ψ₁ = ψ₂ := by
  ext m n x
  exact Quot.inductionOn x fun a ↦ congrArg (fun χ : PreoperadHom P Q ↦ χ.map a) h

/-- Uniqueness of the factorization through `factorPreoperad P R hR`. -/
theorem liftFactorPreoperad_unique {P : Preoperad.{u}} {Q : Preoperad.{v}}
    (R : Set P.toBiindexedSet.btimesSq.Carrier) (hR : IsMultiplicativeCongruence P R)
    (φ : PreoperadHom P Q)
    (hφ : ∀ {m n : ℕ} {a b : P.Hom m n}, P.biiPair a b ∈ R → φ.map a = φ.map b)
    {ψ : PreoperadHom (factorPreoperad P R hR) Q}
    (hψ : (factorPreoperadHom P R hR).seq ψ = φ) : ψ = liftFactorPreoperad R hR φ hφ :=
  factorPreoperadHom_hom_ext (hψ.trans (liftFactorPreoperad_spec R hR φ hφ).symm)

/-- Existence and uniqueness of the preoperad factorization through `factorPreoperad P R hR`. -/
theorem existsUnique_factorPreoperad_lift {P : Preoperad.{u}} {Q : Preoperad.{v}}
    (R : Set P.toBiindexedSet.btimesSq.Carrier) (hR : IsMultiplicativeCongruence P R)
    (φ : PreoperadHom P Q)
    (hφ : ∀ {m n : ℕ} {a b : P.Hom m n}, P.biiPair a b ∈ R → φ.map a = φ.map b) :
    ∃! ψ : PreoperadHom (factorPreoperad P R hR) Q, (factorPreoperadHom P R hR).seq ψ = φ :=
  ⟨liftFactorPreoperad R hR φ hφ, liftFactorPreoperad_spec R hR φ hφ,
    fun _ hψ ↦ liftFactorPreoperad_unique R hR φ hφ hψ⟩

/-- Canonical functor from `(factorPreoperad P R hR).Obj` to Mathlib's quotient category
`CategoryTheory.Quotient (toHomRel P R)`. -/
def factorObjToQuotientFunctor (P : Preoperad.{u}) (R : Set P.toBiindexedSet.btimesSq.Carrier)
    (hR : IsMultiplicativeCongruence P R) :
    CategoryTheory.Functor (factorPreoperad P R hR).Obj
      (CategoryTheory.Quotient (toHomRel P R)) where
  obj a := (CategoryTheory.Quotient.functor (toHomRel P R)).obj ⟨a.val⟩
  map f :=
    Quot.liftOn f (fun u ↦ (CategoryTheory.Quotient.functor (toHomRel P R)).map u)
      (by intro _ _ hu; exact CategoryTheory.Quotient.sound (toHomRel P R) hu)
  map_id _ := by rfl
  map_comp f g := by refine Quot.inductionOn f fun _ ↦ Quot.inductionOn g fun _ ↦ rfl

theorem factorObjToQuotientFunctor_obj_def (P : Preoperad.{u})
    (R : Set P.toBiindexedSet.btimesSq.Carrier) (hR : IsMultiplicativeCongruence P R)
    (a : (factorPreoperad P R hR).Obj) :
    (factorObjToQuotientFunctor P R hR).obj a =
      (CategoryTheory.Quotient.functor (toHomRel P R)).obj ⟨a.val⟩ := rfl
@[simp] theorem factorObjToQuotientFunctor_map_mk (P : Preoperad.{u})
    (R : Set P.toBiindexedSet.btimesSq.Carrier) (hR : IsMultiplicativeCongruence P R)
    {a b : (factorPreoperad P R hR).Obj} (u : P.Hom a.val b.val) :
    (factorObjToQuotientFunctor P R hR).map ((factorPreoperadHom P R hR).map u : a ⟶ b) =
      (CategoryTheory.Quotient.functor (toHomRel P R)).map
        (u : (⟨a.val⟩ : P.Obj) ⟶ ⟨b.val⟩) := rfl

/-- Canonical functor from `CategoryTheory.Quotient (toHomRel P R)` to
`(factorPreoperad P R hR).Obj`. -/
def quotientToFactorObjFunctor (P : Preoperad.{u}) (R : Set P.toBiindexedSet.btimesSq.Carrier)
    (hR : IsMultiplicativeCongruence P R) :
    CategoryTheory.Functor (CategoryTheory.Quotient (toHomRel P R))
      (factorPreoperad P R hR).Obj :=
  CategoryTheory.Quotient.lift (toHomRel P R) (factorPreoperadHom P R hR).toFunctor
    (by intro _ _ _ _ h; exact Quot.sound h)

theorem quotientToFactorObjFunctor_def (P : Preoperad.{u})
    (R : Set P.toBiindexedSet.btimesSq.Carrier) (hR : IsMultiplicativeCongruence P R) :
    quotientToFactorObjFunctor P R hR =
      CategoryTheory.Quotient.lift (toHomRel P R) (factorPreoperadHom P R hR).toFunctor
        (fun _ _ _ _ h ↦ Quot.sound h) := rfl
@[simp] theorem quotientToFactorObjFunctor_map_mk (P : Preoperad.{u})
    (R : Set P.toBiindexedSet.btimesSq.Carrier) (hR : IsMultiplicativeCongruence P R)
    {a b : P.Obj} (u : a ⟶ b) :
    (quotientToFactorObjFunctor P R hR).map
      ((CategoryTheory.Quotient.functor (toHomRel P R)).map u) =
      (factorPreoperadHom P R hR).map u := rfl

/-- Equivalence of categories between `(factorPreoperad P R hR).Obj` and
`CategoryTheory.Quotient (toHomRel P R)`. -/
def factorObjQuotientEquivalence (P : Preoperad.{u}) (R : Set P.toBiindexedSet.btimesSq.Carrier)
    (hR : IsMultiplicativeCongruence P R) :
    CategoryTheory.Equivalence (factorPreoperad P R hR).Obj
      (CategoryTheory.Quotient (toHomRel P R)) where
  functor := factorObjToQuotientFunctor P R hR
  inverse := quotientToFactorObjFunctor P R hR
  unitIso :=
    CategoryTheory.NatIso.ofComponents (fun _ ↦ CategoryTheory.Iso.refl _)
      (by
        rintro ⟨m⟩ ⟨n⟩ f
        refine Quot.inductionOn f fun u ↦ ?_
        exact ((factorPreoperad P R hR).comp_id ((factorPreoperadHom P R hR).map u)).trans
          ((factorPreoperad P R hR).id_comp ((factorPreoperadHom P R hR).map u)).symm)
  counitIso :=
    CategoryTheory.NatIso.ofComponents (fun _ ↦ CategoryTheory.Iso.refl _)
      (by
        rintro ⟨⟨m⟩⟩ ⟨⟨n⟩⟩ f
        refine Quot.inductionOn f fun u ↦ ?_
        let Q := CategoryTheory.Quotient.functor (toHomRel P R)
        change CategoryTheory.CategoryStruct.comp (Q.map (u : (⟨m⟩ : P.Obj) ⟶ ⟨n⟩))
            (CategoryTheory.CategoryStruct.id (Q.obj ⟨n⟩)) =
          CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.id (Q.obj ⟨m⟩))
            (Q.map (u : (⟨m⟩ : P.Obj) ⟶ ⟨n⟩))
        rw [CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp])
  functor_unitIso_comp := by
    rintro ⟨m⟩
    exact CategoryTheory.Category.id_comp
      (CategoryTheory.CategoryStruct.id ((CategoryTheory.Quotient.functor (toHomRel P R)).obj ⟨m⟩))

theorem factorObjQuotientEquivalence_functor (P : Preoperad.{u})
    (R : Set P.toBiindexedSet.btimesSq.Carrier) (hR : IsMultiplicativeCongruence P R) :
    (factorObjQuotientEquivalence P R hR).functor = factorObjToQuotientFunctor P R hR := rfl
theorem factorObjQuotientEquivalence_inverse (P : Preoperad.{u})
    (R : Set P.toBiindexedSet.btimesSq.Carrier) (hR : IsMultiplicativeCongruence P R) :
    (factorObjQuotientEquivalence P R hR).inverse = quotientToFactorObjFunctor P R hR := rfl

/-! ### Generated multiplicative congruence `hatSet` and `equivGenSet` -/

/-- Two-sided identity-padded symmetrization `\hat{Y}` of a relation subset `Y ⊆ P ⊠_bii P`,
consisting of all pairs `(id_l ⊠ a ⊠ id_r, id_l ⊠ b ⊠ id_r)` with `(a, b) ∈ Y` or `(b, a) ∈ Y`. -/
def hatSet (P : Preoperad.{u}) (Y : Set P.toBiindexedSet.btimesSq.Carrier) :
    Set P.toBiindexedSet.btimesSq.Carrier :=
  {q | ∃ (l r m n : ℕ) (a b : P.Hom m n),
    (P.biiPair a b ∈ Y ∨ P.biiPair b a ∈ Y) ∧
      q = P.biiPair (P.boxtimes (P.boxtimes (P.id l) a) (P.id r))
        (P.boxtimes (P.boxtimes (P.id l) b) (P.id r))}

theorem hatSet_def (P : Preoperad.{u}) (Y : Set P.toBiindexedSet.btimesSq.Carrier) :
    hatSet P Y = {q | ∃ (l r m n : ℕ) (a b : P.Hom m n),
      (P.biiPair a b ∈ Y ∨ P.biiPair b a ∈ Y) ∧
        q = P.biiPair (P.boxtimes (P.boxtimes (P.id l) a) (P.id r))
          (P.boxtimes (P.boxtimes (P.id l) b) (P.id r))} := rfl
@[simp] theorem mem_hatSet_iff (P : Preoperad.{u}) (Y : Set P.toBiindexedSet.btimesSq.Carrier)
    (q : P.toBiindexedSet.btimesSq.Carrier) :
    q ∈ hatSet P Y ↔
      ∃ (l r m n : ℕ) (a b : P.Hom m n),
        (P.biiPair a b ∈ Y ∨ P.biiPair b a ∈ Y) ∧
          q = P.biiPair (P.boxtimes (P.boxtimes (P.id l) a) (P.id r))
            (P.boxtimes (P.boxtimes (P.id l) b) (P.id r)) := Iff.rfl

/-- Characterization of `hatSet P Y` via `padBiiPair` (monoid multiplication by `P.biiMk (P.id l)`
and `P.biiMk (P.id r)` on `P.toBiindexedSet.Carrier`) and `btimesSqSwap`. -/
theorem mem_hatSet_iff_padBiiPair (P : Preoperad.{u}) (Y : Set P.toBiindexedSet.btimesSq.Carrier)
    (q : P.toBiindexedSet.btimesSq.Carrier) :
    q ∈ hatSet P Y ↔
      ∃ (l r : ℕ) (p : P.toBiindexedSet.btimesSq.Carrier),
        (p ∈ Y ∨ btimesSqSwap p ∈ Y) ∧ q = padBiiPair P l r p := by
  refine ⟨?_, ?_⟩
  · rintro ⟨l, r, m, n, a, b, hab, rfl⟩
    refine ⟨l, r, P.biiPair a b, ?_, (padBiiPair_biiPair P l r a b).symm⟩
    rwa [btimesSqSwap_biiPair]
  · rintro ⟨l, r, p, hp, rfl⟩
    rcases P.exists_biiPair p with ⟨m, n, a, b, rfl⟩
    rw [btimesSqSwap_biiPair] at hp
    exact ⟨l, r, m, n, a, b, hp, padBiiPair_biiPair P l r a b⟩

/-- Explicit monoid-product form of `hatSet P Y` on `P.toBiindexedSet.Carrier`. -/
theorem mem_hatSet_iff_monoid_mul (P : Preoperad.{u}) (Y : Set P.toBiindexedSet.btimesSq.Carrier)
    (q : P.toBiindexedSet.btimesSq.Carrier) :
    q ∈ hatSet P Y ↔
      ∃ (l r : ℕ) (p : P.toBiindexedSet.btimesSq.Carrier),
        (p ∈ Y ∨ btimesSqSwap p ∈ Y) ∧
          q.1.1 = P.biiMk (P.id l) * p.1.1 * P.biiMk (P.id r) ∧
          q.1.2 = P.biiMk (P.id l) * p.1.2 * P.biiMk (P.id r) := by
  rw [mem_hatSet_iff_padBiiPair]
  refine ⟨?_, ?_⟩
  · rintro ⟨l, r, p, hp, rfl⟩
    exact ⟨l, r, p, hp, rfl, rfl⟩
  · rintro ⟨l, r, p, hp, h₁, h₂⟩
    exact ⟨l, r, p, hp, btimesSq_carrier_ext h₁ h₂⟩

/-- Every relation subset `Y` is contained in its two-sided identity-padded symmetrization
`hatSet P Y`. -/
theorem subset_hatSet (P : Preoperad.{u}) (Y : Set P.toBiindexedSet.btimesSq.Carrier) :
    Y ⊆ hatSet P Y := by
  intro p hp
  rw [mem_hatSet_iff_padBiiPair]
  exact ⟨0, 0, p, Or.inl hp, (padBiiPair_zero_zero P p).symm⟩

/-- `hatSet P Y` is closed under two-sided identity padding `padBiiPair`. -/
theorem padBiiPair_mem_hatSet {P : Preoperad.{u}} {Y : Set P.toBiindexedSet.btimesSq.Carrier}
    (l r : ℕ) {q : P.toBiindexedSet.btimesSq.Carrier} (hq : q ∈ hatSet P Y) :
    padBiiPair P l r q ∈ hatSet P Y := by
  rcases (mem_hatSet_iff_padBiiPair P Y q).mp hq with ⟨l₀, r₀, p, hp, rfl⟩
  rw [padBiiPair_padBiiPair, mem_hatSet_iff_padBiiPair]
  exact ⟨l + l₀, r₀ + r, p, hp, rfl⟩

/-- `hatSet P Y` is closed under two-sided identity padding on `P.biiPair`. -/
theorem hatSet_pad_id {P : Preoperad.{u}} {Y : Set P.toBiindexedSet.btimesSq.Carrier}
    (l r : ℕ) {m n : ℕ} {a b : P.Hom m n} (hab : P.biiPair a b ∈ hatSet P Y) :
    P.biiPair (P.boxtimes (P.boxtimes (P.id l) a) (P.id r))
      (P.boxtimes (P.boxtimes (P.id l) b) (P.id r)) ∈ hatSet P Y := by
  rw [← padBiiPair_biiPair]
  exact padBiiPair_mem_hatSet l r hab

/-- Monotonicity of `hatSet P` with respect to set inclusion. -/
theorem hatSet_mono {P : Preoperad.{u}} {Y₁ Y₂ : Set P.toBiindexedSet.btimesSq.Carrier}
    (h : Y₁ ⊆ Y₂) : hatSet P Y₁ ⊆ hatSet P Y₂ := by
  rintro _ ⟨l, r, m, n, a, b, hab, rfl⟩
  exact ⟨l, r, m, n, a, b, hab.imp (fun h₁ ↦ h h₁) (fun h₂ ↦ h h₂), rfl⟩

/-- Categorical congruence relation on the morphism spaces of `P` generated by a subset
`S ⊆ P ⊠_bii P`. -/
inductive PreoperadCongruenceGen (P : Preoperad.{u})
    (S : Set P.toBiindexedSet.btimesSq.Carrier) :
    ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop
  | of {m n : ℕ} {a b : P.Hom m n} : P.biiPair a b ∈ S → PreoperadCongruenceGen P S a b
  | refl {m n : ℕ} (x : P.Hom m n) : PreoperadCongruenceGen P S x x
  | symm {m n : ℕ} {x y : P.Hom m n} :
      PreoperadCongruenceGen P S x y → PreoperadCongruenceGen P S y x
  | trans {m n : ℕ} {x y z : P.Hom m n} :
      PreoperadCongruenceGen P S x y → PreoperadCongruenceGen P S y z →
        PreoperadCongruenceGen P S x z
  | comp_left {m n o : ℕ} (f : P.Hom m n) {g g' : P.Hom n o} :
      PreoperadCongruenceGen P S g g' → PreoperadCongruenceGen P S (P.comp f g) (P.comp f g')
  | comp_right {m n o : ℕ} {f f' : P.Hom m n} (g : P.Hom n o) :
      PreoperadCongruenceGen P S f f' → PreoperadCongruenceGen P S (P.comp f g) (P.comp f' g)

/-- Equivalence between `PreoperadCongruenceGen P S` and Mathlib's categorical quotient relation
`Relation.EqvGen (CategoryTheory.HomRel.CompClosure (toHomRel P S))`. -/
theorem preoperadCongruenceGen_iff_compClosure_eqvGen (P : Preoperad.{u})
    (S : Set P.toBiindexedSet.btimesSq.Carrier) {m n : ℕ} (a b : P.Hom m n) :
    PreoperadCongruenceGen P S a b ↔
      Relation.EqvGen (@CategoryTheory.HomRel.CompClosure P.Obj _ (toHomRel P S) ⟨m⟩ ⟨n⟩) a b := by
  rw [← CategoryTheory.Quotient.functor_homRel_eq_compClosure_eqvGen]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · let F := CategoryTheory.Quotient.functor (toHomRel P S)
    induction h with
    | of hab => exact CategoryTheory.Quotient.sound (toHomRel P S) hab
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | @comp_left m' n' o' f g g' _ ih =>
      exact (F.map_comp (X := ⟨m'⟩) (Y := ⟨n'⟩) (Z := ⟨o'⟩) f g).trans
        ((congrArg
          (CategoryTheory.CategoryStruct.comp (F.map (f : (⟨m'⟩ : P.Obj) ⟶ ⟨n'⟩))) ih).trans
          (F.map_comp (X := ⟨m'⟩) (Y := ⟨n'⟩) (Z := ⟨o'⟩) f g').symm)
    | @comp_right m' n' o' f f' g _ ih =>
      exact (F.map_comp (X := ⟨m'⟩) (Y := ⟨n'⟩) (Z := ⟨o'⟩) f g).trans
        ((congrArg
          (fun k ↦ CategoryTheory.CategoryStruct.comp k (F.map (g : (⟨n'⟩ : P.Obj) ⟶ ⟨o'⟩)))
            ih).trans
          (F.map_comp (X := ⟨m'⟩) (Y := ⟨n'⟩) (Z := ⟨o'⟩) f' g).symm)
  · rw [CategoryTheory.Quotient.functor_homRel_eq_compClosure_eqvGen] at h
    induction h with
    | rel _ _ hc =>
      rcases hc with ⟨_, _, f, m₁, m₂, g, hm⟩
      exact PreoperadCongruenceGen.comp_left f
        (PreoperadCongruenceGen.comp_right g (PreoperadCongruenceGen.of hm))
    | refl x => exact PreoperadCongruenceGen.refl x
    | symm _ _ _ ih => exact PreoperadCongruenceGen.symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact PreoperadCongruenceGen.trans ih₁ ih₂

/-- The congruence relation `(≡_Y) ⊆ P ⊠_bii P` generated by `hatSet P Y`, which is the smallest
multiplicative congruence relation on `P` containing `Y`. -/
def equivGenSet (P : Preoperad.{u}) (Y : Set P.toBiindexedSet.btimesSq.Carrier) :
    Set P.toBiindexedSet.btimesSq.Carrier :=
  {p | ∃ (m n : ℕ) (a b : P.Hom m n),
    p = P.biiPair a b ∧ PreoperadCongruenceGen P (hatSet P Y) a b}

theorem equivGenSet_def (P : Preoperad.{u}) (Y : Set P.toBiindexedSet.btimesSq.Carrier) :
    equivGenSet P Y = {p | ∃ (m n : ℕ) (a b : P.Hom m n),
      p = P.biiPair a b ∧ PreoperadCongruenceGen P (hatSet P Y) a b} := rfl

/-- Membership of a parallel pair `P.biiPair a b` in `equivGenSet P Y` is equivalent to
`PreoperadCongruenceGen P (hatSet P Y) a b`. -/
theorem biiPair_mem_equivGenSet_iff (P : Preoperad.{u})
    (Y : Set P.toBiindexedSet.btimesSq.Carrier) {m n : ℕ} (a b : P.Hom m n) :
    P.biiPair a b ∈ equivGenSet P Y ↔ PreoperadCongruenceGen P (hatSet P Y) a b := by
  refine ⟨?_, fun h ↦ ⟨m, n, a, b, rfl, h⟩⟩
  rintro ⟨m', n', a', b', hEq, hGen⟩
  rcases (biiPair_eq_iff_heq P).mp hEq with ⟨rfl, rfl, ha, hb⟩
  cases ha; cases hb; exact hGen

private lemma pad_id_comp (P : Preoperad.{u}) (l r : ℕ) {m n o : ℕ}
    (u : P.Hom m n) (v : P.Hom n o) :
    P.comp (P.boxtimes (P.boxtimes (P.id l) u) (P.id r))
      (P.boxtimes (P.boxtimes (P.id l) v) (P.id r)) =
      P.boxtimes (P.boxtimes (P.id l) (P.comp u v)) (P.id r) := by
  rw [P.boxtimes_comp, P.boxtimes_comp, P.id_comp, P.id_comp]

/-- The congruence relation `equivGenSet P Y` generated by `hatSet P Y` is a multiplicative
congruence relation on `P`. -/
theorem isMultiplicativeCongruence_equivGenSet (P : Preoperad.{u})
    (Y : Set P.toBiindexedSet.btimesSq.Carrier) :
    IsMultiplicativeCongruence P (equivGenSet P Y) where
  toCongruence :=
    { refl := by intro _ _ x; exact (biiPair_mem_equivGenSet_iff P Y x x).mpr (.refl x)
      symm := by
        intro _ _ _ _ h
        exact (biiPair_mem_equivGenSet_iff P Y _ _).mpr
          (.symm ((biiPair_mem_equivGenSet_iff P Y _ _).mp h))
      trans := by
        intro _ _ _ _ _ h₁ h₂
        exact (biiPair_mem_equivGenSet_iff P Y _ _).mpr
          (.trans ((biiPair_mem_equivGenSet_iff P Y _ _).mp h₁)
            ((biiPair_mem_equivGenSet_iff P Y _ _).mp h₂))
      comp_left := by
        intro _ _ _ f _ _ hg
        exact (biiPair_mem_equivGenSet_iff P Y _ _).mpr
          (.comp_left f ((biiPair_mem_equivGenSet_iff P Y _ _).mp hg))
      comp_right := by
        intro _ _ _ _ _ g hf
        exact (biiPair_mem_equivGenSet_iff P Y _ _).mpr
          (.comp_right g ((biiPair_mem_equivGenSet_iff P Y _ _).mp hf)) }
  pad_id l r {m n a b} hab := by
    rw [biiPair_mem_equivGenSet_iff] at hab ⊢
    induction hab with
    | of h => exact .of (hatSet_pad_id l r h)
    | refl _ => exact .refl _
    | symm _ ih => exact .symm ih
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | comp_left _ _ ih => rw [← pad_id_comp, ← pad_id_comp]; exact .comp_left _ ih
    | comp_right _ _ ih => rw [← pad_id_comp, ← pad_id_comp]; exact .comp_right _ ih

/-- Inclusion `hatSet P Y ⊆ equivGenSet P Y`. -/
theorem hatSet_subset_equivGenSet (P : Preoperad.{u})
    (Y : Set P.toBiindexedSet.btimesSq.Carrier) : hatSet P Y ⊆ equivGenSet P Y := by
  intro p hp
  rcases P.exists_biiPair p with ⟨m, n, a, b, rfl⟩
  exact ⟨m, n, a, b, rfl, .of hp⟩

/-- Every generating subset `Y ⊆ P ⊠_bii P` is contained in `equivGenSet P Y`. -/
theorem subset_equivGenSet (P : Preoperad.{u}) (Y : Set P.toBiindexedSet.btimesSq.Carrier) :
    Y ⊆ equivGenSet P Y :=
  (subset_hatSet P Y).trans (hatSet_subset_equivGenSet P Y)

/-- Minimality of `equivGenSet P Y`: every multiplicative congruence `D` on `P` containing `Y`
contains `equivGenSet P Y`. -/
theorem equivGenSet_minimal {P : Preoperad.{u}} {Y D : Set P.toBiindexedSet.btimesSq.Carrier}
    (hD : IsMultiplicativeCongruence P D) (hYD : Y ⊆ D) : equivGenSet P Y ⊆ D := by
  rintro _ ⟨_, _, a, b, rfl, hGen⟩
  induction hGen with
  | of hHat =>
    rcases (mem_hatSet_iff_padBiiPair P Y _).mp hHat with ⟨l, r, p, hp, hEq⟩
    rw [hEq]; refine hD.padBiiPair_mem l r ?_
    rcases hp with hpY | hpSwapY
    · exact hYD hpY
    · rw [← btimesSqSwap_btimesSqSwap p]; exact hD.toCongruence.swap_mem (hYD hpSwapY)
  | refl x => exact hD.refl x
  | symm _ ih => exact hD.symm ih
  | trans _ _ ih₁ ih₂ => exact hD.trans ih₁ ih₂
  | comp_left f _ ih => exact hD.comp_left f ih
  | comp_right g _ ih => exact hD.comp_right g ih

/-- Monotonicity of `equivGenSet P` with respect to subset inclusion. -/
theorem equivGenSet_mono {P : Preoperad.{u}} {Y₁ Y₂ : Set P.toBiindexedSet.btimesSq.Carrier}
    (h : Y₁ ⊆ Y₂) : equivGenSet P Y₁ ⊆ equivGenSet P Y₂ :=
  equivGenSet_minimal (isMultiplicativeCongruence_equivGenSet P Y₂)
    (h.trans (subset_equivGenSet P Y₂))

/-- Galois-closure characterization
`equivGenSet P Y₁ ⊆ equivGenSet P Y₂ ↔ Y₁ ⊆ equivGenSet P Y₂`. -/
theorem equivGenSet_subset_iff {P : Preoperad.{u}}
    {Y₁ Y₂ : Set P.toBiindexedSet.btimesSq.Carrier} :
    equivGenSet P Y₁ ⊆ equivGenSet P Y₂ ↔ Y₁ ⊆ equivGenSet P Y₂ :=
  ⟨(subset_equivGenSet P Y₁).trans,
    equivGenSet_minimal (isMultiplicativeCongruence_equivGenSet P Y₂)⟩

/-- If `Z ⊆ Y` and every relation in `Y` is derivable in `equivGenSet P Z`, then
`equivGenSet P Z = equivGenSet P Y`. -/
theorem equivGenSet_eq_of_subset {P : Preoperad.{u}}
    {Z Y : Set P.toBiindexedSet.btimesSq.Carrier}
    (hZY : Z ⊆ Y) (hYZ : Y ⊆ equivGenSet P Z) : equivGenSet P Z = equivGenSet P Y :=
  Set.Subset.antisymm (equivGenSet_mono hZY)
    (equivGenSet_minimal (isMultiplicativeCongruence_equivGenSet P Z) hYZ)

/-- A multiplicative congruence is fixed by `equivGenSet`. -/
theorem equivGenSet_eq_self {P : Preoperad.{u}} {R : Set P.toBiindexedSet.btimesSq.Carrier}
    (hR : IsMultiplicativeCongruence P R) : equivGenSet P R = R :=
  Set.Subset.antisymm (equivGenSet_minimal hR Set.Subset.rfl) (subset_equivGenSet P R)

@[simp] theorem equivGenSet_idem (P : Preoperad.{u})
    (Y : Set P.toBiindexedSet.btimesSq.Carrier) :
    equivGenSet P (equivGenSet P Y) = equivGenSet P Y :=
  equivGenSet_eq_self (isMultiplicativeCongruence_equivGenSet P Y)

/-! ### Ergonomic closure rules for `equivGenSet` -/

/-- Membership in `Y` implies membership in `equivGenSet P Y`. -/
theorem mem_equivGenSet_of_mem {P : Preoperad.{u}} {Y : Set P.toBiindexedSet.btimesSq.Carrier}
    {p : P.toBiindexedSet.btimesSq.Carrier} (hp : p ∈ Y) : p ∈ equivGenSet P Y :=
  subset_equivGenSet P Y hp

/-- Reflexivity of `equivGenSet P Y`. -/
@[simp] theorem equivGenSet_refl (P : Preoperad.{u}) (Y : Set P.toBiindexedSet.btimesSq.Carrier)
    {m n : ℕ} (x : P.Hom m n) : P.biiPair x x ∈ equivGenSet P Y :=
  (isMultiplicativeCongruence_equivGenSet P Y).refl x

/-- Symmetry of `equivGenSet P Y`. -/
theorem equivGenSet_symm {P : Preoperad.{u}} {Y : Set P.toBiindexedSet.btimesSq.Carrier}
    {m n : ℕ} {x y : P.Hom m n} (h : P.biiPair x y ∈ equivGenSet P Y) :
    P.biiPair y x ∈ equivGenSet P Y :=
  (isMultiplicativeCongruence_equivGenSet P Y).symm h

/-- Transitivity of `equivGenSet P Y`. -/
theorem equivGenSet_trans {P : Preoperad.{u}} {Y : Set P.toBiindexedSet.btimesSq.Carrier}
    {m n : ℕ} {x y z : P.Hom m n}
    (h₁ : P.biiPair x y ∈ equivGenSet P Y) (h₂ : P.biiPair y z ∈ equivGenSet P Y) :
    P.biiPair x z ∈ equivGenSet P Y :=
  (isMultiplicativeCongruence_equivGenSet P Y).trans h₁ h₂

/-- Precomposition closure `f · g ≡_Y f · g'` for `equivGenSet P Y`. -/
theorem equivGenSet_comp_left {P : Preoperad.{u}} {Y : Set P.toBiindexedSet.btimesSq.Carrier}
    {m n o : ℕ} (f : P.Hom m n) {g g' : P.Hom n o} (h : P.biiPair g g' ∈ equivGenSet P Y) :
    P.biiPair (P.comp f g) (P.comp f g') ∈ equivGenSet P Y :=
  (isMultiplicativeCongruence_equivGenSet P Y).comp_left f h

/-- Postcomposition closure `f · g ≡_Y f' · g` for `equivGenSet P Y`. -/
theorem equivGenSet_comp_right {P : Preoperad.{u}} {Y : Set P.toBiindexedSet.btimesSq.Carrier}
    {m n o : ℕ} {f f' : P.Hom m n} (g : P.Hom n o) (h : P.biiPair f f' ∈ equivGenSet P Y) :
    P.biiPair (P.comp f g) (P.comp f' g) ∈ equivGenSet P Y :=
  (isMultiplicativeCongruence_equivGenSet P Y).comp_right g h

/-- Simultaneous composition closure `f · g ≡_Y f' · g'` for `equivGenSet P Y`. -/
theorem equivGenSet_comp {P : Preoperad.{u}} {Y : Set P.toBiindexedSet.btimesSq.Carrier}
    {m n o : ℕ} {f f' : P.Hom m n} {g g' : P.Hom n o}
    (hf : P.biiPair f f' ∈ equivGenSet P Y) (hg : P.biiPair g g' ∈ equivGenSet P Y) :
    P.biiPair (P.comp f g) (P.comp f' g') ∈ equivGenSet P Y :=
  (isMultiplicativeCongruence_equivGenSet P Y).comp hf hg

/-- Right-factor monoidal closure `x ⊠ x' ≡_Y x ⊠ y'` for `equivGenSet P Y`. -/
theorem equivGenSet_boxtimes_left {P : Preoperad.{u}} {Y : Set P.toBiindexedSet.btimesSq.Carrier}
    {m n m' n' : ℕ} (x : P.Hom m n) {x' y' : P.Hom m' n'}
    (h : P.biiPair x' y' ∈ equivGenSet P Y) :
    P.biiPair (P.boxtimes x x') (P.boxtimes x y') ∈ equivGenSet P Y :=
  (isMultiplicativeCongruence_equivGenSet P Y).boxtimes_left x h

/-- Left-factor monoidal closure `x ⊠ x' ≡_Y y ⊠ x'` for `equivGenSet P Y`. -/
theorem equivGenSet_boxtimes_right {P : Preoperad.{u}} {Y : Set P.toBiindexedSet.btimesSq.Carrier}
    {m n m' n' : ℕ} {x y : P.Hom m n} (h : P.biiPair x y ∈ equivGenSet P Y) (x' : P.Hom m' n') :
    P.biiPair (P.boxtimes x x') (P.boxtimes y x') ∈ equivGenSet P Y :=
  (isMultiplicativeCongruence_equivGenSet P Y).boxtimes_right h x'

/-- Simultaneous monoidal closure `x ⊠ x' ≡_Y y ⊠ y'` for `equivGenSet P Y`. -/
theorem equivGenSet_boxtimes {P : Preoperad.{u}} {Y : Set P.toBiindexedSet.btimesSq.Carrier}
    {m n m' n' : ℕ} {x y : P.Hom m n} {x' y' : P.Hom m' n'}
    (h : P.biiPair x y ∈ equivGenSet P Y) (h' : P.biiPair x' y' ∈ equivGenSet P Y) :
    P.biiPair (P.boxtimes x x') (P.boxtimes y y') ∈ equivGenSet P Y :=
  (isMultiplicativeCongruence_equivGenSet P Y).boxtimes h h'

/-- Iterated monoidal power closure `x^{\boxtimes a} ≡_Y y^{\boxtimes a}` for `equivGenSet P Y`. -/
theorem equivGenSet_tensorPow {P : Preoperad.{u}} {Y : Set P.toBiindexedSet.btimesSq.Carrier}
    (a : ℕ) {m n : ℕ} {x y : P.Hom m n} (h : P.biiPair x y ∈ equivGenSet P Y) :
    P.biiPair (P.tensorPow a x) (P.tensorPow a y) ∈ equivGenSet P Y :=
  (isMultiplicativeCongruence_equivGenSet P Y).tensorPow a h

/-! ### Diagonal, universal, and kernel multiplicative congruences -/

/-- The equality relation `{p | p.1.1 = p.1.2}` on `P ⊠_bii P` is a multiplicative congruence. -/
theorem isMultiplicativeCongruence_diag (P : Preoperad.{u}) :
    IsMultiplicativeCongruence P {p | p.1.1 = p.1.2} := by
  refine IsMultiplicativeCongruence.of_boxtimes
    { refl := by intro _ _ _; rfl
      symm := by intro _ _ _ _ h; exact h.symm
      trans := by intro _ _ _ _ _ h₁ h₂; exact h₁.trans h₂
      comp_left := by intro _ _ _ f _ _ hg; rcases (P.biiMk_inj).mp hg with rfl; rfl
      comp_right := by intro _ _ _ _ _ g hf; rcases (P.biiMk_inj).mp hf with rfl; rfl } ?_
  intro _ _ _ _ _ _ _ _ hxy hx'y'
  rcases (P.biiMk_inj).mp hxy with rfl
  rcases (P.biiMk_inj).mp hx'y' with rfl
  rfl

/-- The congruence generated by the empty relation `∅` is the equality relation on `P ⊠_bii P`. -/
@[simp] theorem equivGenSet_empty (P : Preoperad.{u}) :
    equivGenSet P ∅ = {p | p.1.1 = p.1.2} := by
  refine Set.Subset.antisymm (equivGenSet_minimal (isMultiplicativeCongruence_diag P)
    (Set.empty_subset _)) fun p hp ↦ ?_
  rcases P.exists_biiPair p with ⟨_, _, a, b, rfl⟩
  rcases (P.biiMk_inj).mp hp with rfl
  exact equivGenSet_refl P ∅ a

/-- Kernel relation `{(u, v) ∈ P ⊠_bii P | u φ = v φ}` of a preoperad morphism `φ : P → Q`. -/
def kerSet {P : Preoperad.{u}} {Q : Preoperad.{v}} (φ : PreoperadHom P Q) :
    Set P.toBiindexedSet.btimesSq.Carrier :=
  {p | φ.toBiindexedHom p.1.1 = φ.toBiindexedHom p.1.2}

theorem kerSet_def {P : Preoperad.{u}} {Q : Preoperad.{v}} (φ : PreoperadHom P Q) :
    kerSet φ = {p | φ.toBiindexedHom p.1.1 = φ.toBiindexedHom p.1.2} := rfl
@[simp] theorem mem_kerSet_iff {P : Preoperad.{u}} {Q : Preoperad.{v}} (φ : PreoperadHom P Q)
    (p : P.toBiindexedSet.btimesSq.Carrier) :
    p ∈ kerSet φ ↔ φ.toBiindexedHom p.1.1 = φ.toBiindexedHom p.1.2 := Iff.rfl
theorem biiPair_mem_kerSet_iff {P : Preoperad.{u}} {Q : Preoperad.{v}}
    (φ : PreoperadHom P Q) {m n : ℕ} (a b : P.Hom m n) :
    P.biiPair a b ∈ kerSet φ ↔ φ.map a = φ.map b := by
  simp only [mem_kerSet_iff, Preoperad.biiPair_fst, Preoperad.biiPair_snd,
    PreoperadHom.toBiindexedHom_biiMk, Preoperad.biiMk_inj]

/-- The kernel relation `kerSet φ` of any preoperad morphism `φ : P → Q` is a multiplicative
congruence on `P`. -/
theorem isMultiplicativeCongruence_kerSet {P : Preoperad.{u}} {Q : Preoperad.{v}}
    (φ : PreoperadHom P Q) : IsMultiplicativeCongruence P (kerSet φ) := by
  refine IsMultiplicativeCongruence.of_boxtimes
    { refl := by intro _ _ _; simp
      symm := by intro _ _ _ _ h; rw [biiPair_mem_kerSet_iff] at h ⊢; exact h.symm
      trans := by intro _ _ _ _ _ h₁ h₂; rw [biiPair_mem_kerSet_iff] at h₁ h₂ ⊢; exact h₁.trans h₂
      comp_left := by intro _ _ _ _ _ _ hg; rw [biiPair_mem_kerSet_iff] at hg ⊢; simp [hg]
      comp_right := by intro _ _ _ _ _ _ hf; rw [biiPair_mem_kerSet_iff] at hf ⊢; simp [hf] } ?_
  intro _ _ _ _ _ _ _ _ h₁ h₂; rw [biiPair_mem_kerSet_iff] at h₁ h₂ ⊢; simp [h₁, h₂]

/-! ### Factor Eggert-operad and universal property -/

/-- The factor Eggert-operad `O / R = (P_0 / R, p_0 · \uprho_{P_0, R})` modulo a multiplicative
congruence `R` on `O.preoperad`. -/
def factorOperad (O : EggertOperad.{u})
    (R : Set O.preoperad.toBiindexedSet.btimesSq.Carrier)
    (hR : IsMultiplicativeCongruence O.preoperad R) : EggertOperad.{u} where
  preoperad := factorPreoperad O.preoperad R hR
  structHom := O.structHom.seq (factorPreoperadHom O.preoperad R hR)
  braiding x x' := by
    refine Quot.inductionOn x fun u ↦ Quot.inductionOn x' fun u' ↦
      congrArg (Quot.mk _) (O.braiding u u')
  branching a {m n} x := by
    refine Quot.inductionOn x fun u ↦ ?_
    let ρ := factorPreoperadHom O.preoperad R hR
    change (factorPreoperad O.preoperad R hR).comp
        ((O.structHom.seq ρ).map (Preoperad.opMk (heMap a m)))
        ((factorPreoperad O.preoperad R hR).tensorPow a (ρ.map u)) =
      (factorPreoperad O.preoperad R hR).comp (ρ.map u)
        ((O.structHom.seq ρ).map (Preoperad.opMk (heMap a n)))
    rw [PreoperadHom.seq_map, PreoperadHom.seq_map, ← ρ.map_tensorPow, ← ρ.map_comp,
      O.branching a u, ρ.map_comp]

theorem factorOperad_def (O : EggertOperad.{u})
    (R : Set O.preoperad.toBiindexedSet.btimesSq.Carrier)
    (hR : IsMultiplicativeCongruence O.preoperad R) :
    (factorOperad O R hR).preoperad = factorPreoperad O.preoperad R hR ∧
      (factorOperad O R hR).structHom =
        O.structHom.seq (factorPreoperadHom O.preoperad R hR) := ⟨rfl, rfl⟩
@[simp] theorem factorOperad_preoperad (O : EggertOperad.{u})
    (R : Set O.preoperad.toBiindexedSet.btimesSq.Carrier)
    (hR : IsMultiplicativeCongruence O.preoperad R) :
    (factorOperad O R hR).preoperad = factorPreoperad O.preoperad R hR := rfl
@[simp] theorem factorOperad_structHom (O : EggertOperad.{u})
    (R : Set O.preoperad.toBiindexedSet.btimesSq.Carrier)
    (hR : IsMultiplicativeCongruence O.preoperad R) :
    (factorOperad O R hR).structHom = O.structHom.seq (factorPreoperadHom O.preoperad R hR) := rfl

/-- Equality of congruence subsets yields literal equality of factor Eggert-operads. -/
theorem factorOperad_congr {O : EggertOperad.{u}}
    {R₁ R₂ : Set O.preoperad.toBiindexedSet.btimesSq.Carrier}
    (h₁ : IsMultiplicativeCongruence O.preoperad R₁)
    (h₂ : IsMultiplicativeCongruence O.preoperad R₂)
    (hEq : R₁ = R₂) : factorOperad O R₁ h₁ = factorOperad O R₂ h₂ := by
  subst hEq; rfl

/-- The canonical operad factor morphism `\uprho_{O, R} : O → O / R`. -/
def factorOperadHom (O : EggertOperad.{u})
    (R : Set O.preoperad.toBiindexedSet.btimesSq.Carrier)
    (hR : IsMultiplicativeCongruence O.preoperad R) :
    EggertOperadHom O (factorOperad O R hR) where
  toPreoperadHom := factorPreoperadHom O.preoperad R hR
  comp_structHom := by rfl

theorem factorOperadHom_def (O : EggertOperad.{u})
    (R : Set O.preoperad.toBiindexedSet.btimesSq.Carrier)
    (hR : IsMultiplicativeCongruence O.preoperad R) :
    (factorOperadHom O R hR).toPreoperadHom = factorPreoperadHom O.preoperad R hR := rfl
@[simp] theorem factorOperadHom_toPreoperadHom (O : EggertOperad.{u})
    (R : Set O.preoperad.toBiindexedSet.btimesSq.Carrier)
    (hR : IsMultiplicativeCongruence O.preoperad R) :
    (factorOperadHom O R hR).toPreoperadHom = factorPreoperadHom O.preoperad R hR := rfl
@[simp] theorem factorOperadHom_map_eq_iff {O : EggertOperad.{u}}
    {R : Set O.preoperad.toBiindexedSet.btimesSq.Carrier}
    (hR : IsMultiplicativeCongruence O.preoperad R) {m n : ℕ} {a b : O.preoperad.Hom m n} :
    (factorOperadHom O R hR).map a = (factorOperadHom O R hR).map b ↔
      O.preoperad.biiPair a b ∈ R :=
  factorPreoperadHom_map_eq_iff hR
theorem factorOperadHom_sound {O : EggertOperad.{u}}
    {R : Set O.preoperad.toBiindexedSet.btimesSq.Carrier}
    (hR : IsMultiplicativeCongruence O.preoperad R) {m n : ℕ} {a b : O.preoperad.Hom m n}
    (hab : O.preoperad.biiPair a b ∈ R) :
    (factorOperadHom O R hR).map a = (factorOperadHom O R hR).map b :=
  factorPreoperadHom_sound hR hab
theorem factorOperadHom_surjective (O : EggertOperad.{u})
    (R : Set O.preoperad.toBiindexedSet.btimesSq.Carrier)
    (hR : IsMultiplicativeCongruence O.preoperad R) (m n : ℕ) :
    Function.Surjective (@EggertOperadHom.map _ _ (factorOperadHom O R hR) m n) :=
  factorPreoperadHom_surjective O.preoperad R hR m n

/-- Quotient induction principle for morphisms of `factorOperad O R hR`. -/
theorem factorOperad_ind {O : EggertOperad.{u}}
    {R : Set O.preoperad.toBiindexedSet.btimesSq.Carrier}
    {hR : IsMultiplicativeCongruence O.preoperad R} {m n : ℕ}
    {motive : (factorOperad O R hR).preoperad.Hom m n → Prop}
    (h : ∀ a : O.preoperad.Hom m n, motive ((factorOperadHom O R hR).map a))
    (x : (factorOperad O R hR).preoperad.Hom m n) : motive x :=
  factorPreoperad_ind h x

/-- Operad factorization through `factorOperad O₁ R hR` for a morphism `φ₀ : O₁ → O₂` identifying
`R`-related morphisms. -/
def liftFactorOperad {O₁ : EggertOperad.{u}} {O₂ : EggertOperad.{v}}
    (R : Set O₁.preoperad.toBiindexedSet.btimesSq.Carrier)
    (hR : IsMultiplicativeCongruence O₁.preoperad R) (φ₀ : EggertOperadHom O₁ O₂)
    (hφ₀ : ∀ {m n : ℕ} {a b : O₁.preoperad.Hom m n},
      O₁.preoperad.biiPair a b ∈ R → φ₀.map a = φ₀.map b) :
    EggertOperadHom (factorOperad O₁ R hR) O₂ where
  toPreoperadHom := liftFactorPreoperad R hR φ₀.toPreoperadHom hφ₀
  comp_structHom := by ext m n f; exact φ₀.toPreoperadHom_map_structHom f

theorem liftFactorOperad_def {O₁ : EggertOperad.{u}} {O₂ : EggertOperad.{v}}
    (R : Set O₁.preoperad.toBiindexedSet.btimesSq.Carrier)
    (hR : IsMultiplicativeCongruence O₁.preoperad R) (φ₀ : EggertOperadHom O₁ O₂)
    (hφ₀ : ∀ {m n : ℕ} {a b : O₁.preoperad.Hom m n},
      O₁.preoperad.biiPair a b ∈ R → φ₀.map a = φ₀.map b) :
    (liftFactorOperad R hR φ₀ hφ₀).toPreoperadHom =
      liftFactorPreoperad R hR φ₀.toPreoperadHom hφ₀ := rfl
@[simp] theorem liftFactorOperad_map_mk {O₁ : EggertOperad.{u}} {O₂ : EggertOperad.{v}}
    (R : Set O₁.preoperad.toBiindexedSet.btimesSq.Carrier)
    (hR : IsMultiplicativeCongruence O₁.preoperad R) (φ₀ : EggertOperadHom O₁ O₂)
    (hφ₀ : ∀ {m n : ℕ} {a b : O₁.preoperad.Hom m n},
      O₁.preoperad.biiPair a b ∈ R → φ₀.map a = φ₀.map b)
    {m n : ℕ} (a : O₁.preoperad.Hom m n) :
    (liftFactorOperad R hR φ₀ hφ₀).map ((factorOperadHom O₁ R hR).map a) = φ₀.map a := rfl
@[simp] theorem liftFactorOperad_spec {O₁ : EggertOperad.{u}} {O₂ : EggertOperad.{v}}
    (R : Set O₁.preoperad.toBiindexedSet.btimesSq.Carrier)
    (hR : IsMultiplicativeCongruence O₁.preoperad R) (φ₀ : EggertOperadHom O₁ O₂)
    (hφ₀ : ∀ {m n : ℕ} {a b : O₁.preoperad.Hom m n},
      O₁.preoperad.biiPair a b ∈ R → φ₀.map a = φ₀.map b) :
    (factorOperadHom O₁ R hR).seq (liftFactorOperad R hR φ₀ hφ₀) = φ₀ := by ext; rfl

/-- Epimorphism property of `factorOperadHom O₁ R hR` for Eggert-operad morphisms. -/
theorem factorOperadHom_hom_ext {O₁ : EggertOperad.{u}} {O₂ : EggertOperad.{v}}
    {R : Set O₁.preoperad.toBiindexedSet.btimesSq.Carrier}
    {hR : IsMultiplicativeCongruence O₁.preoperad R}
    {ψ₁ ψ₂ : EggertOperadHom (factorOperad O₁ R hR) O₂}
    (h : (factorOperadHom O₁ R hR).seq ψ₁ = (factorOperadHom O₁ R hR).seq ψ₂) : ψ₁ = ψ₂ :=
  EggertOperadHom.ext_toPreoperadHom <|
    factorPreoperadHom_hom_ext (congrArg EggertOperadHom.toPreoperadHom h)

/-- Factor Eggert-operad `O / (≡_Y)` modulo the multiplicative congruence generated by an arbitrary
subset `Y ⊆ O.preoperad ⊠_bii O.preoperad`. -/
def factorOperadBy (O : EggertOperad.{u})
    (Y : Set O.preoperad.toBiindexedSet.btimesSq.Carrier) : EggertOperad.{u} :=
  factorOperad O (equivGenSet O.preoperad Y) (isMultiplicativeCongruence_equivGenSet O.preoperad Y)

theorem factorOperadBy_def (O : EggertOperad.{u})
    (Y : Set O.preoperad.toBiindexedSet.btimesSq.Carrier) :
    factorOperadBy O Y = factorOperad O (equivGenSet O.preoperad Y)
      (isMultiplicativeCongruence_equivGenSet O.preoperad Y) := rfl

/-- Equality of generated multiplicative congruences `equivGenSet O.preoperad Y₁ =
equivGenSet O.preoperad Y₂` yields literal equality `factorOperadBy O Y₁ = factorOperadBy O Y₂`. -/
theorem factorOperadBy_congr {O : EggertOperad.{u}}
    {Y₁ Y₂ : Set O.preoperad.toBiindexedSet.btimesSq.Carrier}
    (hEq : equivGenSet O.preoperad Y₁ = equivGenSet O.preoperad Y₂) :
    factorOperadBy O Y₁ = factorOperadBy O Y₂ :=
  factorOperad_congr _ _ hEq

/-- Canonical operad factor morphism `\uprho_{O, (≡_Y)} : O → O / (≡_Y)`. -/
def factorOperadByHom (O : EggertOperad.{u})
    (Y : Set O.preoperad.toBiindexedSet.btimesSq.Carrier) :
    EggertOperadHom O (factorOperadBy O Y) :=
  factorOperadHom O (equivGenSet O.preoperad Y)
    (isMultiplicativeCongruence_equivGenSet O.preoperad Y)

theorem factorOperadByHom_def (O : EggertOperad.{u})
    (Y : Set O.preoperad.toBiindexedSet.btimesSq.Carrier) :
    factorOperadByHom O Y = factorOperadHom O (equivGenSet O.preoperad Y)
      (isMultiplicativeCongruence_equivGenSet O.preoperad Y) := rfl
@[simp] theorem factorOperadByHom_map_eq_iff (O : EggertOperad.{u})
    (Y : Set O.preoperad.toBiindexedSet.btimesSq.Carrier)
    {m n : ℕ} {a b : O.preoperad.Hom m n} :
    (factorOperadByHom O Y).map a = (factorOperadByHom O Y).map b ↔
      O.preoperad.biiPair a b ∈ equivGenSet O.preoperad Y :=
  factorOperadHom_map_eq_iff (isMultiplicativeCongruence_equivGenSet O.preoperad Y)

/-- Any pair in `equivGenSet O.preoperad Y` becomes equal in `factorOperadBy O Y`. -/
theorem factorOperadByHom_sound {O : EggertOperad.{u}}
    {Y : Set O.preoperad.toBiindexedSet.btimesSq.Carrier}
    {m n : ℕ} {a b : O.preoperad.Hom m n}
    (h : O.preoperad.biiPair a b ∈ equivGenSet O.preoperad Y) :
    (factorOperadByHom O Y).map a = (factorOperadByHom O Y).map b :=
  factorOperadHom_sound (isMultiplicativeCongruence_equivGenSet O.preoperad Y) h

/-- Any generating pair in `Y` becomes equal in `factorOperadBy O Y`. -/
theorem factorOperadByHom_sound_of_mem {O : EggertOperad.{u}}
    {Y : Set O.preoperad.toBiindexedSet.btimesSq.Carrier}
    {m n : ℕ} {a b : O.preoperad.Hom m n} (h : O.preoperad.biiPair a b ∈ Y) :
    (factorOperadByHom O Y).map a = (factorOperadByHom O Y).map b :=
  factorOperadByHom_sound (mem_equivGenSet_of_mem h)

/-- Surjectivity of `factorOperadByHom O Y` on every `(m, n)`-morphism space. -/
theorem factorOperadByHom_surjective (O : EggertOperad.{u})
    (Y : Set O.preoperad.toBiindexedSet.btimesSq.Carrier) (m n : ℕ) :
    Function.Surjective (@EggertOperadHom.map _ _ (factorOperadByHom O Y) m n) :=
  factorOperadHom_surjective O (equivGenSet O.preoperad Y)
    (isMultiplicativeCongruence_equivGenSet O.preoperad Y) m n

/-- Quotient induction principle for morphisms of `factorOperadBy O Y`. -/
theorem factorOperadBy_ind {O : EggertOperad.{u}}
    {Y : Set O.preoperad.toBiindexedSet.btimesSq.Carrier} {m n : ℕ}
    {motive : (factorOperadBy O Y).preoperad.Hom m n → Prop}
    (h : ∀ a : O.preoperad.Hom m n, motive ((factorOperadByHom O Y).map a))
    (x : (factorOperadBy O Y).preoperad.Hom m n) : motive x :=
  factorOperad_ind h x

/-- Epimorphism property of `factorOperadByHom O₁ Y` for Eggert-operad morphisms. -/
theorem factorOperadByHom_hom_ext {O₁ : EggertOperad.{u}} {O₂ : EggertOperad.{v}}
    {Y : Set O₁.preoperad.toBiindexedSet.btimesSq.Carrier}
    {ψ₁ ψ₂ : EggertOperadHom (factorOperadBy O₁ Y) O₂}
    (h : (factorOperadByHom O₁ Y).seq ψ₁ = (factorOperadByHom O₁ Y).seq ψ₂) : ψ₁ = ψ₂ :=
  factorOperadHom_hom_ext h

/-- Equivalence between the total biindexed-carrier hypothesis
`∀ p ∈ Y, φ₀.toBiindexedHom p.1.1 = φ₀.toBiindexedHom p.1.2` and the fiberwise hypothesis
`∀ {m n : ℕ} (a b : O₁.preoperad.Hom m n), O₁.preoperad.biiPair a b ∈ Y → φ₀.map a = φ₀.map b`. -/
theorem toBiindexedHom_eq_on_iff_map_eq {O₁ : EggertOperad.{u}} {O₂ : EggertOperad.{v}}
    (Y : Set O₁.preoperad.toBiindexedSet.btimesSq.Carrier) (φ₀ : EggertOperadHom O₁ O₂) :
    (∀ p ∈ Y, φ₀.toBiindexedHom p.1.1 = φ₀.toBiindexedHom p.1.2) ↔
      ∀ {m n : ℕ} (a b : O₁.preoperad.Hom m n),
        O₁.preoperad.biiPair a b ∈ Y → φ₀.map a = φ₀.map b := by
  refine ⟨fun h m n a b hab ↦ ?_, fun h p hp ↦ ?_⟩
  · have hEq := h (O₁.preoperad.biiPair a b) hab
    simp only [Preoperad.biiPair_fst, Preoperad.biiPair_snd,
      EggertOperadHom.toBiindexedHom_biiMk] at hEq
    exact (O₂.preoperad.biiMk_inj).mp hEq
  · rcases O₁.preoperad.exists_biiPair p with ⟨m, n, a, b, rfl⟩
    simp only [Preoperad.biiPair_fst, Preoperad.biiPair_snd, EggertOperadHom.toBiindexedHom_biiMk]
    exact (O₂.preoperad.biiMk_inj).mpr (h a b hp)

private lemma map_eq_of_mem_equivGenSet {O₁ : EggertOperad.{u}} {O₂ : EggertOperad.{v}}
    {Y : Set O₁.preoperad.toBiindexedSet.btimesSq.Carrier} {φ₀ : EggertOperadHom O₁ O₂}
    (hφ₀ : ∀ p ∈ Y, φ₀.toBiindexedHom p.1.1 = φ₀.toBiindexedHom p.1.2)
    {m n : ℕ} {a b : O₁.preoperad.Hom m n}
    (hab : O₁.preoperad.biiPair a b ∈ equivGenSet O₁.preoperad Y) :
    φ₀.map a = φ₀.map b := by
  have hSub : equivGenSet O₁.preoperad Y ⊆ kerSet φ₀.toPreoperadHom :=
    equivGenSet_minimal (isMultiplicativeCongruence_kerSet φ₀.toPreoperadHom) fun p hp ↦ hφ₀ p hp
  exact (biiPair_mem_kerSet_iff φ₀.toPreoperadHom a b).mp (hSub hab)

/-- Induced Eggert-operad morphism `ψ₀ : O₁ / (≡_Y) → O₂` from an operad morphism `φ₀ : O₁ → O₂`
satisfying `a φ₀ = b φ₀` for all `(a, b) ∈ Y`. -/
def liftFactorOperadBy {O₁ : EggertOperad.{u}} {O₂ : EggertOperad.{v}}
    (Y : Set O₁.preoperad.toBiindexedSet.btimesSq.Carrier) (φ₀ : EggertOperadHom O₁ O₂)
    (hφ₀ : ∀ p ∈ Y, φ₀.toBiindexedHom p.1.1 = φ₀.toBiindexedHom p.1.2) :
    EggertOperadHom (factorOperadBy O₁ Y) O₂ :=
  liftFactorOperad (equivGenSet O₁.preoperad Y)
    (isMultiplicativeCongruence_equivGenSet O₁.preoperad Y) φ₀
    (by exact map_eq_of_mem_equivGenSet hφ₀)

theorem liftFactorOperadBy_def {O₁ : EggertOperad.{u}} {O₂ : EggertOperad.{v}}
    (Y : Set O₁.preoperad.toBiindexedSet.btimesSq.Carrier) (φ₀ : EggertOperadHom O₁ O₂)
    (hφ₀ : ∀ p ∈ Y, φ₀.toBiindexedHom p.1.1 = φ₀.toBiindexedHom p.1.2)
    {m n : ℕ} (a : O₁.preoperad.Hom m n) :
    (liftFactorOperadBy Y φ₀ hφ₀).map ((factorOperadByHom O₁ Y).map a) = φ₀.map a := rfl
@[simp] theorem liftFactorOperadBy_map_mk {O₁ : EggertOperad.{u}} {O₂ : EggertOperad.{v}}
    (Y : Set O₁.preoperad.toBiindexedSet.btimesSq.Carrier) (φ₀ : EggertOperadHom O₁ O₂)
    (hφ₀ : ∀ p ∈ Y, φ₀.toBiindexedHom p.1.1 = φ₀.toBiindexedHom p.1.2)
    {m n : ℕ} (a : O₁.preoperad.Hom m n) :
    (liftFactorOperadBy Y φ₀ hφ₀).map ((factorOperadByHom O₁ Y).map a) = φ₀.map a := rfl

/-- Factorization identity `\uprho_{O₁, (≡_Y)} · ψ₀ = φ₀` for `liftFactorOperadBy`. -/
@[simp] theorem liftFactorOperadBy_spec {O₁ : EggertOperad.{u}} {O₂ : EggertOperad.{v}}
    (Y : Set O₁.preoperad.toBiindexedSet.btimesSq.Carrier) (φ₀ : EggertOperadHom O₁ O₂)
    (hφ₀ : ∀ p ∈ Y, φ₀.toBiindexedHom p.1.1 = φ₀.toBiindexedHom p.1.2) :
    (factorOperadByHom O₁ Y).seq (liftFactorOperadBy Y φ₀ hφ₀) = φ₀ := by ext; rfl

/-- Uniqueness of the operad morphism `ψ₀ : O₁ / (≡_Y) → O₂` satisfying
`\uprho_{O₁, (≡_Y)} · ψ₀ = φ₀`. -/
theorem liftFactorOperadBy_unique {O₁ : EggertOperad.{u}} {O₂ : EggertOperad.{v}}
    (Y : Set O₁.preoperad.toBiindexedSet.btimesSq.Carrier) (φ₀ : EggertOperadHom O₁ O₂)
    (hφ₀ : ∀ p ∈ Y, φ₀.toBiindexedHom p.1.1 = φ₀.toBiindexedHom p.1.2)
    {ψ₀ : EggertOperadHom (factorOperadBy O₁ Y) O₂}
    (hψ₀ : (factorOperadByHom O₁ Y).seq ψ₀ = φ₀) : ψ₀ = liftFactorOperadBy Y φ₀ hφ₀ :=
  factorOperadByHom_hom_ext (hψ₀.trans (liftFactorOperadBy_spec Y φ₀ hφ₀).symm)

/-- Fiberwise variant of `liftFactorOperadBy` accepting the hypothesis
`∀ {m n : ℕ} (a b : O₁.preoperad.Hom m n), O₁.preoperad.biiPair a b ∈ Y → φ₀.map a = φ₀.map b`. -/
def liftFactorOperadByOfMap {O₁ : EggertOperad.{u}} {O₂ : EggertOperad.{v}}
    (Y : Set O₁.preoperad.toBiindexedSet.btimesSq.Carrier) (φ₀ : EggertOperadHom O₁ O₂)
    (hφ₀ : ∀ {m n : ℕ} (a b : O₁.preoperad.Hom m n),
      O₁.preoperad.biiPair a b ∈ Y → φ₀.map a = φ₀.map b) :
    EggertOperadHom (factorOperadBy O₁ Y) O₂ :=
  liftFactorOperadBy Y φ₀ ((toBiindexedHom_eq_on_iff_map_eq Y φ₀).mpr hφ₀)

theorem liftFactorOperadByOfMap_def {O₁ : EggertOperad.{u}} {O₂ : EggertOperad.{v}}
    (Y : Set O₁.preoperad.toBiindexedSet.btimesSq.Carrier) (φ₀ : EggertOperadHom O₁ O₂)
    (hφ₀ : ∀ {m n : ℕ} (a b : O₁.preoperad.Hom m n),
      O₁.preoperad.biiPair a b ∈ Y → φ₀.map a = φ₀.map b) :
    liftFactorOperadByOfMap Y φ₀ hφ₀ =
      liftFactorOperadBy Y φ₀ ((toBiindexedHom_eq_on_iff_map_eq Y φ₀).mpr hφ₀) := rfl
@[simp] theorem liftFactorOperadByOfMap_map_mk {O₁ : EggertOperad.{u}} {O₂ : EggertOperad.{v}}
    (Y : Set O₁.preoperad.toBiindexedSet.btimesSq.Carrier) (φ₀ : EggertOperadHom O₁ O₂)
    (hφ₀ : ∀ {m n : ℕ} (a b : O₁.preoperad.Hom m n),
      O₁.preoperad.biiPair a b ∈ Y → φ₀.map a = φ₀.map b)
    {m n : ℕ} (a : O₁.preoperad.Hom m n) :
    (liftFactorOperadByOfMap Y φ₀ hφ₀).map ((factorOperadByHom O₁ Y).map a) = φ₀.map a := rfl
@[simp] theorem liftFactorOperadByOfMap_spec {O₁ : EggertOperad.{u}} {O₂ : EggertOperad.{v}}
    (Y : Set O₁.preoperad.toBiindexedSet.btimesSq.Carrier) (φ₀ : EggertOperadHom O₁ O₂)
    (hφ₀ : ∀ {m n : ℕ} (a b : O₁.preoperad.Hom m n),
      O₁.preoperad.biiPair a b ∈ Y → φ₀.map a = φ₀.map b) :
    (factorOperadByHom O₁ Y).seq (liftFactorOperadByOfMap Y φ₀ hφ₀) = φ₀ := by ext; rfl

/-- Universal property of the factor operad: for every operad morphism `φ₀ : O₁ → O₂` identifying
each pair `(a, b) ∈ Y`, there exists a unique operad morphism `ψ₀ : O₁ / (≡_Y) → O₂` satisfying
`\uprho_{O₁, (≡_Y)} · ψ₀ = φ₀`. -/
theorem existsUnique_factorOperadBy_lift {O₁ : EggertOperad.{u}} {O₂ : EggertOperad.{v}}
    (Y : Set O₁.preoperad.toBiindexedSet.btimesSq.Carrier) (φ₀ : EggertOperadHom O₁ O₂)
    (hφ₀ : ∀ p ∈ Y, φ₀.toBiindexedHom p.1.1 = φ₀.toBiindexedHom p.1.2) :
    ∃! ψ₀ : EggertOperadHom (factorOperadBy O₁ Y) O₂, (factorOperadByHom O₁ Y).seq ψ₀ = φ₀ :=
  ⟨liftFactorOperadBy Y φ₀ hφ₀, liftFactorOperadBy_spec Y φ₀ hφ₀,
    fun _ hψ₀ ↦ liftFactorOperadBy_unique Y φ₀ hφ₀ hψ₀⟩

/-- Fiberwise variant of the universal property of the factor operad. -/
theorem existsUnique_factorOperadBy_lift_of_map {O₁ : EggertOperad.{u}} {O₂ : EggertOperad.{v}}
    (Y : Set O₁.preoperad.toBiindexedSet.btimesSq.Carrier) (φ₀ : EggertOperadHom O₁ O₂)
    (hφ₀ : ∀ {m n : ℕ} (a b : O₁.preoperad.Hom m n),
      O₁.preoperad.biiPair a b ∈ Y → φ₀.map a = φ₀.map b) :
    ∃! ψ₀ : EggertOperadHom (factorOperadBy O₁ Y) O₂, (factorOperadByHom O₁ Y).seq ψ₀ = φ₀ :=
  existsUnique_factorOperadBy_lift Y φ₀ ((toBiindexedHom_eq_on_iff_map_eq Y φ₀).mpr hφ₀)

/-- Bijection between Eggert-operad morphisms `O₁ / (≡_Y) → O₂` and Eggert-operad morphisms
`φ₀ : O₁ → O₂` respecting every relation in `Y`. -/
def factorOperadByHomEquiv (O₁ : EggertOperad.{u}) (O₂ : EggertOperad.{v})
    (Y : Set O₁.preoperad.toBiindexedSet.btimesSq.Carrier) :
    EggertOperadHom (factorOperadBy O₁ Y) O₂ ≃
      {φ₀ : EggertOperadHom O₁ O₂ //
        ∀ p ∈ Y, φ₀.toBiindexedHom p.1.1 = φ₀.toBiindexedHom p.1.2} where
  toFun ψ₀ := ⟨(factorOperadByHom O₁ Y).seq ψ₀, by
    refine (toBiindexedHom_eq_on_iff_map_eq Y ((factorOperadByHom O₁ Y).seq ψ₀)).mpr ?_
    intro m n a b hab; simp only [EggertOperadHom.seq_map]
    exact congrArg ψ₀.map (factorOperadByHom_sound_of_mem hab)⟩
  invFun φ := liftFactorOperadBy Y φ.1 φ.2
  left_inv ψ₀ := by ext m n x; exact Quot.inductionOn x fun _ ↦ rfl
  right_inv φ := by exact Subtype.ext (liftFactorOperadBy_spec Y φ.1 φ.2)

@[simp] theorem factorOperadByHomEquiv_apply_coe {O₁ : EggertOperad.{u}} {O₂ : EggertOperad.{v}}
    (Y : Set O₁.preoperad.toBiindexedSet.btimesSq.Carrier)
    (ψ₀ : EggertOperadHom (factorOperadBy O₁ Y) O₂) :
    (factorOperadByHomEquiv O₁ O₂ Y ψ₀).1 = (factorOperadByHom O₁ Y).seq ψ₀ := rfl
@[simp] theorem factorOperadByHomEquiv_symm_apply {O₁ : EggertOperad.{u}} {O₂ : EggertOperad.{v}}
    (Y : Set O₁.preoperad.toBiindexedSet.btimesSq.Carrier)
    (φ : {φ₀ : EggertOperadHom O₁ O₂ //
      ∀ p ∈ Y, φ₀.toBiindexedHom p.1.1 = φ₀.toBiindexedHom p.1.2}) :
    (factorOperadByHomEquiv O₁ O₂ Y).symm φ = liftFactorOperadBy Y φ.1 φ.2 := rfl

/-- Fiberwise equivalence between Eggert-operad morphisms `O₁ / (≡_Y) → O₂` and Eggert-operad
morphisms `φ₀ : O₁ → O₂` identifying `O₁.preoperad.biiPair a b ∈ Y` under `φ₀.map`. -/
def factorOperadByHomMapEquiv (O₁ : EggertOperad.{u}) (O₂ : EggertOperad.{v})
    (Y : Set O₁.preoperad.toBiindexedSet.btimesSq.Carrier) :
    EggertOperadHom (factorOperadBy O₁ Y) O₂ ≃
      {φ₀ : EggertOperadHom O₁ O₂ //
        ∀ {m n : ℕ} (a b : O₁.preoperad.Hom m n),
          O₁.preoperad.biiPair a b ∈ Y → φ₀.map a = φ₀.map b} where
  toFun ψ₀ := ⟨(factorOperadByHom O₁ Y).seq ψ₀, by
    intro m n a b hab; simp only [EggertOperadHom.seq_map]
    exact congrArg ψ₀.map (factorOperadByHom_sound_of_mem hab)⟩
  invFun φ := liftFactorOperadByOfMap Y φ.1 φ.2
  left_inv ψ₀ := by ext m n x; exact Quot.inductionOn x fun _ ↦ rfl
  right_inv φ := by exact Subtype.ext (liftFactorOperadByOfMap_spec Y φ.1 φ.2)

@[simp] theorem factorOperadByHomMapEquiv_apply_coe {O₁ : EggertOperad.{u}} {O₂ : EggertOperad.{v}}
    (Y : Set O₁.preoperad.toBiindexedSet.btimesSq.Carrier)
    (ψ₀ : EggertOperadHom (factorOperadBy O₁ Y) O₂) :
    (factorOperadByHomMapEquiv O₁ O₂ Y ψ₀).1 = (factorOperadByHom O₁ Y).seq ψ₀ := rfl
@[simp] theorem factorOperadByHomMapEquiv_symm_apply {O₁ : EggertOperad.{u}}
    {O₂ : EggertOperad.{v}} (Y : Set O₁.preoperad.toBiindexedSet.btimesSq.Carrier)
    (φ : {φ₀ : EggertOperadHom O₁ O₂ //
      ∀ {m n : ℕ} (a b : O₁.preoperad.Hom m n),
        O₁.preoperad.biiPair a b ∈ Y → φ₀.map a = φ₀.map b}) :
    (factorOperadByHomMapEquiv O₁ O₂ Y).symm φ = liftFactorOperadByOfMap Y φ.1 φ.2 := rfl

end Papers.arxiv_2305_01854
