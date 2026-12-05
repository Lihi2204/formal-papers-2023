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

public import Papers.arxiv_2305_01854.Words
public import Mathlib.CategoryTheory.Quotient

/-!
# Construction of the Free Preoperad and Free Eggert-Operad

This module constructs the free preoperad `\mathrm{FREE}_0^{\mathrm{pre}}(X) =
\mathrm{Words}_0(X) / N_{0, X}`, its categorical quotient equivalence with
`CategoryTheory.Quotient`, the braiding and branching preparation lemmas, the canonical structure
morphism `\mathfrak{f}_{0, X} : \mathrm{Map}_0^{\mathrm{op}} →
\mathrm{FREE}_0^{\mathrm{pre}}(X)`, and the free Eggert-operad `\mathrm{FREE}_0(X)` under standard
Lean axioms, following Subsection 2.2 of Roman Haak, *"The free Eggert-operad and an
operadic description of groups"* (`arXiv:2305.01854v1`).

## Main declarations

- `Papers.arxiv_2305_01854.WordHom.boxtimes`: horizontal product on word morphisms.
- `Papers.arxiv_2305_01854.FreePreHom`, `Papers.arxiv_2305_01854.wordQuotMk`,
  `Papers.arxiv_2305_01854.Word.toFreePre`, `Papers.arxiv_2305_01854.Word.toFreePreAt`,
  `Papers.arxiv_2305_01854.freePreoperad`: morphism spaces and preoperad structure on
  `\mathrm{FREE}_0^{\mathrm{pre}}(X)`.
- `Papers.arxiv_2305_01854.freeWordHomRel`,
  `Papers.arxiv_2305_01854.freePreObjQuotientEquivalence`: categorical equivalence with
  Mathlib's `CategoryTheory.Quotient`.
- `Papers.arxiv_2305_01854.freePreoperad_comp_ofMap_opMk`,
  `Papers.arxiv_2305_01854.freePreoperad_boxtimes_ofMap`,
  `Papers.arxiv_2305_01854.freePreoperad_triple_boxtimes`,
  `Papers.arxiv_2305_01854.freePreoperad_id_boxtimes_ofGen_boxtimes_id`: computational rules for
  length-zero words and horizontal products.
- `Papers.arxiv_2305_01854.freePreoperad_seMap_right`,
  `Papers.arxiv_2305_01854.freePreoperad_seMap_left`,
  `Papers.arxiv_2305_01854.freePreoperad_tensorPow_toFreePre`,
  `Papers.arxiv_2305_01854.freePreoperad_tensorPow_comp`,
  `Papers.arxiv_2305_01854.freePreoperad_heMap_branching`: braiding and branching preparation.
- `Papers.arxiv_2305_01854.freeStructHom`, `Papers.arxiv_2305_01854.freeStructHom_braiding`,
  `Papers.arxiv_2305_01854.freeStructHom_branching`, `Papers.arxiv_2305_01854.freeOperad`:
  structure morphism and the free Eggert-operad `\mathrm{FREE}_0(X)`.

## Source correspondence

- Subsection 2.2, Definition 2.7 and Lemma 2.9: `FreePreHom`, `wordQuotMk`, `Word.toFreePre`,
  `Word.toFreePreAt`, `freePreoperad`, `freePreObjQuotientEquivalence`.
- Subsection 2.2, Remark 2.8:
  `freePreoperad_comp_ofMap_opMk`, `freePreoperad_boxtimes_ofMap`.
- Subsection 2.2, Remark 2.10:
  `freePreoperad_triple_boxtimes`, `freePreoperad_id_boxtimes_ofGen_boxtimes_id`.
- Subsection 2.2, Lemma 2.11:
  `freePreoperad_seMap_right`, `freePreoperad_seMap_left`.
- Subsection 2.2, Lemma 2.12:
  `freePreoperad_tensorPow_toFreePre`, `freePreoperad_tensorPow_comp`,
  `freePreoperad_heMap_branching`.
- Subsection 2.2, Definition 2.13, Lemma 2.14, and Definition 2.15: `freeStructHom`,
  `freeStructHom_braiding`,
  `freeStructHom_branching`, `freeOperad`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_01854

universe u

/-! ### Horizontal product on `WordHom` and construction of `FREE_0^pre(X)` -/

namespace WordHom

section

variable {X : BiindexedSet.{u}}

/-- Horizontal product of word morphisms induced by `(w ▷ w'.src) · (w.tgt ◁ w')`. -/
def boxtimes {m n m' n' : ℕ} (u : WordHom X m n) (u' : WordHom X m' n') :
    WordHom X (m + m') (n + n') :=
  ⟨(u.1.shiftRight u'.1.src).comp (Word.shiftLeft u.1.tgt u'.1) (by simp),
    by simp [u.2.1, u'.2.1], by simp [u.2.2, u'.2.2]⟩

theorem boxtimes_coe {m n m' n' : ℕ} (u : WordHom X m n) (u' : WordHom X m' n') :
    (u.boxtimes u').1 =
      (u.1.shiftRight u'.1.src).comp (Word.shiftLeft u.1.tgt u'.1) (by simp) := rfl

private lemma id_boxtimes_id (X : BiindexedSet.{u}) (m m' : ℕ) :
    (WordHom.id X m).boxtimes (WordHom.id X m') = WordHom.id X (m + m') := by
  apply WordHom.ext
  have h1 : (Word.id X m).shiftRight (Word.id X m').src = Word.id X (m + m') := by simp
  have h2 : Word.shiftLeft (Word.id X m).tgt (Word.id X m') = Word.id X (m + m') := by simp
  exact (Word.comp_congr h1 h2 (by simp) (by simp)).trans
    (Word.id_comp (Word.id X (m + m')) (by simp))

private lemma heq_of_coe_eq {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    {u : WordHom X m₁ n₁} {v : WordHom X m₂ n₂} (huv : u.1 = v.1) : HEq u v := by
  subst hm hn; exact heq_of_eq (WordHom.ext huv)

private lemma boxtimes_assoc_heq {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ} (u₁ : WordHom X m₁ n₁)
    (u₂ : WordHom X m₂ n₂) (u₃ : WordHom X m₃ n₃) :
    HEq ((u₁.boxtimes u₂).boxtimes u₃) (u₁.boxtimes (u₂.boxtimes u₃)) := by
  refine heq_of_coe_eq (Nat.add_assoc m₁ m₂ m₃) (Nat.add_assoc n₁ n₂ n₃) ?_
  dsimp only [WordHom.boxtimes]
  have hL1 : ((u₁.1.shiftRight u₂.1.src).comp (Word.shiftLeft u₁.1.tgt u₂.1) (by simp)).shiftRight
      u₃.1.src =
      (u₁.1.shiftRight (u₂.1.src + u₃.1.src)).comp
        (Word.shiftBoth u₁.1.tgt u₂.1 u₃.1.src) (by simp [Nat.add_assoc]) := by
    rw [← Word.shiftRight_comp _ _ u₃.1.src (by simp) (by simp)]
    exact Word.comp_congr (Word.shiftRight_shiftRight _ _ _) (Word.shiftRight_shiftLeft _ _ _) _
      (by simp [Nat.add_assoc])
  have hL2 : Word.shiftLeft
      ((u₁.1.shiftRight u₂.1.src).comp (Word.shiftLeft u₁.1.tgt u₂.1) (by simp)).tgt u₃.1 =
      Word.shiftLeft (u₁.1.tgt + u₂.1.tgt) u₃.1 := by
    simp [Word.tgt_comp]
  have hR1 : u₁.1.shiftRight
      ((u₂.1.shiftRight u₃.1.src).comp (Word.shiftLeft u₂.1.tgt u₃.1) (by simp)).src =
      u₁.1.shiftRight (u₂.1.src + u₃.1.src) := by
    simp [Word.src_comp]
  have hR2 : Word.shiftLeft u₁.1.tgt
        ((u₂.1.shiftRight u₃.1.src).comp (Word.shiftLeft u₂.1.tgt u₃.1) (by simp)) =
      (Word.shiftBoth u₁.1.tgt u₂.1 u₃.1.src).comp
        (Word.shiftLeft (u₁.1.tgt + u₂.1.tgt) u₃.1) (by simp) := by
    rw [← Word.shiftLeft_comp u₁.1.tgt _ _ (by simp) (by simp)]
    exact Word.comp_congr (Word.shiftLeft_shiftRight _ _ _) (Word.shiftLeft_shiftLeft _ _ _) _
      (by simp)
  exact (Word.comp_congr hL1 hL2 (by simp) (by simp [Nat.add_assoc])).trans
    ((Word.comp_assoc _ _ _ (by simp [Nat.add_assoc]) (by simp)
      (by simp [Nat.add_assoc]) (by simp [Nat.add_assoc])).trans
      (Word.comp_congr hR1 hR2 (by simp) (by simp [Nat.add_assoc])).symm)

private lemma id_zero_boxtimes_heq {m n : ℕ} (u : WordHom X m n) :
    HEq ((WordHom.id X 0).boxtimes u) u := by
  refine heq_of_coe_eq (Nat.zero_add m) (Nat.zero_add n) ?_
  have h1 : (Word.id X 0).shiftRight u.1.src = Word.id X u.1.src := by simp
  have h2 : Word.shiftLeft (Word.id X 0).tgt u.1 = u.1 := by simp
  exact (Word.comp_congr h1 h2 (by simp) (by simp)).trans (Word.id_comp u.1 (by simp))

private lemma boxtimes_id_zero {m n : ℕ} (u : WordHom X m n) :
    u.boxtimes (WordHom.id X 0) = u := by
  apply WordHom.ext
  have h1 : u.1.shiftRight (Word.id X 0).src = u.1 := by simp
  have h2 : Word.shiftLeft u.1.tgt (Word.id X 0) = Word.id X u.1.tgt :=
    Word.shiftLeft_id X u.1.tgt 0
  exact (Word.comp_congr h1 h2 (by simp) (by simp)).trans (Word.comp_id u.1 (by simp))

end

end WordHom

private lemma freePreoperad_boxtimes_comp_aux {X : BiindexedSet.{u}}
    {m n o m' n' o' : ℕ} (u : WordHom X m n) (v : WordHom X n o)
    (u' : WordHom X m' n') (v' : WordHom X n' o') :
    WordApprox ((u.boxtimes u').comp (v.boxtimes v')).1
      ((u.comp v).boxtimes (u'.comp v')).1 := by
  have huv : u.1.tgt = v.1.src := u.2.2.trans v.2.1.symm
  have hu'v' : u'.1.tgt = v'.1.src := u'.2.2.trans v'.2.1.symm
  change WordApprox
    (((u.1.shiftRight u'.1.src).comp (Word.shiftLeft u.1.tgt u'.1) (by simp)).comp
      ((v.1.shiftRight v'.1.src).comp (Word.shiftLeft v.1.tgt v'.1) (by simp)) (by simp))
    (((u.1.comp v.1 huv).shiftRight (u'.1.comp v'.1 hu'v').src).comp
      (Word.shiftLeft (u.1.comp v.1 huv).tgt (u'.1.comp v'.1 hu'v')) (by simp))
  have hL : (((u.1.shiftRight u'.1.src).comp (Word.shiftLeft u.1.tgt u'.1) (by simp)).comp
        ((v.1.shiftRight v'.1.src).comp (Word.shiftLeft v.1.tgt v'.1) (by simp))
        (by simp)) =
      (u.1.shiftRight u'.1.src).comp
        (((Word.shiftLeft v.1.src u'.1).comp (v.1.shiftRight u'.1.tgt) (by simp)).comp
          (Word.shiftLeft v.1.tgt v'.1) (by simp))
        (by simp) := by
    have hL_mid : (Word.shiftLeft u.1.tgt u'.1).comp
          ((v.1.shiftRight v'.1.src).comp (Word.shiftLeft v.1.tgt v'.1) (by simp)) (by simp) =
        ((Word.shiftLeft v.1.src u'.1).comp (v.1.shiftRight u'.1.tgt) (by simp)).comp
          (Word.shiftLeft v.1.tgt v'.1) (by simp) :=
      (Word.comp_assoc _ _ _ (by simp) (by simp) (by simp) (by simp)).symm.trans
        (Word.comp_congr (Word.comp_congr (congrArg (fun k ↦ Word.shiftLeft k u'.1) huv)
          (congrArg v.1.shiftRight hu'v'.symm) (by simp) (by simp))
          rfl (by simp) (by simp))
    exact (Word.comp_assoc _ _ _ (by simp) (by simp) (by simp) (by simp)).trans
      (Word.comp_congr rfl hL_mid (by simp) (by simp))
  have hstep : WordApprox
      ((u.1.shiftRight u'.1.src).comp
        (((Word.shiftLeft v.1.src u'.1).comp (v.1.shiftRight u'.1.tgt) (by simp)).comp
          (Word.shiftLeft v.1.tgt v'.1) (by simp))
        (by simp))
      ((u.1.shiftRight u'.1.src).comp
        (((v.1.shiftRight u'.1.src).comp (Word.shiftLeft v.1.tgt u'.1) (by simp)).comp
          (Word.shiftLeft v.1.tgt v'.1) (by simp))
        (by simp)) :=
    WordApprox.comp_left _
      (WordApprox.comp_right (word_interchange_approx v.1 u'.1).symm _ (by simp) (by simp))
      (by simp) (by simp)
  have hR : (u.1.shiftRight u'.1.src).comp
        (((v.1.shiftRight u'.1.src).comp (Word.shiftLeft v.1.tgt u'.1) (by simp)).comp
          (Word.shiftLeft v.1.tgt v'.1) (by simp))
        (by simp) =
      ((u.1.comp v.1 huv).shiftRight (u'.1.comp v'.1 hu'v').src).comp
        (Word.shiftLeft (u.1.comp v.1 huv).tgt (u'.1.comp v'.1 hu'v')) (by simp) := by
    refine (Word.comp_assoc _ _ _ (by simp) (by simp) (by simp) (by simp)).symm.trans
      ((Word.comp_congr (Word.comp_assoc _ _ _ (by simp) (by simp) (by simp) (by simp)).symm
        rfl (by simp) (by simp)).trans
        ((Word.comp_assoc _ _ _ (by simp) (by simp) (by simp) (by simp)).trans ?_))
    exact Word.comp_congr
      ((Word.shiftRight_comp u.1 v.1 u'.1.src huv (by simp)).trans
        (congrArg (Word.comp u.1 v.1 huv).shiftRight (Word.src_comp u'.1 v'.1 hu'v').symm))
      ((Word.shiftLeft_comp v.1.tgt u'.1 v'.1 hu'v' (by simp)).trans
        (congrArg (fun k ↦ Word.shiftLeft k (u'.1.comp v'.1 hu'v'))
          (Word.tgt_comp u.1 v.1 huv).symm)) (by simp) (by simp)
  rw [hL, ← hR]; exact hstep

private lemma wordQuotMk_heq_of_heq {X : BiindexedSet.{u}} {m₁ n₁ m₂ n₂ : ℕ}
    (hm : m₁ = m₂) (hn : n₁ = n₂) {u : WordHom X m₁ n₁} {v : WordHom X m₂ n₂}
    (huv : HEq u v) :
    HEq (Quot.mk (fun a b : WordHom X m₁ n₁ ↦ WordApprox a.1 b.1) u)
      (Quot.mk (fun a b : WordHom X m₂ n₂ ↦ WordApprox a.1 b.1) v) := by
  subst hm hn; cases huv; rfl

/-- The free preoperad `\mathrm{FREE}_0^{\mathrm{pre}}(X) = \mathrm{Words}_0(X) / N_{0, X}`
generated by a biindexed set `X`. -/
def freePreoperad (X : BiindexedSet.{u}) : Preoperad.{u} where
  Hom m n := Quot (fun u v : WordHom X m n ↦ WordApprox u.1 v.1)
  id m := Quot.mk _ (WordHom.id X m)
  comp x y :=
    Quot.liftOn x
      (fun u ↦ Quot.liftOn y (fun v ↦ Quot.mk _ (u.comp v))
        (by
          intro a b hv
          exact Quot.sound (WordApprox.comp_left u.1 hv (u.2.2.trans a.2.1.symm)
            (u.2.2.trans b.2.1.symm))))
      (by
        intro a b hu
        refine Quot.inductionOn y fun v ↦
          Quot.sound (WordApprox.comp_right hu v.1 (a.2.2.trans v.2.1.symm)
            (b.2.2.trans v.2.1.symm)))
  boxtimes x x' :=
    Quot.liftOn x
      (fun u ↦ Quot.liftOn x' (fun u' ↦ Quot.mk _ (u.boxtimes u'))
        (by intro a b hx'; exact Quot.sound (WordApprox.boxtimes_word (WordApprox.refl u.1) hx')))
      (by intro a b hx; refine Quot.inductionOn x' fun u' ↦
        Quot.sound (WordApprox.boxtimes_word hx (WordApprox.refl u'.1)))
  id_comp f := by refine Quot.inductionOn f fun u ↦ congrArg (Quot.mk _) (WordHom.id_comp u)
  comp_id f := by refine Quot.inductionOn f fun u ↦ congrArg (Quot.mk _) (WordHom.comp_id u)
  comp_assoc f g h := by
    refine Quot.inductionOn f fun u ↦ Quot.inductionOn g fun v ↦ Quot.inductionOn h fun w ↦
      congrArg (Quot.mk _) (WordHom.comp_assoc u v w)
  id_boxtimes_id m m' := by exact congrArg (Quot.mk _) (WordHom.id_boxtimes_id X m m')
  boxtimes_comp u v u' v' := by
    refine Quot.inductionOn u fun a ↦ Quot.inductionOn v fun b ↦
      Quot.inductionOn u' fun a' ↦ Quot.inductionOn v' fun b' ↦
        Quot.sound (freePreoperad_boxtimes_comp_aux a b a' b')
  boxtimes_assoc_heq {m₁ n₁ m₂ n₂ m₃ n₃} x₁ x₂ x₃ := by
    refine Quot.inductionOn x₁ fun u₁ ↦ Quot.inductionOn x₂ fun u₂ ↦ Quot.inductionOn x₃ fun u₃ ↦
      wordQuotMk_heq_of_heq (Nat.add_assoc m₁ m₂ m₃) (Nat.add_assoc n₁ n₂ n₃)
        (WordHom.boxtimes_assoc_heq u₁ u₂ u₃)
  id_zero_boxtimes_heq {m n} x := by
    refine Quot.inductionOn x fun u ↦
      wordQuotMk_heq_of_heq (Nat.zero_add m) (Nat.zero_add n) (WordHom.id_zero_boxtimes_heq u)
  boxtimes_id_zero x := by
    refine Quot.inductionOn x fun u ↦ congrArg (Quot.mk _) (WordHom.boxtimes_id_zero u)

/-- Morphism space `\mathrm{FREE}_0^{\mathrm{pre}}(X)(m, n)` obtained by quotienting words of
source `m` and target `n` modulo the congruence `WordApprox` (`N_{0, X}`). -/
abbrev FreePreHom (X : BiindexedSet.{u}) (m n : ℕ) : Type u := (freePreoperad X).Hom m n

theorem FreePreHom_def (X : BiindexedSet.{u}) (m n : ℕ) :
    FreePreHom X m n = Quot (fun u v : WordHom X m n ↦ WordApprox u.1 v.1) := rfl

/-- Quotient class `[u] ∈ \mathrm{FREE}_0^{\mathrm{pre}}(X)(m, n)` of a word morphism
`u : WordHom X m n`. -/
def wordQuotMk {X : BiindexedSet.{u}} {m n : ℕ} (u : WordHom X m n) : FreePreHom X m n :=
  Quot.mk (fun a b : WordHom X m n ↦ WordApprox a.1 b.1) u

theorem wordQuotMk_def {X : BiindexedSet.{u}} {m n : ℕ} (u : WordHom X m n) :
    wordQuotMk u = Quot.mk (fun a b : WordHom X m n ↦ WordApprox a.1 b.1) u := rfl

/-- Quotient class `[w] ∈ \mathrm{FREE}_0^{\mathrm{pre}}(X)(w.src, w.tgt)` of a word `w`. -/
def Word.toFreePre {X : BiindexedSet.{u}} (w : Word X) : FreePreHom X w.src w.tgt :=
  wordQuotMk ⟨w, rfl, rfl⟩

theorem Word.toFreePre_def {X : BiindexedSet.{u}} (w : Word X) :
    w.toFreePre = wordQuotMk ⟨w, rfl, rfl⟩ := rfl

/-- Quotient class `[w] ∈ \mathrm{FREE}_0^{\mathrm{pre}}(X)(m, n)` of a word `w` with explicit
source and target arity proofs `hs : w.src = m` and `ht : w.tgt = n`. -/
def Word.toFreePreAt {X : BiindexedSet.{u}} {m n : ℕ} (w : Word X)
    (hs : w.src = m) (ht : w.tgt = n) : FreePreHom X m n :=
  wordQuotMk ⟨w, hs, ht⟩

theorem Word.toFreePreAt_def {X : BiindexedSet.{u}} {m n : ℕ} (w : Word X)
    (hs : w.src = m) (ht : w.tgt = n) : w.toFreePreAt hs ht = wordQuotMk ⟨w, hs, ht⟩ := rfl

theorem Word.toFreePreAt_rfl {X : BiindexedSet.{u}} (w : Word X) :
    w.toFreePreAt rfl rfl = w.toFreePre := rfl

theorem wordQuotMk_eq_toFreePreAt {X : BiindexedSet.{u}} {m n : ℕ} (u : WordHom X m n) :
    wordQuotMk u = u.1.toFreePreAt u.2.1 u.2.2 := rfl

/-- Two word morphisms in `WordHom X m n` represent the same class in `FreePreHom X m n` if and
only if their underlying words satisfy `WordApprox` (`N_{0, X}`). -/
@[simp] theorem wordQuotMk_eq_iff {X : BiindexedSet.{u}} {m n : ℕ} (u v : WordHom X m n) :
    wordQuotMk u = wordQuotMk v ↔ WordApprox u.1 v.1 := by
  have heqv : Equivalence (fun a b : WordHom X m n ↦ WordApprox a.1 b.1) :=
    ⟨fun a ↦ WordApprox.refl a.1, fun h ↦ WordApprox.symm h, fun h₁ h₂ ↦ WordApprox.trans h₁ h₂⟩
  exact heqv.quot_mk_eq_iff u v

/-- Exactness criterion on `Word.toFreePreAt`: two words with matching arities represent the same
class in `FreePreHom X m n` if and only if they satisfy `WordApprox`. -/
theorem Word.toFreePreAt_eq_iff {X : BiindexedSet.{u}} {m n : ℕ} {w₁ w₂ : Word X}
    (hs₁ : w₁.src = m) (ht₁ : w₁.tgt = n) (hs₂ : w₂.src = m) (ht₂ : w₂.tgt = n) :
    w₁.toFreePreAt hs₁ ht₁ = w₂.toFreePreAt hs₂ ht₂ ↔ WordApprox w₁ w₂ :=
  wordQuotMk_eq_iff ⟨w₁, hs₁, ht₁⟩ ⟨w₂, hs₂, ht₂⟩

/-- Congruence sound rule for `wordQuotMk` under `WordApprox`. -/
theorem wordQuotMk_sound {X : BiindexedSet.{u}} {m n : ℕ} {u v : WordHom X m n}
    (h : WordApprox u.1 v.1) : wordQuotMk u = wordQuotMk v :=
  Quot.sound h

/-- Congruence sound rule for `Word.toFreePreAt` under `WordApprox`. -/
theorem Word.toFreePreAt_sound {X : BiindexedSet.{u}} {m n : ℕ} {w₁ w₂ : Word X}
    {hs₁ : w₁.src = m} {ht₁ : w₁.tgt = n} {hs₂ : w₂.src = m} {ht₂ : w₂.tgt = n}
    (h : WordApprox w₁ w₂) : w₁.toFreePreAt hs₁ ht₁ = w₂.toFreePreAt hs₂ ht₂ :=
  Quot.sound h

/-- Equality of `Word.toFreePreAt` under propositional equality of underlying words. -/
theorem Word.toFreePreAt_congr {X : BiindexedSet.{u}} {m n : ℕ} {w₁ w₂ : Word X}
    (hw : w₁ = w₂) (hs₁ : w₁.src = m) (ht₁ : w₁.tgt = n)
    (hs₂ : w₂.src = m) (ht₂ : w₂.tgt = n) :
    w₁.toFreePreAt hs₁ ht₁ = w₂.toFreePreAt hs₂ ht₂ := by
  subst hw; rfl

/-- Heterogeneous equality of `Word.toFreePreAt` across equal arities and `WordApprox`. -/
theorem Word.toFreePreAt_heq {X : BiindexedSet.{u}} {m₁ n₁ m₂ n₂ : ℕ} {w₁ w₂ : Word X}
    (hs₁ : w₁.src = m₁) (ht₁ : w₁.tgt = n₁) (hs₂ : w₂.src = m₂) (ht₂ : w₂.tgt = n₂)
    (h : WordApprox w₁ w₂) : HEq (w₁.toFreePreAt hs₁ ht₁) (w₂.toFreePreAt hs₂ ht₂) := by
  have hm : m₁ = m₂ := hs₁.symm.trans (h.src_eq.trans hs₂)
  have hn : n₁ = n₂ := ht₁.symm.trans (h.tgt_eq.trans ht₂)
  subst hm hn; exact heq_of_eq (Word.toFreePreAt_sound h)

/-- Surjectivity of `wordQuotMk` onto `FreePreHom X m n`. -/
theorem wordQuotMk_surjective (X : BiindexedSet.{u}) (m n : ℕ) :
    Function.Surjective (@wordQuotMk X m n) :=
  Quot.exists_rep

/-- Quotient induction principle for `FreePreHom X m n`. -/
theorem freePreHom_ind {X : BiindexedSet.{u}} {m n : ℕ} {motive : FreePreHom X m n → Prop}
    (h : ∀ u : WordHom X m n, motive (wordQuotMk u)) (x : FreePreHom X m n) : motive x :=
  Quot.inductionOn x h

@[simp] theorem freePreoperad_id (X : BiindexedSet.{u}) (m : ℕ) :
    (freePreoperad X).id m = wordQuotMk (WordHom.id X m) := rfl

theorem freePreoperad_id_eq_toFreePreAt (X : BiindexedSet.{u}) (m : ℕ) :
    (freePreoperad X).id m = (Word.id X m).toFreePreAt (Word.src_id X m) (Word.tgt_id X m) := rfl

@[simp] theorem freePreoperad_comp_mk {X : BiindexedSet.{u}} {m n o : ℕ}
    (u : WordHom X m n) (v : WordHom X n o) :
    (freePreoperad X).comp (wordQuotMk u) (wordQuotMk v) = wordQuotMk (u.comp v) := rfl

@[simp] theorem freePreoperad_boxtimes_mk {X : BiindexedSet.{u}} {m n m' n' : ℕ}
    (u : WordHom X m n) (u' : WordHom X m' n') :
    (freePreoperad X).boxtimes (wordQuotMk u) (wordQuotMk u') = wordQuotMk (u.boxtimes u') := rfl

/-- Composition formula on `Word.toFreePreAt` representatives in `freePreoperad X`. -/
theorem freePreoperad_comp_toFreePreAt {X : BiindexedSet.{u}} {m n o : ℕ}
    (u v : Word X) (hsu : u.src = m) (htu : u.tgt = n) (hsv : v.src = n) (htv : v.tgt = o)
    (huv : u.tgt = v.src := htu.trans hsv.symm) :
    (freePreoperad X).comp (u.toFreePreAt hsu htu) (v.toFreePreAt hsv htv) =
      (u.comp v huv).toFreePreAt (by simp [hsu]) (by simp [htv]) := rfl

/-- Horizontal product formula on `Word.toFreePreAt` representatives in `freePreoperad X`. -/
theorem freePreoperad_boxtimes_toFreePreAt {X : BiindexedSet.{u}} {m n m' n' : ℕ}
    (w w' : Word X) (hsw : w.src = m) (htw : w.tgt = n) (hsw' : w'.src = m') (htw' : w'.tgt = n') :
    (freePreoperad X).boxtimes (w.toFreePreAt hsw htw) (w'.toFreePreAt hsw' htw') =
      ((w.shiftRight w'.src).comp (Word.shiftLeft w.tgt w') (by simp)).toFreePreAt
        (by simp [hsw, hsw']) (by simp [htw, htw']) := rfl

/-- Left shift `id_q ⊠ [w] = [q ◁ w]` in `freePreoperad X`. -/
theorem freePreoperad_id_boxtimes_toFreePreAt {X : BiindexedSet.{u}} (q : ℕ) {m n : ℕ}
    (w : Word X) (hsw : w.src = m) (htw : w.tgt = n) :
    (freePreoperad X).boxtimes ((freePreoperad X).id q) (w.toFreePreAt hsw htw) =
      (Word.shiftLeft q w).toFreePreAt (by simp [hsw]) (by simp [htw]) := by
  rw [freePreoperad_id_eq_toFreePreAt, freePreoperad_boxtimes_toFreePreAt]
  refine Word.toFreePreAt_congr ?_ _ _ _ _
  have h1 : (Word.id X q).shiftRight w.src = Word.id X (q + w.src) := by simp
  have h2 : Word.shiftLeft (Word.id X q).tgt w = Word.shiftLeft q w := by simp
  exact (Word.comp_congr h1 h2 _ (by simp)).trans (Word.id_comp (Word.shiftLeft q w) (by simp))

/-- Right shift `[w] ⊠ id_p = [w ▷ p]` in `freePreoperad X`. -/
theorem freePreoperad_toFreePreAt_boxtimes_id {X : BiindexedSet.{u}} {m n : ℕ}
    (w : Word X) (hsw : w.src = m) (htw : w.tgt = n) (p : ℕ) :
    (freePreoperad X).boxtimes (w.toFreePreAt hsw htw) ((freePreoperad X).id p) =
      (w.shiftRight p).toFreePreAt (by simp [hsw]) (by simp [htw]) := by
  rw [freePreoperad_id_eq_toFreePreAt, freePreoperad_boxtimes_toFreePreAt]
  refine Word.toFreePreAt_congr ?_ _ _ _ _
  have h1 : w.shiftRight (Word.id X p).src = w.shiftRight p := by simp
  have h2 : Word.shiftLeft w.tgt (Word.id X p) = Word.id X (w.tgt + p) := by simp
  exact (Word.comp_congr h1 h2 _ (by simp)).trans (Word.comp_id (w.shiftRight p) (by simp))

/-! ### Categorical quotient-category bridge for `FREE_0^pre(X)` -/

/-- Categorical `HomRel` on `WordsObj X` corresponding to `WordApprox` (`N_{0, X}`). -/
def freeWordHomRel (X : BiindexedSet.{u}) : HomRel (WordsObj X) :=
  fun _ _ u v ↦ WordApprox u.1 v.1

theorem freeWordHomRel_def (X : BiindexedSet.{u}) :
    freeWordHomRel X = fun _ _ u v ↦ WordApprox u.1 v.1 := rfl

@[simp] theorem freeWordHomRel_iff (X : BiindexedSet.{u}) {a b : WordsObj X} (u v : a ⟶ b) :
    freeWordHomRel X u v ↔ WordApprox u.1 v.1 := Iff.rfl

/-- `freeWordHomRel X` is a `CategoryTheory.Congruence` on `WordsObj X`. -/
instance instCongruenceFreeWordHomRel (X : BiindexedSet.{u}) :
    CategoryTheory.Congruence (freeWordHomRel X) where
  comp_left := by
    intro _ _ _ f g g' hg
    change WordApprox (f.comp g).1 (f.comp g').1
    rw [WordHom.coe_comp, WordHom.coe_comp]
    exact WordApprox.comp_left f.1 hg (f.2.2.trans g.2.1.symm) (f.2.2.trans g'.2.1.symm)
  comp_right := by
    intro _ _ _ f f' g hf
    change WordApprox (f.comp g).1 (f'.comp g).1
    rw [WordHom.coe_comp, WordHom.coe_comp]
    exact WordApprox.comp_right hf g.1 (f.2.2.trans g.2.1.symm) (f'.2.2.trans g.2.1.symm)
  equivalence :=
    ⟨fun u ↦ WordApprox.refl u.1, fun h ↦ WordApprox.symm h, fun h₁ h₂ ↦ WordApprox.trans h₁ h₂⟩

/-- Canonical functor from `(freePreoperad X).Obj` to
`CategoryTheory.Quotient (freeWordHomRel X)`. -/
def freePreObjToQuotientFunctor (X : BiindexedSet.{u}) :
    CategoryTheory.Functor (freePreoperad X).Obj (CategoryTheory.Quotient (freeWordHomRel X)) where
  obj a := (CategoryTheory.Quotient.functor (freeWordHomRel X)).obj ⟨a.val⟩
  map f :=
    Quot.liftOn f (fun u ↦ (CategoryTheory.Quotient.functor (freeWordHomRel X)).map u)
      (by intro _ _ hu; exact CategoryTheory.Quotient.sound (freeWordHomRel X) hu)
  map_id _ := by rfl
  map_comp f g := by refine Quot.inductionOn f fun _ ↦ Quot.inductionOn g fun _ ↦ rfl

@[simp] theorem freePreObjToQuotientFunctor_map_mk (X : BiindexedSet.{u})
    {a b : (freePreoperad X).Obj} (u : WordHom X a.val b.val) :
    (freePreObjToQuotientFunctor X).map (wordQuotMk u : a ⟶ b) =
      (CategoryTheory.Quotient.functor (freeWordHomRel X)).map
        (u : (⟨a.val⟩ : WordsObj X) ⟶ ⟨b.val⟩) := rfl

/-- Canonical functor from `CategoryTheory.Quotient (freeWordHomRel X)` to
`(freePreoperad X).Obj`. -/
def quotientToFreePreObjFunctor (X : BiindexedSet.{u}) :
    CategoryTheory.Functor (CategoryTheory.Quotient (freeWordHomRel X)) (freePreoperad X).Obj :=
  CategoryTheory.Quotient.lift (freeWordHomRel X)
    { obj := fun a ↦ ⟨a.val⟩
      map := fun u ↦ wordQuotMk u
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
    (fun _ _ _ _ h ↦ Quot.sound h)

@[simp] theorem quotientToFreePreObjFunctor_map_mk (X : BiindexedSet.{u})
    {a b : WordsObj X} (u : a ⟶ b) :
    (quotientToFreePreObjFunctor X).map
      ((CategoryTheory.Quotient.functor (freeWordHomRel X)).map u) = wordQuotMk u := rfl

/-- Categorical equivalence witnessing `\mathrm{FREE}_0^{\mathrm{pre}}(X) \simeq
\mathrm{Words}_0(X) / N_{0, X}` via Mathlib's `CategoryTheory.Quotient`. -/
def freePreObjQuotientEquivalence (X : BiindexedSet.{u}) :
    CategoryTheory.Equivalence (freePreoperad X).Obj
      (CategoryTheory.Quotient (freeWordHomRel X)) where
  functor := freePreObjToQuotientFunctor X
  inverse := quotientToFreePreObjFunctor X
  unitIso :=
    CategoryTheory.NatIso.ofComponents (fun _ ↦ CategoryTheory.Iso.refl _)
      (by
        rintro ⟨m⟩ ⟨n⟩ f
        refine Quot.inductionOn f fun u ↦ ?_
        exact ((freePreoperad X).comp_id (wordQuotMk u)).trans
          ((freePreoperad X).id_comp (wordQuotMk u)).symm)
  counitIso :=
    CategoryTheory.NatIso.ofComponents (fun _ ↦ CategoryTheory.Iso.refl _)
      (by
        rintro ⟨⟨m⟩⟩ ⟨⟨n⟩⟩ f
        refine Quot.inductionOn f fun u ↦ ?_
        let Q := CategoryTheory.Quotient.functor (freeWordHomRel X)
        change CategoryTheory.CategoryStruct.comp (Q.map (u : (⟨m⟩ : WordsObj X) ⟶ ⟨n⟩))
            (CategoryTheory.CategoryStruct.id (Q.obj ⟨n⟩)) =
          CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.id (Q.obj ⟨m⟩))
            (Q.map (u : (⟨m⟩ : WordsObj X) ⟶ ⟨n⟩))
        rw [CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp])
  functor_unitIso_comp := by
    rintro ⟨m⟩
    exact CategoryTheory.Category.id_comp
      (CategoryTheory.CategoryStruct.id
        ((CategoryTheory.Quotient.functor (freeWordHomRel X)).obj ⟨m⟩))

theorem freePreObjQuotientEquivalence_functor (X : BiindexedSet.{u}) :
    (freePreObjQuotientEquivalence X).functor = freePreObjToQuotientFunctor X := rfl

theorem freePreObjQuotientEquivalence_inverse (X : BiindexedSet.{u}) :
    (freePreObjQuotientEquivalence X).inverse = quotientToFreePreObjFunctor X := rfl

/-! ### Computational rules for length-zero words and triple horizontal products -/

/-- Composition of length-zero map words in `freePreoperad X`: `[g^op] · [f^op] = [(f · g)^op]`,
matching reversed composition in `map0Op`. -/
theorem freePreoperad_comp_ofMap_opMk (X : BiindexedSet.{u}) {m n o : ℕ}
    (f : map0.Hom m n) (g : map0.Hom n o) :
    (freePreoperad X).comp
      ((Word.ofMap (Preoperad.opMk g) : Word X).toFreePreAt (Word.src_ofMap _) (Word.tgt_ofMap _))
      ((Word.ofMap (Preoperad.opMk f) : Word X).toFreePreAt (Word.src_ofMap _) (Word.tgt_ofMap _)) =
      (Word.ofMap (Preoperad.opMk (map0.comp f g)) : Word X).toFreePreAt
        (Word.src_ofMap _) (Word.tgt_ofMap _) :=
  (freePreoperad_comp_toFreePreAt _ _ _ _ _ _ rfl).trans
    (Word.toFreePreAt_congr (Word.comp_ofMap_ofMap _ _ rfl) _ _ _ _)

/-- Horizontal product of length-zero map words in `freePreoperad X`:
`[f^op] ⊠ [f'^op] = [f^op ⊠ f'^op]`. -/
theorem freePreoperad_boxtimes_ofMap (X : BiindexedSet.{u}) {m n m' n' : ℕ}
    (f : map0Op.Hom m n) (f' : map0Op.Hom m' n') :
    (freePreoperad X).boxtimes
      ((Word.ofMap f : Word X).toFreePreAt (Word.src_ofMap f) (Word.tgt_ofMap f))
      ((Word.ofMap f' : Word X).toFreePreAt (Word.src_ofMap f') (Word.tgt_ofMap f')) =
      (Word.ofMap (map0Op.boxtimes f f') : Word X).toFreePreAt
        (Word.src_ofMap _) (Word.tgt_ofMap _) := by
  refine (freePreoperad_boxtimes_toFreePreAt _ _ _ _ _ _).trans
    (Word.toFreePreAt_congr ?_ _ _ _ _)
  have h1 : (Word.ofMap f : Word X).shiftRight (Word.ofMap f' : Word X).src =
      Word.ofMap (map0Op.boxtimes f (map0Op.id m')) := by
    rw [Word.src_ofMap, Word.shiftRight_ofMap]
  have h2 : Word.shiftLeft (Word.ofMap f : Word X).tgt (Word.ofMap f' : Word X) =
      Word.ofMap (map0Op.boxtimes (map0Op.id n) f') := by
    rw [Word.tgt_ofMap, Word.shiftLeft_ofMap]
  exact (Word.comp_congr h1 h2 _ (by simp)).trans
    ((Word.comp_ofMap_ofMap _ _ _).trans
      (congrArg Word.ofMap (map0Op.comp_boxtimes_id_id_boxtimes f f')))

/-- Triple horizontal product formula in `freePreoperad X`:
`[w] ⊠ [w'] ⊠ [w''] = [(w ▷ (w'.src + w''.src)) · (w.tgt ◁ w' ▷ w''.src) ·
((w.tgt + w'.tgt) ◁ w'')]`. -/
theorem freePreoperad_triple_boxtimes {X : BiindexedSet.{u}} (w w' w'' : Word X) :
    (freePreoperad X).boxtimes
      ((freePreoperad X).boxtimes (w.toFreePreAt rfl rfl) (w'.toFreePreAt rfl rfl))
      (w''.toFreePreAt rfl rfl) =
      (((w.shiftRight (w'.src + w''.src)).comp
        (Word.shiftBoth w.tgt w' w''.src) (by simp [Nat.add_assoc])).comp
        (Word.shiftLeft (w.tgt + w'.tgt) w'') (by simp [Nat.add_assoc])).toFreePreAt
        (by simp [Nat.add_assoc]) (by simp [Nat.add_assoc]) := by
  rw [freePreoperad_boxtimes_toFreePreAt, freePreoperad_boxtimes_toFreePreAt]
  refine Word.toFreePreAt_congr (Word.comp_congr ?_ ?_ _ (by simp [Nat.add_assoc])) _ _ _ _
  · rw [← Word.shiftRight_comp _ _ w''.src (by simp) (by simp)]
    exact Word.comp_congr (Word.shiftRight_shiftRight w w'.src w''.src)
      (Word.shiftRight_shiftLeft w.tgt w' w''.src) _ (by simp [Nat.add_assoc])
  · simp [Word.tgt_comp]

/-- Generator identity `[id_l^op] ⊠ [(0, x, 0)] ⊠ [id_r^op] = [(l, x, r)]` in `freePreoperad X`. -/
theorem freePreoperad_id_boxtimes_ofGen_boxtimes_id {X : BiindexedSet.{u}}
    (l : ℕ) (x : X.Carrier) (r : ℕ) :
    (freePreoperad X).boxtimes
      ((freePreoperad X).boxtimes ((freePreoperad X).id l)
        ((Word.ofGen 0 x 0).toFreePreAt (by simp) (by simp)))
      ((freePreoperad X).id r) =
      (Word.ofGen l x r).toFreePreAt rfl rfl := by
  rw [freePreoperad_id_eq_toFreePreAt, freePreoperad_id_eq_toFreePreAt,
    freePreoperad_boxtimes_toFreePreAt, freePreoperad_boxtimes_toFreePreAt]
  refine Word.toFreePreAt_congr ?_ _ _ _ _
  have h1a : (Word.id X l).shiftRight (Word.ofGen 0 x 0).src = Word.id X (l + X.src x) := by simp
  have h1b : Word.shiftLeft (Word.id X l).tgt (Word.ofGen 0 x 0) = Word.ofGen l x 0 := by simp
  have h1 : ((Word.id X l).shiftRight (Word.ofGen 0 x 0).src).comp
      (Word.shiftLeft (Word.id X l).tgt (Word.ofGen 0 x 0)) (by simp) = Word.ofGen l x 0 :=
    (Word.comp_congr h1a h1b _ (by simp)).trans (Word.id_comp (Word.ofGen l x 0) (by simp))
  have h2a : (((Word.id X l).shiftRight (Word.ofGen 0 x 0).src).comp
      (Word.shiftLeft (Word.id X l).tgt (Word.ofGen 0 x 0)) (by simp)).shiftRight
        (Word.id X r).src = Word.ofGen l x r := by rw [h1]; simp
  have h2b : Word.shiftLeft
      (((Word.id X l).shiftRight (Word.ofGen 0 x 0).src).comp
        (Word.shiftLeft (Word.id X l).tgt (Word.ofGen 0 x 0)) (by simp)).tgt
      (Word.id X r) = Word.id X (l + X.tgt x + r) := by rw [h1]; simp
  exact (Word.comp_congr h2a h2b _ (by simp)).trans (Word.comp_id (Word.ofGen l x r) (by simp))

/-! ### Braiding and branching preparation lemmas for `FREE_0^pre(X)` -/

private lemma wordApprox_seMap_right {X : BiindexedSet.{u}} (w : Word X) (p : ℕ) :
    WordApprox
      ((Word.ofMap (Preoperad.opMk (seMap w.src p))).comp (w.shiftRight p) (by simp))
      ((Word.shiftLeft p w).comp (Word.ofMap (Preoperad.opMk (seMap w.tgt p))) (by simp)) := by
  refine Word.comp_length_one_induction (X := X)
    (P := fun w ↦ WordApprox
      ((Word.ofMap (Preoperad.opMk (seMap w.src p))).comp (w.shiftRight p) (by simp))
      ((Word.shiftLeft p w).comp (Word.ofMap (Preoperad.opMk (seMap w.tgt p))) (by simp)))
    (fun v hv ↦ ?_) (fun u v huv hv ih ↦ ?_) w
  · exact WordApprox.of_sim (WordSim.of_sim2
      (wordSim2_iff.mpr ⟨p, 0, 0, v, hv, by simp, by simp⟩))
  · have hv_base : WordApprox
        ((Word.ofMap (Preoperad.opMk (seMap v.src p))).comp (v.shiftRight p) (by simp))
        ((Word.shiftLeft p v).comp (Word.ofMap (Preoperad.opMk (seMap v.tgt p))) (by simp)) :=
      WordApprox.of_sim (WordSim.of_sim2
        (wordSim2_iff.mpr ⟨p, 0, 0, v, Nat.le_of_eq hv, by simp, by simp⟩))
    have eq1 : (Word.ofMap (Preoperad.opMk (seMap (u.comp v huv).src p)) : Word X).comp
          ((u.comp v huv).shiftRight p) (by simp) =
        ((Word.ofMap (Preoperad.opMk (seMap u.src p))).comp (u.shiftRight p) (by simp)).comp
          (v.shiftRight p) (by simp [huv]) := by
      refine (Word.comp_congr (congrArg (fun k ↦ Word.ofMap (Preoperad.opMk (seMap k p)))
          (Word.src_comp u v huv))
        (Word.shiftRight_comp u v p huv (by simp [huv])).symm _ (by simp)).trans ?_
      exact (Word.comp_assoc _ _ _ (by simp) (by simp [huv]) (by simp [huv]) (by simp)).symm
    have step1 := WordApprox.comp_right ih (v.shiftRight p) (by simp [huv]) (by simp [huv])
    have eq2 : ((Word.shiftLeft p u).comp (Word.ofMap (Preoperad.opMk (seMap u.tgt p)))
          (by simp)).comp (v.shiftRight p) (by simp [huv]) =
        (Word.shiftLeft p u).comp
          ((Word.ofMap (Preoperad.opMk (seMap v.src p))).comp (v.shiftRight p) (by simp))
          (by simp [huv]) := by
      refine (Word.comp_assoc _ _ _ (by simp) (by simp [huv]) _ (by simp [huv])).trans ?_
      exact Word.comp_congr rfl (Word.comp_congr
        (congrArg (fun k ↦ Word.ofMap (Preoperad.opMk (seMap k p))) huv) rfl _ _) _ _
    have step2 := WordApprox.comp_left (Word.shiftLeft p u) hv_base (by simp [huv]) (by simp [huv])
    have eq3 : (Word.shiftLeft p u).comp
          ((Word.shiftLeft p v).comp (Word.ofMap (Preoperad.opMk (seMap v.tgt p))) (by simp))
          (by simp [huv]) =
        (Word.shiftLeft p (u.comp v huv)).comp
          (Word.ofMap (Preoperad.opMk (seMap (u.comp v huv).tgt p))) (by simp) := by
      refine (Word.comp_assoc _ _ _ (by simp [huv]) (by simp) (by simp) (by simp [huv])).symm.trans
        ?_
      exact Word.comp_congr (Word.shiftLeft_comp p u v huv (by simp [huv]))
        (congrArg (fun k ↦ Word.ofMap (Preoperad.opMk (seMap k p)))
          (Word.tgt_comp u v huv).symm) _ _
    rw [eq1, ← eq3]
    exact step1.trans (eq2 ▸ step2)

private lemma wordApprox_seMap_left {X : BiindexedSet.{u}} (p : ℕ) (w : Word X) :
    WordApprox
      ((Word.ofMap (Preoperad.opMk (seMap p w.src))).comp (Word.shiftLeft p w) (by simp))
      ((w.shiftRight p).comp (Word.ofMap (Preoperad.opMk (seMap p w.tgt))) (by simp)) := by
  refine Word.comp_length_one_induction (X := X)
    (P := fun w ↦ WordApprox
      ((Word.ofMap (Preoperad.opMk (seMap p w.src))).comp (Word.shiftLeft p w) (by simp))
      ((w.shiftRight p).comp (Word.ofMap (Preoperad.opMk (seMap p w.tgt))) (by simp)))
    (fun v hv ↦ ?_) (fun u v huv hv ih ↦ ?_) w
  · exact WordApprox.of_sim (WordSim.of_sim3
      (wordSim3_iff.mpr ⟨p, 0, 0, v, hv, by simp, by simp⟩))
  · have hv_base : WordApprox
        ((Word.ofMap (Preoperad.opMk (seMap p v.src))).comp (Word.shiftLeft p v) (by simp))
        ((v.shiftRight p).comp (Word.ofMap (Preoperad.opMk (seMap p v.tgt))) (by simp)) :=
      WordApprox.of_sim (WordSim.of_sim3
        (wordSim3_iff.mpr ⟨p, 0, 0, v, Nat.le_of_eq hv, by simp, by simp⟩))
    have eq1 : (Word.ofMap (Preoperad.opMk (seMap p (u.comp v huv).src)) : Word X).comp
          (Word.shiftLeft p (u.comp v huv)) (by simp) =
        ((Word.ofMap (Preoperad.opMk (seMap p u.src))).comp (Word.shiftLeft p u) (by simp)).comp
          (Word.shiftLeft p v) (by simp [huv]) := by
      refine (Word.comp_congr (congrArg (fun k ↦ Word.ofMap (Preoperad.opMk (seMap p k)))
          (Word.src_comp u v huv))
        (Word.shiftLeft_comp p u v huv (by simp [huv])).symm _ (by simp)).trans ?_
      exact (Word.comp_assoc _ _ _ (by simp) (by simp [huv]) (by simp [huv]) (by simp)).symm
    have step1 := WordApprox.comp_right ih (Word.shiftLeft p v) (by simp [huv]) (by simp [huv])
    have eq2 : ((u.shiftRight p).comp (Word.ofMap (Preoperad.opMk (seMap p u.tgt)))
          (by simp)).comp (Word.shiftLeft p v) (by simp [huv]) =
        (u.shiftRight p).comp
          ((Word.ofMap (Preoperad.opMk (seMap p v.src))).comp (Word.shiftLeft p v) (by simp))
          (by simp [huv]) := by
      refine (Word.comp_assoc _ _ _ (by simp) (by simp [huv]) _ (by simp [huv])).trans ?_
      exact Word.comp_congr rfl (Word.comp_congr
        (congrArg (fun k ↦ Word.ofMap (Preoperad.opMk (seMap p k))) huv) rfl _ _) _ _
    have step2 := WordApprox.comp_left (u.shiftRight p) hv_base (by simp [huv]) (by simp [huv])
    have eq3 : (u.shiftRight p).comp
          ((v.shiftRight p).comp (Word.ofMap (Preoperad.opMk (seMap p v.tgt))) (by simp))
          (by simp [huv]) =
        ((u.comp v huv).shiftRight p).comp
          (Word.ofMap (Preoperad.opMk (seMap p (u.comp v huv).tgt))) (by simp) := by
      refine (Word.comp_assoc _ _ _ (by simp [huv]) (by simp) (by simp) (by simp [huv])).symm.trans
        ?_
      exact Word.comp_congr (Word.shiftRight_comp u v p huv (by simp [huv]))
        (congrArg (fun k ↦ Word.ofMap (Preoperad.opMk (seMap p k)))
          (Word.tgt_comp u v huv).symm) _ _
    rw [eq1, ← eq3]
    exact step1.trans (eq2 ▸ step2)

/-- Right braiding identity in `\mathrm{FREE}_0^{\mathrm{pre}}(X)`:
`[\se_{w\so, p}\op \cdot (w \triangleright p)] = [(p \triangleleft w) \cdot \se_{w\ta, p}\op]`. -/
theorem freePreoperad_seMap_right {X : BiindexedSet.{u}} (w : Word X) (p : ℕ) :
    ((Word.ofMap (Preoperad.opMk (seMap w.src p))).comp (w.shiftRight p) (by simp)).toFreePreAt
        rfl rfl =
      ((Word.shiftLeft p w).comp (Word.ofMap (Preoperad.opMk (seMap w.tgt p)))
        (by simp)).toFreePreAt (by simp) (by simp) :=
  Word.toFreePreAt_sound (wordApprox_seMap_right w p)

/-- Left braiding identity in `\mathrm{FREE}_0^{\mathrm{pre}}(X)`:
`[\se_{p, w\so}\op \cdot (p \triangleleft w)] = [(w \triangleright p) \cdot \se_{p, w\ta}\op]`. -/
theorem freePreoperad_seMap_left {X : BiindexedSet.{u}} (p : ℕ) (w : Word X) :
    ((Word.ofMap (Preoperad.opMk (seMap p w.src))).comp (Word.shiftLeft p w) (by simp)).toFreePreAt
        rfl rfl =
      ((w.shiftRight p).comp (Word.ofMap (Preoperad.opMk (seMap p w.tgt)))
        (by simp)).toFreePreAt (by simp) (by simp) :=
  Word.toFreePreAt_sound (wordApprox_seMap_left p w)

/-- Monoidal power compatibility `[w]^{\boxtimes a} = [w^{\boxtimes a}]` in
`\mathrm{FREE}_0^{\mathrm{pre}}(X)`. -/
theorem freePreoperad_tensorPow_toFreePre {X : BiindexedSet.{u}} (a : ℕ) (w : Word X) :
    (freePreoperad X).tensorPow a w.toFreePre =
      (Word.tensorPow a w).toFreePreAt (Word.src_tensorPow a w) (Word.tgt_tensorPow a w) := by
  induction a with
  | zero => exact freePreoperad_id_eq_toFreePreAt X 0
  | succ a ih =>
    change (freePreoperad X).boxtimes ((freePreoperad X).tensorPow a w.toFreePre) w.toFreePre = _
    rw [ih, ← Word.toFreePreAt_rfl, freePreoperad_boxtimes_toFreePreAt]
    exact Word.toFreePreAt_congr (Word.tensorPow_succ a w).symm _ _ _ _

/-- Variant of `freePreoperad_tensorPow_toFreePre` for `Word.toFreePreAt w hsw htw`. -/
theorem freePreoperad_tensorPow_toFreePreAt {X : BiindexedSet.{u}} (a : ℕ) {m n : ℕ}
    (w : Word X) (hsw : w.src = m) (htw : w.tgt = n) :
    (freePreoperad X).tensorPow a (w.toFreePreAt hsw htw) =
      (Word.tensorPow a w).toFreePreAt (by simp [hsw]) (by simp [htw]) := by
  subst hsw htw
  exact freePreoperad_tensorPow_toFreePre a w

/-- Multiplicativity of monoidal powers over word composition in
`\mathrm{FREE}_0^{\mathrm{pre}}(X)`: `[u \cdot v]^{\boxtimes a} = [u]^{\boxtimes a} \cdot
[v]^{\boxtimes a}`. -/
theorem freePreoperad_tensorPow_comp {X : BiindexedSet.{u}} (a : ℕ) {m n o : ℕ}
    (u v : Word X) (hsu : u.src = m) (htu : u.tgt = n) (hsv : v.src = n) (htv : v.tgt = o)
    (huv : u.tgt = v.src := htu.trans hsv.symm) :
    (freePreoperad X).tensorPow a
        ((u.comp v huv).toFreePreAt (by simp [hsu]) (by simp [htv])) =
      (freePreoperad X).comp
        ((freePreoperad X).tensorPow a (u.toFreePreAt hsu htu))
        ((freePreoperad X).tensorPow a (v.toFreePreAt hsv htv)) :=
  (freePreoperad X).tensorPow_comp a (u.toFreePreAt hsu htu) (v.toFreePreAt hsv htv)

private lemma wordApprox_tensorPow_comp {X : BiindexedSet.{u}} (a : ℕ) (u v : Word X)
    (huv : u.tgt = v.src) :
    WordApprox (Word.tensorPow a (u.comp v huv))
      ((Word.tensorPow a u).comp (Word.tensorPow a v) (by simp [huv])) := by
  refine (Word.toFreePreAt_eq_iff (m := u.src * a) (n := v.tgt * a)
    (by simp) (by simp) (by simp) (by simp)).mp ?_
  have hL := (freePreoperad_tensorPow_toFreePreAt (m := u.src) (n := v.tgt) a (u.comp v huv)
    (by simp) (by simp)).symm
  have hM := freePreoperad_tensorPow_comp a u v rfl huv rfl rfl huv
  have hR1 := freePreoperad_tensorPow_toFreePreAt a u rfl huv
  have hR2 := freePreoperad_tensorPow_toFreePreAt a v rfl rfl
  have hC := freePreoperad_comp_toFreePreAt (m := u.src * a) (n := v.src * a) (o := v.tgt * a)
    (Word.tensorPow a u) (Word.tensorPow a v)
    (by simp) (by simp [huv]) (by simp) (by simp) (by simp [huv])
  exact hL.trans (hM.trans ((congrArg₂ (freePreoperad X).comp hR1 hR2).trans hC))

private lemma wordApprox_heMap_branching {X : BiindexedSet.{u}} (a : ℕ) (w : Word X) :
    WordApprox
      ((Word.ofMap (Preoperad.opMk (heMap a w.src))).comp (Word.tensorPow a w) (by simp))
      (w.comp (Word.ofMap (Preoperad.opMk (heMap a w.tgt))) (by simp)) := by
  refine Word.comp_length_one_induction (X := X)
    (P := fun w ↦ WordApprox
      ((Word.ofMap (Preoperad.opMk (heMap a w.src))).comp (Word.tensorPow a w) (by simp))
      (w.comp (Word.ofMap (Preoperad.opMk (heMap a w.tgt))) (by simp)))
    (fun v hv ↦ ?_) (fun u v huv hv ih ↦ ?_) w
  · exact WordApprox.of_sim (WordSim.of_sim4
      (wordSim4_iff.mpr ⟨a, 0, 0, v, hv, by simp, by simp⟩))
  · have hv_base : WordApprox
        ((Word.ofMap (Preoperad.opMk (heMap a v.src))).comp (Word.tensorPow a v) (by simp))
        (v.comp (Word.ofMap (Preoperad.opMk (heMap a v.tgt))) (by simp)) :=
      WordApprox.of_sim (WordSim.of_sim4
        (wordSim4_iff.mpr ⟨a, 0, 0, v, Nat.le_of_eq hv, by simp, by simp⟩))
    have eq1 : (Word.ofMap (Preoperad.opMk (heMap a (u.comp v huv).src)) : Word X).comp
          (Word.tensorPow a (u.comp v huv)) (by simp) =
        (Word.ofMap (Preoperad.opMk (heMap a u.src))).comp
          (Word.tensorPow a (u.comp v huv)) (by simp) :=
      Word.comp_congr (congrArg (fun k ↦ Word.ofMap (Preoperad.opMk (heMap a k)))
        (Word.src_comp u v huv)) rfl _ _
    have step0 : WordApprox
        ((Word.ofMap (Preoperad.opMk (heMap a u.src))).comp
          (Word.tensorPow a (u.comp v huv)) (by simp))
        (((Word.ofMap (Preoperad.opMk (heMap a u.src))).comp
          (Word.tensorPow a u) (by simp)).comp (Word.tensorPow a v) (by simp [huv])) := by
      have hcomp := WordApprox.comp_left (Word.ofMap (Preoperad.opMk (heMap a u.src)) : Word X)
        (wordApprox_tensorPow_comp a u v huv) (by simp) (by simp)
      have hassoc : (Word.ofMap (Preoperad.opMk (heMap a u.src)) : Word X).comp
            ((Word.tensorPow a u).comp (Word.tensorPow a v) (by simp [huv])) (by simp) =
          ((Word.ofMap (Preoperad.opMk (heMap a u.src))).comp
            (Word.tensorPow a u) (by simp)).comp (Word.tensorPow a v) (by simp [huv]) :=
        (Word.comp_assoc _ _ _ (by simp) (by simp [huv]) (by simp [huv]) (by simp)).symm
      exact hassoc ▸ hcomp
    have step1 := WordApprox.comp_right ih (Word.tensorPow a v) (by simp [huv]) (by simp [huv])
    have eq2 : (u.comp (Word.ofMap (Preoperad.opMk (heMap a u.tgt))) (by simp)).comp
          (Word.tensorPow a v) (by simp [huv]) =
        u.comp ((Word.ofMap (Preoperad.opMk (heMap a v.src))).comp
          (Word.tensorPow a v) (by simp)) (by simp [huv]) := by
      refine (Word.comp_assoc _ _ _ (by simp) (by simp [huv]) _ (by simp [huv])).trans ?_
      exact Word.comp_congr rfl (Word.comp_congr
        (congrArg (fun k ↦ Word.ofMap (Preoperad.opMk (heMap a k))) huv) rfl _ _) _ _
    have step2 := WordApprox.comp_left u hv_base (by simp [huv]) (by simp [huv])
    have eq3 : u.comp (v.comp (Word.ofMap (Preoperad.opMk (heMap a v.tgt))) (by simp))
          (by simp [huv]) =
        (u.comp v huv).comp (Word.ofMap (Preoperad.opMk (heMap a (u.comp v huv).tgt)))
          (by simp) := by
      refine (Word.comp_assoc _ _ _ huv (by simp) (by simp) (by simp [huv])).symm.trans ?_
      exact Word.comp_congr rfl (congrArg (fun k ↦ Word.ofMap (Preoperad.opMk (heMap a k)))
        (Word.tgt_comp u v huv).symm) _ _
    rw [eq1, ← eq3]
    exact step0.trans (step1.trans (eq2 ▸ step2))

/-- Branching identity in `\mathrm{FREE}_0^{\mathrm{pre}}(X)`:
`[\he_{a, w\so}\op] \cdot [w]^{\boxtimes a} = [w] \cdot [\he_{a, w\ta}\op]`. -/
theorem freePreoperad_heMap_branching {X : BiindexedSet.{u}} (a : ℕ) (w : Word X) :
    (freePreoperad X).comp
        ((Word.ofMap (Preoperad.opMk (heMap a w.src)) : Word X).toFreePreAt
          (Word.src_ofMap _) (Word.tgt_ofMap _))
        ((freePreoperad X).tensorPow a w.toFreePre) =
      (freePreoperad X).comp
        w.toFreePre
        ((Word.ofMap (Preoperad.opMk (heMap a w.tgt)) : Word X).toFreePreAt
          (Word.src_ofMap _) (Word.tgt_ofMap _)) := by
  rw [freePreoperad_tensorPow_toFreePre a w, ← Word.toFreePreAt_rfl w,
    freePreoperad_comp_toFreePreAt, freePreoperad_comp_toFreePreAt]
  exact Word.toFreePreAt_sound (wordApprox_heMap_branching a w)

/-! ### Structure morphism and free Eggert-operad `FREE_0(X)` -/

/-- Canonical structure morphism `\mathfrak{f}_{0, X} : \mathrm{Map}_0^{\mathrm{op}} →
\mathrm{FREE}_0^{\mathrm{pre}}(X)` sending `f^{\mathrm{op}}` to `[f^{\mathrm{op}}]`. -/
def freeStructHom (X : BiindexedSet.{u}) : PreoperadHom map0Op (freePreoperad X) where
  map f := (Word.ofMap f : Word X).toFreePreAt (Word.src_ofMap f) (Word.tgt_ofMap f)
  map_id _ := by rfl
  map_comp u v := by
    rw [freePreoperad_comp_toFreePreAt]
    exact Word.toFreePreAt_congr (Word.comp_ofMap_ofMap u v rfl).symm _ _ _ _
  map_boxtimes u u' := by exact (freePreoperad_boxtimes_ofMap X u u').symm

theorem freeStructHom_map_def (X : BiindexedSet.{u}) {m n : ℕ} (f : map0Op.Hom m n) :
    (freeStructHom X).map f =
      (Word.ofMap f : Word X).toFreePreAt (Word.src_ofMap f) (Word.tgt_ofMap f) := rfl

/-- The structure morphism `\mathfrak{f}_{0, X}` satisfies the Eggert-operad braiding property
on `\mathrm{FREE}_0^{\mathrm{pre}}(X)`. -/
theorem freeStructHom_braiding (X : BiindexedSet.{u}) {m n m' n' : ℕ}
    (x : (freePreoperad X).Hom m n) (x' : (freePreoperad X).Hom m' n') :
    (freePreoperad X).comp ((freeStructHom X).map (Preoperad.opMk (seMap m m')))
        ((freePreoperad X).boxtimes x x') =
      (freePreoperad X).comp ((freePreoperad X).boxtimes x' x)
        ((freeStructHom X).map (Preoperad.opMk (seMap n n'))) := by
  refine Quot.inductionOn x fun u ↦ Quot.inductionOn x' fun u' ↦ ?_
  rcases u with ⟨w, rfl, rfl⟩
  rcases u' with ⟨w', rfl, rfl⟩
  change (freePreoperad X).comp
      ((Word.ofMap (Preoperad.opMk (seMap w.src w'.src)) : Word X).toFreePreAt
        (Word.src_ofMap _) (Word.tgt_ofMap _))
      ((freePreoperad X).boxtimes (w.toFreePreAt rfl rfl) (w'.toFreePreAt rfl rfl)) =
    (freePreoperad X).comp
      ((freePreoperad X).boxtimes (w'.toFreePreAt rfl rfl) (w.toFreePreAt rfl rfl))
      ((Word.ofMap (Preoperad.opMk (seMap w.tgt w'.tgt)) : Word X).toFreePreAt
        (Word.src_ofMap _) (Word.tgt_ofMap _))
  rw [freePreoperad_boxtimes_toFreePreAt, freePreoperad_boxtimes_toFreePreAt,
    freePreoperad_comp_toFreePreAt, freePreoperad_comp_toFreePreAt]
  have step1 := WordApprox.comp_right (wordApprox_seMap_right w w'.src) (Word.shiftLeft w.tgt w')
    (by simp) (by simp)
  have step2 := WordApprox.comp_left (Word.shiftLeft w'.src w) (wordApprox_seMap_left w.tgt w')
    (by simp) (by simp)
  have step3 := WordApprox.comp_right (word_interchange_approx w' w).symm
    (Word.ofMap (Preoperad.opMk (seMap w.tgt w'.tgt))) (by simp) (by simp)
  have hL : (Word.ofMap (Preoperad.opMk (seMap w.src w'.src)) : Word X).comp
        ((w.shiftRight w'.src).comp (Word.shiftLeft w.tgt w') (by simp)) (by simp) =
      ((Word.ofMap (Preoperad.opMk (seMap w.src w'.src))).comp (w.shiftRight w'.src)
        (by simp)).comp (Word.shiftLeft w.tgt w') (by simp) :=
    (Word.comp_assoc _ _ _ (by simp) (by simp) (by simp) (by simp)).symm
  have hM : ((Word.shiftLeft w'.src w).comp (Word.ofMap (Preoperad.opMk (seMap w.tgt w'.src)))
        (by simp)).comp (Word.shiftLeft w.tgt w') (by simp) =
      (Word.shiftLeft w'.src w).comp ((Word.ofMap (Preoperad.opMk (seMap w.tgt w'.src))).comp
        (Word.shiftLeft w.tgt w') (by simp)) (by simp) :=
    Word.comp_assoc _ _ _ (by simp) (by simp) (by simp) (by simp)
  have hN : (Word.shiftLeft w'.src w).comp ((w'.shiftRight w.tgt).comp
        (Word.ofMap (Preoperad.opMk (seMap w.tgt w'.tgt))) (by simp)) (by simp) =
      ((Word.shiftLeft w'.src w).comp (w'.shiftRight w.tgt) (by simp)).comp
        (Word.ofMap (Preoperad.opMk (seMap w.tgt w'.tgt))) (by simp) :=
    (Word.comp_assoc _ _ _ (by simp) (by simp) (by simp) (by simp)).symm
  refine @Word.toFreePreAt_sound X (w'.src + w.src) (w.tgt + w'.tgt) _ _
    (by simp) (by simp) (by simp) (by simp) ?_
  rw [hL]
  exact (hM ▸ step1).trans ((hN ▸ step2).trans step3)

/-- The structure morphism `\mathfrak{f}_{0, X}` satisfies the Eggert-operad branching property
on `\mathrm{FREE}_0^{\mathrm{pre}}(X)`. -/
theorem freeStructHom_branching (X : BiindexedSet.{u}) (a : ℕ) {m n : ℕ}
    (x : (freePreoperad X).Hom m n) :
    (freePreoperad X).comp ((freeStructHom X).map (Preoperad.opMk (heMap a m)))
        ((freePreoperad X).tensorPow a x) =
      (freePreoperad X).comp x
        ((freeStructHom X).map (Preoperad.opMk (heMap a n))) := by
  refine Quot.inductionOn x fun u ↦ ?_
  rcases u with ⟨w, rfl, rfl⟩
  exact freePreoperad_heMap_branching a w

/-- The free Eggert-operad `\mathrm{FREE}_0(X) := (\mathrm{FREE}_0^{\mathrm{pre}}(X),
\mathfrak{f}_{0, X})` generated by a biindexed set `X`. -/
def freeOperad (X : BiindexedSet.{u}) : EggertOperad.{u} where
  preoperad := freePreoperad X
  structHom := freeStructHom X
  braiding := by exact freeStructHom_braiding X
  branching := by exact freeStructHom_branching X

theorem freeOperad_def (X : BiindexedSet.{u}) :
    (freeOperad X).preoperad = freePreoperad X ∧
      (freeOperad X).structHom = freeStructHom X := ⟨rfl, rfl⟩

@[simp] theorem freeOperad_preoperad (X : BiindexedSet.{u}) :
    (freeOperad X).preoperad = freePreoperad X := rfl

@[simp] theorem freeOperad_structHom (X : BiindexedSet.{u}) :
    (freeOperad X).structHom = freeStructHom X := rfl


end Papers.arxiv_2305_01854
