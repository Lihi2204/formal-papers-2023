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

public import Mathlib.Logic.Relation
public import Papers.arxiv_2305_01854.Preliminaries

/-!
# Words over a Biindexed Set and Elementary Equivalences

This module formalizes words over a biindexed set `X`, the category `Words_0(X)`, standard
decompositions, arity shifts, word tensor powers, elementary equivalences, and the congruence
relation `N_{0, X}` with the word-level interchange law under standard Lean axioms, following
Section 2.1 of Roman Haak, *"The free Eggert-operad and an operadic description of groups"*
(`arXiv:2305.01854v1`).

## Main declarations

- `Papers.arxiv_2305_01854.Preoperad.biiComp`: categorical composition on
  `P.toBiindexedSet.Carrier` compatible with its strict `Monoid` multiplication.
- `Papers.arxiv_2305_01854.Word`, `Papers.arxiv_2305_01854.words0`,
  `Papers.arxiv_2305_01854.WordHom`, `Papers.arxiv_2305_01854.WordsObj`: words over `X`,
  `Words_0(X)`, hom-sets, and the `CategoryTheory.Category` instance on `WordsObj X`.
- `Papers.arxiv_2305_01854.Word.ofMap`, `Papers.arxiv_2305_01854.Word.id`,
  `Papers.arxiv_2305_01854.Word.ofGen`, `Papers.arxiv_2305_01854.Word.comp`,
  `Papers.arxiv_2305_01854.Word.stdPrefix`: elementary words, composition, standard
  decompositions, uniqueness, and structural induction principles.
- `Papers.arxiv_2305_01854.Word.shiftRight`, `Papers.arxiv_2305_01854.Word.shiftLeft`,
  `Papers.arxiv_2305_01854.Word.shiftBoth`, `Papers.arxiv_2305_01854.Word.tensorPow`: arity
  shifts and recursive word powers `w^{\boxtimes a}`.
- `Papers.arxiv_2305_01854.elemRel`, `Papers.arxiv_2305_01854.WordSim`,
  `Papers.arxiv_2305_01854.elemRelPrime`, `Papers.arxiv_2305_01854.WordApprox`,
  `Papers.arxiv_2305_01854.wordCongruenceSet`,
  `Papers.arxiv_2305_01854.word_interchange_approx`: elementary equivalences `M_{0, X}`,
  contextual steps `M'_{0, X}`, congruence `N_{0, X}`, shift stability, and word interchange.

## Source correspondence

- Subsection 2.1, Definition 2.1: `Word`, `words0`, `WordHom`,
  `Word.comp`, `Word.ofMap`, `Word.id`, `Word.ofGen`, `WordsObj`, `instCategoryWordsObj`,
  `Word.stdPrefix`, `Word.stdPrefix_last`, `Word.stdDecomp_unique`, `Word.shiftRight`,
  `Word.shiftLeft`, `Word.shiftBoth`.
- Subsection 2.1, Remark 2.2: `Word.shiftLeft_zero`,
  `Word.shiftRight_zero`, `Word.length_shiftLeft`, `Word.length_shiftRight`,
  `Word.shiftLeft_shiftLeft`, `Word.shiftRight_shiftRight`, `Word.shiftLeft_comp`,
  `Word.shiftRight_comp`, `Word.shiftRight_shiftLeft`, `Word.shiftLeft_shiftRight`,
  `Word.src_shiftBoth`, `Word.tgt_shiftBoth`.
- Subsection 2.1, Definition 2.3: `Word.tensorPow`,
  `Word.src_tensorPow`, `Word.tgt_tensorPow`.
- Subsection 2.1, Definition 2.4: `words0Pair`,
  `elemRel1`, `elemRel2`, `elemRel3`, `elemRel4`, `elemRel`, `WordSim`, `elemRelPrime`,
  `WordSimPrime`, `WordApprox`, `wordCongruenceSet`, `wordApprox_iff_eqvGen_elemRelPrime`.
- Subsection 2.1, Lemma 2.5:
  `WordSim.shiftBoth`, `WordApprox.shiftBoth`, `WordApprox.boxtimes_word`.
- Subsection 2.1, Lemma 2.6:
  `word_interchange_approx`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_01854

universe u

/-! ### Total-carrier composition and monoidal arity lemmas on preoperads -/

namespace Preoperad
@[simp] theorem toBiindexedSet_src_one (P : Preoperad.{u}) :
    P.toBiindexedSet.src (1 : P.toBiindexedSet.Carrier) = 0 := rfl.trans rfl
@[simp] theorem toBiindexedSet_tgt_one (P : Preoperad.{u}) :
    P.toBiindexedSet.tgt (1 : P.toBiindexedSet.Carrier) = 0 := rfl.trans rfl
@[simp] theorem toBiindexedSet_src_mul (P : Preoperad.{u}) (a b : P.toBiindexedSet.Carrier) :
    P.toBiindexedSet.src (a * b) = P.toBiindexedSet.src a + P.toBiindexedSet.src b :=
  rfl.trans rfl
@[simp] theorem toBiindexedSet_tgt_mul (P : Preoperad.{u}) (a b : P.toBiindexedSet.Carrier) :
    P.toBiindexedSet.tgt (a * b) = P.toBiindexedSet.tgt a + P.toBiindexedSet.tgt b :=
  rfl.trans rfl
/-- Product of packaged identity morphisms in `P.toBiindexedSet.Carrier` adds their arities. -/
theorem biiMk_id_mul_biiMk_id (P : Preoperad.{u}) (q p : ℕ) :
    P.biiMk (P.id q) * P.biiMk (P.id p) = P.biiMk (P.id (q + p)) := by
  rw [P.mul_biiMk, P.id_boxtimes_id]
/-- Equality of packaged identity morphisms in `P.toBiindexedSet.Carrier` from arity equality. -/
theorem biiMk_id_congr (P : Preoperad.{u}) {m n : ℕ} (h : m = n) :
    P.biiMk (P.id m) = P.biiMk (P.id n) := congrArg (fun k ↦ P.biiMk (P.id k)) h
/-- Categorical composition `a · b` on `P.toBiindexedSet.Carrier` when
`P.toBiindexedSet.tgt a = P.toBiindexedSet.src b` (returning `a` off the composable locus). -/
def biiComp (P : Preoperad.{u}) (a b : P.toBiindexedSet.Carrier) : P.toBiindexedSet.Carrier :=
  if h : P.toBiindexedSet.tgt a = P.toBiindexedSet.src b then
    P.biiMk (P.comp a.2.2 (P.castHom h.symm rfl b.2.2)) else a
theorem biiComp_def (P : Preoperad.{u}) (a b : P.toBiindexedSet.Carrier) :
    P.biiComp a b = if h : P.toBiindexedSet.tgt a = P.toBiindexedSet.src b then
      P.biiMk (P.comp a.2.2 (P.castHom h.symm rfl b.2.2)) else a := rfl
@[simp] theorem toBiindexedSet_src_biiComp (P : Preoperad.{u}) (a b : P.toBiindexedSet.Carrier) :
    P.toBiindexedSet.src (P.biiComp a b) = P.toBiindexedSet.src a := by
  rw [biiComp_def]; split_ifs
  · exact P.toBiindexedSet_src_biiMk _
  · rfl
theorem toBiindexedSet_tgt_biiComp (P : Preoperad.{u}) (a b : P.toBiindexedSet.Carrier)
    (h : P.toBiindexedSet.tgt a = P.toBiindexedSet.src b) :
    P.toBiindexedSet.tgt (P.biiComp a b) = P.toBiindexedSet.tgt b := by
  rw [biiComp_def]; split_ifs; exact P.toBiindexedSet_tgt_biiMk _
@[simp] theorem biiComp_biiMk (P : Preoperad.{u}) {m n o : ℕ} (f : P.Hom m n) (g : P.Hom n o) :
    P.biiComp (P.biiMk f) (P.biiMk g) = P.biiMk (P.comp f g) := by
  have h : P.toBiindexedSet.tgt (P.biiMk f) = P.toBiindexedSet.src (P.biiMk g) := by simp
  rw [biiComp_def]; split_ifs; rfl
private lemma exists_biiMk (P : Preoperad.{u}) (a : P.toBiindexedSet.Carrier) :
    ∃ (m n : ℕ) (f : P.Hom m n), a = P.biiMk f := ⟨a.1, a.2.1, a.2.2, rfl⟩
/-- Left identity law for `P.biiComp` with `P.biiMk (P.id m)`. -/
theorem biiComp_id_left (P : Preoperad.{u}) (m : ℕ) (b : P.toBiindexedSet.Carrier)
    (h : m = P.toBiindexedSet.src b) : P.biiComp (P.biiMk (P.id m)) b = b := by
  obtain ⟨m', _, g, rfl⟩ := exists_biiMk P b; have hm : m = m' := by simpa using h
  subst hm; rw [P.biiComp_biiMk, P.id_comp]
/-- Right identity law for `P.biiComp` with `P.biiMk (P.id n)`. -/
theorem biiComp_id_right (P : Preoperad.{u}) (a : P.toBiindexedSet.Carrier) (n : ℕ)
    (h : P.toBiindexedSet.tgt a = n) : P.biiComp a (P.biiMk (P.id n)) = a := by
  obtain ⟨_, n', f, rfl⟩ := exists_biiMk P a; have hn : n' = n := by simpa using h
  subst hn; rw [P.biiComp_biiMk, P.comp_id]
/-- Associativity of `P.biiComp` on composable triples in `P.toBiindexedSet.Carrier`. -/
theorem biiComp_assoc (P : Preoperad.{u}) (a b c : P.toBiindexedSet.Carrier)
    (hab : P.toBiindexedSet.tgt a = P.toBiindexedSet.src b)
    (hbc : P.toBiindexedSet.tgt b = P.toBiindexedSet.src c) :
    P.biiComp (P.biiComp a b) c = P.biiComp a (P.biiComp b c) := by
  obtain ⟨_, n, f, rfl⟩ := exists_biiMk P a; obtain ⟨n', o, g, rfl⟩ := exists_biiMk P b
  obtain ⟨o', _, k, rfl⟩ := exists_biiMk P c
  have hn : n = n' := by simpa using hab
  have ho : o = o' := by simpa using hbc
  subst hn ho; simp only [P.biiComp_biiMk, P.comp_assoc]
/-- Interchange law between `P.biiComp` and `*` on `P.toBiindexedSet.Carrier`. -/
theorem biiComp_mul (P : Preoperad.{u}) (a₁ b₁ a₂ b₂ : P.toBiindexedSet.Carrier)
    (h₁ : P.toBiindexedSet.tgt a₁ = P.toBiindexedSet.src b₁)
    (h₂ : P.toBiindexedSet.tgt a₂ = P.toBiindexedSet.src b₂) :
    P.biiComp (a₁ * a₂) (b₁ * b₂) = P.biiComp a₁ b₁ * P.biiComp a₂ b₂ := by
  obtain ⟨_, n₁, f₁, rfl⟩ := exists_biiMk P a₁; obtain ⟨n₁', _, g₁, rfl⟩ := exists_biiMk P b₁
  obtain ⟨_, n₂, f₂, rfl⟩ := exists_biiMk P a₂; obtain ⟨n₂', _, g₂, rfl⟩ := exists_biiMk P b₂
  have hn₁ : n₁ = n₁' := by simpa using h₁
  have hn₂ : n₂ = n₂' := by simpa using h₂
  subst hn₁ hn₂; simp only [P.mul_biiMk, P.biiComp_biiMk, P.boxtimes_comp]
end Preoperad

/-! ### Words over a biindexed set `X` -/

/-- A word `w = (a_1, …, a_{2k+1})` of length `k` over a biindexed set `X`, consisting of `k + 1`
odd entries `a_{2i+1} = f_i^{\mathrm{op}} ∈ \mathrm{Map}_0^{\mathrm{op}}` and `k` even generator
triples `a_{2i} = (l_i, x_i, r_i) ∈ ℕ × X × ℕ` with matching adjacent arities. -/
structure Word (X : BiindexedSet.{u}) : Type u where
  /-- Length `|w| = k` of the word (the number of generator triples). -/
  length : ℕ
  /-- Odd-indexed components `a_{2i+1} = f_i^{\mathrm{op}}` for `i ∈ Fin (length + 1)`. -/
  oddMap : Fin (length + 1) → map0Op.toBiindexedSet.Carrier
  /-- Even-indexed generator triples `a_{2i} = (l_i, x_i, r_i)` for `i ∈ Fin length`. -/
  evenGen : Fin length → ℕ × X.Carrier × ℕ
  /-- Target of `f_i^{\mathrm{op}}` matches `l_{i+1} + s_X(x_{i+1}) + r_{i+1}`. -/
  odd_tgt_eq : ∀ i : Fin length, map0Op.toBiindexedSet.tgt (oddMap i.castSucc) =
    (evenGen i).1 + X.src (evenGen i).2.1 + (evenGen i).2.2
  /-- `l_i + t_X(x_i) + r_i` matches the source of `f_i^{\mathrm{op}}`. -/
  even_tgt_eq : ∀ i : Fin length, (evenGen i).1 + X.tgt (evenGen i).2.1 + (evenGen i).2.2 =
    map0Op.toBiindexedSet.src (oddMap i.succ)

namespace Word
section
variable {X : BiindexedSet.{u}}
/-- Source arity `s(w) := s(a_1)` of a word `w`. -/
def src (w : Word X) : ℕ := map0Op.toBiindexedSet.src (w.oddMap 0)
theorem src_def (w : Word X) : w.src = map0Op.toBiindexedSet.src (w.oddMap 0) := rfl
/-- Target arity `t(w) := t(a_{2k+1})` of a word `w`. -/
def tgt (w : Word X) : ℕ := map0Op.toBiindexedSet.tgt (w.oddMap (Fin.last w.length))
theorem tgt_def (w : Word X) :
    w.tgt = map0Op.toBiindexedSet.tgt (w.oddMap (Fin.last w.length)) := rfl
/-- Extensionality for words from equal lengths and heterogeneously equal component families. -/
@[ext] theorem ext {w₁ w₂ : Word X} (hLen : w₁.length = w₂.length)
    (hOdd : HEq w₁.oddMap w₂.oddMap) (hEven : HEq w₁.evenGen w₂.evenGen) : w₁ = w₂ := by
  cases w₁; cases w₂; dsimp at hLen; subst hLen; cases hOdd; cases hEven; rfl
/-- Cast-free extensionality criterion for words indexed by natural numbers. -/
theorem ext_of_val {w₁ w₂ : Word X} (hLen : w₁.length = w₂.length)
    (hOdd : ∀ (i : ℕ) (hi₁ : i < w₁.length + 1) (hi₂ : i < w₂.length + 1),
      w₁.oddMap ⟨i, hi₁⟩ = w₂.oddMap ⟨i, hi₂⟩)
    (hEven : ∀ (i : ℕ) (hi₁ : i < w₁.length) (hi₂ : i < w₂.length),
      w₁.evenGen ⟨i, hi₁⟩ = w₂.evenGen ⟨i, hi₂⟩) : w₁ = w₂ := by
  cases w₁; cases w₂; dsimp at hLen; subst hLen; congr
  · funext ⟨i, hi⟩; exact hOdd i hi hi
  · funext ⟨i, hi⟩; exact hEven i hi hi
/-- Typed extraction of the `i`-th odd component `f_i^{\mathrm{op}}` as a morphism in `map0Op`. -/
def oddHom (w : Word X) (i : Fin (w.length + 1)) :
    map0Op.Hom (map0Op.toBiindexedSet.src (w.oddMap i))
      (map0Op.toBiindexedSet.tgt (w.oddMap i)) := (w.oddMap i).2.2
@[simp] theorem biiMk_oddHom (w : Word X) (i : Fin (w.length + 1)) :
    map0Op.biiMk (w.oddHom i) = w.oddMap i := rfl.trans rfl
end
end Word
/-- The biindexed set `\mathrm{Words}_0(X)` of words over `X`. -/
def words0 (X : BiindexedSet.{u}) : BiindexedSet.{u} := ⟨Word X, Word.src, Word.tgt⟩
theorem words0_def (X : BiindexedSet.{u}) : words0 X = ⟨Word X, Word.src, Word.tgt⟩ := rfl
@[simp] theorem words0_carrier (X : BiindexedSet.{u}) : (words0 X).Carrier = Word X := rfl
@[simp] theorem words0_src {X : BiindexedSet.{u}} (w : Word X) :
    (words0 X).src w = w.src := rfl.trans rfl
@[simp] theorem words0_tgt {X : BiindexedSet.{u}} (w : Word X) :
    (words0 X).tgt w = w.tgt := rfl.trans rfl
/-- Morphism space `\mathrm{Words}_0(X)(m, n)` of words over `X` with source `m` and target `n`. -/
def WordHom (X : BiindexedSet.{u}) (m n : ℕ) : Type u := {w : Word X // w.src = m ∧ w.tgt = n}
theorem WordHom_def (X : BiindexedSet.{u}) (m n : ℕ) :
    WordHom X m n = {w : Word X // w.src = m ∧ w.tgt = n} := rfl

namespace WordHom
section
variable {X : BiindexedSet.{u}}
@[ext] theorem ext {m n : ℕ} {u v : WordHom X m n} (h : u.1 = v.1) : u = v := Subtype.ext h
@[simp] theorem coe_src {m n : ℕ} (u : WordHom X m n) : u.1.src = m := u.2.1
@[simp] theorem coe_tgt {m n : ℕ} (u : WordHom X m n) : u.1.tgt = n := u.2.2
/-- Package a word `w : Word X` into `WordHom X w.src w.tgt`. -/
def ofWord (w : Word X) : WordHom X w.src w.tgt := ⟨w, by exact ⟨rfl, rfl⟩⟩
@[simp] theorem coe_ofWord (w : Word X) : (ofWord w).1 = w := rfl.trans rfl
end
end WordHom
section
variable {X : BiindexedSet.{u}}
/-- Package a parallel pair of words `(w, w')` as an element of `(words0 X).btimesSq.Carrier`. -/
def words0Pair (w w' : Word X) (hs : w.src = w'.src) (ht : w.tgt = w'.tgt) :
    (words0 X).btimesSq.Carrier :=
  BiindexedSet.btimesMk (X := words0 X) (Y := words0 X) w w' hs ht
@[simp] theorem words0Pair_fst (w w' : Word X) (hs : w.src = w'.src) (ht : w.tgt = w'.tgt) :
    (words0Pair w w' hs ht).1.1 = w := rfl.trans rfl
@[simp] theorem words0Pair_snd (w w' : Word X) (hs : w.src = w'.src) (ht : w.tgt = w'.tgt) :
    (words0Pair w w' hs ht).1.2 = w' := rfl.trans rfl
/-- Source arity of `words0Pair w w' hs ht`. -/
theorem words0Pair_src (w w' : Word X) (hs : w.src = w'.src) (ht : w.tgt = w'.tgt) :
    (words0 X).btimesSq.src (words0Pair w w' hs ht) = w.src := rfl.trans rfl
/-- Target arity of `words0Pair w w' hs ht`. -/
theorem words0Pair_tgt (w w' : Word X) (hs : w.src = w'.src) (ht : w.tgt = w'.tgt) :
    (words0 X).btimesSq.tgt (words0Pair w w' hs ht) = w.tgt := rfl.trans rfl
@[simp] theorem words0Pair_eta (z : (words0 X).btimesSq.Carrier) :
    words0Pair z.1.1 z.1.2 z.2.1 z.2.2 = z := rfl.trans rfl
@[simp] theorem words0Pair_inj {w₁ w₁' w₂ w₂' : Word X}
    {hs₁ : w₁.src = w₁'.src} {ht₁ : w₁.tgt = w₁'.tgt}
    {hs₂ : w₂.src = w₂'.src} {ht₂ : w₂.tgt = w₂'.tgt} :
    words0Pair w₁ w₁' hs₁ ht₁ = words0Pair w₂ w₂' hs₂ ht₂ ↔ w₁ = w₂ ∧ w₁' = w₂' :=
  ⟨fun h ↦ ⟨congrArg (fun z ↦ z.1.1) h, congrArg (fun z ↦ z.1.2) h⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
end

/-! ### Elementary words, word composition, and the category `WordsObj X` -/

namespace Word
section
variable {X : BiindexedSet.{u}}
/-- Word `(f^{\mathrm{op}})` of length `0` induced by a morphism `f : map0Op.Hom m n`. -/
def ofMap {m n : ℕ} (f : map0Op.Hom m n) : Word X where
  length := 0
  oddMap _ := map0Op.biiMk f
  evenGen i := Fin.elim0 i
  odd_tgt_eq i := by exact Fin.elim0 i
  even_tgt_eq i := by exact Fin.elim0 i
@[simp] theorem length_ofMap {m n : ℕ} (f : map0Op.Hom m n) :
    (ofMap f : Word X).length = 0 := rfl.trans rfl
@[simp] theorem src_ofMap {m n : ℕ} (f : map0Op.Hom m n) :
    (ofMap f : Word X).src = m := rfl.trans rfl
@[simp] theorem tgt_ofMap {m n : ℕ} (f : map0Op.Hom m n) :
    (ofMap f : Word X).tgt = n := rfl.trans rfl
@[simp] theorem oddHom_ofMap_zero {m n : ℕ} (f : map0Op.Hom m n) :
    (ofMap f : Word X).oddHom 0 = f := rfl.trans rfl
/-- Injectivity of `Word.ofMap` at fixed source and target arities. -/
@[simp] theorem ofMap_inj {m n : ℕ} {f g : map0Op.Hom m n} : (ofMap f : Word X) = ofMap g ↔ f = g :=
  ⟨fun h ↦ (map0Op.biiMk_inj).mp (congrArg (fun w ↦ w.oddMap (Fin.last w.length)) h),
    fun h ↦ by rw [h]⟩
/-- Equality criterion for `Word.ofMap` across arbitrary arities. -/
theorem ofMap_eq_iff {m₁ n₁ m₂ n₂ : ℕ} {f₁ : map0Op.Hom m₁ n₁} {f₂ : map0Op.Hom m₂ n₂} :
    (ofMap f₁ : Word X) = ofMap f₂ ↔ m₁ = m₂ ∧ n₁ = n₂ ∧ HEq f₁ f₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, hf⟩; cases hf; rfl⟩
  have hm : m₁ = m₂ := congrArg Word.src h; have hn : n₁ = n₂ := congrArg Word.tgt h
  subst hm hn; exact ⟨rfl, rfl, heq_of_eq (ofMap_inj.mp h)⟩
end
/-- Identity word `(\mathrm{id}_m^{\mathrm{op}}) ∈ \mathrm{Words}_0(X)(m, m)` of length `0`. -/
def id (X : BiindexedSet.{u}) (m : ℕ) : Word X := ofMap (map0Op.id m)
theorem id_def (X : BiindexedSet.{u}) (m : ℕ) : Word.id X m = ofMap (map0Op.id m) := rfl
@[simp] theorem length_id (X : BiindexedSet.{u}) (m : ℕ) : (Word.id X m).length = 0 := rfl.trans rfl
@[simp] theorem src_id (X : BiindexedSet.{u}) (m : ℕ) : (Word.id X m).src = m := rfl.trans rfl
@[simp] theorem tgt_id (X : BiindexedSet.{u}) (m : ℕ) : (Word.id X m).tgt = m := rfl.trans rfl
section
variable {X : BiindexedSet.{u}}
/-- Generator word `(\mathrm{id}_{l + s_X(x) + r}^{\mathrm{op}}, (l, x, r),
\mathrm{id}_{l + t_X(x) + r}^{\mathrm{op}})` of length `1`. -/
def ofGen (l : ℕ) (x : X.Carrier) (r : ℕ) : Word X where
  length := 1
  oddMap i := if i.val = 0 then map0Op.biiMk (map0Op.id (l + X.src x + r))
              else map0Op.biiMk (map0Op.id (l + X.tgt x + r))
  evenGen _ := (l, x, r)
  odd_tgt_eq i := by have : i.castSucc.val = 0 := by rw [Fin.val_castSucc]; omega
                     split_ifs; rfl
  even_tgt_eq i := by have : i.succ.val ≠ 0 := by simp
                      split_ifs <;> first | contradiction | rfl
@[simp] theorem length_ofGen (l : ℕ) (x : X.Carrier) (r : ℕ) :
    (ofGen l x r).length = 1 := rfl.trans rfl
@[simp] theorem src_ofGen (l : ℕ) (x : X.Carrier) (r : ℕ) :
    (ofGen l x r).src = l + X.src x + r := rfl.trans rfl
@[simp] theorem tgt_ofGen (l : ℕ) (x : X.Carrier) (r : ℕ) :
    (ofGen l x r).tgt = l + X.tgt x + r := rfl.trans rfl
/-- Injectivity of the generator-word constructor `Word.ofGen`. -/
@[simp] theorem ofGen_inj {l₁ l₂ : ℕ} {x₁ x₂ : X.Carrier} {r₁ r₂ : ℕ} :
    ofGen l₁ x₁ r₁ = ofGen l₂ x₂ r₂ ↔ l₁ = l₂ ∧ x₁ = x₂ ∧ r₁ = r₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  have h0 : (l₁, x₁, r₁) = (l₂, x₂, r₂) :=
    congrFun (eq_of_heq (by rw [h] : HEq (ofGen l₁ x₁ r₁).evenGen (ofGen l₂ x₂ r₂).evenGen))
      ⟨0, Nat.zero_lt_one⟩
  exact ⟨congrArg Prod.fst h0, congrArg (Prod.fst ∘ Prod.snd) h0, congrArg (Prod.snd ∘ Prod.snd) h0⟩
/-- Composition `w · w'` of two words over `X` with `w.tgt = w'.src`. -/
def comp (w w' : Word X) (h : w.tgt = w'.src) : Word X where
  length := w.length + w'.length
  oddMap i :=
    if hi : i.val < w.length then w.oddMap ⟨i.val, by omega⟩
    else if i.val = w.length then map0Op.biiComp (w.oddMap (Fin.last w.length)) (w'.oddMap 0)
    else w'.oddMap ⟨i.val - w.length, by omega⟩
  evenGen i := if hi : i.val < w.length then w.evenGen ⟨i.val, hi⟩
               else w'.evenGen ⟨i.val - w.length, by omega⟩
  odd_tgt_eq i := by
    dsimp only [Fin.val_castSucc]; split_ifs with h1 h2
    · exact w.odd_tgt_eq ⟨i.val, h1⟩
    · rw [map0Op.toBiindexedSet_tgt_biiComp _ _ h]
      have hj0 : (⟨i.val - w.length, by omega⟩ : Fin w'.length) = ⟨0, by omega⟩ := by ext; simp [h2]
      rw [hj0]; exact w'.odd_tgt_eq ⟨0, by omega⟩
    · exact w'.odd_tgt_eq ⟨i.val - w.length, by omega⟩
  even_tgt_eq i := by
    dsimp only [Fin.val_succ]; split_ifs with h1 h2 h3
    · exact w.even_tgt_eq ⟨i.val, h1⟩
    · rw [map0Op.toBiindexedSet_src_biiComp]
      have hsucc : (⟨i.val, h1⟩ : Fin w.length).succ = Fin.last w.length := by ext; simp [h3]
      rw [← hsucc]; exact w.even_tgt_eq ⟨i.val, h1⟩
    · omega
    · omega
    · omega
    · have hidx : (⟨i.val + 1 - w.length, by omega⟩ : Fin (w'.length + 1)) =
          (⟨i.val - w.length, by omega⟩ : Fin w'.length).succ := by ext; simp; omega
      rw [hidx]; exact w'.even_tgt_eq ⟨i.val - w.length, by omega⟩
/-- Congruence for `Word.comp` under propositional equalities of the composed words. -/
theorem comp_congr {u₁ u₂ v₁ v₂ : Word X}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (h₁ : u₁.tgt = v₁.src) (h₂ : u₂.tgt = v₂.src) :
    u₁.comp v₁ h₁ = u₂.comp v₂ h₂ := by subst hu hv; rfl
@[simp] theorem length_comp (w w' : Word X) (h : w.tgt = w'.src) :
    (w.comp w' h).length = w.length + w'.length := rfl.trans rfl
private lemma oddMap_comp_mk_of_lt (w w' : Word X) (h : w.tgt = w'.src)
    (i : ℕ) (hi : i < (w.comp w' h).length + 1) (hlt : i < w.length) :
    (w.comp w' h).oddMap ⟨i, hi⟩ = w.oddMap ⟨i, by omega⟩ := by dsimp [comp]; split_ifs; rfl
private lemma oddMap_comp_mk_of_eq (w w' : Word X) (h : w.tgt = w'.src)
    (i : ℕ) (hi : i < (w.comp w' h).length + 1) (heq : i = w.length) :
    (w.comp w' h).oddMap ⟨i, hi⟩ =
      map0Op.biiComp (w.oddMap (Fin.last w.length)) (w'.oddMap 0) := by
  dsimp [comp]; split_ifs with h1 <;> first | omega | rfl
private lemma oddMap_comp_mk_of_gt (w w' : Word X) (h : w.tgt = w'.src)
    (i : ℕ) (hi : i < (w.comp w' h).length + 1) (hgt : w.length < i) :
    (w.comp w' h).oddMap ⟨i, hi⟩ =
      w'.oddMap ⟨i - w.length, by dsimp [comp] at hi; omega⟩ := by
  dsimp [comp]; split_ifs with h1 h2 <;> first | omega | rfl
private lemma evenGen_comp_mk_of_lt (w w' : Word X) (h : w.tgt = w'.src)
    (i : ℕ) (hi : i < (w.comp w' h).length) (hlt : i < w.length) :
    (w.comp w' h).evenGen ⟨i, hi⟩ = w.evenGen ⟨i, hlt⟩ := by dsimp [comp]; split_ifs; rfl
private lemma evenGen_comp_mk_of_ge (w w' : Word X) (h : w.tgt = w'.src)
    (i : ℕ) (hi : i < (w.comp w' h).length) (hge : w.length ≤ i) :
    (w.comp w' h).evenGen ⟨i, hi⟩ =
      w'.evenGen ⟨i - w.length, by dsimp [comp] at hi; omega⟩ := by
  dsimp [comp]; split_ifs with h1 <;> first | omega | rfl
@[simp] theorem src_comp (w w' : Word X) (h : w.tgt = w'.src) : (w.comp w' h).src = w.src := by
  have h0 : (0 : Fin ((w.comp w' h).length + 1)) = ⟨0, Nat.zero_lt_succ _⟩ := rfl
  rw [src_def, src_def, h0]
  by_cases hk : 0 < w.length
  · rw [oddMap_comp_mk_of_lt w w' h 0 _ hk]; rfl
  · have hk0 : w.length = 0 := by omega
    rw [oddMap_comp_mk_of_eq w w' h 0 _ hk0.symm, map0Op.toBiindexedSet_src_biiComp]
    exact congrArg map0Op.toBiindexedSet.src (congrArg w.oddMap (Fin.ext (by simp [hk0])))
@[simp] theorem tgt_comp (w w' : Word X) (h : w.tgt = w'.src) : (w.comp w' h).tgt = w'.tgt := by
  have hi : w.length + w'.length < (w.comp w' h).length + 1 := by simp
  have hfin : Fin.last (w.comp w' h).length = ⟨w.length + w'.length, hi⟩ := Fin.ext (by simp)
  rw [tgt_def, tgt_def, hfin]
  by_cases hk' : 0 < w'.length
  · rw [oddMap_comp_mk_of_gt w w' h (w.length + w'.length) hi (by omega)]
    exact congrArg map0Op.toBiindexedSet.tgt (congrArg w'.oddMap (Fin.ext (by simp)))
  · have hk0' : w'.length = 0 := by omega
    rw [oddMap_comp_mk_of_eq w w' h (w.length + w'.length) hi (by omega),
      map0Op.toBiindexedSet_tgt_biiComp _ _ h]
    exact congrArg map0Op.toBiindexedSet.tgt (congrArg w'.oddMap (Fin.ext (by simp [hk0'])))
/-- Composition of two length-zero map words agrees with composition in `map0Op`. -/
@[simp] theorem comp_ofMap_ofMap {m n o : ℕ} (f : map0Op.Hom m n) (g : map0Op.Hom n o)
    (h : (ofMap f : Word X).tgt = (ofMap g : Word X).src) :
    (ofMap f : Word X).comp (ofMap g) h = ofMap (map0Op.comp f g) := by
  refine ext_of_val rfl (fun i hi₁ _ ↦ ?_) (fun _ _ hi₂ ↦ by dsimp [ofMap] at hi₂; omega)
  have hi0 : i = 0 := by dsimp [comp, ofMap] at hi₁; omega
  subst hi0; rw [oddMap_comp_mk_of_eq (ofMap f) (ofMap g) h 0 hi₁ rfl]; simp [ofMap]
/-- Left identity law for word composition: `(\mathrm{id}_m^{\mathrm{op}}) · w = w`. -/
@[simp] theorem id_comp {m : ℕ} (w : Word X) (h : (Word.id X m).tgt = w.src) :
    (Word.id X m).comp w h = w := by
  refine ext_of_val (Nat.zero_add w.length) (fun i hi₁ _ ↦ ?_) (fun i hi₁ _ ↦ ?_)
  · by_cases hi0 : i = 0
    · subst hi0; rw [oddMap_comp_mk_of_eq (Word.id X m) w h 0 hi₁ rfl]
      exact map0Op.biiComp_id_left m (w.oddMap 0) h
    · rw [oddMap_comp_mk_of_gt (Word.id X m) w h i hi₁ (by dsimp [Word.id, ofMap]; omega)]
      exact congrArg w.oddMap (Fin.ext (by simp))
  · rw [evenGen_comp_mk_of_ge (Word.id X m) w h i hi₁ (Nat.zero_le i)]
    exact congrArg w.evenGen (Fin.ext (by simp))
/-- Right identity law for word composition: `w · (\mathrm{id}_n^{\mathrm{op}}) = w`. -/
@[simp] theorem comp_id {n : ℕ} (w : Word X) (h : w.tgt = (Word.id X n).src) :
    w.comp (Word.id X n) h = w := by
  refine ext_of_val rfl (fun i hi₁ _ ↦ ?_) (fun i hi₁ hi₂ ↦
    evenGen_comp_mk_of_lt w (Word.id X n) h i hi₁ hi₂)
  by_cases hlt : i < w.length
  · exact oddMap_comp_mk_of_lt w (Word.id X n) h i hi₁ hlt
  · have heq : i = w.length := by omega
    rw [oddMap_comp_mk_of_eq w (Word.id X n) h i hi₁ heq]
    exact (map0Op.biiComp_id_right _ n h).trans (congrArg w.oddMap (Fin.ext heq.symm))
/-- Associativity of word composition: `(w₁ · w₂) · w₃ = w₁ · (w₂ · w₃)`. -/
theorem comp_assoc (w₁ w₂ w₃ : Word X) (h₁₂ : w₁.tgt = w₂.src) (h₂₃ : w₂.tgt = w₃.src)
    (hL : (w₁.comp w₂ h₁₂).tgt = w₃.src) (hR : w₁.tgt = (w₂.comp w₃ h₂₃).src) :
    (w₁.comp w₂ h₁₂).comp w₃ hL = w₁.comp (w₂.comp w₃ h₂₃) hR := by
  have hlen₁ : (w₁.comp w₂ h₁₂).length = w₁.length + w₂.length := rfl
  refine ext_of_val (Nat.add_assoc w₁.length w₂.length w₃.length)
    (fun i hi₁ hi₂ ↦ ?_) (fun i hi₁ hi₂ ↦ ?_)
  · by_cases h1 : i < w₁.length
    · rw [oddMap_comp_mk_of_lt (w₁.comp w₂ h₁₂) w₃ hL i hi₁ (by omega),
        oddMap_comp_mk_of_lt w₁ w₂ h₁₂ i _ h1, oddMap_comp_mk_of_lt w₁ _ hR i hi₂ h1]
    · by_cases h1eq : i = w₁.length
      · by_cases hk₂ : w₂.length = 0
        · rw [oddMap_comp_mk_of_eq (w₁.comp w₂ h₁₂) w₃ hL i hi₁ (by omega),
            oddMap_comp_mk_of_eq w₁ (w₂.comp w₃ h₂₃) hR i hi₂ h1eq]
          have hlast₁₂ : (w₁.comp w₂ h₁₂).oddMap (Fin.last (w₁.comp w₂ h₁₂).length) =
              map0Op.biiComp (w₁.oddMap (Fin.last w₁.length)) (w₂.oddMap 0) :=
            oddMap_comp_mk_of_eq w₁ w₂ h₁₂ (w₁.comp w₂ h₁₂).length (Nat.lt_succ_self _) (by omega)
          have hzero₂₃ : (w₂.comp w₃ h₂₃).oddMap 0 =
              map0Op.biiComp (w₂.oddMap (Fin.last w₂.length)) (w₃.oddMap 0) :=
            oddMap_comp_mk_of_eq w₂ w₃ h₂₃ 0 (Nat.zero_lt_succ _) hk₂.symm
          have hw₂0 : w₂.oddMap (Fin.last w₂.length) = w₂.oddMap 0 :=
            congrArg w₂.oddMap (Fin.ext (by simp [hk₂]))
          rw [hlast₁₂, hzero₂₃, hw₂0]
          exact map0Op.biiComp_assoc _ _ _ h₁₂ (by rw [← hw₂0]; exact h₂₃)
        · rw [oddMap_comp_mk_of_lt (w₁.comp w₂ h₁₂) w₃ hL i hi₁ (by omega),
            oddMap_comp_mk_of_eq w₁ w₂ h₁₂ i _ h1eq, oddMap_comp_mk_of_eq w₁ _ hR i hi₂ h1eq]
          have hz : (w₂.comp w₃ h₂₃).oddMap 0 = w₂.oddMap 0 :=
            oddMap_comp_mk_of_lt w₂ w₃ h₂₃ 0 (Nat.zero_lt_succ _) (by omega)
          rw [hz]
      · by_cases h2 : i < w₁.length + w₂.length
        · rw [oddMap_comp_mk_of_lt (w₁.comp w₂ h₁₂) w₃ hL i hi₁ h2,
            oddMap_comp_mk_of_gt w₁ w₂ h₁₂ i _ (by omega),
            oddMap_comp_mk_of_gt w₁ (w₂.comp w₃ h₂₃) hR i hi₂ (by omega),
            oddMap_comp_mk_of_lt w₂ w₃ h₂₃ (i - w₁.length) _ (by omega)]
        · by_cases h2eq : i = w₁.length + w₂.length
          · rw [oddMap_comp_mk_of_eq (w₁.comp w₂ h₁₂) w₃ hL i hi₁ h2eq,
              oddMap_comp_mk_of_gt w₁ (w₂.comp w₃ h₂₃) hR i hi₂ (by omega),
              oddMap_comp_mk_of_eq w₂ w₃ h₂₃ (i - w₁.length) _ (by omega)]
            have hlast : (w₁.comp w₂ h₁₂).oddMap (Fin.last (w₁.comp w₂ h₁₂).length) =
                w₂.oddMap (Fin.last w₂.length) :=
              (oddMap_comp_mk_of_gt w₁ w₂ h₁₂ (w₁.comp w₂ h₁₂).length
                (Nat.lt_succ_self _) (by omega)).trans
                (congrArg w₂.oddMap (Fin.ext (by dsimp [comp]; omega)))
            rw [hlast]
          · rw [oddMap_comp_mk_of_gt (w₁.comp w₂ h₁₂) w₃ hL i hi₁ (by omega),
              oddMap_comp_mk_of_gt w₁ (w₂.comp w₃ h₂₃) hR i hi₂ (by omega),
              oddMap_comp_mk_of_gt w₂ w₃ h₂₃ (i - w₁.length) _ (by omega)]
            exact congrArg w₃.oddMap (Fin.ext (by dsimp [comp]; omega))
  · by_cases h1 : i < w₁.length
    · rw [evenGen_comp_mk_of_lt (w₁.comp w₂ h₁₂) w₃ hL i hi₁ (by omega),
        evenGen_comp_mk_of_lt w₁ w₂ h₁₂ i _ h1, evenGen_comp_mk_of_lt w₁ _ hR i hi₂ h1]
    · by_cases h2 : i < w₁.length + w₂.length
      · have h2' : i < (w₁.comp w₂ h₁₂).length := by simp [h2]
        rw [evenGen_comp_mk_of_lt (w₁.comp w₂ h₁₂) w₃ hL i hi₁ h2,
          evenGen_comp_mk_of_ge w₁ w₂ h₁₂ i h2' (by omega),
          evenGen_comp_mk_of_ge w₁ (w₂.comp w₃ h₂₃) hR i hi₂ (by omega),
          evenGen_comp_mk_of_lt w₂ w₃ h₂₃ (i - w₁.length) _ (by omega)]
      · rw [evenGen_comp_mk_of_ge (w₁.comp w₂ h₁₂) w₃ hL i hi₁ (by omega),
          evenGen_comp_mk_of_ge w₁ (w₂.comp w₃ h₂₃) hR i hi₂ (by omega),
          evenGen_comp_mk_of_ge w₂ w₃ h₂₃ (i - w₁.length) _ (by omega)]
        exact congrArg w₃.evenGen (Fin.ext (by dsimp [comp]; omega))
end
end Word

namespace WordHom
/-- Identity morphism in `WordHom X m m`. -/
def id (X : BiindexedSet.{u}) (m : ℕ) : WordHom X m m := ⟨Word.id X m, by exact ⟨rfl, rfl⟩⟩
@[simp] theorem coe_id (X : BiindexedSet.{u}) (m : ℕ) :
    (WordHom.id X m).1 = Word.id X m := rfl.trans rfl
section
variable {X : BiindexedSet.{u}}
/-- Left-to-right categorical composition on `WordHom X`. -/
def comp {m n o : ℕ} (u : WordHom X m n) (v : WordHom X n o) : WordHom X m o :=
  ⟨u.1.comp v.1 (by exact u.2.2.trans v.2.1.symm), by simp [u.2.1, v.2.2]⟩
@[simp] theorem coe_comp {m n o : ℕ} (u : WordHom X m n) (v : WordHom X n o) :
    (u.comp v).1 = u.1.comp v.1 (u.2.2.trans v.2.1.symm) := rfl.trans rfl
@[simp] theorem id_comp {m n : ℕ} (f : WordHom X m n) : (WordHom.id X m).comp f = f :=
  Subtype.ext (Word.id_comp f.1 f.2.1.symm)
@[simp] theorem comp_id {m n : ℕ} (f : WordHom X m n) : f.comp (WordHom.id X n) = f :=
  Subtype.ext (Word.comp_id f.1 f.2.2)
@[simp] theorem comp_assoc {m n o p : ℕ}
    (f : WordHom X m n) (g : WordHom X n o) (h : WordHom X o p) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  Subtype.ext (Word.comp_assoc f.1 g.1 h.1 (f.2.2.trans g.2.1.symm) (g.2.2.trans h.2.1.symm)
    (by simp [g.2.2, h.2.1]) (by simp [f.2.2, g.2.1]))
end
end WordHom
/-- Object wrapper for the category `\mathrm{Words}_0(X)` with object set `ℕ`. -/
@[ext] structure WordsObj (X : BiindexedSet.{u}) : Type where
  /-- The underlying natural-number arity of the object. -/
  val : ℕ
/-- Category structure on `WordsObj X` with left-to-right composition `WordHom.comp`. -/
instance instCategoryWordsObj (X : BiindexedSet.{u}) :
    CategoryTheory.Category.{u} (WordsObj X) where
  Hom a b := WordHom X a.val b.val
  id a := WordHom.id X a.val
  comp f g := WordHom.comp f g
  id_comp f := by exact WordHom.id_comp f
  comp_id f := by exact WordHom.comp_id f
  assoc f g h := by exact WordHom.comp_assoc f g h

/-! ### Standard decomposition and structural induction on words -/

namespace Word
section
variable {X : BiindexedSet.{u}}
/-- The `i`-th odd component `f_i^{\mathrm{op}}` of `w` viewed as a length-zero word. -/
def mapStep (w : Word X) (i : Fin (w.length + 1)) : Word X := ofMap (w.oddHom i)
@[simp] theorem length_mapStep (w : Word X) (i : Fin (w.length + 1)) :
    (w.mapStep i).length = 0 := rfl.trans rfl
@[simp] theorem src_mapStep (w : Word X) (i : Fin (w.length + 1)) :
    (w.mapStep i).src = map0Op.toBiindexedSet.src (w.oddMap i) := rfl.trans rfl
@[simp] theorem tgt_mapStep (w : Word X) (i : Fin (w.length + 1)) :
    (w.mapStep i).tgt = map0Op.toBiindexedSet.tgt (w.oddMap i) := rfl.trans rfl
/-- The `i`-th generator step `w_{i+1}` of length `1` extracted from `w.evenGen i`. -/
def genStep (w : Word X) (i : Fin w.length) : Word X :=
  ofGen (w.evenGen i).1 (w.evenGen i).2.1 (w.evenGen i).2.2
@[simp] theorem length_genStep (w : Word X) (i : Fin w.length) :
    (w.genStep i).length = 1 := rfl.trans rfl
@[simp] theorem src_genStep (w : Word X) (i : Fin w.length) :
    (w.genStep i).src = (w.evenGen i).1 + X.src (w.evenGen i).2.1 + (w.evenGen i).2.2 :=
  rfl.trans rfl
@[simp] theorem tgt_genStep (w : Word X) (i : Fin w.length) :
    (w.genStep i).tgt = (w.evenGen i).1 + X.tgt (w.evenGen i).2.1 + (w.evenGen i).2.2 :=
  rfl.trans rfl
/-- Auxiliary bundled prefix constructor tracking the target arity of the `j`-th standard prefix. -/
def stdPrefixBundled (w : Word X) : (j : ℕ) → (hj : j ≤ w.length) →
      {u : Word X // u.tgt = map0Op.toBiindexedSet.tgt (w.oddMap ⟨j, Nat.lt_succ_of_le hj⟩)}
  | 0, _ => ⟨w.mapStep 0, by simp⟩
  | j + 1, hj =>
    let i : Fin w.length := ⟨j, hj⟩
    let prev := stdPrefixBundled w j (Nat.le_of_lt hj)
    let step := (w.genStep i).comp (w.mapStep i.succ) (by simp [w.even_tgt_eq i])
    ⟨prev.1.comp step (by
      dsimp only [step]; rw [prev.2, src_comp, src_genStep]; exact w.odd_tgt_eq i),
      by dsimp only [step, i]; simp⟩
/-- The `j`-th prefix `f_0^{\mathrm{op}} · w_1 · f_1^{\mathrm{op}} · … · w_j · f_j^{\mathrm{op}}`
of the standard decomposition of a word `w`, for `j ∈ Fin (w.length + 1)`. -/
def stdPrefix (w : Word X) (j : Fin (w.length + 1)) : Word X :=
  (stdPrefixBundled w j.val (Nat.le_of_lt_succ j.isLt)).1
@[simp] theorem stdPrefix_zero (w : Word X) : w.stdPrefix 0 = w.mapStep 0 := rfl
@[simp] theorem tgt_stdPrefix (w : Word X) (j : Fin (w.length + 1)) :
    (w.stdPrefix j).tgt = map0Op.toBiindexedSet.tgt (w.oddMap j) :=
  (stdPrefixBundled w j.val (Nat.le_of_lt_succ j.isLt)).2
/-- Recursive step of `Word.stdPrefix`. -/
theorem stdPrefix_succ (w : Word X) (i : Fin w.length)
    (heven : (w.genStep i).tgt = (w.mapStep i.succ).src)
    (h : (w.stdPrefix i.castSucc).tgt = ((w.genStep i).comp (w.mapStep i.succ) heven).src) :
    w.stdPrefix i.succ =
      (w.stdPrefix i.castSucc).comp ((w.genStep i).comp (w.mapStep i.succ) heven) h := rfl
private lemma length_stdPrefixBundled (w : Word X) :
    ∀ (j : ℕ) (hj : j ≤ w.length), (stdPrefixBundled w j hj).1.length = j
  | 0, _ => rfl
  | j + 1, hj => by
    dsimp [stdPrefixBundled]
    rw [length_comp, length_stdPrefixBundled w j (Nat.le_of_lt hj), length_comp,
      length_genStep, length_mapStep]
@[simp] theorem length_stdPrefix (w : Word X) (j : Fin (w.length + 1)) :
    (w.stdPrefix j).length = j.val := length_stdPrefixBundled w j.val (Nat.le_of_lt_succ j.isLt)
private lemma src_stdPrefixBundled (w : Word X) :
    ∀ (j : ℕ) (hj : j ≤ w.length), (stdPrefixBundled w j hj).1.src = w.src
  | 0, _ => rfl
  | j + 1, hj => by
    dsimp [stdPrefixBundled]; rw [src_comp, src_stdPrefixBundled w j (Nat.le_of_lt hj)]
@[simp] theorem src_stdPrefix (w : Word X) (j : Fin (w.length + 1)) : (w.stdPrefix j).src = w.src :=
  src_stdPrefixBundled w j.val (Nat.le_of_lt_succ j.isLt)
private lemma oddMap_stdPrefixBundled (w : Word X) : ∀ (j : ℕ) (hj : j ≤ w.length) (r : ℕ)
      (hr : r < (stdPrefixBundled w j hj).1.length + 1) (hrw : r < w.length + 1),
      r < j + 1 → (stdPrefixBundled w j hj).1.oddMap ⟨r, hr⟩ = w.oddMap ⟨r, hrw⟩
  | 0, _, r, _, _, hrj => by
    have hr0 : r = 0 := by omega
    subst hr0; rfl
  | j + 1, hj, r, hr, hrw, hrj => by
    dsimp only [stdPrefixBundled] at hr ⊢
    let i : Fin w.length := ⟨j, hj⟩; let prev := (stdPrefixBundled w j (Nat.le_of_lt hj)).1
    let heven : (w.genStep i).tgt = (w.mapStep i.succ).src := by simp [w.even_tgt_eq i]
    let step := (w.genStep i).comp (w.mapStep i.succ) heven
    have hplen : (stdPrefixBundled w j (Nat.le_of_lt hj)).1.length = j :=
      length_stdPrefixBundled w j (Nat.le_of_lt hj)
    have hplen' : prev.length = j := hplen; have hslen : step.length = 1 := by simp [step]
    by_cases hlt : r < j
    · rw [oddMap_comp_mk_of_lt prev step _ r hr (by omega)]
      exact oddMap_stdPrefixBundled w j (Nat.le_of_lt hj) r _ hrw (by omega)
    · by_cases heq : r = j
      · rw [oddMap_comp_mk_of_eq prev step _ r hr (by omega)]
        have hprev_last : prev.oddMap (Fin.last prev.length) = w.oddMap i.castSucc :=
          (oddMap_stdPrefixBundled w j (Nat.le_of_lt hj) prev.length (Nat.lt_succ_self _)
            (by omega) (by omega)).trans (congrArg w.oddMap (Fin.ext (hplen'.trans (by simp [i]))))
        have hstep0 : step.oddMap 0 = map0Op.biiMk (map0Op.id
            ((w.evenGen i).1 + X.src (w.evenGen i).2.1 + (w.evenGen i).2.2)) :=
          oddMap_comp_mk_of_lt (w.genStep i) (w.mapStep i.succ) heven 0 (Nat.zero_lt_succ _)
            (by dsimp [genStep, ofGen]; omega)
        rw [hprev_last, hstep0, map0Op.biiComp_id_right _ _ (w.odd_tgt_eq i)]
        exact congrArg w.oddMap (Fin.ext (by simp [i, heq]))
      · have hr_succ : r = j + 1 := by omega
        rw [oddMap_comp_mk_of_gt prev step _ r hr (by omega)]
        have h1 : step.oddMap ⟨r - prev.length, by omega⟩ = step.oddMap ⟨1, by omega⟩ :=
          congrArg step.oddMap (Fin.ext (by dsimp; omega))
        rw [h1]; dsimp only [step]
        rw [oddMap_comp_mk_of_eq (w.genStep i) (w.mapStep i.succ) heven 1
          (by dsimp [comp, genStep, ofGen, mapStep, ofMap]; omega) rfl]
        have hg1 : (w.genStep i).oddMap (Fin.last (w.genStep i).length) = map0Op.biiMk
            (map0Op.id ((w.evenGen i).1 + X.tgt (w.evenGen i).2.1 + (w.evenGen i).2.2)) := rfl
        have hm0 : (w.mapStep i.succ).oddMap 0 = w.oddMap i.succ := rfl
        rw [hg1, hm0, map0Op.biiComp_id_left _ _ (w.even_tgt_eq i)]
        exact congrArg w.oddMap (Fin.ext (by simp [i, hr_succ]))
private lemma evenGen_stdPrefixBundled (w : Word X) : ∀ (j : ℕ) (hj : j ≤ w.length) (r : ℕ)
      (hr : r < (stdPrefixBundled w j hj).1.length) (hrw : r < w.length),
      r < j → (stdPrefixBundled w j hj).1.evenGen ⟨r, hr⟩ = w.evenGen ⟨r, hrw⟩
  | 0, _, _, _, _, hrj => by omega
  | j + 1, hj, r, hr, hrw, hrj => by
    dsimp only [stdPrefixBundled] at hr ⊢
    let i : Fin w.length := ⟨j, hj⟩; let prev := (stdPrefixBundled w j (Nat.le_of_lt hj)).1
    let heven : (w.genStep i).tgt = (w.mapStep i.succ).src := by simp [w.even_tgt_eq i]
    let step := (w.genStep i).comp (w.mapStep i.succ) heven
    have hplen : prev.length = j := length_stdPrefixBundled w j (Nat.le_of_lt hj)
    have hslen : step.length = 1 := by simp [step]
    by_cases hlt : r < j
    · rw [evenGen_comp_mk_of_lt prev step _ r hr (by omega)]
      exact evenGen_stdPrefixBundled w j (Nat.le_of_lt hj) r _ hrw hlt
    · have heq : r = j := by omega
      rw [evenGen_comp_mk_of_ge prev step _ r hr (by omega)]
      have h0 : step.evenGen ⟨r - prev.length, by omega⟩ = step.evenGen ⟨0, by omega⟩ :=
        congrArg step.evenGen (Fin.ext (by dsimp; omega))
      rw [h0]; dsimp only [step]
      rw [evenGen_comp_mk_of_lt (w.genStep i) (w.mapStep i.succ) heven 0
        (by dsimp [comp, genStep, ofGen, mapStep, ofMap]; omega) (by dsimp [genStep, ofGen]; omega)]
      exact congrArg w.evenGen (Fin.ext (by simp [i, heq]))
/-- Standard decomposition theorem: `w.stdPrefix (Fin.last w.length) = w`. -/
@[simp] theorem stdPrefix_last (w : Word X) : w.stdPrefix (Fin.last w.length) = w :=
  ext_of_val (by simp)
    (fun r hr hrw ↦ oddMap_stdPrefixBundled w w.length le_rfl r hr hrw hrw)
    (fun r hr hrw ↦ evenGen_stdPrefixBundled w w.length le_rfl r hr hrw hrw)
/-- Uniqueness of the standard decomposition into map steps and generator steps. -/
theorem stdDecomp_unique (w₁ w₂ : Word X) :
    w₁.stdPrefix (Fin.last w₁.length) = w₂.stdPrefix (Fin.last w₂.length) ↔
      w₁.length = w₂.length ∧
      (∀ (i : ℕ) (h₁ : i < w₁.length + 1) (h₂ : i < w₂.length + 1),
        w₁.mapStep ⟨i, h₁⟩ = w₂.mapStep ⟨i, h₂⟩) ∧
      (∀ (i : ℕ) (h₁ : i < w₁.length) (h₂ : i < w₂.length),
        w₁.genStep ⟨i, h₁⟩ = w₂.genStep ⟨i, h₂⟩) := by
  rw [stdPrefix_last, stdPrefix_last]
  refine ⟨fun h ↦ by subst h; exact ⟨rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩, ?_⟩
  rintro ⟨hLen, hMap, hGen⟩
  refine ext_of_val hLen (fun i hi₁ hi₂ ↦ ?_) (fun i hi₁ hi₂ ↦ ?_)
  · exact congrArg (fun u ↦ u.oddMap (Fin.last u.length)) (hMap i hi₁ hi₂)
  · obtain ⟨hl, hx, hr⟩ := ofGen_inj.mp (hGen i hi₁ hi₂); exact Prod.ext hl (Prod.ext hx hr)
/-- Characterization of words of length `0`: every length-zero word is `Word.ofMap f`. -/
theorem length_zero_iff (w : Word X) :
    w.length = 0 ↔ ∃ f : map0Op.Hom w.src w.tgt, w = ofMap f := by
  refine ⟨fun hw ↦ ?_, fun ⟨_, hw⟩ ↦ (congrArg Word.length hw).trans rfl⟩
  have hlast : (0 : Fin (w.length + 1)) = Fin.last w.length := Fin.ext (by simp [hw])
  have htgt : map0Op.toBiindexedSet.tgt (w.oddMap 0) = w.tgt := by rw [hlast]; rfl
  refine ⟨map0Op.castHom rfl htgt (w.oddHom 0), ext_of_val hw (fun i hi₁ _ ↦ ?_) (fun _ _ h2 ↦ ?_)⟩
  · have hi0 : i = 0 := by omega
    subst hi0; change w.oddMap 0 = map0Op.biiMk (map0Op.castHom rfl htgt (w.oddHom 0))
    conv_lhs => rw [← w.biiMk_oddHom 0]
    exact (map0Op.biiMk_eq_iff).mpr ⟨rfl, htgt, (map0Op.castHom_heq rfl htgt (w.oddHom 0)).symm⟩
  · dsimp [ofMap] at h2; omega
/-- Untyped version of `length_zero_iff` existentially quantifying over arities. -/
theorem length_eq_zero_iff_exists_ofMap (w : Word X) :
    w.length = 0 ↔ ∃ (m n : ℕ) (f : map0Op.Hom m n), w = ofMap f :=
  (length_zero_iff w).trans ⟨fun ⟨f, hf⟩ ↦ ⟨w.src, w.tgt, f, hf⟩,
    fun ⟨_, _, f, hf⟩ ↦ by subst hf; exact ⟨f, rfl⟩⟩
/-- Right-step (`snoc`) decomposition of a word of length `k + 1` as `u · ((l, x, r) · f)`. -/
theorem snoc_decomp (w : Word X) {k : ℕ} (hk : w.length = k + 1) :
    ∃ (u : Word X) (l : ℕ) (x : X.Carrier) (r : ℕ) (f : map0Op.Hom (l + X.tgt x + r) w.tgt)
      (hvf : (ofGen l x r).tgt = (ofMap (X := X) f).src)
      (huv : u.tgt = ((ofGen l x r).comp (ofMap f) hvf).src),
      u.length = k ∧ u.src = w.src ∧ u.tgt = l + X.src x + r ∧
      w = u.comp ((ofGen l x r).comp (ofMap f) hvf) huv := by
  let i : Fin w.length := ⟨k, by omega⟩
  have hi_succ : i.succ = Fin.last w.length := Fin.ext (by simp [i, hk])
  have hstep_eq : w.stdPrefix i.succ = w := by rw [hi_succ, stdPrefix_last]
  let u := w.stdPrefix i.castSucc
  let l := (w.evenGen i).1; let x := (w.evenGen i).2.1; let r := (w.evenGen i).2.2
  have hsrc_f : l + X.tgt x + r = map0Op.toBiindexedSet.src (w.oddMap i.succ) := w.even_tgt_eq i
  have htgt_f : map0Op.toBiindexedSet.tgt (w.oddMap i.succ) = w.tgt := by rw [hi_succ]; rfl
  let f : map0Op.Hom (l + X.tgt x + r) w.tgt := map0Op.castHom hsrc_f.symm htgt_f (w.oddHom i.succ)
  have hf_map : ofMap (X := X) f = w.mapStep i.succ :=
    ofMap_eq_iff.mpr ⟨hsrc_f, htgt_f.symm, map0Op.castHom_heq hsrc_f.symm htgt_f (w.oddHom i.succ)⟩
  have hu_tgt : u.tgt = l + X.src x + r := by dsimp [u]; rw [tgt_stdPrefix]; exact w.odd_tgt_eq i
  have hvf : (ofGen l x r).tgt = (ofMap (X := X) f).src := by simp
  have huv : u.tgt = ((ofGen l x r).comp (ofMap f) hvf).src := by simp [hu_tgt]
  refine ⟨u, l, x, r, f, hvf, huv, by simp [u, i], by simp [u], hu_tgt, hstep_eq.symm.trans ?_⟩
  rw [stdPrefix_succ w i (by simp [w.even_tgt_eq i]) (by simp [w.odd_tgt_eq i])]
  exact comp_congr rfl (comp_congr rfl hf_map.symm _ _) _ _
/-- Characterization of words of length `1` as `f_0^{\mathrm{op}} · ((l, x, r) ·
f_1^{\mathrm{op}})`. -/
theorem length_one_iff (w : Word X) :
    w.length = 1 ↔ ∃ (l : ℕ) (x : X.Carrier) (r : ℕ) (f₀ : map0Op.Hom w.src (l + X.src x + r))
      (f₁ : map0Op.Hom (l + X.tgt x + r) w.tgt)
      (h₁ : (ofGen l x r).tgt = (ofMap (X := X) f₁).src)
      (h₀ : (ofMap (X := X) f₀).tgt = ((ofGen l x r).comp (ofMap f₁) h₁).src),
      w = (ofMap f₀).comp ((ofGen l x r).comp (ofMap f₁) h₁) h₀ := by
  refine ⟨fun hw ↦ ?_, fun ⟨_, _, _, _, _, _, _, hw⟩ ↦ (congrArg Word.length hw).trans (by simp)⟩
  obtain ⟨u, l, x, r, f₁, hvf, _, hu_len, hu_src, hu_tgt, hwu⟩ := snoc_decomp w hw
  obtain ⟨f₀', hf₀'⟩ := (length_zero_iff u).mp hu_len
  let f₀ : map0Op.Hom w.src (l + X.src x + r) := map0Op.castHom hu_src hu_tgt f₀'
  have hf₀_eq : (ofMap f₀' : Word X) = ofMap f₀ :=
    ofMap_eq_iff.mpr ⟨hu_src, hu_tgt, (map0Op.castHom_heq hu_src hu_tgt f₀').symm⟩
  exact ⟨l, x, r, f₀, f₁, hvf, by simp, hwu.trans (comp_congr (hf₀'.trans hf₀_eq) rfl _ _)⟩
/-- Characterization of words of length at most `1`. -/
theorem length_le_one_iff (w : Word X) :
    w.length ≤ 1 ↔ (∃ f : map0Op.Hom w.src w.tgt, w = ofMap f) ∨
      ∃ (l : ℕ) (x : X.Carrier) (r : ℕ) (f₀ : map0Op.Hom w.src (l + X.src x + r))
        (f₁ : map0Op.Hom (l + X.tgt x + r) w.tgt)
        (h₁ : (ofGen l x r).tgt = (ofMap (X := X) f₁).src)
        (h₀ : (ofMap (X := X) f₀).tgt = ((ofGen l x r).comp (ofMap f₁) h₁).src),
        w = (ofMap f₀).comp ((ofGen l x r).comp (ofMap f₁) h₁) h₀ := by
  rw [← length_zero_iff, ← length_one_iff]; omega
/-- Structural right-step (`snoc`) induction principle on `Word X`. -/
theorem snoc_induction {P : Word X → Prop} (hMap : ∀ {m n : ℕ} (f : map0Op.Hom m n), P (ofMap f))
    (hSnoc : ∀ (u : Word X) (l : ℕ) (x : X.Carrier) (r : ℕ) {n : ℕ}
      (f : map0Op.Hom (l + X.tgt x + r) n) (hvf : (ofGen l x r).tgt = (ofMap (X := X) f).src)
      (huv : u.tgt = ((ofGen l x r).comp (ofMap f) hvf).src),
      P u → P (u.comp ((ofGen l x r).comp (ofMap f) hvf) huv)) (w : Word X) : P w := by
  suffices ∀ (k : ℕ) (v : Word X), v.length = k → P v from this w.length w rfl
  intro k; induction k with
  | zero => intro v hv; obtain ⟨f, hvf⟩ := (length_zero_iff v).mp hv; rw [hvf]; exact hMap f
  | succ k ih =>
    intro v hv; obtain ⟨u, l, x, r, f, hvf, huv, hu_len, _, _, hvu⟩ := snoc_decomp v hv
    rw [hvu]; exact hSnoc u l x r f hvf huv (ih u hu_len)
/-- Induction principle reducing properties of words to length `≤ 1` and length-`1` right steps. -/
theorem comp_length_one_induction {P : Word X → Prop} (hLeOne : ∀ w : Word X, w.length ≤ 1 → P w)
    (hStep : ∀ (u v : Word X) (h : u.tgt = v.src), v.length = 1 → P u → P (u.comp v h))
    (w : Word X) : P w :=
  snoc_induction (fun f ↦ hLeOne (ofMap f) (by simp))
    (fun u l x r _ f hvf huv hu ↦ hStep u ((ofGen l x r).comp (ofMap f) hvf) huv (by simp) hu) w
/-- Categorical generation induction principle: `Word X` is generated by `ofMap` and `ofGen`. -/
theorem gen_comp_induction {P : Word X → Prop}
    (hMap : ∀ {m n : ℕ} (f : map0Op.Hom m n), P (ofMap f))
    (hGen : ∀ (l : ℕ) (x : X.Carrier) (r : ℕ), P (ofGen l x r))
    (hComp : ∀ (u v : Word X) (h : u.tgt = v.src), P u → P v → P (u.comp v h)) (w : Word X) : P w :=
  snoc_induction hMap (fun u l x r _ f hvf huv hu ↦
    hComp u _ huv hu (hComp _ _ hvf (hGen l x r) (hMap f))) w
end
end Word

/-! ### Triangle arity shifts and word tensor powers -/

/-- Right shift `a ▷ p := a * \mathrm{id}_p^{\mathrm{op}}` on `map0Op.toBiindexedSet.Carrier`. -/
def mapShiftRight (a : map0Op.toBiindexedSet.Carrier) (p : ℕ) :
    map0Op.toBiindexedSet.Carrier := a * map0Op.biiMk (map0Op.id p)
/-- Left shift `q ◁ a := \mathrm{id}_q^{\mathrm{op}} * a` on `map0Op.toBiindexedSet.Carrier`. -/
def mapShiftLeft (q : ℕ) (a : map0Op.toBiindexedSet.Carrier) :
    map0Op.toBiindexedSet.Carrier := map0Op.biiMk (map0Op.id q) * a
/-- Two-sided shift `q ◁ a ▷ p` on `map0Op.toBiindexedSet.Carrier`. -/
def mapShiftBoth (q : ℕ) (a : map0Op.toBiindexedSet.Carrier) (p : ℕ) :
    map0Op.toBiindexedSet.Carrier := map0Op.biiMk (map0Op.id q) * a * map0Op.biiMk (map0Op.id p)
theorem mapShiftRight_def (a : map0Op.toBiindexedSet.Carrier) (p : ℕ) :
    mapShiftRight a p = a * map0Op.biiMk (map0Op.id p) := rfl
theorem mapShiftLeft_def (q : ℕ) (a : map0Op.toBiindexedSet.Carrier) :
    mapShiftLeft q a = map0Op.biiMk (map0Op.id q) * a := rfl
theorem mapShiftBoth_def (q : ℕ) (a : map0Op.toBiindexedSet.Carrier) (p : ℕ) :
    mapShiftBoth q a p = map0Op.biiMk (map0Op.id q) * a * map0Op.biiMk (map0Op.id p) := rfl
@[simp] theorem mapShiftRight_src (a : map0Op.toBiindexedSet.Carrier) (p : ℕ) :
    map0Op.toBiindexedSet.src (mapShiftRight a p) = map0Op.toBiindexedSet.src a + p :=
  rfl.trans rfl
@[simp] theorem mapShiftRight_tgt (a : map0Op.toBiindexedSet.Carrier) (p : ℕ) :
    map0Op.toBiindexedSet.tgt (mapShiftRight a p) = map0Op.toBiindexedSet.tgt a + p :=
  rfl.trans rfl
@[simp] theorem mapShiftLeft_src (q : ℕ) (a : map0Op.toBiindexedSet.Carrier) :
    map0Op.toBiindexedSet.src (mapShiftLeft q a) = q + map0Op.toBiindexedSet.src a :=
  rfl.trans rfl
@[simp] theorem mapShiftLeft_tgt (q : ℕ) (a : map0Op.toBiindexedSet.Carrier) :
    map0Op.toBiindexedSet.tgt (mapShiftLeft q a) = q + map0Op.toBiindexedSet.tgt a :=
  rfl.trans rfl
@[simp] theorem mapShiftBoth_src (q : ℕ) (a : map0Op.toBiindexedSet.Carrier) (p : ℕ) :
    map0Op.toBiindexedSet.src (mapShiftBoth q a p) = q + map0Op.toBiindexedSet.src a + p :=
  rfl.trans rfl
@[simp] theorem mapShiftBoth_tgt (q : ℕ) (a : map0Op.toBiindexedSet.Carrier) (p : ℕ) :
    map0Op.toBiindexedSet.tgt (mapShiftBoth q a p) = q + map0Op.toBiindexedSet.tgt a + p :=
  rfl.trans rfl
@[simp] theorem mapShiftRight_biiMk {m n : ℕ} (f : map0Op.Hom m n) (p : ℕ) :
    mapShiftRight (map0Op.biiMk f) p = map0Op.biiMk (map0Op.boxtimes f (map0Op.id p)) :=
  rfl.trans rfl
@[simp] theorem mapShiftLeft_biiMk (q : ℕ) {m n : ℕ} (f : map0Op.Hom m n) :
    mapShiftLeft q (map0Op.biiMk f) = map0Op.biiMk (map0Op.boxtimes (map0Op.id q) f) :=
  rfl.trans rfl
@[simp] theorem mapShiftBoth_biiMk (q : ℕ) {m n : ℕ} (f : map0Op.Hom m n) (p : ℕ) :
    mapShiftBoth q (map0Op.biiMk f) p =
      map0Op.biiMk (map0Op.boxtimes (map0Op.boxtimes (map0Op.id q) f) (map0Op.id p)) :=
  rfl.trans rfl
private lemma mapShiftLeft_mapShiftLeft (q p : ℕ) (a : map0Op.toBiindexedSet.Carrier) :
    mapShiftLeft q (mapShiftLeft p a) = mapShiftLeft (q + p) a := by
  rw [mapShiftLeft_def, mapShiftLeft_def, ← mul_assoc, map0Op.biiMk_id_mul_biiMk_id]; rfl
private lemma mapShiftRight_mapShiftRight (a : map0Op.toBiindexedSet.Carrier) (p q : ℕ) :
    mapShiftRight (mapShiftRight a p) q = mapShiftRight a (p + q) := by
  rw [mapShiftRight_def, mapShiftRight_def, mul_assoc, map0Op.biiMk_id_mul_biiMk_id]; rfl
private lemma mapShiftBoth_mapShiftBoth (d q : ℕ) (a : map0Op.toBiindexedSet.Carrier) (p b : ℕ) :
    mapShiftBoth d (mapShiftBoth q a p) b = mapShiftBoth (d + q) a (p + b) := by
  simp only [mapShiftBoth_def, mul_assoc]
  rw [map0Op.biiMk_id_mul_biiMk_id p b, ← mul_assoc (map0Op.biiMk (map0Op.id d)),
    map0Op.biiMk_id_mul_biiMk_id d q]
private lemma mapShiftRight_biiComp (a b : map0Op.toBiindexedSet.Carrier)
    (h : map0Op.toBiindexedSet.tgt a = map0Op.toBiindexedSet.src b) (p : ℕ) :
    mapShiftRight (map0Op.biiComp a b) p =
      map0Op.biiComp (mapShiftRight a p) (mapShiftRight b p) := by
  have hid : map0Op.biiMk (map0Op.id p) =
      map0Op.biiComp (map0Op.biiMk (map0Op.id p)) (map0Op.biiMk (map0Op.id p)) := by simp
  conv_lhs => rw [mapShiftRight_def, hid]
  exact (map0Op.biiComp_mul a b _ _ h (by simp)).symm
private lemma mapShiftLeft_biiComp (q : ℕ) (a b : map0Op.toBiindexedSet.Carrier)
    (h : map0Op.toBiindexedSet.tgt a = map0Op.toBiindexedSet.src b) :
    mapShiftLeft q (map0Op.biiComp a b) =
      map0Op.biiComp (mapShiftLeft q a) (mapShiftLeft q b) := by
  have hid : map0Op.biiMk (map0Op.id q) =
      map0Op.biiComp (map0Op.biiMk (map0Op.id q)) (map0Op.biiMk (map0Op.id q)) := by simp
  conv_lhs => rw [mapShiftLeft_def, hid]
  exact (map0Op.biiComp_mul _ _ a b (by simp) h).symm
/-- Right shift `(l, x, r) ▷ p := (l, x, r + p)` on generator triples. -/
def genShiftRight {X : BiindexedSet.{u}} (g : ℕ × X.Carrier × ℕ) (p : ℕ) :
    ℕ × X.Carrier × ℕ := (g.1, g.2.1, g.2.2 + p)
/-- Left shift `q ◁ (l, x, r) := (q + l, x, r)` on generator triples. -/
def genShiftLeft {X : BiindexedSet.{u}} (q : ℕ) (g : ℕ × X.Carrier × ℕ) :
    ℕ × X.Carrier × ℕ := (q + g.1, g.2.1, g.2.2)
/-- Two-sided shift `q ◁ (l, x, r) ▷ p := (q + l, x, r + p)` on generator triples. -/
def genShiftBoth {X : BiindexedSet.{u}} (q : ℕ) (g : ℕ × X.Carrier × ℕ) (p : ℕ) :
    ℕ × X.Carrier × ℕ := (q + g.1, g.2.1, g.2.2 + p)

namespace Word
section
variable {X : BiindexedSet.{u}}
/-- Right arity shift `w ▷ p` of a word `w`. -/
def shiftRight (w : Word X) (p : ℕ) : Word X where
  length := w.length
  oddMap i := mapShiftRight (w.oddMap i) p
  evenGen i := genShiftRight (w.evenGen i) p
  odd_tgt_eq i := by dsimp [genShiftRight]; rw [mapShiftRight_tgt]; have := w.odd_tgt_eq i; omega
  even_tgt_eq i := by dsimp [genShiftRight]; rw [mapShiftRight_src]; have := w.even_tgt_eq i; omega
/-- Left arity shift `q ◁ w` of a word `w`. -/
def shiftLeft (q : ℕ) (w : Word X) : Word X where
  length := w.length
  oddMap i := mapShiftLeft q (w.oddMap i)
  evenGen i := genShiftLeft q (w.evenGen i)
  odd_tgt_eq i := by dsimp [genShiftLeft]; rw [mapShiftLeft_tgt]; have := w.odd_tgt_eq i; omega
  even_tgt_eq i := by dsimp [genShiftLeft]; rw [mapShiftLeft_src]; have := w.even_tgt_eq i; omega
/-- Two-sided arity shift `q ◁ w ▷ p` of a word `w`. -/
def shiftBoth (q : ℕ) (w : Word X) (p : ℕ) : Word X where
  length := w.length
  oddMap i := mapShiftBoth q (w.oddMap i) p
  evenGen i := genShiftBoth q (w.evenGen i) p
  odd_tgt_eq i := by dsimp [genShiftBoth]; rw [mapShiftBoth_tgt]; have := w.odd_tgt_eq i; omega
  even_tgt_eq i := by dsimp [genShiftBoth]; rw [mapShiftBoth_src]; have := w.even_tgt_eq i; omega
@[simp] theorem length_shiftRight (w : Word X) (p : ℕ) :
    (w.shiftRight p).length = w.length := rfl.trans rfl
@[simp] theorem length_shiftLeft (q : ℕ) (w : Word X) :
    (Word.shiftLeft q w).length = w.length := rfl.trans rfl
@[simp] theorem length_shiftBoth (q : ℕ) (w : Word X) (p : ℕ) :
    (Word.shiftBoth q w p).length = w.length := rfl.trans rfl
@[simp] theorem src_shiftRight (w : Word X) (p : ℕ) :
    (w.shiftRight p).src = w.src + p := rfl.trans rfl
@[simp] theorem tgt_shiftRight (w : Word X) (p : ℕ) :
    (w.shiftRight p).tgt = w.tgt + p := rfl.trans rfl
@[simp] theorem src_shiftLeft (q : ℕ) (w : Word X) :
    (Word.shiftLeft q w).src = q + w.src := rfl.trans rfl
@[simp] theorem tgt_shiftLeft (q : ℕ) (w : Word X) :
    (Word.shiftLeft q w).tgt = q + w.tgt := rfl.trans rfl
@[simp] theorem src_shiftBoth (q : ℕ) (w : Word X) (p : ℕ) :
    (Word.shiftBoth q w p).src = q + w.src + p := rfl.trans rfl
@[simp] theorem tgt_shiftBoth (q : ℕ) (w : Word X) (p : ℕ) :
    (Word.shiftBoth q w p).tgt = q + w.tgt + p := rfl.trans rfl
/-- Left zero shift identity `0 ◁ w = w`. -/
@[simp] theorem shiftLeft_zero (w : Word X) : Word.shiftLeft 0 w = w :=
  ext_of_val rfl (fun i hi₁ _ ↦ one_mul (w.oddMap ⟨i, hi₁⟩))
    (fun i hi₁ _ ↦ Prod.ext (Nat.zero_add (w.evenGen ⟨i, hi₁⟩).1) (Prod.ext rfl rfl))
/-- Right zero shift identity `w ▷ 0 = w`. -/
@[simp] theorem shiftRight_zero (w : Word X) : w.shiftRight 0 = w :=
  ext_of_val rfl (fun i hi₁ _ ↦ mul_one (w.oddMap ⟨i, hi₁⟩))
    (fun i hi₁ _ ↦ Prod.ext rfl (Prod.ext rfl (Nat.add_zero (w.evenGen ⟨i, hi₁⟩).2.2)))
/-- Iterated left shift identity `q ◁ (p ◁ w) = (q + p) ◁ w`. -/
theorem shiftLeft_shiftLeft (q p : ℕ) (w : Word X) :
    Word.shiftLeft q (Word.shiftLeft p w) = Word.shiftLeft (q + p) w :=
  ext_of_val rfl (fun i hi₁ _ ↦ mapShiftLeft_mapShiftLeft q p (w.oddMap ⟨i, hi₁⟩))
    (fun i hi₁ _ ↦ Prod.ext (Nat.add_assoc q p (w.evenGen ⟨i, hi₁⟩).1).symm rfl)
/-- Iterated right shift identity `(w ▷ p) ▷ q = w ▷ (p + q)`. -/
theorem shiftRight_shiftRight (w : Word X) (p q : ℕ) :
    (w.shiftRight p).shiftRight q = w.shiftRight (p + q) :=
  ext_of_val rfl (fun i hi₁ _ ↦ mapShiftRight_mapShiftRight (w.oddMap ⟨i, hi₁⟩) p q)
    (fun i hi₁ _ ↦ Prod.ext rfl (Prod.ext rfl (Nat.add_assoc (w.evenGen ⟨i, hi₁⟩).2.2 p q)))
/-- Compatibility `(q ◁ w) ▷ p = q ◁ w ▷ p`. -/
theorem shiftRight_shiftLeft (q : ℕ) (w : Word X) (p : ℕ) :
    (Word.shiftLeft q w).shiftRight p = Word.shiftBoth q w p :=
  ext_of_val rfl (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
/-- Compatibility `q ◁ (w ▷ p) = q ◁ w ▷ p`. -/
theorem shiftLeft_shiftRight (q : ℕ) (w : Word X) (p : ℕ) :
    Word.shiftLeft q (w.shiftRight p) = Word.shiftBoth q w p :=
  ext_of_val rfl (fun _ _ _ ↦ (mul_assoc _ _ _).symm) (fun _ _ _ ↦ rfl)
@[simp] theorem shiftBoth_zero_left (w : Word X) (p : ℕ) :
    Word.shiftBoth 0 w p = w.shiftRight p := by rw [← shiftRight_shiftLeft, shiftLeft_zero]
@[simp] theorem shiftBoth_zero_right (q : ℕ) (w : Word X) :
    Word.shiftBoth q w 0 = Word.shiftLeft q w := by rw [← shiftRight_shiftLeft, shiftRight_zero]
/-- Iterated two-sided shift identity `d ◁ (q ◁ w ▷ p) ▷ b = (d + q) ◁ w ▷ (p + b)`. -/
theorem shiftBoth_shiftBoth (d q : ℕ) (w : Word X) (p b : ℕ) :
    Word.shiftBoth d (Word.shiftBoth q w p) b = Word.shiftBoth (d + q) w (p + b) :=
  ext_of_val rfl (fun i hi₁ _ ↦ mapShiftBoth_mapShiftBoth d q (w.oddMap ⟨i, hi₁⟩) p b)
    (fun i hi₁ _ ↦ Prod.ext (Nat.add_assoc d q (w.evenGen ⟨i, hi₁⟩).1).symm
      (Prod.ext rfl (Nat.add_assoc (w.evenGen ⟨i, hi₁⟩).2.2 p b)))
/-- Functoriality of `shiftLeft` over word composition: `(q ◁ w) · (q ◁ w') = q ◁ (w · w')`. -/
theorem shiftLeft_comp (q : ℕ) (w w' : Word X) (h : w.tgt = w'.src)
    (hq : (Word.shiftLeft q w).tgt = (Word.shiftLeft q w').src) :
    (Word.shiftLeft q w).comp (Word.shiftLeft q w') hq = Word.shiftLeft q (w.comp w' h) := by
  refine ext_of_val rfl (fun i hi₁ hi₂ ↦ ?_) (fun i hi₁ hi₂ ↦ ?_)
  · by_cases hlt : i < w.length
    · rw [oddMap_comp_mk_of_lt (Word.shiftLeft q w) (Word.shiftLeft q w') hq i hi₁ hlt]
      change mapShiftLeft q (w.oddMap ⟨i, _⟩) = mapShiftLeft q ((w.comp w' h).oddMap ⟨i, hi₂⟩)
      rw [oddMap_comp_mk_of_lt w w' h i hi₂ hlt]
    · by_cases heq : i = w.length
      · rw [oddMap_comp_mk_of_eq (Word.shiftLeft q w) (Word.shiftLeft q w') hq i hi₁ heq]
        change _ = mapShiftLeft q ((w.comp w' h).oddMap ⟨i, hi₂⟩)
        rw [oddMap_comp_mk_of_eq w w' h i hi₂ heq]; exact (mapShiftLeft_biiComp q _ _ h).symm
      · rw [oddMap_comp_mk_of_gt (Word.shiftLeft q w) (Word.shiftLeft q w') hq i hi₁
          (by dsimp [shiftLeft]; omega)]
        change mapShiftLeft q (w'.oddMap _) = mapShiftLeft q ((w.comp w' h).oddMap ⟨i, hi₂⟩)
        rw [oddMap_comp_mk_of_gt w w' h i hi₂ (by omega)]; rfl
  · by_cases hlt : i < w.length
    · rw [evenGen_comp_mk_of_lt (Word.shiftLeft q w) (Word.shiftLeft q w') hq i hi₁ hlt]
      change genShiftLeft q (w.evenGen ⟨i, hlt⟩) = genShiftLeft q ((w.comp w' h).evenGen ⟨i, hi₂⟩)
      rw [evenGen_comp_mk_of_lt w w' h i hi₂ hlt]
    · rw [evenGen_comp_mk_of_ge (Word.shiftLeft q w) (Word.shiftLeft q w') hq i hi₁
        (by dsimp [shiftLeft]; omega)]
      change genShiftLeft q (w'.evenGen _) = genShiftLeft q ((w.comp w' h).evenGen ⟨i, hi₂⟩)
      rw [evenGen_comp_mk_of_ge w w' h i hi₂ (by omega)]; rfl
/-- Functoriality of `shiftRight` over word composition: `(w ▷ p) · (w' ▷ p) = (w · w') ▷ p`. -/
theorem shiftRight_comp (w w' : Word X) (p : ℕ) (h : w.tgt = w'.src)
    (hp : (w.shiftRight p).tgt = (w'.shiftRight p).src) :
    (w.shiftRight p).comp (w'.shiftRight p) hp = (w.comp w' h).shiftRight p := by
  refine ext_of_val rfl (fun i hi₁ hi₂ ↦ ?_) (fun i hi₁ hi₂ ↦ ?_)
  · by_cases hlt : i < w.length
    · rw [oddMap_comp_mk_of_lt (w.shiftRight p) (w'.shiftRight p) hp i hi₁ hlt]
      change mapShiftRight (w.oddMap ⟨i, _⟩) p = mapShiftRight ((w.comp w' h).oddMap ⟨i, hi₂⟩) p
      rw [oddMap_comp_mk_of_lt w w' h i hi₂ hlt]
    · by_cases heq : i = w.length
      · rw [oddMap_comp_mk_of_eq (w.shiftRight p) (w'.shiftRight p) hp i hi₁ heq]
        change _ = mapShiftRight ((w.comp w' h).oddMap ⟨i, hi₂⟩) p
        rw [oddMap_comp_mk_of_eq w w' h i hi₂ heq]; exact (mapShiftRight_biiComp _ _ h p).symm
      · rw [oddMap_comp_mk_of_gt (w.shiftRight p) (w'.shiftRight p) hp i hi₁
          (by dsimp [shiftRight]; omega)]
        change mapShiftRight (w'.oddMap _) p = mapShiftRight ((w.comp w' h).oddMap ⟨i, hi₂⟩) p
        rw [oddMap_comp_mk_of_gt w w' h i hi₂ (by omega)]; rfl
  · by_cases hlt : i < w.length
    · rw [evenGen_comp_mk_of_lt (w.shiftRight p) (w'.shiftRight p) hp i hi₁ hlt]
      change genShiftRight (w.evenGen ⟨i, hlt⟩) p =
        genShiftRight ((w.comp w' h).evenGen ⟨i, hi₂⟩) p
      rw [evenGen_comp_mk_of_lt w w' h i hi₂ hlt]
    · rw [evenGen_comp_mk_of_ge (w.shiftRight p) (w'.shiftRight p) hp i hi₁
        (by dsimp [shiftRight]; omega)]
      change genShiftRight (w'.evenGen _) p = genShiftRight ((w.comp w' h).evenGen ⟨i, hi₂⟩) p
      rw [evenGen_comp_mk_of_ge w w' h i hi₂ (by omega)]; rfl
/-- Functoriality of `shiftBoth` over word composition. -/
theorem shiftBoth_comp (q : ℕ) (w w' : Word X) (p : ℕ) (h : w.tgt = w'.src)
    (hqp : (Word.shiftBoth q w p).tgt = (Word.shiftBoth q w' p).src) :
    (Word.shiftBoth q w p).comp (Word.shiftBoth q w' p) hqp =
      Word.shiftBoth q (w.comp w' h) p := by
  refine (comp_congr (shiftRight_shiftLeft q w p).symm (shiftRight_shiftLeft q w' p).symm
    hqp (by simp [h])).trans ?_
  rw [shiftRight_comp _ _ p (by simp [h]) (by simp [h]), shiftLeft_comp q w w' h (by simp [h]),
    shiftRight_shiftLeft]
/-- Right shift of a map word `Word.ofMap f`. -/
@[simp] theorem shiftRight_ofMap {m n : ℕ} (f : map0Op.Hom m n) (p : ℕ) :
    (ofMap f : Word X).shiftRight p = ofMap (map0Op.boxtimes f (map0Op.id p)) :=
  ext_of_val rfl (fun _ _ _ ↦ rfl) (fun _ _ hi₂ ↦ by dsimp [ofMap] at hi₂; omega)
/-- Left shift of a map word `Word.ofMap f`. -/
@[simp] theorem shiftLeft_ofMap (q : ℕ) {m n : ℕ} (f : map0Op.Hom m n) :
    Word.shiftLeft q (ofMap f : Word X) = ofMap (map0Op.boxtimes (map0Op.id q) f) :=
  ext_of_val rfl (fun _ _ _ ↦ rfl) (fun _ _ hi₂ ↦ by dsimp [ofMap] at hi₂; omega)
/-- Two-sided shift of a map word `Word.ofMap f`. -/
theorem shiftBoth_ofMap (q : ℕ) {m n : ℕ} (f : map0Op.Hom m n) (p : ℕ) :
    Word.shiftBoth q (ofMap f : Word X) p =
      ofMap (map0Op.boxtimes (map0Op.boxtimes (map0Op.id q) f) (map0Op.id p)) :=
  ext_of_val rfl (fun _ _ _ ↦ rfl) (fun _ _ hi₂ ↦ by dsimp [ofMap] at hi₂; omega)
end
@[simp] theorem shiftRight_id (X : BiindexedSet.{u}) (m p : ℕ) :
    (Word.id X m).shiftRight p = Word.id X (m + p) := by
  rw [id_def, shiftRight_ofMap, map0Op.id_boxtimes_id, ← id_def]
@[simp] theorem shiftLeft_id (X : BiindexedSet.{u}) (q m : ℕ) :
    Word.shiftLeft q (Word.id X m) = Word.id X (q + m) := by
  rw [id_def, shiftLeft_ofMap, map0Op.id_boxtimes_id, ← id_def]
@[simp] theorem shiftBoth_id (X : BiindexedSet.{u}) (q m p : ℕ) :
    Word.shiftBoth q (Word.id X m) p = Word.id X (q + m + p) := by
  rw [← shiftRight_shiftLeft, shiftLeft_id, shiftRight_id]
section
variable {X : BiindexedSet.{u}}
/-- Right shift of a generator word `(l, x, r) ▷ p = (l, x, r + p)`. -/
@[simp] theorem shiftRight_ofGen (l : ℕ) (x : X.Carrier) (r p : ℕ) :
    (ofGen l x r).shiftRight p = ofGen l x (r + p) :=
  ext_of_val rfl (fun i hi₁ hi₂ ↦ by
      dsimp only [shiftRight, ofGen, mapShiftRight] at hi₁ hi₂ ⊢
      split_ifs <;> · rw [map0Op.biiMk_id_mul_biiMk_id]; exact map0Op.biiMk_id_congr (by omega))
    (fun _ _ _ ↦ rfl)
/-- Left shift of a generator word `q ◁ (l, x, r) = (q + l, x, r)`. -/
@[simp] theorem shiftLeft_ofGen (q l : ℕ) (x : X.Carrier) (r : ℕ) :
    Word.shiftLeft q (ofGen l x r) = ofGen (q + l) x r :=
  ext_of_val rfl (fun i hi₁ hi₂ ↦ by
      dsimp only [shiftLeft, ofGen, mapShiftLeft] at hi₁ hi₂ ⊢
      split_ifs <;> · rw [map0Op.biiMk_id_mul_biiMk_id]; exact map0Op.biiMk_id_congr (by omega))
    (fun _ _ _ ↦ rfl)
/-- Two-sided shift of a generator word `q ◁ (l, x, r) ▷ p = (q + l, x, r + p)`. -/
@[simp] theorem shiftBoth_ofGen (q l : ℕ) (x : X.Carrier) (r p : ℕ) :
    Word.shiftBoth q (ofGen l x r) p = ofGen (q + l) x (r + p) := by
  rw [← shiftRight_shiftLeft, shiftLeft_ofGen, shiftRight_ofGen]
/-- Recursive word power `w^{\boxtimes a}` in `Word X`. -/
def tensorPow : ℕ → Word X → Word X
  | 0, _ => Word.id X 0
  | a + 1, w =>
    ((tensorPow a w).shiftRight w.src).comp (Word.shiftLeft (tensorPow a w).tgt w) (by simp)
@[simp] theorem tensorPow_zero (w : Word X) : Word.tensorPow 0 w = Word.id X 0 := rfl.trans rfl
@[simp] theorem tensorPow_succ (a : ℕ) (w : Word X) :
    Word.tensorPow (a + 1) w = ((Word.tensorPow a w).shiftRight w.src).comp
      (Word.shiftLeft (Word.tensorPow a w).tgt w) (by simp) := rfl
@[simp] theorem src_tensorPow (a : ℕ) (w : Word X) : (Word.tensorPow a w).src = w.src * a := by
  induction a with | zero => simp | succ a ih => simp [ih, Nat.mul_succ]
@[simp] theorem tgt_tensorPow (a : ℕ) (w : Word X) : (Word.tensorPow a w).tgt = w.tgt * a := by
  induction a with | zero => simp | succ a ih => simp [ih, Nat.mul_succ]
@[simp] theorem length_tensorPow (a : ℕ) (w : Word X) :
    (Word.tensorPow a w).length = w.length * a := by
  induction a with | zero => simp | succ a ih => simp [ih, Nat.mul_succ]
end
end Word

/-! ### Elementary equivalences `M^i_{0, X}`, `M_{0, X}`, and congruence closure `N_{0, X}` -/

/-- First elementary relation `M^1_{0, X} ⊆ (\mathrm{Words}_0(X))^{\btimes 2}` (interchange). -/
def elemRel1 (X : BiindexedSet.{u}) : Set (words0 X).btimesSq.Carrier :=
  {z | ∃ (v v' : Word X), v.length ≤ 1 ∧ v'.length ≤ 1 ∧
    z.1.1 = (v.shiftRight v'.src).comp (Word.shiftLeft v.tgt v') (by simp) ∧
    z.1.2 = (Word.shiftLeft v.src v').comp (v.shiftRight v'.tgt) (by simp)}
/-- Second elementary relation `M^2_{0, X} ⊆ (\mathrm{Words}_0(X))^{\btimes 2}` (first braiding). -/
def elemRel2 (X : BiindexedSet.{u}) : Set (words0 X).btimesSq.Carrier :=
  {z | ∃ (a q p : ℕ) (v : Word X), v.length ≤ 1 ∧
    z.1.1 = Word.shiftBoth q
      ((Word.ofMap (Preoperad.opMk (seMap v.src a))).comp (v.shiftRight a) (by simp)) p ∧
    z.1.2 = Word.shiftBoth q
      ((Word.shiftLeft a v).comp (Word.ofMap (Preoperad.opMk (seMap v.tgt a))) (by simp)) p}
/-- Third elementary relation `M^3_{0, X} ⊆ (\mathrm{Words}_0(X))^{\btimes 2}` (second braiding). -/
def elemRel3 (X : BiindexedSet.{u}) : Set (words0 X).btimesSq.Carrier :=
  {z | ∃ (a q p : ℕ) (v : Word X), v.length ≤ 1 ∧
    z.1.1 = Word.shiftBoth q
      ((Word.ofMap (Preoperad.opMk (seMap a v.src))).comp (Word.shiftLeft a v) (by simp)) p ∧
    z.1.2 = Word.shiftBoth q
      ((v.shiftRight a).comp (Word.ofMap (Preoperad.opMk (seMap a v.tgt))) (by simp)) p}
/-- Fourth elementary relation `M^4_{0, X} ⊆ (\mathrm{Words}_0(X))^{\btimes 2}` (branching). -/
def elemRel4 (X : BiindexedSet.{u}) : Set (words0 X).btimesSq.Carrier :=
  {z | ∃ (a q p : ℕ) (v : Word X), v.length ≤ 1 ∧
    z.1.1 = Word.shiftBoth q
      ((Word.ofMap (Preoperad.opMk (heMap a v.src))).comp (Word.tensorPow a v) (by simp)) p ∧
    z.1.2 = Word.shiftBoth q
      (v.comp (Word.ofMap (Preoperad.opMk (heMap a v.tgt))) (by simp)) p}
/-- Combined elementary relation `M_{0, X} := M^1_{0, X} ∪ M^2_{0, X} ∪ M^3_{0, X} ∪ M^4_{0, X}`. -/
def elemRel (X : BiindexedSet.{u}) : Set (words0 X).btimesSq.Carrier :=
  elemRel1 X ∪ elemRel2 X ∪ elemRel3 X ∪ elemRel4 X
theorem elemRel_def (X : BiindexedSet.{u}) :
    elemRel X = elemRel1 X ∪ elemRel2 X ∪ elemRel3 X ∪ elemRel4 X := rfl
section
variable {X : BiindexedSet.{u}}
/-- Predicate `w \stackrel{1.}{\sim} w'` asserting `(w, w') ∈ M^1_{0, X}`. -/
def WordSim1 (w w' : Word X) : Prop :=
  ∃ (hs : w.src = w'.src) (ht : w.tgt = w'.tgt), words0Pair w w' hs ht ∈ elemRel1 X
/-- Predicate `w \stackrel{2.}{\sim} w'` asserting `(w, w') ∈ M^2_{0, X}`. -/
def WordSim2 (w w' : Word X) : Prop :=
  ∃ (hs : w.src = w'.src) (ht : w.tgt = w'.tgt), words0Pair w w' hs ht ∈ elemRel2 X
/-- Predicate `w \stackrel{3.}{\sim} w'` asserting `(w, w') ∈ M^3_{0, X}`. -/
def WordSim3 (w w' : Word X) : Prop :=
  ∃ (hs : w.src = w'.src) (ht : w.tgt = w'.tgt), words0Pair w w' hs ht ∈ elemRel3 X
/-- Predicate `w \stackrel{4.}{\sim} w'` asserting `(w, w') ∈ M^4_{0, X}`. -/
def WordSim4 (w w' : Word X) : Prop :=
  ∃ (hs : w.src = w'.src) (ht : w.tgt = w'.tgt), words0Pair w w' hs ht ∈ elemRel4 X
/-- Elementary equivalence predicate `w \sim w'` asserting `(w, w') ∈ M_{0, X}`. -/
def WordSim (w w' : Word X) : Prop :=
  ∃ (hs : w.src = w'.src) (ht : w.tgt = w'.tgt), words0Pair w w' hs ht ∈ elemRel X
/-- Explicit witness characterization of `WordSim1`. -/
theorem wordSim1_iff {w w' : Word X} :
    WordSim1 w w' ↔ ∃ (v v' : Word X), v.length ≤ 1 ∧ v'.length ≤ 1 ∧
      w = (v.shiftRight v'.src).comp (Word.shiftLeft v.tgt v') (by simp) ∧
      w' = (Word.shiftLeft v.src v').comp (v.shiftRight v'.tgt) (by simp) :=
  ⟨fun ⟨_, _, v, v', hv, hv', hw, hw'⟩ ↦ ⟨v, v', hv, hv', hw, hw'⟩,
    by rintro ⟨v, v', hv, hv', rfl, rfl⟩; exact ⟨by simp, by simp, v, v', hv, hv', rfl, rfl⟩⟩
/-- Explicit witness characterization of `WordSim2`. -/
theorem wordSim2_iff {w w' : Word X} : WordSim2 w w' ↔ ∃ (a q p : ℕ) (v : Word X), v.length ≤ 1 ∧
      w = Word.shiftBoth q
        ((Word.ofMap (Preoperad.opMk (seMap v.src a))).comp (v.shiftRight a) (by simp)) p ∧
      w' = Word.shiftBoth q
        ((Word.shiftLeft a v).comp (Word.ofMap (Preoperad.opMk (seMap v.tgt a))) (by simp)) p :=
  ⟨fun ⟨_, _, a, q, p, v, hv, hw, hw'⟩ ↦ ⟨a, q, p, v, hv, hw, hw'⟩,
    by rintro ⟨a, q, p, v, hv, rfl, rfl⟩; exact ⟨by simp, by simp, a, q, p, v, hv, rfl, rfl⟩⟩
/-- Explicit witness characterization of `WordSim3`. -/
theorem wordSim3_iff {w w' : Word X} : WordSim3 w w' ↔ ∃ (a q p : ℕ) (v : Word X), v.length ≤ 1 ∧
      w = Word.shiftBoth q
        ((Word.ofMap (Preoperad.opMk (seMap a v.src))).comp (Word.shiftLeft a v) (by simp)) p ∧
      w' = Word.shiftBoth q
        ((v.shiftRight a).comp (Word.ofMap (Preoperad.opMk (seMap a v.tgt))) (by simp)) p :=
  ⟨fun ⟨_, _, a, q, p, v, hv, hw, hw'⟩ ↦ ⟨a, q, p, v, hv, hw, hw'⟩,
    by rintro ⟨a, q, p, v, hv, rfl, rfl⟩; exact ⟨by simp, by simp, a, q, p, v, hv, rfl, rfl⟩⟩
/-- Explicit witness characterization of `WordSim4`. -/
theorem wordSim4_iff {w w' : Word X} : WordSim4 w w' ↔ ∃ (a q p : ℕ) (v : Word X), v.length ≤ 1 ∧
      w = Word.shiftBoth q
        ((Word.ofMap (Preoperad.opMk (heMap a v.src))).comp (Word.tensorPow a v) (by simp)) p ∧
      w' = Word.shiftBoth q
        (v.comp (Word.ofMap (Preoperad.opMk (heMap a v.tgt))) (by simp)) p :=
  ⟨fun ⟨_, _, a, q, p, v, hv, hw, hw'⟩ ↦ ⟨a, q, p, v, hv, hw, hw'⟩,
    by rintro ⟨a, q, p, v, hv, rfl, rfl⟩; exact ⟨by simp, by simp, a, q, p, v, hv, rfl, rfl⟩⟩
/-- Decomposition of `WordSim` into the four elementary equivalence cases. -/
theorem wordSim_iff {w w' : Word X} :
    WordSim w w' ↔ WordSim1 w w' ∨ WordSim2 w w' ∨ WordSim3 w w' ∨ WordSim4 w w' := by
  constructor
  · rintro ⟨hs, ht, ((h | h) | h) | h⟩
    · exact Or.inl ⟨hs, ht, h⟩
    · exact Or.inr (Or.inl ⟨hs, ht, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hs, ht, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hs, ht, h⟩))
  · rintro (⟨hs, ht, h⟩ | ⟨hs, ht, h⟩ | ⟨hs, ht, h⟩ | ⟨hs, ht, h⟩)
    · exact ⟨hs, ht, Or.inl (Or.inl (Or.inl h))⟩
    · exact ⟨hs, ht, Or.inl (Or.inl (Or.inr h))⟩
    · exact ⟨hs, ht, Or.inl (Or.inr h)⟩
    · exact ⟨hs, ht, Or.inr h⟩
@[simp] theorem mem_elemRel_iff (z : (words0 X).btimesSq.Carrier) :
    z ∈ elemRel X ↔ WordSim z.1.1 z.1.2 := ⟨fun hz ↦ ⟨z.2.1, z.2.2, hz⟩, fun ⟨_, _, hz⟩ ↦ hz⟩
theorem words0Pair_mem_elemRel_iff (w w' : Word X)
    (hs : w.src = w'.src) (ht : w.tgt = w'.tgt) :
    words0Pair w w' hs ht ∈ elemRel X ↔ WordSim w w' := mem_elemRel_iff (words0Pair w w' hs ht)
end

namespace WordSim
section
variable {X : BiindexedSet.{u}}
theorem src_eq {w w' : Word X} (h : WordSim w w') : w.src = w'.src := h.1
theorem tgt_eq {w w' : Word X} (h : WordSim w w') : w.tgt = w'.tgt := h.2.1
theorem of_sim1 {w w' : Word X} (h : WordSim1 w w') : WordSim w w' := wordSim_iff.mpr (Or.inl h)
theorem of_sim2 {w w' : Word X} (h : WordSim2 w w') : WordSim w w' :=
  wordSim_iff.mpr (Or.inr (Or.inl h))
theorem of_sim3 {w w' : Word X} (h : WordSim3 w w') : WordSim w w' :=
  wordSim_iff.mpr (Or.inr (Or.inr (Or.inl h)))
theorem of_sim4 {w w' : Word X} (h : WordSim4 w w') : WordSim w w' :=
  wordSim_iff.mpr (Or.inr (Or.inr (Or.inr h)))
end
end WordSim
/-- Contextual single-step relation `M'_{0, X} ⊆ (\mathrm{Words}_0(X))^{\btimes 2}` consisting of
pairs `((u · a) · v, (u · b) · v)` with `(a, b) ∈ M_{0, X}` or `(b, a) ∈ M_{0, X}`. -/
def elemRelPrime (X : BiindexedSet.{u}) : Set (words0 X).btimesSq.Carrier :=
  {z | ∃ (u a b v : Word X) (has : a.src = b.src) (hat : a.tgt = b.tgt)
    (hua : u.tgt = a.src) (hav : a.tgt = v.src),
    (words0Pair a b has hat ∈ elemRel X ∨ words0Pair b a has.symm hat.symm ∈ elemRel X) ∧
    z.1.1 = (u.comp a hua).comp v (by simp [hav]) ∧
    z.1.2 = (u.comp b (hua.trans has)).comp v (by simp [hat.symm.trans hav])}
/-- Binary predicate `WordSimPrime w w'` asserting `(w, w') ∈ M'_{0, X}`. -/
def WordSimPrime {X : BiindexedSet.{u}} (w w' : Word X) : Prop :=
  ∃ (hs : w.src = w'.src) (ht : w.tgt = w'.tgt), words0Pair w w' hs ht ∈ elemRelPrime X
/-- Explicit witness characterization of `WordSimPrime`. -/
theorem wordSimPrime_iff {X : BiindexedSet.{u}} {w w' : Word X} :
    WordSimPrime w w' ↔ ∃ (u a b v : Word X) (has : a.src = b.src) (hat : a.tgt = b.tgt)
      (hua : u.tgt = a.src) (hav : a.tgt = v.src), (WordSim a b ∨ WordSim b a) ∧
      w = (u.comp a hua).comp v (by simp [hav]) ∧
      w' = (u.comp b (hua.trans has)).comp v (by simp [hat.symm.trans hav]) := by
  refine ⟨fun ⟨_, _, u, a, b, v, has, hat, hua, hav, hrel, hw, hw'⟩ ↦ ?_, ?_⟩
  · simp only [words0Pair_mem_elemRel_iff] at hrel
    exact ⟨u, a, b, v, has, hat, hua, hav, hrel, hw, hw'⟩
  · rintro ⟨u, a, b, v, has, hat, hua, hav, hrel, rfl, rfl⟩
    exact ⟨by simp, by simp, u, a, b, v, has, hat, hua, hav,
      by simpa only [words0Pair_mem_elemRel_iff] using hrel, rfl, rfl⟩
/-- Categorical congruence relation `w ≈ w'` (`WordApprox w w'`) on `Word X` generated by
`WordSim`. -/
inductive WordApprox {X : BiindexedSet.{u}} : Word X → Word X → Prop
  | of_sim {w w' : Word X} : WordSim w w' → WordApprox w w'
  | refl (w : Word X) : WordApprox w w
  | symm {w w' : Word X} : WordApprox w w' → WordApprox w' w
  | trans {w₁ w₂ w₃ : Word X} : WordApprox w₁ w₂ → WordApprox w₂ w₃ → WordApprox w₁ w₃
  | comp {u u' v v' : Word X} (hu : WordApprox u u') (hv : WordApprox v v')
      (huv : u.tgt = v.src) (hu'v' : u'.tgt = v'.src) :
      WordApprox (u.comp v huv) (u'.comp v' hu'v')
/-- The congruence subset `N_{0, X} ⊆ (\mathrm{Words}_0(X))^{\btimes 2}` for `WordApprox`. -/
def wordCongruenceSet (X : BiindexedSet.{u}) : Set (words0 X).btimesSq.Carrier :=
  {z | WordApprox z.1.1 z.1.2}
theorem wordCongruenceSet_def (X : BiindexedSet.{u}) :
    wordCongruenceSet X = {z | WordApprox z.1.1 z.1.2} := rfl

namespace WordApprox
section
variable {X : BiindexedSet.{u}}
private lemma src_tgt_eq {w w' : Word X} (h : WordApprox w w') :
    w.src = w'.src ∧ w.tgt = w'.tgt := by
  induction h with
  | of_sim hs => exact ⟨hs.src_eq, hs.tgt_eq⟩
  | refl => exact ⟨rfl, rfl⟩
  | symm _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₁.2.trans ih₂.2⟩
  | comp _ _ _ _ ihu ihv => exact ⟨by simp [ihu.1], by simp [ihv.2]⟩
/-- `WordApprox` preserves source arities. -/
theorem src_eq {w w' : Word X} (h : WordApprox w w') : w.src = w'.src := (src_tgt_eq h).1
/-- `WordApprox` preserves target arities. -/
theorem tgt_eq {w w' : Word X} (h : WordApprox w w') : w.tgt = w'.tgt := (src_tgt_eq h).2
/-- Left whiskering of `WordApprox` by a word `u`. -/
theorem comp_left (u : Word X) {v v' : Word X} (hv : WordApprox v v')
    (huv : u.tgt = v.src) (huv' : u.tgt = v'.src := huv.trans hv.src_eq) :
    WordApprox (u.comp v huv) (u.comp v' huv') := WordApprox.comp (WordApprox.refl u) hv huv huv'
/-- Right whiskering of `WordApprox` by a word `v`. -/
theorem comp_right {u u' : Word X} (hu : WordApprox u u') (v : Word X)
    (huv : u.tgt = v.src) (hu'v : u'.tgt = v.src := hu.tgt_eq.symm.trans huv) :
    WordApprox (u.comp v huv) (u'.comp v hu'v) := WordApprox.comp hu (WordApprox.refl v) huv hu'v
end
/-- `WordApprox` is an equivalence relation on `Word X`. -/
theorem equivalence (X : BiindexedSet.{u}) : Equivalence (@WordApprox X) :=
  ⟨WordApprox.refl, WordApprox.symm, WordApprox.trans⟩
end WordApprox
section
variable {X : BiindexedSet.{u}}
@[simp] theorem mem_wordCongruenceSet_iff (z : (words0 X).btimesSq.Carrier) :
    z ∈ wordCongruenceSet X ↔ WordApprox z.1.1 z.1.2 := Iff.rfl
theorem words0Pair_mem_wordCongruenceSet_iff (w w' : Word X)
    (hs : w.src = w'.src) (ht : w.tgt = w'.tgt) :
    words0Pair w w' hs ht ∈ wordCongruenceSet X ↔ WordApprox w w' := Iff.rfl
theorem wordApprox_iff_mem_wordCongruenceSet (w w' : Word X) :
    WordApprox w w' ↔ ∃ (hs : w.src = w'.src) (ht : w.tgt = w'.tgt),
      words0Pair w w' hs ht ∈ wordCongruenceSet X :=
  ⟨fun h ↦ ⟨h.src_eq, h.tgt_eq, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
private lemma eqvGen_wordSimPrime_src_tgt {w w' : Word X}
    (h : Relation.EqvGen (@WordSimPrime X) w w') : w.src = w'.src ∧ w.tgt = w'.tgt := by
  induction h with
  | rel _ _ hp => exact ⟨hp.1, hp.2.1⟩
  | refl => exact ⟨rfl, rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ _ _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₁.2.trans ih₂.2⟩
private lemma wordSimPrime_whisker_left (p : Word X) {x y : Word X}
    (hxy : WordSimPrime x y) (hp : p.tgt = x.src) :
    WordSimPrime (p.comp x hp) (p.comp y (hp.trans hxy.1)) := by
  obtain ⟨u, a, b, v, has, hat, hua, hav, hrel, rfl, rfl⟩ := wordSimPrime_iff.mp hxy
  have hpu : p.tgt = u.src := by simpa using hp
  have hpub : u.tgt = b.src := hua.trans has
  exact wordSimPrime_iff.mpr ⟨p.comp u hpu, a, b, v, has, hat, by simp [hua], hav, hrel,
    (Word.comp_assoc p (u.comp a hua) v (by simp [hpu]) (by simp [hav])
      (by simp [hav]) hp).symm.trans (Word.comp_congr
        (Word.comp_assoc p u a hpu hua (by simp [hua]) (by simp [hpu])).symm rfl _ _),
    (Word.comp_assoc p (u.comp b hpub) v (by simp [hpu]) (by simp [hat.symm.trans hav])
      (by simp [hat.symm.trans hav]) (hp.trans hxy.1)).symm.trans (Word.comp_congr
        (Word.comp_assoc p u b hpu hpub (by simp [hpub]) (by simp [hpu])).symm rfl _ _)⟩
private lemma wordSimPrime_whisker_right {x y : Word X} (q : Word X)
    (hxy : WordSimPrime x y) (hq : x.tgt = q.src) :
    WordSimPrime (x.comp q hq) (y.comp q (hxy.2.1.symm.trans hq)) := by
  obtain ⟨u, a, b, v, has, hat, hua, hav, hrel, rfl, rfl⟩ := wordSimPrime_iff.mp hxy
  have hvq : v.tgt = q.src := by simpa using hq
  exact wordSimPrime_iff.mpr ⟨u, a, b, v.comp q hvq, has, hat, hua, by simp [hav], hrel,
    Word.comp_assoc (u.comp a hua) v q (by simp [hav]) hvq _ _,
    Word.comp_assoc (u.comp b (hua.trans has)) v q (by simp [hat.symm.trans hav]) hvq _ _⟩
private lemma eqvGen_wordSimPrime_whisker_left (p : Word X) {x y : Word X}
    (h : Relation.EqvGen (@WordSimPrime X) x y) (hp : p.tgt = x.src) :
    Relation.EqvGen (@WordSimPrime X) (p.comp x hp)
      (p.comp y (hp.trans (eqvGen_wordSimPrime_src_tgt h).1)) := by
  induction h with
  | rel _ _ hxy => exact Relation.EqvGen.rel _ _ (wordSimPrime_whisker_left p hxy hp)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ h' ih =>
    exact Relation.EqvGen.symm _ _ (ih (hp.trans (eqvGen_wordSimPrime_src_tgt h').1.symm))
  | trans _ _ _ h₁ _ ih₁ ih₂ =>
    exact Relation.EqvGen.trans _ _ _ (ih₁ hp) (ih₂ (hp.trans (eqvGen_wordSimPrime_src_tgt h₁).1))
private lemma eqvGen_wordSimPrime_whisker_right {x y : Word X} (q : Word X)
    (h : Relation.EqvGen (@WordSimPrime X) x y) (hq : x.tgt = q.src) :
    Relation.EqvGen (@WordSimPrime X) (x.comp q hq)
      (y.comp q ((eqvGen_wordSimPrime_src_tgt h).2.symm.trans hq)) := by
  induction h with
  | rel _ _ hxy => exact Relation.EqvGen.rel _ _ (wordSimPrime_whisker_right q hxy hq)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ h' ih =>
    exact Relation.EqvGen.symm _ _ (ih ((eqvGen_wordSimPrime_src_tgt h').2.trans hq))
  | trans _ _ _ h₁ _ ih₁ ih₂ =>
    exact Relation.EqvGen.trans _ _ _ (ih₁ hq)
      (ih₂ ((eqvGen_wordSimPrime_src_tgt h₁).2.symm.trans hq))
/-- Characterization of `WordApprox` (`N_{0, X}`) as `Relation.EqvGen WordSimPrime`. -/
theorem wordApprox_iff_eqvGen_elemRelPrime (w w' : Word X) :
    WordApprox w w' ↔ Relation.EqvGen (@WordSimPrime X) w w' := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | of_sim hs =>
      rename_i a b
      exact Relation.EqvGen.rel _ _ (wordSimPrime_iff.mpr ⟨Word.id X a.src, a, b, Word.id X a.tgt,
        hs.src_eq, hs.tgt_eq, by simp, by simp, Or.inl hs, by simp, by simp⟩)
    | refl u => exact Relation.EqvGen.refl u
    | symm _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
    | comp _ _ huv _ ihu ihv =>
      exact Relation.EqvGen.trans _ _ _ (eqvGen_wordSimPrime_whisker_right _ ihu huv)
        (eqvGen_wordSimPrime_whisker_left _ ihv
          ((eqvGen_wordSimPrime_src_tgt ihu).2.symm.trans huv))
  · induction h with
    | rel _ _ hp =>
      obtain ⟨u, a, b, v, has, hat, hua, hav, hrel, rfl, rfl⟩ := wordSimPrime_iff.mp hp
      have hab : WordApprox a b :=
        hrel.elim WordApprox.of_sim fun hba ↦ (WordApprox.of_sim hba).symm
      exact WordApprox.comp_right (WordApprox.comp_left u hab hua (hua.trans has)) v
        (by simp [hav]) (by simp [hat.symm.trans hav])
    | refl u => exact WordApprox.refl u
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ### Stability under shifts and the word-level interchange law -/

/-- Stability of `WordSim1` under two-sided arity shifts `d ◁ · ▷ b`. -/
theorem WordSim1.shiftBoth {w w' : Word X} (h : WordSim1 w w') (d b : ℕ) :
    WordSim1 (Word.shiftBoth d w b) (Word.shiftBoth d w' b) := by
  obtain ⟨v, v', hv, hv', rfl, rfl⟩ := wordSim1_iff.mp h
  refine wordSim1_iff.mpr ⟨Word.shiftLeft d v, v'.shiftRight b, by simp [hv], by simp [hv'], ?_, ?_⟩
  · rw [← Word.shiftBoth_comp d _ _ b (by simp) (by simp)]
    refine Word.comp_congr ?_ ?_ _ _
    · rw [Word.src_shiftRight, ← Word.shiftRight_shiftLeft, Word.shiftLeft_shiftRight,
        ← Word.shiftRight_shiftLeft, Word.shiftRight_shiftRight]
    · rw [← Word.shiftRight_shiftLeft d _ b, Word.shiftLeft_shiftLeft, ← Word.tgt_shiftLeft d v,
        Word.shiftRight_shiftLeft, Word.shiftLeft_shiftRight]
  · rw [← Word.shiftBoth_comp d _ _ b (by simp) (by simp)]
    refine Word.comp_congr ?_ ?_ _ _
    · rw [← Word.shiftRight_shiftLeft d _ b, Word.shiftLeft_shiftLeft, ← Word.src_shiftLeft d v,
        Word.shiftRight_shiftLeft, Word.shiftLeft_shiftRight]
    · rw [Word.tgt_shiftRight, ← Word.shiftRight_shiftLeft, Word.shiftLeft_shiftRight,
        ← Word.shiftRight_shiftLeft, Word.shiftRight_shiftRight]
/-- Stability of `WordSim2` under two-sided arity shifts `d ◁ · ▷ b`. -/
theorem WordSim2.shiftBoth {w w' : Word X} (h : WordSim2 w w') (d b : ℕ) :
    WordSim2 (Word.shiftBoth d w b) (Word.shiftBoth d w' b) := by
  obtain ⟨a, q, p, v, hv, rfl, rfl⟩ := wordSim2_iff.mp h
  exact wordSim2_iff.mpr ⟨a, d + q, p + b, v, hv,
    Word.shiftBoth_shiftBoth d q _ p b, Word.shiftBoth_shiftBoth d q _ p b⟩
/-- Stability of `WordSim3` under two-sided arity shifts `d ◁ · ▷ b`. -/
theorem WordSim3.shiftBoth {w w' : Word X} (h : WordSim3 w w') (d b : ℕ) :
    WordSim3 (Word.shiftBoth d w b) (Word.shiftBoth d w' b) := by
  obtain ⟨a, q, p, v, hv, rfl, rfl⟩ := wordSim3_iff.mp h
  exact wordSim3_iff.mpr ⟨a, d + q, p + b, v, hv,
    Word.shiftBoth_shiftBoth d q _ p b, Word.shiftBoth_shiftBoth d q _ p b⟩
/-- Stability of `WordSim4` under two-sided arity shifts `d ◁ · ▷ b`. -/
theorem WordSim4.shiftBoth {w w' : Word X} (h : WordSim4 w w') (d b : ℕ) :
    WordSim4 (Word.shiftBoth d w b) (Word.shiftBoth d w' b) := by
  obtain ⟨a, q, p, v, hv, rfl, rfl⟩ := wordSim4_iff.mp h
  exact wordSim4_iff.mpr ⟨a, d + q, p + b, v, hv,
    Word.shiftBoth_shiftBoth d q _ p b, Word.shiftBoth_shiftBoth d q _ p b⟩
/-- Elementary equivalence `w \sim w'` is preserved under two-sided arity shifts. -/
theorem WordSim.shiftBoth {w w' : Word X} (h : WordSim w w') (d b : ℕ) :
    WordSim (Word.shiftBoth d w b) (Word.shiftBoth d w' b) := by
  rcases wordSim_iff.mp h with h1 | h2 | h3 | h4
  · exact WordSim.of_sim1 (h1.shiftBoth d b)
  · exact WordSim.of_sim2 (h2.shiftBoth d b)
  · exact WordSim.of_sim3 (h3.shiftBoth d b)
  · exact WordSim.of_sim4 (h4.shiftBoth d b)
/-- Elementary equivalence `w \sim w'` is preserved under left arity shifts `d ◁ ·`. -/
theorem WordSim.shiftLeft {w w' : Word X} (h : WordSim w w') (d : ℕ) :
    WordSim (Word.shiftLeft d w) (Word.shiftLeft d w') := by
  simpa only [Word.shiftBoth_zero_right] using h.shiftBoth d 0
/-- Elementary equivalence `w \sim w'` is preserved under right arity shifts `· ▷ b`. -/
theorem WordSim.shiftRight {w w' : Word X} (h : WordSim w w') (b : ℕ) :
    WordSim (w.shiftRight b) (w'.shiftRight b) := by
  simpa only [Word.shiftBoth_zero_left] using h.shiftBoth 0 b
/-- Contextual single-step relation `WordSimPrime` is preserved under two-sided arity shifts. -/
theorem WordSimPrime.shiftBoth {w w' : Word X} (h : WordSimPrime w w') (d b : ℕ) :
    WordSimPrime (Word.shiftBoth d w b) (Word.shiftBoth d w' b) := by
  obtain ⟨u, a, z, v, has, hat, hua, hav, hrel, rfl, rfl⟩ := wordSimPrime_iff.mp h
  have hrel' := hrel.elim (fun h1 ↦ Or.inl (h1.shiftBoth d b)) (fun h2 ↦ Or.inr (h2.shiftBoth d b))
  have huz : u.tgt = z.src := hua.trans has; have hzv : z.tgt = v.src := hat.symm.trans hav
  exact wordSimPrime_iff.mpr ⟨Word.shiftBoth d u b, Word.shiftBoth d a b, Word.shiftBoth d z b,
    Word.shiftBoth d v b, by simp [has], by simp [hat], by simp [hua], by simp [hav], hrel',
    (Word.shiftBoth_comp d (u.comp a hua) v b (by simp [hav]) (by simp [hav])).symm.trans
      (Word.comp_congr (Word.shiftBoth_comp d u a b hua (by simp [hua])).symm rfl _ _),
    (Word.shiftBoth_comp d (u.comp z huz) v b (by simp [hzv]) (by simp [hzv])).symm.trans
      (Word.comp_congr (Word.shiftBoth_comp d u z b huz (by simp [huz])).symm rfl _ _)⟩
end

namespace WordApprox
section
variable {X : BiindexedSet.{u}}
/-- Word congruence `w ≈ w'` is preserved under two-sided arity shifts. -/
theorem shiftBoth {w w' : Word X} (h : WordApprox w w') (d b : ℕ) :
    WordApprox (Word.shiftBoth d w b) (Word.shiftBoth d w' b) := by
  induction h with
  | of_sim hs => exact WordApprox.of_sim (hs.shiftBoth d b)
  | refl _ => exact WordApprox.refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp _ _ huv hu'v' ihu ihv =>
    rw [← Word.shiftBoth_comp d _ _ b huv (by simp [huv]),
      ← Word.shiftBoth_comp d _ _ b hu'v' (by simp [hu'v'])]
    exact WordApprox.comp ihu ihv (by simp [huv]) (by simp [hu'v'])
/-- Word congruence `w ≈ w'` is preserved under left arity shifts `d ◁ w ≈ d ◁ w'`. -/
theorem shiftLeft {w w' : Word X} (h : WordApprox w w') (d : ℕ) :
    WordApprox (Word.shiftLeft d w) (Word.shiftLeft d w') := by
  simpa only [Word.shiftBoth_zero_right] using h.shiftBoth d 0
/-- Word congruence `w ≈ w'` is preserved under right arity shifts `w ▷ b ≈ w' ▷ b`. -/
theorem shiftRight {w w' : Word X} (h : WordApprox w w') (b : ℕ) :
    WordApprox (w.shiftRight b) (w'.shiftRight b) := by
  simpa only [Word.shiftBoth_zero_left] using h.shiftBoth 0 b
/-- Well-definedness of the horizontal product formula on `WordApprox` classes. -/
theorem boxtimes_word {u u' v v' : Word X} (hu : WordApprox u u') (hv : WordApprox v v') :
    WordApprox ((u.shiftRight v.src).comp (Word.shiftLeft u.tgt v) (by simp))
      ((u'.shiftRight v'.src).comp (Word.shiftLeft u'.tgt v') (by simp)) :=
  WordApprox.comp (hv.src_eq ▸ hu.shiftRight v.src) (hu.tgt_eq ▸ hv.shiftLeft u.tgt)
    (by simp) (by simp)
end
end WordApprox
section
variable {X : BiindexedSet.{u}}
private lemma word_interchange_approx_of_le_one {w w' : Word X}
    (hw : w.length ≤ 1) (hw' : w'.length ≤ 1) :
    WordApprox ((w.shiftRight w'.src).comp (Word.shiftLeft w.tgt w') (by simp))
      ((Word.shiftLeft w.src w').comp (w.shiftRight w'.tgt) (by simp)) :=
  WordApprox.of_sim (WordSim.of_sim1 (wordSim1_iff.mpr ⟨w, w', hw, hw', rfl, rfl⟩))
private lemma word_interchange_approx_of_right_le_one (w : Word X)
    {w' : Word X} (hw' : w'.length ≤ 1) :
    WordApprox ((w.shiftRight w'.src).comp (Word.shiftLeft w.tgt w') (by simp))
      ((Word.shiftLeft w.src w').comp (w.shiftRight w'.tgt) (by simp)) := by
  refine Word.comp_length_one_induction (fun v hv ↦ word_interchange_approx_of_le_one hv hw')
    (fun u v huv hv ih ↦ ?_) w
  have eq1 := (Word.comp_congr (Word.shiftRight_comp u v w'.src huv (by simp [huv])).symm
      (congrArg (fun k ↦ Word.shiftLeft k w') (Word.tgt_comp u v huv)) (by simp) (by simp)).trans
      (Word.comp_assoc (u.shiftRight w'.src) (v.shiftRight w'.src) (Word.shiftLeft v.tgt w')
        (by simp [huv]) (by simp) (by simp) (by simp [huv]))
  have step1 := WordApprox.comp_left (u.shiftRight w'.src)
    (word_interchange_approx_of_le_one (Nat.le_of_eq hv) hw') (by simp [huv]) (by simp [huv])
  have eq2 := (Word.comp_congr rfl (Word.comp_congr (congrArg (fun k ↦ Word.shiftLeft k w')
      huv.symm) rfl (by simp) (by simp [huv])) (by simp [huv]) (by simp)).trans
      (Word.comp_assoc (u.shiftRight w'.src) (Word.shiftLeft u.tgt w') (v.shiftRight w'.tgt)
        (by simp) (by simp [huv]) (by simp [huv]) (by simp)).symm
  have step2 := WordApprox.comp_right ih (v.shiftRight w'.tgt) (by simp [huv]) (by simp [huv])
  have eq3 := (Word.comp_assoc (Word.shiftLeft u.src w') (u.shiftRight w'.tgt) (v.shiftRight w'.tgt)
      (by simp) (by simp [huv]) (by simp [huv]) (by simp)).trans
      (Word.comp_congr (congrArg (fun k ↦ Word.shiftLeft k w') (Word.src_comp u v huv).symm)
        (Word.shiftRight_comp u v w'.tgt huv (by simp [huv])) (by simp) (by simp))
  rw [eq1, ← eq3]; exact step1.trans (eq2 ▸ step2)
/-- General word-level interchange law: for any two words `w, w' : Word X`,
`(w ▷ s(w')) · (t(w) ◁ w') ≈ (s(w) ◁ w') · (w ▷ t(w'))`. -/
theorem word_interchange_approx (w w' : Word X) :
    WordApprox ((w.shiftRight w'.src).comp (Word.shiftLeft w.tgt w') (by simp))
      ((Word.shiftLeft w.src w').comp (w.shiftRight w'.tgt) (by simp)) := by
  refine Word.comp_length_one_induction
    (fun v' hv' ↦ word_interchange_approx_of_right_le_one w hv') (fun u' v' hu'v' hv' ih ↦ ?_) w'
  have eq1 := (Word.comp_congr (congrArg w.shiftRight (Word.src_comp u' v' hu'v'))
      (Word.shiftLeft_comp w.tgt u' v' hu'v' (by simp [hu'v'])).symm (by simp) (by simp)).trans
      (Word.comp_assoc (w.shiftRight u'.src) (Word.shiftLeft w.tgt u') (Word.shiftLeft w.tgt v')
        (by simp) (by simp [hu'v']) (by simp [hu'v']) (by simp)).symm
  have step1 := WordApprox.comp_right ih (Word.shiftLeft w.tgt v')
    (by simp [hu'v']) (by simp [hu'v'])
  have eq2 := (Word.comp_assoc (Word.shiftLeft w.src u') (w.shiftRight u'.tgt)
      (Word.shiftLeft w.tgt v') (by simp) (by simp [hu'v']) (by simp [hu'v'])
        (by simp [hu'v'])).trans
      (Word.comp_congr rfl (Word.comp_congr (congrArg w.shiftRight hu'v') rfl
        (by simp [hu'v']) (by simp)) (by simp [hu'v']) (by simp [hu'v']))
  have step2 := WordApprox.comp_left (Word.shiftLeft w.src u')
    (word_interchange_approx_of_right_le_one w (Nat.le_of_eq hv'))
    (by simp [hu'v']) (by simp [hu'v'])
  have eq3 := (Word.comp_assoc (Word.shiftLeft w.src u') (Word.shiftLeft w.src v')
      (w.shiftRight v'.tgt) (by simp [hu'v']) (by simp) (by simp) (by simp [hu'v'])).symm.trans
      (Word.comp_congr (Word.shiftLeft_comp w.src u' v' hu'v' (by simp [hu'v']))
        (congrArg w.shiftRight (Word.tgt_comp u' v' hu'v').symm) (by simp) (by simp))
  rw [eq1, ← eq3]; exact (eq2 ▸ step1).trans step2
end

end Papers.arxiv_2305_01854
