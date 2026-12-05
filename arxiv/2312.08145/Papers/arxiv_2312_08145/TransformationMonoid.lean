module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Cossu, "Some applications of a new
   approach to factorization", arXiv:2312.08145, https://arxiv.org/abs/2312.08145. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.Premonoid
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.GroupTheory.Perm.Support
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi


/-!
# Idempotent Factorizations in Right-Fixed-Point Premonoids

Formalizes Section 4 ("Idempotent factorizations in r.fix-premonoids") of Laura Cossu,
*Some applications of a new approach to factorization*, `arXiv:2312.08145`, under standard Lean
axioms:
- Definition 4.1 (`def:rfix`): the right-fixed-point set `rfixSet`, the premonoid
  `rfixPremonoid H`, its preorder characterization, and characterization of its units.
- Section 4.1 (`subsect:howie`): the `rfix`-premonoid of the full transformation monoid
  `Function.End X` on a finite set `X`, including Equation (1), Lemma 4.2 (`fix-preorder`),
  Remark 4.3 (`rem: rfix-height`), the singular submonoid `singularSubmonoid X`, Equation (2) for
  heights in the singular subpremonoid, Proposition 4.4 (`prop: quarks`), Proposition 4.5
  (`pro: idempotent irreducibles`), Corollary 4.6 (`cor: Howie`), and Theorem 4.7
  (`thm: a refinement of Howie`).
- Permutations subpremonoid (`permSubmonoid X`): Equation (3) for heights of non-identity
  permutations, Proposition 4.8 (`prop: transpositions`), and Theorem 4.9
  (`thm: transpositions`).
-/

public section

namespace Papers.arxiv_2312_08145

open Semigroup

/-- Decidable `Fintype` instance on fixed points of an endofunction of a finite type. -/
local instance instFintypeFixedPoints {X : Type*} [Fintype X] [DecidableEq X] (f : X → X) :
    Fintype (Function.fixedPoints f) :=
  Subtype.fintype (fun x => f x = x)

/-- Decidable `Fintype` instance on fixed points of an element of `Function.End X`. -/
local instance instFintypeFixedPointsEnd {X : Type*} [Fintype X] [DecidableEq X]
    (f : Function.End X) : Fintype (Function.fixedPoints f) :=
  @Subtype.fintype X (· ∈ Function.fixedPoints f)
    (fun x => inferInstanceAs (Decidable (f x = x))) _

/-! ### 1. Definition 4.1: Right-Fixed-Point Set and Premonoid -/

/-- The right-fixed-point set `rfix_H(a) := {x ∈ H | a * x = x}` of an element `a` in a monoid `H`
(Definition 4.1). -/
@[expose] def rfixSet {H : Type*} [Monoid H] (a : H) : Set H :=
  {x : H | a * x = x}

/-- Definitional unfolding of `rfixSet`. -/
lemma rfixSet_def {H : Type*} [Monoid H] (a : H) : rfixSet a = {x : H | a * x = x} := rfl

/-- Membership characterization for `rfixSet`. -/
@[simp]
theorem mem_rfixSet_iff {H : Type*} [Monoid H] {a x : H} : x ∈ rfixSet a ↔ a * x = x := Iff.rfl

/-- The `rfix`-premonoid `H_{rfix}` of a monoid `H` (Definition 4.1). -/
@[expose] def rfixPremonoid (H : Type*) [Monoid H] : Premonoid H := Premonoid.rfix H

/-- Definitional unfolding of `rfixPremonoid`. -/
lemma rfixPremonoid_def (H : Type*) [Monoid H] : rfixPremonoid H = Premonoid.rfix H := rfl

/-- Preorder characterization in `rfixPremonoid H`: `b ≤ c ↔ rfix_H(c) ⊆ rfix_H(b)`
(Definition 4.1). -/
@[simp]
theorem rfixPremonoid_le_iff {H : Type*} [Monoid H] {b c : H} :
    (rfixPremonoid H).le b c ↔ rfixSet c ⊆ rfixSet b := Iff.rfl

/-- The unique unit of `rfixPremonoid H` is `1` (Definition 4.1). -/
theorem rfixPremonoid_isUnit_iff {H : Type*} [Monoid H] {u : H} :
    (rfixPremonoid H).IsUnit u ↔ u = 1 :=
  Premonoid.rfix_isUnit_iff

/-- In any submonoid `K ≤ H`, the unique unit of the induced `rfix_H`-subpremonoid is `1`
(Definition 4.1). -/
theorem subpremonoid_rfix_isUnit_iff {H : Type*} [Monoid H] (K : Submonoid H) {u : K} :
    ((rfixPremonoid H).subpremonoid K).IsUnit u ↔ u = 1 := by
  rw [Premonoid.subpremonoid_isUnit_iff, rfixPremonoid_isUnit_iff, Subtype.ext_iff,
    OneMemClass.coe_one]

/-! ### 2. Section 4.1: Full Transformation Monoid and Singular Submonoid -/

/-- Equation (1): in the full transformation monoid `Function.End X`, `h ∈ rfix_H(f)` if and
only if the image of `h` is contained in `fix(f)`. -/
theorem mem_rfixSet_end_iff {X : Type*} (f h : Function.End X) :
    h ∈ rfixSet f ↔ Set.range h ⊆ Function.fixedPoints f := by
  refine ⟨fun hf => ?_, fun hsub => funext fun x => hsub ⟨x, rfl⟩⟩
  rintro _ ⟨x, rfl⟩; exact congr_fun hf x

/-- **Lemma 4.2 (`fix-preorder`)**: in the `rfix`-premonoid of `Function.End X`, `f ≤ g` if and
only if `fix(g) ⊆ fix(f)`. -/
theorem rfixPremonoid_end_le_iff {X : Type*} (f g : Function.End X) :
    (rfixPremonoid (Function.End X)).le f g ↔ Function.fixedPoints g ⊆ Function.fixedPoints f := by
  classical
  rw [rfixPremonoid_le_iff]; constructor
  · intro hsub x hxg
    let h : Function.End X := fun y => if y ∈ Function.fixedPoints g then y else x
    have hh_mem : h ∈ rfixSet g := by
      rw [mem_rfixSet_end_iff]; rintro _ ⟨y, rfl⟩; dsimp only [h]
      split_ifs with hy; exacts [hy, hxg]
    have hh_f := (mem_rfixSet_end_iff f h).mp (hsub hh_mem) ⟨x, rfl⟩
    dsimp only [h] at hh_f; rwa [ite_eq_left_iff.mpr (fun hnot => absurd hxg hnot)] at hh_f
  · intro hfix h hh; rw [mem_rfixSet_end_iff] at hh ⊢; exact hh.trans hfix

/-- Strict order characterization in `rfixPremonoid (Function.End X)`. -/
theorem rfixPremonoid_end_lt_iff {X : Type*} (f g : Function.End X) :
    (rfixPremonoid (Function.End X)).lt f g ↔ Function.fixedPoints g ⊂ Function.fixedPoints f := by
  rw [Premonoid.lt_iff, rfixPremonoid_end_le_iff, rfixPremonoid_end_le_iff, Set.ssubset_def]

/-- **Remark 4.3 (`rem: rfix-height`, part 1)**: for a finite set `X`, the `rfix`-premonoid of
`Function.End X` is strongly Artinian. -/
theorem rfixPremonoid_end_isStronglyArtinian (X : Type*) [Finite X] :
    (rfixPremonoid (Function.End X)).IsStronglyArtinian := by
  classical
  cases nonempty_fintype X
  exact @Premonoid.IsStronglyArtinian.of_finite (Function.End X) _
    (@Finite.of_fintype (Function.End X) Pi.instFintype) _

private lemma chain_length_add_card_fixedPoints_le {X : Type*} [Fintype X] [DecidableEq X] :
    ∀ (l : List (Function.End X)) (h : Function.End X),
      l.head? = some h →
      (∀ y ∈ l, ¬ (rfixPremonoid (Function.End X)).IsUnit y) →
      l.IsChain (fun a b => (rfixPremonoid (Function.End X)).lt b a) →
      l.length + (Function.fixedPoints h).toFinset.card ≤ Fintype.card X
  | [], _, hhead, _, _ => by simp at hhead
  | [y], h, hhead, hnu, _ => by
    obtain rfl := Option.some.inj hhead
    have hy1 : y ≠ 1 := (rfixPremonoid_isUnit_iff.not).mp (hnu y List.mem_cons_self)
    have hlt : (Function.fixedPoints y).toFinset.card < Fintype.card X := by
      rw [← Finset.card_univ]
      exact Finset.card_lt_card ⟨Finset.subset_univ _, fun huniv => hy1 <| funext fun x =>
        Set.mem_toFinset.mp (huniv (Finset.mem_univ x))⟩
    simp only [List.length_singleton]; omega
  | y :: z :: zs, h, hhead, hnu, hchain => by
    obtain rfl := Option.some.inj hhead
    rw [List.isChain_cons_cons] at hchain
    have hssub := (rfixPremonoid_end_lt_iff z y).mp hchain.1
    have hfin_ssub : (Function.fixedPoints y).toFinset ⊂ (Function.fixedPoints z).toFinset :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Set.toFinset_mono hssub.1, fun heq => hssub.2 fun x hx =>
        Set.mem_toFinset.mp (heq ▸ Set.mem_toFinset.mpr hx)⟩
    have hcard_lt := Finset.card_lt_card hfin_ssub
    have ih := chain_length_add_card_fixedPoints_le (z :: zs) z rfl
      (fun w hw => hnu w (List.mem_cons_of_mem y hw)) hchain.2
    simp only [List.length_cons] at ih ⊢; omega

/-- **Remark 4.3 (`rem: rfix-height`, part 2, `ℕ∞` form)**: for any transformation
`h : Function.End X`, its height in `rfixPremonoid (Function.End X)` is at most
`|X| - |fix(h)|`. -/
theorem rfixPremonoid_end_height_le {X : Type*} [Fintype X] [DecidableEq X] (h : Function.End X) :
    (rfixPremonoid (Function.End X)).height h ≤
      ((Fintype.card X - (Function.fixedPoints h).toFinset.card : ℕ) : ℕ∞) := by
  apply sSup_le; rintro _ ⟨l, hhead, hnu, hchain, rfl⟩
  have hle := chain_length_add_card_fixedPoints_le l h hhead hnu hchain
  exact_mod_cast (by omega : l.length ≤ Fintype.card X - (Function.fixedPoints h).toFinset.card)

/-- **Remark 4.3 (`rem: rfix-height`, part 2)**: for any transformation
`h : Function.End X`, `((rfixPremonoid (Function.End X)).height h).toNat ≤ |X| - |fix(h)|`. -/
theorem rfixPremonoid_end_height_toNat_le {X : Type*} [Fintype X] [DecidableEq X]
    (h : Function.End X) :
    ((rfixPremonoid (Function.End X)).height h).toNat ≤
      Fintype.card X - (Function.fixedPoints h).toFinset.card := by
  have hle := rfixPremonoid_end_height_le h
  have hne := ne_of_lt (rfixPremonoid_end_isStronglyArtinian X h)
  lift (rfixPremonoid (Function.End X)).height h to ℕ using hne with m; exact_mod_cast hle

/-- The singular submonoid `H^♯` of `Function.End X` on a finite type `X`, consisting of all
non-bijective maps on `X` together with the identity `1` (Section 4.1). -/
def singularSubmonoid (X : Type*) [Finite X] : Submonoid (Function.End X) where
  carrier := {f : Function.End X | ¬ Function.Bijective f ∨ f = 1}
  one_mem' := Or.inr rfl
  mul_mem' {f g} hf hg := by
    rcases hf with hf | rfl
    · rcases hg with hg | rfl
      · exact Or.inl fun hfg => hf (Finite.surjective_iff_bijective.mp hfg.2.of_comp)
      · left; simpa using hf
    · simpa using hg

/-- Membership characterization for `singularSubmonoid X`. -/
@[simp] theorem mem_singularSubmonoid_iff {X : Type*} [Finite X] {f : Function.End X} :
    f ∈ singularSubmonoid X ↔ ¬ Function.Bijective f ∨ f = 1 := Iff.rfl

/-- Any non-identity element of `singularSubmonoid X` is non-bijective. -/
theorem not_bijective_of_mem_singularSubmonoid {X : Type*} [Finite X]
    {f : Function.End X} (hf : f ∈ singularSubmonoid X) (hf1 : f ≠ 1) :
    ¬ Function.Bijective f := (mem_singularSubmonoid_iff.mp hf).resolve_right hf1

/-- The singular subpremonoid of `rfixPremonoid (Function.End X)` is strongly Artinian
(Section 4.1). -/
theorem rfixPremonoid_singularSubmonoid_isStronglyArtinian (X : Type*) [Finite X] :
    ((rfixPremonoid (Function.End X)).subpremonoid (singularSubmonoid X)).IsStronglyArtinian :=
  (rfixPremonoid_end_isStronglyArtinian X).subpremonoid (singularSubmonoid X)

private lemma card_fixedPoints_one (X : Type*) [Fintype X] [DecidableEq X] :
    (Function.fixedPoints (1 : Function.End X)).toFinset.card = Fintype.card X := by
  rw [← Finset.card_univ]; congr 1; ext x
  exact ⟨fun _ => Finset.mem_univ x, fun _ => Set.mem_toFinset.mpr rfl⟩

private lemma card_fixedPoints_perm_one (X : Type*) [Fintype X] [DecidableEq X] :
    (Function.fixedPoints (1 : Equiv.Perm X)).toFinset.card = Fintype.card X := by
  rw [← Finset.card_univ]; congr 1; ext x
  exact ⟨fun _ => Finset.mem_univ x, fun _ => Set.mem_toFinset.mpr rfl⟩

private lemma card_sdiff_univ {X : Type*} [Fintype X] [DecidableEq X] (S : Finset X) :
    (Finset.univ \ S).card = Fintype.card X - S.card := by simp [Finset.card_sdiff]

private lemma eq_one_of_card_fixedPoints_eq {X : Type*} [Fintype X] [DecidableEq X]
    {f : Function.End X} (h : (Function.fixedPoints f).toFinset.card = Fintype.card X) :
    f = 1 := by
  have huniv : (Function.fixedPoints f).toFinset = Finset.univ := Finset.eq_univ_of_card _ h
  exact funext fun x => Set.mem_toFinset.mp (huniv ▸ Finset.mem_univ x)

private lemma fixedPoints_ssubset_of_subset_card_lt {X : Type*} [Fintype X] [DecidableEq X]
    {f g : Function.End X} (hsub : Function.fixedPoints f ⊆ Function.fixedPoints g)
    (hlt : (Function.fixedPoints f).toFinset.card < (Function.fixedPoints g).toFinset.card) :
    Function.fixedPoints f ⊂ Function.fixedPoints g := by
  refine ⟨hsub, fun hcontra => ?_⟩
  have hle := Finset.card_le_card (Set.toFinset_mono hcontra); omega

private lemma exists_singular_step_fixedPoints {X : Type*} [Fintype X] [DecidableEq X]
    {f : Function.End X}
    (hcard : (Function.fixedPoints f).toFinset.card + 2 ≤ Fintype.card X) :
    ∃ f' : Function.End X, ¬ Function.Bijective f' ∧
      (Function.fixedPoints f').toFinset.card = (Function.fixedPoints f).toFinset.card + 1 ∧
      Function.fixedPoints f ⊂ Function.fixedPoints f' := by
  have hScard : 1 < (Finset.univ \ (Function.fixedPoints f).toFinset).card := by
    rw [card_sdiff_univ]; omega
  rcases Finset.one_lt_card.mp hScard with ⟨x₁, hx₁S, x₂, hx₂S, hxne⟩
  have hx₁F : f x₁ ≠ x₁ := Set.mem_toFinset.not.mp (Finset.mem_sdiff.mp hx₁S).2
  have hx₂F : f x₂ ≠ x₂ := Set.mem_toFinset.not.mp (Finset.mem_sdiff.mp hx₂S).2
  let upd : X → Function.End X := fun x₀ x => if x = x₀ then x₀ else f x
  have hupd_fix : ∀ x₀ : X,
      (Function.fixedPoints (upd x₀)).toFinset = insert x₀ (Function.fixedPoints f).toFinset := by
    intro x₀; ext x; rw [Set.mem_toFinset, Finset.mem_insert, Set.mem_toFinset]
    change upd x₀ x = x ↔ x = x₀ ∨ f x = x
    rcases eq_or_ne x x₀ with hxx₀ | hxx₀ <;> simp [upd, hxx₀]
  have hupd_step : ∀ x₀ : X, ¬ Function.Bijective (upd x₀) → f x₀ ≠ x₀ →
      ¬ Function.Bijective (upd x₀) ∧
        (Function.fixedPoints (upd x₀)).toFinset.card =
          (Function.fixedPoints f).toFinset.card + 1 ∧
        Function.fixedPoints f ⊂ Function.fixedPoints (upd x₀) := by
    intro x₀ hnb₀ hx₀
    have hcard' : (Function.fixedPoints (upd x₀)).toFinset.card =
        (Function.fixedPoints f).toFinset.card + 1 := by
      rw [hupd_fix x₀, Finset.card_insert_of_notMem (Set.mem_toFinset.not.mpr hx₀)]
    refine ⟨hnb₀, hcard', fixedPoints_ssubset_of_subset_card_lt (fun x hx => Set.mem_toFinset.mp
      (hupd_fix x₀ ▸ Finset.mem_insert_of_mem (Set.mem_toFinset.mpr hx))) (by omega)⟩
  by_cases hb₁ : Function.Bijective (upd x₁)
  · refine ⟨upd x₂, hupd_step x₂ (fun hb₂ => ?_) hx₂F⟩
    have hnot_img : ∀ x₀ : X, Function.Bijective (upd x₀) → f x₀ ≠ x₀ →
        x₀ ∉ Finset.univ.image f := by
      intro x₀ hb₀ hx₀ himg; rcases Finset.mem_image.mp himg with ⟨y, _, hy⟩
      rcases eq_or_ne y x₀ with rfl | hyx₀
      · exact hx₀ hy
      · exact hyx₀ (hb₀.1 (by simp [upd, hyx₀, hy]))
    have hx₁_nimg := hnot_img x₁ hb₁ hx₁F
    have hx₂_nimg := hnot_img x₂ hb₂ hx₂F
    have himg_sub : Finset.univ.image f ⊆ Finset.univ \ ({x₁, x₂} : Finset X) := by
      intro y hy; rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨Finset.mem_univ y, by rintro (rfl | rfl) <;> contradiction⟩
    have hcard_le : (Finset.univ.image f).card ≤ Fintype.card X - 2 := by
      have := Finset.card_le_card himg_sub; rwa [card_sdiff_univ, Finset.card_pair hxne] at this
    have huniv_sub : Finset.univ \ ({x₁} : Finset X) ⊆ Finset.univ.image f := by
      intro y hy; have hyx₁ : y ≠ x₁ := by simpa using hy
      rcases hb₁.2 y with ⟨z, hz⟩; rcases eq_or_ne z x₁ with rfl | hzx₁
      · simp [upd] at hz; exact absurd hz.symm hyx₁
      · simp only [upd, hzx₁, ↓reduceIte] at hz
        exact Finset.mem_image.mpr ⟨z, Finset.mem_univ z, hz⟩
    have hcard_ge : Fintype.card X - 1 ≤ (Finset.univ.image f).card := by
      have := Finset.card_le_card huniv_sub; rwa [card_sdiff_univ, Finset.card_singleton] at this
    omega
  · exact ⟨upd x₁, hupd_step x₁ hb₁ hx₁F⟩

private lemma exists_singular_chain_of_gap {X : Type*} [Fintype X] [DecidableEq X] :
    ∀ (k : ℕ) (h : singularSubmonoid X),
      (h : Function.End X) ≠ 1 →
      Fintype.card X - (Function.fixedPoints (h : Function.End X)).toFinset.card = k →
      ∃ l : List (singularSubmonoid X),
        l.head? = some h ∧
        (∀ y ∈ l,
          ¬ ((rfixPremonoid (Function.End X)).subpremonoid (singularSubmonoid X)).IsUnit y) ∧
        l.IsChain (fun a b =>
          ((rfixPremonoid (Function.End X)).subpremonoid (singularSubmonoid X)).lt b a) ∧
        l.length = k
  | 0, h, hh1, hgap => by
    exfalso; have hle := (Function.fixedPoints (h : Function.End X)).toFinset.card_le_univ
    exact hh1 (eq_one_of_card_fixedPoints_eq (by omega))
  | 1, h, hh1, _ => by
    refine ⟨[h], rfl, fun y hy => ?_, List.isChain_singleton h, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; subst hy
    rw [subpremonoid_rfix_isUnit_iff, Subtype.ext_iff, OneMemClass.coe_one]; exact hh1
  | k + 2, h, hh1, hgap => by
    have hle := (Function.fixedPoints (h : Function.End X)).toFinset.card_le_univ
    have hstep_in : (Function.fixedPoints (h : Function.End X)).toFinset.card + 2 ≤
        Fintype.card X := by
      omega
    rcases exists_singular_step_fixedPoints hstep_in with ⟨f', hnb', hcard', hssub⟩
    let h' : singularSubmonoid X := ⟨f', Or.inl hnb'⟩
    have hh'1 : (h' : Function.End X) ≠ 1 := fun h1 => by
      have h1' : f' = 1 := h1; rw [h1', card_fixedPoints_one] at hcard'; omega
    have hgap' : Fintype.card X - (Function.fixedPoints (h' : Function.End X)).toFinset.card =
        k + 1 := by
      change Fintype.card X - (Function.fixedPoints f').toFinset.card = k + 1; omega
    rcases exists_singular_chain_of_gap (k + 1) h' hh'1 hgap' with
      ⟨l', hl'head, hl'nu, hl'chain, hl'len⟩
    have hlt : ((rfixPremonoid (Function.End X)).subpremonoid (singularSubmonoid X)).lt h' h := by
      rw [Premonoid.subpremonoid_lt_iff, rfixPremonoid_end_lt_iff]; exact hssub
    refine ⟨h :: l', rfl, ?_, hl'chain.cons fun z hz => by rw [hl'head] at hz; cases hz; exact hlt,
      by simp [hl'len]⟩
    intro y hy; simp only [List.mem_cons] at hy
    rcases hy with rfl | hyl'
    · rw [subpremonoid_rfix_isUnit_iff, Subtype.ext_iff, OneMemClass.coe_one]; exact hh1
    · exact hl'nu y hyl'

/-- **Equation (2)**: for every non-identity `h` in `singularSubmonoid X`, the height of `h` in
the singular subpremonoid of `rfixPremonoid (Function.End X)` equals `|X| - |fix(h)|`. -/
theorem singularSubmonoid_height_eq {X : Type*} [Fintype X] [DecidableEq X]
    {h : singularSubmonoid X} (hh : h ≠ 1) :
    ((rfixPremonoid (Function.End X)).subpremonoid (singularSubmonoid X)).height h =
      ((Fintype.card X - (Function.fixedPoints (h : Function.End X)).toFinset.card : ℕ) : ℕ∞) := by
  apply le_antisymm
  · exact le_trans
      ((rfixPremonoid (Function.End X)).height_subpremonoid_le (singularSubmonoid X) h)
      (rfixPremonoid_end_height_le (h : Function.End X))
  · have hh1 : (h : Function.End X) ≠ 1 := fun h1 => hh (Subtype.ext h1)
    rcases exists_singular_chain_of_gap
        (Fintype.card X - (Function.fixedPoints (h : Function.End X)).toFinset.card)
        h hh1 rfl with ⟨l, hhead, hnu, hchain, hlen⟩
    rw [← hlen]; exact le_sSup ⟨l, hhead, hnu, hchain, rfl⟩

/-- **Equation (2) (`.toNat` form)**: for every non-identity `h` in `singularSubmonoid X`,
its natural-number height in `singularSubmonoid X` equals `|X| - |fix(h)|`. -/
theorem singularSubmonoid_height_toNat_eq {X : Type*} [Fintype X] [DecidableEq X]
    {h : singularSubmonoid X} (hh : h ≠ 1) :
    (((rfixPremonoid (Function.End X)).subpremonoid (singularSubmonoid X)).height h).toNat =
      Fintype.card X - (Function.fixedPoints (h : Function.End X)).toFinset.card := by
  rw [singularSubmonoid_height_eq hh, ENat.toNat_natCast]

/-- A transformation `τ : Function.End X` is a **quasi-identity** if `|fix(τ)| = |X| - 1`
(Section 4.1). -/
@[expose] def IsQuasiIdentity {X : Type*} [Fintype X] [DecidableEq X]
    (τ : Function.End X) : Prop :=
  (Function.fixedPoints τ).toFinset.card + 1 = Fintype.card X

/-- Definitional unfolding of `IsQuasiIdentity`. -/
lemma isQuasiIdentity_def {X : Type*} [Fintype X] [DecidableEq X] (τ : Function.End X) :
    IsQuasiIdentity τ = ((Function.fixedPoints τ).toFinset.card + 1 = Fintype.card X) :=
  rfl

/-- Characterization of `IsQuasiIdentity`. -/
@[simp]
theorem isQuasiIdentity_iff {X : Type*} [Fintype X] [DecidableEq X] {τ : Function.End X} :
    IsQuasiIdentity τ ↔ (Function.fixedPoints τ).toFinset.card + 1 = Fintype.card X :=
  Iff.rfl

/-- Every quasi-identity is distinct from `1`. -/
theorem IsQuasiIdentity.ne_one {X : Type*} [Fintype X] [DecidableEq X]
    {τ : Function.End X} (hτ : IsQuasiIdentity τ) : τ ≠ 1 := by
  intro h1; rw [isQuasiIdentity_iff, h1, card_fixedPoints_one] at hτ; omega

private lemma exists_unique_nonfixed_of_isQuasiIdentity {X : Type*} [Fintype X] [DecidableEq X]
    {τ : Function.End X} (hτ : IsQuasiIdentity τ) :
    ∃ x₀ : X, τ x₀ ≠ x₀ ∧ ∀ y : X, y ≠ x₀ → τ y = y := by
  have hScard : (Finset.univ \ (Function.fixedPoints τ).toFinset).card = 1 := by
    rw [card_sdiff_univ]; rw [isQuasiIdentity_iff] at hτ; omega
  rcases Finset.card_eq_one.mp hScard with ⟨x₀, hx₀⟩
  have hx₀_mem : x₀ ∈ Finset.univ \ (Function.fixedPoints τ).toFinset := by
    rw [hx₀]; exact Finset.mem_singleton_self x₀
  refine ⟨x₀, Set.mem_toFinset.not.mp (Finset.mem_sdiff.mp hx₀_mem).2, fun y hy => ?_⟩
  by_contra hny
  have hy_mem : y ∈ Finset.univ \ (Function.fixedPoints τ).toFinset :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, Set.mem_toFinset.not.mpr hny⟩
  rw [hx₀, Finset.mem_singleton] at hy_mem; exact hy hy_mem

/-- Every quasi-identity is non-bijective (Section 4.1). -/
theorem IsQuasiIdentity.not_bijective {X : Type*} [Fintype X] [DecidableEq X]
    {τ : Function.End X} (hτ : IsQuasiIdentity τ) : ¬ Function.Bijective τ := by
  intro hbij
  rcases exists_unique_nonfixed_of_isQuasiIdentity hτ with ⟨x₀, hx₀, hfix⟩
  exact hx₀ (hbij.1 (hfix (τ x₀) hx₀))

/-- Every quasi-identity belongs to `singularSubmonoid X`. -/
theorem IsQuasiIdentity.mem_singularSubmonoid {X : Type*} [Fintype X] [DecidableEq X]
    {τ : Function.End X} (hτ : IsQuasiIdentity τ) : τ ∈ singularSubmonoid X :=
  Or.inl hτ.not_bijective

/-- Every quasi-identity is idempotent: `τ * τ = τ` (Section 4.1). -/
theorem IsQuasiIdentity.idempotent {X : Type*} [Fintype X] [DecidableEq X]
    {τ : Function.End X} (hτ : IsQuasiIdentity τ) : τ * τ = τ := by
  rcases exists_unique_nonfixed_of_isQuasiIdentity hτ with ⟨x₀, hx₀, hfix⟩
  refine funext fun x => ?_
  change τ (τ x) = τ x
  rcases eq_or_ne x x₀ with rfl | hxx₀
  · exact hfix (τ x) hx₀
  · rw [hfix x hxx₀, hfix x hxx₀]

/-- **Proposition 4.4 (`prop: quarks`)**: an element `α` of `singularSubmonoid X` is an
`rfix_H`-quark if and only if `α` is a quasi-identity. -/
theorem isQuark_singularSubmonoid_iff {X : Type*} [Fintype X] [DecidableEq X]
    (α : singularSubmonoid X) :
    ((rfixPremonoid (Function.End X)).subpremonoid (singularSubmonoid X)).IsQuark α ↔
      IsQuasiIdentity (α : Function.End X) := by
  rw [← Premonoid.height_eq_one_iff]
  constructor
  · intro h1
    have hα : α ≠ 1 := fun hα1 =>
      zero_ne_one (by rwa [hα1, Premonoid.height_eq_zero_of_isUnit (Premonoid.isUnit_one _)] at h1)
    rw [singularSubmonoid_height_eq hα] at h1
    have hnat : Fintype.card X - (Function.fixedPoints (α : Function.End X)).toFinset.card = 1 := by
      exact_mod_cast h1
    have hle := (Function.fixedPoints (α : Function.End X)).toFinset.card_le_univ
    rw [isQuasiIdentity_iff]; omega
  · intro hq
    have hα : α ≠ 1 := fun hα1 => hq.ne_one (congr_arg Subtype.val hα1)
    rw [singularSubmonoid_height_eq hα]; rw [isQuasiIdentity_iff] at hq
    exact_mod_cast (by omega :
      Fintype.card X - (Function.fixedPoints (α : Function.End X)).toFinset.card = 1)

/-! ### 3. Permutations Subpremonoid -/

/-- The canonical embedding of a permutation `σ : Equiv.Perm X` into `Function.End X`. -/
@[expose] def permToEnd {X : Type*} (σ : Equiv.Perm X) : Function.End X := ⇑σ

/-- Pointwise evaluation of `permToEnd`. -/
@[simp] theorem permToEnd_apply {X : Type*} (σ : Equiv.Perm X) (x : X) :
    permToEnd σ x = σ x := rfl

/-- `permToEnd` sends `1` to `1`. -/
@[simp] theorem permToEnd_one (X : Type*) : permToEnd (1 : Equiv.Perm X) = 1 := rfl

/-- `permToEnd` preserves multiplication (functional composition). -/
@[simp] theorem permToEnd_mul {X : Type*} (σ τ : Equiv.Perm X) :
    permToEnd (σ * τ) = permToEnd σ * permToEnd τ := rfl

/-- `permToEnd` is injective. -/
theorem permToEnd_injective (X : Type*) : Function.Injective (@permToEnd X) :=
  fun _ _ h => Equiv.ext fun x => congr_fun h x

/-- The permutation submonoid `H^×` of `Function.End X`, consisting of all bijective maps on `X`
(Section 4.1). -/
@[expose] def permSubmonoid (X : Type*) : Submonoid (Function.End X) where
  carrier := {f : Function.End X | Function.Bijective f}
  one_mem' := Function.bijective_id
  mul_mem' hf hg := hf.comp hg

/-- Membership characterization for `permSubmonoid X`. -/
@[simp] theorem mem_permSubmonoid_iff {X : Type*} {f : Function.End X} :
    f ∈ permSubmonoid X ↔ Function.Bijective f := Iff.rfl

/-- Canonical embedding of `Equiv.Perm X` into `permSubmonoid X`. -/
@[expose] def permToSubmonoid {X : Type*} (σ : Equiv.Perm X) : permSubmonoid X :=
  ⟨permToEnd σ, σ.bijective⟩

/-- `permToSubmonoid` is injective. -/
theorem permToSubmonoid_injective (X : Type*) : Function.Injective (@permToSubmonoid X) :=
  fun _ _ h => permToEnd_injective X (congr_arg Subtype.val h)

/-- `permToSubmonoid` sends `1` to `1`. -/
@[simp] theorem permToSubmonoid_one (X : Type*) : permToSubmonoid (1 : Equiv.Perm X) = 1 := rfl

/-- `permToSubmonoid` preserves multiplication. -/
@[simp] theorem permToSubmonoid_mul {X : Type*} (σ τ : Equiv.Perm X) :
    permToSubmonoid (σ * τ) = permToSubmonoid σ * permToSubmonoid τ := rfl

/-- Every element of `permSubmonoid X` arises from a unique permutation in `Equiv.Perm X`. -/
noncomputable def permMulEquivPermSubmonoid (X : Type*) : Equiv.Perm X ≃* permSubmonoid X where
  toFun := permToSubmonoid
  invFun f := Equiv.ofBijective (f : Function.End X) f.2
  left_inv _ := Equiv.ext fun _ => rfl
  right_inv _ := Subtype.ext (funext fun _ => rfl)
  map_mul' := permToSubmonoid_mul

/-- The permutations subpremonoid of `rfixPremonoid (Function.End X)` is strongly Artinian
(Section 4.1). -/
theorem rfixPremonoid_permSubmonoid_isStronglyArtinian (X : Type*) [Finite X] :
    ((rfixPremonoid (Function.End X)).subpremonoid (permSubmonoid X)).IsStronglyArtinian :=
  (rfixPremonoid_end_isStronglyArtinian X).subpremonoid (permSubmonoid X)

/-- Any non-identity permutation on a finite set `X` has at most `|X| - 2` fixed points
(Section 4.1). -/
theorem perm_card_fixedPoints_add_two_le {X : Type*} [Fintype X] [DecidableEq X]
    {σ : Equiv.Perm X} (hσ : σ ≠ 1) :
    (Function.fixedPoints σ).toFinset.card + 2 ≤ Fintype.card X := by
  have hle := (Function.fixedPoints σ).toFinset.card_le_univ
  have hne_n : (Function.fixedPoints σ).toFinset.card ≠ Fintype.card X := fun heq =>
    hσ (Equiv.ext fun x => congr_fun (eq_one_of_card_fixedPoints_eq (f := permToEnd σ) heq) x)
  have hne_n1 : (Function.fixedPoints σ).toFinset.card + 1 ≠ Fintype.card X := by
    intro heq
    have hfix : (Function.fixedPoints (permToEnd σ)).toFinset =
        (Function.fixedPoints σ).toFinset := by
      ext x; rw [Set.mem_toFinset, Set.mem_toFinset]; rfl
    have hq : IsQuasiIdentity (permToEnd σ) := by rw [isQuasiIdentity_iff, hfix]; exact heq
    rcases exists_unique_nonfixed_of_isQuasiIdentity hq with ⟨x₀, hx₀, hfix'⟩
    exact hx₀ (by_contra fun hne => hne (σ.injective (hfix' (σ x₀) hne)))
  omega

/-- A permutation `σ : Equiv.Perm X` is a transposition (`Equiv.Perm.IsSwap`) if and only if
`|fix(σ)| + 2 = |X|` (Section 4.1). -/
theorem perm_isSwap_iff_card_fixedPoints {X : Type*} [Fintype X] [DecidableEq X]
    (σ : Equiv.Perm X) :
    σ.IsSwap ↔ (Function.fixedPoints σ).toFinset.card + 2 = Fintype.card X := by
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    have hF : (Function.fixedPoints (Equiv.swap x y)).toFinset =
        Finset.univ \ ({x, y} : Finset X) := by
      ext z; rw [Set.mem_toFinset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      change Equiv.swap x y z = z ↔ z ∈ Finset.univ ∧ ¬ (z = x ∨ z = y)
      rcases eq_or_ne z x with rfl | hzx
      · simp [Equiv.swap_apply_left, Ne.symm hxy]
      · rcases eq_or_ne z y with rfl | hzy
        · simp [Equiv.swap_apply_right, hxy]
        · simp [Equiv.swap_apply_of_ne_of_ne hzx hzy, hzx, hzy]
    have hsub := ({x, y} : Finset X).card_le_univ
    rw [Finset.card_pair hxy] at hsub
    rw [hF, card_sdiff_univ, Finset.card_pair hxy]; omega
  · intro hcard
    have hScard : (Finset.univ \ (Function.fixedPoints σ).toFinset).card = 2 := by
      rw [card_sdiff_univ]; omega
    rcases Finset.card_eq_two.mp hScard with ⟨x, y, hxy, hS⟩
    have hx_nfix : σ x ≠ x := Set.mem_toFinset.not.mp (Finset.mem_sdiff.mp
      (hS ▸ Finset.mem_insert_self x {y})).2
    have hy_nfix : σ y ≠ y := Set.mem_toFinset.not.mp (Finset.mem_sdiff.mp
      (hS ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).2
    have hfix_other : ∀ z : X, z ≠ x → z ≠ y → σ z = z := by
      intro z hzx hzy; by_contra hnz
      have hz_mem : z ∈ Finset.univ \ (Function.fixedPoints σ).toFinset :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, Set.mem_toFinset.not.mpr hnz⟩
      rw [hS, Finset.mem_insert, Finset.mem_singleton] at hz_mem
      rcases hz_mem with rfl | rfl <;> contradiction
    have hσx : σ x = y := by_contra fun hne => hx_nfix (σ.injective (hfix_other (σ x) hx_nfix hne))
    have hσy : σ y = x := by_contra fun hne => hy_nfix (σ.injective (hfix_other (σ y) hne hy_nfix))
    refine ⟨x, y, hxy, Equiv.ext fun z => ?_⟩
    rcases eq_or_ne z x with rfl | hzx
    · simp [hσx, Equiv.swap_apply_left]
    · rcases eq_or_ne z y with rfl | hzy
      · simp [hσy, Equiv.swap_apply_right]
      · simp [hfix_other z hzx hzy, Equiv.swap_apply_of_ne_of_ne hzx hzy]

private lemma perm_swap_step {X : Type*} [Fintype X] [DecidableEq X]
    {σ : Equiv.Perm X} (hσ : (Function.fixedPoints σ).toFinset.card + 3 ≤ Fintype.card X) :
    ∃ (β γ : Equiv.Perm X),
      β.IsSwap ∧
      σ = β * γ ∧
      γ ≠ 1 ∧
      (Function.fixedPoints σ).toFinset.card + 1 ≤ (Function.fixedPoints γ).toFinset.card ∧
      Function.fixedPoints (permToEnd σ) ⊂ Function.fixedPoints (permToEnd β) ∧
      Function.fixedPoints (permToEnd σ) ⊂ Function.fixedPoints (permToEnd γ) ∧
      (∃ δ : Equiv.Perm X,
        δ ≠ 1 ∧
        (Function.fixedPoints δ).toFinset.card = (Function.fixedPoints σ).toFinset.card + 1 ∧
        Function.fixedPoints (permToEnd σ) ⊂ Function.fixedPoints (permToEnd δ)) := by
  have hScard : 0 < (Finset.univ \ (Function.fixedPoints σ).toFinset).card := by
    rw [card_sdiff_univ]; omega
  rcases Finset.card_pos.mp hScard with ⟨j, hjS⟩
  have hjF : j ∉ (Function.fixedPoints σ).toFinset := (Finset.mem_sdiff.mp hjS).2
  have hj_nfix : σ j ≠ j := Set.mem_toFinset.not.mp hjF
  let β : Equiv.Perm X := Equiv.swap j (σ j)
  let γ : Equiv.Perm X := β * σ
  have hβ_swap : β.IsSwap := ⟨j, σ j, hj_nfix.symm, rfl⟩
  have hσ_eq : σ = β * γ := by simp [γ, β, ← mul_assoc]
  have hγ_ne1 : γ ≠ 1 := fun h1 => by
    have hσβ : σ = β := by simpa [← hσ_eq] using congr_arg (β * ·) h1
    have := (perm_isSwap_iff_card_fixedPoints σ).mp (hσβ ▸ hβ_swap); omega
  have hγj : γ j = j := by simp [γ, β]
  have hfix_sub_γ : Function.fixedPoints (permToEnd σ) ⊆ Function.fixedPoints (permToEnd γ) := by
    intro x hx; have hfx : σ x = x := hx
    have hxj : x ≠ j := fun h => hj_nfix (h ▸ hfx)
    have hxσj : x ≠ σ j := fun h => hj_nfix (σ.injective (h ▸ hfx))
    change β (σ x) = x; rw [hfx]; exact Equiv.swap_apply_of_ne_of_ne hxj hxσj
  have hγ_card_ge : (Function.fixedPoints σ).toFinset.card + 1 ≤
      (Function.fixedPoints γ).toFinset.card := by
    have hsub_fin : insert j (Function.fixedPoints σ).toFinset ⊆
        (Function.fixedPoints γ).toFinset := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxF
      · exact Set.mem_toFinset.mpr hγj
      · exact Set.mem_toFinset.mpr (hfix_sub_γ (Set.mem_toFinset.mp hxF))
    calc (Function.fixedPoints σ).toFinset.card + 1 =
          (insert j (Function.fixedPoints σ).toFinset).card :=
        (Finset.card_insert_of_notMem hjF).symm
      _ ≤ (Function.fixedPoints γ).toFinset.card := Finset.card_le_card hsub_fin
  have hγ_fix_sub := fixedPoints_ssubset_of_subset_card_lt hfix_sub_γ (by
    change (Function.fixedPoints σ).toFinset.card < (Function.fixedPoints γ).toFinset.card; omega)
  have hβc := (perm_isSwap_iff_card_fixedPoints β).mp hβ_swap
  have hβ_fix_sub : Function.fixedPoints (permToEnd σ) ⊂ Function.fixedPoints (permToEnd β) := by
    refine fixedPoints_ssubset_of_subset_card_lt (fun x hx => ?_) (by
      change (Function.fixedPoints σ).toFinset.card < (Function.fixedPoints β).toFinset.card; omega)
    have hfx : σ x = x := hx
    have hxj : x ≠ j := fun h => hj_nfix (h ▸ hfx)
    have hxσj : x ≠ σ j := fun h => hj_nfix (σ.injective (h ▸ hfx))
    change β x = x; exact Equiv.swap_apply_of_ne_of_ne hxj hxσj
  refine ⟨β, γ, hβ_swap, hσ_eq, hγ_ne1, hγ_card_ge, hβ_fix_sub, hγ_fix_sub, ?_⟩
  by_cases h2cyc : σ (σ j) = j
  · have hγ_fix2 : (Function.fixedPoints γ).toFinset =
        insert j (insert (σ j) (Function.fixedPoints σ).toFinset) := by
      ext x; rw [Set.mem_toFinset, Finset.mem_insert, Finset.mem_insert, Set.mem_toFinset]
      change β (σ x) = x ↔ x = j ∨ x = σ j ∨ σ x = x
      rcases eq_or_ne x j with rfl | hxj
      · simp [β, Equiv.swap_apply_right]
      · rcases eq_or_ne x (σ j) with rfl | hxσj
        · simp [β, h2cyc, Equiv.swap_apply_left, hxj]
        · by_cases hxF : σ x = x
          · simp [β, hxF, Equiv.swap_apply_of_ne_of_ne hxj hxσj]
          · have hσxj : σ x ≠ j := fun h => hxσj (σ.injective (h.trans h2cyc.symm))
            have hσxσj : σ x ≠ σ j := fun h => hxj (σ.injective h)
            simp [β, Equiv.swap_apply_of_ne_of_ne hσxj hσxσj, hxj, hxσj, hxF]
    have hσjF : σ j ∉ (Function.fixedPoints σ).toFinset :=
      Set.mem_toFinset.not.mpr fun h => hj_nfix (σ.injective h)
    have hj_not_ins : j ∉ insert (σ j) (Function.fixedPoints σ).toFinset := by
      rw [Finset.mem_insert]; push Not; exact ⟨hj_nfix.symm, hjF⟩
    have hγ_card2 : (Function.fixedPoints γ).toFinset.card =
        (Function.fixedPoints σ).toFinset.card + 2 := by
      rw [hγ_fix2, Finset.card_insert_of_notMem hj_not_ins, Finset.card_insert_of_notMem hσjF]
    have hγ_card_bound := perm_card_fixedPoints_add_two_le hγ_ne1
    have hγ_scard : 0 < (Finset.univ \ (Function.fixedPoints γ).toFinset).card := by
      rw [card_sdiff_univ]; omega
    rcases Finset.card_pos.mp hγ_scard with ⟨a, haS⟩
    have haγF : a ∉ (Function.fixedPoints γ).toFinset := (Finset.mem_sdiff.mp haS).2
    have ha_nfix : γ a ≠ a := Set.mem_toFinset.not.mp haγF
    have haj : a ≠ j := fun h => haγF (by rw [h, hγ_fix2]; exact Finset.mem_insert_self j _)
    let δ : Equiv.Perm X := Equiv.swap j a * γ
    have hδ_fix : (Function.fixedPoints δ).toFinset =
        insert (σ j) (Function.fixedPoints σ).toFinset := by
      ext x; rw [Set.mem_toFinset, Finset.mem_insert, Set.mem_toFinset]
      change Equiv.swap j a (γ x) = x ↔ x = σ j ∨ σ x = x
      by_cases hxj : x = j
      · subst hxj; rw [hγj, Equiv.swap_apply_left]
        refine ⟨fun h => absurd h haj, fun h => h.elim (fun h1 => absurd h1 hj_nfix.symm)
          (fun h2 => absurd h2 hj_nfix)⟩
      · have hγx_ne_j : γ x ≠ j := fun h => hxj (γ.injective (h.trans hγj.symm))
        by_cases hxa : x = a
        · subst hxa; rw [Equiv.swap_apply_of_ne_of_ne hγx_ne_j ha_nfix]
          refine ⟨fun h => absurd h ha_nfix, fun h => ?_⟩
          exfalso; apply haγF; rw [hγ_fix2, Finset.mem_insert, Finset.mem_insert, Set.mem_toFinset]
          exact Or.inr h
        · by_cases hγxa : γ x = a
          · rw [hγxa, Equiv.swap_apply_right]
            refine ⟨fun h => absurd h (Ne.symm hxj), fun h => ?_⟩
            have hγx : γ x = x := Set.mem_toFinset.mp (by
              rw [hγ_fix2, Finset.mem_insert, Finset.mem_insert, Set.mem_toFinset]
              exact Or.inr h)
            rw [hγx] at hγxa; exact absurd hγxa hxa
          · rw [Equiv.swap_apply_of_ne_of_ne hγx_ne_j hγxa]
            have hmem_iff : x ∈ (Function.fixedPoints γ).toFinset ↔ x = σ j ∨ σ x = x := by
              rw [hγ_fix2, Finset.mem_insert, Finset.mem_insert, Set.mem_toFinset]
              exact ⟨fun h => h.resolve_left hxj, fun h => Or.inr h⟩
            rw [← hmem_iff, Set.mem_toFinset]; rfl
    have hδ_card : (Function.fixedPoints δ).toFinset.card =
        (Function.fixedPoints σ).toFinset.card + 1 := by
      rw [hδ_fix, Finset.card_insert_of_notMem hσjF]
    have hδ_ne1 : δ ≠ 1 := fun hδ1 => by
      rw [hδ1, card_fixedPoints_perm_one] at hδ_card; omega
    have hδ_sub : Function.fixedPoints (permToEnd σ) ⊂ Function.fixedPoints (permToEnd δ) :=
      fixedPoints_ssubset_of_subset_card_lt (fun x hx => Set.mem_toFinset.mp
        (hδ_fix ▸ Finset.mem_insert_of_mem (Set.mem_toFinset.mpr hx)))
        (by change (Function.fixedPoints σ).toFinset.card <
          (Function.fixedPoints δ).toFinset.card; omega)
    exact ⟨δ, hδ_ne1, hδ_card, hδ_sub⟩
  · have hγ_fix1 : (Function.fixedPoints γ).toFinset =
        insert j (Function.fixedPoints σ).toFinset := by
      ext x; rw [Set.mem_toFinset, Finset.mem_insert, Set.mem_toFinset]
      change β (σ x) = x ↔ x = j ∨ σ x = x
      by_cases hxj : x = j
      · subst hxj; simp [β, Equiv.swap_apply_right]
      · by_cases hxF : σ x = x
        · have hx_ne_σj : x ≠ σ j := fun h => hxj (σ.injective (hxF.trans h))
          simp [β, hxF, Equiv.swap_apply_of_ne_of_ne hxj hx_ne_σj]
        · have hσx_ne_σj : σ x ≠ σ j := fun h => hxj (σ.injective h)
          by_cases hσxj : σ x = j
          · rw [hσxj, Equiv.swap_apply_left]
            refine ⟨fun h => absurd ((congr_arg σ h).trans hσxj) h2cyc, fun h =>
              h.elim (fun h1 => absurd h1 hxj) (fun h2 => absurd h2.symm hxj)⟩
          · simp [β, Equiv.swap_apply_of_ne_of_ne hσxj hσx_ne_σj, hxj, hxF]
    have hγ_card1 : (Function.fixedPoints γ).toFinset.card =
        (Function.fixedPoints σ).toFinset.card + 1 := by
      rw [hγ_fix1, Finset.card_insert_of_notMem hjF]
    exact ⟨γ, hγ_ne1, hγ_card1, hγ_fix_sub⟩

private lemma perm_chain_length_add_card_fixedPoints_le {X : Type*} [Fintype X] [DecidableEq X] :
    ∀ (l : List (permSubmonoid X)) (h : permSubmonoid X),
      l.head? = some h →
      (∀ y ∈ l,
        ¬ ((rfixPremonoid (Function.End X)).subpremonoid (permSubmonoid X)).IsUnit y) →
      l.IsChain (fun a b =>
        ((rfixPremonoid (Function.End X)).subpremonoid (permSubmonoid X)).lt b a) →
      l.length + (Function.fixedPoints (h : Function.End X)).toFinset.card + 1 ≤ Fintype.card X
  | [], _, hhead, _, _ => by simp at hhead
  | [y], h, hhead, hnu, _ => by
    obtain rfl := Option.some.inj hhead
    have hy1 : y ≠ 1 := (subpremonoid_rfix_isUnit_iff _).not.mp (hnu y List.mem_cons_self)
    let σ : Equiv.Perm X := Equiv.ofBijective (y : Function.End X) y.2
    have hσ1 : σ ≠ 1 := fun h1 => hy1 (Subtype.ext (funext fun x => DFunLike.congr_fun h1 x))
    have hcard := perm_card_fixedPoints_add_two_le hσ1
    have hfix_eq : (Function.fixedPoints σ).toFinset =
        (Function.fixedPoints (y : Function.End X)).toFinset := by
      ext x; rw [Set.mem_toFinset, Set.mem_toFinset]; rfl
    rw [hfix_eq] at hcard; simp only [List.length_singleton]; omega
  | y :: z :: zs, h, hhead, hnu, hchain => by
    obtain rfl := Option.some.inj hhead
    rw [List.isChain_cons_cons] at hchain
    have hssub : Function.fixedPoints (y : Function.End X) ⊂
        Function.fixedPoints (z : Function.End X) := by
      rw [Premonoid.subpremonoid_lt_iff, rfixPremonoid_end_lt_iff] at hchain; exact hchain.1
    have hfin_ssub : (Function.fixedPoints (y : Function.End X)).toFinset ⊂
        (Function.fixedPoints (z : Function.End X)).toFinset :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Set.toFinset_mono hssub.1, fun heq => hssub.2 fun x hx =>
        Set.mem_toFinset.mp (heq ▸ Set.mem_toFinset.mpr hx)⟩
    have hcard_lt := Finset.card_lt_card hfin_ssub
    have ih := perm_chain_length_add_card_fixedPoints_le (z :: zs) z rfl
      (fun w hw => hnu w (List.mem_cons_of_mem y hw)) hchain.2
    simp only [List.length_cons] at ih ⊢; omega

private lemma exists_perm_chain_of_gap {X : Type*} [Fintype X] [DecidableEq X] :
    ∀ (k : ℕ) (σ : Equiv.Perm X),
      σ ≠ 1 →
      Fintype.card X - 1 - (Function.fixedPoints σ).toFinset.card = k →
      ∃ l : List (permSubmonoid X),
        l.head? = some (permToSubmonoid σ) ∧
        (∀ y ∈ l,
          ¬ ((rfixPremonoid (Function.End X)).subpremonoid (permSubmonoid X)).IsUnit y) ∧
        l.IsChain (fun a b =>
          ((rfixPremonoid (Function.End X)).subpremonoid (permSubmonoid X)).lt b a) ∧
        l.length = k
  | 0, σ, hσ1, hgap => by exfalso; have := perm_card_fixedPoints_add_two_le hσ1; omega
  | 1, σ, hσ1, _ => by
    refine ⟨[permToSubmonoid σ], rfl, fun y hy => ?_, List.isChain_singleton _, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; subst hy
    rw [subpremonoid_rfix_isUnit_iff, Subtype.ext_iff]
    exact fun h1 => hσ1 (Equiv.ext fun x => congr_fun h1 x)
  | k + 2, σ, hσ1, hgap => by
    have hcard2 := perm_card_fixedPoints_add_two_le hσ1
    rcases perm_swap_step (σ := σ) (by omega) with
      ⟨_, _, _, _, _, _, _, _, δ, hδ1, hδcard, hδsub⟩
    rcases exists_perm_chain_of_gap (k + 1) δ hδ1 (by omega) with
      ⟨l', hl'head, hl'nu, hl'chain, hl'len⟩
    have hlt : ((rfixPremonoid (Function.End X)).subpremonoid (permSubmonoid X)).lt
        (permToSubmonoid δ) (permToSubmonoid σ) := by
      rw [Premonoid.subpremonoid_lt_iff, rfixPremonoid_end_lt_iff]; exact hδsub
    refine ⟨permToSubmonoid σ :: l', rfl, ?_,
      hl'chain.cons fun z hz => by rw [hl'head] at hz; cases hz; exact hlt, by simp [hl'len]⟩
    intro y hy; simp only [List.mem_cons] at hy
    rcases hy with rfl | hyl'
    · rw [subpremonoid_rfix_isUnit_iff, Subtype.ext_iff]
      exact fun h1 => hσ1 (Equiv.ext fun x => congr_fun h1 x)
    · exact hl'nu y hyl'

/-- **Equation (3)**: for every non-identity permutation `f : Equiv.Perm X`, its height in the
permutations subpremonoid of `rfixPremonoid (Function.End X)` equals `|X| - 1 - |fix(f)|`. -/
theorem permSubmonoid_height_eq {X : Type*} [Fintype X] [DecidableEq X]
    {f : Equiv.Perm X} (hf : f ≠ 1) :
    ((rfixPremonoid (Function.End X)).subpremonoid (permSubmonoid X)).height
        (permToSubmonoid f) =
      ((Fintype.card X - 1 - (Function.fixedPoints f).toFinset.card : ℕ) : ℕ∞) := by
  apply le_antisymm
  · apply sSup_le; rintro _ ⟨l, hhead, hnu, hchain, rfl⟩
    have hle := perm_chain_length_add_card_fixedPoints_le l (permToSubmonoid f) hhead hnu hchain
    have hfix : (Function.fixedPoints (permToSubmonoid f : Function.End X)).toFinset =
        (Function.fixedPoints f).toFinset := by ext x; rw [Set.mem_toFinset, Set.mem_toFinset]; rfl
    rw [hfix] at hle
    exact_mod_cast (by omega :
      l.length ≤ Fintype.card X - 1 - (Function.fixedPoints f).toFinset.card)
  · rcases exists_perm_chain_of_gap (Fintype.card X - 1 - (Function.fixedPoints f).toFinset.card)
        f hf rfl with ⟨l, hhead, hnu, hchain, hlen⟩
    rw [← hlen]; exact le_sSup ⟨l, hhead, hnu, hchain, rfl⟩

/-- **Equation (3) (`.toNat` form)**: for every non-identity permutation `f : Equiv.Perm X`,
the natural-number height of `f` in `permSubmonoid X` equals `|X| - 1 - |fix(f)|`. -/
theorem permSubmonoid_height_toNat_eq {X : Type*} [Fintype X] [DecidableEq X]
    {f : Equiv.Perm X} (hf : f ≠ 1) :
    (((rfixPremonoid (Function.End X)).subpremonoid (permSubmonoid X)).height
        (permToSubmonoid f)).toNat =
      Fintype.card X - 1 - (Function.fixedPoints f).toFinset.card := by
  rw [permSubmonoid_height_eq hf, ENat.toNat_natCast]

/-- **Proposition 4.8 (`prop: transpositions`)**: a permutation `α : Equiv.Perm X` corresponds to
an `rfix_H`-quark of `permSubmonoid X` if and only if `α` is a transposition. -/
theorem isQuark_permSubmonoid_iff {X : Type*} [Finite X] [DecidableEq X] (α : Equiv.Perm X) :
    ((rfixPremonoid (Function.End X)).subpremonoid (permSubmonoid X)).IsQuark
        (permToSubmonoid α) ↔ α.IsSwap := by
  cases nonempty_fintype X
  rw [← Premonoid.height_eq_one_iff, perm_isSwap_iff_card_fixedPoints]
  refine ⟨fun h1 => ?_, fun hcard => ?_⟩
  · have hα : α ≠ 1 := fun hα1 => zero_ne_one (by
      rwa [hα1, permToSubmonoid_one,
        Premonoid.height_eq_zero_of_isUnit (Premonoid.isUnit_one _)] at h1)
    rw [permSubmonoid_height_eq hα] at h1
    have hnat : Fintype.card X - 1 - (Function.fixedPoints α).toFinset.card = 1 := by
      exact_mod_cast h1
    have hcard2 := perm_card_fixedPoints_add_two_le hα; omega
  · have hα : α ≠ 1 := fun hα1 => by rw [hα1, card_fixedPoints_perm_one] at hcard; omega
    rw [permSubmonoid_height_eq hα]
    exact_mod_cast (by omega : Fintype.card X - 1 - (Function.fixedPoints α).toFinset.card = 1)

/-- **Theorem 4.9 (`thm: transpositions`)**: on a finite set `X` with `1 ≤ |X|`, every
non-identity permutation `α : Equiv.Perm X` is a nonempty composition of at most
`|X| - |fix(α)| - 1` transpositions. -/
theorem exists_prod_isSwap_length_le {X : Type*} [Fintype X] [DecidableEq X]
    (_hX : 1 ≤ Fintype.card X) {α : Equiv.Perm X} (hα : α ≠ 1) :
    ∃ l : List (Equiv.Perm X),
      l ≠ [] ∧ (∀ τ ∈ l, τ.IsSwap) ∧ l.prod = α ∧
      l.length ≤ Fintype.card X - (Function.fixedPoints α).toFinset.card - 1 := by
  let ℋ := (rfixPremonoid (Function.End X)).subpremonoid (permSubmonoid X)
  have hnu : ¬ ℋ.IsUnit (permToSubmonoid α) := by
    rw [subpremonoid_rfix_isUnit_iff, Subtype.ext_iff]
    exact fun h1 => hα (Equiv.ext fun x => congr_fun h1 x)
  have hstep : ∀ x : permSubmonoid X, ¬ ℋ.IsUnit x → ¬ ℋ.IsQuark x →
      ∃ l : List (permSubmonoid X), 2 ≤ l.length ∧ l.length ≤ 2 ∧
        (∀ y ∈ l, ¬ ℋ.IsUnit y ∧ ℋ.lt y x) ∧ l.prod = x ∧
        (l.map fun y => (ℋ.height y).toNat).sum ≤ (ℋ.height x).toNat + l.length - 2 := by
    intro x hxu hxq
    let σ : Equiv.Perm X := Equiv.ofBijective (x : Function.End X) x.2
    have hx_eq : permToSubmonoid σ = x := Subtype.ext (funext fun _ => rfl)
    have hσ1 : σ ≠ 1 := fun h1 => hxu (by
      rw [← hx_eq, h1, permToSubmonoid_one]; exact Premonoid.isUnit_one ℋ)
    have hσ_nswap : ¬ σ.IsSwap := fun hs => hxq (by
      rw [← hx_eq]; exact (isQuark_permSubmonoid_iff σ).mpr hs)
    have hcard2 := perm_card_fixedPoints_add_two_le hσ1
    have hne2 : (Function.fixedPoints σ).toFinset.card + 2 ≠ Fintype.card X :=
      fun heq => hσ_nswap ((perm_isSwap_iff_card_fixedPoints σ).mpr heq)
    rcases perm_swap_step (σ := σ) (by omega) with ⟨β, γ, hβs, hσ_mul, hγ1, _, hβsub, hγsub, _⟩
    have hβ1 : β ≠ 1 := by
      rcases hβs with ⟨u, v, huv, rfl⟩
      intro h1; have hu := DFunLike.congr_fun h1 u; simp at hu; exact huv hu.symm
    refine ⟨[permToSubmonoid β, permToSubmonoid γ], by simp, by simp, fun y hy => ?_,
      by simp [← hx_eq, hσ_mul, ← permToSubmonoid_mul], ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact ⟨fun hu => hβ1 (Equiv.ext fun x => congr_fun
            (Subtype.ext_iff.mp ((subpremonoid_rfix_isUnit_iff (permSubmonoid X)).mp hu)) x),
          Premonoid.subpremonoid_lt_iff.mpr ((rfixPremonoid_end_lt_iff _ _).mpr
            (hx_eq ▸ hβsub))⟩
      · exact ⟨fun hu => hγ1 (Equiv.ext fun x => congr_fun
            (Subtype.ext_iff.mp ((subpremonoid_rfix_isUnit_iff (permSubmonoid X)).mp hu)) x),
          Premonoid.subpremonoid_lt_iff.mpr ((rfixPremonoid_end_lt_iff _ _).mpr
            (hx_eq ▸ hγsub))⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.length_cons, List.length_nil]
      rw [← hx_eq, permSubmonoid_height_toNat_eq hβ1, permSubmonoid_height_toNat_eq hγ1,
        permSubmonoid_height_toNat_eq hσ1]
      have hβc := (perm_isSwap_iff_card_fixedPoints β).mp hβs; omega
  rcases (rfixPremonoid_permSubmonoid_isStronglyArtinian X).exists_prod_quarks_length_le
      (_root_.le_refl 2) hstep hnu with
    ⟨l, hl_ne, hl_q, hl_prod, hl_len⟩
  let e := permMulEquivPermSubmonoid X
  refine ⟨l.map e.symm, mt List.map_eq_nil_iff.mp hl_ne, fun τ hτ => ?_, e.injective ?_, ?_⟩
  · rcases List.mem_map.mp hτ with ⟨y, hyl, rfl⟩
    have hy_eq : permToSubmonoid (e.symm y) = y := Subtype.ext (funext fun _ => rfl)
    exact (isQuark_permSubmonoid_iff (e.symm y)).mp (hy_eq ▸ hl_q y hyl)
  · have hmap_prod : e (l.map e.symm).prod = (l.map (fun y => e (e.symm y))).prod := by
      rw [map_list_prod, List.map_map]; rfl
    rw [hmap_prod, (List.map_congr_left fun y _ => e.apply_symm_apply y).trans (List.map_id l),
      hl_prod]; rfl
  · rw [permSubmonoid_height_toNat_eq hα] at hl_len; rw [List.length_map]; omega

/-! ### 4. Proposition 4.5, Corollary 4.6, and Theorem 4.7: Idempotent Factorizations -/

private def conjEnd {X Y : Type*} (e : X ≃ Y) (g : Function.End Y) : Function.End X :=
  fun x => e.symm (g (e x))

private lemma conjEnd_mul {X Y : Type*} (e : X ≃ Y) (g₁ g₂ : Function.End Y) :
    conjEnd e (g₁ * g₂) = conjEnd e g₁ * conjEnd e g₂ := funext fun x => by
  change e.symm (g₁ (g₂ (e x))) = e.symm (g₁ (e (e.symm (g₂ (e x)))))
  rw [e.apply_symm_apply]

private lemma conjEnd_bijective_iff {X Y : Type*} (e : X ≃ Y) (g : Function.End Y) :
    Function.Bijective (conjEnd e g) ↔ Function.Bijective g := by
  refine ⟨fun h => ?_, fun h => e.symm.bijective.comp (h.comp e.bijective)⟩
  have hcomp := e.bijective.comp (h.comp e.symm.bijective)
  have heq : (e ∘ conjEnd e g ∘ e.symm : Y → Y) = g := funext fun y => by
    change e (e.symm (g (e (e.symm y)))) = g y; rw [e.apply_symm_apply, e.apply_symm_apply]
  rwa [heq] at hcomp

private lemma conjEnd_ne_one_iff {X Y : Type*} (e : X ≃ Y) (g : Function.End Y) :
    conjEnd e g ≠ 1 ↔ g ≠ 1 := by
  rw [ne_eq, ne_eq, not_iff_not]
  refine ⟨fun h => funext fun y => ?_, fun h => h ▸ funext fun x => e.symm_apply_apply x⟩
  have hy := congr_fun h (e.symm y)
  change e.symm (g (e (e.symm y))) = e.symm y at hy
  rw [e.apply_symm_apply] at hy; exact e.symm.injective hy

private lemma conjEnd_fixedPoints_ssubset {X Y : Type*} (e : X ≃ Y)
    {g₁ g₂ : Function.End Y} (hsub : Function.fixedPoints g₁ ⊂ Function.fixedPoints g₂) :
    Function.fixedPoints (conjEnd e g₁) ⊂ Function.fixedPoints (conjEnd e g₂) := by
  rw [Set.ssubset_def] at hsub ⊢
  refine ⟨fun x hx => ?_, fun hcontra => hsub.2 fun y hy => ?_⟩
  · change e.symm (g₂ (e x)) = x
    rw [hsub.1 (e.symm.injective (hx.trans (e.symm_apply_apply x).symm)), e.symm_apply_apply]
  · have hy' : conjEnd e g₂ (e.symm y) = e.symm y := by
      change e.symm (g₂ (e (e.symm y))) = e.symm y; rw [e.apply_symm_apply, hy]
    have hy1 : conjEnd e g₁ (e.symm y) = e.symm y := hcontra hy'
    change e.symm (g₁ (e (e.symm y))) = e.symm y at hy1
    rw [e.apply_symm_apply] at hy1; exact e.symm.injective hy1

private lemma conjEnd_card_fixedPoints {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (e : X ≃ Y) (g : Function.End Y) :
    (Function.fixedPoints (conjEnd e g)).toFinset.card =
      (Function.fixedPoints g).toFinset.card := by
  refine Finset.card_bij (fun x _ => e x) (fun x hx => Set.mem_toFinset.mpr ?_)
    (fun _ _ _ _ h => e.injective h) (fun y hy => ⟨e.symm y, Set.mem_toFinset.mpr ?_,
      e.apply_symm_apply y⟩)
  · change g (e x) = e x
    exact e.symm.injective ((Set.mem_toFinset.mp hx).trans (e.symm_apply_apply x).symm)
  · change e.symm (g (e (e.symm y))) = e.symm y
    rw [e.apply_symm_apply, Set.mem_toFinset.mp hy]

private lemma exists_fin_conj_normalized {X : Type*} [Fintype X] [DecidableEq X]
    {f : Function.End X} (hnb : ¬ Function.Bijective f)
    (hd : (Function.fixedPoints f).toFinset.card + 2 ≤ Fintype.card X) :
    ∃ (n d r : ℕ) (e : X ≃ Fin n) (g : Function.End (Fin n)),
      3 ≤ n ∧ d ≤ r ∧ 1 ≤ r ∧ r ≤ n - 1 ∧ d + 2 ≤ n ∧
      (Function.fixedPoints f).toFinset.card = d ∧
      (∀ i : Fin n, g i = i ↔ i.val < d) ∧
      (∀ i : Fin n, (g i).val < r) ∧
      (∀ y : Fin n, y.val < r → ∃ i : Fin n, g i = y) ∧
      f = conjEnd e g := by
  let n := Fintype.card X
  let F := (Function.fixedPoints f).toFinset
  let R := Finset.univ.image f
  let I := R \ F
  let O := Finset.univ \ R
  let d := F.card
  let r := R.card
  have hd' : d + 2 ≤ n := hd
  have hFR : F ⊆ R := fun x hx =>
    Finset.mem_image.mpr ⟨x, Finset.mem_univ x, Set.mem_toFinset.mp hx⟩
  have hdr : d ≤ r := Finset.card_le_card hFR
  have hr_lt_n : r < n := by
    by_contra hge; have hr_le : r ≤ n := R.card_le_univ
    have hRuniv : R = Finset.univ := Finset.eq_univ_of_card R (by omega)
    apply hnb; refine (Fintype.bijective_iff_surjective_and_card f).mpr ⟨fun y => ?_, rfl⟩
    rcases Finset.mem_image.mp (hRuniv ▸ Finset.mem_univ y) with ⟨x, _, hfx⟩; exact ⟨x, hfx⟩
  have hr_pos : 1 ≤ r := by
    rcases Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card X) with ⟨x₀⟩
    exact Finset.card_pos.mpr ⟨f x₀, Finset.mem_image.mpr ⟨x₀, Finset.mem_univ x₀, rfl⟩⟩
  have hn3 : 3 ≤ n := by
    by_contra hlt3; rcases Finset.card_eq_one.mp (by omega : r = 1) with ⟨y₀, hy₀⟩
    have hmem : f y₀ ∈ R := Finset.mem_image.mpr ⟨y₀, Finset.mem_univ y₀, rfl⟩
    rw [hy₀, Finset.mem_singleton] at hmem
    have hd_pos : 1 ≤ d := Finset.card_pos.mpr ⟨y₀, Set.mem_toFinset.mpr hmem⟩; omega
  let eF : F ≃ Fin d := F.equivFin
  let eI : I ≃ Fin (r - d) := I.equivFin.trans (finCongr (Finset.card_sdiff_of_subset hFR))
  let eO : O ≃ Fin (n - r) := O.equivFin.trans (finCongr (card_sdiff_univ R))
  let toNat : X → ℕ := fun x =>
    if hxF : x ∈ F then (eF ⟨x, hxF⟩).val
    else if hxR : x ∈ R then d + (eI ⟨x, Finset.mem_sdiff.mpr ⟨hxR, hxF⟩⟩).val
    else r + (eO ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxR⟩⟩).val
  have htoNat_lt : ∀ x : X, toNat x < n := by
    intro x; dsimp only [toNat]; split_ifs with hxF hxR
    · have := (eF ⟨x, hxF⟩).2; omega
    · have := (eI ⟨x, Finset.mem_sdiff.mpr ⟨hxR, hxF⟩⟩).2; omega
    · have := (eO ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxR⟩⟩).2; omega
  have heF_iff_nat : ∀ x : X, x ∈ F ↔ toNat x < d := by
    intro x; dsimp only [toNat]; split_ifs with hxF hxR
    · exact ⟨fun _ => (eF ⟨x, hxF⟩).2, fun _ => hxF⟩
    · exact ⟨fun h => absurd h hxF, fun _ => by omega⟩
    · exact ⟨fun h => absurd h hxF, fun _ => by omega⟩
  have heR_iff_nat : ∀ x : X, x ∈ R ↔ toNat x < r := by
    intro x; dsimp only [toNat]; split_ifs with hxF hxR
    · exact ⟨fun _ => by have := (eF ⟨x, hxF⟩).2; omega, fun _ => hFR hxF⟩
    · exact ⟨fun _ => by have := (eI ⟨x, Finset.mem_sdiff.mpr ⟨hxR, hxF⟩⟩).2; omega, fun _ => hxR⟩
    · exact ⟨fun h => absurd h hxR, fun _ => by omega⟩
  have hinj : Function.Injective (fun x : X => (⟨toNat x, htoNat_lt x⟩ : Fin n)) := by
    intro x y hxy; have hval : toNat x = toNat y := congr_arg Fin.val hxy
    by_cases hxF : x ∈ F
    · have hyF : y ∈ F := (heF_iff_nat y).mpr (hval ▸ (heF_iff_nat x).mp hxF)
      simp only [toNat, hxF, hyF, ↓reduceDIte] at hval
      exact congr_arg Subtype.val (eF.injective (Fin.ext hval))
    · have hyF : y ∉ F := fun hy => hxF ((heF_iff_nat x).mpr (hval.symm ▸ (heF_iff_nat y).mp hy))
      by_cases hxR : x ∈ R
      · have hyR : y ∈ R := (heR_iff_nat y).mpr (hval ▸ (heR_iff_nat x).mp hxR)
        simp only [toNat, hxF, hyF, hxR, hyR, ↓reduceDIte] at hval
        exact congr_arg Subtype.val (eI.injective (Fin.ext (Nat.add_left_cancel hval)))
      · have hyR : y ∉ R := fun hy => hxR ((heR_iff_nat x).mpr (hval.symm ▸ (heR_iff_nat y).mp hy))
        simp only [toNat, hxF, hyF, hxR, hyR, ↓reduceDIte] at hval
        exact congr_arg Subtype.val (eO.injective (Fin.ext (Nat.add_left_cancel hval)))
  let e : X ≃ Fin n :=
    Equiv.ofBijective (fun x : X => (⟨toNat x, htoNat_lt x⟩ : Fin n))
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, (Fintype.card_fin n).symm⟩)
  have he_sa : ∀ i : Fin n, e (e.symm i) = i := e.apply_symm_apply
  let g : Function.End (Fin n) := fun i => e (f (e.symm i))
  refine ⟨n, d, r, e, g, hn3, hdr, hr_pos, by omega, hd, rfl, ?_, ?_, ?_, ?_⟩
  · intro i
    have hfix : g i = i ↔ e.symm i ∈ F := by
      rw [Set.mem_toFinset]; change e (f (e.symm i)) = i ↔ f (e.symm i) = e.symm i
      exact ⟨fun h => e.injective (h.trans (he_sa i).symm), fun h => by rw [h, he_sa]⟩
    rw [hfix, heF_iff_nat]; change (e (e.symm i)).val < d ↔ i.val < d; rw [he_sa]
  · intro i
    exact (heR_iff_nat (f (e.symm i))).mp
      (Finset.mem_image.mpr ⟨e.symm i, Finset.mem_univ (e.symm i), rfl⟩)
  · intro y hy
    have hyR : e.symm y ∈ R := by
      rw [heR_iff_nat]; change (e (e.symm y)).val < r; rw [he_sa]; exact hy
    rcases Finset.mem_image.mp hyR with ⟨x, _, hfx⟩
    refine ⟨e x, ?_⟩; change e (f (e.symm (e x))) = y; rw [e.symm_apply_apply, hfx, he_sa]
  · refine funext fun x => ?_
    change f x = e.symm (e (f (e.symm (e x)))); rw [e.symm_apply_apply, e.symm_apply_apply]

private lemma card_fin_filter_lt (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n => i.val < k).card = k := by
  conv_rhs => rw [← Finset.card_range k]
  refine Finset.card_bij (fun (i : Fin n) _ => i.val)
    (fun _ hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h => Fin.ext h) (fun m hm => ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)

private lemma exists_fin_singular_decomp {n d r : ℕ} (hn3 : 3 ≤ n) (hdr : d ≤ r)
    (hr_pos : 1 ≤ r) (hr_lt : r ≤ n - 1) (hd2 : d + 2 ≤ n)
    {g : Function.End (Fin n)}
    (hg_fix : ∀ i : Fin n, g i = i ↔ i.val < d)
    (hg_range : ∀ i : Fin n, (g i).val < r)
    (hg_surj : ∀ y : Fin n, y.val < r → ∃ i : Fin n, g i = y) :
    ∃ l : List (Function.End (Fin n)),
      2 ≤ l.length ∧ l.length ≤ 3 ∧
      (∀ β ∈ l, ¬ Function.Bijective β ∧ β ≠ 1 ∧
        Function.fixedPoints g ⊂ Function.fixedPoints β) ∧
      l.prod = g ∧
      (l.map fun β =>
        Fintype.card (Fin n) - (Function.fixedPoints β).toFinset.card).sum ≤
        (Fintype.card (Fin n) - (Function.fixedPoints g).toFinset.card) + l.length - 2 ∧
      (∀ β₁ β₂ η, l = [β₁, β₂, η] →
        ¬ Function.Bijective (β₁ * β₂) ∧ β₁ * β₂ ≠ 1 ∧
        Function.fixedPoints g ⊂ Function.fixedPoints (β₁ * β₂)) := by
  let last : Fin n := ⟨n - 1, by omega⟩
  have hg_card : (Function.fixedPoints g).toFinset.card = d := by
    convert card_fin_filter_lt n d (by omega); ext i
    exact ⟨fun h =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hg_fix i).mp (Set.mem_toFinset.mp h)⟩,
      fun h => Set.mem_toFinset.mpr ((hg_fix i).mpr (Finset.mem_filter.mp h).2)⟩
  have hlast_nfix : last ∉ (Function.fixedPoints g).toFinset := by
    rw [Set.mem_toFinset]; intro h; have := (hg_fix last).mp h; change n - 1 < d at this; omega
  have h_quasi_at : ∀ a y : Fin n, d ≤ a.val → y ≠ a →
      let β : Function.End (Fin n) := fun i => if i = a then y else i
      ¬ Function.Bijective β ∧ β ≠ 1 ∧
        Function.fixedPoints g ⊂ Function.fixedPoints β ∧
        (Function.fixedPoints β).toFinset.card = n - 1 := by
    intro a y had hya β
    have hβ_fix : (Function.fixedPoints β).toFinset = Finset.univ.erase a := by
      ext i; rw [Set.mem_toFinset, Finset.mem_erase]
      change (if i = a then y else i) = i ↔ i ≠ a ∧ i ∈ Finset.univ
      rcases eq_or_ne i a with hia | hia <;> simp [hya, hia]
    have hβ_card : (Function.fixedPoints β).toFinset.card = n - 1 := by
      rw [hβ_fix, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
    have hq : IsQuasiIdentity β := by rw [isQuasiIdentity_iff, Fintype.card_fin]; omega
    refine ⟨hq.not_bijective, hq.ne_one, fixedPoints_ssubset_of_subset_card_lt (fun i hi => ?_)
      (by omega), hβ_card⟩
    have hid : i.val < d := (hg_fix i).mp hi
    have hia : i ≠ a := fun h => by subst h; omega
    change (if i = a then y else i) = i; simp [hia]
  have h_insert_last : ∀ h : Function.End (Fin n),
      (Function.fixedPoints h).toFinset = insert last (Function.fixedPoints g).toFinset →
      (Function.fixedPoints h).toFinset.card = d + 1 ∧ h ≠ 1 ∧
        Function.fixedPoints g ⊂ Function.fixedPoints h := by
    intro h hh_fix
    have hh_card : (Function.fixedPoints h).toFinset.card = d + 1 := by
      rw [hh_fix, Finset.card_insert_of_notMem hlast_nfix, hg_card]
    have hh_ne1 : h ≠ 1 := fun h1 => by
      rw [h1, card_fixedPoints_one, Fintype.card_fin] at hh_card; omega
    refine ⟨hh_card, hh_ne1, fixedPoints_ssubset_of_subset_card_lt (fun i hi => Set.mem_toFinset.mp
      (hh_fix ▸ Finset.mem_insert_of_mem (Set.mem_toFinset.mpr hi))) (by omega)⟩
  by_cases hcase1 : r < n - 1 ∨ ¬ Set.InjOn g {i : Fin n | i.val < r}
  · let β : Function.End (Fin n) := fun i => if i = last then g last else i
    let γ : Function.End (Fin n) := fun i => if i.val < d ∨ i = last then i else g i
    have hgl_ne : g last ≠ last := fun h => by
      have := hg_range last; have : (g last).val = n - 1 := congr_arg Fin.val h; omega
    rcases h_quasi_at last (g last) (by change d ≤ n - 1; omega) hgl_ne with
      ⟨hβ_nb, hβ_ne1, hβ_sub, hβ_card⟩
    have hγ_fix : (Function.fixedPoints γ).toFinset =
        insert last (Function.fixedPoints g).toFinset := by
      ext i; rw [Set.mem_toFinset, Finset.mem_insert, Set.mem_toFinset]
      change (if i.val < d ∨ i = last then i else g i) = i ↔ i = last ∨ g i = i
      rcases eq_or_ne i last with rfl | hil; · simp
      by_cases hid : i.val < d; · simp [hid, hil, (hg_fix i).mpr hid]
      have hng : g i ≠ i := fun h => hid ((hg_fix i).mp h); simp [hid, hil, hng]
    rcases h_insert_last γ hγ_fix with ⟨hγ_card, hγ_ne1, hγ_sub⟩
    have hγ_nb : ¬ Function.Bijective γ := by
      rcases hcase1 with hr_small | hnot_inj
      · intro hbij
        let T : Finset (Fin n) := insert last (Finset.univ.filter fun i : Fin n => i.val < r)
        have hrange_sub : Finset.univ.image γ ⊆ T := by
          intro y hy; rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩; dsimp only [γ]
          split_ifs with hcond
          · rcases hcond with hid | rfl
            · exact Finset.mem_insert_of_mem
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hid hdr⟩)
            · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_range i⟩)
        have hTcard : T.card ≤ r + 1 :=
          le_trans (Finset.card_insert_le _ _) (by rw [card_fin_filter_lt n r (by omega)])
        have hle := Finset.card_le_card hrange_sub
        rw [Finset.card_image_of_injective _ hbij.1, Finset.card_univ, Fintype.card_fin] at hle
        omega
      · simp only [Set.InjOn, Set.mem_ofPred_eq, not_forall] at hnot_inj
        rcases hnot_inj with ⟨u, _, v, _, hguv, huv⟩
        have hγ_eq : ∀ w : Fin n, w ≠ last → γ w = g w := fun w hw => by
          dsimp only [γ]; split_ifs with hcond
          · exact ((hg_fix w).mpr (hcond.resolve_right hw)).symm
          · rfl
        have hu_nl : u ≠ last := fun h => by have : u.val = n - 1 := congr_arg Fin.val h; omega
        have hv_nl : v ≠ last := fun h => by have : v.val = n - 1 := congr_arg Fin.val h; omega
        intro hbij; exact huv (hbij.1 ((hγ_eq u hu_nl).trans (hguv.trans (hγ_eq v hv_nl).symm)))
    have hprod : [β, γ].prod = g := by
      simp only [List.prod_cons, List.prod_nil, mul_one]; refine funext fun i => ?_
      change β (γ i) = g i; dsimp only [β, γ]; split_ifs with h1 h2 h3
      · rcases h1 with hid | rfl
        · exfalso; have : i.val = n - 1 := congr_arg Fin.val h2; omega
        · rfl
      · exact ((hg_fix i).mpr (h1.resolve_right h2)).symm
      · exfalso; have := hg_range i; have : (g i).val = n - 1 := congr_arg Fin.val h3; omega
      · rfl
    refine ⟨[β, γ], by simp, by simp, fun x hx => ?_, hprod, ?_, fun _ _ _ h => by simp at h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl; exacts [⟨hβ_nb, hβ_ne1, hβ_sub⟩, ⟨hγ_nb, hγ_ne1, hγ_sub⟩]
    · change (Fintype.card (Fin n) - (Function.fixedPoints β).toFinset.card) +
        ((Fintype.card (Fin n) - (Function.fixedPoints γ).toFinset.card) + 0) ≤
        (Fintype.card (Fin n) - (Function.fixedPoints g).toFinset.card) + 2 - 2
      have hβ_card' : (Function.fixedPoints β).toFinset.card = n - 1 := by convert hβ_card
      simp only [Fintype.card_fin]; rw [hβ_card', hγ_card, hg_card]; omega
  · push Not at hcase1
    have hr_eq : r = n - 1 := by omega
    have hinj_lt : Set.InjOn g {i : Fin n | i.val < r} := hcase1.2
    have hd_lt_r1 : d + 2 ≤ r := by
      by_contra hge
      let idxD : Fin n := ⟨d, by omega⟩
      have hidxD_lt : idxD.val < r := by change d < r; omega
      have hg_idxD_ge : d ≤ (g idxD).val := by
        by_contra hlt
        have heq := hinj_lt (hg_range idxD) hidxD_lt ((hg_fix (g idxD)).mpr (by omega))
        have hcontra : idxD.val < d := (hg_fix idxD).mp heq; change d < d at hcontra; omega
      have h1 : (g idxD).val < r := hg_range idxD
      have hcontra : idxD.val < d := (hg_fix idxD).mp (Fin.ext (by change (g idxD).val = d; omega))
      change d < d at hcontra; omega
    by_cases h2a : (g last).val < d
    · let idxD : Fin n := ⟨d, by omega⟩
      rcases hg_surj idxD (by change d < r; omega) with ⟨k, hgk⟩
      have hk_lt_r : k.val < r := by
        by_contra hge; have := k.2; have hkl : k = last := Fin.ext (by change k.val = n - 1; omega)
        rw [hkl] at hgk; have : (g last).val = d := congr_arg Fin.val hgk; omega
      have hk_ge_d : d ≤ k.val := by
        by_contra hlt; have hfixk : g k = k := (hg_fix k).mpr (by omega)
        rw [hgk] at hfixk; have : d = k.val := congr_arg Fin.val hfixk; omega
      have hk_ne_last : k ≠ last := fun h => by have : k.val = n - 1 := congr_arg Fin.val h; omega
      have hidxD_ne_last : idxD ≠ last := fun h => by
        have : idxD.val = n - 1 := congr_arg Fin.val h; change d = n - 1 at this; omega
      have hg_idxD_ne : g idxD ≠ idxD := fun h => by
        have : idxD.val < d := (hg_fix idxD).mp h; change d < d at this; omega
      let δ₁ : Function.End (Fin n) := fun i => if i = last then idxD else i
      let δ₂ : Function.End (Fin n) := fun i => if i = idxD then g idxD else i
      let η : Function.End (Fin n) := fun i =>
        if i.val ≤ d then i else if i = k then last else if i = last then g last else g i
      rcases h_quasi_at last idxD (by change d ≤ n - 1; omega) hidxD_ne_last with
        ⟨hδ₁_nb, hδ₁_ne1, hδ₁_sub, hδ₁_card⟩
      rcases h_quasi_at idxD (g idxD) (by change d ≤ d; omega) hg_idxD_ne with
        ⟨hδ₂_nb, hδ₂_ne1, hδ₂_sub, hδ₂_card⟩
      have hη_fix : (Function.fixedPoints η).toFinset =
          Finset.univ.filter fun i : Fin n => i.val ≤ d := by
        ext i; rw [Set.mem_toFinset, Finset.mem_filter]
        change (if i.val ≤ d then i else if i = k then last else
          if i = last then g last else g i) = i ↔ i ∈ Finset.univ ∧ i.val ≤ d
        by_cases hid : i.val ≤ d; · simp [hid]
        have hgi_ne : g i ≠ i := fun h => hid (le_of_lt ((hg_fix i).mp h))
        rcases eq_or_ne i k with rfl | hik'
        · simp [hid, Ne.symm hk_ne_last]
        · rcases eq_or_ne i last with rfl | hil'
          · have hgl_ne : g last ≠ last := fun h => by
              have : (g last).val = n - 1 := congr_arg Fin.val h; omega
            simp [hid, hik', hgl_ne]
          · simp [hid, hik', hil', hgi_ne]
      have hη_card : (Function.fixedPoints η).toFinset.card = d + 1 := by
        convert card_fin_filter_lt n (d + 1) (by omega) using 2
        rw [hη_fix]; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Nat.lt_succ_iff.symm
      have hη_ne1 : η ≠ 1 := fun h1 => by
        rw [h1, card_fixedPoints_one, Fintype.card_fin] at hη_card; omega
      have hη_sub : Function.fixedPoints g ⊂ Function.fixedPoints η :=
        fixedPoints_ssubset_of_subset_card_lt (fun i hi => Set.mem_toFinset.mp (hη_fix ▸
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_of_lt ((hg_fix i).mp hi)⟩)) (by omega)
      have hη_nb : ¬ Function.Bijective η := by
        intro hbij
        have hgl_ne_last : g last ≠ last := fun h => by
          have := hg_range last; have : (g last).val = n - 1 := congr_arg Fin.val h; omega
        have hη_gl : η (g last) = g last := by dsimp only [η]; simp [le_of_lt h2a]
        have hη_last : η last = g last := by
          dsimp only [η]; have hnl : ¬ last.val ≤ d := by change ¬ n - 1 ≤ d; omega
          simp [hnl, hk_ne_last.symm]
        exact hgl_ne_last (hbij.1 (hη_gl.trans hη_last.symm))
      have hprod : [δ₁, δ₂, η].prod = g := by
        simp only [List.prod_cons, List.prod_nil, mul_one]; refine funext fun i => ?_
        change δ₁ (δ₂ (η i)) = g i
        by_cases hid : i.val < d
        · have hi1 : i ≠ idxD := fun h => by have : i.val = d := congr_arg Fin.val h; omega
          have hi2 : i ≠ last := fun h => by have : i.val = n - 1 := congr_arg Fin.val h; omega
          have hηi : η i = i := by dsimp only [η]; simp [le_of_lt hid]
          rw [hηi]; dsimp only [δ₁, δ₂]; simp [hi1, hi2, (hg_fix i).mpr hid]
        · rcases eq_or_ne i idxD with rfl | hi1
          · have hgl1 : g idxD ≠ last := fun h => by
              have := hg_range idxD; have : (g idxD).val = n - 1 := congr_arg Fin.val h; omega
            have hηd : η idxD = idxD := by dsimp only [η]; simp [idxD]
            rw [hηd]; dsimp only [δ₁, δ₂]; simp [hgl1]
          · have hnl : ¬ i.val ≤ d := fun hle => hi1 (Fin.ext (by change i.val = d; omega))
            rcases eq_or_ne i k with rfl | hi2
            · have hηk : η i = last := by dsimp only [η]; simp only [hnl, ↓reduceIte]
              rw [hηk]; dsimp only [δ₁, δ₂]; simp [hidxD_ne_last.symm, hgk]
            · rcases eq_or_ne i last with rfl | hi3
              · have hηl : η last = g last := by dsimp only [η]; simp [hnl, hi2]
                have hgl1 : g last ≠ idxD := fun h => by
                  have : (g last).val = d := congr_arg Fin.val h; omega
                have hgl2 : g last ≠ last := fun h => by
                  have : (g last).val = n - 1 := congr_arg Fin.val h; omega
                rw [hηl]; dsimp only [δ₁, δ₂]; simp [hgl1, hgl2]
              · have hηi : η i = g i := by dsimp only [η]; simp [hnl, hi2, hi3]
                have hgi1 : g i ≠ idxD := fun h => by
                  have hir : i.val < r := by
                    have : i.val ≠ n - 1 := fun hv => hi3 (Fin.ext hv); omega
                  exact hi2 (hinj_lt hir hk_lt_r (h.trans hgk.symm))
                have hgi2 : g i ≠ last := fun h => by
                  have := hg_range i; have : (g i).val = n - 1 := congr_arg Fin.val h; omega
                rw [hηi]; dsimp only [δ₁, δ₂]; simp [hgi1, hgi2]
      have hδ_pair : ¬ Function.Bijective (δ₁ * δ₂) ∧ δ₁ * δ₂ ≠ 1 ∧
          Function.fixedPoints g ⊂ Function.fixedPoints (δ₁ * δ₂) := by
        have hδ_nb : ¬ Function.Bijective (δ₁ * δ₂) := by
          intro hbij
          have hgl1 : g idxD ≠ last := fun h => by
            have := hg_range idxD; have : (g idxD).val = n - 1 := congr_arg Fin.val h; omega
          have h1 : (δ₁ * δ₂) idxD = g idxD := by
            change δ₁ (δ₂ idxD) = g idxD; dsimp only [δ₁, δ₂]; simp [hgl1]
          have h2 : (δ₁ * δ₂) (g idxD) = g idxD := by
            change δ₁ (δ₂ (g idxD)) = g idxD; dsimp only [δ₁, δ₂]; simp [hg_idxD_ne, hgl1]
          exact hg_idxD_ne (hbij.1 (h2.trans h1.symm))
        have hsub_fin : (Finset.univ \ ({idxD, last} : Finset (Fin n))) ⊆
            (Function.fixedPoints (δ₁ * δ₂)).toFinset := by
          intro i hi; rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hi
          push Not at hi; rw [Set.mem_toFinset]
          change δ₁ (δ₂ i) = i; dsimp only [δ₁, δ₂]; simp [hi.2.1, hi.2.2]
        have hcard_ge : n - 2 ≤ (Function.fixedPoints (δ₁ * δ₂)).toFinset.card := by
          have := Finset.card_le_card hsub_fin
          rwa [card_sdiff_univ, Finset.card_pair hidxD_ne_last, Fintype.card_fin] at this
        have hδ_sub : Function.fixedPoints g ⊂ Function.fixedPoints (δ₁ * δ₂) :=
          fixedPoints_ssubset_of_subset_card_lt (fun i hi => by
            change δ₁ (δ₂ i) = i; have h2 : δ₂ i = i := hδ₂_sub.1 hi; rw [h2]; exact hδ₁_sub.1 hi)
            (by omega)
        exact ⟨hδ_nb, fun h1 => hδ_nb (h1 ▸ Function.bijective_id), hδ_sub⟩
      refine ⟨[δ₁, δ₂, η], by simp, by simp, fun x hx => ?_, hprod, ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        exacts [⟨hδ₁_nb, hδ₁_ne1, hδ₁_sub⟩, ⟨hδ₂_nb, hδ₂_ne1, hδ₂_sub⟩, ⟨hη_nb, hη_ne1, hη_sub⟩]
      · change (Fintype.card (Fin n) - (Function.fixedPoints δ₁).toFinset.card) +
          ((Fintype.card (Fin n) - (Function.fixedPoints δ₂).toFinset.card) +
            ((Fintype.card (Fin n) - (Function.fixedPoints η).toFinset.card) + 0)) ≤
          (Fintype.card (Fin n) - (Function.fixedPoints g).toFinset.card) + 3 - 2
        have hδ₁' : (Function.fixedPoints δ₁).toFinset.card = n - 1 := by convert hδ₁_card
        have hδ₂' : (Function.fixedPoints δ₂).toFinset.card = n - 1 := by convert hδ₂_card
        simp only [Fintype.card_fin]; rw [hδ₁', hδ₂', hη_card, hg_card]; omega
      · intro β₁ β₂ η' hlist; simp only [List.cons.injEq, and_true] at hlist
        rcases hlist with ⟨rfl, rfl, rfl⟩; exact hδ_pair
    · have hk_ex : ∃ k : Fin n, k.val < r ∧ g k = g last := by
        by_contra hno; push Not at hno
        let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < r
        have himg_sub : S.image (g : Fin n → Fin n) ⊆ S.erase (g last) := by
          intro y hy; rcases Finset.mem_image.mp hy with ⟨i, hiS, rfl⟩
          exact Finset.mem_erase.mpr ⟨hno i (Finset.mem_filter.mp hiS).2,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_range i⟩⟩
        have hgl_mem : g last ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_range last⟩
        have hcard_le := Finset.card_le_card himg_sub
        have hinjS : Set.InjOn (g : Fin n → Fin n) (S : Set (Fin n)) := fun x hx y hy hxy =>
          hinj_lt (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
            (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2 hxy
        rw [Finset.card_image_of_injOn hinjS, Finset.card_erase_of_mem hgl_mem,
          card_fin_filter_lt n r (by omega)] at hcard_le; omega
      rcases hk_ex with ⟨k, hk_lt_r, hgk⟩
      have hk_ge_d : d ≤ k.val := by
        by_contra hlt; have hfixk : g k = k := (hg_fix k).mpr (by omega)
        rw [hgk] at hfixk; have : (g last).val = k.val := congr_arg Fin.val hfixk; omega
      have hk_ne_last : k ≠ last := fun h => by have : k.val = n - 1 := congr_arg Fin.val h; omega
      have hgl_ne_last : g last ≠ last := fun h => by
        have := hg_range last; have : (g last).val = n - 1 := congr_arg Fin.val h; omega
      let β : Function.End (Fin n) := fun i => if i = last then g last else i
      let ζ : Function.End (Fin n) := fun i =>
        if i.val < d ∨ i = last then i else if i = k then last else g i
      rcases h_quasi_at last (g last) (by change d ≤ n - 1; omega) hgl_ne_last with
        ⟨hβ_nb, hβ_ne1, hβ_sub, hβ_card⟩
      have hζ_fix : (Function.fixedPoints ζ).toFinset =
          insert last (Function.fixedPoints g).toFinset := by
        ext i; rw [Set.mem_toFinset, Finset.mem_insert, Set.mem_toFinset]
        change (if i.val < d ∨ i = last then i else if i = k then last else g i) = i ↔
          i = last ∨ g i = i
        rcases eq_or_ne i last with rfl | hil; · simp
        by_cases hid : i.val < d; · simp [hid, hil, (hg_fix i).mpr hid]
        have hgi_ne : g i ≠ i := fun h => hid ((hg_fix i).mp h)
        rcases eq_or_ne i k with rfl | hik
        · simp [hid, hk_ne_last, hk_ne_last.symm, hgi_ne]
        · simp [hid, hil, hik, hgi_ne]
      rcases h_insert_last ζ hζ_fix with ⟨hζ_card, hζ_ne1, hζ_sub⟩
      have hζ_nb : ¬ Function.Bijective ζ := by
        intro hbij
        have hnc : ¬ (k.val < d ∨ k = last) := fun h => h.elim (by omega) hk_ne_last
        have hζk : ζ k = last := by dsimp only [ζ]; simp [hnc]
        have hζl : ζ last = last := by dsimp only [ζ]; simp
        exact hk_ne_last (hbij.1 (hζk.trans hζl.symm))
      have hprod : [β, ζ].prod = g := by
        simp only [List.prod_cons, List.prod_nil, mul_one]; refine funext fun i => ?_
        change β (ζ i) = g i
        by_cases hid : i.val < d
        · have hil : i ≠ last := fun h => by have : i.val = n - 1 := congr_arg Fin.val h; omega
          have hζi : ζ i = i := by dsimp only [ζ]; simp [hid]
          rw [hζi]; dsimp only [β]; simp [hil, (hg_fix i).mpr hid]
        · rcases eq_or_ne i last with rfl | hil
          · have hζl : ζ last = last := by dsimp only [ζ]; simp
            rw [hζl]; dsimp only [β]; simp
          · rcases eq_or_ne i k with rfl | hik
            · have hnc : ¬ (i.val < d ∨ i = last) := fun h => h.elim hid hil
              have hζk : ζ i = last := by dsimp only [ζ]; simp only [hnc, ↓reduceIte]
              rw [hζk]; dsimp only [β]; simp [hgk]
            · have hζi : ζ i = g i := by dsimp only [ζ]; simp [hid, hil, hik]
              have hgi1 : g i ≠ last := fun h => by
                have := hg_range i; have : (g i).val = n - 1 := congr_arg Fin.val h; omega
              rw [hζi]; dsimp only [β]; simp [hgi1]
      refine ⟨[β, ζ], by simp, by simp, fun x hx => ?_, hprod, ?_, fun _ _ _ h => by simp at h⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl; exacts [⟨hβ_nb, hβ_ne1, hβ_sub⟩, ⟨hζ_nb, hζ_ne1, hζ_sub⟩]
      · change (Fintype.card (Fin n) - (Function.fixedPoints β).toFinset.card) +
          ((Fintype.card (Fin n) - (Function.fixedPoints ζ).toFinset.card) + 0) ≤
          (Fintype.card (Fin n) - (Function.fixedPoints g).toFinset.card) + 2 - 2
        have hβ_card' : (Function.fixedPoints β).toFinset.card = n - 1 := by convert hβ_card
        simp only [Fintype.card_fin]; rw [hβ_card', hζ_card, hg_card]; omega

private lemma exists_singular_decomp_of_not_isQuark {X : Type*} [Finite X]
    {α : singularSubmonoid X}
    (hnu : ¬ ((rfixPremonoid (Function.End X)).subpremonoid (singularSubmonoid X)).IsUnit α)
    (hnq : ¬ ((rfixPremonoid (Function.End X)).subpremonoid (singularSubmonoid X)).IsQuark α) :
    ∃ l : List (singularSubmonoid X),
      2 ≤ l.length ∧ l.length ≤ 3 ∧
      (∀ β ∈ l,
        ¬ ((rfixPremonoid (Function.End X)).subpremonoid (singularSubmonoid X)).IsUnit β ∧
        ((rfixPremonoid (Function.End X)).subpremonoid (singularSubmonoid X)).lt β α) ∧
      l.prod = α ∧
      (l.map fun β => (((rfixPremonoid (Function.End X)).subpremonoid
          (singularSubmonoid X)).height β).toNat).sum ≤
        (((rfixPremonoid (Function.End X)).subpremonoid (singularSubmonoid X)).height α).toNat +
          l.length - 2 ∧
      (∀ β₁ β₂ η, l = [β₁, β₂, η] →
        ¬ ((rfixPremonoid (Function.End X)).subpremonoid (singularSubmonoid X)).IsUnit (β₁ * β₂) ∧
        ((rfixPremonoid (Function.End X)).subpremonoid (singularSubmonoid X)).lt (β₁ * β₂) α) := by
  classical
  cases nonempty_fintype X
  let ℋ := (rfixPremonoid (Function.End X)).subpremonoid (singularSubmonoid X)
  have hα1 : (α : Function.End X) ≠ 1 := fun h1 =>
    hnu ((subpremonoid_rfix_isUnit_iff _).mpr (Subtype.ext h1))
  have hnb : ¬ Function.Bijective (α : Function.End X) :=
    not_bijective_of_mem_singularSubmonoid α.2 hα1
  have hle := (Function.fixedPoints (α : Function.End X)).toFinset.card_le_univ
  have hne_n : (Function.fixedPoints (α : Function.End X)).toFinset.card ≠ Fintype.card X :=
    fun heq => hα1 (eq_one_of_card_fixedPoints_eq heq)
  have hne_n1 : (Function.fixedPoints (α : Function.End X)).toFinset.card + 1 ≠ Fintype.card X :=
    fun heq => hnq ((isQuark_singularSubmonoid_iff α).mpr heq)
  rcases exists_fin_conj_normalized hnb (by omega) with
    ⟨n, d, r, e, g, hn3, hdr, hr_pos, hr_lt, hd2', hcard_d, hg_fix, hg_range, hg_surj, hconj⟩
  rcases exists_fin_singular_decomp hn3 hdr hr_pos hr_lt hd2' hg_fix hg_range hg_surj with
    ⟨l₀, hl₀_2, hl₀_3, hl₀_mem, hl₀_prod, hl₀_sum, hl₀_pair⟩
  have hcardX : Fintype.card X = n := (Fintype.card_congr e).trans (Fintype.card_fin n)
  have hα1' : α ≠ 1 := Subtype.ext_iff.not.mpr hα1
  have hα_h : (ℋ.height α).toNat = n - (Function.fixedPoints g).toFinset.card := by
    rw [singularSubmonoid_height_toNat_eq hα1', hconj, conjEnd_card_fixedPoints, hcardX]
  have hlift : ∀ β : Function.End (Fin n),
      ¬ Function.Bijective β ∧ β ≠ 1 ∧ Function.fixedPoints g ⊂ Function.fixedPoints β →
      ∃ y : singularSubmonoid X,
        (y : Function.End X) = conjEnd e β ∧ ¬ ℋ.IsUnit y ∧ ℋ.lt y α ∧
        (ℋ.height y).toNat = n - (Function.fixedPoints β).toFinset.card := by
    intro β hβ
    let y : singularSubmonoid X := ⟨conjEnd e β, Or.inl ((conjEnd_bijective_iff e β).not.mpr hβ.1)⟩
    have hy1 : y ≠ 1 := by
      rw [ne_eq, Subtype.ext_iff, OneMemClass.coe_one]; exact (conjEnd_ne_one_iff e β).mpr hβ.2.1
    refine ⟨y, rfl, (subpremonoid_rfix_isUnit_iff _).not.mpr hy1, ?_, ?_⟩
    · rw [Premonoid.subpremonoid_lt_iff, rfixPremonoid_end_lt_iff, hconj]
      exact conjEnd_fixedPoints_ssubset e hβ.2.2
    · rw [singularSubmonoid_height_toNat_eq hy1, conjEnd_card_fixedPoints e β, hcardX]
  rcases l₀ with _ | ⟨β₁, _ | ⟨β₂, _ | ⟨η, _ | _⟩⟩⟩
  · simp at hl₀_2
  · simp at hl₀_2
  · rcases hlift β₁ (hl₀_mem β₁ (by simp)) with ⟨y₁, hy₁_eq, hy₁_nu, hy₁_lt, hy₁_h⟩
    rcases hlift β₂ (hl₀_mem β₂ (by simp)) with ⟨y₂, hy₂_eq, hy₂_nu, hy₂_lt, hy₂_h⟩
    refine ⟨[y₁, y₂], by simp, by simp, fun w hw => ?_, Subtype.ext ?_, ?_,
      fun _ _ _ h => by simp at h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
    · simp only [List.prod_cons, List.prod_nil, mul_one, Submonoid.coe_mul, hy₁_eq, hy₂_eq,
        ← conjEnd_mul, hconj]
      simpa using congr_arg (conjEnd e) hl₀_prod
    · dsimp only [List.map, List.sum, List.foldr, List.length] at hl₀_sum ⊢
      simp only [Fintype.card_fin] at hl₀_sum; rw [hy₁_h, hy₂_h, hα_h]; convert hl₀_sum
  · rcases hlift β₁ (hl₀_mem β₁ (by simp)) with ⟨y₁, hy₁_eq, hy₁_nu, hy₁_lt, hy₁_h⟩
    rcases hlift β₂ (hl₀_mem β₂ (by simp)) with ⟨y₂, hy₂_eq, hy₂_nu, hy₂_lt, hy₂_h⟩
    rcases hlift η (hl₀_mem η (by simp)) with ⟨z, hz_eq, hz_nu, hz_lt, hz_h⟩
    refine ⟨[y₁, y₂, z], by simp, by simp, fun w hw => ?_, Subtype.ext ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
    · simp only [List.prod_cons, List.prod_nil, mul_one, Submonoid.coe_mul, hy₁_eq, hy₂_eq, hz_eq,
        ← conjEnd_mul, hconj]
      simpa [mul_assoc] using congr_arg (conjEnd e) hl₀_prod
    · dsimp only [List.map, List.sum, List.foldr, List.length] at hl₀_sum ⊢
      simp only [Fintype.card_fin] at hl₀_sum; rw [hy₁_h, hy₂_h, hz_h, hα_h]; convert hl₀_sum
    · intro u₁ u₂ u₃ hlist; simp only [List.cons.injEq, and_true] at hlist
      rcases hlist with ⟨rfl, rfl, rfl⟩
      rcases hl₀_pair β₁ β₂ η rfl with ⟨hp_nb, hp_ne1, hp_sub⟩
      have hprod_eq : ((y₁ * y₂ : singularSubmonoid X) : Function.End X) = conjEnd e (β₁ * β₂) := by
        simp only [Submonoid.coe_mul, hy₁_eq, hy₂_eq, ← conjEnd_mul]
      have hp_ne1' : y₁ * y₂ ≠ 1 := by
        rw [ne_eq, Subtype.ext_iff, OneMemClass.coe_one, hprod_eq]
        exact (conjEnd_ne_one_iff e (β₁ * β₂)).mpr hp_ne1
      refine ⟨(subpremonoid_rfix_isUnit_iff _).not.mpr hp_ne1', ?_⟩
      rw [Premonoid.subpremonoid_lt_iff, rfixPremonoid_end_lt_iff, hprod_eq, hconj]
      exact conjEnd_fixedPoints_ssubset e hp_sub
  · simp at hl₀_3; omega

/-- **Proposition 4.5 (`pro: idempotent irreducibles`)**: every `rfix_H`-irreducible of
`singularSubmonoid X` is a quasi-identity. -/
theorem isQuasiIdentity_of_isIrreducible_singularSubmonoid
    {X : Type*} [Fintype X] [DecidableEq X] {α : singularSubmonoid X}
    (hirr : ((rfixPremonoid (Function.End X)).subpremonoid (singularSubmonoid X)).IsIrreducible α) :
    IsQuasiIdentity (α : Function.End X) := by
  by_contra hnq
  rcases exists_singular_decomp_of_not_isQuark hirr.not_isUnit
    (fun hq => hnq ((isQuark_singularSubmonoid_iff α).mp hq)) with
    ⟨l, hl2, hl3, hl_mem, hl_prod, _, hl_pair⟩
  rw [Premonoid.isIrreducible_iff] at hirr
  rcases l with _ | ⟨β₁, _ | ⟨β₂, _ | ⟨η, _ | _⟩⟩⟩
  · simp at hl2
  · simp at hl2
  · have h1 := hl_mem β₁ (by simp); have h2 := hl_mem β₂ (by simp)
    exact hirr.2 β₁ β₂ h1.1 h1.2 h2.1 h2.2 (by simpa using hl_prod)
  · have hp := hl_pair β₁ β₂ η rfl; have h3 := hl_mem η (by simp)
    exact hirr.2 (β₁ * β₂) η hp.1 hp.2 h3.1 h3.2 (by simpa [mul_assoc] using hl_prod)
  · simp at hl3; omega

/-- **Theorem 4.7 (`thm: a refinement of Howie`)**: on a finite set `X` with `1 ≤ |X|`, every
non-bijective transformation `α : Function.End X` is a nonempty composition of at most
`2 * (|X| - |fix(α)|) - 1` quasi-identities. -/
theorem exists_prod_isQuasiIdentity_length_le {X : Type*} [Fintype X] [DecidableEq X]
    (_hX : 1 ≤ Fintype.card X) {α : Function.End X} (hα : ¬ Function.Bijective α) :
    ∃ l : List (Function.End X),
      l ≠ [] ∧ (∀ τ ∈ l, IsQuasiIdentity τ) ∧ l.prod = α ∧
      l.length ≤ 2 * (Fintype.card X - (Function.fixedPoints α).toFinset.card) - 1 := by
  let ℋ := (rfixPremonoid (Function.End X)).subpremonoid (singularSubmonoid X)
  let α' : singularSubmonoid X := ⟨α, Or.inl hα⟩
  have hα'1 : α' ≠ 1 := fun h1 =>
    hα ((show α = 1 from Subtype.ext_iff.mp h1) ▸ Function.bijective_id)
  have hnu : ¬ ℋ.IsUnit α' := by rw [subpremonoid_rfix_isUnit_iff]; exact hα'1
  rcases (rfixPremonoid_singularSubmonoid_isStronglyArtinian X).exists_prod_quarks_length_le
      (by decide : 2 ≤ 3)
      (fun x hxu hxq => let ⟨l, h1, h2, h3, h4, h5, _⟩ :=
        exists_singular_decomp_of_not_isQuark hxu hxq; ⟨l, h1, h2, h3, h4, h5⟩)
      hnu with
    ⟨l, hl_ne, hl_q, hl_prod, hl_len⟩
  have hcoe : ∀ m : List (singularSubmonoid X),
      (m.map Subtype.val).prod = ((m.prod : singularSubmonoid X) : Function.End X) := fun m => by
    induction m with
    | nil => rfl
    | cons y ys ih => simp only [List.map_cons, List.prod_cons, Submonoid.coe_mul, ih]
  refine ⟨l.map Subtype.val, mt List.map_eq_nil_iff.mp hl_ne, fun _ hτ => ?_,
    (hcoe l).trans (congr_arg Subtype.val hl_prod), ?_⟩
  · rcases List.mem_map.mp hτ with ⟨y, hyl, rfl⟩
    exact (isQuark_singularSubmonoid_iff y).mp (hl_q y hyl)
  · rw [singularSubmonoid_height_toNat_eq hα'1] at hl_len; rw [List.length_map]; omega

/-- **Corollary 4.6 (`cor: Howie`)**: on a finite set `X` with `1 ≤ |X|`, every non-bijective
transformation `α : Function.End X` is a nonempty composition of quasi-identities. -/
theorem exists_prod_isQuasiIdentity {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 1 ≤ Fintype.card X) {α : Function.End X} (hα : ¬ Function.Bijective α) :
    ∃ l : List (Function.End X), l ≠ [] ∧ (∀ τ ∈ l, IsQuasiIdentity τ) ∧ l.prod = α :=
  let ⟨l, hl_ne, hl_q, hl_prod, _⟩ := exists_prod_isQuasiIdentity_length_le hX hα
  ⟨l, hl_ne, hl_q, hl_prod⟩

end Papers.arxiv_2312_08145
