module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpan Kanrar, Wolfgang Rump, "Involutive
   Yang-Baxter groups never act as Frobenius groups", arXiv:2312.06691,
   https://arxiv.org/abs/2312.06691. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LeftBrace.Retraction
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Multiset

import Mathlib.Basic.Finite.Defs

/-!
# Cycle Sets, Right-Convention Yang--Baxter Correspondence, and Free Monoid Extension

This module formalizes in Lean with standard Lean axioms the finite cycle set non-degeneracy
theorem, Rump's right-convention Yang--Baxter correspondence and indecomposability equivalence, and
the unique extension of a cycle set to the free abelian monoid $X \to_0 \mathbb{N}$ from Sections 1
and 2 of Arpan Kanrar and Wolfgang Rump, *Involutive Yang-Baxter groups never act as Frobenius
groups* (`arXiv:2312.06691v1`).

## Main declarations

- `Papers.«arxiv-2312.06691».isNondegenerate_of_finite`: every finite cycle set is non-degenerate.
- `Papers.«arxiv-2312.06691».expRight`, `Papers.«arxiv-2312.06691».expLeft`,
  `Papers.«arxiv-2312.06691».rumpYBE`, `Papers.«arxiv-2312.06691».rumpYBE_sigma_left`,
  `Papers.«arxiv-2312.06691».nondegenerateCycleSetEquivRumpYBE`,
  `Papers.«arxiv-2312.06691».finiteCycleSetEquivRumpYBE`,
  `Papers.«arxiv-2312.06691».IsYBEIndecomposable`,
  `Papers.«arxiv-2312.06691».isYBEIndecomposable_rumpYBE_iff`: Rump's right-convention
  Yang--Baxter correspondence $r(x, y) = ({}^x y, x^y)$ and indecomposability equivalence with
  transitivity of the permutation group on finite cycle sets.
- `Papers.«arxiv-2312.06691».freeMonoidSigma`, `Papers.«arxiv-2312.06691».freeMonoidDot`,
  `Papers.«arxiv-2312.06691».freeMonoidDot_add_right`,
  `Papers.«arxiv-2312.06691».freeMonoidDot_add_left`,
  `Papers.«arxiv-2312.06691».isCycleSetMul_freeMonoidDot`,
  `Papers.«arxiv-2312.06691».freeMonoidDot_unique`: unique extension of a cycle set operation to
  the free abelian monoid $X \to_0 \mathbb{N}$ satisfying Eqs. (5) and (6).

## Source correspondence

- Section 1 (`main.tex` lines 164–182) and Section 2 (`main.tex` lines 215–241), Eqs. (1)–(4):
  `isNondegenerate_of_finite`, `expRight`, `expLeft`, `rumpYBE`, `rumpYBE_sigma_left`,
  `isYBESolution_rumpYBE`, `rumpYBE_involutive`, `isInvolutiveYBESolution_rumpYBE`,
  `isNondegenerateYBESolution_rumpYBE`, `nondegenerateCycleSetEquivRumpYBE`,
  `finiteCycleSetEquivRumpYBE`, `IsYBEIndecomposable`, `isYBEIndecomposable_rumpYBE_iff`.
- Section 2 (`main.tex` lines 243–249, `[YBE]` Proposition 5), Eqs. (5)–(6): `freeMonoidSigma`,
  `freeMonoidDot`, `freeMonoidDot_add_right`, `freeMonoidDot_add_left`, `freeMonoidDot_single_one`,
  `bijective_freeMonoidDot`, `isCycleSetMul_freeMonoidDot`, `freeMonoidDot_unique`.
-/

@[expose] public section

namespace Papers.arxiv_2312_06691

/-! ### 1. Finite Cycle Set Non-Degeneracy -/

section FiniteNondegenerate

/-- Every finite cycle set is non-degenerate: the squaring map $x \mapsto \sigma_x(x)$ is
bijective. -/
theorem isNondegenerate_of_finite (X : Type*) [YangBaxter.CycleSet X] [Finite X] :
    YangBaxter.CycleSet.IsNondegenerate X := by
  rw [YangBaxter.CycleSet.isNondegenerate_iff_surjective]
  intro x
  let Y : Set X := Set.range (YangBaxter.CycleSet.sqMap X)
  let g : Y → Y := fun y ↦
    ⟨YangBaxter.CycleSet.sigma x y.1, by
      rcases y.2 with ⟨w, hw⟩
      refine ⟨YangBaxter.CycleSet.sigma ((YangBaxter.CycleSet.sigma w).symm x) w, ?_⟩
      rw [YangBaxter.CycleSet.sqMap_sigma_symm_self, hw]⟩
  have hg_inj : Function.Injective g := fun y₁ y₂ h ↦
    Subtype.ext ((YangBaxter.CycleSet.sigma x).injective (congr_arg Subtype.val h))
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective hg_inj ⟨YangBaxter.CycleSet.sqMap X x, ⟨x, rfl⟩⟩
  have hy_eq : y.1 = x :=
    (YangBaxter.CycleSet.sigma x).injective
      ((congr_arg Subtype.val hy).trans (YangBaxter.CycleSet.sqMap_apply x).symm)
  rcases y.2 with ⟨z, hz⟩
  exact ⟨z, hz.trans hy_eq⟩

end FiniteNondegenerate

/-! ### 2. Rump's Right-Convention Yang--Baxter Correspondence and Indecomposability -/

section RumpYBECorrespondence

variable {X : Type*}

section CycleSetMaps

variable (X) [YangBaxter.CycleSet X]

/-- Right exponential operation $x^y := \sigma_y^{-1}(x)$ of a cycle set $X$. -/
def expRight (x y : X) : X := (YangBaxter.CycleSet.sigma y).symm x

/-- Definitional equality for `expRight`. -/
lemma expRight_def : expRight X = fun x y ↦ (YangBaxter.CycleSet.sigma y).symm x := rfl

/-- Evaluation of `expRight`. -/
@[simp, grind =]
lemma expRight_apply (x y : X) : expRight X x y = (YangBaxter.CycleSet.sigma y).symm x := rfl

/-- Left exponential operation ${}^x y := x^y \cdot y = \sigma_{\sigma_y^{-1}(x)}(y)$ of a cycle
set $X$. -/
def expLeft (x y : X) : X := YangBaxter.CycleSet.sigma (expRight X x y) y

/-- Definitional equality for `expLeft`. -/
lemma expLeft_def : expLeft X = fun x y ↦ YangBaxter.CycleSet.sigma (expRight X x y) y := rfl

/-- Evaluation of `expLeft`. -/
@[simp, grind =]
lemma expLeft_apply (x y : X) :
    expLeft X x y = YangBaxter.CycleSet.sigma ((YangBaxter.CycleSet.sigma y).symm x) y := rfl

/-- Express `expLeft` directly in terms of `expRight`. -/
lemma expLeft_eq_sigma_expRight (x y : X) :
    expLeft X x y = YangBaxter.CycleSet.sigma (expRight X x y) y := rfl

/-- Rump's right-convention set-theoretic Yang--Baxter map $r(x, y) = ({}^x y, x^y)$ associated to
a cycle set $X$. -/
def rumpYBE (p : X × X) : X × X := (expLeft X p.1 p.2, expRight X p.1 p.2)

/-- Definitional equality for `rumpYBE`. -/
lemma rumpYBE_def (p : X × X) : rumpYBE X p = (expLeft X p.1 p.2, expRight X p.1 p.2) := rfl

/-- Evaluation of `rumpYBE` on a pair $(x, y) \in X \times X$. -/
@[simp, grind =]
lemma rumpYBE_apply (x y : X) :
    rumpYBE X (x, y) =
      (YangBaxter.CycleSet.sigma ((YangBaxter.CycleSet.sigma y).symm x) y,
        (YangBaxter.CycleSet.sigma y).symm x) := rfl

/-- Symmetric form $r(\sigma_y(x), y) = (\sigma_x(y), x)$ of `rumpYBE`. -/
@[grind =]
theorem rumpYBE_sigma_left (x y : X) :
    rumpYBE X (YangBaxter.CycleSet.sigma y x, y) = (YangBaxter.CycleSet.sigma x y, x) := by
  simp only [rumpYBE_apply, Equiv.symm_apply_apply]

/-- `rumpYBE` is the swap-conjugate `Prod.swap ∘ YangBaxter.CycleSet.toYBE X ∘ Prod.swap`. -/
theorem rumpYBE_eq_swap_comp_toYBE_comp_swap :
    rumpYBE X = Prod.swap ∘ YangBaxter.CycleSet.toYBE X ∘ Prod.swap := by
  funext ⟨x, y⟩
  simp only [Function.comp_apply, Prod.swap_prod_mk, YangBaxter.CycleSet.toYBE_apply,
    rumpYBE_apply]

end CycleSetMaps

section SwapConjugation

private def rev3 (t : X × X × X) : X × X × X := (t.2.2, t.2.1, t.1)

private lemma map12_swap_conj (r : X × X → X × X) (t : X × X × X) :
    YangBaxter.map12 (Prod.swap ∘ r ∘ Prod.swap) (rev3 t) = rev3 (YangBaxter.map23 r t) := by
  rcases t with ⟨x, y, z⟩
  simp only [rev3, YangBaxter.map12_apply, YangBaxter.map23_apply, Function.comp_apply,
    Prod.swap_prod_mk, Prod.fst_swap, Prod.snd_swap]

private lemma map23_swap_conj (r : X × X → X × X) (t : X × X × X) :
    YangBaxter.map23 (Prod.swap ∘ r ∘ Prod.swap) (rev3 t) = rev3 (YangBaxter.map12 r t) := by
  rcases t with ⟨x, y, z⟩
  simp only [rev3, YangBaxter.map12_apply, YangBaxter.map23_apply, Function.comp_apply,
    Prod.swap_prod_mk, Prod.fst_swap, Prod.snd_swap]

/-- Conjugating a map $r : X \times X \to X \times X$ by `Prod.swap` preserves
`YangBaxter.IsYBESolution`. -/
theorem isYBESolution_swap_conj {r : X × X → X × X} (hr : YangBaxter.IsYBESolution r) :
    YangBaxter.IsYBESolution (Prod.swap ∘ r ∘ Prod.swap) := by
  rw [YangBaxter.isYBESolution_iff_forall]
  intro x y z
  have htriple : rev3 (rev3 (x, y, z)) = (x, y, z) := rfl
  conv_lhs => rw [← htriple]
  conv_rhs => rw [← htriple]
  rw [map12_swap_conj, map23_swap_conj, map12_swap_conj, map23_swap_conj, map12_swap_conj,
    map23_swap_conj]
  exact congr_arg rev3 (((YangBaxter.isYBESolution_iff_forall r).mp hr z y x).symm)

/-- Conjugating a map $r : X \times X \to X \times X$ by `Prod.swap` preserves
`YangBaxter.IsInvolutiveYBESolution`. -/
theorem isInvolutiveYBESolution_swap_conj {r : X × X → X × X}
    (hr : YangBaxter.IsInvolutiveYBESolution r) :
    YangBaxter.IsInvolutiveYBESolution (Prod.swap ∘ r ∘ Prod.swap) := by
  refine ⟨isYBESolution_swap_conj hr.1, fun p ↦ ?_⟩
  simp only [Function.comp_apply, Prod.swap_swap, hr.2]

/-- Conjugating a map $r : X \times X \to X \times X$ by `Prod.swap` preserves
`YangBaxter.IsNondegenerateYBESolution`. -/
theorem isNondegenerateYBESolution_swap_conj {r : X × X → X × X}
    (hr : YangBaxter.IsNondegenerateYBESolution r) :
    YangBaxter.IsNondegenerateYBESolution (Prod.swap ∘ r ∘ Prod.swap) := by
  refine ⟨isYBESolution_swap_conj hr.1, ?_, ?_⟩
  · intro x
    have hEq : YangBaxter.ybeLeft (Prod.swap ∘ r ∘ Prod.swap) x = YangBaxter.ybeRight r x := by
      funext y; rfl
    rw [hEq]; exact hr.2.2 x
  · intro y
    have hEq : YangBaxter.ybeRight (Prod.swap ∘ r ∘ Prod.swap) y = YangBaxter.ybeLeft r y := by
      funext x; rfl
    rw [hEq]; exact hr.2.1 y

variable (X) in
/-- Swap-conjugation involution on `YangBaxter.InvolutiveNondegenerateYBESolution`. -/
def swapConjInvolutiveNondegenerateYBE :
    YangBaxter.InvolutiveNondegenerateYBESolution X ≃
      YangBaxter.InvolutiveNondegenerateYBESolution X where
  toFun r :=
    { toFun := Prod.swap ∘ r ∘ Prod.swap
      isYBESolution' := (isNondegenerateYBESolution_swap_conj r.isNondegenerateYBESolution).1
      involutive' := (isInvolutiveYBESolution_swap_conj r.isInvolutiveYBESolution).2
      bijective_left' := (isNondegenerateYBESolution_swap_conj r.isNondegenerateYBESolution).2.1
      bijective_right' := (isNondegenerateYBESolution_swap_conj r.isNondegenerateYBESolution).2.2 }
  invFun r :=
    { toFun := Prod.swap ∘ r ∘ Prod.swap
      isYBESolution' := (isNondegenerateYBESolution_swap_conj r.isNondegenerateYBESolution).1
      involutive' := (isInvolutiveYBESolution_swap_conj r.isInvolutiveYBESolution).2
      bijective_left' := (isNondegenerateYBESolution_swap_conj r.isNondegenerateYBESolution).2.1
      bijective_right' := (isNondegenerateYBESolution_swap_conj r.isNondegenerateYBESolution).2.2 }
  left_inv r := YangBaxter.InvolutiveNondegenerateYBESolution.ext fun ⟨x, y⟩ ↦ by
    simp only [YangBaxter.InvolutiveNondegenerateYBESolution.mk_coe, Function.comp_apply,
      Prod.swap_prod_mk, Prod.swap_swap]
  right_inv r := YangBaxter.InvolutiveNondegenerateYBESolution.ext fun ⟨x, y⟩ ↦ by
    simp only [YangBaxter.InvolutiveNondegenerateYBESolution.mk_coe, Function.comp_apply,
      Prod.swap_prod_mk, Prod.swap_swap]

/-- Evaluation of `swapConjInvolutiveNondegenerateYBE`. -/
@[simp, grind =]
lemma swapConjInvolutiveNondegenerateYBE_apply
    (r : YangBaxter.InvolutiveNondegenerateYBESolution X) (x y : X) :
    swapConjInvolutiveNondegenerateYBE X r (x, y) = Prod.swap (r (y, x)) := rfl

end SwapConjugation

section RumpYBEProperties

variable (X) [YangBaxter.CycleSet X]

/-- `rumpYBE` satisfies the set-theoretic Yang--Baxter equation. -/
theorem isYBESolution_rumpYBE : YangBaxter.IsYBESolution (rumpYBE X) := by
  rw [rumpYBE_eq_swap_comp_toYBE_comp_swap]
  exact isYBESolution_swap_conj YangBaxter.CycleSet.isYBESolution_toYBE

/-- `rumpYBE` is an involutive map on $X \times X$. -/
@[simp, grind =]
theorem rumpYBE_involutive (p : X × X) : rumpYBE X (rumpYBE X p) = p := by
  rw [rumpYBE_eq_swap_comp_toYBE_comp_swap]
  simp only [Function.comp_apply, Prod.swap_swap, YangBaxter.CycleSet.toYBE_involutive]

/-- `rumpYBE` is an involutive set-theoretic Yang--Baxter solution. -/
theorem isInvolutiveYBESolution_rumpYBE : YangBaxter.IsInvolutiveYBESolution (rumpYBE X) :=
  ⟨isYBESolution_rumpYBE X, rumpYBE_involutive X⟩

/-- If $X$ is a non-degenerate cycle set, `rumpYBE` is a non-degenerate Yang--Baxter solution. -/
theorem isNondegenerateYBESolution_rumpYBE [YangBaxter.CycleSet.IsNondegenerate X] :
    YangBaxter.IsNondegenerateYBESolution (rumpYBE X) := by
  rw [rumpYBE_eq_swap_comp_toYBE_comp_swap]
  exact isNondegenerateYBESolution_swap_conj YangBaxter.CycleSet.isNondegenerateYBESolution_toYBE

/-- If $X$ is a finite cycle set, `rumpYBE` is a non-degenerate Yang--Baxter solution. -/
theorem isNondegenerateYBESolution_rumpYBE_of_finite [Finite X] :
    YangBaxter.IsNondegenerateYBESolution (rumpYBE X) :=
  let _ : YangBaxter.CycleSet.IsNondegenerate X := isNondegenerate_of_finite X
  isNondegenerateYBESolution_rumpYBE X

end RumpYBEProperties

section RumpBijections

variable (X)

/-- Rump's right-convention bijection between bundled non-degenerate cycle sets on $X$ and
involutive non-degenerate Yang--Baxter solutions on $X$, sending `cs` to `rumpYBE`. -/
noncomputable def nondegenerateCycleSetEquivRumpYBE :
    YangBaxter.NondegenerateCycleSet X ≃ YangBaxter.InvolutiveNondegenerateYBESolution X :=
  (YangBaxter.NondegenerateCycleSet.equivInvolutiveNondegenerateYBE X).trans
    (swapConjInvolutiveNondegenerateYBE X)

/-- Definitional equality for `nondegenerateCycleSetEquivRumpYBE`. -/
lemma nondegenerateCycleSetEquivRumpYBE_def :
    nondegenerateCycleSetEquivRumpYBE X =
      (YangBaxter.NondegenerateCycleSet.equivInvolutiveNondegenerateYBE X).trans
        (swapConjInvolutiveNondegenerateYBE X) := rfl

/-- Applying `nondegenerateCycleSetEquivRumpYBE` yields `rumpYBE`. -/
@[simp, grind =]
lemma nondegenerateCycleSetEquivRumpYBE_apply (cs : YangBaxter.NondegenerateCycleSet X)
    (p : X × X) :
    nondegenerateCycleSetEquivRumpYBE X cs p = @rumpYBE X cs.toCycleSet p := by
  rcases p with ⟨x, y⟩
  simp only [nondegenerateCycleSetEquivRumpYBE_def, Equiv.trans_apply,
    YangBaxter.NondegenerateCycleSet.equivInvolutiveNondegenerateYBE_apply,
    swapConjInvolutiveNondegenerateYBE_apply,
    YangBaxter.NondegenerateCycleSet.toInvolutiveNondegenerateYBESolution_apply,
    Prod.swap_prod_mk, rumpYBE_apply]

/-- Inverse of `nondegenerateCycleSetEquivRumpYBE` gives $\sigma_x^{-1}(y) = (r(y, x))_2$. -/
theorem nondegenerateCycleSetEquivRumpYBE_symm_sigma_symm
    (r : YangBaxter.InvolutiveNondegenerateYBESolution X) (x y : X) :
    (((nondegenerateCycleSetEquivRumpYBE X).symm r).sigma x).symm y = (r (y, x)).2 := by
  let s := (swapConjInvolutiveNondegenerateYBE X).symm r
  change (((YangBaxter.NondegenerateCycleSet.equivInvolutiveNondegenerateYBE X).symm
    s).sigma x).symm y = (s (x, y)).1
  rw [YangBaxter.NondegenerateCycleSet.equivInvolutiveNondegenerateYBE_symm_apply]
  rfl

/-- Equivalence between `YangBaxter.CycleSet X` and `YangBaxter.NondegenerateCycleSet X` when
$X$ is finite. -/
noncomputable def cycleSetEquivNondegenerateOfFinite [Finite X] :
    YangBaxter.CycleSet X ≃ YangBaxter.NondegenerateCycleSet X where
  toFun cs :=
    { toCycleSet := cs
      bijective_sqMap := (@isNondegenerate_of_finite X cs _).bijective_sqMap }
  invFun ncs := ncs.toCycleSet
  left_inv _ := rfl
  right_inv _ := rfl

/-- On any finite type $X$, Rump's right-convention bijection between cycle sets on $X$ and
involutive non-degenerate Yang--Baxter solutions on $X$. -/
noncomputable def finiteCycleSetEquivRumpYBE [Finite X] :
    YangBaxter.CycleSet X ≃ YangBaxter.InvolutiveNondegenerateYBESolution X :=
  (cycleSetEquivNondegenerateOfFinite X).trans (nondegenerateCycleSetEquivRumpYBE X)

/-- Definitional equality for `finiteCycleSetEquivRumpYBE`. -/
lemma finiteCycleSetEquivRumpYBE_def [Finite X] :
    finiteCycleSetEquivRumpYBE X =
      (cycleSetEquivNondegenerateOfFinite X).trans (nondegenerateCycleSetEquivRumpYBE X) := rfl

/-- Applying `finiteCycleSetEquivRumpYBE` yields `rumpYBE`. -/
@[simp, grind =]
lemma finiteCycleSetEquivRumpYBE_apply [Finite X] (cs : YangBaxter.CycleSet X) (p : X × X) :
    finiteCycleSetEquivRumpYBE X cs p = @rumpYBE X cs p := by
  rcases p with ⟨x, y⟩
  simp only [finiteCycleSetEquivRumpYBE_def, Equiv.trans_apply,
    nondegenerateCycleSetEquivRumpYBE_apply]
  rfl

/-- Inverse of `finiteCycleSetEquivRumpYBE` gives $\sigma_x^{-1}(y) = (r(y, x))_2$. -/
theorem finiteCycleSetEquivRumpYBE_symm_sigma_symm [Finite X]
    (r : YangBaxter.InvolutiveNondegenerateYBESolution X) (x y : X) :
    (((finiteCycleSetEquivRumpYBE X).symm r).sigma x).symm y = (r (y, x)).2 :=
  nondegenerateCycleSetEquivRumpYBE_symm_sigma_symm X r x y

end RumpBijections

section YBEIndecomposability

/-- A map $r : X \times X \to X \times X$ is indecomposable if $X$ is nonempty and does not admit a
nontrivial partition $X = Y \sqcup Z$ into two nonempty $r$-invariant subsets. -/
def IsYBEIndecomposable {X : Type*} (r : X × X → X × X) : Prop :=
  Nonempty X ∧
    ¬ ∃ Y Z : Set X,
      Y.Nonempty ∧ Z.Nonempty ∧ Disjoint Y Z ∧ Y ∪ Z = Set.univ ∧
        (∀ x ∈ Y, ∀ y ∈ Y, r (x, y) ∈ Y ×ˢ Y) ∧ (∀ x ∈ Z, ∀ y ∈ Z, r (x, y) ∈ Z ×ˢ Z)

/-- Definitional equality for `IsYBEIndecomposable`. -/
lemma isYBEIndecomposable_def {X : Type*} (r : X × X → X × X) :
    IsYBEIndecomposable r =
      (Nonempty X ∧
        ¬ ∃ Y Z : Set X,
          Y.Nonempty ∧ Z.Nonempty ∧ Disjoint Y Z ∧ Y ∪ Z = Set.univ ∧
            (∀ x ∈ Y, ∀ y ∈ Y, r (x, y) ∈ Y ×ˢ Y) ∧
            (∀ x ∈ Z, ∀ y ∈ Z, r (x, y) ∈ Z ×ˢ Z)) := rfl

/-- Characterization of `IsYBEIndecomposable`. -/
@[simp, grind =]
lemma isYBEIndecomposable_iff {X : Type*} (r : X × X → X × X) :
    IsYBEIndecomposable r ↔
      Nonempty X ∧
        ¬ ∃ Y Z : Set X,
          Y.Nonempty ∧ Z.Nonempty ∧ Disjoint Y Z ∧ Y ∪ Z = Set.univ ∧
            (∀ x ∈ Y, ∀ y ∈ Y, r (x, y) ∈ Y ×ˢ Y) ∧
            (∀ x ∈ Z, ∀ y ∈ Z, r (x, y) ∈ Z ×ˢ Z) := Iff.rfl

private lemma sigma_mem_of_partition {X : Type*} [YangBaxter.CycleSet X] [Finite X]
    {S : Set X} (hS_inv : ∀ x ∈ S, ∀ y ∈ S, (YangBaxter.CycleSet.sigma y).symm x ∈ S)
    {u x : X} (hu : u ∈ S) (hx : x ∈ S) : YangBaxter.CycleSet.sigma u x ∈ S := by
  let g : S → S := fun y ↦ ⟨(YangBaxter.CycleSet.sigma u).symm y.1, hS_inv y.1 y.2 u hu⟩
  have hg_inj : Function.Injective g := fun y₁ y₂ h ↦
    Subtype.ext ((YangBaxter.CycleSet.sigma u).symm.injective (congr_arg Subtype.val h))
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective hg_inj ⟨x, hx⟩
  have hy_eq : (YangBaxter.CycleSet.sigma u).symm y.1 = x := congr_arg Subtype.val hy
  rw [← hy_eq, Equiv.apply_symm_apply]
  exact y.2

private lemma sigma_mem_partition_of_all {X : Type*} [YangBaxter.CycleSet X] [Finite X]
    {Y Z : Set X} (hdisj : Disjoint Y Z) (huniv : Y ∪ Z = Set.univ)
    (hrY : ∀ x ∈ Y, ∀ y ∈ Y, rumpYBE X (x, y) ∈ Y ×ˢ Y)
    (hrZ : ∀ x ∈ Z, ∀ y ∈ Z, rumpYBE X (x, y) ∈ Z ×ˢ Z) :
    ∀ u : X, ∀ x ∈ Y, YangBaxter.CycleSet.sigma u x ∈ Y ∧
      (YangBaxter.CycleSet.sigma u).symm x ∈ Y := by
  have hY_sigma : ∀ u ∈ Y, ∀ x ∈ Y, YangBaxter.CycleSet.sigma u x ∈ Y := fun u hu x hx ↦
    sigma_mem_of_partition (fun a ha b hb ↦ (hrY a ha b hb).2) hu hx
  have hZ_sigma : ∀ u ∈ Z, ∀ x ∈ Z, YangBaxter.CycleSet.sigma u x ∈ Z := fun u hu x hx ↦
    sigma_mem_of_partition (fun a ha b hb ↦ (hrZ a ha b hb).2) hu hx
  have hY_mem : ∀ {x : X}, x ∈ Y ↔ x ∉ Z := fun {x} ↦
    ⟨fun hx hz ↦ Set.disjoint_left.mp hdisj hx hz,
      fun hnz ↦ (Set.eq_univ_iff_forall.mp huniv x).resolve_right hnz⟩
  intro u x hx
  rcases Set.eq_univ_iff_forall.mp huniv u with huY | huZ
  · exact ⟨hY_sigma u huY x hx, (hrY x hx u huY).2⟩
  · constructor
    · rw [hY_mem]
      intro hsigZ
      have hmem := (hrZ _ hsigZ u huZ).2
      rw [rumpYBE_apply, Equiv.symm_apply_apply] at hmem
      exact Set.disjoint_left.mp hdisj hx hmem
    · rw [hY_mem]
      intro hsymmZ
      have hmem := hZ_sigma u huZ _ hsymmZ
      rw [Equiv.apply_symm_apply] at hmem
      exact Set.disjoint_left.mp hdisj hx hmem

/-- A finite cycle set $X$ is indecomposable if and only if its right-convention Yang--Baxter
solution `rumpYBE X` is indecomposable. -/
theorem isYBEIndecomposable_rumpYBE_iff (X : Type*) [YangBaxter.CycleSet X] [Finite X] :
    IsYBEIndecomposable (rumpYBE X) ↔ YangBaxter.CycleSet.IsIndecomposable X := by
  rw [isYBEIndecomposable_iff, YangBaxter.CycleSet.isIndecomposable_iff]
  refine and_congr_right fun hne ↦ ?_
  constructor
  · intro hno
    refine ⟨fun x₀ z₀ ↦ ?_⟩
    by_contra hnot
    let Y : Set X := MulAction.orbit (YangBaxter.CycleSet.permGroup X) x₀
    let Z : Set X := Yᶜ
    have hY_closed : ∀ u : X, ∀ x ∈ Y,
        YangBaxter.CycleSet.sigma u x ∈ Y ∧ (YangBaxter.CycleSet.sigma u).symm x ∈ Y := by
      intro u x hx
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hx
      let gu : YangBaxter.CycleSet.permGroup X :=
        ⟨YangBaxter.CycleSet.sigma u, YangBaxter.CycleSet.sigma_mem_permGroup u⟩
      exact ⟨MulAction.mem_orbit_iff.mpr ⟨gu * g, mul_smul gu g x₀⟩,
        MulAction.mem_orbit_iff.mpr ⟨gu⁻¹ * g, mul_smul gu⁻¹ g x₀⟩⟩
    have hrY : ∀ x ∈ Y, ∀ y ∈ Y, rumpYBE X (x, y) ∈ Y ×ˢ Y := fun x hx y hy ↦
      ⟨(hY_closed ((YangBaxter.CycleSet.sigma y).symm x) y hy).1, (hY_closed y x hx).2⟩
    have hrZ : ∀ x ∈ Z, ∀ y ∈ Z, rumpYBE X (x, y) ∈ Z ×ˢ Z := fun x hx y hy ↦ by
      rw [rumpYBE_apply, Set.mem_prod]
      exact ⟨fun hmem ↦ by
        have h := (hY_closed ((YangBaxter.CycleSet.sigma y).symm x) _ hmem).2
        rw [Equiv.symm_apply_apply] at h
        exact hy h,
       fun hmem ↦ by
        have h := (hY_closed y _ hmem).1
        rw [Equiv.apply_symm_apply] at h
        exact hx h⟩
    exact hno ⟨Y, Z, ⟨x₀, MulAction.mem_orbit_self x₀⟩, ⟨z₀, fun h ↦ hnot h⟩,
      disjoint_compl_right, Set.union_compl_self Y, hrY, hrZ⟩
  · intro htrans ⟨Y, Z, ⟨y₀, hy₀⟩, ⟨z₀, hz₀⟩, hdisj, huniv, hrY, hrZ⟩
    have hY_closed := sigma_mem_partition_of_all hdisj huniv hrY hrZ
    have hG_closed : ∀ g ∈ YangBaxter.CycleSet.permGroup X, ∀ x ∈ Y, g x ∈ Y := by
      intro g hg
      rw [YangBaxter.CycleSet.permGroup_def] at hg
      refine Subgroup.closure_induction ?_ (fun x hx ↦ hx) ?_ ?_ hg
      · rintro _ ⟨u, rfl⟩ x hx; exact (hY_closed u x hx).1
      · intro g₁ g₂ _ _ ih₁ ih₂ x hx; exact ih₁ (g₂ x) (ih₂ x hx)
      · intro g₁ hg₁ ih x hx
        have hinv_closed : ∀ h ∈ Subgroup.closure
            (Set.range (YangBaxter.CycleSet.sigma : X → Equiv.Perm X)),
            ∀ y ∈ Y, h⁻¹ y ∈ Y := by
          intro h hh
          refine Subgroup.closure_induction ?_ (fun y hy ↦ hy) ?_ ?_ hh
          · rintro _ ⟨u, rfl⟩ y hy; exact (hY_closed u y hy).2
          · intro h₁ h₂ _ _ jh₁ jh₂ y hy; rw [mul_inv_rev]; exact jh₂ (h₁⁻¹ y) (jh₁ y hy)
          · intro h₁ _ jh₁ y hy
            rw [inv_inv]
            let f : Y → Y := fun w ↦ ⟨h₁⁻¹ w.1, jh₁ w.1 w.2⟩
            have hf_inj : Function.Injective f := fun w₁ w₂ hw ↦
              Subtype.ext (h₁⁻¹.injective (congr_arg Subtype.val hw))
            obtain ⟨z, hz⟩ := Finite.surjective_of_injective hf_inj ⟨y, hy⟩
            have hzy : h₁⁻¹ z.1 = y := congr_arg Subtype.val hz
            have heq : h₁ y = z.1 := by rw [← hzy]; exact h₁.apply_symm_apply z.1
            exact heq ▸ z.2
        exact hinv_closed g₁ hg₁ x hx
    obtain ⟨⟨g, hg⟩, hgy⟩ := htrans.exists_smul_eq y₀ z₀
    exact Set.disjoint_left.mp hdisj (hgy ▸ hG_closed g hg y₀ hy₀) hz₀

end YBEIndecomposability

end RumpYBECorrespondence

/-! ### 3. Free Abelian Monoid Extension (`[YBE]` Proposition 5, Eqs. 5–6) -/

section FreeAbelianMonoidExtension

/-- Length-indexed recursion helper computing the iterated cycle set permutation of a list. -/
def listSigmaAux {X : Type*} [YangBaxter.CycleSet X] : ℕ → List X → Equiv.Perm X
  | 0, _ => 1
  | _ + 1, [] => 1
  | n + 1, x :: l =>
    listSigmaAux n (l.map (YangBaxter.CycleSet.sigma x)) * YangBaxter.CycleSet.sigma x

/-- Iterated cycle set permutation of a list $l \in \mathrm{List}\,X$. -/
def listSigma {X : Type*} [YangBaxter.CycleSet X] (l : List X) : Equiv.Perm X :=
  listSigmaAux l.length l

private lemma listSigma_nil {X : Type*} [YangBaxter.CycleSet X] : listSigma ([] : List X) = 1 := rfl

private lemma listSigma_cons {X : Type*} [YangBaxter.CycleSet X] (x : X) (l : List X) :
    listSigma (x :: l) = listSigma (l.map (YangBaxter.CycleSet.sigma x)) *
      YangBaxter.CycleSet.sigma x := by
  simp only [listSigma, List.length_cons, listSigmaAux, List.length_map]

private lemma listSigma_swap {X : Type*} [YangBaxter.CycleSet X] (x y : X) (l : List X) :
    listSigma (x :: y :: l) = listSigma (y :: x :: l) := by
  rw [listSigma_cons, listSigma_cons, List.map_cons, listSigma_cons, List.map_cons, listSigma_cons,
    List.map_map, List.map_map]
  have hmap : l.map (YangBaxter.CycleSet.sigma (YangBaxter.CycleSet.sigma x y) ∘
      YangBaxter.CycleSet.sigma x) =
      l.map (YangBaxter.CycleSet.sigma (YangBaxter.CycleSet.sigma y x) ∘
        YangBaxter.CycleSet.sigma y) :=
    List.map_congr_left fun z _ ↦ YangBaxter.CycleSet.cycle_eq x y z
  rw [hmap, mul_assoc, mul_assoc, YangBaxter.CycleSet.sigma_mul_sigma]

private lemma listSigma_perm_len {X : Type*} [YangBaxter.CycleSet X] :
    ∀ n : ℕ, ∀ l₁ l₂ : List X, l₁.length = n → l₁.Perm l₂ → listSigma l₁ = listSigma l₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l₁ l₂ hlen h
    induction h with
    | nil => rfl
    | @cons x a b hab _ =>
      rw [listSigma_cons, listSigma_cons]
      have ha_len : (a.map (YangBaxter.CycleSet.sigma x)).length < n := by
        rw [List.length_map, ← hlen, List.length_cons]
        exact Nat.lt_succ_self _
      have hmap : listSigma (a.map (YangBaxter.CycleSet.sigma x)) =
          listSigma (b.map (YangBaxter.CycleSet.sigma x)) :=
        ih _ ha_len _ _ rfl (hab.map _)
      rw [hmap]
    | swap x y l => exact listSigma_swap y x l
    | @trans a b c hab hbc ih₁ ih₂ =>
      have hlen_b : b.length = n := hab.length_eq.symm.trans hlen
      exact (ih₁ hlen).trans (ih₂ hlen_b)

/-- Permutation invariance of `listSigma`. -/
lemma listSigma_perm {X : Type*} [YangBaxter.CycleSet X] {l₁ l₂ : List X}
    (h : l₁.Perm l₂) : listSigma l₁ = listSigma l₂ :=
  listSigma_perm_len l₁.length l₁ l₂ rfl h

private lemma listSigma_append_len {X : Type*} [YangBaxter.CycleSet X] :
    ∀ n : ℕ, ∀ l₁ l₂ : List X, l₁.length = n →
      listSigma (l₁ ++ l₂) = listSigma (l₂.map (listSigma l₁)) * listSigma l₁ := by
  intro n l₁ l₂ hlen
  induction n generalizing l₁ l₂ with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    have hmap : l₂.map (listSigma ([] : List X)) = l₂ :=
      List.map_id'' (fun _ ↦ rfl) l₂
    rw [List.nil_append, hmap, listSigma_nil, mul_one]
  | succ n ih =>
    rcases l₁ with _ | ⟨x, l₁⟩
    · simp only [List.length_nil] at hlen
      omega
    · have hl₁ : (l₁.map (YangBaxter.CycleSet.sigma x)).length = n := by
        rw [List.length_map]
        simpa only [List.length_cons, Nat.add_right_cancel_iff] using hlen
      rw [List.cons_append, listSigma_cons, List.map_append,
        ih (l₁.map (YangBaxter.CycleSet.sigma x)) (l₂.map (YangBaxter.CycleSet.sigma x)) hl₁,
        listSigma_cons, mul_assoc]
      congr 2
      rw [List.map_map]
      rfl

private lemma listSigma_append {X : Type*} [YangBaxter.CycleSet X] (l₁ l₂ : List X) :
    listSigma (l₁ ++ l₂) = listSigma (l₂.map (listSigma l₁)) * listSigma l₁ :=
  listSigma_append_len l₁.length l₁ l₂ rfl

/-- Iterated cycle set permutation of a multiset $s \in \mathrm{Multiset}\,X$. -/
def multisetSigma {X : Type*} [YangBaxter.CycleSet X] (s : Multiset X) : Equiv.Perm X :=
  Quotient.liftOn s listSigma fun _ _ h ↦ listSigma_perm h

private lemma multisetSigma_singleton {X : Type*} [YangBaxter.CycleSet X] (x : X) :
    multisetSigma ({x} : Multiset X) = YangBaxter.CycleSet.sigma x := by
  change listSigma [x] = YangBaxter.CycleSet.sigma x
  rw [listSigma_cons, List.map_nil, listSigma_nil, one_mul]

private lemma multisetSigma_add {X : Type*} [YangBaxter.CycleSet X] (s t : Multiset X) :
    multisetSigma (s + t) = multisetSigma (t.map (multisetSigma s)) * multisetSigma s :=
  Quotient.inductionOn₂ s t fun l₁ l₂ ↦ listSigma_append l₁ l₂

/-- Extension of the left multiplication permutations $\sigma_x \in \mathrm{Sym}(X)$ of a cycle set
$X$ to the free abelian monoid $X \to_0 \mathbb{N}$. -/
def freeMonoidSigma {X : Type*} [YangBaxter.CycleSet X] (a : X →₀ ℕ) : Equiv.Perm X :=
  multisetSigma a.toMultiset

/-- Definitional equality for `freeMonoidSigma`. -/
lemma freeMonoidSigma_def {X : Type*} [YangBaxter.CycleSet X] (a : X →₀ ℕ) :
    freeMonoidSigma a = multisetSigma a.toMultiset := rfl

/-- On $0 \in (X \to_0 \mathbb{N})$, `freeMonoidSigma 0 = 1`. -/
@[simp, grind =]
lemma freeMonoidSigma_zero {X : Type*} [YangBaxter.CycleSet X] :
    freeMonoidSigma (0 : X →₀ ℕ) = 1 := rfl

/-- On a singleton generator `Finsupp.single x 1`, `freeMonoidSigma` agrees with
`YangBaxter.CycleSet.sigma x`. -/
@[simp, grind =]
lemma freeMonoidSigma_single_one {X : Type*} [YangBaxter.CycleSet X] (x : X) :
    freeMonoidSigma (Finsupp.single x 1) = YangBaxter.CycleSet.sigma x := by
  rw [freeMonoidSigma_def, Finsupp.toMultiset_single, one_nsmul]
  exact multisetSigma_singleton x

/-- Free abelian monoid extension $a \cdot b$ of a cycle set operation on $X$ to
$X \to_0 \mathbb{N}$. -/
def freeMonoidDot {X : Type*} [YangBaxter.CycleSet X] (a b : X →₀ ℕ) : X →₀ ℕ :=
  Finsupp.domCongr (freeMonoidSigma a) b

/-- Definitional equality for `freeMonoidDot`. -/
lemma freeMonoidDot_def {X : Type*} [YangBaxter.CycleSet X] (a b : X →₀ ℕ) :
    freeMonoidDot a b = Finsupp.domCongr (freeMonoidSigma a) b := rfl

/-- Multiplicative identity for `freeMonoidSigma` under addition in $X \to_0 \mathbb{N}$. -/
theorem freeMonoidSigma_add {X : Type*} [YangBaxter.CycleSet X] (a b : X →₀ ℕ) :
    freeMonoidSigma (a + b) = freeMonoidSigma (freeMonoidDot a b) * freeMonoidSigma a := by
  rw [freeMonoidSigma_def, Finsupp.toMultiset_add, multisetSigma_add, freeMonoidSigma_def,
    freeMonoidDot_def, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
    ← Finsupp.toMultiset_map]
  rfl

/-- Right-zero law $a \cdot 0 = 0$ for `freeMonoidDot`. -/
@[simp, grind =]
theorem freeMonoidDot_zero_right {X : Type*} [YangBaxter.CycleSet X] (a : X →₀ ℕ) :
    freeMonoidDot a 0 = 0 :=
  (Finsupp.domCongr (freeMonoidSigma a)).map_zero

/-- Left-zero law $0 \cdot b = b$ for `freeMonoidDot`. -/
@[simp, grind =]
theorem freeMonoidDot_zero_left {X : Type*} [YangBaxter.CycleSet X] (b : X →₀ ℕ) :
    freeMonoidDot 0 b = b := by
  rw [freeMonoidDot_def, freeMonoidSigma_zero, show (1 : Equiv.Perm X) = Equiv.refl X from rfl,
    Finsupp.domCongr_refl]
  rfl

/-- Right additivity $a \cdot (b + c) = a \cdot b + a \cdot c$ for `freeMonoidDot`. -/
theorem freeMonoidDot_add_right {X : Type*} [YangBaxter.CycleSet X] (a b c : X →₀ ℕ) :
    freeMonoidDot a (b + c) = freeMonoidDot a b + freeMonoidDot a c :=
  (Finsupp.domCongr (freeMonoidSigma a)).map_add b c

/-- Left additivity $(a + b) \cdot c = (a \cdot b) \cdot (a \cdot c)$ for `freeMonoidDot`. -/
theorem freeMonoidDot_add_left {X : Type*} [YangBaxter.CycleSet X] (a b c : X →₀ ℕ) :
    freeMonoidDot (a + b) c = freeMonoidDot (freeMonoidDot a b) (freeMonoidDot a c) := by
  rw [freeMonoidDot_def, freeMonoidDot_def, freeMonoidDot_def, freeMonoidSigma_add]
  have hcomp : freeMonoidSigma (freeMonoidDot a b) * freeMonoidSigma a =
      (freeMonoidSigma a).trans (freeMonoidSigma (freeMonoidDot a b)) := rfl
  rw [hcomp, ← Finsupp.domCongr_trans]
  rfl

/-- Evaluation of `freeMonoidDot` on `Finsupp.single y n`. -/
@[simp, grind =]
theorem freeMonoidDot_single {X : Type*} [YangBaxter.CycleSet X] (a : X →₀ ℕ) (y : X) (n : ℕ) :
    freeMonoidDot a (Finsupp.single y n) = Finsupp.single (freeMonoidSigma a y) n := by
  rw [freeMonoidDot_def, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]

/-- Compatibility of `freeMonoidDot` with the cycle set operation on generators
`Finsupp.single x 1`. -/
@[grind =]
theorem freeMonoidDot_single_one {X : Type*} [YangBaxter.CycleSet X] (x y : X) :
    freeMonoidDot (Finsupp.single x 1) (Finsupp.single y 1) =
      Finsupp.single (YangBaxter.CycleSet.sigma x y) 1 := by
  rw [freeMonoidDot_single, freeMonoidSigma_single_one]

/-- Every left translation $b \mapsto a \cdot b$ of `freeMonoidDot` is bijective. -/
theorem bijective_freeMonoidDot {X : Type*} [YangBaxter.CycleSet X] (a : X →₀ ℕ) :
    Function.Bijective (freeMonoidDot a) :=
  (Finsupp.domCongr (freeMonoidSigma a)).bijective

/-- `freeMonoidDot` defines a cycle set operation on $X \to_0 \mathbb{N}$. -/
theorem isCycleSetMul_freeMonoidDot {X : Type*} [YangBaxter.CycleSet X] :
    YangBaxter.IsCycleSetMul (freeMonoidDot (X := X)) := by
  refine ⟨bijective_freeMonoidDot, fun a b c ↦ ?_⟩
  rw [← freeMonoidDot_add_left, add_comm a b, freeMonoidDot_add_left]

private lemma finsupp_nat_eq_of_single_one {X : Type*} {f g : (X →₀ ℕ) → (X →₀ ℕ)}
    (hf0 : f 0 = 0) (hfadd : ∀ b c, f (b + c) = f b + f c)
    (hg0 : g 0 = 0) (hgadd : ∀ b c, g (b + c) = g b + g c)
    (hsingle : ∀ x : X, f (Finsupp.single x 1) = g (Finsupp.single x 1)) :
    ∀ b : X →₀ ℕ, f b = g b := by
  intro b
  refine b.induction ?_ ?_
  · exact hf0.trans hg0.symm
  · intro x n c _ _ ih
    have hpow : ∀ k : ℕ, f (Finsupp.single x k) = g (Finsupp.single x k) := by
      intro k
      induction k with
      | zero => simpa only [Finsupp.single_zero] using hf0.trans hg0.symm
      | succ k ihk =>
        have hs : Finsupp.single x (k + 1) = Finsupp.single x k + Finsupp.single x 1 :=
          Finsupp.single_add x k 1
        rw [hs, hfadd, hgadd, ihk, hsingle x]
    rw [hfadd, hgadd, hpow n, ih]

/-- Uniqueness of the cycle set extension `freeMonoidDot` on $X \to_0 \mathbb{N}$ satisfying
right additivity, left additivity, and compatibility on generators `Finsupp.single x 1`. -/
theorem freeMonoidDot_unique {X : Type*} [YangBaxter.CycleSet X]
    (op : (X →₀ ℕ) → (X →₀ ℕ) → (X →₀ ℕ))
    (hbij : ∀ a : X →₀ ℕ, Function.Bijective (op a))
    (hadd_r : ∀ a b c : X →₀ ℕ, op a (b + c) = op a b + op a c)
    (hadd_l : ∀ a b c : X →₀ ℕ, op (a + b) c = op (op a b) (op a c))
    (hgen : ∀ x y : X, op (Finsupp.single x 1) (Finsupp.single y 1) =
      Finsupp.single (YangBaxter.CycleSet.sigma x y) 1) :
    op = freeMonoidDot := by
  classical
  have hop_zero_r : ∀ a : X →₀ ℕ, op a 0 = 0 := by
    intro a
    have h := hadd_r a 0 0
    rw [add_zero] at h
    exact (add_right_cancel (b := op a 0) (by simpa only [zero_add] using h)).symm
  have hop_zero_l : ∀ b : X →₀ ℕ, op 0 b = b := by
    intro b
    have h : op (0 + 0 : X →₀ ℕ) b = op (op 0 0) (op 0 b) := hadd_l 0 0 b
    rw [add_zero, hop_zero_r 0] at h
    exact ((hbij 0).1 h).symm
  suffices hmult : ∀ n : ℕ, ∀ s : Multiset X, s.card = n → ∀ b : X →₀ ℕ,
      op s.toFinsupp b = freeMonoidDot s.toFinsupp b by
    funext a b
    simpa only [Finsupp.toMultiset_toFinsupp] using hmult a.toMultiset.card a.toMultiset rfl b
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hcard
    rcases Multiset.empty_or_exists_mem s with rfl | ⟨x, hx⟩
    · intro b
      simp only [Multiset.toFinsupp_zero, hop_zero_l, freeMonoidDot_zero_left]
    · obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
      have ht_card : t.card < n := by
        rw [← hcard, Multiset.card_cons]
        exact Nat.lt_succ_self _
      have hs_eq : (x ::ₘ t).toFinsupp = Finsupp.single x 1 + t.toFinsupp := by
        rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]
      have hsingle_x : ∀ b : X →₀ ℕ,
          op (Finsupp.single x 1) b = freeMonoidDot (Finsupp.single x 1) b :=
        finsupp_nat_eq_of_single_one (hop_zero_r _) (hadd_r _)
          (freeMonoidDot_zero_right _) (freeMonoidDot_add_right _) fun y ↦ by
            rw [hgen x y, freeMonoidDot_single_one]
      intro b
      rw [hs_eq, hadd_l, freeMonoidDot_add_left, hsingle_x t.toFinsupp, hsingle_x b]
      have hsub_card : (freeMonoidDot (Finsupp.single x 1) t.toFinsupp).toMultiset.card < n := by
        rw [freeMonoidDot_def, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
          ← Finsupp.toMultiset_map, Multiset.card_map, Multiset.toFinsupp_toMultiset]
        exact ht_card
      have hsub := ih _ hsub_card
        (freeMonoidDot (Finsupp.single x 1) t.toFinsupp).toMultiset rfl
        (freeMonoidDot (Finsupp.single x 1) b)
      simpa only [Finsupp.toMultiset_toFinsupp] using hsub

end FreeAbelianMonoidExtension

end Papers.arxiv_2312_06691
